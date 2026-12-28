#![forbid(unsafe_code)]
//! Linux live text publication. The writer already masks signals. Only static
//! storage, unified bounded sync primitives, and raw OS wrappers are reachable.
use super::{
    abi, each_line, getdents64, now, park_handler_addr, park_sigaction, pid as current_pid,
    sigaction, tgkill, tid as current_tid, with_proc, Result, SigAction,
};
use crate::engine::{lifecycle, maps, sync as model};
use crate::sync::{wait_until, AtomicWord, BoundedEvent, ProcessGate};
use core::ffi::CStr;

pub(super) static QUIESCE_LOCK: ProcessGate = ProcessGate::new();
pub(super) static WAKE: BoundedEvent = BoundedEvent::new();
pub(super) const LEAVING: usize = lifecycle::LEAVING_BIT;
pub(super) static WRITER_PID: AtomicWord = AtomicWord::new(0);
pub(super) static WRITER_TID: AtomicWord = AtomicWord::new(0);
pub(super) static PENDING_SIG: AtomicWord = AtomicWord::new(0);
pub(super) static PENDING_USED: AtomicWord = AtomicWord::new(0);
static PENDING_OLD: [AtomicWord; 4] = [const { AtomicWord::new(0) }; 4];

pub(super) struct Slot {
    pub(super) tid_state: AtomicWord,
    pub(super) saved_pc: AtomicWord,
    pub(super) start_time: AtomicWord,
}

impl Slot {
    const fn new() -> Self {
        Self {
            tid_state: AtomicWord::new(0),
            saved_pc: AtomicWord::new(0),
            start_time: AtomicWord::new(0),
        }
    }

    fn retire(&self) {
        self.start_time.store_release(0);
        self.tid_state.store_release(0);
    }
}

pub(super) static SLOTS: [Slot; 1024] = [const { Slot::new() }; 1024];

pub(super) fn writer_alive() -> bool {
    let pid = WRITER_PID.load_acquire();
    let tid = WRITER_TID.load_acquire();
    // A zombie group leader still answers tgkill while siblings survive.
    pid != 0 && tid != 0 && tgkill(pid, tid, 0) != abi::ESRCH && (tid != pid || !task_is_dead(tid))
}

fn save_pending(sig: usize, old: SigAction) {
    // A fork during a correction must see flags and restorer before the new handler.
    for i in (0..old.len()).rev() {
        PENDING_OLD[i].store_release(old[i]);
    }
    PENDING_SIG.store_release(sig);
}

fn clear_pending() {
    PENDING_USED.store_release(0);
    PENDING_SIG.store_release(0);
}

fn restore_disposition(sig: usize, old: &SigAction) -> bool {
    let park_addr = park_handler_addr();
    sigaction(sig, None)
        .is_ok_and(|current| current[0] != park_addr || sigaction(sig, Some(old)).is_ok())
}

fn drain_slots(pid: usize, me: usize, sig: usize, used: usize, drain_by: usize) -> Result<()> {
    // Every successful send owns its slot until thread death or kernel
    // signal return. LEAVING alone still permits execution in our DSO.
    let mut status = Ok(());
    for slot in SLOTS.iter().take(used) {
        let tid = slot.tid_state.load_acquire() & !LEAVING;
        if tid == 0 {
            continue;
        }
        let expected = slot.start_time.load_acquire();
        match wait_until(drain_by, model::POLL_MAX_ITERS, || {
            let dead = tgkill(pid, tid, 0) == abi::ESRCH
                || (expected != 0 && task_starttime(tid).is_some_and(|cur| cur != expected));
            let leaving = slot.tid_state.load_acquire() & LEAVING != 0;
            // park_sigaction masks all signals and park_trampoline returns via
            // rt_sigreturn immediately after LEAVING. Reaching recovery on that
            // thread proves return even though the writer has masked signals again.
            let clear = !dead && leaving && (tid == me || blocked(tid, sig) == Ok(false));
            Ok(lifecycle::drained(dead, leaving, clear))
        }) {
            Ok(()) => slot.retire(),
            Err(err) => status = Err(err),
        }
    }
    status
}

fn recover_pending(pid: u32, me: usize, deadline: usize, reset_stale: bool) -> Result<()> {
    WAKE.signal_all();
    WRITER_TID.store_release(0);
    WRITER_PID.store_release(0);
    let sig = PENDING_SIG.load_acquire();
    if reset_stale {
        // The child inherited the disposition, but none of the parent's siblings.
        PENDING_USED.store_release(0);
        for slot in &SLOTS {
            slot.retire();
            slot.saved_pc.store_release(0);
        }
    }
    let used = PENDING_USED.load_acquire();
    if drain_slots(pid as usize, me, sig, used, deadline).is_err()
        || (sig != 0
            && !restore_disposition(sig, &PENDING_OLD.each_ref().map(AtomicWord::load_acquire)))
    {
        QUIESCE_LOCK.finish(true, false, pid);
        return Err(abi::EBUSY);
    }
    clear_pending();
    Ok(())
}

pub(super) fn on_park(tid: usize, pc: usize) {
    if let Some(slot) = SLOTS
        .iter()
        .find(|slot| slot.tid_state.load_acquire() == tid)
    {
        slot.saved_pc.store_release(pc);
        WAKE.wait_bounded(model::PARK_SLICE_NS, model::PARK_MAX_WAITS, writer_alive);
        slot.tid_state.store_release(tid | LEAVING);
    }
}

pub(super) fn install(top: usize) -> Result<(usize, SigAction)> {
    let handler = park_sigaction();
    for sig in (37..=top).rev() {
        let observed = sigaction(sig, None)?;
        if observed[0] != 0 {
            continue;
        }
        // Publish before installing so a concurrent fork can undo an active round.
        save_pending(sig, observed);
        let old = sigaction(sig, Some(&handler)).inspect_err(|_| clear_pending())?;
        if old != observed {
            save_pending(sig, old);
        }
        if old[0] != 0 {
            ensure!(restore_disposition(sig, &old), abi::EIO);
            clear_pending();
            return Err(abi::EBUSY);
        }
        return Ok((sig, old));
    }
    Err(abi::EOPNOTSUPP)
}

fn status_field(path: &CStr, field: &[u8], radix: u32) -> Result<usize> {
    let mut raw = [0u8; 64];
    let mut len = None;
    let mut duplicate = false;
    let scan = |line: &[u8], truncated: bool| {
        if let Some(value) = line.strip_prefix(field).map(<[u8]>::trim_ascii) {
            ensure!(!truncated, abi::EBUSY);
            duplicate |= len.is_some();
            if !duplicate {
                raw.get_mut(..value.len())
                    .ok_or(abi::EBUSY)?
                    .copy_from_slice(value);
                len = Some(value.len());
            }
        }
        Ok(duplicate)
    };
    each_line(path, scan).map_err(|_| abi::EBUSY)?;
    maps::parse_uint(
        maps::unique_field(len.and_then(|count| raw.get(..count)), duplicate)?,
        radix,
    )
}

fn task_stat<T>(tid: usize, parse: impl Fn(&[u8]) -> Option<T>) -> Option<T> {
    let (mut path, start) = maps::format_proc_status(tid);
    path[21] = 0; // Shorten /status to /stat.
    let name = CStr::from_bytes_with_nul(path.get(start..22)?).ok()?;
    let mut value = None;
    each_line(name, |line, _| {
        // Only the final line contains the real fields if comm includes newlines.
        value = parse(line);
        Ok(false)
    })
    .ok()?;
    value
}

fn task_starttime(tid: usize) -> Option<usize> {
    task_stat(tid, maps::parse_stat_starttime)
}

fn task_is_dead(tid: usize) -> bool {
    task_stat(tid, maps::parse_stat_state).is_some_and(maps::stat_state_dead)
}

// /proc/<tid>/status reports the individual task's signal mask.
fn blocked(tid: usize, sig: usize) -> Result<bool> {
    let (path, start) = maps::format_proc_status(tid);
    let name =
        CStr::from_bytes_with_nul(path.get(start..).ok_or(abi::EBUSY)?).map_err(|_| abi::EBUSY)?;
    Ok(maps::signal_is_blocked(
        status_field(name, b"SigBlk:", 16)?,
        sig,
    ))
}

pub(super) struct Round {
    pub(super) pid: usize,
    pub(super) me: usize,
    pub(super) sig: usize,
    pub(super) deadline: usize,
    pub(super) used: usize,
    pub(super) masked: bool,
    pub(super) escaped: bool,
}

impl Round {
    pub(super) fn signal(&self, tid: usize, sig: usize) -> isize {
        tgkill(self.pid, tid, sig)
    }

    pub(super) fn invite(&mut self, tid: usize) -> Result<()> {
        for slot in SLOTS.iter().take(self.used) {
            let action = lifecycle::slot_invite_action(slot.tid_state.load_acquire(), tid);
            if action == 1 {
                return Ok(());
            }
            ensure!(action == 0, action);
        }
        let slot = SLOTS.get(self.used).ok_or(abi::EOPNOTSUPP)?;
        // Never queue a signal already known to be blocked. A racing mask
        // change after this check is covered by the same drain as late entry.
        if blocked(tid, self.sig).map_err(|_| abi::EBUSY)? {
            self.masked = true;
            return Err(abi::EBUSY);
        }
        let before = task_starttime(tid);
        slot.saved_pc.store_relaxed(0);
        slot.start_time.store_release(0);
        slot.tid_state.store_release(tid);
        if self.signal(tid, self.sig) != 0 {
            slot.retire();
            return Err(abi::EBUSY);
        }
        // A reused TID may have received the signal. Leave the slot unbound
        // unless both samples agree so drain_slots cannot retire it too early.
        if let (Some(t0), Some(t1)) = (before, task_starttime(tid)) {
            if t0 == t1 && t0 != 0 {
                slot.start_time.store_release(t0);
            }
        }
        self.used += 1;
        Ok(())
    }

    fn scan(&mut self, fd: usize) -> Result<usize> {
        let mut seen = 0usize;
        let mut found_self = false;
        let mut buffer = [0u8; 2048];
        for step in 0..model::MAX_PROC_READS {
            ensure!(
                model::budget_allows(step, model::MAX_PROC_READS),
                abi::EBUSY
            );
            ensure!(now()? < self.deadline, abi::EBUSY);
            let count = getdents64(fd, &mut buffer);
            if count == 0 {
                ensure!(found_self, abi::EOPNOTSUPP);
                return Ok(seen);
            }
            let mut data = buffer.get(..count as usize).ok_or(abi::EOPNOTSUPP)?;
            while !data.is_empty() {
                let (name, tail) = maps::parse_dirent64(data).ok_or(abi::EBUSY)?;
                data = tail;
                if name == b"." || name == b".." {
                    continue;
                }
                let tid = maps::parse_uint(name, 10)?;
                ensure!(tid != 0 && tid < LEAVING, abi::EBUSY);
                if tid == self.me {
                    found_self = true;
                } else {
                    self.invite(tid)?;
                    seen += 1;
                }
            }
        }
        Err(abi::EBUSY)
    }

    pub(super) fn park_all(&mut self, start: usize, end: usize) -> Result<bool> {
        let thread_count = || status_field(c"/proc/self/status", b"Threads:", 10);
        for pass in 0..8 {
            let parked = self.used;
            let before = thread_count()?;
            let seen = with_proc(c"/proc/self/task", |fd| self.scan(fd))?;
            let slots = SLOTS.get(..self.used).ok_or(abi::EBUSY)?;
            // A directory cursor can skip a survivor during thread exit.
            // Only a fresh scan bracketed by matching kernel counts suffices.
            if pass != 0 && lifecycle::snapshot(parked, self.used, seen, before, thread_count()?) {
                ensure!(now()? < self.deadline, abi::EBUSY);
                let ok = |slot: &Slot| {
                    lifecycle::slot_parked_outside(
                        slot.tid_state.load_acquire(),
                        slot.saved_pc.load_acquire(),
                        start,
                        end,
                    )
                };
                return Ok(slots.iter().all(ok));
            }
            for slot in slots {
                let deadline = self.deadline;
                let pid = self.pid;
                wait_until(deadline, model::POLL_MAX_ITERS, || {
                    if slot.saved_pc.load_acquire() != 0 {
                        return Ok(true);
                    }
                    let tid = slot.tid_state.load_relaxed();
                    ensure!(tgkill(pid, tid, 0) != abi::ESRCH, abi::EBUSY);
                    Ok(false)
                })?;
            }
        }
        Err(abi::EBUSY)
    }

    pub(super) fn release(&mut self) -> Result<()> {
        WAKE.signal_all();
        // Start a separate grace period even when publication timed out.
        let drain_by = now()?.saturating_add(100_000_000);
        drain_slots(self.pid, 0, self.sig, self.used, drain_by)?;
        self.used = 0;
        Ok(())
    }

    pub(super) fn all_still_parked(&self) -> bool {
        SLOTS
            .iter()
            .take(self.used)
            .all(|slot| (slot.tid_state.load_acquire() & LEAVING) == 0)
    }

    pub(super) fn commit_if_parked(
        &mut self,
        commit: &mut Option<impl FnOnce() -> Result<i32>>,
    ) -> Result<i32> {
        ensure!(self.all_still_parked(), abi::EBUSY);
        let outcome = (commit.take().ok_or(abi::EBUSY)?)();
        self.escaped = !self.all_still_parked();
        outcome
    }

    pub(super) fn settle(
        &mut self,
        lo: usize,
        hi: usize,
        commit: &mut Option<impl FnOnce() -> Result<i32>>,
    ) -> Result<i32> {
        WRITER_PID.store_release(self.pid);
        WRITER_TID.store_release(self.me);
        for _ in 0..16 {
            self.masked = false;
            self.escaped = false;
            WAKE.reset();
            let ready = self.park_all(lo, hi);
            let lower_free = |candidate| sigaction(candidate, None).is_ok_and(|cur| cur[0] == 0);
            if self.masked && (37..self.sig).rev().any(lower_free) {
                return Err(abi::EBUSY);
            }
            if !matches!(ready, Ok(false) | Err(abi::EBUSY)) {
                return ready.and_then(|_| self.commit_if_parked(commit));
            }
            // A just-joined task can remain visible with a blocked mask until
            // kernel exit completes. Retry only after draining every accepted send.
            if self.release().is_err() {
                break;
            }
            let _ = wait_until(self.deadline, 1, || Ok(false));
            if !now().is_ok_and(|current| current < self.deadline) {
                break;
            }
        }
        self.masked = false;
        Err(abi::EBUSY)
    }

    pub(super) fn finish(
        &mut self,
        old: SigAction,
        result: Result<i32>,
        keep_lock: bool,
    ) -> Result<i32> {
        // A host thread may install its own handler on the borrowed signal while
        // the window is open. Restore only the `park` handler we installed;
        // leave the host's own disposition alone.
        let restored = self.release().is_ok() && restore_disposition(self.sig, &old);
        WRITER_TID.store_release(0);
        WRITER_PID.store_release(0);
        if restored {
            clear_pending();
        } else {
            PENDING_USED.store_release(self.used);
        }
        let (draining, status) = lifecycle::finish(restored, result);
        // An escape invalidates the commit without discarding a published trampoline handle.
        let (_, status) = lifecycle::finish(!self.escaped, status);
        QUIESCE_LOCK.finish(draining, keep_lock, self.pid as u32);
        status
    }
}

fn acquire_round() -> Result<(u32, usize, usize)> {
    let deadline = now()?.saturating_add(90_000_000);
    let owner_pid = current_pid()?;
    let me = current_tid()? as usize;
    ensure!(me > 0 && me < LEAVING, abi::EOPNOTSUPP);
    let (reset_stale, recover_drain) = QUIESCE_LOCK.acquire(owner_pid)?;
    if reset_stale || recover_drain {
        recover_pending(owner_pid, me, deadline, reset_stale)?;
    }
    Ok((owner_pid, me, deadline))
}

pub fn recover_if_pending() -> Result<()> {
    if QUIESCE_LOCK.is_busy() {
        let (pid, _, _) = acquire_round()?;
        QUIESCE_LOCK.finish(false, false, pid);
    }
    Ok(())
}

pub fn with_quiesced_threads(
    start: usize,
    end: usize,
    commit: impl FnOnce() -> Result<i32>,
) -> Result<i32> {
    let (owner_pid, me, deadline) = acquire_round()?;
    let mut top = 64usize;
    let mut commit = Some(commit);
    let mut round = Round {
        pid: owner_pid as usize,
        me,
        sig: 0,
        deadline,
        used: 0,
        masked: false,
        escaped: false,
    };
    for _ in 0..model::MAX_RT_SIGNALS {
        let map_error = |err_code| {
            if top < 64 && err_code != abi::EIO {
                abi::EBUSY
            } else {
                err_code
            }
        };
        let (sig, old) = install(top)
            .inspect_err(|&err_code| {
                QUIESCE_LOCK.finish(err_code == abi::EIO, false, owner_pid);
            })
            .map_err(map_error)?;
        round.sig = sig;
        round.masked = false;
        round.escaped = false;
        let res = round.settle(start, end, &mut commit);
        let retry = round.masked
            && res.is_err()
            && sig > 37
            && now().is_ok_and(|current| current < deadline);
        let status = round.finish(old, res, retry);
        if !retry || status == Err(abi::EIO) {
            return status;
        }
        top = sig - 1;
    }
    Err(abi::EBUSY)
}

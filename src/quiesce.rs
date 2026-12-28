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
pub(super) const LEAVING: usize = 1 << 31;

pub(super) struct Slot {
    pub(super) tid_state: AtomicWord,
    pub(super) saved_pc: AtomicWord,
}

impl Slot {
    const fn new() -> Self {
        Self {
            tid_state: AtomicWord::new(0),
            saved_pc: AtomicWord::new(0),
        }
    }
}

pub(super) static SLOTS: [Slot; 1024] = [const { Slot::new() }; 1024];

pub(super) fn on_park(tid: usize, pc: usize) {
    if let Some(slot) = SLOTS
        .iter()
        .find(|slot| slot.tid_state.load_acquire() == tid)
    {
        slot.saved_pc.store_release(pc);
        WAKE.wait_bounded(
            model::PARK_TIMEOUT_NS,
            model::PARK_SLICE_NS,
            model::PARK_FALLBACK_WAITS,
            model::PARK_MAX_WAITS,
        );
        slot.tid_state.store_release(tid | LEAVING);
    }
}

pub(super) fn install(top: usize) -> Result<(usize, SigAction)> {
    let handler = park_sigaction();
    for sig in (37..=top).rev() {
        if sigaction(sig, None)?[0] != 0 {
            continue;
        }
        let old = sigaction(sig, Some(&handler))?;
        if old[0] != 0 {
            sigaction(sig, Some(&old)).map_err(|_| abi::EIO)?;
            return Err(abi::EBUSY);
        }
        return Ok((sig, old));
    }
    Err(abi::EOPNOTSUPP)
}

// Linux dirent64: d_reclen at 16, d_type at 18, then a NUL-terminated d_name.
fn dirent(data: &[u8]) -> Option<(&[u8], &[u8])> {
    let len = u16::from_ne_bytes(data.get(16..18)?.try_into().ok()?) as usize;
    let name = data.get(19..len)?;
    let end = name.iter().position(|&byte| byte == 0)?;
    Some((name.get(..end)?, data.get(len..)?))
}

fn parse_number(bytes: &[u8], radix: u32) -> Result<usize> {
    let digits = core::str::from_utf8(bytes).map_err(|_| abi::EBUSY)?;
    usize::from_str_radix(digits, radix).map_err(|_| abi::EBUSY)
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
    parse_number(
        maps::unique_field(len.and_then(|count| raw.get(..count)), duplicate)?,
        radix,
    )
}

// /proc/<tid>/status reports the individual task's signal mask.
fn blocked(mut tid: usize, sig: usize) -> Result<bool> {
    let mut path = *b"/proc/0000000000/status\0";
    let mut pos = 16usize;
    while tid != 0 && pos > 6 {
        pos -= 1;
        path[pos] = b'0' + (tid % 10) as u8;
        tid /= 10;
    }
    path[pos - 6..pos].copy_from_slice(b"/proc/");
    let name = CStr::from_bytes_with_nul(&path[pos - 6..]).map_err(|_| abi::EBUSY)?;
    Ok(status_field(name, b"SigBlk:", 16)? & (1 << (sig - 1)) != 0)
}

pub(super) struct Round {
    pub(super) pid: usize,
    pub(super) me: usize,
    pub(super) sig: usize,
    pub(super) deadline: usize,
    pub(super) used: usize,
    pub(super) masked: bool,
}

impl Round {
    pub(super) fn signal(&self, tid: usize, sig: usize) -> isize {
        tgkill(self.pid, tid, sig)
    }

    pub(super) fn invite(&mut self, tid: usize) -> Result<()> {
        for slot in SLOTS.iter().take(self.used) {
            let state = slot.tid_state.load_acquire();
            if (state & !LEAVING) == tid {
                ensure!((state & LEAVING) == 0, abi::EBUSY);
                return Ok(());
            }
        }
        let slot = SLOTS.get(self.used).ok_or(abi::EOPNOTSUPP)?;
        // Never queue a signal already known to be blocked. A racing mask
        // change after this check is covered by the same drain as late entry.
        if blocked(tid, self.sig).map_err(|_| abi::EBUSY)? {
            self.masked = true;
            return Err(abi::EBUSY);
        }
        slot.saved_pc.store_relaxed(0);
        slot.tid_state.store_release(tid);
        if self.signal(tid, self.sig) != 0 {
            slot.tid_state.store_relaxed(0);
            return Err(abi::EBUSY);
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
                let (name, tail) = dirent(data).ok_or(abi::EBUSY)?;
                data = tail;
                if name == b"." || name == b".." {
                    continue;
                }
                let tid = parse_number(name, 10)?;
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

    fn park_all(&mut self, start: usize, end: usize) -> Result<bool> {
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
                    let state = slot.tid_state.load_acquire();
                    let pc = slot.saved_pc.load_acquire();
                    state != 0
                        && (state & LEAVING) == 0
                        && pc != 0
                        && lifecycle::pc_disjoint(pc, start, end)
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
        // Every successful send owns its slot until thread death or kernel
        // signal return. LEAVING alone still permits execution in our DSO.
        for slot in SLOTS.iter().take(self.used) {
            let tid = slot.tid_state.load_acquire() & !LEAVING;
            if tid == 0 {
                continue;
            }
            let pid = self.pid;
            let sig = self.sig;
            wait_until(drain_by, model::POLL_MAX_ITERS, || {
                let dead = tgkill(pid, tid, 0) == abi::ESRCH;
                let leaving = slot.tid_state.load_acquire() & LEAVING != 0;
                let clear = !dead && leaving && blocked(tid, sig) == Ok(false);
                Ok(lifecycle::drained(dead, leaving, clear))
            })?;
            slot.tid_state.store_relaxed(0);
        }
        self.used = 0;
        Ok(())
    }

    pub(super) fn settle(
        &mut self,
        lo: usize,
        hi: usize,
        commit: &mut Option<impl FnOnce() -> Result<i32>>,
    ) -> Result<i32> {
        for _ in 0..16 {
            self.masked = false;
            WAKE.reset();
            let ready = self.park_all(lo, hi);
            let lower_free = |candidate| sigaction(candidate, None).is_ok_and(|cur| cur[0] == 0);
            if self.masked && (37..self.sig).rev().any(lower_free) {
                return Err(abi::EBUSY);
            }
            if !matches!(ready, Ok(false) | Err(abi::EBUSY)) {
                return ready.and_then(|_| (commit.take().ok_or(abi::EBUSY)?)());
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
        // leave the host's own disposition alone. Keep the lock poisoned unless
        // both drain and disposition restore succeed.
        let park_addr = park_handler_addr();
        let clean = self.release().is_ok()
            && sigaction(self.sig, None).is_ok_and(|current| {
                current[0] != park_addr || sigaction(self.sig, Some(&old)).is_ok()
            });
        let (poison, status) = lifecycle::finish(clean, result);
        QUIESCE_LOCK.finish(poison, keep_lock, self.pid as u32);
        status
    }
}

pub fn with_quiesced_threads(
    start: usize,
    end: usize,
    commit: impl FnOnce() -> Result<i32>,
) -> Result<i32> {
    let deadline = now()?.saturating_add(90_000_000);
    let owner_pid = current_pid()?;
    let me = current_tid()? as usize;
    ensure!(me > 0 && me < LEAVING, abi::EOPNOTSUPP);
    if QUIESCE_LOCK.acquire(owner_pid)? {
        WAKE.signal_all();
        for slot in &SLOTS {
            slot.tid_state.store_release(0);
            slot.saved_pc.store_release(0);
        }
    }
    let mut top = 64usize;
    let mut commit = Some(commit);
    let mut round = Round {
        pid: owner_pid as usize,
        me,
        sig: 0,
        deadline,
        used: 0,
        masked: false,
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

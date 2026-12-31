#![forbid(unsafe_code)]
//! Linux live text publication. The writer already masks signals. Only static
//! storage, unified bounded sync primitives, and raw OS wrappers are reachable.
use crate::{
    abi::{EBUSY, EIO, EOPNOTSUPP},
    lifecycle, maps,
    os_ops::Result,
    sync,
};

// Kernel sigaction layout (both LP64 ABIs): handler, flags, restorer, mask.
pub type SigAction = [usize; 4];
pub const LEAVING: usize = lifecycle::LEAVING_BIT;
pub const SLOTS_MAX: usize = 1024;
pub trait Commit {
    fn commit(&mut self) -> Result<i32>;
}
pub trait QuiesceOs {
    fn now(&mut self) -> Result<usize>;
    fn pid(&mut self) -> Result<u32>;
    fn tid(&mut self) -> Result<u32>;
    fn busy(&mut self) -> bool;
    fn acquire(&mut self, pid: u32) -> Result<(bool, bool)>;
    fn finish(&mut self, drain: bool, keep: bool, pid: u32);
    fn writer_pid(&mut self, pid: usize);
    fn writer_tid(&mut self, tid: usize);
    fn pending(&mut self) -> usize;
    fn used(&mut self) -> usize;
    fn save_used(&mut self, n: usize);
    fn previous(&mut self) -> SigAction;
    fn save_pending(&mut self, sig: usize, old: SigAction);
    fn clear_pending(&mut self);
    fn handler(&mut self) -> SigAction;
    fn action(&mut self, sig: usize, new: Option<&SigAction>) -> Result<SigAction>;
    fn restore_disposition(&mut self, sig: usize, old: &SigAction) -> bool;
    fn state(&mut self, i: usize) -> usize;
    fn pc(&mut self, i: usize) -> usize;
    fn save_pc(&mut self, i: usize, pc: usize);
    fn publish(&mut self, i: usize, tid: usize);
    fn bind(&mut self, i: usize, time: usize);
    fn retire(&mut self, i: usize);
    fn signal(&mut self, pid: usize, tid: usize, sig: usize) -> isize;
    fn task_starttime(&mut self, tid: usize) -> Option<usize>;
    fn read_field(&mut self, path: &[u8], key: &[u8], buf: &mut [u8; 64]) -> Result<(usize, bool)>;
    fn getdents(&mut self, fd: usize, buf: &mut [u8]) -> isize;
    fn reset(&mut self);
    fn wake(&mut self);
    fn wait(&mut self);
    fn tasks(&mut self, r: &mut Round) -> Result<usize>;
    fn pause(&mut self, deadline: usize);
    fn await_pc(&mut self, i: usize, pid: usize, deadline: usize) -> Result<()>;
    fn await_exit(
        &mut self,
        i: usize,
        pid: usize,
        me: usize,
        sig: usize,
        tid: usize,
        drain_by: usize,
    ) -> Result<()>;
}

fn drain_slots(
    os: &mut impl QuiesceOs,
    pid: usize,
    me: usize,
    sig: usize,
    used: usize,
    deadline: usize,
) -> Result<()> {
    // Every successful send owns its slot until thread death or kernel signal return.
    ensure!(used <= SLOTS_MAX, EBUSY);
    let mut status = Ok(());
    for i in 0..used {
        let tid = os.state(i) & !LEAVING;
        if tid != 0 {
            match os.await_exit(i, pid, me, sig, tid, deadline) {
                Ok(()) => os.retire(i),
                Err(e) => status = Err(e),
            }
        }
    }
    status
}

fn recover_pending(
    os: &mut impl QuiesceOs,
    pid: u32,
    me: usize,
    deadline: usize,
    reset_stale: bool,
) -> Result<()> {
    os.wake();
    os.writer_tid(0);
    os.writer_pid(0);
    let sig = os.pending();
    let drained = if reset_stale {
        // The child inherited the disposition, but none of the parent's siblings.
        os.save_used(0);
        for i in 0..SLOTS_MAX {
            os.retire(i);
            os.save_pc(i, 0);
        }
        true
    } else {
        let used = os.used();
        drain_slots(os, pid as usize, me, sig, used, deadline).is_ok()
    };
    if !drained
        || (sig != 0 && {
            let old = os.previous();
            !os.restore_disposition(sig, &old)
        })
    {
        os.finish(true, false, pid);
        return Err(EBUSY);
    }
    os.clear_pending();
    Ok(())
}

pub fn on_park(os: &mut impl QuiesceOs, tid: usize, pc: usize) {
    for i in 0..SLOTS_MAX {
        if os.state(i) == tid {
            os.save_pc(i, pc);
            os.wait();
            os.publish(i, tid | LEAVING);
            return;
        }
    }
}

pub fn install(os: &mut impl QuiesceOs, top: usize) -> Result<(usize, SigAction)> {
    let handler = os.handler();
    for offset in 0..top.saturating_sub(36) {
        let sig = top - offset;
        let observed = os.action(sig, None)?;
        if observed[0] != 0 {
            continue;
        }
        // Publish before installing so a concurrent fork can undo an active round.
        os.save_pending(sig, observed);
        let old = match os.action(sig, Some(&handler)) {
            Ok(old) => old,
            Err(e) => {
                os.clear_pending();
                return Err(e);
            }
        };
        if old != observed {
            os.save_pending(sig, old);
        }
        if old[0] != 0 {
            ensure!(os.restore_disposition(sig, &old), EIO);
            os.clear_pending();
            return Err(EBUSY);
        }
        return Ok((sig, old));
    }
    Err(EOPNOTSUPP)
}

fn status_field(os: &mut impl QuiesceOs, path: &[u8], field: &[u8], radix: u32) -> Result<usize> {
    let mut raw = [0u8; 64];
    let (n, duplicate) = os.read_field(path, field, &mut raw)?;
    maps::parse_uint(maps::unique_field(raw.get(..n), duplicate)?, radix)
}

// /proc/<tid>/status reports the individual task's signal mask.
pub fn blocked(os: &mut impl QuiesceOs, tid: usize, sig: usize) -> Result<bool> {
    let (path, start) = maps::format_proc_status(tid);
    let name = path.get(start..).ok_or(EBUSY)?;
    Ok(maps::signal_is_blocked(
        status_field(os, name, b"SigBlk:", 16)?,
        sig,
    ))
}
pub struct Round {
    pub pid: usize,
    pub me: usize,
    pub sig: usize,
    pub deadline: usize,
    pub used: usize,
    pub masked: bool,
    pub escaped: bool,
}

impl Round {
    pub fn invite(&mut self, os: &mut impl QuiesceOs, tid: usize) -> Result<()> {
        ensure!(self.used <= SLOTS_MAX, EBUSY);
        for i in 0..self.used {
            let action = lifecycle::slot_invite_action(os.state(i), tid);
            if action == 1 {
                return Ok(());
            }
            ensure!(action == 0, action);
        }
        let i = self.used;
        ensure!(i < SLOTS_MAX, EOPNOTSUPP);
        // Never queue a signal already known to be blocked. A racing mask
        // change after this check is covered by the same drain as late entry.
        if blocked(os, tid, self.sig)? {
            self.masked = true;
            return Err(EBUSY);
        }
        let before = os.task_starttime(tid);
        os.save_pc(i, 0);
        os.bind(i, 0);
        os.publish(i, tid);
        if os.signal(self.pid, tid, self.sig) != 0 {
            os.retire(i);
            return Err(EBUSY);
        }
        // A reused TID may have received the signal. Leave the slot unbound
        // unless both samples agree so drain_slots cannot retire it too early.
        if let (Some(t0), Some(t1)) = (before, os.task_starttime(tid)) {
            if t0 == t1 && t0 != 0 {
                os.bind(i, t0);
            }
        }
        self.used += 1;
        Ok(())
    }
    pub fn scan(&mut self, os: &mut impl QuiesceOs, fd: usize) -> Result<usize> {
        let mut seen = 0usize;
        let mut found_self = false;
        let mut buffer = [0u8; 2048];
        for _ in 0..sync::MAX_PROC_READS {
            ensure!(os.now()? < self.deadline, EBUSY);
            let count = os.getdents(fd, &mut buffer);
            if count == 0 {
                ensure!(found_self, EOPNOTSUPP);
                return Ok(seen);
            }
            let data = buffer.get(..count as usize).ok_or(EOPNOTSUPP)?;
            self.entries(os, data, &mut found_self, &mut seen)?;
        }
        Err(EBUSY)
    }

    fn entries(
        &mut self,
        os: &mut impl QuiesceOs,
        data: &[u8],
        found_self: &mut bool,
        seen: &mut usize,
    ) -> Result<()> {
        let mut pos = 0;
        for _ in 0..data.len() {
            if pos == data.len() {
                return Ok(());
            }
            let (next, tid) = entry(data, pos)?;
            pos = next;
            if tid == 0 {
                continue;
            }
            if tid == self.me {
                *found_self = true;
            } else {
                self.invite(os, tid)?;
                *seen += 1;
            }
        }
        Ok(())
    }
    pub fn park_all(&mut self, os: &mut impl QuiesceOs, start: usize, end: usize) -> Result<bool> {
        for pass in 0usize..8 {
            let parked = self.used;
            let before = status_field(os, b"/proc/self/status\0", b"Threads:", 10)?;
            let seen = os.tasks(self)?;
            ensure!(self.used <= SLOTS_MAX, EBUSY);
            // A directory cursor can skip a survivor during thread exit.
            // Only a fresh scan bracketed by matching kernel counts suffices.
            if pass != 0
                && lifecycle::snapshot(
                    parked,
                    self.used,
                    seen,
                    before,
                    status_field(os, b"/proc/self/status\0", b"Threads:", 10)?,
                )
            {
                ensure!(os.now()? < self.deadline, EBUSY);
                return Ok(self.outside(os, start, end));
            }
            self.await_slots(os)?;
        }
        Err(EBUSY)
    }

    #[inline(always)]
    fn outside(&self, os: &mut impl QuiesceOs, start: usize, end: usize) -> bool {
        for i in 0..self.used {
            reject_if!(
                !lifecycle::slot_parked_outside(os.state(i), os.pc(i), start, end),
                false
            );
        }
        true
    }
    #[inline(always)]
    fn await_slots(&self, os: &mut impl QuiesceOs) -> Result<()> {
        for i in 0..self.used {
            os.await_pc(i, self.pid, self.deadline)?;
        }
        Ok(())
    }
    pub fn release(&mut self, os: &mut impl QuiesceOs) -> Result<()> {
        os.wake();
        // Start a separate grace period even when publication timed out.
        let deadline = os.now()?.saturating_add(100_000_000);
        drain_slots(os, self.pid, 0, self.sig, self.used, deadline)?;
        self.used = 0;
        Ok(())
    }

    fn all_still_parked(&self, os: &mut impl QuiesceOs) -> bool {
        reject_if!(self.used > SLOTS_MAX, false);
        for i in 0..self.used {
            reject_if!(os.state(i) & LEAVING != 0, false);
        }
        true
    }
    pub fn commit_if_parked(
        &mut self,
        os: &mut impl QuiesceOs,
        commit: &mut impl Commit,
    ) -> Result<i32> {
        ensure!(self.all_still_parked(os), EBUSY);
        let outcome = commit.commit();
        self.escaped = !self.all_still_parked(os);
        outcome
    }

    pub fn settle(
        &mut self,
        os: &mut impl QuiesceOs,
        lo: usize,
        hi: usize,
        commit: &mut impl Commit,
    ) -> Result<i32> {
        os.writer_pid(self.pid);
        os.writer_tid(self.me);
        for _ in 0usize..16 {
            self.masked = false;
            self.escaped = false;
            os.reset();
            let ready = self.park_all(os, lo, hi);
            reject_if!(self.masked && self.lower_free(os), Err(EBUSY));
            match ready {
                Ok(true) => return self.commit_if_parked(os, commit),
                Ok(false) | Err(EBUSY) => (),
                Err(e) => return Err(e),
            }
            // Retry only after draining every accepted send, including transiently masked tasks.
            if self.release(os).is_err() {
                break;
            }
            os.pause(self.deadline);
            if !matches!(os.now(), Ok(t) if t < self.deadline) {
                break;
            }
        }
        self.masked = false;
        Err(EBUSY)
    }
    fn lower_free(&self, os: &mut impl QuiesceOs) -> bool {
        for offset in 0..self.sig.saturating_sub(37) {
            if let Ok(cur) = os.action(self.sig - 1 - offset, None) {
                if cur[0] == 0 {
                    return true;
                }
            }
        }
        false
    }
    pub fn finish(
        &mut self,
        os: &mut impl QuiesceOs,
        old: SigAction,
        result: Result<i32>,
        keep_lock: bool,
    ) -> Result<i32> {
        // A host thread may install its own handler on the borrowed signal while
        // the window is open. Restore only the `park` handler we installed;
        // leave the host's own disposition alone.
        let restored = self.release(os).is_ok() && os.restore_disposition(self.sig, &old);
        os.writer_tid(0);
        os.writer_pid(0);
        if restored {
            os.clear_pending();
        } else {
            os.save_used(self.used);
        }
        let (draining, status) = lifecycle::finish(restored, result);
        // An escape invalidates the commit without discarding a published trampoline handle.
        let (_, status) = lifecycle::finish(!self.escaped, status);
        os.finish(draining, keep_lock, self.pid as u32);
        status
    }
}

fn acquire_round(os: &mut impl QuiesceOs) -> Result<(u32, usize, usize)> {
    let deadline = os.now()?.saturating_add(90_000_000);
    let owner_pid = os.pid()?;
    let me = os.tid()? as usize;
    ensure!(me > 0 && me < LEAVING, EOPNOTSUPP);
    let (reset_stale, recover_drain) = os.acquire(owner_pid)?;
    if reset_stale || recover_drain {
        recover_pending(os, owner_pid, me, deadline, reset_stale)?;
    }
    Ok((owner_pid, me, deadline))
}

pub fn recover_if_pending(os: &mut impl QuiesceOs) -> Result<()> {
    if os.busy() {
        let (pid, _, _) = acquire_round(os)?;
        os.finish(false, false, pid);
    }
    Ok(())
}

pub fn with_quiesced_threads(
    os: &mut impl QuiesceOs,
    start: usize,
    end: usize,
    commit: &mut impl Commit,
) -> Result<i32> {
    let (owner_pid, me, deadline) = acquire_round(os)?;
    let mut top = 64usize;
    let mut round = Round {
        pid: owner_pid as usize,
        me,
        sig: 0,
        deadline,
        used: 0,
        masked: false,
        escaped: false,
    };
    for _ in 0..sync::MAX_RT_SIGNALS {
        let (sig, old) = match install(os, top) {
            Ok(pair) => pair,
            Err(e) => {
                os.finish(e == EIO, false, owner_pid);
                return Err(if top < 64 && e != EIO { EBUSY } else { e });
            }
        };
        round.sig = sig;
        let res = round.settle(os, start, end, commit);
        let retry =
            round.masked && res.is_err() && sig > 37 && matches!(os.now(), Ok(t) if t < deadline);
        let status = round.finish(os, old, res, retry);
        if !retry || matches!(status, Err(EIO)) {
            return status;
        }
        top = sig - 1;
    }
    Err(EBUSY)
}

// A zero TID represents the two directory entries that are not tasks.
fn entry(data: &[u8], pos: usize) -> Result<(usize, usize)> {
    let (name, tail) = maps::parse_dirent64(data.get(pos..).ok_or(EBUSY)?).ok_or(EBUSY)?;
    let next = data.len() - tail.len();
    if name.len() == 1 && name[0] == b'.' || name.len() == 2 && name[0] == b'.' && name[1] == b'.' {
        return Ok((next, 0));
    }
    let tid = maps::parse_uint(name, 10)?;
    ensure!(tid != 0 && tid < LEAVING, EBUSY);
    Ok((next, tid))
}

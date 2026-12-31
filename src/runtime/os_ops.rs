#![forbid(unsafe_code)]
//! Bounded operating system requests and response handling.
pub type Result<T> = core::result::Result<T, i32>;
use crate::{
    abi::{self, VerifiedProtect, EACCES, EBUSY, ENOSPC, EOPNOTSUPP},
    layout, maps,
    sync::*,
};

pub type Cands = ([usize; 64], usize, (usize, usize));
pub trait LinuxOs<T> {
    fn read(&mut self, buf: &mut [T]) -> isize;
}

pub trait Lines {
    fn visit(&mut self, line: &[u8], truncated: bool) -> Result<bool>;
}

/// A task name can contain newlines. Parse only at EOF or a full buffer.
pub fn read_proc_once_ops(os: &mut impl LinuxOs<u8>) -> Option<usize> {
    let mut buf = [0u8; 512];
    let mut used = 0;
    for _ in 0..MAX_EINTR_RETRIES {
        let rc = match buf.get_mut(used..) {
            Some(dst) => os.read(dst),
            None => break,
        };
        if rc == abi::EINTR {
            continue;
        }
        reject_if!(rc < 0 || rc as usize > 512 - used);
        used += rc as usize;
        reject_if!(used == 0);
        if rc == 0 || used == 512 {
            return maps::parse_stat_starttime(buf.get(..used)?);
        }
    }
    None
}

/// Keep at most 512 bytes per line, including across short reads.
pub fn each_line_read_ops(os: &mut impl LinuxOs<u8>, visit: &mut impl Lines) -> Result<()> {
    let mut chunk = [0u8; 512];
    let mut line = [0u8; 512];
    let mut used = 0;
    let mut truncated = false;
    for _ in 0..MAX_PROC_READS {
        let rc = os.read(&mut chunk);
        if rc == abi::EINTR {
            continue;
        }
        ensure!(rc >= 0, rc as i32);
        if rc == 0 {
            if used != 0 || truncated {
                visit.visit(line.get(..used).ok_or(ENOSPC)?, truncated)?;
            }
            return Ok(());
        }
        ensure!(rc <= 512, ENOSPC);
        let count = rc as usize;
        if feed(visit, &chunk, count, &mut line, &mut used, &mut truncated)? {
            return Ok(());
        }
    }
    Err(EBUSY)
}

fn feed(
    visit: &mut impl Lines,
    chunk: &[u8; 512],
    count: usize,
    line: &mut [u8; 512],
    used: &mut usize,
    truncated: &mut bool,
) -> Result<bool> {
    let mut start = 0;
    for i in 0..count {
        let end = i + 1;
        if *chunk.get(i).ok_or(ENOSPC)? == b'\n' || end == count {
            let part = chunk.get(start..end).ok_or(ENOSPC)?;
            start = end;
            if maps::push_line(line, used, truncated, part) {
                if visit.visit(line.get(..*used).ok_or(ENOSPC)?, *truncated)? {
                    return Ok(true);
                }
                *used = 0;
                *truncated = false;
            }
        }
    }
    Ok(false)
}

pub fn aux_value_ops(os: &mut impl LinuxOs<usize>, key: usize) -> Result<usize> {
    let mut data = [0usize; 128];
    for _ in 0..MAX_EINTR_RETRIES {
        let rc = os.read(&mut data);
        if rc == abi::EINTR {
            continue;
        }
        return match abi::read_step(0, 1024, rc, false) {
            abi::Read::Done(end) => {
                layout::aux(data.get(..end / 8).ok_or(ENOSPC)?, key).map_err(|e| e as i32)
            }
            abi::Read::Failed(err) => Err(err),
            abi::Read::More => Err(ENOSPC),
        };
    }
    Err(EBUSY)
}

pub fn bti_ops(flags: &[u8]) -> bool {
    let mut start = 0;
    for i in 0..flags.len() {
        if matches!(flags[i], b' ' | b'\t' | b'\n' | b'\x0c' | b'\r') {
            if let Some(token) = flags.get(start..i) {
                if maps::bti_token(token) {
                    return true;
                }
            }
            start = i + 1;
        }
    }
    match flags.get(start..) {
        Some(token) => maps::bti_token(token),
        None => false,
    }
}

// VmFlags describes only the preceding mapping.
pub fn guarded_ops(line: &[u8], at: usize, target: &mut bool, trunc: bool) -> Result<Option<bool>> {
    if line.starts_with(b"VmFlags:") {
        if *target {
            if trunc {
                return Err(ENOSPC);
            }
            return Ok(Some(bti_ops(line.get(8..).ok_or(ENOSPC)?)));
        }
    } else if maps::parse_line(line).is_some() {
        *target = maps::next_vma(*target, perms_ops(line, at, 1).is_some())?;
    }
    Ok(None)
}

pub fn perms_ops(line: &[u8], addr: usize, len: usize) -> Option<usize> {
    maps::lookup(line, addr, len).ok()
}

pub fn single_threaded_ops(line: &[u8], trunc: bool, found: &mut bool) -> Result<bool> {
    if line.starts_with(b"Threads:") {
        if *found || trunc || !maps::single_threaded(line) {
            return Err(EBUSY);
        }
        *found = true;
    }
    Ok(false)
}

pub fn candidates_ops(
    line: &[u8],
    target: usize,
    end: usize,
    page: usize,
    arm: bool,
    range: &mut (usize, usize),
    out: &mut Cands,
) {
    if let Some((start, stop, prot)) = maps::parse_line(line) {
        range.1 = maps::cover(range.1, end, start, stop, prot, abi::RX);
        let hit = prot == abi::RX && start <= target && target < stop;
        out.2 = if hit { (start, stop) } else { out.2 };
        out.1 = layout::candidate(&mut out.0, out.1, target, page, arm, range.0, start);
        range.0 = layout::larger(range.0, stop);
    }
}

pub trait Protect {
    fn apply(&mut self, request: VerifiedProtect, copy: bool) -> i32;
}
pub trait DarwinOs: Protect {
    fn region(&mut self, addr: usize) -> Result<(usize, usize, usize)>;
    fn callees(&mut self) -> ([usize; 3], usize);
}

fn spares_callee(os: &mut impl DarwinOs, prot: &VerifiedProtect, pc: usize, page: usize) -> bool {
    let Ok((lo, hi, _)) = os.region(pc) else {
        return false;
    };
    lo <= pc && abi::page_disjoint(prot.addr(), prot.size(), lo, hi, page)
}

/// Every resolved libSystem callee must lie in a region page-disjoint from `prot`.
pub fn spares_callees_ops(os: &mut impl DarwinOs, prot: &VerifiedProtect) -> bool {
    let ([a, b, c], page) = os.callees();
    spares_callee(os, prot, a, page)
        && spares_callee(os, prot, b, page)
        && spares_callee(os, prot, c, page)
}

pub type Request = (usize, usize, usize, usize, usize, usize);
#[inline(always)]
pub fn validate((at, len, flags, lo, hi, page): Request) -> Option<VerifiedProtect> {
    VerifiedProtect::new(at, len, flags, lo, hi, page)
}

#[inline(always)]
pub fn linux_protect_ops(os: &mut impl Protect, request: Request) -> i32 {
    match validate(request) {
        Some(prot) => os.apply(prot, false),
        None => EACCES,
    }
}

pub fn darwin_protect_ops(os: &mut impl DarwinOs, request: Request, restore: usize) -> i32 {
    let Some(prot) = validate(request) else {
        return EACCES;
    };
    let (addr, size, flags) = (prot.addr(), prot.size(), prot.flags());
    if flags & 4 == 0 && !spares_callees_ops(os, &prot) {
        return EACCES;
    }
    if os.apply(prot, false) != 0 && (flags & 2 == 0 || os.apply(prot, true) != 0) {
        return EACCES;
    }
    let observed = darwin_perms_ops(os, addr, size).unwrap_or(0);
    if let Some(mask) = abi::revert(flags, observed, restore) {
        let (_, _, _, lo, hi, page) = request;
        if let Some(back) = VerifiedProtect::new(addr, size, mask, lo, hi, page) {
            os.apply(back, false);
        }
        return EACCES;
    }
    0
}

pub fn darwin_perms_ops(os: &mut impl DarwinOs, addr: usize, len: usize) -> Result<usize> {
    let end = addr.checked_add(len).ok_or(abi::ERANGE)?;
    ensure!(addr != end, EOPNOTSUPP);
    darwin_walk(os, addr, end)
}

fn darwin_walk(os: &mut impl DarwinOs, mut at: usize, end: usize) -> Result<usize> {
    let mut want = None;
    for _ in 0..MAX_VMA_STEPS {
        let (lo, hi, flags) = os.region(at)?;
        let mask = want.unwrap_or(flags);
        want = Some(mask);
        let next = maps::cover(at, end, lo, hi, flags, mask);
        ensure!(next > at, EOPNOTSUPP);
        if next == end {
            return Ok(mask);
        }
        at = next;
    }
    Err(EOPNOTSUPP)
}

pub fn darwin_candidates_ops(
    os: &mut impl DarwinOs,
    pc: usize,
    len: usize,
    page: usize,
    arm: bool,
) -> Result<Cands> {
    ensure!(darwin_perms_ops(os, pc, len)? == abi::RX, EOPNOTSUPP);
    let rx = match os.region(pc) {
        Ok((lo, hi, abi::RX)) if lo <= pc && pc < hi => (lo, hi),
        _ => (pc, pc),
    };
    let (mut low, end) = layout::search(pc, arm);
    let mut out = [0usize; 64];
    let mut count = 0;
    for _ in 0..MAX_VMA_STEPS {
        if low >= end {
            return Ok((out, count, rx));
        }
        let (high, next, _) = os.region(low)?;
        count = layout::candidate(&mut out, count, pc, page, arm, low, high);
        ensure!(next > low, EOPNOTSUPP);
        low = next;
    }
    Ok((out, count, rx))
}

pub trait AllocOs {
    fn map(&mut self, hint: usize, len: usize, exact: bool) -> Result<usize>;
    fn unmap(&mut self, addr: usize, len: usize);
}

/// Never replace a racing allocation. Reject a different hint even on older
/// kernels that ignore MAP_FIXED_NOREPLACE. Release any partial allocation.
pub fn alloc_site_pages(
    (gaps, count, rx): Cands,
    page: usize,
    os: &mut impl AllocOs,
) -> Result<(usize, usize, (usize, usize))> {
    for i in 0..count {
        let hint = *gaps.get(i).ok_or(abi::ENOMEM)?;
        let Ok(code) = os.map(hint, page, true) else {
            continue;
        };
        if !abi::accepted_address(code, hint, true) {
            os.unmap(code, page);
            continue;
        }
        let err = match os.map(0, page, false) {
            Ok(data) if data != 0 => return Ok((code, data, rx)),
            Ok(data) => {
                os.unmap(data, page);
                abi::ENOMEM
            }
            Err(e) => e,
        };
        os.unmap(code, page);
        return Err(err);
    }
    Err(abi::ENOMEM)
}

pub fn page_size(page: usize) -> Result<usize> {
    ensure!(layout::valid_page(page), EOPNOTSUPP);
    Ok(page)
}

pub fn action_ops(mut attempt: impl FnMut() -> isize) -> Result<()> {
    for _ in 0usize..3 {
        if attempt() == 0 {
            return Ok(());
        }
    }
    Err(EOPNOTSUPP)
}

pub fn thread_id(raw: isize, max: u32) -> Result<u32> {
    ensure!(raw > 0 && raw <= max as isize, EOPNOTSUPP);
    Ok(raw as u32)
}

pub fn clock_ops(rc: isize, ts: [usize; 2]) -> Result<usize> {
    ensure!(rc == 0, EOPNOTSUPP);
    Ok(abi::clock_ns(ts[0], ts[1]))
}

// Success, EAGAIN or ETIMEDOUT. XNU can return a positive waiter count.
pub fn wait_result(rc: isize, darwin: bool) -> bool {
    if darwin {
        rc >= 0 || matches!(rc, -35 | -60)
    } else {
        matches!(rc, 0 | -11 | -110)
    }
}

pub fn read_fd<T>(fd: isize, read: impl FnOnce(usize) -> Result<T>) -> Result<T> {
    ensure!(fd >= abi::STDIO_FD_END, abi::EBADF);
    read(fd as usize)
}

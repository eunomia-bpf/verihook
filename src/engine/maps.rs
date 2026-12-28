//! Linux mapping boundaries and shared near-page selection.
use super::{layout, Error, Result};

fn hex(bytes: &[u8], pos: &mut usize, sep: u8) -> Option<usize> {
    let mut acc = 0usize;
    let start = *pos;
    while *pos < bytes.len() {
        let ch = bytes[*pos];
        *pos += 1;
        if ch == sep && *pos > start + 1 {
            return Some(acc);
        }
        let digit = match ch {
            b'0'..=b'9' => ch - b'0',
            b'a'..=b'f' => ch - b'a' + 10,
            _ => return None,
        };
        acc = acc.checked_mul(16)?.checked_add(digit as usize)?;
    }
    None
}

fn region(bytes: &[u8], pos: &mut usize) -> Option<(usize, usize, usize)> {
    let start = hex(bytes, pos, b'-')?;
    let end = hex(bytes, pos, b' ')?;
    let flags = permissions(bytes, *pos)?;
    while *pos < bytes.len() {
        *pos += 1;
        if bytes[*pos - 1] == b'\n' {
            break;
        }
    }
    Some((start, end, flags))
}

/// Parse a single `/proc/self/maps` VMA line into `(start, end, perms)`.
pub fn parse_line(bytes: &[u8]) -> Option<(usize, usize, usize)> {
    region(bytes, &mut 0)
}

/// Advance contiguous coverage across adjacent regions with `perms == want`.
pub fn cover(
    cov: usize,
    end: usize,
    start: usize,
    limit: usize,
    perms: usize,
    want: usize,
) -> usize {
    if cov < end && perms == want && start <= cov && cov < limit {
        layout::smaller(limit, end)
    } else {
        cov
    }
}

/// Accumulate a slice with at most a trailing `\n` into a 512-byte line prefix; return true on `\n`.
pub fn push_line(line: &mut [u8; 512], used: &mut usize, trunc: &mut bool, part: &[u8]) -> bool {
    let mut idx = 0;
    while idx < part.len() {
        let byte = part[idx];
        if idx + 1 == part.len() && byte == b'\n' {
            return true;
        }
        if *used < 512 {
            line[*used] = byte;
            *used += 1;
        } else {
            *trunc = true;
        }
        idx += 1;
    }
    false
}

pub fn lookup(bytes: &[u8], addr: usize, len: usize) -> Result<usize> {
    let end = addr.checked_add(len).ok_or(Error::Range)?;
    let mut pos = 0;
    while let Some((lo, hi, perms)) = region(bytes, &mut pos) {
        if lo <= addr && end <= hi {
            return Ok(perms);
        }
    }
    Err(Error::Unsupported)
}

/// Keep the nearest 64 candidate pages in ascending distance order.
pub fn rank(out: &mut [usize; 64], mut count: usize, pc: usize, addr: usize) -> usize {
    let mut idx = count;
    while idx > 0 && idx <= 64 && distance(out[idx - 1], pc) > distance(addr, pc) {
        if idx < 64 {
            out[idx] = out[idx - 1]
        }
        idx -= 1;
    }
    if idx < 64 {
        out[idx] = addr;
        count = layout::smaller(count + 1, 64)
    }
    count
}

#[allow(
    clippy::manual_abs_diff,
    reason = "abs_diff is missing from the Lean core library"
)]
fn distance(left: usize, right: usize) -> usize {
    if left >= right {
        left - right
    } else {
        right - left
    }
}

fn permissions(bytes: &[u8], pos: usize) -> Option<usize> {
    let perms: [u8; 3] = super::window(bytes, pos, 3).ok()?.try_into().ok()?;
    Some(
        (perms[0] == b'r') as usize
            | ((perms[1] == b'w') as usize * 2)
            | ((perms[2] == b'x') as usize * 4),
    )
}

fn threads_header(status: &[u8], start: usize) -> bool {
    super::window(status, start, 8) == Ok(b"Threads:")
}

fn line_end(status: &[u8], end: usize) -> bool {
    end == status.len() || (end < status.len() && status[end] == b'\n')
}

fn threads_value(status: &[u8], start: usize, end: usize) -> bool {
    if start >= end || end > status.len() {
        return false;
    }
    let mut idx = start;
    while idx < end && idx < status.len() && (status[idx] == b' ' || status[idx] == b'\t') {
        idx += 1;
    }
    if idx == start || idx >= end || idx >= status.len() || status[idx] != b'1' {
        return false;
    }
    idx += 1;
    if idx < end && idx < status.len() && status[idx] == b'\r' {
        idx += 1;
    }
    idx == end && end <= status.len()
}

/// Accept only an exact, unique Linux Threads field containing the value one.
pub fn single_threaded(status: &[u8]) -> bool {
    let (mut start, mut end, mut found) = (0, 0, false);
    while end <= status.len() {
        if line_end(status, end) {
            if end - start >= 8 && threads_header(status, start) {
                if found || !threads_value(status, start + 8, end) {
                    return false;
                }
                found = true;
            }
            if end == status.len() {
                return found;
            }
            start = end + 1;
        }
        end += 1;
    }
    false
}

fn ibt_token(line: &[u8], start: usize, end: usize) -> bool {
    end - start == 3 && super::window(line, start, 3) == Ok(b"ibt")
}

/// Only a complete feature name in the thread feature field indicates IBT.
pub fn ibt_active(line: &[u8]) -> bool {
    if !line.starts_with(b"x86_Thread_features:") {
        return false;
    }
    let mut start = 0;
    let mut end = start;
    while end <= line.len() {
        if end == line.len() || matches!(line[end], b' ' | b'\t'..=b'\r') {
            if ibt_token(line, start, end) {
                return true;
            }
            if end == line.len() {
                return false;
            }
            start = end + 1;
        }
        end += 1;
    }
    false
}

/// Stop the scan on either an active feature or an incomplete feature list.
pub fn ibt_line(line: &[u8], truncated: bool) -> core::result::Result<bool, i32> {
    if (truncated && line.starts_with(b"x86_Thread_features:")) || ibt_active(line) {
        Err(super::abi::EOPNOTSUPP)
    } else {
        Ok(false)
    }
}

/// Do not accept prefixes such as "bti" as the kernel's two-byte token.
pub fn bti_token(token: &[u8]) -> bool {
    token.len() == 2 && token[0] == b'b' && token[1] == b't'
}

/// At a new VMA header a pending target means its VmFlags were missing.
pub fn next_vma(pending: bool, hit: bool) -> core::result::Result<bool, i32> {
    if pending {
        Err(super::abi::EOPNOTSUPP)
    } else {
        Ok(hit)
    }
}

/// Reject missing and repeated status fields before interpreting the digits.
pub fn unique_field(first: Option<&[u8]>, duplicate: bool) -> core::result::Result<&[u8], i32> {
    match first {
        Some(bytes) if !duplicate => Ok(bytes),
        _ => Err(super::abi::EBUSY),
    }
}

/// Parse one Linux `linux_dirent64` record from `data`, returning `(d_name, tail)`.
/// Layout: `d_reclen: u16` at bytes 16..18, `d_type: u8` at byte 18, NUL-terminated `d_name` from 19.
pub fn parse_dirent64(data: &[u8]) -> Option<(&[u8], &[u8])> {
    if data.len() < 20 {
        return None;
    }
    let rec_len = (data[16] as usize) | ((data[17] as usize) << 8);
    if rec_len < 20 || rec_len > data.len() {
        return None;
    }
    let name_area = data.get(19..rec_len)?;
    let mut end = 0usize;
    while end < name_area.len() {
        if name_area[end] == 0 {
            return Some((name_area.get(..end)?, data.get(rec_len..)?));
        }
        end += 1;
    }
    None
}

/// Parse a non-empty ASCII unsigned integer in base 10 or base 16 with overflow checking.
pub fn parse_uint(bytes: &[u8], radix: u32) -> core::result::Result<usize, i32> {
    if bytes.is_empty() || (radix != 10 && radix != 16) {
        return Err(super::abi::EBUSY);
    }
    let base = radix as usize;
    let mut acc = 0usize;
    let mut idx = 0usize;
    while idx < bytes.len() {
        let ch = bytes[idx];
        let digit = match ch {
            b'0'..=b'9' => (ch - b'0') as usize,
            b'a'..=b'f' if radix == 16 => (ch - b'a' + 10) as usize,
            b'A'..=b'F' if radix == 16 => (ch - b'A' + 10) as usize,
            _ => return Err(super::abi::EBUSY),
        };
        let scaled = match acc.checked_mul(base) {
            Some(val) => val,
            None => return Err(super::abi::EBUSY),
        };
        acc = match scaled.checked_add(digit) {
            Some(val) => val,
            None => return Err(super::abi::EBUSY),
        };
        idx += 1;
    }
    Ok(acc)
}

/// Format `"/proc/<tid>/status\0"` into a fixed 24-byte stack buffer, returning `(buffer, start)`.
/// For any `tid` in `1..=u32::MAX`, `start <= 9` and `&buffer[start..]` is NUL-terminated.
pub fn format_proc_status(mut tid: usize) -> ([u8; 24], usize) {
    let mut path = *b"/proc/0000000000/status\0";
    let mut pos = 16usize;
    if tid == 0 {
        pos = 15;
    } else {
        while tid != 0 && pos > 6 {
            pos -= 1;
            path[pos] = b'0' + (tid % 10) as u8;
            tid /= 10;
        }
    }
    let start = pos - 6;
    path[start] = b'/';
    path[start + 1] = b'p';
    path[start + 2] = b'r';
    path[start + 3] = b'o';
    path[start + 4] = b'c';
    path[start + 5] = b'/';
    (path, start)
}

/// Test whether signal `sig` (1-indexed, 1..=64) is masked in a Linux `SigBlk` bitmask.
/// Invalid signal numbers (`0` or `> 64`) fail closed (`true`).
pub fn signal_is_blocked(mask: usize, sig: usize) -> bool {
    if sig == 0 || sig > 64 {
        return true;
    }
    (mask & (1usize << (sig - 1))) != 0
}

/// Field 3 starts after the final ')' because comm can contain spaces and parentheses.
fn stat_field(line: &[u8], mut skip: usize) -> Option<&[u8]> {
    let mut pos = line.len();
    if pos == 0 || line[pos - 1] != b'\n' {
        return None;
    }
    while pos > 0 && line[pos - 1] != b')' {
        pos -= 1;
    }
    if pos == 0 {
        return None;
    }
    let mut start = pos;
    while pos < line.len() {
        if matches!(line[pos], b' ' | b'\t'..=b'\r') {
            if start < pos {
                if skip == 0 {
                    break;
                }
                skip -= 1;
            }
            start = pos + 1;
        }
        pos += 1;
    }
    if skip != 0 {
        return None;
    }
    line.get(start..pos)
}

pub fn parse_stat_state(line: &[u8]) -> Option<u8> {
    let token = stat_field(line, 0)?;
    if token.len() == 1 {
        Some(token[0])
    } else {
        None
    }
}

pub fn stat_state_dead(state: u8) -> bool {
    matches!(state, b'Z' | b'X' | b'x')
}

/// Field 22 follows 19 tokens after the task name.
pub fn parse_stat_starttime(line: &[u8]) -> Option<usize> {
    parse_uint(stat_field(line, 19)?, 10).ok()
}

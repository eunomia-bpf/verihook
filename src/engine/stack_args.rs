// Keep explicit range comparisons and matches directly visible to Aeneas extraction.
#![allow(
    clippy::too_many_arguments,
    clippy::manual_range_contains,
    clippy::redundant_pattern_matching,
    clippy::match_like_matches_macro,
    clippy::if_same_then_else
)]

//! Conservative static check proving a function never accesses or aliases caller
//! stack memory (`[entry_sp, infinity)`) or the synthetic entry frame pointer.
use super::{aarch64, x86};

// fp: <= 0 known offset from entry SP | 1 opaque caller/synthetic FP | 2 proven non-stack.
// saved: 0 none | < 0 sole stack slot [saved, saved + 8) holding opaque caller FP.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct St {
    pub pos: usize,
    pub sp: i32,
    pub fp: i32,
    pub saved: i32,
    pub called: bool,
}

impl St {
    pub fn with_sp(self, v: Option<i32>) -> Option<Self> {
        match v {
            Some(sp) if sp <= 0 => Some(Self { sp, ..self }),
            _ => None,
        }
    }
    pub fn with_fp(self, fp: i32) -> Self {
        Self { fp, ..self }
    }
}

pub fn overlap(a_lo: i32, a_hi: i32, b_lo: i32, b_hi: i32) -> bool {
    (a_lo < b_hi) & (b_lo < a_hi)
}

fn hits_saved(st: St, lo: i32, hi: i32) -> bool {
    if (lo < hi) & (st.saved < 0) {
        overlap(lo, hi, st.saved, st.saved + 8)
    } else {
        false
    }
}

pub fn range_ok(base: i32, disp: i32, width: i32, min_off: i32) -> Option<(i32, i32)> {
    let lo = base.checked_add(disp)?;
    let hi = lo.checked_add(width)?;
    if (width > 0) & (lo >= min_off) & (hi <= 0) {
        Some((lo, hi))
    } else {
        None
    }
}

pub fn mem_access(
    st: St,
    base: Option<u8>,
    index: Option<u8>,
    disp: i32,
    width: i32,
    sp_reg: u8,
    fp_reg: u8,
    min_off: i32,
    seg: bool,
) -> Option<(i32, i32)> {
    if width <= 0 {
        return None;
    }
    let has_idx = match index {
        Some(i) => {
            if (i == sp_reg) | ((i == fp_reg) & (st.fp != 2)) {
                return None;
            }
            true
        }
        None => false,
    };
    if base == Some(sp_reg) {
        if seg | has_idx {
            return None;
        }
        range_ok(st.sp, disp, width, min_off)
    } else if base == Some(fp_reg) {
        if st.fp == 2 {
            Some((0, 0))
        } else if seg | (st.fp > 0) | has_idx {
            None
        } else {
            range_ok(st.fp, disp, width, min_off)
        }
    } else {
        Some((0, 0))
    }
}

pub fn mem_load(st: St, lo: i32, hi: i32, is_fp: bool, full: bool) -> Option<St> {
    if lo < hi {
        let hit = hits_saved(st, lo, hi);
        if is_fp {
            if (!full) | (hit & ((lo != st.saved) | (lo.checked_add(8) != Some(hi)))) {
                None
            } else {
                Some(st.with_fp(1))
            }
        } else if hit {
            None
        } else {
            Some(st)
        }
    } else if is_fp {
        if full {
            Some(st.with_fp(2))
        } else {
            None
        }
    } else {
        Some(st)
    }
}

pub fn mem_store(st: St, lo: i32, hi: i32, is_fp: bool, w8: bool) -> Option<St> {
    if is_fp & (st.fp != 2) {
        let ok = (st.fp == 1)
            & w8
            & (lo < hi)
            & (lo.checked_add(8) == Some(hi))
            & ((st.saved == 0) | (st.saved == lo));
        if ok {
            return Some(St { saved: lo, ..st });
        }
        return None;
    }
    if hits_saved(st, lo, hi) {
        if (lo <= st.saved) & (st.saved + 8 <= hi) {
            Some(St { saved: 0, ..st })
        } else {
            None
        }
    } else {
        Some(st)
    }
}

fn read_u32(b: &[u8], off: usize) -> Option<u32> {
    let b0 = *b.get(off)? as u32;
    let b1 = *b.get(off.checked_add(1)?)? as u32;
    let b2 = *b.get(off.checked_add(2)?)? as u32;
    let b3 = *b.get(off.checked_add(3)?)? as u32;
    Some(b0 | (b1 << 8) | (b2 << 16) | (b3 << 24))
}

fn is_x86_grp(op: u8) -> bool {
    (op == 0x80)
        | (op == 0x81)
        | (op == 0x83)
        | (op == 0xc0)
        | (op == 0xc1)
        | (op == 0xc6)
        | (op == 0xc7)
        | ((op >= 0xd0) & (op <= 0xd3))
        | (op == 0xf6)
        | (op == 0xf7)
        | (op == 0xfe)
}

fn is_x86_vec(op: u8) -> bool {
    ((op >= 0x10) & (op <= 0x18))
        | (op == 0x28)
        | (op == 0x29)
        | (op == 0x2b)
        | (op == 0x2e)
        | (op == 0x2f)
        | ((op >= 0x51) & (op <= 0x6d))
        | ((op >= 0x6f) & (op <= 0x76))
        | (op == 0x7f)
        | (op == 0xc2)
        | (op == 0xc6)
        | ((op >= 0xd0) & (op <= 0xd6))
        | (op >= 0xd8)
}

fn is_x86_noop(op: u8) -> bool {
    (op == 0x90)
        | (op == 0x98)
        | (op == 0x99)
        | (op == 0xa8)
        | (op == 0xa9)
        | (op == 0xf5)
        | ((op >= 0xf8) & (op <= 0xfd))
        | ((op < 0x40) & ((op & 7 == 4) | (op & 7 == 5)))
}

fn is_x86_byte_op(op: u8) -> bool {
    ((op <= 0x3f) & (op & 1 == 0))
        | (op == 0x80)
        | (op == 0x84)
        | (op == 0x88)
        | (op == 0x8a)
        | (op == 0xc6)
        | (op == 0xf6)
        | (op == 0xfe)
}

pub fn x86_access_width(map: u8, op: u8, rex: u8, op16: bool, vex: u8) -> i32 {
    if vex == 2 {
        return 64;
    }
    if vex == 1 {
        return 32;
    }
    let gpr = if rex & 8 != 0 {
        8
    } else if op16 {
        2
    } else {
        4
    };
    if map == 0 {
        if is_x86_byte_op(op) {
            1
        } else if op == 0xff {
            8
        } else if op == 0x63 {
            4
        } else {
            gpr
        }
    } else if map == 1 {
        let b1 = ((op >= 0x90) & (op <= 0x9f))
            | (op == 0xb0)
            | (op == 0xb6)
            | (op == 0xbe)
            | (op == 0xc0);
        let b2 = (op == 0xb7) | (op == 0xbf);
        let bg = ((op >= 0x40) & (op <= 0x4f))
            | ((op >= 0xa4) & (op <= 0xaf))
            | (op == 0xb1)
            | (op == 0xba)
            | (op == 0xbc)
            | (op == 0xbd)
            | (op == 0xc1);
        let bad_w = (op == 0xae)
            | (op == 0xa3)
            | (op == 0xab)
            | (op == 0xb2)
            | (op == 0xb3)
            | (op == 0xb4)
            | (op == 0xb5)
            | (op == 0xbb);
        if bad_w {
            0
        } else if b1 {
            1
        } else if b2 {
            2
        } else if bg {
            gpr
        } else {
            16
        }
    } else {
        16
    }
}

fn x86_sib(md: u8, rmf: u8, rm: u8, sib: u8, rex: u8) -> (Option<u8>, Option<u8>) {
    if md == 3 {
        (None, None)
    } else if rmf == 4 {
        let b = if (md == 0) & (sib & 7 == 5) {
            None
        } else {
            Some((sib & 7) | ((rex & 1) << 3))
        };
        let ix = ((sib >> 3) & 7) | ((rex & 2) << 2);
        (b, if ix == 4 { None } else { Some(ix) })
    } else if (md == 0) & (rmf == 5) {
        (None, None)
    } else {
        (Some(rm), None)
    }
}

fn x86_lea(
    st: St,
    reg: u8,
    base: Option<u8>,
    index: Option<u8>,
    disp: i32,
    rw: bool,
    op16: bool,
) -> Option<St> {
    let uses_s = (base == Some(4))
        | (index == Some(4))
        | ((st.fp != 2) & ((base == Some(5)) | (index == Some(5))));
    if !uses_s {
        if reg == 4 {
            return None;
        }
        if reg == 5 {
            return if op16 & (st.fp != 2) {
                None
            } else {
                Some(st.with_fp(2))
            };
        }
        return Some(st);
    }
    let has_idx = match index {
        Some(_) => true,
        None => false,
    };
    if (!rw) | has_idx {
        return None;
    }
    let v = if base == Some(4) {
        st.sp.checked_add(disp)?
    } else if (base == Some(5)) & (st.fp <= 0) {
        st.fp.checked_add(disp)?
    } else {
        return None;
    };
    if v > 0 {
        None
    } else if reg == 4 {
        st.with_sp(Some(v))
    } else if reg == 5 {
        Some(st.with_fp(v))
    } else {
        None
    }
}

fn x86_mov_rr(st: St, dst: u8, src: u8, rw: bool, op16: bool) -> Option<St> {
    if src == 4 {
        if !rw {
            None
        } else if dst == 4 {
            Some(st)
        } else if dst == 5 {
            Some(st.with_fp(st.sp))
        } else {
            None
        }
    } else if (src == 5) & (st.fp != 2) {
        if !rw {
            None
        } else if dst == 5 {
            Some(st)
        } else if (dst == 4) & (st.fp <= 0) {
            st.with_sp(Some(st.fp))
        } else {
            None
        }
    } else if dst == 4 {
        None
    } else if dst == 5 {
        if op16 & (st.fp != 2) {
            None
        } else {
            Some(st.with_fp(2))
        }
    } else {
        Some(st)
    }
}

fn x86_nomodrm(st: St, m: x86::Meta, min_off: i32) -> Option<(St, bool, Option<usize>)> {
    let op = m.op;
    let m0 = (m.map == 0) & (m.vex == 0);
    let op16 = m.flags & 4 != 0;
    let lock = m.flags & 64 != 0;
    if lock {
        return None;
    }
    if m0 & (op == 0xc3) {
        return if (!op16) & (st.sp == 0) & (st.fp == 1) {
            Some((st, false, None))
        } else {
            None
        };
    }
    let r = (op & 7) | ((m.rex & 1) << 3);
    if !m0 {
        if (m.map != 1) | (m.vex != 0) {
            return None;
        }
        let sys_ok = ((op >= 0x31) & (op <= 0x33)) | (op == 0x77) | (op == 0xa2);
        let bswap_ok = (op >= 0xc8) & (op <= 0xcf) & (r != 4) & ((r != 5) | (st.fp == 2));
        return if sys_ok | bswap_ok {
            Some((st, true, None))
        } else {
            None
        };
    }
    if ((op >= 0x50) & (op <= 0x57)) | (op == 0x68) | (op == 0x6a) {
        if op16 | ((op < 0x68) & (r == 4)) {
            return None;
        }
        let nsp = st.sp.checked_add(-8)?;
        let st = mem_store(st, nsp, st.sp, (op < 0x68) & (r == 5), true)?;
        return Some((st.with_sp(Some(nsp))?, true, None));
    }
    if (op >= 0x58) & (op <= 0x5f) {
        if op16 | (r == 4) {
            return None;
        }
        let nsp = st.sp.checked_add(8)?;
        if nsp > 0 {
            return None;
        }
        let st = mem_load(st, st.sp, nsp, r == 5, true)?;
        return Some((st.with_sp(Some(nsp))?, true, None));
    }
    if op == 0xc9 {
        if op16 | (st.fp > -8) | (st.fp < min_off) {
            return None;
        }
        let nsp = st.fp + 8;
        let st = mem_load(st, st.fp, nsp, true, true)?;
        return Some((st.with_sp(Some(nsp))?, true, None));
    }
    if (op >= 0xb0) & (op <= 0xbf) {
        if r == 4 {
            return None;
        }
        if r == 5 {
            return if ((op >= 0xb8) & (!op16)) | (st.fp == 2) {
                Some((st.with_fp(2), true, None))
            } else {
                None
            };
        }
        return Some((st, true, None));
    }
    if is_x86_noop(op) {
        Some((st, true, None))
    } else {
        None
    }
}

fn x86_plain_modrm(
    st: St,
    m: x86::Meta,
    mm: x86::ModRm,
    tail: &[u8],
    lo: i32,
    hi: i32,
) -> Option<St> {
    let op = m.op;
    let rw = m.rex & 8 != 0;
    let op16 = m.flags & 4 != 0;
    let lock = m.flags & 64 != 0;
    let md = mm.mb >> 6;
    let rf = (mm.mb >> 3) & 7;
    let rmf = mm.mb & 7;
    let reg = rf | ((m.rex & 4) << 1);
    let rm = rmf | ((m.rex & 1) << 3);
    if op == 0x8f {
        return None;
    }
    if op == 0xff {
        if rf <= 1 {
            if md == 3 {
                if (rm != 4) & ((rm != 5) | (st.fp == 2)) {
                    return Some(st);
                }
                return None;
            }
            if hits_saved(st, lo, hi) {
                return None;
            }
            return Some(st);
        }
        if (rf != 6) | lock | op16 {
            return None;
        }
        let nsp = st.sp.checked_add(-8)?;
        let st = if md == 3 {
            if rm == 4 {
                return None;
            }
            mem_store(st, nsp, st.sp, rm == 5, true)?
        } else {
            let st = mem_load(st, lo, hi, false, true)?;
            mem_store(st, nsp, st.sp, false, true)?
        };
        return st.with_sp(Some(nsp));
    }
    if ((op == 0x81) | (op == 0x83)) & (md == 3) & (rm == 4) {
        if (!rw) | ((rf != 0) & (rf != 5)) {
            return None;
        }
        let imm = if op == 0x83 {
            *tail.get(mm.ioff)? as i8 as i32
        } else {
            read_u32(tail, mm.ioff)? as i32
        };
        let delta = if rf == 0 { imm } else { 0i32.checked_sub(imm)? };
        return st.with_sp(st.sp.checked_add(delta));
    }
    if (op == 0x89) | (op == 0x8b) {
        if lock {
            return None;
        }
        if md == 3 {
            let (dst, src) = if op == 0x89 { (rm, reg) } else { (reg, rm) };
            return x86_mov_rr(st, dst, src, rw, op16);
        }
        if reg == 4 {
            return None;
        }
        return if op == 0x89 {
            mem_store(st, lo, hi, reg == 5, rw)
        } else {
            mem_load(st, lo, hi, reg == 5, (!op16) | (st.fp == 2))
        };
    }
    let zero_fp = ((op == 0x29) | (op == 0x2b) | (op == 0x31) | (op == 0x33))
        & (md == 3)
        & (reg == 5)
        & (rm == 5);
    if zero_fp {
        return if op16 & (st.fp != 2) {
            None
        } else {
            Some(st.with_fp(2))
        };
    }
    if hits_saved(st, lo, hi) {
        return None;
    }
    if is_x86_grp(op) {
        if md != 3 {
            return Some(st);
        }
        if rm == 4 {
            return None;
        }
        if rm == 5 {
            return if (op == 0xc7) & (rf == 0) & (!op16) {
                Some(st.with_fp(2))
            } else if st.fp == 2 {
                Some(st)
            } else {
                None
            };
        }
        return Some(st);
    }
    if (reg == 4) | ((md == 3) & (rm == 4)) {
        return None;
    }
    if (reg == 5) | ((md == 3) & (rm == 5)) {
        let wr_fp = ((op == 0x63) | (op == 0x69) | (op == 0x6b))
            & (reg == 5)
            & (lo >= hi)
            & ((md != 3) | (rm != 5) | (st.fp == 2))
            & (!op16);
        return if wr_fp {
            Some(st.with_fp(2))
        } else if st.fp == 2 {
            Some(st)
        } else {
            None
        };
    }
    Some(st)
}

fn x86_ext_modrm(st: St, m: x86::Meta, md: u8, reg: u8, rm: u8, lo: i32, hi: i32) -> Option<St> {
    let op16 = m.flags & 4 != 0;
    if hits_saved(st, lo, hi) {
        return None;
    }
    if (m.map == 1) & is_x86_vec(m.op) {
        return Some(st);
    }
    let bad_v = (m.vex != 0) & ((m.vvvv == 4) | ((m.vvvv == 5) & (st.fp != 2)));
    if bad_v | (reg == 4) | ((md == 3) & (rm == 4)) {
        return None;
    }
    if (reg == 5) | ((md == 3) & (rm == 5)) {
        let zsx = (m.map == 1)
            & (m.vex == 0)
            & ((m.op == 0xb6) | (m.op == 0xb7) | (m.op == 0xbe) | (m.op == 0xbf))
            & (reg == 5)
            & (lo >= hi)
            & ((md != 3) | (rm != 5) | (st.fp == 2))
            & (!op16);
        return if zsx {
            Some(st.with_fp(2))
        } else if st.fp == 2 {
            Some(st)
        } else {
            None
        };
    }
    Some(st)
}

fn x86_is_trap(tail: &[u8]) -> Option<bool> {
    let b0 = *tail.first()?;
    if b0 == 0xf4 {
        return Some(true);
    }
    if b0 == 0x0f {
        return Some(match tail.get(1) {
            Some(&v) => v == 0x0b,
            None => false,
        });
    }
    Some(false)
}

fn x86_min_off(st: St) -> i32 {
    if st.called | (st.sp < -2_000_000_000) {
        st.sp
    } else {
        st.sp - 128
    }
}

pub fn step_x86(tail: &[u8], st: St) -> Option<(St, bool, Option<usize>)> {
    if x86_is_trap(tail)? {
        return Some((st, false, None));
    }
    let m = x86::decode_meta(tail, true).ok()?;
    let op16 = m.flags & 4 != 0;
    let addr32 = m.flags & 8 != 0;
    let seg = m.flags & 2 != 0;
    let lock = m.flags & 64 != 0;
    if addr32 {
        return None;
    }
    let p = st.pos;
    let min_off = x86_min_off(st);
    let st = St {
        pos: p.checked_add(m.ins.len)?,
        ..st
    };
    let is_branch = match m.ins.relative {
        x86::Relative::None | x86::Relative::Rip => false,
        _ => true,
    };
    if is_branch {
        if lock {
            return None;
        }
        if m.ins.relative == x86::Relative::Call {
            return Some((St { called: true, ..st }, true, None));
        }
        let tgt = x86::target(tail, p as u64, m.ins).ok()? as usize;
        return Some((st, !m.ins.terminal, Some(tgt)));
    }
    let Some(mm) = m.modrm else {
        return x86_nomodrm(st, m, min_off);
    };
    let md = mm.mb >> 6;
    let rf = (mm.mb >> 3) & 7;
    let rmf = mm.mb & 7;
    let reg = rf | ((m.rex & 4) << 1);
    let rm = rmf | ((m.rex & 1) << 3);
    if lock & (md == 3) {
        return None;
    }
    if (m.map == 1) & (m.vex == 0) & (m.op == 0x1f) {
        return if lock { None } else { Some((st, true, None)) };
    }
    let (base, index) = x86_sib(md, rmf, rm, mm.sib, m.rex);
    if (m.map == 0) & (m.vex == 0) & (m.op == 0x8d) {
        if lock {
            return None;
        }
        return Some((
            x86_lea(st, reg, base, index, mm.disp, m.rex & 8 != 0, op16)?,
            true,
            None,
        ));
    }
    let (lo, hi) = if md != 3 {
        let evex_d8 = (m.vex == 2) & (md == 1);
        let bad_c7 = (m.map == 1) & (m.vex == 0) & (m.op == 0xc7) & (rf != 1);
        if evex_d8 | bad_c7 {
            return None;
        }
        let w = x86_access_width(m.map, m.op, m.rex, op16, m.vex);
        mem_access(st, base, index, mm.disp, w, 4, 5, min_off, seg)?
    } else {
        (0, 0)
    };
    let next = if (m.map == 0) & (m.vex == 0) {
        x86_plain_modrm(st, m, mm, tail, lo, hi)?
    } else {
        x86_ext_modrm(st, m, md, reg, rm, lo, hi)?
    };
    Some((next, true, None))
}

pub fn arm_pair_info(w: u32) -> (i32, i32, bool) {
    let opc = (w >> 30) & 3;
    let v = (w >> 26) & 1;
    let ld = (w >> 22) & 1 != 0;
    let md = (w >> 23) & 3;
    let scale = if v == 0 {
        if opc == 0 {
            2
        } else if (opc == 1) & ld & (md != 0) {
            2
        } else if opc == 2 {
            3
        } else {
            return (0, 0, false);
        }
    } else if opc <= 2 {
        2 + opc
    } else {
        return (0, 0, false);
    };
    let imm7 = (((w >> 15) & 0x7f) as i32) << 25 >> 25;
    (imm7 << scale, 2i32 << scale, true)
}

pub fn arm_single_info(w: u32) -> (i32, i32, bool, bool) {
    let size = (w >> 30) & 3;
    let v = (w >> 26) & 1;
    let opc = (w >> 22) & 3;
    if v == 0 {
        if (((size == 2) | (size == 3)) & (opc == 3)) | ((size == 3) & (opc == 2)) {
            return (0, 0, false, false);
        }
        (size as i32, 1i32 << size, opc != 0, true)
    } else if (size == 0) & ((opc & 2) != 0) {
        (4, 16, opc & 1 != 0, true)
    } else if (opc & 2) == 0 {
        (size as i32, 1i32 << size, opc & 1 != 0, true)
    } else {
        (0, 0, false, false)
    }
}

fn arm_wb(st: St, rn: u8, md: u32, off: i32, width: i32) -> Option<(i32, i32, i32)> {
    let wb = (md == 1) | (md == 3);
    let nsp = if (rn == 31) & wb {
        let v = st.sp.checked_add(off)?;
        if v > 0 {
            return None;
        }
        v
    } else {
        st.sp
    };
    let min = if (rn == 31) & (md == 3) { nsp } else { st.sp };
    let disp = if md == 1 { 0 } else { off };
    let (lo, hi) = mem_access(st, Some(rn), None, disp, width, 31, 29, min, false)?;
    Some((lo, hi, nsp))
}

fn arm_apply_wb(st: St, rn: u8, wb: bool, old_fp: i32, off: i32, nsp: i32) -> Option<St> {
    if (rn == 31) & wb {
        st.with_sp(Some(nsp))
    } else if (rn == 29) & wb & (old_fp != 2) {
        let nfp = old_fp.checked_add(off)?;
        if nfp <= 0 {
            Some(st.with_fp(nfp))
        } else {
            None
        }
    } else {
        Some(st)
    }
}

fn arm_add_imm(st: St, w: u32, rd: u8, rn: u8) -> Option<St> {
    let sf = w >> 31 != 0;
    let sub = w & 0x40000000 != 0;
    let sflag = w & 0x20000000 != 0;
    let shift = if w & 0x00400000 != 0 { 12 } else { 0 };
    let imm = (((w >> 10) & 0xfff) << shift) as i32;
    let d = if sub { -imm } else { imm };
    if sflag {
        if (rn == 31) | ((rn == 29) & (st.fp != 2)) {
            None
        } else if rd == 29 {
            Some(st.with_fp(2))
        } else {
            Some(st)
        }
    } else if rn == 31 {
        if !sf {
            None
        } else if rd == 31 {
            st.with_sp(st.sp.checked_add(d))
        } else if rd == 29 {
            let v = st.sp.checked_add(d)?;
            if v <= 0 {
                Some(st.with_fp(v))
            } else {
                None
            }
        } else {
            None
        }
    } else if rd == 31 {
        if sf & (rn == 29) & (st.fp <= 0) {
            st.with_sp(st.fp.checked_add(d))
        } else {
            None
        }
    } else if rn == 29 {
        if st.fp == 2 {
            Some(st)
        } else if (rd == 29) & sf & (st.fp <= 0) {
            let v = st.fp.checked_add(d)?;
            if v <= 0 {
                Some(st.with_fp(v))
            } else {
                None
            }
        } else {
            None
        }
    } else if rd == 29 {
        Some(st.with_fp(2))
    } else {
        Some(st)
    }
}

fn arm_pair_mem(
    st: St,
    lo: i32,
    hi: i32,
    elem: i32,
    ld: bool,
    has29: bool,
    rd: u8,
    rt2: u8,
) -> Option<St> {
    if ld {
        if !has29 {
            return mem_load(st, lo, hi, false, true);
        }
        if lo >= hi {
            return Some(st.with_fp(2));
        }
        if (rd == 29) & (rt2 == 29) {
            return None;
        }
        let (f, o) = if rd == 29 {
            (lo, lo + elem)
        } else {
            (lo + elem, lo)
        };
        let st = mem_load(st, o, o + elem, false, true)?;
        mem_load(st, f, f + elem, true, true)
    } else if has29 & (st.fp != 2) {
        if (elem != 8) | (lo >= hi) | ((rd == 29) & (rt2 == 29)) {
            return None;
        }
        let (f, o) = if rd == 29 { (lo, lo + 8) } else { (lo + 8, lo) };
        let st = mem_store(st, o, o + 8, false, true)?;
        mem_store(st, f, f + 8, true, true)
    } else {
        mem_store(st, lo, hi, false, true)
    }
}

fn arm_pair_op(st: St, w: u32, rd: u8, rn: u8, rt2: u8) -> Option<St> {
    let (off, width, valid) = arm_pair_info(w);
    let md = (w >> 23) & 3;
    let ld = (w >> 22) & 1 != 0;
    let v = (w >> 26) & 1;
    let wb = (md == 1) | (md == 3);
    let old_fp = st.fp;
    let has29 = (v == 0) & ((rd == 29) | (rt2 == 29));
    if (!valid) | (wb & (rn == 29) & has29) {
        return None;
    }
    let (lo, hi, nsp) = arm_wb(st, rn, md, off, width)?;
    let st = arm_pair_mem(st, lo, hi, width / 2, ld, has29, rd, rt2)?;
    arm_apply_wb(st, rn, wb, old_fp, off, nsp)
}

fn arm_single_op(st: St, w: u32, rd: u8, rn: u8, uimm: bool) -> Option<St> {
    let (scale, width, ld, valid) = arm_single_info(w);
    let v = (w >> 26) & 1;
    let md = if uimm { 0 } else { (w >> 10) & 3 };
    let old_fp = st.fp;
    let wb = (md == 1) | (md == 3);
    if (!valid) | (wb & (rn == 29) & (v == 0) & (rd == 29)) {
        return None;
    }
    let off = if uimm {
        (((w >> 10) & 0xfff) << scale) as i32
    } else {
        (((w >> 12) & 0x1ff) as i32) << 23 >> 23
    };
    let (lo, hi, nsp) = arm_wb(st, rn, md, off, width)?;
    let fp = (v == 0) & (rd == 29);
    let st = if ld {
        mem_load(st, lo, hi, fp, true)?
    } else {
        mem_store(st, lo, hi, fp, width == 8)?
    };
    arm_apply_wb(st, rn, wb, old_fp, off, nsp)
}

fn is_arm_reg_alu(w: u32) -> bool {
    let op2 = (w >> 10) & 63;
    let dp2 = (w & 0x7fe00000 == 0x1ac00000)
        & ((op2 == 2) | (op2 == 3) | ((op2 >= 8) & (op2 <= 11)) | ((op2 >= 16) & (op2 <= 23)));
    let dp1 = (w & 0x7fff0000 == 0x5ac00000) & (op2 <= 8);
    (w & 0x1f000000 == 0x0a000000)
        | (w & 0x1f200000 == 0x0b000000)
        | (w & 0x1fe0fc00 == 0x1a000000)
        | (w & 0x3fe00800 == 0x1a800000)
        | dp2
        | dp1
        | (w & 0x7f000000 == 0x1b000000)
        | (w & 0x3fe00410 == 0x3a400000)
}

fn arm_alu_op(st: St, w: u32, rd: u8, rn: u8, rm: u8, rt2: u8) -> Option<St> {
    if (w & 0x3b200c00 == 0x38200800) & (w & 0x00004000 != 0) {
        let (_, _, ld, valid) = arm_single_info(w);
        let gpr = (w >> 26) & 1 == 0;
        let bad = (!valid)
            | (rn == 31)
            | ((st.fp != 2) & ((rn == 29) | (rm == 29) | ((!ld) & gpr & (rd == 29))));
        if bad {
            None
        } else if ld & gpr & (rd == 29) {
            Some(st.with_fp(2))
        } else {
            Some(st)
        }
    } else if (w & 0x1f000000 == 0x10000000) | (w & 0x3b000000 == 0x18000000) {
        let is_adr = w & 0x1f000000 == 0x10000000;
        let is_prfm_lit = (!is_adr) & ((w >> 26) & 1 == 0) & ((w >> 30) & 3 == 3);
        let gpr = is_adr | (((w >> 26) & 1 == 0) & (!is_prfm_lit));
        Some(if gpr & (rd == 29) { st.with_fp(2) } else { st })
    } else if w & 0x1f800000 == 0x12800000 {
        let opc = (w >> 29) & 3;
        if (opc == 1) | ((rd == 29) & (opc == 3) & (st.fp != 2)) {
            None
        } else if rd == 29 {
            Some(st.with_fp(2))
        } else {
            Some(st)
        }
    } else if w & 0x1f800000 == 0x12000000 {
        let bad = (((w >> 29) & 3 != 3) & (rd == 31)) | ((rn == 29) & (st.fp != 2));
        if bad {
            None
        } else if rd == 29 {
            Some(st.with_fp(2))
        } else {
            Some(st)
        }
    } else if w & 0x1f000000 == 0x13000000 {
        let extr = w & 0x00800000 != 0;
        let bfm = (!extr) & ((w >> 29) & 3 == 1);
        let bad = (st.fp != 2) & ((rn == 29) | (extr & (rm == 29)) | (bfm & (rd == 29)));
        if bad {
            None
        } else if rd == 29 {
            Some(st.with_fp(2))
        } else {
            Some(st)
        }
    } else if w & 0x1fe00000 == 0x0b200000 {
        let bad = (rn == 31)
            | ((w & 0x20000000 == 0) & (rd == 31))
            | ((st.fp != 2) & ((rn == 29) | (rm == 29)));
        if bad {
            None
        } else if rd == 29 {
            Some(st.with_fp(2))
        } else {
            Some(st)
        }
    } else if is_arm_reg_alu(w) {
        let reg1 = w & 0x7fff0000 == 0x5ac00000;
        let reg3 = w & 0x7f000000 == 0x1b000000;
        let ccmp = w & 0x3fe00410 == 0x3a400000;
        let bad = (st.fp != 2) & ((rn == 29) | ((!reg1) & (rm == 29)) | (reg3 & (rt2 == 29)));
        if bad {
            None
        } else if (!ccmp) & (rd == 29) {
            Some(st.with_fp(2))
        } else {
            Some(st)
        }
    } else if (w & 0x8e000000 == 0x0e000000)
        | (w & 0xff000000 == 0x9e000000)
        | (w & 0xff000000 == 0xce000000)
    {
        if (st.fp == 2) | ((rn != 29) & (rd != 29)) {
            Some(st)
        } else {
            None
        }
    } else if ((w & 0x3f000000 == 0x08000000) & (w & 0xbfa00000 != 0x08200000))
        | (w & 0x3e000000 == 0x0c000000)
        | ((w & 0x3f200c00 == 0x38200000)
            & ((((w >> 12) & 15) <= 8) | ((w & 0x00fffc00) == 0x00a0c000)))
    {
        let ok = (rn != 31) & ((st.fp == 2) | ((rn != 29) & (rd != 29) & (rm != 29) & (rt2 != 29)));
        if ok {
            Some(st)
        } else {
            None
        }
    } else {
        None
    }
}

pub fn step_arm(tail: &[u8], st: St) -> Option<(St, bool, Option<usize>)> {
    let w = read_u32(tail, 0)?;
    let p = st.pos;
    let is_ret = (w == 0xd65f03c0) | (w == 0xd65f0bff) | (w == 0xd65f0fff);
    if is_ret {
        return if (st.sp == 0) & (st.fp == 1) {
            Some((st, false, None))
        } else {
            None
        };
    }
    if (w & 0xffe0001f == 0xd4200000) | (w & 0xffff0000 == 0) {
        return Some((st, false, None));
    }
    let st = St {
        pos: p.checked_add(4)?,
        ..st
    };
    let rd = (w & 31) as u8;
    let rn = ((w >> 5) & 31) as u8;
    let rm = ((w >> 16) & 31) as u8;
    let rt2 = ((w >> 10) & 31) as u8;
    if w & 0xfc000000 == 0x14000000 {
        return Some((st, false, Some(aarch64::target(w, p as u64)? as usize)));
    }
    if w & 0xfc000000 == 0x94000000 {
        return Some((St { called: true, ..st }, true, None));
    }
    let is_cbz = w & 0x7c000000 == 0x34000000;
    if (w & 0xff000010 == 0x54000000) | is_cbz {
        if is_cbz & (rd == 29) & (st.fp != 2) {
            return None;
        }
        return Some((st, true, Some(aarch64::target(w, p as u64)? as usize)));
    }
    let next = if (w & 0xfffff01f == 0xd503201f) | (w & 0xfffff01f == 0xd503301f) {
        Some(st)
    } else if w & 0x1f800000 == 0x11000000 {
        arm_add_imm(st, w, rd, rn)
    } else if w & 0x3a000000 == 0x28000000 {
        arm_pair_op(st, w, rd, rn, rt2)
    } else if w & 0x3b000000 == 0x39000000 {
        arm_single_op(st, w, rd, rn, true)
    } else if (w & 0x3b200000 == 0x38000000) & (((w >> 10) & 3) != 2) {
        arm_single_op(st, w, rd, rn, false)
    } else {
        arm_alu_op(st, w, rd, rn, rm, rt2)
    }?;
    Some((next, true, None))
}

fn push_target(
    pos: usize,
    st: St,
    code_len: usize,
    work: &mut [St; 32],
    seen: &mut [St; 64],
    wl: &mut usize,
    sl: &mut usize,
) -> bool {
    if pos >= code_len {
        return false;
    }
    let ns = St { pos, ..st };
    let mut k = 0;
    while k < *sl {
        let Some(x) = seen.get_mut(k) else {
            return false;
        };
        if x.pos == pos {
            if (x.sp != ns.sp) | (x.fp != ns.fp) | (x.saved != ns.saved) {
                return false;
            }
            if x.called | (!ns.called) {
                return true;
            }
            x.called = true;
            let Some(w_slot) = work.get_mut(*wl) else {
                return false;
            };
            *w_slot = ns;
            *wl += 1;
            return true;
        }
        k += 1;
    }
    let Some(s_slot) = seen.get_mut(*sl) else {
        return false;
    };
    let Some(w_slot) = work.get_mut(*wl) else {
        return false;
    };
    *s_slot = ns;
    *w_slot = ns;
    *sl += 1;
    *wl += 1;
    true
}

fn entry_start(code: &[u8], entry: usize, arm: bool) -> Option<usize> {
    let h = code.get(entry..)?;
    if h.is_empty() {
        return None;
    }
    let skip = if !arm {
        if read_u32(h, 0) == Some(0xfa1e0ff3) {
            4
        } else {
            0
        }
    } else {
        0
    };
    entry.checked_add(skip)
}

fn step_one(tail: &[u8], st: St, arm: bool) -> Option<(St, bool, Option<usize>)> {
    if arm {
        step_arm(tail, st)
    } else {
        step_x86(tail, st)
    }
}

pub fn register_only(code: &[u8], entry: usize, arm: bool) -> bool {
    let Some(start) = entry_start(code, entry, arm) else {
        return false;
    };
    let z = St {
        pos: start,
        sp: 0,
        fp: 1,
        saved: 0,
        called: false,
    };
    let (mut work, mut seen, mut wl, mut sl, mut n) = ([z; 32], [z; 64], 1usize, 1usize, 0usize);
    let (mut st, mut cont) = (z, false);
    loop {
        if !cont {
            if wl == 0 {
                return true;
            }
            wl -= 1;
            let Some(&init) = work.get(wl) else {
                return false;
            };
            st = init;
        }
        if n >= 256 {
            return false;
        }
        n += 1;
        let Some(tail) = code.get(st.pos..) else {
            return false;
        };
        if tail.is_empty() {
            return false;
        }
        let Some((next, c, tgt)) = step_one(tail, st, arm) else {
            return false;
        };
        st = next;
        cont = c;
        if let Some(pos) = tgt {
            if !push_target(pos, st, code.len(), &mut work, &mut seen, &mut wl, &mut sl) {
                return false;
            }
        }
    }
}

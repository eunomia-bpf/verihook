#![forbid(unsafe_code)]
//! Decode supported instruction lengths and relocate complete instruction windows.
//! A successful decode describes the layout needed for relocation. It does not
//! certify that every operand or prefix combination is legal on the host.

macro_rules! any_opcode {
    ($op:expr, $($pat:pat_param)|+) => { $(matches!($op, $pat))|+ };
}
macro_rules! check {
    ($ok:expr, $err:expr) => {
        if !$ok {
            return Err($err);
        }
    };
}

use super::{delta, window, write, Error, Result};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relative {
    None,
    Rip,
    Call,
    Jump,
    Cond(u8),
}

#[derive(Clone, Copy, Debug)]
pub struct Instruction {
    pub len: usize,
    /// Byte offset of the relative operand from the start of the instruction.
    pub displacement: usize,
    /// Relative operand size in bytes, zero when no displacement needs relocation.
    pub width: usize,
    pub relative: Relative,
    /// Stop extending a patch window past an unconditional transfer.
    pub terminal: bool,
}

#[derive(Clone, Copy)]
pub(crate) struct ModRm {
    pub mb: u8,
    pub sib: u8,
    pub disp: i32,
    pub ioff: usize,
}

#[derive(Clone, Copy)]
pub(crate) struct Meta {
    pub ins: Instruction,
    pub op: u8,
    pub map: u8,
    pub rex: u8,
    pub vvvv: u8,
    pub vex: u8,
    pub flags: u8,
    pub modrm: Option<ModRm>,
}

fn byte(bytes: &[u8], pos: &mut usize) -> Result<u8> {
    check!(*pos < 15, Error::Unsupported);
    let val = *bytes.get(*pos).ok_or(Error::Invalid)?;
    *pos += 1;
    Ok(val)
}

fn read_disp(bytes: &[u8], off: usize, len: usize) -> Result<i32> {
    if len == 0 {
        return Ok(0);
    }
    if len == 1 {
        return Ok(*bytes.get(off).ok_or(Error::Invalid)? as i8 as i32);
    }
    let b0 = *bytes.get(off).ok_or(Error::Invalid)? as u32;
    let b1 = *bytes.get(off + 1).ok_or(Error::Invalid)? as u32;
    let b2 = *bytes.get(off + 2).ok_or(Error::Invalid)? as u32;
    let b3 = *bytes.get(off + 3).ok_or(Error::Invalid)? as u32;
    Ok((b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)) as i32)
}

/// Length decoding uses an allowlist; unknown/reserved maps and XOP are rejected.
pub fn decode(bytes: &[u8]) -> Result<Instruction> {
    Ok(decode_meta(bytes, false)?.ins)
}

pub(crate) fn decode_meta(bytes: &[u8], allow_lock: bool) -> Result<Meta> {
    let mut pos = 0;
    let (mut op, flags, mut rex) = prefixes(bytes, &mut pos, allow_lock)?;
    let (op16, addr32) = (flags & 4 != 0, flags & 8 != 0);
    let (mut rexw, mut map, mut vex, mut vvvv, mut broadcast) = (rex & 8 != 0, 0, 0, 0, false);
    match op {
        0x0f => {
            map = 1;
            op = byte(bytes, &mut pos)?;
            if op == 0x38 || op == 0x3a {
                (map, op) = (if op == 0x38 { 2 } else { 3 }, byte(bytes, &mut pos)?);
            }
        }
        0xc5 => {
            let vex1 = byte(bytes, &mut pos)?;
            (map, vex, rex, vvvv, op) = (
                1,
                1,
                (!vex1 >> 5) & 4,
                (!vex1 >> 3) & 15,
                byte(bytes, &mut pos)?,
            );
        }
        0xc4 => {
            let (vex1, vex2) = (byte(bytes, &mut pos)?, byte(bytes, &mut pos)?);
            (map, vex, rexw, rex, vvvv, op) = (
                vex1 & 31,
                1,
                vex2 & 128 != 0,
                ((!vex1 >> 5) & 7) | ((vex2 >> 4) & 8),
                (!vex2 >> 3) & 15,
                byte(bytes, &mut pos)?,
            );
        }
        0x62 => {
            let (evex1, evex2, evex3) = (
                byte(bytes, &mut pos)?,
                byte(bytes, &mut pos)?,
                byte(bytes, &mut pos)?,
            );
            check!(
                evex1 & 12 == 0 && evex2 & 4 != 0 && evex3 & 0x60 != 0x60,
                Error::Unsupported
            );
            (map, vex, broadcast, rexw, rex, vvvv, op) = (
                evex1 & 7,
                2,
                evex2 == 0x7d && evex3 & 0x10 == 0,
                evex2 & 128 != 0,
                ((!evex1 >> 5) & 7) | ((evex2 >> 4) & 8),
                ((!evex2 >> 3) & 15) | ((!evex3 & 8) << 1),
                byte(bytes, &mut pos)?,
            );
        }
        _ => {}
    }
    let os = if op16 && !rexw { 2 } else { 4 };
    let (insn, has_modrm, imm) = operands(op, map, os, addr32, rexw, vex != 0, broadcast)?;
    let (insn, imm, raw) = if has_modrm {
        let (insn, imm, raw_modrm) =
            addressing(bytes, &mut pos, (map, op), (os, addr32), insn, imm)?;
        (insn, imm, Some(raw_modrm))
    } else {
        (insn, imm, None)
    };
    let ins = finish(insn, pos, imm, map, bytes.len())?;
    let modrm = match raw {
        Some((mb, sib, doff, dlen, ioff)) => Some(ModRm {
            mb,
            sib,
            disp: read_disp(bytes, doff, dlen)?,
            ioff,
        }),
        None => None,
    };
    Ok(Meta {
        ins,
        op,
        map,
        rex,
        vvvv,
        vex,
        flags,
        modrm,
    })
}

fn finish(
    mut insn: Instruction,
    mut pos: usize,
    imm: usize,
    map: u8,
    available: usize,
) -> Result<Instruction> {
    if matches!(
        insn.relative,
        Relative::Call | Relative::Jump | Relative::Cond(_)
    ) {
        // Operand-size-prefixed rel32 and branch-hint prefixes need separate rewrite rules.
        let opcode_len = if imm == 1 || map == 0 { 1 } else { 2 };
        check!(pos == opcode_len, Error::Unsupported);
        (insn.displacement, insn.width) = (pos, imm);
    }
    pos += imm;
    check!(pos != 0 && pos <= 15, Error::Unsupported);
    check!(pos <= available, Error::Invalid);
    insn.len = pos;
    Ok(insn)
}

fn operands(
    op: u8,
    map: u8,
    os: usize,
    addr32: bool,
    rexw: bool,
    vector: bool,
    broadcast: bool,
) -> Result<(Instruction, bool, usize)> {
    let (mut modrm, mut imm) = (false, 0);
    let mut insn = Instruction {
        len: 0,
        displacement: 0,
        width: 0,
        relative: Relative::None,
        terminal: false,
    };
    if map == 0 {
        match op {
            _ if op <= 0x3f && op & 7 <= 3 => modrm = true,
            0x04 | 0x0c | 0x14 | 0x1c | 0x24 | 0x2c | 0x34 | 0x3c => imm = 1,
            0x05 | 0x0d | 0x15 | 0x1d | 0x25 | 0x2d | 0x35 | 0x3d => imm = os,
            _ if plain(op) => {}
            0x63 | 0x8d | 0x8f | 0xfe | 0xff | 0xf6 | 0xf7 => modrm = true,
            0x68 => imm = os,
            0x69 | 0x81 | 0xc7 => (modrm, imm) = (true, os),
            0x6a | 0xa8 | 0xb0..=0xb7 => imm = 1,
            0x6b | 0x80 | 0x83 | 0xc0 | 0xc1 | 0xc6 => (modrm, imm) = (true, 1),
            0x70..=0x7f => (insn.relative, imm) = (Relative::Cond(op & 15), 1),
            0xa0..=0xa3 => imm = if addr32 { 4 } else { 8 },
            0xa9 => imm = os,
            0xb8..=0xbf => imm = if rexw { 8 } else { os },
            0xc2 => (imm, insn.terminal) = (2, true),
            0xc3 => insn.terminal = true,
            0xe8 => (insn.relative, imm) = (Relative::Call, 4),
            0xe9 | 0xeb => {
                (insn.relative, imm, insn.terminal) =
                    (Relative::Jump, if op == 0xeb { 1 } else { 4 }, true)
            }
            0x84..=0x8b | 0xd0..=0xd3 => modrm = true,
            _ => return Err(Error::Unsupported),
        }
    } else if map == 1 && !vector && op & 0xf0 == 0x80 {
        (insn.relative, imm) = (Relative::Cond(op & 15), 4);
    } else if map == 1 {
        match op {
            0x31 | 0x32 | 0x33 | 0xa0 | 0xa1 | 0xa2 | 0xa8 | 0xa9 | 0xc8..=0xcf if !vector => {}
            0x77 => {}
            _ if extended(op) => {
                modrm = true;
                if matches!(op, 0x70..=0x73 | 0xa4 | 0xac | 0xba | 0xc2 | 0xc4..=0xc6) {
                    imm = 1;
                }
                // AMD immediate forms of EXTRQ/INSERTQ are not ordinary ModRM instructions.
                check!(!matches!(op, 0x78 | 0x79), Error::Unsupported);
            }
            _ => return Err(Error::Unsupported),
        }
    } else if map == 2 || map == 3 {
        // Only well-understood SSE/AVX maps; newer/reserved opcode spaces fail closed.
        let known = if map == 2 {
            any_opcode!(op, 0x00..=0x0b | 0x17 | 0x1c..=0x1e | 0x20..=0x25 | 0x28..=0x2b | 0x30..=0x35 | 0x37..=0x41 | 0x58 | 0xdb..=0xdf | 0xf0..=0xf7)
        } else {
            any_opcode!(op, 0x08..=0x0f | 0x14..=0x17 | 0x20..=0x22 | 0x40..=0x42 | 0x44 | 0x60..=0x63 | 0xcc | 0xdf)
        };
        // EVEX.66.0F38.W0 7A broadcasts a byte from a general register.
        check!(
            known || (broadcast && map == 2 && op == 0x7a),
            Error::Unsupported
        );
        (modrm, imm) = (true, if map == 3 { 1 } else { 0 });
    } else {
        return Err(Error::Unsupported);
    }
    Ok((insn, modrm, imm))
}

/// Resolve a signed displacement relative to the end of the instruction.
/// Supply the same instruction bytes that produced the decoded layout.
pub fn target(bytes: &[u8], pc: u64, insn: Instruction) -> Result<u64> {
    let disp_bytes = bytes
        .get(
            insn.displacement
                ..insn
                    .displacement
                    .checked_add(insn.width)
                    .ok_or(Error::Range)?,
        )
        .ok_or(Error::Invalid)?;
    let value = match insn.width {
        1 => *disp_bytes.first().ok_or(Error::Invalid)? as i8 as i64,
        4 => i32::from_le_bytes(disp_bytes.try_into().map_err(|_| Error::Invalid)?) as i64,
        _ => return Err(Error::Invalid),
    };
    Ok(pc.wrapping_add(insn.len as u64).wrapping_add(value as u64))
}

/// The first `len` bytes replace `consumed` input bytes. Short branches
/// can widen, so the two lengths need not agree.
#[derive(Clone)]
pub struct Block {
    pub bytes: [u8; 256],
    pub len: usize,
    pub consumed: usize,
}

// Corresponding instruction starts in the input and output byte streams.
#[derive(Clone, Copy)]
struct Step(usize, usize);

/// Expand short branches and remap internal branches only to original boundaries.
pub fn relocate(src: &[u8], pc: u64, dst: u64, minimum: usize) -> Result<Block> {
    if minimum == 0 {
        return Ok(Block {
            bytes: [0; 256],
            len: 0,
            consumed: 0,
        });
    }
    let mut plan = [Step(0, 0); 32];
    let (count, consumed, len) = layout(src, minimum, &mut plan)?;
    // Reserve five bytes for the jump back to the unmodified code.
    check!(len <= 251, Error::Capacity);
    super::validator::trailing(src, pc, consumed)?;
    let mut block = Block {
        bytes: [0; 256],
        len,
        consumed,
    };
    let steps = plan.get(..count).ok_or(Error::Capacity)?;
    let mut idx = 0;
    loop {
        emit(
            src,
            pc,
            dst,
            &mut block,
            steps,
            *steps.get(idx).ok_or(Error::Invalid)?,
        )?;
        idx += 1;
        if idx == count {
            return Ok(block);
        }
    }
}

fn boundary(steps: &[Step], offset: u64) -> Result<usize> {
    for &Step(old, new) in steps {
        if old as u64 == offset {
            return Ok(new);
        }
    }
    Err(Error::Unsupported)
}

fn emit(
    src: &[u8],
    pc: u64,
    dst: u64,
    block: &mut Block,
    steps: &[Step],
    Step(src_pos, dst_pos): Step,
) -> Result<()> {
    let insn = decode(src.get(src_pos..).ok_or(Error::Invalid)?)?;
    let len = expanded(insn);
    write(&mut block.bytes, dst_pos, window(src, src_pos, insn.len)?)?;
    if insn.relative != Relative::None {
        let mut dest = target(
            src.get(src_pos..).ok_or(Error::Invalid)?,
            pc.wrapping_add(src_pos as u64),
            insn,
        )?;
        if dest >= pc && dest < pc.wrapping_add(block.consumed as u64) {
            check!(insn.relative != Relative::Rip, Error::Unsupported);
            dest = dst.wrapping_add(boundary(steps, dest - pc)? as u64);
        }
        let displacement = if insn.width == 1 {
            match insn.relative {
                Relative::Jump => {
                    write(&mut block.bytes, dst_pos, &[0xe9])?;
                    1
                }
                Relative::Cond(cond) => {
                    write(&mut block.bytes, dst_pos, &[0x0f, 0x80 | cond])?;
                    2
                }
                _ => return Err(Error::Unsupported),
            }
        } else {
            insn.displacement
        };
        let rel32 = delta(
            dest,
            dst.wrapping_add(dst_pos as u64).wrapping_add(len as u64),
            32,
        )? as i32;
        write(
            &mut block.bytes,
            dst_pos + displacement,
            &rel32.to_le_bytes(),
        )?;
    }
    Ok(())
}

fn expanded(insn: Instruction) -> usize {
    match (insn.relative, insn.width) {
        (Relative::Jump, 1) => 5,
        (Relative::Cond(_), 1) => 6,
        _ => insn.len,
    }
}

fn layout(src: &[u8], minimum: usize, plan: &mut [Step; 32]) -> Result<(usize, usize, usize)> {
    let (mut count, mut pos, mut out) = (0, 0, 0);
    loop {
        check!(count < 32, Error::Capacity);
        let insn = decode(src.get(pos..).ok_or(Error::Invalid)?)?;
        plan[count] = Step(pos, out);
        (count, pos, out) = (count + 1, pos + insn.len, out + expanded(insn));
        if pos >= minimum {
            break;
        }
        check!(!insn.terminal, Error::Unsupported);
    }
    Ok((count, pos, out))
}

pub use super::validator::x86 as validate;

fn prefixes(bytes: &[u8], pos: &mut usize, allow_lock: bool) -> Result<(u8, u8, u8)> {
    let (mut seen, mut rex) = (0u8, 0u8);
    loop {
        let op = byte(bytes, pos)?;
        let (group, conflict) = match op {
            0xf0 if allow_lock => (64, 65),
            0xf0 => return Err(Error::Unsupported),
            0xf2 | 0xf3 => (1, 65),
            0x26 | 0x2e | 0x36 | 0x3e | 0x64 | 0x65 => (2, 2),
            0x66 => (4, 4),
            0x67 => (8, 8),
            0x40..=0x4f => {
                rex = op;
                let rex_bit = if op >= 0x48 { 32 } else { 16 };
                (rex_bit, rex_bit)
            }
            0xc4 | 0xc5 | 0x62 if seen & 0x75 != 0 => return Err(Error::Unsupported),
            _ => return Ok((op, seen, rex)),
        };
        // A REX prefix must be last. Accept at most one prefix per group.
        check!(seen & 48 == 0 && seen & conflict == 0, Error::Unsupported);
        seen |= group;
    }
}

#[allow(clippy::type_complexity)]
fn addressing(
    bytes: &[u8],
    pos: &mut usize,
    (map, op): (u8, u8),
    (os, addr32): (usize, bool),
    mut insn: Instruction,
    mut imm: usize,
) -> Result<(Instruction, usize, (u8, u8, usize, usize, usize))> {
    let modrm_byte = byte(bytes, pos)?;
    check!(
        !((map == 2) & (op == 0x7a) & (modrm_byte < 0xc0)),
        Error::Unsupported
    );
    let ext = (modrm_byte >> 3) & 7;
    check!(
        !((map == 1) & (op == 0x1f) & (ext != 0)),
        Error::Unsupported
    );
    if map == 0 {
        // Copying FF /2 or /3 would push the trampoline PC as the return link.
        check!(
            !((op == 0xff) & (modrm_byte & 0x30 == 0x10)),
            Error::Unsupported
        );
        let bad = (any_opcode!(op, 0x8f | 0xc6 | 0xc7) & (ext != 0))
            | ((op == 0x8d) & (modrm_byte >= 0xc0))
            | ((op == 0xfe) & (ext > 1))
            | ((op == 0xff) & ((ext == 7) | ((ext == 5) & (modrm_byte >= 0xc0))));
        check!(!bad, Error::Unsupported);
        if (op == 0xf6 || op == 0xf7) && ext <= 1 {
            imm = if op == 0xf6 { 1 } else { os };
        }
        if op == 0xff && matches!(ext, 4 | 5) {
            insn.terminal = true;
        }
    }
    let (mode, rm, mut disp, mut sib) = (modrm_byte >> 6, modrm_byte & 7, 0, 0u8);
    if mode != 3 && rm == 4 {
        sib = byte(bytes, pos)?;
        if mode == 0 && sib & 7 == 5 {
            disp = 4;
        }
    }
    if mode == 0 && rm == 5 {
        disp = 4;
        // Address-size override uses EIP-relative addressing in long mode too.
        check!(!addr32, Error::Unsupported);
        (insn.relative, insn.displacement, insn.width) = (Relative::Rip, *pos, 4);
    }
    disp = match mode {
        1 => 1,
        2 => 4,
        _ => disp,
    };
    let doff = *pos;
    *pos += disp;
    Ok((insn, imm, (modrm_byte, sib, doff, disp, *pos)))
}

fn plain(op: u8) -> bool {
    any_opcode!(op, 0x50..=0x5f | 0x90 | 0x98 | 0x99 | 0x9b..=0x9f | 0xa4..=0xa7 | 0xaa..=0xaf | 0xc9 | 0xf5 | 0xf8..=0xfd)
}

fn extended(op: u8) -> bool {
    any_opcode!(op, 0x10..=0x1f | 0x28..=0x2f | 0x40..=0x76 | 0x78..=0x7f | 0x90..=0x9f | 0xa3..=0xa7 | 0xab..=0xc7 | 0xd0..=0xff)
}

#![forbid(unsafe_code)]
use super::{
    window,
    x86::{self, Block, Relative},
    Error, Result,
};

/// Check the linear fall-through after the stolen instructions. Only a
/// recursive call may re-enter at the published entry. Stop at the first
/// terminal or undecodable instruction, without guessing new boundaries.
pub(super) fn trailing(src: &[u8], pc: u64, consumed: usize) -> Result<()> {
    let mut pos = consumed;
    while let Some(tail) = src.get(pos..) {
        let Ok(insn) = x86::decode(tail) else {
            break;
        };
        if insn.relative != Relative::None {
            let dest = x86::target(tail, pc.wrapping_add(pos as u64), insn)?;
            if dest.wrapping_sub(pc) < consumed as u64
                && !(dest == pc && insn.relative == Relative::Call)
            {
                return Err(Error::Unsupported);
            }
        }
        if insn.terminal {
            break;
        }
        pos += insn.len;
    }
    Ok(())
}

/// Re-decode both streams and independently resolve every PC-relative target.
pub fn x86(src: &[u8], pc: u64, dst: u64, block: &Block) -> Result<()> {
    if block.consumed == 0
        || block.len == 0
        || block.consumed > src.len()
        || block.len > block.bytes.len()
    {
        return Err(Error::Validation);
    }
    if pc.checked_add(block.consumed as u64).is_none()
        || dst.checked_add(block.len as u64).is_none()
    {
        return Err(Error::Range);
    }
    // Require the canonical expansion before independently checking its targets.
    let expected = x86::relocate(src, pc, dst, block.consumed)?;
    if expected.len != block.len || expected.consumed != block.consumed {
        return Err(Error::Validation);
    }
    if window(&expected.bytes, 0, block.len)? != window(&block.bytes, 0, block.len)? {
        return Err(Error::Validation);
    }
    stream(src, pc, dst, block)
}

fn stream(src: &[u8], pc: u64, dst: u64, block: &Block) -> Result<()> {
    let (mut src_pos, mut dst_pos) = (0, 0);
    loop {
        let orig = x86::decode(src.get(src_pos..).ok_or(Error::Invalid)?)?;
        let reloc = x86::decode(
            block
                .bytes
                .get(dst_pos..block.len)
                .ok_or(Error::Validation)?,
        )?;
        if orig.relative != reloc.relative
            || (orig.terminal && src_pos + orig.len != block.consumed)
            || (orig.width == 1 && reloc.width != 4)
        {
            return Err(Error::Validation);
        }
        compare(src, block, src_pos, dst_pos, orig, reloc)?;
        if orig.relative != Relative::None {
            let old = x86::target(
                src.get(src_pos..).ok_or(Error::Validation)?,
                pc.wrapping_add(src_pos as u64),
                orig,
            )?;
            let new = x86::target(
                block.bytes.get(dst_pos..).ok_or(Error::Validation)?,
                dst.wrapping_add(dst_pos as u64),
                reloc,
            )?;
            let expected = if old >= pc && old < pc.wrapping_add(block.consumed as u64) {
                remap(src, block, pc, dst, old, orig.relative == Relative::Rip)?
            } else {
                old
            };
            check_target(new, expected, dst + (dst_pos + reloc.len) as u64)?;
        }
        src_pos += orig.len;
        dst_pos += reloc.len;
        if src_pos >= block.consumed {
            break;
        }
    }
    if src_pos != block.consumed || dst_pos != block.len {
        return Err(Error::Validation);
    }
    Ok(())
}

fn remap(src: &[u8], block: &Block, pc: u64, dst: u64, old: u64, rip: bool) -> Result<u64> {
    let (mut src_pos, mut dst_pos) = (0, 0);
    while pc.wrapping_add(src_pos as u64) < old {
        src_pos += x86::decode(src.get(src_pos..).ok_or(Error::Validation)?)?.len;
        dst_pos += x86::decode(
            block
                .bytes
                .get(dst_pos..block.len)
                .ok_or(Error::Validation)?,
        )?
        .len;
    }
    if pc.wrapping_add(src_pos as u64) != old || rip {
        return Err(Error::Validation);
    }
    Ok(dst.wrapping_add(dst_pos as u64))
}

fn check_target(new: u64, expected: u64, next: u64) -> Result<()> {
    if new != expected || super::delta(expected, next, 32).is_err() {
        return Err(Error::Validation);
    }
    Ok(())
}

fn compare(
    src: &[u8],
    block: &Block,
    src_pos: usize,
    dst_pos: usize,
    orig: x86::Instruction,
    reloc: x86::Instruction,
) -> Result<()> {
    if orig.width == reloc.width && orig.len == reloc.len {
        let left = window(src, src_pos, orig.len)?;
        let right = window(&block.bytes, dst_pos, reloc.len)?;
        let end = orig.displacement + orig.width;
        if left.get(..orig.displacement) != right.get(..orig.displacement)
            || left.get(end..) != right.get(end..)
        {
            return Err(Error::Validation);
        }
    } else if orig.width != 1
        || reloc.width != 4
        || !matches!(orig.relative, Relative::Jump | Relative::Cond(_))
    {
        return Err(Error::Validation);
    }
    Ok(())
}

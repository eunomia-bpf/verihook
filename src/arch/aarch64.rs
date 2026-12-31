#![forbid(unsafe_code)]
use super::{delta, Error, Result};

/// Number of words skipped before patching and whether LR has been signed.
pub fn landing(words: [u32; 3]) -> Result<(usize, bool)> {
    let mut pac = false;
    for (skip, word) in words.into_iter().enumerate() {
        match word {
            0xd503241f | 0xd503245f | 0xd503249f | 0xd50324df => (),
            0xd503233f if !pac => pac = true,
            0xd503233f | 0xd503237f => return Err(Error::Unsupported),
            _ => return Ok((skip, pac)),
        }
    }
    Err(Error::Unsupported)
}

fn signed(value: u32, bits: u32) -> i64 {
    ((value as i64) << (64 - bits)) >> (64 - bits)
}

/// (immediate mask, immediate shift, signed width, address scale).
fn class(word: u32) -> Option<(u32, u32, u32, u32)> {
    if word & 0x7c000000 == 0x14000000 {
        Some((0x03ffffff, 0, 26, 2))
    } else if word & 0xff000000 == 0x54000000
        || word & 0x7e000000 == 0x34000000
        || word & 0x3b000000 == 0x18000000
    {
        Some((0x00ffffe0, 5, 19, 2))
    } else if word & 0x7e000000 == 0x36000000 {
        Some((0x0007ffe0, 5, 14, 2))
    } else {
        None
    }
}

pub fn target(word: u32, pc: u64) -> Option<u64> {
    if word & 0x1f000000 == 0x10000000 {
        let imm = ((word >> 5) & 0x7ffff) << 2 | ((word >> 29) & 3);
        let page = word & 0x80000000 != 0;
        Some(
            (if page { pc & !4095 } else { pc })
                .wrapping_add((signed(imm, 21) << if page { 12 } else { 0 }) as u64),
        )
    } else {
        class(word).map(|(mask, shift, bits, scale)| {
            pc.wrapping_add((signed((word & mask) >> shift, bits) << scale) as u64)
        })
    }
}

pub fn relocate(word: u32, pc: u64, dst: u64) -> Result<u32> {
    if pc & 3 != 0 || dst & 3 != 0 {
        return Err(Error::Invalid);
    }
    let Some(dest) = target(word, pc) else {
        // Exclusive accesses may depend on nearby instructions and the exclusive monitor.
        if word & 0x3f000000 == 0x08000000 || word & 0xffff0000 == 0 {
            return Err(Error::Unsupported);
        }
        return Ok(word);
    };
    if word & 0x1f000000 == 0x10000000 {
        let page = word & 0x80000000 != 0;
        let disp = if page {
            delta(dest >> 12, dst >> 12, 21)?
        } else {
            delta(dest, dst, 21)?
        } as u32;
        Ok((word & !0x60ffffe0) | ((disp & 3) << 29) | (((disp >> 2) & 0x7ffff) << 5))
    } else {
        let (mask, shift, bits, scale) = class(word).ok_or(Error::Unsupported)?;
        let disp = delta(dest, dst, bits + scale)?;
        if disp & ((1 << scale) - 1) != 0 {
            return Err(Error::Range);
        }
        Ok((word & !mask) | (((disp >> scale) as u32) << shift & mask))
    }
}

pub fn validate(old: u32, new: u32, pc: u64, dst: u64) -> Result<()> {
    if (pc | dst) & 3 != 0 || old & 0x3f000000 == 0x08000000 || old & 0xffff0000 == 0 {
        return Err(Error::Validation);
    }
    let mask = if old & 0x1f000000 == 0x10000000 {
        0x60ffffe0
    } else {
        class(old).map(|info| info.0).unwrap_or(0)
    };
    if old & !mask != new & !mask || target(old, pc) != target(new, dst) {
        return Err(Error::Validation);
    }
    Ok(())
}

pub fn branch(pc: u64, dst: u64) -> Result<u32> {
    relocate(0x14000000, dst, pc)
}

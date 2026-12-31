#![forbid(unsafe_code)]
//! Caller-owned, unreachable five-byte pre-entry padding, followed by one aligned instruction.
use super::{x86, Error, Result};
pub const JUMP: u16 = u16::from_le_bytes([0xeb, 0xf9]);

pub fn validate(before: &[u8], entry: &[u8], pc: u64) -> Result<()> {
    if before.len() != 5 || !before.iter().all(|byte| matches!(byte, 0x90 | 0xcc)) || pc & 1 != 0 {
        return Err(Error::Unsupported);
    }
    let insn = x86::decode(entry)?;
    if insn.len != 2 || insn.relative != x86::Relative::None || insn.terminal {
        return Err(Error::Unsupported);
    }
    Ok(())
}

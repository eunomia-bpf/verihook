#![forbid(unsafe_code)]
//! Caller-owned, unreachable five-byte pre-entry padding, followed by one aligned instruction.
use super::{x86, Error, Result};
pub const JUMP: u16 = u16::from_le_bytes([0xeb, 0xf9]);

pub fn validate(before: &[u8], entry: &[u8], pc: u64) -> Result<()> {
    if before.len() != 5 || !before.iter().all(|byte| matches!(byte, 0x90 | 0xcc)) || pc & 1 != 0 {
        return Err(Error::Unsupported);
    }
    let meta = x86::decode_meta(entry, false)?;
    // POPF can set TF and STI can defer interrupts. Neither may have the
    // trampoline's return jump as its next instruction.
    if meta.map == 0 && (meta.op == 0x9d || meta.op == 0xfb) {
        return Err(Error::Unsupported);
    }
    let insn = meta.ins;
    if insn.len != 2 || insn.relative != x86::Relative::None || insn.terminal {
        return Err(Error::Unsupported);
    }
    Ok(())
}

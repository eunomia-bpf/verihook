//! Fixed callback GOT stubs; no target instruction is copied or modified.
use super::{aarch64, window, write, x86, Error, Result};

const X86: [u8; 16] = [
    0xf3, 0x0f, 0x1e, 0xfa, 0x48, 0x8d, 0xa4, 0x24, 0x80, 0xff, 0xff, 0xff, 0x41, 0x53, 0x49, 0xbb,
];
// One little-endian instruction per line. The two literal loads read
// the site and dispatch addresses appended at offsets 32 and 40.
const ARM: [u8; 32] = *b"\
    \xdf\x24\x03\xd5\
    \xff\x83\x00\xd1\
    \xf0\x47\x00\xa9\
    \xfe\x0b\x00\xf9\
    \x90\x00\x00\x58\
    \xb1\x00\x00\x58\
    \x20\x02\x1f\xd6\
    \x1f\x20\x03\xd5";
const TAIL: [u8; 12] = *b"\xdf\x24\x03\xd5\xf0\x47\x40\xa9\xff\x83\x00\x91";

/// Build a full-register entry stub. Arm branches from the tail directly
/// to `target`. Intel reaches its continuation through the dispatcher.
pub fn build(machine: u16, pc: u64, site: u64, dispatch: u64, target: u64) -> Result<[u8; 80]> {
    let mut buf = [0; 80];
    match machine {
        62 => {
            write(&mut buf, 0, &X86)?;
            write(&mut buf, 16, &site.to_le_bytes())?;
            write(&mut buf, 24, &[0xff, 0x25, 0, 0, 0, 0])?;
            write(&mut buf, 30, &dispatch.to_le_bytes())?;
        }
        183 => {
            write(&mut buf, 0, &ARM)?;
            write(&mut buf, 32, &site.to_le_bytes())?;
            write(&mut buf, 40, &dispatch.to_le_bytes())?;
            write(&mut buf, 64, &TAIL)?;
            write(
                &mut buf,
                76,
                &aarch64::branch(pc.wrapping_add(76), target)?.to_le_bytes(),
            )?;
        }
        _ => return Err(Error::Unsupported),
    }
    validate(machine, pc, site, dispatch, target, &buf)?;
    Ok(buf)
}

pub fn validate(
    machine: u16,
    pc: u64,
    site: u64,
    dispatch: u64,
    target: u64,
    bytes: &[u8],
) -> Result<()> {
    if machine == 62 {
        if window(bytes, 0, 16)? != X86
            || window(bytes, 16, 8)? != site.to_le_bytes()
            || window(bytes, 24, 6)? != [0xff, 0x25, 0, 0, 0, 0]
            || window(bytes, 30, 8)? != dispatch.to_le_bytes()
        {
            return Err(Error::Validation);
        }
        instructions(bytes)?;
    } else if machine == 183 {
        if window(bytes, 0, 32)? != ARM
            || window(bytes, 32, 8)? != site.to_le_bytes()
            || window(bytes, 40, 8)? != dispatch.to_le_bytes()
            || window(bytes, 64, 12)? != TAIL
        {
            return Err(Error::Validation);
        }
        let branch = u32::from_le_bytes(
            window(bytes, 76, 4)?
                .try_into()
                .map_err(|_| Error::Invalid)?,
        );
        if branch & 0xfc000000 != 0x14000000
            || aarch64::target(branch, pc.wrapping_add(76)) != Some(target)
        {
            return Err(Error::Validation);
        }
    } else {
        return Err(Error::Unsupported);
    }
    Ok(())
}

fn instructions(bytes: &[u8]) -> Result<()> {
    let mut offset = 0;
    for len in [4, 8, 2, 10, 6] {
        if x86::decode(bytes.get(offset..30).ok_or(Error::Validation)?)?.len != len {
            return Err(Error::Validation);
        }
        offset += len;
    }
    Ok(())
}

/// Split installation policy from the mutually exclusive register contracts.
pub fn mode(flags: u64) -> Result<u64> {
    if flags > 63 || flags & 24 == 24 || flags & 3 == 3 || flags & 7 == 5 {
        return Err(Error::Invalid);
    }
    Ok(flags & 24)
}

const FAST_X: [u8; 6] = [0xf3, 15, 30, 250, 0x49, 0xbb];
const FAST_A: [u8; 16] = *b"\xdf\x24\x03\xd5\x70\0\0\x58\x91\0\0\x58\x20\x02\x1f\xd6";

/// Fast entry never spills scratch registers. Intel resumes at the body;
/// Arm uses a BTI landing followed by a direct branch to the body or GOT target.
pub fn fast(machine: u16, pc: u64, site: u64, dispatch: u64, target: u64) -> Result<[u8; 80]> {
    let mut buf = [0; 80];
    match machine {
        62 => {
            write(&mut buf, 0, &FAST_X)?;
            write(&mut buf, 6, &site.to_le_bytes())?;
            write(&mut buf, 14, &[0xff, 0x25, 0, 0, 0, 0])?;
            write(&mut buf, 20, &dispatch.to_le_bytes())?;
        }
        183 => {
            write(&mut buf, 0, &FAST_A)?;
            write(&mut buf, 16, &site.to_le_bytes())?;
            write(&mut buf, 24, &dispatch.to_le_bytes())?;
            write(&mut buf, 64, b"\xdf\x24\x03\xd5")?;
            write(
                &mut buf,
                68,
                &aarch64::branch(pc.wrapping_add(68), target)?.to_le_bytes(),
            )?;
        }
        _ => return Err(Error::Unsupported),
    }
    check_fast(machine, pc, site, dispatch, target, &buf)?;
    Ok(buf)
}

fn check_fast(
    machine: u16,
    pc: u64,
    site: u64,
    dispatch: u64,
    target: u64,
    bytes: &[u8],
) -> Result<()> {
    if machine == 62 {
        if window(bytes, 0, 6)? != FAST_X
            || window(bytes, 6, 8)? != site.to_le_bytes()
            || window(bytes, 14, 6)? != [255, 37, 0, 0, 0, 0]
            || window(bytes, 20, 8)? != dispatch.to_le_bytes()
        {
            return Err(Error::Validation);
        }
    } else if window(bytes, 0, 16)? != FAST_A
        || window(bytes, 16, 8)? != site.to_le_bytes()
        || window(bytes, 24, 8)? != dispatch.to_le_bytes()
        || window(bytes, 64, 4)? != [223, 36, 3, 213]
        || window(bytes, 68, 4)? != aarch64::branch(pc.wrapping_add(68), target)?.to_le_bytes()
    {
        return Err(Error::Validation);
    }
    Ok(())
}

//! Cold-plane loaded-image enumeration and callback GOT slot resolution.
use super::*;
use crate::elf::{self, Debug, Image, Link, Phdr};
use crate::got::*;
use core::ffi::CStr;

unsafe extern "C" {
    static _r_debug: Debug;
}

unsafe fn visit(base: usize, headers: &[Phdr], symbol: &[u8]) -> Option<usize> {
    let (mut segments, mut dynamic) = ([elf::EMPTY_SEGMENT; PHDR_LIMIT], &[][..]);
    for (phdr, segment) in headers.iter().zip(&mut segments) {
        let address = phdr.address(base)?;
        if phdr.metadata() || phdr.kind == abi::PT_DYNAMIC {
            // SAFETY: Loaded ELF program header maps readable metadata at `address..address+memsz`.
            let bytes = unsafe { from_raw_parts(address as *const u8, phdr.memsz as usize) };
            if phdr.kind == abi::PT_DYNAMIC {
                // SAFETY: PT_DYNAMIC segment lies within the mapped image.
                dynamic = bytes;
            } else {
                segment.address = address as u64;
                segment.bytes = bytes;
            }
        }
    }
    let image = Image {
        base: base as u64,
        machine: MACHINE,
        segments,
    };
    let slot = image.find(dynamic, symbol).ok()?;
    elf::loaded_slot(headers, base, slot)
}

pub unsafe fn find(module: *const c_char, symbol: *const c_char, out: *mut Slot) -> i32 {
    // SAFETY: Caller guarantees non-null NUL-terminated `module` and `symbol` strings.
    let (module, symbol) = unsafe { (CStr::from_ptr(module), CStr::from_ptr(symbol)) };
    let (module, symbol) = (module.to_bytes(), symbol.to_bytes());
    // Caller serializes dlopen/dlclose. A stable loader list needs no loader lock.
    if unsafe { ptr::read_volatile(&_r_debug.state) != 0 } {
        return abi::EBUSY;
    }
    let mut link = unsafe { _r_debug.map } as *const Link;
    for _ in 0..WALK_LIMIT {
        // SAFETY: Link-map nodes remain valid while loader state is quiescent.
        let Some(image) = (unsafe { link.as_ref() }) else {
            break;
        };
        link = image.next as *const Link;
        if image.name == 0 {
            continue;
        }
        let path = unsafe { CStr::from_ptr(image.name as *const _) };
        if module_matches(image.base, path.to_bytes(), module) {
            let header_bytes = unsafe { from_raw_parts(image.base as *const u8, HEADER_SIZE) };
            if let Ok((offset, count)) = elf::headers(header_bytes) {
                let Some(phdr_addr) = header_address(image.base, offset, count) else {
                    return abi::ERANGE;
                };
                let headers = unsafe { from_raw_parts(phdr_addr as *const Phdr, count as usize) };
                if let Some(slot) = unsafe { visit(image.base, headers, symbol) } {
                    // SAFETY: Caller supplies a valid writable `out` slot pointer.
                    unsafe { *out = slot as *mut _ };
                    return 0;
                }
            }
        }
    }
    abi::EOPNOTSUPP
}

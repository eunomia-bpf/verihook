//! Cold-plane loaded-image enumeration and callback GOT slot resolution.
use super::*;
use crate::elf::{self, Debug, Image, Link, Phdr, Segment};
use crate::got::*;
use core::ffi::CStr;

unsafe extern "C" {
    static _r_debug: Debug;
}

pub unsafe fn find(module: *const c_char, symbol: *const c_char, out: *mut Slot) -> i32 {
    // SAFETY: Caller guarantees non-null NUL-terminated `module` and `symbol` strings.
    let (module, symbol) = unsafe { (CStr::from_ptr(module), CStr::from_ptr(symbol)) };
    let (module, symbol) = (module.to_bytes(), symbol.to_bytes());
    // Caller serializes dlopen/dlclose. A stable loader list needs no loader lock.
    if unsafe { ptr::read_volatile(&_r_debug.state) != 0 } {
        return abi::EBUSY;
    }
    // SAFETY: Only ranges verified by `elf::plan_segments` reach `slice`.
    let slice = |a, n| {
        if n == 0 {
            return &[] as &[u8];
        }
        unsafe { from_raw_parts(a as *const u8, n) }
    };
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
        let path = unsafe { CStr::from_ptr(image.name as *const _) }.to_bytes();
        if module_matches(image.base, path, module) {
            let hdr = unsafe { from_raw_parts(image.base as *const u8, HEADER_SIZE) };
            if let Ok((offset, count)) = elf::headers(hdr) {
                let Some(phdr_addr) = header_address(image.base, offset, count) else {
                    return abi::ERANGE;
                };
                let headers = unsafe { from_raw_parts(phdr_addr as *const Phdr, count as usize) };
                if let Some((addrs, lens, da, dn)) = elf::plan_segments(image.base, headers) {
                    let segments: [_; PHDR_LIMIT] = core::array::from_fn(|i| Segment {
                        address: addrs[i] as u64,
                        bytes: slice(addrs[i], lens[i]),
                    });
                    let view = Image {
                        base: image.base as u64,
                        machine: MACHINE,
                        segments,
                    };
                    let raw = view.find(slice(da, dn), symbol).ok();
                    if let Some(slot) = raw.and_then(|s| elf::loaded_slot(headers, image.base, s)) {
                        // SAFETY: Caller supplies a valid writable `out` slot pointer.
                        unsafe { *out = slot as *mut _ };
                        return 0;
                    }
                }
            }
        }
    }
    abi::EOPNOTSUPP
}

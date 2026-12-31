#![forbid(unsafe_code)]
//! ELF64 little-endian loaded-image parsing; all reads stay in supplied segments.
use super::{got::PHDR_LIMIT, window, Error, Result};

#[derive(Clone, Copy)]
pub struct Segment<'a> {
    pub address: u64,
    pub bytes: &'a [u8],
}

#[derive(Clone, Copy)]
pub struct Image<'a, const N: usize> {
    pub base: u64,
    pub machine: u16,
    pub segments: [Segment<'a>; N],
}

fn u64at(bytes: &[u8], pos: usize) -> Result<u64> {
    Ok(u64::from_le_bytes(
        window(bytes, pos, 8)?
            .try_into()
            .map_err(|_| Error::Invalid)?,
    ))
}

pub(crate) fn u32at(bytes: &[u8], pos: usize) -> Result<u32> {
    Ok(u32::from_le_bytes(
        window(bytes, pos, 4)?
            .try_into()
            .map_err(|_| Error::Invalid)?,
    ))
}

fn segment(bytes: &[u8], base: u64, address: u64, len: usize) -> Result<&[u8]> {
    let offset = address.checked_sub(base).ok_or(Error::Invalid)?;
    window(
        bytes,
        usize::try_from(offset).map_err(|_| Error::Range)?,
        len,
    )
}

mod loaded {
    use super::*;
    impl<'a, const N: usize> Image<'a, N> {
        fn part(self, idx: usize, address: u64, len: usize) -> Result<&'a [u8]> {
            let seg = self.segments[idx];
            segment(seg.bytes, seg.address, address, len)
        }
        pub fn read(self, address: u64, len: usize) -> Result<&'a [u8]> {
            let mut idx = 0;
            loop {
                if idx >= N {
                    return Err(Error::Invalid);
                }
                if let Ok(bytes) = self.part(idx, address, len) {
                    return Ok(bytes);
                }
                idx += 1;
            }
        }
        fn pointer(self, ptr: u64) -> Result<u64> {
            if self.read(ptr, 1).is_ok() {
                Ok(ptr)
            } else {
                self.base.checked_add(ptr).ok_or(Error::Range)
            }
        }
        /// Return the first matching JUMP_SLOT/GLOB_DAT slot after eager binding.
        pub fn find(self, dynamic: &[u8], name: &[u8]) -> Result<u64> {
            let (mut sym, mut strtab, mut strsz) = (0, 0, 0);
            let (mut rela, mut relasz, mut jmp, mut jmpsz) = (0, 0, 0, 0);
            let (mut hash, mut gnu, mut pltrel) = (0, 0, 7);
            let mut pos = 0;
            loop {
                if pos >= 4096 * 16 {
                    return Err(Error::Invalid);
                }
                let entry = window(dynamic, pos, 16)?;
                let val = u64at(entry, 8)?;
                match u64at(entry, 0)? {
                    0 => {
                        return self.lookup(
                            (sym, strtab, strsz, hash, gnu, pltrel),
                            (jmp, jmpsz, rela, relasz),
                            name,
                        )
                    }
                    2 => jmpsz = val as usize,
                    4 => hash = self.pointer(val)?,
                    5 => strtab = self.pointer(val)?,
                    6 => sym = self.pointer(val)?,
                    7 => rela = self.pointer(val)?,
                    8 => relasz = val as usize,
                    9 | 11 if val != 24 => return Err(Error::Unsupported),
                    10 => strsz = val as usize,
                    20 => pltrel = val,
                    23 => jmp = self.pointer(val)?,
                    0x6ffffef5 => gnu = self.pointer(val)?,
                    _ => {}
                }
                pos += 16;
            }
        }
        fn lookup(
            self,
            (sym, strtab, strsz, hash, gnu, pltrel): (u64, u64, usize, u64, u64, u64),
            (jmp, jmpsz, rela, relasz): (u64, usize, u64, usize),
            name: &[u8],
        ) -> Result<u64> {
            if sym == 0 || strtab == 0 || strsz == 0 || pltrel != 7 {
                return Err(Error::Invalid);
            }
            let limit = if hash != 0 {
                u32at(self.read(hash, 8)?, 4)? as u64
            } else {
                u64::MAX
            };
            if gnu != 0 {
                let hdr = self.read(gnu, 16)?;
                if u32at(hdr, 0)? == 0 || u32at(hdr, 8)? == 0 {
                    return Err(Error::Invalid);
                }
            }
            let query = (sym, limit, self.read(strtab, strsz)?, name);
            if let Some(slot) = self.search(jmp, jmpsz, query)? {
                return Ok(slot);
            }
            self.search(rela, relasz, query)?.ok_or(Error::Unsupported)
        }
        fn search(
            self,
            address: u64,
            size: usize,
            query: (u64, u64, &[u8], &[u8]),
        ) -> Result<Option<u64>> {
            if size == 0 {
                return Ok(None);
            }
            if !table_size(size) {
                return Err(Error::Capacity);
            }
            let (sym, limit, strings, name) = query;
            let table = self.read(address, size)?;
            let mut pos = 0;
            loop {
                if pos >= size {
                    return Ok(None);
                }
                let reloc = window(table, pos, 24)?;
                let info = u64at(reloc, 8)?;
                if pointer_kind(self.machine, info as u32) {
                    let at = super::super::got::symbol(sym, info >> 32, limit)?;
                    let sym_bytes = self.read(at, 24)?;
                    let offset = u32at(sym_bytes, 0)? as usize;
                    if super::super::got::matches(strings, offset, name)? {
                        return Ok(Some(super::super::got::slot(self.base, u64at(reloc, 0)?)?));
                    }
                }
                pos += 24;
            }
        }
    }
}

/// ELF64 program-header descriptor; the loader owns the referenced memory.
pub fn headers(hdr: &[u8]) -> Result<(usize, u16)> {
    if hdr.get(..6) != Some(&[0x7f, b'E', b'L', b'F', 2, 1]) || window(hdr, 54, 2)? != [56, 0] {
        return Err(Error::Unsupported);
    }
    let count = u16::from_le_bytes(window(hdr, 56, 2)?.try_into().map_err(|_| Error::Invalid)?);
    let offset = usize::try_from(u64at(hdr, 32)?).map_err(|_| Error::Range)?;
    if count > 32 || count == 0 || offset & 7 != 0 || offset > 1048576 {
        return Err(Error::Capacity);
    }
    Ok((offset, count))
}

/// Native ELF64 program headers. Only the loader adapter constructs the slice.
#[repr(C)]
pub struct Phdr {
    pub kind: u32,
    flags: u32,
    offset: u64,
    vaddr: u64,
    paddr: u64,
    filesz: u64,
    pub memsz: u64,
    align: u64,
}

impl Phdr {
    pub fn address(&self, base: usize) -> Option<usize> {
        let at = base.checked_add(self.vaddr as usize)?;
        at.checked_add(self.memsz as usize)?;
        Some(at)
    }
    /// Borrow only read-only loads and the region protected after relocation.
    pub fn metadata(&self) -> bool {
        (self.kind == 1 && self.flags & 6 == 4) || self.kind == 0x6474e552
    }

    pub fn readable_slot(&self, base: usize, slot: u64) -> bool {
        if self.kind != 1 || self.flags & 4 == 0 {
            return false;
        }
        match (base as u64).checked_add(self.vaddr) {
            Some(at) => super::got::contains(at, self.memsz, slot),
            None => false,
        }
    }
}

#[allow(clippy::manual_is_multiple_of)] // Keep the remainder operation visible during extraction.
fn table_size(size: usize) -> bool {
    size % 24 == 0 && size <= 24 * 1048576
}

fn pointer_kind(machine: u16, kind: u32) -> bool {
    matches!((machine, kind), (62, 6 | 7) | (183, 1025 | 1026))
}

/// ABI prefixes of the loader records. All addresses are inert until the
/// loader adapter checks list stability and borrows a record.
#[repr(C)]
pub struct Link {
    pub base: usize,
    pub name: usize,
    pub dynamic: usize,
    pub next: usize,
    pub prev: usize,
}

#[repr(C)]
pub struct Debug {
    pub version: i32,
    pub map: usize,
    pub breakpoint: usize,
    pub state: i32,
}

/// Require the entire pointer to belong to a readable load.
pub fn loaded_slot(headers: &[Phdr], base: usize, slot: u64) -> Option<usize> {
    let mut idx = 0;
    while idx < headers.len() && idx < super::got::PHDR_LIMIT {
        if headers[idx].readable_slot(base, slot) {
            return Some(slot as usize);
        }
        idx += 1;
    }
    None
}

pub type Ranges = ([usize; PHDR_LIMIT], [usize; PHDR_LIMIT], usize, usize);

/// Plan overflow-checked read-only metadata and `PT_DYNAMIC` ranges from `headers`.
pub fn plan_segments(base: usize, headers: &[Phdr]) -> Option<Ranges> {
    let (mut addrs, mut lens) = ([0; PHDR_LIMIT], [0; PHDR_LIMIT]);
    let (mut dyn_a, mut dyn_n, mut idx) = (0, 0, 0);
    while idx < headers.len() && idx < PHDR_LIMIT {
        let phdr = &headers[idx];
        let address = phdr.address(base)?;
        if phdr.kind == super::abi::PT_DYNAMIC {
            (dyn_a, dyn_n) = (address, phdr.memsz as usize);
        } else if phdr.metadata() {
            (addrs[idx], lens[idx]) = (address, phdr.memsz as usize);
        }
        idx += 1;
    }
    Some((addrs, lens, dyn_a, dyn_n))
}

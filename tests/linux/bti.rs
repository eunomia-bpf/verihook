impl<F: FnMut(&mut [u8]) -> isize> crate::os_ops::LinuxOs<u8> for F {
    fn read(&mut self, buf: &mut [u8]) -> isize {
        self(buf)
    }
}

fn check_smaps(maps: &[u8], at: usize) -> super::Result<bool> {
    let (mut target, mut found) = (false, None);
    for line in maps.split(|&c| c == b'\n') {
        found = super::guarded_ops(line, at, &mut target, false)?;
        if found.is_some() {
            break;
        }
    }
    found.ok_or(super::abi::EOPNOTSUPP)
}

#[test]
fn bti_is_local_to_the_target_vma() {
    for byte in 0..=u8::MAX {
        assert_eq!(
            super::bti_ops(&[b'b', b't', byte]),
            byte.is_ascii_whitespace()
        );
    }
    let maps = b"1000-2000 r-xp 0 00:00 0\nVmFlags: rd ex bt me\n\
                 2000-3000 r-xp 0 00:00 0 bt\nVmFlags: rd ex bti me\n";
    assert_eq!(check_smaps(maps, 0x1ffc), Ok(true));
    assert_eq!(check_smaps(maps, 0x2000), Ok(false));
    assert!(check_smaps(maps, 0x3000).is_err());
    let missing = b"1000-2000 r-xp\n2000-3000 r-xp\nVmFlags: rd ex bt\n";
    assert!(check_smaps(missing, 0x1000).is_err());
    let mut target = true;
    assert_eq!(
        super::guarded_ops(b"VmFlags: rd ex bt", 0x1000, &mut target, true),
        Err(super::abi::ENOSPC)
    );
}

#[test]
fn each_line_handles_eintr_splits_and_long_paths() {
    extern crate std;
    let mut stream = std::vec![0u8; 0];
    let long = std::vec![b'a'; 700];
    stream.extend_from_slice(b"1000-2000 r-xp 0 00:00 0 /");
    stream.extend_from_slice(&long);
    stream.extend_from_slice(b"\nlast-line");
    let (mut pos, mut step) = (0usize, 0usize);
    let mut seen = std::vec::Vec::new();
    super::each_line_read_ops(
        &mut |buf: &mut [u8]| {
            step += 1;
            if step == 2 {
                return super::abi::EINTR;
            }
            let n = (stream.len() - pos).min(173);
            buf[..n].copy_from_slice(&stream[pos..pos + n]);
            pos += n;
            n as isize
        },
        &mut |line: &[u8], truncated| {
            seen.push((line.to_vec(), truncated));
            Ok(false)
        },
    )
    .unwrap();
    assert_eq!(seen.len(), 2);
    assert!(seen[0].1 && seen[0].0.len() == 512);
    assert_eq!(
        crate::maps::parse_line(&seen[0].0),
        Some((0x1000, 0x2000, 5))
    );
    assert_eq!(seen[1], (b"last-line".to_vec(), false));
}

#[cfg(target_arch = "aarch64")]
#[test]
fn retain_bti_on_attach_and_reclaim() {
    extern crate std;
    use crate::{abi, sys::os, Options, IH_LIVE, IH_QUIESCENT};
    use core::ptr;
    unsafe {
        if os::aux_value(abi::AT_HWCAP2).unwrap() & abi::HWCAP2_BTI == 0 {
            std::eprintln!("BTI unavailable");
            return;
        }
        let page = os::page_size().unwrap();
        let at = os::map(0, page, false).unwrap();
        // BTI c, NOP, RET
        (at as *mut [u32; 3]).write([0xd503245f, 0xd503201f, 0xd65f03c0]);
        let rx = crate::ops::protection(crate::sys::bounds(), at, page, abi::RX, page).unwrap();
        assert_eq!(os::Vm(true).protect(rx, abi::RW), 0);
        assert!(os::bti(at).unwrap());
        for flags in [IH_LIVE, IH_QUIESCENT] {
            let opts = Options {
                entry: None,
                leave: None,
                replace: None,
                user: ptr::null_mut(),
                flags,
            };
            let mut site = ptr::null_mut();
            assert_eq!(crate::ih_attach(at as _, &opts, &mut site), 0);
            assert!(os::bti(at).unwrap());
            assert_eq!(crate::ih_detach(site), 0);
            assert_eq!(crate::ih_reclaim_quiescent(site), 0);
            assert!(os::bti(at).unwrap());
        }
        os::unmap(at, page);
    }
}

#[cfg(not(miri))]
#[test]
fn attach_across_cow_split_rx_vmas() {
    extern crate std;
    use crate::{abi, sys::os, Options, IH_QUIESCENT};
    use core::ptr;
    use std::io::Write;
    use std::os::fd::AsRawFd;

    unsafe {
        let page = os::page_size().unwrap();
        let mut bytes = std::vec![0u8; page * 2];
        // Place a valid function 8 bytes before the page boundary so its decode
        // window (32B on x86_64, 12B on aarch64) straddles page 0 and page 1.
        let off = page - 8;
        #[cfg(target_arch = "x86_64")]
        let code: &[u8] = &[
            0x48, 0x8d, 0x47, 0x01, 0x90, 0x90, 0x90, 0x90, // lea rax, [rdi+1]; 4x nop
            0xc3, // ret on page 1
        ];
        #[cfg(target_arch = "aarch64")]
        let code: &[u8] = &[
            0x00, 0x04, 0x00, 0x91, // add x0, x0, #1
            0x1f, 0x20, 0x03, 0xd5, // nop
            0xc0, 0x03, 0x5f, 0xd6, // ret on page 1
        ];
        bytes[off..off + code.len()].copy_from_slice(code);

        let path = std::env::temp_dir().join(std::format!(
            "verihook-cow-split-{}-{:?}.bin",
            std::process::id(),
            std::thread::current().id()
        ));
        let mut file = std::fs::OpenOptions::new()
            .create(true)
            .truncate(true)
            .read(true)
            .write(true)
            .open(&path)
            .unwrap();
        file.write_all(&bytes).unwrap();
        file.sync_all().unwrap();
        let _ = std::fs::remove_file(&path);

        // MAP_PRIVATE file-backed RX mapping of 2 pages.
        let base = os::sys(
            os::Sys::Map,
            [0, page * 2, abi::RX, 0x02, file.as_raw_fd() as usize, 0],
        );
        assert!(base >= 0, "file mmap failed: {base}");
        let base = base as usize;

        // Trigger a Linux COW split on page 0 via RWX + write + RX.
        let rw0 = crate::ops::protection(crate::sys::bounds(), base, page, abi::RWX, page).unwrap();
        let rx0 = crate::ops::protection(crate::sys::bounds(), base, page, abi::RX, page).unwrap();
        let vm = os::Vm(false);
        assert_eq!(vm.protect(rw0, abi::RX), 0);
        *(base as *mut u8) = 0x00;
        assert_eq!(vm.protect(rx0, abi::RX), 0);

        // Confirm Linux split the mapping into two adjacent r-xp VMAs.
        let mut vmas = 0usize;
        os::each_line(c"/proc/self/maps", |line, _| {
            if let Some((a, z, p)) = crate::maps::parse_line(line) {
                if a < base + page * 2 && z > base && p == abi::RX {
                    vmas += 1;
                }
            }
            Ok(false)
        })
        .unwrap();
        assert_eq!(vmas, 2, "expected COW to split 2-page RX mapping");

        let target = base + off;
        let opts = Options {
            entry: None,
            leave: None,
            replace: None,
            user: ptr::null_mut(),
            flags: IH_QUIESCENT,
        };
        let mut site = ptr::null_mut();
        assert_eq!(crate::ih_attach(target as _, &opts, &mut site), 0);
        let call: extern "C" fn(u64) -> u64 = core::mem::transmute(target);
        assert_eq!(call(41), 42);
        assert_eq!(crate::ih_detach(site), 0);
        assert_eq!(crate::ih_reclaim_quiescent(site), 0);
        assert_eq!(call(41), 42);

        // Downgrading page 1 to RO must still fail closed with -EOPNOTSUPP.
        let ro1 = crate::ops::protection(crate::sys::bounds(), base + page, page, abi::READ, page)
            .unwrap();
        assert_eq!(vm.protect(ro1, abi::RX), 0);
        assert_eq!(
            os::candidates(target, 32, page).unwrap_err(),
            abi::EOPNOTSUPP
        );

        os::unmap(base, page * 2);
    }
}

#[test]
fn plan_segments_validates_bounds_and_classifies_headers() {
    use crate::{abi, elf};

    #[repr(C)]
    struct RawPhdr {
        kind: u32,
        flags: u32,
        offset: u64,
        vaddr: u64,
        paddr: u64,
        filesz: u64,
        memsz: u64,
        align: u64,
    }
    const _: () = assert!(core::mem::size_of::<RawPhdr>() == core::mem::size_of::<elf::Phdr>());
    let mk = |kind, flags, vaddr, memsz| -> elf::Phdr {
        let raw = RawPhdr {
            kind,
            flags,
            offset: 0,
            vaddr,
            paddr: 0,
            filesz: memsz,
            memsz,
            align: 8,
        };
        // SAFETY: `RawPhdr` and `elf::Phdr` are both `#[repr(C)]` with identical 56-byte fields.
        unsafe { core::mem::transmute(raw) }
    };

    let base = 0x10_0000usize;
    let headers = [
        mk(abi::PT_LOAD, 4, 0x1000, 0x200),      // PF_R metadata
        mk(abi::PT_LOAD, 6, 0x2000, 0x300),      // PF_R|PF_W skipped
        mk(abi::PT_LOAD, 5, 0x3000, 0x400),      // PF_R|PF_X metadata
        mk(abi::PT_GNU_RELRO, 4, 0x4000, 0x100), // RELRO metadata
        mk(abi::PT_DYNAMIC, 6, 0x5000, 0x80),    // PT_DYNAMIC
    ];
    let (addrs, lens, da, dn) = elf::plan_segments(base, &headers).expect("valid headers");
    assert_eq!((addrs[0], lens[0]), (base + 0x1000, 0x200));
    assert_eq!((addrs[1], lens[1]), (0, 0));
    assert_eq!((addrs[2], lens[2]), (base + 0x3000, 0x400));
    assert_eq!((addrs[3], lens[3]), (base + 0x4000, 0x100));
    assert_eq!((addrs[4], lens[4]), (0, 0));
    assert_eq!((da, dn), (base + 0x5000, 0x80));

    // Overflow in base + vaddr or base + vaddr + memsz must fail closed.
    assert!(elf::plan_segments(base, &[mk(abi::PT_LOAD, 4, u64::MAX, 16)]).is_none());
    assert!(elf::plan_segments(base, &[mk(abi::PT_DYNAMIC, 6, 0x1000, u64::MAX)]).is_none());

    // Entries beyond PHDR_LIMIT (32) are not inspected.
    let over = core::array::from_fn::<_, 33, _>(|i| {
        let vaddr = if i < 32 { i as u64 * 0x100 } else { u64::MAX };
        mk(abi::PT_LOAD, 4, vaddr, 0x40)
    });
    let (ca, cn, cda, cdn) = elf::plan_segments(base, &over).expect("capped at PHDR_LIMIT");
    assert_eq!((ca[31], cn[31]), (base + 31 * 0x100, 0x40));
    assert_eq!((cda, cdn), (0, 0));
}

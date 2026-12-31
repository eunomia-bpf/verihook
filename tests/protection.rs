use verihook::abi::{page_disjoint, VerifiedProtect, READ, RW, RWX, RX};

#[test]
fn half_open_pages() {
    for p in [4096, 16384, 65536] {
        let lo = 3 * p + 17;
        let hi = 5 * p - 1;
        for (at, len, disjoint) in [
            (p, 2 * p, true),
            (p, 2 * p + 1, false),
            (lo - 1, 1, false),
            (lo, 1, false),
            (hi - 1, 1, false),
            (hi, 1, false),
            (5 * p, 1, true),
            (0, 6 * p, false),
        ] {
            assert_eq!(page_disjoint(at, len, lo, hi, p), disjoint);
            for flags in [READ, RW, RX, RWX] {
                let plan = VerifiedProtect::new(at, len, flags, lo, hi, p);
                assert_eq!(plan.is_some(), disjoint || flags & 4 != 0);
                if let Some(plan) = plan {
                    let end = (at + len).div_ceil(p) * p;
                    assert_eq!(plan.addr(), at / p * p);
                    assert_eq!(plan.addr() + plan.size(), end);
                    assert_eq!(plan.flags(), flags);
                }
            }
        }
        assert!(page_disjoint(p, p, 2 * p, 3 * p, p));
        assert!(page_disjoint(3 * p, p, 2 * p, 3 * p, p));
    }
}

#[test]
fn wrap_and_invalid_inputs_fail_closed_even_on_restore() {
    for p in [4096, 16384] {
        let last = usize::MAX - (p - 1);
        assert!(page_disjoint(last - p, p, p, 2 * p, p));
        for (at, len, lo, hi, page) in [
            (last, 1, p, 2 * p, p),
            (last - p, p + 1, p, 2 * p, p),
            (usize::MAX, 1, p, 2 * p, p),
            (1, usize::MAX, p, 2 * p, p),
            (1, 0, p, 2 * p, p),
            (1, 1, p, p, p),
            (1, 1, 2 * p, p, p),
            (1, 1, p, 2 * p, 0),
            (1, 1, p, 2 * p, 2048),
            (1, 1, p, 2 * p, p + 1),
        ] {
            assert!(!page_disjoint(at, len, lo, hi, page));
            for flags in [RW, RX] {
                assert!(VerifiedProtect::new(at, len, flags, lo, hi, page).is_none());
            }
        }
        assert!(VerifiedProtect::new(0, p, usize::MAX, p, 2 * p, p).is_none());
    }
}

#[test]
fn darwin_rollback_attempts_original_permissions_even_on_failure() {
    use verihook::{
        abi::{EACCES, EIO},
        os_ops::{darwin_protect_ops, DarwinOs, Protect},
    };

    struct Vm {
        observed: Result<usize, i32>,
        rollback_rc: i32,
        changes: Vec<usize>,
    }
    impl Protect for Vm {
        fn apply(&mut self, request: VerifiedProtect, copy: bool) -> i32 {
            assert_eq!((request.addr(), request.size(), copy), (4096, 4096, false));
            self.changes.push(request.flags());
            if self.changes.len() == 1 {
                0
            } else {
                self.rollback_rc
            }
        }
    }
    impl DarwinOs for Vm {
        fn callees(&mut self) -> ([usize; 3], usize) {
            ([16384, 20480, 24576], 4096)
        }
        fn region(&mut self, addr: usize) -> Result<(usize, usize, usize), i32> {
            if addr >= 16384 {
                Ok((addr, addr + 4096, RX))
            } else {
                self.observed.map(|flags| (addr, addr + 4096, flags))
            }
        }
    }

    for (request, restore) in [(RW, RX), (RWX, RX), (RW, READ), (RX, RW)] {
        for observed in [Err(EACCES), Ok(READ)] {
            for rollback_rc in [0, EIO] {
                let mut vm = Vm {
                    observed,
                    rollback_rc,
                    changes: Vec::new(),
                };
                let plan = (4104, 8, request, 8192, 12288, 4096);
                assert_eq!(darwin_protect_ops(&mut vm, plan, restore), EACCES);
                assert_eq!(vm.changes, [request, restore]);
            }
        }
    }
}

#[test]
fn darwin_spares_callees_rejects_overlap_missing_region_and_bounds() {
    use verihook::{
        abi::{EACCES, EOPNOTSUPP},
        os_ops::{darwin_protect_ops, spares_callees_ops, DarwinOs, Protect},
    };

    struct Vm {
        callees: [usize; 3],
        regions: [Result<(usize, usize, usize), i32>; 3],
        applies: usize,
    }
    impl Protect for Vm {
        fn apply(&mut self, _: VerifiedProtect, _: bool) -> i32 {
            self.applies += 1;
            0
        }
    }
    impl DarwinOs for Vm {
        fn callees(&mut self) -> ([usize; 3], usize) {
            (self.callees, 4096)
        }
        fn region(&mut self, addr: usize) -> Result<(usize, usize, usize), i32> {
            for (c, r) in self.callees.into_iter().zip(self.regions) {
                if c == addr {
                    return r;
                }
            }
            Ok((addr, addr + 4096, RX))
        }
    }

    let ok_regions = [
        Ok((16384, 20480, RX)),
        Ok((20480, 24576, RX)),
        Ok((24576, 28672, RX)),
    ];
    let callees = [16400, 20496, 24592];
    let plan_rw = (4104, 8, RW, 8192, 12288, 4096);
    let plan_rx = (4104, 8, RX, 8192, 12288, 4096);

    // Every single callee region overlapping target page [4096, 8192) must block RW before apply.
    for idx in 0..3 {
        let mut regions = ok_regions;
        regions[idx] = Ok((4096, 28672, RX));
        let mut vm = Vm {
            callees,
            regions,
            applies: 0,
        };
        let prot = VerifiedProtect::new(4104, 8, RW, 8192, 12288, 4096).unwrap();
        assert!(!spares_callees_ops(&mut vm, &prot));
        assert_eq!(darwin_protect_ops(&mut vm, plan_rw, RX), EACCES);
        assert_eq!(vm.applies, 0);
        // Restoring RX (flags & 4 != 0) never drops execute, so it proceeds.
        assert_eq!(darwin_protect_ops(&mut vm, plan_rx, RX), 0);
        assert_eq!(vm.applies, 1);
    }

    // Missing VM region or lo > pc for any callee must fail closed before apply.
    for idx in 0..3 {
        for bad in [
            Err(EOPNOTSUPP),
            Ok((callees[idx] + 1, callees[idx] + 4096, RX)),
        ] {
            let mut regions = ok_regions;
            regions[idx] = bad;
            let mut vm = Vm {
                callees,
                regions,
                applies: 0,
            };
            assert_eq!(darwin_protect_ops(&mut vm, plan_rw, RX), EACCES);
            assert_eq!(vm.applies, 0);
        }
    }

    // Disjoint callee regions admit RW transitions.
    let mut vm = Vm {
        callees,
        regions: ok_regions,
        applies: 0,
    };
    let prot = VerifiedProtect::new(4104, 8, RW, 8192, 12288, 4096).unwrap();
    assert!(spares_callees_ops(&mut vm, &prot));
}

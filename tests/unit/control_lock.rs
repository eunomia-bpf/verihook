extern crate std;
use super::*;
use std::time::Instant;

#[test]
fn control_lock_reentry_and_bounded_contention() {
    let local = AtomicUsize::new(0);
    let mine = (unsafe { ih_tls_address() as usize }) | 1;
    let foreign = mine ^ 2;
    assert_ne!(foreign, 0);
    assert_ne!(foreign, mine);

    // 1. Initial acquire sets owner and same-thread re-entry fails immediately with -EBUSY.
    assert_eq!(lock_control(&local, mine, 100_000_000), Ok(()));
    assert_eq!(local.load(Acquire), mine);
    let t0 = Instant::now();
    assert_eq!(lock_control(&local, mine, 100_000_000), Err(abi::EBUSY));
    assert!(
        t0.elapsed().as_millis() < 100,
        "same-thread re-entry should fail immediately"
    );

    // 2. Unlock allows clean re-acquire.
    local.store(0, Release);
    assert_eq!(lock_control(&local, mine, 100_000_000), Ok(()));

    // 3. Foreign-thread contention must time out cleanly with -EBUSY (bounded wait).
    local.store(foreign, Release);
    let t1 = Instant::now();
    let res = lock_control(&local, mine, 100_000_000);
    let elapsed_ms = t1.elapsed().as_millis();
    assert_eq!(res, Err(abi::EBUSY));
    assert!(
        elapsed_ms < 5_000,
        "expected bounded contention timeout, got {elapsed_ms} ms"
    );
}

#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]
#![cfg_attr(not(ih_runtime), forbid(unsafe_code))]
//! Raw in-process callbacks. Serialize control operations. Keep target mappings,
//! callbacks and user data alive until quiescent reclamation. Never dereference
//! a site handle. Retain a non-null handle even when attachment returns an error.
//! See the [integration contract].
//!
//! [integration contract]:
//!     https://github.com/eunomia-bpf/verihook/blob/main/docs/bpftime-integration.md

// Keep the early exit explicit in the extracted control flow.
macro_rules! reject_if {
    ($invalid:expr, $out:expr) => {
        if $invalid {
            return $out;
        }
    };
    ($invalid:expr) => {
        reject_if!($invalid, None);
    };
}

// Keep validation ahead of publication and preserve the original errno.
macro_rules! ensure {
    ($ok:expr, $err:expr) => {
        if !$ok {
            return Err($err);
        }
    };
}
#[cfg(ih_runtime)]
mod sys;
#[cfg(ih_runtime)]
pub use sys::*;

#[path = "arch/aarch64.rs"]
pub mod aarch64;
#[path = "runtime/abi.rs"]
pub mod abi;
#[path = "hook/elf.rs"]
pub mod elf;
#[path = "hook/got.rs"]
pub mod got;
#[path = "arch/hotpatch.rs"]
pub mod hotpatch;
#[path = "hook/layout.rs"]
pub mod layout;
#[path = "hook/lifecycle.rs"]
pub mod lifecycle;
#[path = "runtime/maps.rs"]
pub mod maps;
#[path = "hook/ops.rs"]
pub mod ops;
#[path = "runtime/os_ops.rs"]
pub mod os_ops;
#[path = "hook/patch.rs"]
pub mod patch;
#[path = "runtime/quiesce.rs"]
pub mod quiesce;
#[path = "hook/registry.rs"]
pub mod registry;
#[path = "hook/return_stack.rs"]
pub mod return_stack;
#[path = "arch/stack_args.rs"]
pub mod stack_args;
#[path = "runtime/sync.rs"]
pub mod sync;
#[path = "arch/thunk.rs"]
pub mod thunk;
#[path = "arch/validator.rs"]
pub mod validator;
#[path = "arch/x86.rs"]
pub mod x86;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Error {
    Invalid = (-22i32) as u32,
    Duplicate = (-17i32) as u32,
    Unsupported = (-95i32) as u32,
    Range = (-34i32) as u32,
    Capacity = (-28i32) as u32,
    Validation = (-74i32) as u32,
}

pub(crate) type Result<T> = core::result::Result<T, Error>;

/// Compute a signed displacement without wrapping either address.
/// `bits` includes the sign bit of the destination field.
pub fn delta(target: u64, next: u64, bits: u32) -> Result<i64> {
    reject_if!(bits == 0 || bits > 64, Err(Error::Invalid));
    let diff = target as i128 - next as i128;
    if diff < -(1i128 << (bits - 1)) || diff >= 1i128 << (bits - 1) {
        Err(Error::Range)
    } else {
        Ok(diff as i64)
    }
}

/// Checked byte windows shared by the relocation and parsing boundaries.
pub fn window(bytes: &[u8], start: usize, len: usize) -> Result<&[u8]> {
    bytes
        .get(start..start.checked_add(len).ok_or(Error::Range)?)
        .ok_or(Error::Invalid)
}

pub fn write(bytes: &mut [u8], start: usize, data: &[u8]) -> Result<()> {
    let end = start.checked_add(data.len()).ok_or(Error::Range)?;
    let Some(dst) = bytes.get_mut(start..end) else {
        return Err(Error::Capacity);
    };
    dst.copy_from_slice(data);
    Ok(())
}

-- Generated from the same four inputs as Runtime.lean.
import InlineHookCore.Runtime

namespace Flow.Runtime

def numbersLinuxX86 : List (String × Nat) := [("Map", 9), ("Unmap", 11), ("Open", 257), ("Read", 0), ("Close", 3), ("Mask", 14), ("Shadow", 158), ("Action", 13), ("Pid", 39), ("Tid", 186), ("Tasks", 217), ("Signal", 234), ("Futex", 202), ("Clock", 228), ("Yield", 24)]
def numbersLinuxArm : List (String × Nat) := [("Map", 222), ("Unmap", 215), ("Open", 56), ("Read", 63), ("Close", 57), ("Mask", 135), ("Action", 134), ("Pid", 172), ("Tid", 178), ("Tasks", 61), ("Signal", 131), ("Futex", 98), ("Clock", 113), ("Yield", 124)]
def symbolsDarwinX86 : List (List UInt8) := [[109, 97, 99, 104, 95, 118, 109, 95, 112, 114, 111, 116, 101, 99, 116, 0], [109, 97, 99, 104, 95, 118, 109, 95, 114, 101, 103, 105, 111, 110, 95, 114, 101, 99, 117, 114, 115, 101, 0], [115, 121, 115, 95, 105, 99, 97, 99, 104, 101, 95, 105, 110, 118, 97, 108, 105, 100, 97, 116, 101, 0]]
def symbolsDarwinArm : List (List UInt8) := [[109, 97, 99, 104, 95, 118, 109, 95, 112, 114, 111, 116, 101, 99, 116, 0], [109, 97, 99, 104, 95, 118, 109, 95, 114, 101, 103, 105, 111, 110, 95, 114, 101, 99, 117, 114, 115, 101, 0], [115, 121, 115, 95, 105, 99, 97, 99, 104, 101, 95, 105, 110, 118, 97, 108, 105, 100, 97, 116, 101, 0]]

def constructors : List (String × Body × Nat × String) := [
  ("verihook::sys::os::apply", «os_apply_2», 0, "Call::Protect"),
  ("verihook::sys::os::check_leave", «os_check_leave», 0, "Sys::Shadow"),
  ("verihook::sys::os::futex_wait", «os_futex_wait_2», 3, "Sys::Futex"),
  ("verihook::sys::os::futex_wake", «os_futex_wake_2», 0, "Sys::Futex"),
  ("verihook::sys::os::getdents64", «os_getdents64», 2, "Sys::Tasks"),
  ("verihook::sys::os::map", «os_map_2», 1, "Sys::Map"),
  ("verihook::sys::os::mask_signals", «os_mask_signals_2», 1, "Sys::Mask"),
  ("verihook::sys::os::now", «os_now_2», 1, "Sys::Clock"),
  ("verihook::sys::os::pid", «os_pid_2», 0, "Sys::Pid"),
  ("verihook::sys::os::read", «os_read», 2, "Sys::Read"),
  ("verihook::sys::os::read", «os_read_2», 1, "Sys::Read"),
  ("verihook::sys::os::restore_signals", «os_restore_signals_2», 1, "Sys::Mask"),
  ("verihook::sys::os::sigaction", «os_sigaction», 7, "Sys::Action"),
  ("verihook::sys::os::sys", «os_sys», 0, "Call::Sys"),
  ("verihook::sys::os::tgkill", «os_tgkill», 0, "Sys::Signal"),
  ("verihook::sys::os::tid", «os_tid_2», 0, "Sys::Tid"),
  ("verihook::sys::os::unmap", «os_unmap_2», 0, "Sys::Unmap"),
  ("verihook::sys::os::with_proc", «os_with_proc», 0, "Sys::Open"),
  ("verihook::sys::os::with_proc", «os_with_proc», 8, "Sys::Close"),
  ("verihook::sys::os::yield_now", «os_yield_now_2», 0, "Sys::Yield")]

end Flow.Runtime

-- Generated from the same four inputs as Runtime.lean.
import InlineHookCore.Runtime

namespace Flow.Runtime

def numbersLinuxX86 : List (String × Nat) := [("Map", 9), ("Unmap", 11), ("Open", 257), ("Read", 0), ("Close", 3), ("Mask", 14), ("Shadow", 158), ("Action", 13), ("Pid", 39), ("Tid", 186), ("Tasks", 217), ("Signal", 234), ("Futex", 202), ("Clock", 228), ("Yield", 24)]
def numbersLinuxArm : List (String × Nat) := [("Map", 222), ("Unmap", 215), ("Open", 56), ("Read", 63), ("Close", 57), ("Mask", 135), ("Action", 134), ("Pid", 172), ("Tid", 178), ("Tasks", 61), ("Signal", 131), ("Futex", 98), ("Clock", 113), ("Yield", 124)]
def symbolsDarwinX86 : List (List UInt8) := [[109, 97, 99, 104, 95, 118, 109, 95, 112, 114, 111, 116, 101, 99, 116, 0], [109, 97, 99, 104, 95, 118, 109, 95, 114, 101, 103, 105, 111, 110, 95, 114, 101, 99, 117, 114, 115, 101, 0], [115, 121, 115, 95, 105, 99, 97, 99, 104, 101, 95, 105, 110, 118, 97, 108, 105, 100, 97, 116, 101, 0]]
def symbolsDarwinArm : List (List UInt8) := [[109, 97, 99, 104, 95, 118, 109, 95, 112, 114, 111, 116, 101, 99, 116, 0], [109, 97, 99, 104, 95, 118, 109, 95, 114, 101, 103, 105, 111, 110, 95, 114, 101, 99, 117, 114, 115, 101, 0], [115, 121, 115, 95, 105, 99, 97, 99, 104, 101, 95, 105, 110, 118, 97, 108, 105, 100, 97, 116, 101, 0]]

def constructors : List (String × Body × Nat × String) := [
  ("verihook::os::aux_value::call_once", «os_aux_value_call_once», 5, "Sys::Read"),
  ("verihook::os::check_leave", «os_check_leave», 0, "Sys::Shadow"),
  ("verihook::os::each_line::Closure::call", «os_each_line_Closure_call», 0, "Sys::Read"),
  ("verihook::os::futex_wait", «os_futex_wait_2», 3, "Sys::Futex"),
  ("verihook::os::futex_wake", «os_futex_wake_2», 0, "Sys::Futex"),
  ("verihook::os::getdents64", «os_getdents64», 2, "Sys::Tasks"),
  ("verihook::os::map", «os_map_2», 1, "Sys::Map"),
  ("verihook::os::mask_signals", «os_mask_signals_2», 1, "Sys::Mask"),
  ("verihook::os::now", «os_now_2», 1, "Sys::Clock"),
  ("verihook::os::pid", «os_pid_2», 0, "Sys::Pid"),
  ("verihook::os::protect", «os_protect_2», 0, "Call::Protect"),
  ("verihook::os::read_proc_once::call_once", «os_read_proc_once_call_once», 8, "Sys::Read"),
  ("verihook::os::restore_signals", «os_restore_signals_2», 1, "Sys::Mask"),
  ("verihook::os::sigaction", «os_sigaction», 7, "Sys::Action"),
  ("verihook::os::sys", «os_sys», 0, "Call::Sys"),
  ("verihook::os::tgkill", «os_tgkill», 0, "Sys::Signal"),
  ("verihook::os::tid", «os_tid_2», 0, "Sys::Tid"),
  ("verihook::os::unmap", «os_unmap_2», 0, "Sys::Unmap"),
  ("verihook::os::with_proc", «os_with_proc», 0, "Sys::Open"),
  ("verihook::os::with_proc", «os_with_proc», 8, "Sys::Close"),
  ("verihook::os::yield_now", «os_yield_now_2», 0, "Sys::Yield")]

end Flow.Runtime

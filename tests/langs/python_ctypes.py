import ctypes
import gc
import os
import signal
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor
import verihook

hooks = verihook.load(sys.argv[2])
assert ctypes.sizeof(verihook.Context) == 368 and ctypes.sizeof(verihook.Options) == 40
assert hooks.ih_attach(None, None, None) == -22
assert hooks.ih_saved_return_pc() == 0

lib = ctypes.CDLL(sys.argv[1])
lib.start_mode.restype = lib.finish_mode.restype = None


@ctypes.CFUNCTYPE(ctypes.c_int)
def callback():
    return lib.observe()


def worker(i):
    if i < 8:
        start.wait(timeout=10)
    try:
        if i % 25 == 0:
            gc.collect()
        raise ValueError(i)
    except ValueError:
        assert callback() == 1 and lib.observe() == 1


def wait_for_child(pid, timeout):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        waited, status = os.waitpid(pid, os.WNOHANG)
        if waited == pid:
            return status
        time.sleep(0.001)
    raise TimeoutError(f"ctypes child {pid} timed out")


# Fork once while the interpreter is single-threaded. Both processes must
# independently use and reclaim the inherited slot.
lib.start_mode(0)
pid = os.fork()
if not pid:
    if lib.observe() != 1:
        os._exit(1)
    lib.finish_mode(1)
    os._exit(0)
try:
    status = wait_for_child(pid, 15)
except TimeoutError:
    os.kill(pid, signal.SIGKILL)
    wait_for_child(pid, 5)
    raise
assert status == 0
assert lib.observe() == 1
lib.finish_mode(1)

for mode in (0, 8, 16, 32):
    lib.start_mode(mode)
    if os.getenv("IH_STOP_ACTIVE"):
        assert lib.observe() == 1
        signal.raise_signal(signal.SIGSTOP)
    start = threading.Barrier(8)
    with ThreadPoolExecutor(max_workers=8) as pool:
        list(pool.map(worker, range(400)))
    lib.finish_mode(800)
print("Python ctypes passed")

#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
arch=${1:-native}
case "$arch" in
  native) cc=cc; dir=target/release; cargo build --release -p inline-hook ;;
  aarch64)
    cc=aarch64-linux-gnu-gcc
    dir=target/aarch64-unknown-linux-gnu/release
    cargo build --release -p inline-hook --target aarch64-unknown-linux-gnu ;;
  *) exit 2 ;;
esac
"$cc" -std=c11 -Wall -Wextra -Werror -pedantic -x c -fsyntax-only include/inline_hook.h
"$cc" -std=c11 -Wall -Wextra -Werror -shared -fPIC -fno-builtin -Wl,-z,now,-z,relro tests/c/got_dso.c -o target/libgot_fixture.so

run_case() {
  name=$1
  shift
  "$cc" -std=c11 -O2 -Wall -Wextra -Werror -Iinclude -fPIE -pie -Wl,-z,now,-z,relro "$@" \
    "-L$dir" "-l:libinline_hook.$link" -Wl,-rpath,"$PWD/$dir" -pthread -ldl -o "target/$name"
  execute "target/$name"
}
execute() {
  if [ "$arch" = aarch64 ]; then
    qemu-aarch64 -R 8G -L /usr/aarch64-linux-gnu "$@"
  else
    "$@"
  fi
}
machine=$("$cc" -dumpmachine)
# Keep both the three-byte zero leaf and the aligned mov entry bare on CET builds.
entry_flags=
if [ "${machine%%-*}" = x86_64 ]; then
  entry_flags=-fcf-protection=none
fi
for link in so a; do
  echo "Testing $arch .$link"
  run_case leave tests/c/leave.c
  run_case fast tests/c/fast.c
  run_case capacity tests/c/capacity.c
  run_case integration tests/c/integration.c tests/c/fixture.S
  run_case negative_security tests/c/negative_security.c tests/c/fixture.S
  run_case got tests/c/got.c tests/c/got_call.S
  run_case boundary_safety tests/c/boundary_safety.c
  run_case stack_frame_unwind tests/c/stack_frame_unwind.c
  run_case stack_frame_unwind_fp -fno-omit-frame-pointer tests/c/stack_frame_unwind.c
  run_case mt_stress $entry_flags tests/c/mt_stress.c tests/c/fixture.S tests/c/got_call.S
  if [ "${machine%%-*}" = x86_64 ]; then
    run_case short_functions "$entry_flags" tests/c/short_functions.c tests/c/hotpatch.S
    run_case hotpatch tests/c/hotpatch.c tests/c/hotpatch.S
    run_case live tests/c/live.c
  elif [ "$arch" = aarch64 ]; then
    # QEMU exposes host helper TIDs. Use atomic NOP publication without RT rendezvous.
    run_case short_functions -fpatchable-function-entry=1 tests/c/short_functions.c
  else
    run_case short_functions tests/c/short_functions.c
  fi
done
"$cc" -std=c11 -O2 -Wall -Wextra -Werror -Iinclude -fPIE -pie -DLATE_LOAD tests/c/leave.c -pthread -ldl -o target/late
# Reserve static TLS before loading the hook library, as in a late-loading host.
"$cc" -O2 -shared -fPIC -ftls-model=initial-exec -x c -o target/libtls_fixture.so - <<'EOF'
static _Thread_local volatile unsigned char storage[1000];
__attribute__((constructor)) static void touch_tls(void) { storage[999] = 1; }
EOF
memsz=$(readelf -lW target/libtls_fixture.so | awk '$1=="TLS"{print $6}')
test "$((memsz))" -eq 1000
readelf -rW target/libtls_fixture.so | grep -Eq 'R_X86_64_TPOFF64|R_AARCH64_TLS_TPREL'
unset GLIBC_TUNABLES
execute target/late "$dir/libinline_hook.so" target/libtls_fixture.so

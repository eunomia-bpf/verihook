#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
(ulimit -v 3900000; cargo hax extract --locked inline-hook-core)
# Strip the extraction manifest prefix, retaining the production module paths.
sed -i -e 's/[[:blank:]]*$//' -e 's|\.cargo/lean/\.\./\.\./src/|src/|g' \
    verification/InlineHookCore/Extraction/Funs.lean verification/InlineHookCore/Extraction/Types.lean
# Incremental compilation changes the unwind edge of AtomicRef::new.
CARGO_INCREMENTAL=0 python3 verification/flow.py

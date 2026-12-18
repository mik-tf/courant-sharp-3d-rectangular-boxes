#!/bin/bash
# Runs `lake comparator` for the Courant-sharp box Lean project in a scratch copy with real files (lean/ is not touched).
# usage: run.sh <scratch_dir> <timeout_s>   (run from this directory)
set -u
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$HOME/.elan/bin:$PATH
C=$1
rm -rf "${C:?}"; mkdir -p "$C"
cp -a ../lean/lakefile.lean ../lean/lean-toolchain ../lean/CourantBoxes.lean ../lean/CourantBoxes "$C/"
cp -a Challenge Challenge.lean Solution.lean comparator.json "$C/"
printf '\nlean_lib Challenge\n\nlean_lib Solution\n' >> "$C/lakefile.lean"
cd "$C"
lake build Challenge Solution CourantBoxes >/dev/null 2>&1 || echo "PREBUILD_FAILED"
echo "COMPARATOR_START $(date -u +%FT%TZ)"; lean --version
export LEAN_NUM_THREADS=4
/usr/bin/time -v timeout "$2" nice -n 19 lake comparator --config comparator.json 2>&1
echo "COMPARATOR_RC=$?"
echo "COMPARATOR_END $(date -u +%FT%TZ)"

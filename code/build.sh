#!/bin/sh
# Build the C99 certifiers without fused multiply-add and check that -O0 and -O2
# give byte-identical output (MT-401). Usage: sh code/build.sh OUTDIR
# Run from the paper folder. Writes binaries and outputs to OUTDIR only.
set -eu
OUT=${1:?usage: sh code/build.sh OUTDIR}
mkdir -p "$OUT"
FLAGS="-std=c99 -ffp-contract=off -mno-fma -frounding-math"
JOB=$(sed -n 3p results/box/jobs.cert)
fail=0
for src in courant3d_pass2_prefilter courant3d_pass6_nodal_fk_cert courant3d_pass7_nodal_fk_cert; do
  for lvl in O0 O2; do
    cc -$lvl $FLAGS -o "$OUT/$src.$lvl" "code/$src.c" -lm
    n=$(objdump -d "$OUT/$src.$lvl" | grep -Eic 'v?fn?m(add|sub)[0-9a-z]*' || true)
    echo "$src -$lvl objdump fma instructions: $n"
    [ "$n" = 0 ] || fail=1
  done
  case $src in
    courant3d_pass2_prefilter) ARGS="1 1.05 64 1" ;;
    courant3d_pass6_nodal_fk_cert) ARGS="1 4 8 6" ;;
    courant3d_pass7_nodal_fk_cert) ARGS="-1 32 256 12 $JOB" ;;
  esac
  for lvl in O0 O2; do
    "$OUT/$src.$lvl" $ARGS > "$OUT/$src.$lvl.out" 2>&1 || true
  done
  a=$(sha256sum < "$OUT/$src.O0.out" | cut -d' ' -f1)
  b=$(sha256sum < "$OUT/$src.O2.out" | cut -d' ' -f1)
  if [ "$a" = "$b" ]; then echo "$src sha256 $a O0 == O2"; else echo "$src O0 and O2 differ ($a vs $b)"; fail=1; fi
done
if [ $fail = 0 ]; then echo "FMA=0"; echo "result: all certifiers FMA=0 and O0 == O2"; else echo "result: FAIL"; exit 1; fi

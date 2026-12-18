#!/bin/sh
# $1 = point index, $2 = NMAX, $3 = MAXDEPTH
a=$(sed -n "${1}p" ./open_args.txt)
timeout 30000 nice -n 19 ./src/certf2 0 32 $2 $3 $a > ./stage4/pt$1_$2_$3.txt 2>&1
echo "$1 $2 $3|$(tail -n 1 ./stage4/pt$1_$2_$3.txt)"

#!/bin/sh
a=$(sed -n "${1}p" ./open_args.txt)
timeout 21600 nice -n 19 ./src/certf2 0 32 256 14 $a > ./stage3/pt$1.txt 2>&1
echo "$1|$(tail -n 1 ./stage3/pt$1.txt)"

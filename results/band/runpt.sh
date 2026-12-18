#!/bin/sh
# $1 = line number
a=$(sed -n "${1}p" ./open_args.txt)
r=$(timeout 1200 nice -n 19 ./src/certg2 0 32 128 8 $a | tail -n 1)
echo "$1|$a|$r"

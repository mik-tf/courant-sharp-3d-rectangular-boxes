#!/bin/sh
# $1 = point index, $2 = shard index (4 shards at depth 8)
a=$(sed -n "${1}p" ./open_args.txt)
CERT_SHARD="$2 4 8" timeout 72000 nice -n 19 ./src/certs2 0 32 256 18 $a > ./stage5/pt$1_s$2.txt 2>&1
echo "$1 s$2|$(tail -n 1 ./stage5/pt$1_s$2.txt)"

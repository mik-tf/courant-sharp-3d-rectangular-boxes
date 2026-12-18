#!/usr/bin/env python3
"""Independent SHA-256 cross-check of the published results (Python hashlib only).

1. Every line of results/band/SHA256SUMS and results/box/SHA256SUMS: the file exists and its digest matches.
2. Every (path, digest) pair pinned in lean/CourantBoxes/Certificates.lean: the file exists and matches.
Prints one line per manifest and per pinned file, then a summary. Output is deterministic.
Run from anywhere: python3 -I code/crosscheck_sha.py
"""
import hashlib
import os
import re
import sys

P = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 16), b""):
            h.update(b)
    return h.hexdigest()


bad = 0
for d in ("results/band", "results/box"):
    n = 0
    for ln in open(os.path.join(P, d, "SHA256SUMS"), encoding="utf-8"):
        if not ln.strip():
            continue
        dig, name = ln.split(None, 1)
        name = name.strip().lstrip("*")
        f = os.path.join(P, d, name)
        n += 1
        if not os.path.isfile(f) or sha(f) != dig:
            bad += 1
            print("MISMATCH %s/%s" % (d, name))
    print("manifest %s/SHA256SUMS files=%d" % (d, n))
src = open(os.path.join(P, "lean/CourantBoxes/Certificates.lean"), encoding="utf-8").read()
pins = re.findall(r'\(\s*"([^"]+)",\s*0x([0-9a-f]{64})\s*\)', src)
for name, dig in pins:
    f = os.path.join(P, name)
    ok = os.path.isfile(f) and sha(f) == dig
    bad += 0 if ok else 1
    print("%s %s %s" % ("ok" if ok else "MISMATCH", name, dig[:16]))
print("pinned=%d bad=%d" % (len(pins), bad))
sys.exit(1 if bad or len(pins) != 18 else 0)

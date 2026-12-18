"""Rebuild the box certifier at O0 and O2 and rerun a sample of closure jobs.

Run from the repository root: python3 -I <paper>/code/box_cert_sample.py OUTDIR
Each sampled job runs at the default settings -1 32 256 12. The script checks that
the O0 and O2 outputs are byte-identical, that each job is CERTIFIED with no failed
leaf, and that max M, k and the box and leaf counts match results/box/cert_summary.txt.
"""
import os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
PAPER = os.path.dirname(HERE)
SRC = os.path.join(HERE, "courant3d_pass7_nodal_fk_cert.c")
JOBS = os.path.join(PAPER, "results", "box", "jobs.cert")
SUMMARY = os.path.join(PAPER, "results", "box", "cert_summary.txt")
SAMPLE = [1, 3, 7]
FLAGS = ["-std=c99", "-ffp-contract=off", "-mno-fma", "-frounding-math"]


def main():
    out = sys.argv[1]
    os.makedirs(out, exist_ok=True)
    bins = {}
    for lvl in ("O0", "O2"):
        b = os.path.join(out, "cert" + lvl)
        subprocess.run(["cc", "-" + lvl] + FLAGS + ["-o", b, SRC, "-lm"], check=True)
        bins[lvl] = b
    jobs = open(JOBS).read().splitlines()
    summ = {}
    for ln in open(SUMMARY):
        if ln.startswith("#"):
            continue
        f = ln.split()
        summ[(f[0], f[1], f[2])] = f
    bad = 0
    for j in SAMPLE:
        args = ["-1", "32", "256", "12"] + jobs[j - 1].split()
        res = {}
        for lvl, b in bins.items():
            r = subprocess.run([b] + args, capture_output=True, text=True, timeout=3000)
            if r.returncode != 0:
                bad += 1
            res[lvl] = r.stdout
        same = res["O0"] == res["O2"]
        t = res["O2"]
        m = re.search(r"parameter boxes (\d+), certified leaves (\d+), FAILED (\d+)", t)
        mm = re.search(r"max certified M = (\d+) \(k = (\d+)\)", t)
        cert = "CERTIFIED: mu <= M_cert < k" in t
        got = ["CERTIFIED" if cert else "NOT", "M=" + mm.group(1), "k=" + mm.group(2),
               "boxes=" + m.group(1), "leaves=" + m.group(2), "failed=" + m.group(3)]
        ok = same and cert and m.group(3) == "0"
        for lvl in ("O2", "O0"):
            ref = summ.get((str(j), lvl, "256/12"))
            ok = ok and ref is not None and ref[3:9] == got
        bad += 0 if ok else 1
        print("job %d %s O0==O2 %s %s" % (j, " ".join(got), "yes" if same else "no", "ok" if ok else "MISMATCH"))
    print("sample=%d bad=%d" % (len(SAMPLE), bad))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pass 3 for Courant-sharp Dirichlet eigenvalues of [0,1]x[0,b]x[0,c],
B = 1/b^2, C = 1/c^2, 1 <= B <= C <= 66 B.  Exact arithmetic only.

Modes
  family   [--mmax 30]       Theorem A: B = C = (M^2-1)/3, L = 1 + 5B is
                             Courant-sharp and its eigenspace holds p = 2
                             states, for every M >= 2 (checked exactly).
  fkgap    [--bmax 400]      FK is too weak just past the p = 2 onset at B = C.
  survivors FILE [FILE...]   re-examine Pass 2 NEEDS-PDE survivors (the
                             full_b4 / full_b8 lists of pass2_output.txt)
                             with the Pass 3 tools below.
  triples --bmin --bmax --mb [--workers 4]
                             rerun the Pass 2 exact triple-point sweep and
                             apply the Pass 3 tools to every non-FK point.

Pass 3 tools (each valid for EVERY non-zero u in the eigenspace E):
  ATL   affine transverse lemma: along some axis x, every state of E has
        transverse modes in {(1,1),(2,1),(1,2)}; write m1, m2, m3 for the
        x-modes of those states (absent states are dropped).  Then
          mu(u) <= max(m1, 2 m2, 2 m3)          if m1 >= m2, m3,
        and mu(u) <= max(2 m2, 2 m3) when (1,1) is absent.
        Proof: PASS3 markdown, section 2.2 (slice convexity plus a Sturm
        comparison on the nodal intervals of sin(m1 theta)).
  GCD   if g > 1 divides every x-mode of E, u vanishes on the planes
        x = r/g, each slab is a box with the same eigenvalue, and the
        slabs are mirror images; so mu(u) <= g * bound(E with x-modes / g),
        where for a point the slab bound includes the slab Courant index.
Pass 2 tool CC is imported unchanged; ACL is replaced by the corrected ACL3.
"""
import sys
from fractions import Fraction as F
from math import gcd, isqrt
from itertools import permutations

from courant3d_pass2 import (PI_LO, TG, KMAX, k_of, eigenspace, fk_kills,
                             cc_bound, classify_point, triple_task, arg)

TRANS = {(1, 1): 0, (2, 1): 1, (1, 2): 2}


def acl3_bound(E):
    """Corrected affine-cosine lemma: max(mnp(s*), max mnp(t) over z = 2 states).
    Pass 2 used mnp(s*) alone, which fails when the s* coefficient is 0
    (then u is a z = 2 combination with up to 2 max m_t domains)."""
    best = None
    for z, y, _ in permutations(range(3)):
        if any(s[z] not in (1, 2) for s in E):
            continue
        ones = [s for s in E if s[z] == 1]
        twos = [s for s in E if s[z] == 2]
        if len(ones) != 1 or not twos:
            continue
        s0 = ones[0]
        if s0[y] < 2 or any(t[y] != 1 for t in twos):
            continue
        bnd = max([s0[0] * s0[1] * s0[2]] + [t[0] * t[1] * t[2] for t in twos])
        best = bnd if best is None else min(best, bnd)
    return best


def atl_bound(E):
    """Affine transverse lemma bound (min over axis choices) or None."""
    best = None
    for x, y, z in permutations(range(3)):
        ms = [None, None, None]
        ok = True
        for s in E:
            t = TRANS.get((s[y], s[z]))
            if t is None or ms[t] is not None:
                ok = False
                break
            ms[t] = s[x]
        if not ok:
            continue
        m1, m2, m3 = ms
        trans = [m for m in (m2, m3) if m is not None]
        b0 = 2 * max(trans) if trans else 0          # a = 0 branch
        if m1 is None:
            bnd = b0
        else:
            if any(m > m1 for m in trans):
                continue                              # Sturm step needs m1 >= m2, m3
            # m2 == m1 or m3 == m1 is impossible (Q differs by 3B or 3C), so X = 0
            bnd = max(m1, b0)
        best = bnd if best is None else min(best, bnd)
    return best


def mode_bound(E, depth=0):
    """Best mode-only bound (ATL, ACL, GCD recursion); None if no tool applies."""
    cands = [b for b in (atl_bound(E), acl3_bound(E)) if b is not None]
    if len(E) == 1:
        s = E[0]
        cands.append(s[0] * s[1] * s[2])
    for ax in range(3):
        g = 0
        for s in E:
            g = gcd(g, s[ax])
        if g > 1 and depth < 4:
            Es = [tuple(v // g if i == ax else v for i, v in enumerate(s)) for s in E]
            b = mode_bound(Es, depth + 1)
            if b is not None:
                cands.append(g * b)
    return min(cands) if cands else None


def gcd_courant_bound(E, L, B, C):
    """g * (Courant index of L on the slab box) over axes with g > 1, or None."""
    coef = [F(1), F(B), F(C)]
    best = None
    for ax in range(3):
        g = 0
        for s in E:
            g = gcd(g, s[ax])
        if g < 2:
            continue
        c = list(coef)
        c[ax] = c[ax] * g * g
        ks = k_of(F(L) / c[0], c[1] / c[0], c[2] / c[0])
        bnd = g * ks
        best = bnd if best is None else min(best, bnd)
    return best


def pass3_verdict(E, k, L=None, B=None, C=None):
    """Returns (verdict, bound, tool)."""
    if any(s[0] * s[1] * s[2] == k for s in E):
        return "CS-PRODUCT", k, "product"
    tools = []
    a = atl_bound(E)
    if a is not None:
        tools.append((a, "ATL"))
    mb = mode_bound(E)
    if mb is not None:
        tools.append((mb, "ATL+GCD"))
    if L is not None:
        gb = gcd_courant_bound(E, L, B, C)
        if gb is not None:
            tools.append((gb, "GCD-Courant"))
        cb = cc_bound(E, F(B), F(C))
        if cb is not None:
            tools.append((cb, "CC"))
    a2 = acl3_bound(E)
    if a2 is not None:
        tools.append((a2, "ACL"))
    if not tools:
        return "NEEDS-PDE", None, "none"
    b, t = min(tools)
    return ("ELIMINATED" if b < k else "NEEDS-PDE"), b, t


# ---------------------------------------------------------------- family
def run_family(mmax):
    bad = 0
    for M in range(2, mmax + 1):
        B = F(M * M - 1, 3)
        C = B
        L = 1 + 5 * B
        k = k_of(L, B, C)
        E = sorted(eigenspace(L, B, C))
        ok = (k == M and (M, 1, 1) in E and (1, 1, 2) in E and (1, 2, 1) in E
              and len(E) == 3 and not fk_kills(L, B, C, k))
        bad += not ok
        if M <= 8 or not ok:
            print("M=%d B=C=%s L=%s k=%d E=%s product(M,1,1)=%d %s"
                  % (M, B, L, k, E, M, "OK" if ok else "FAIL"))
    print("family checked for M = 2..%d: %d failures" % (mmax, bad))


def run_fkgap(bmax):
    """At B = C, L = 1 + 5B (p = 2 onset): FK domain cap vs k."""
    print("B=C   L=1+5B   k   FK cap floor(3 L^1.5 / (4 pi_lo sqrt(BC)))  FK kills?")
    shown = 0
    for Bi in (1, 2, 4, 8, 16, 32, 64, 128, 256, 400):
        if Bi > bmax:
            break
        B = F(Bi)
        L = 1 + 5 * B
        k = k_of(L, B, B)
        # FK kills iff 16 pi_lo^2 k^2 B C > 9 L^3; largest k not killed:
        kk = k
        while not fk_kills(L, B, B, kk + 1):
            kk += 1
        print("%4d  %6s  %4d  %4d  %s" % (Bi, L, k, kk, fk_kills(L, B, B, k)))
        shown += 1
    print("ratio k/sqrt(B) -> sqrt(3) = 1.732; FK cap/sqrt(B) -> (3/(4 pi)) 5^1.5 = 2.668")


# ------------------------------------------------------------- survivors
def parse_line(line):
    t = line.split()
    kind = t[0]
    k = int(line.split(" k=")[1].split()[0])
    E = eval(line[line.index("E=") + 2:].strip())
    E = [tuple(s) for s in E]
    if kind == "point":
        B = F(line.split(" B=")[1].split()[0])
        Cs = line.split(" C=")[1].split()[0]
        C = None if Cs == "None" else F(Cs)
        s = E[0]
        L = None if C is None else s[0] ** 2 + s[1] ** 2 * B + s[2] ** 2 * C
        return kind, k, E, L, B, C
    return kind, k, E, None, None, None


def run_survivors(files):
    for fn in files:
        tally = {}
        left = []
        n = 0
        for line in open(fn):
            if "NEEDS-PDE" not in line:
                continue
            kind, k, E, L, B, C = parse_line(line)
            n += 1
            if kind == "point" and L is not None:
                assert sorted(eigenspace(L, B, C)) == sorted(E)
                st, k2_, E2 = classify_point(L, B, C)
                assert st == "NEEDS-PDE" and k2_ == k
            v, b, tool = pass3_verdict(E, k, L, B, C)
            key = (kind, v, tool if v == "ELIMINATED" else "-")
            tally[key] = tally.get(key, 0) + 1
            if v != "ELIMINATED":
                left.append((kind, k, E, B, C))
        print("%s: %d Pass 2 NEEDS-PDE entries" % (fn, n))
        for key in sorted(tally):
            print("  %-6s %-11s %-12s %d" % (key + (tally[key],)))
        nt = {}
        for kind, k, E, B, C in left:
            nt[len(E)] = nt.get(len(E), 0) + 1
        print("  still open: %d, by |E|: %s" % (len(left), sorted(nt.items())))


def run_triples3(mb, bmin, bmax, workers):
    import multiprocessing as mp
    cand = set()
    with mp.Pool(workers) as pool:
        for part in pool.imap_unordered(
                triple_task, [(x, mb, F(bmin), F(bmax)) for x in range(1, mb + 1)]):
            cand.update(part)
    tally = {}
    left = []
    for B, C, L in sorted(cand):
        st, k, E = classify_point(L, B, C)
        if st == "NEEDS-PDE":
            v, b, tool = pass3_verdict(E, k, L, B, C)
            st = v if v != "ELIMINATED" else "P3-" + tool
            if v != "ELIMINATED":
                left.append((B, C, L, k, E, b))
        tally[st] = tally.get(st, 0) + 1
    print("triple points %s < B <= %s (mb=%d): %d" % (bmin, bmax, mb, len(cand)))
    print("verdicts: %s" % sorted(tally.items()))
    for B, C, L, k, E, b in left[:30]:
        print("  open B=%s C=%s L=%s k=%d best=%s E=%s" % (B, C, L, k, b, E))


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "family":
        run_family(int(arg("--mmax", "30")))
    elif mode == "fkgap":
        run_fkgap(int(arg("--bmax", "400")))
    elif mode == "survivors":
        run_survivors([f for f in sys.argv[2:] if not f.startswith("--")])
    elif mode == "triples":
        run_triples3(int(arg("--mb", "33")), F(arg("--bmin", "1")), F(arg("--bmax", "4")),
                     int(arg("--workers", "4")))
    else:
        raise SystemExit(__doc__)

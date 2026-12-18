#!/usr/bin/env python3
"""Pass 6 for Courant-sharp Dirichlet eigenvalues of [0,1]x[0,b]x[0,c],
B = 1/b^2, C = 1/c^2, 1 <= B <= C.  Exact arithmetic only (Fractions and
isqrt rational square-root bounds); floats only for printing.

Modes
  r2d [--bmin 8] [--bmax 37]
      2D lemma for the rectangle of ratio B, B in (bmin, bmax]:
      no 2D eigenvalue with sigma = L2/B >= 9 is Courant-sharp.
      Simple eigenvalues are excluded analytically (PASS6 section 2);
      this mode enumerates every degenerate value (resonance point)
      below the rigorous 2D Faber-Krahn cutoff and certifies each one.
  r3s6 [--btarget 8] [--depth 9] [--out FILE]
      p >= 2 cell cover for B > btarget, using the band theorem with the
      2D lemma of r2d in place of B > B_R2.  Every OPEN cell is written to
      FILE with its FK need (the B above which FK certifies it).
"""
import sys
from fractions import Fraction as F
from math import isqrt, gcd

import courant3d_pass4 as p4
from courant3d_pass4 import PI_HI, J0SQ_LO
from courant3d_pass2 import PI_LO, count_lt, k2, arg

sqrt_lo, sqrt_hi = p4.sqrt_lo, p4.sqrt_hi


# ------------------------------------------------------------------ r2d
def fk2_kills(L2, B, k):
    """Strict 2D Faber-Krahn: mu <= pi L2 / (j0^2 sqrt B) < k."""
    return PI_HI * L2 < k * J0SQ_LO * sqrt_lo(B)


def eig2(L2, B, nmax):
    out = []
    for n in range(1, nmax + 1):
        r = L2 - B * n * n
        if r >= 1 and r.denominator == 1:
            a = isqrt(r.numerator)
            if a * a == r:
                out.append((a, n))
    return sorted(out)


def cut2(B):
    """L2 above which FK2 kills every value at ratio B (lattice bound
    N(R) >= (pi/4) R/sqrtB - sqrtR - sqrt(R/B)): sqrt L2 >
    (sqrtB + 1) / (PI_LO/4 - PI_HI/J0SQ_LO)."""
    a = PI_LO / 4 - PI_HI / J0SQ_LO
    return ((sqrt_hi(B) + 1) / a) ** 2


def axis2(P):
    """Valid 2D bounds for every u in span{sin(a x) sin(n y)}: common
    coordinate (factor sin(v t), mu <= v * 1D count which is max other),
    gcd reduction.  Returns None when nothing applies."""
    c = []
    for i in (0, 1):
        vals = {q[i] for q in P}
        if len(vals) == 1:
            c.append(vals.pop() * max(q[1 - i] for q in P))
        g = 0
        for q in P:
            g = gcd(g, q[i])
        if g > 1:
            Ps = [tuple(v // g if j == i else v for j, v in enumerate(q)) for q in P]
            b = axis2(Ps) if len(set(Ps)) > 1 else Ps[0][0] * Ps[0][1]
            if b is not None:
                c.append(g * b)
    return min(c) if c else None


def sep2(P):
    """Separation lemma (PASS6 section 3) for E = {(1,3),(m,n)}, n in {1,2}:
    u/(sin x sin y) = a f(y) + b h(y) U_{m-1}(cos x).  n = 1: mu <= m + ceil(m/2);
    n = 2: mu <= m + 1.  Returns None when the shape does not match."""
    Q = sorted(set(P))
    if len(Q) != 2 or (1, 3) not in Q:
        return None
    m, n = [q for q in Q if q != (1, 3)][0]
    if n == 1:
        return m + (m + 1) // 2
    if n == 2:
        return m + 1
    return None


def run_r2d(bmin, bmax):
    bmin, bmax = F(bmin), F(bmax)
    Lc = cut2(bmax)
    nmax = isqrt(int(Lc / bmin)) + 1
    mmax = isqrt(int(Lc)) + 1
    seen = set()
    stats = {"fk": 0, "axis": 0, "sep": 0, "open": 0, "below9": 0}
    opens = []
    for n1 in range(1, nmax + 1):
        for n2 in range(n1 + 1, nmax + 1):
            for m2 in range(1, mmax + 1):
                for m1 in range(m2 + 1, mmax + 1):
                    B = F(m1 * m1 - m2 * m2, n2 * n2 - n1 * n1)
                    if B <= bmin or B > bmax:
                        continue
                    L2 = m1 * m1 + B * n1 * n1
                    if L2 > cut2(B):
                        continue
                    if L2 < 9 * B:
                        stats["below9"] += 1
                        continue
                    key = (B, L2)
                    if key in seen:
                        continue
                    seen.add(key)
                    P = eig2(L2, B, nmax + 2)
                    k = k2(L2, B)
                    if fk2_kills(L2, B, k):
                        stats["fk"] += 1
                        continue
                    ab = axis2(P)
                    if ab is not None and ab < k:
                        stats["axis"] += 1
                        continue
                    sb = sep2(P)
                    if sb is not None and sb < k:
                        stats["sep"] += 1
                        print("  sep B=%s L2=%s k=%d E=%s mu<=%d" % (B, L2, k, P, sb))
                        continue
                    stats["open"] += 1
                    opens.append((B, L2, k, P, ab))
    print("R2D B in (%s, %s], 2D FK cutoff at bmax %.2f, nmax %d mmax %d"
          % (bmin, bmax, float(Lc), nmax, mmax))
    print("degenerate values with sigma >= 9: %d (FK %d, axis %d, sep %d, OPEN %d); "
          "pairs with sigma < 9 skipped: %d"
          % (len(seen), stats["fk"], stats["axis"], stats["sep"], stats["open"],
             stats["below9"]))
    for B, L2, k, P, ab in opens[:40]:
        print("  open B=%s L2=%s k=%d E=%s axis=%s" % (B, L2, k, P, ab))


# ------------------------------------------------------------------ r3s6
def band6_ok(sa, sb, ga, gb):
    """Band Reduction Theorem hypotheses (PASS5 section 2) on the cell;
    the 2D input is the r2d lemma, valid for every B > 8."""
    if ga < 1:
        return False
    if sb > 1 + 9 * ga or sb > 4 + 4 * ga:
        return False
    return max(sa - gb, p4.s0_of(ga) - ga) >= 9


def run_r3s6(btarget, depth, out):
    btarget = F(btarget)
    worst = F(0)
    nfk = nband = 0
    opened = []
    gmin, gmax, gstep = F(1), F(66), F(1, 6)
    stack = []
    g = gmin
    while g < gmax:
        smx = p4.smax_of(g + gstep, btarget)
        s = p4.s0_of(g)
        while s < smx:
            stack.append((s, s + 4, g, g + gstep, 0))
            s += 4
        g += gstep
    while stack:
        sa, sb, ga, gb, d = stack.pop()
        if sb < p4.s0_of(ga) or sa > p4.smax_of(gb, btarget):
            continue
        nd = p4.r3_need(sa, sb, ga, gb)
        if nd is not None and nd <= btarget:
            worst = max(worst, nd)
            nfk += 1
            continue
        if band6_ok(sa, sb, ga, gb):
            nband += 1
            continue
        if d >= depth:
            opened.append((ga, gb, sa, sb, nd))
            continue
        sm, gm = (sa + sb) / 2, (ga + gb) / 2
        for c in ((sa, sm, ga, gm), (sm, sb, ga, gm), (sa, sm, gm, gb), (sm, sb, gm, gb)):
            stack.append(c + (d + 1,))
    with open(out, "w") as fh:
        for ga, gb, sa, sb, nd in sorted(opened):
            fh.write("%s %s %s %s %s\n" % (ga, gb, sa, sb, "inf" if nd is None else nd))
    print("R3S6 B > %s depth %d: FK cells %d (max need %.4f), band cells %d, OPEN %d"
          % (btarget, depth, nfk, float(worst), nband, len(opened)))
    if opened:
        nds = [c[4] for c in opened]
        print("open: gamma in [%.4f, %.4f], s in [%.4f, %.4f], max need %s"
              % (float(min(c[0] for c in opened)), float(max(c[1] for c in opened)),
                 float(min(c[2] for c in opened)), float(max(c[3] for c in opened)),
                 "inf" if None in nds else "%.4f" % float(max(nds))))


# ------------------------------------------------------------------ r3e
# Exact classification of every degenerate eigenvalue in the box
#   R = {bmin <= B <= bmax, B <= C <= gmax B, L <= smax B}
# that contains a state with p >= 2.  A degenerate eigenvalue lies on the
# resonance line Q(s1) = Q(s2) of some pair; every state with Q <= smax B
# is in the finite list S, so on each line the eigenspace E and the index k
# are constant between the exact crossing points with the other states of S.
# Each open piece and each crossing point gets the Pass 4 mode tools, then
# the strict FK inequality (Sturm on the piece, exact at a point).
from courant3d_pass2 import k_of, eigenspace, pmul, padd, peval, roots_in
import courant3d_pass3 as p3

R3E = {}


def _Q(s):
    return (s[0] * s[0], s[1] * s[1], s[2] * s[2])


def r3e_verdict(E, k, L, B, C):
    """(verdict, tool).  Tools: product (CS), pass3 tools, AXIS, then ZSPLIT
    (mid-slice lemma, flagged separately), then FK at the point."""
    if any(s[0] * s[1] * s[2] == k for s in E):
        return "CS-PRODUCT", "product"
    v, b, t = p3.pass3_verdict(E, k, L, B, C)
    if v == "ELIMINATED":
        return "ELIM", t
    a = p4.axis_bound(E)
    if a is not None and a < k:
        return "ELIM", "AXIS"
    z = p4.zsplit_direct(E)
    if z is not None and z < k:
        return "ELIM", "ZSPLIT"
    return "OPEN", "none"


def r3e_task(i):
    S, lim = R3E["S"], R3E["lim"]
    bmin, bmax, gmax, smax = lim
    s1 = S[i]
    res = []
    for s2 in S[i + 1:]:
        if s1[2] < 2 and s2[2] < 2:
            continue
        q1, q2 = _Q(s1), _Q(s2)
        a0, a1, a2 = q1[0] - q2[0], q1[1] - q2[1], q1[2] - q2[2]
        # line a0 + a1 B + a2 C = 0, parametrised as (B, C) = P0 + t P1
        if a2 != 0:
            P0, P1 = (F(0), F(-a0, a2)), (F(1), F(-a1, a2))
        elif a1 != 0:
            P0, P1 = (F(-a0, a1), F(0)), (F(0), F(1))
        else:
            continue
        # linear constraints c0 + c1 t >= 0
        Lc = (q1[0] + q1[1] * P0[0] + q1[2] * P0[1], q1[1] * P1[0] + q1[2] * P1[1])
        cons = [(P0[0] - bmin, P1[0]), (bmax - P0[0], -P1[0]),
                (P0[1] - P0[0], P1[1] - P1[0]), (gmax * P0[0] - P0[1], gmax * P1[0] - P1[1]),
                (smax * P0[0] - Lc[0], smax * P1[0] - Lc[1])]
        lo, hi, ok = None, None, True
        for c0, c1 in cons:
            if c1 == 0:
                if c0 < 0:
                    ok = False
                continue
            r = -c0 / c1
            if c1 > 0:
                lo = r if lo is None else max(lo, r)
            else:
                hi = r if hi is None else min(hi, r)
        if not ok or lo is None or hi is None or lo > hi:
            continue
        pts = {lo, hi}
        for s in S:
            q = _Q(s)
            d0 = q[0] + q[1] * P0[0] + q[2] * P0[1] - Lc[0]
            d1 = q[1] * P1[0] + q[2] * P1[1] - Lc[1]
            if d1 != 0:
                t = -d0 / d1
                if lo <= t <= hi:
                    pts.add(t)
        pts = sorted(pts)
        for t in pts:
            B, C = P0[0] + t * P1[0], P0[1] + t * P1[1]
            L = Lc[0] + t * Lc[1]
            res.append(("pt", (B, C, L)))
        for u, v in zip(pts, pts[1:]):
            w = (u + v) / 2
            B, C = P0[0] + w * P1[0], P0[1] + w * P1[1]
            L = Lc[0] + w * Lc[1]
            k = k_of(L, B, C)
            E = sorted(eigenspace(L, B, C))
            vd, tool = r3e_verdict(E, k, L, B, C)
            if vd == "OPEN" or tool == "ZSPLIT":
                # FK on the closed piece: 16 PI_LO^2 k^2 B C - 9 L^3 > 0 at
                # every t in [u, v] kills; P has degree <= 3 in t
                P = padd([x * 16 * PI_LO ** 2 * k * k for x in pmul([P0[0], P1[0]], [P0[1], P1[1]])],
                         [-9 * x for x in pmul(Lc, pmul(Lc, Lc))])
                if peval(P, u) > 0 and peval(P, v) > 0 and not roots_in(P, u, v):
                    vd, tool = "ELIM", "FK"
            # cap data for the nodal certifier: the scaled function v does not
            # depend on (B, C); the FK cap 3 L^1.5 / (4 pi sqrt(BC)) on [u, v]
            # is at most 3 Lmax^1.5 / (4 pi sqrt(Bmin Cmin)) (B, C, L affine in t)
            Bu, Bv_ = P0[0] + u * P1[0], P0[0] + v * P1[0]
            Cu, Cv_ = P0[1] + u * P1[1], P0[1] + v * P1[1]
            cap = (min(Bu, Bv_), min(Cu, Cv_), max(Lc[0] + u * Lc[1], Lc[0] + v * Lc[1]))
            res.append(("pc", vd, tool, tuple(E), k, (s1, s2, u, v), cap))
    return res


def run_r3e(bmin, bmax, gmax, smax, workers, out):
    import multiprocessing as mp
    bmin, bmax, gmax, smax = F(bmin), F(bmax), F(gmax), F(smax)
    S = []
    for p in range(1, 10):
        for n in range(1, 10):
            for m in range(1, 200):
                if F(m * m) / bmax + n * n + p * p > smax:
                    break
                S.append((m, n, p))
    R3E["S"], R3E["lim"] = S, (bmin, bmax, gmax, smax)
    print("R3E B in [%s, %s], C <= %s B, L <= %s B: |S| = %d" % (bmin, bmax, gmax, smax, len(S)))
    pieces, points = {}, set()
    with mp.Pool(workers) as pool:
        for part in pool.imap_unordered(r3e_task, range(len(S)), chunksize=4):
            for r in part:
                if r[0] == "pt":
                    points.add(r[1])
                else:
                    pieces[(r[3], r[4], r[5])] = (r[1], r[2], r[6])
    tally = {}
    bad = []
    zs = {}

    def zadd(E, k, B, C, L):
        key = (E, k)
        if key not in zs or L ** 3 / (B * C) > zs[key][2] ** 3 / (zs[key][0] * zs[key][1]):
            zs[key] = (B, C, L)

    for key, (vd, tool, cap) in pieces.items():
        if tool == "ZSPLIT":
            zadd(key[0], key[1], *cap)
        tally[("pc", vd, tool)] = tally.get(("pc", vd, tool), 0) + 1
        if vd != "ELIM":
            bad.append(("pc", vd, key))
    for B, C, L in sorted(points):
        k = k_of(L, B, C)
        E = sorted(eigenspace(L, B, C))
        if len(E) < 2:
            continue
        vd, tool = r3e_verdict(E, k, L, B, C)
        if (vd == "OPEN" or tool == "ZSPLIT") and fk_kills3(L, B, C, k):
            vd, tool = "ELIM", "FK"
        if tool == "ZSPLIT":
            zadd(tuple(E), k, B, C, L)
        tally[("pt", vd, tool)] = tally.get(("pt", vd, tool), 0) + 1
        if vd != "ELIM":
            bad.append(("pt", vd, (B, C, L, k, tuple(E))))
    with open(out, "w") as fh:
        for b in bad:
            fh.write("%s\n" % (b,))
    # every ZSPLIT item, grouped by (E, k) with the largest FK cap, as
    # arguments for the nodal certifier (mode -1: cap from Bmin, Cmin, Lmax)
    with open(out + ".zsplit", "w") as fh:
        for (E, k), (B, C, L) in sorted(zs.items()):
            fh.write(" ".join(str(x) for x in [B.numerator, B.denominator, C.numerator, C.denominator,
                                               L.numerator, L.denominator, k] + [c for st in E for c in st]) + "\n")
    print("ZSPLIT groups (E, k) for the nodal certifier: %d" % len(zs))
    for kk in sorted(tally):
        print("  %s %s %s: %d" % (kk[0], kk[1], kk[2], tally[kk]))
    print("pieces %d, points %d, NOT ELIMINATED %d (written to %s)"
          % (len(pieces), len(points), len(bad), out))
    for b in bad[:25]:
        print("  ", b)


def fk_kills3(L, B, C, k):
    return 16 * PI_LO ** 2 * k * k * B * C > 9 * L ** 3


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "r2d":
        run_r2d(arg("--bmin", "8"), arg("--bmax", "37"))
    elif mode == "r3s6":
        run_r3s6(arg("--btarget", "8"), int(arg("--depth", "9")), arg("--out", "r3s6_open.txt"))
    elif mode == "r3e":
        run_r3e(arg("--bmin", "8"), arg("--bmax", "35"), arg("--gmax", "41/10"),
                arg("--smax", "81/4"), int(arg("--workers", "8")), arg("--out", "r3e_bad.txt"))
    else:
        sys.exit(__doc__)

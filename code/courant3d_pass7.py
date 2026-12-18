#!/usr/bin/env python3
"""WP4 Pass 7 for Courant-sharp (CS) Dirichlet eigenvalues of
[0,1]x[0,b]x[0,c], B = 1/b^2, C = 1/c^2, 1 <= B <= 8, B <= C <= 66 B.
Exact arithmetic only (Fractions, isqrt rational square-root bounds);
floats only for printing.  No Band Reduction Theorem, no Window Lemma,
no Lemma 2.1 (all three need B > 8 or B >= 3).

Modes
  r2d7 [--bmin 1] [--bmax 8] [--out FILE]
      every DEGENERATE 2D value Lambda of the rectangle of ratio B in
      [bmin, bmax] up to the exact 2D FK cutoff, ALL sigma (sigma < 9
      included).  Verdict per value: CS-PRODUCT (some state has a n = k),
      FK, AXIS, SEP (Lemma 3.1), or OPEN (written to FILE for the nodal
      certifier).  Simple 2D values are products: CS iff the closed product
      criterion holds (Pass 1, Theorem A); no enumeration needed.
  r3s7 [--btarget 1] [--depth 9] [--bcap 8] [--out FILE]
      p >= 2 cell cover of 1 <= g <= 66, s from 1 + 4 g (the least
      s = L/B of any p >= 2 state for every B > 0) to smax(g, btarget).
      A cell is closed when its FK need (least B above which the strict
      3D FK inequality holds on the whole cell) is <= btarget.  Open cells
      are summarised; cells with need >= bcap are also listed.
  r3e7 --ga GA --gb GB --smax S --lcap LC [--workers 8] [--out FILE]
      exact sweep of one gamma band of R_low (1 <= B <= 8, GA B <= C <= GB B,
      L <= S B, L <= LC), complete state set, Pass 6 verdict chain.
"""
import sys
from fractions import Fraction as F
from math import isqrt

import courant3d_pass4 as p4
import courant3d_pass6 as p6
from courant3d_pass2 import k2, arg

sqrt_lo, sqrt_hi = p4.sqrt_lo, p4.sqrt_hi


# ------------------------------------------------------------------ r2d7
def run_r2d7(bmin, bmax, out):
    bmin, bmax = F(bmin), F(bmax)
    Lc = p6.cut2(bmax)
    nmax = isqrt(int(Lc / bmin)) + 1
    mmax = isqrt(int(Lc)) + 1
    seen = set()
    stats = {}
    rows = []
    for n1 in range(1, nmax + 1):
        for n2 in range(n1 + 1, nmax + 1):
            for m2 in range(1, mmax + 1):
                for m1 in range(m2 + 1, mmax + 1):
                    B = F(m1 * m1 - m2 * m2, n2 * n2 - n1 * n1)
                    if B < bmin or B > bmax:
                        continue
                    L2 = m1 * m1 + B * n1 * n1
                    if L2 > p6.cut2(B):
                        continue
                    key = (B, L2)
                    if key in seen:
                        continue
                    seen.add(key)
                    P = p6.eig2(L2, B, nmax + 2)
                    k = k2(L2, B)
                    if any(a * n == k for a, n in P):
                        vd = "CS-PRODUCT"
                    elif p6.fk2_kills(L2, B, k):
                        vd = "FK"
                    else:
                        ab = p6.axis2(P)
                        sb = p6.sep2(P)
                        if ab is not None and ab < k:
                            vd = "AXIS"
                        elif sb is not None and sb < k:
                            vd = "SEP"
                        else:
                            vd = "OPEN"
                    stats[vd] = stats.get(vd, 0) + 1
                    if vd in ("CS-PRODUCT", "SEP", "OPEN"):
                        rows.append((vd, B, L2, k, P))
    rows.sort(key=lambda r: (r[1], r[2]))
    with open(out, "w") as fh:
        for vd, B, L2, k, P in rows:
            fh.write("%s B=%s L2=%s k=%d E=%s\n" % (vd, B, L2, k, P))
    print("R2D7 B in [%s, %s] (all sigma), 2D FK cutoff at bmax %.2f, nmax %d mmax %d"
          % (bmin, bmax, float(Lc), nmax, mmax))
    print("degenerate values: %d  %s" % (len(seen), sorted(stats.items())))
    for vd, B, L2, k, P in rows:
        if vd != "CS-PRODUCT":
            print("  %s B=%s L2=%s k=%d E=%s" % (vd, B, L2, k, P))


# ------------------------------------------------------------------ r3s7
def run_r3s7(btarget, depth, bcap, out):
    btarget, bcap = F(btarget), F(bcap)
    worst = F(0)
    nfk = 0
    opened = []
    gmin, gmax, gstep = F(1), F(66), F(1, 6)
    stack = []
    g = gmin
    while g < gmax:
        smx = p4.smax_of(g + gstep, btarget)
        s = 1 + 4 * g
        while s < smx:
            stack.append((s, s + 4, g, g + gstep, 0))
            s += 4
        g += gstep
    while stack:
        sa, sb, ga, gb, d = stack.pop()
        if sb < 1 + 4 * ga or sa > p4.smax_of(gb, btarget):
            continue
        nd = p4.r3_need(sa, sb, ga, gb)
        if nd is not None and nd <= btarget:
            worst = max(worst, nd)
            nfk += 1
            continue
        if d >= depth or (nd is not None and nd <= bcap and d >= depth - 3):
            opened.append((ga, gb, sa, sb, nd))
            continue
        sm, gm = (sa + sb) / 2, (ga + gb) / 2
        for c in ((sa, sm, ga, gm), (sm, sb, ga, gm), (sa, sm, gm, gb), (sm, sb, gm, gb)):
            stack.append(c + (d + 1,))
    hi = [c for c in opened if c[4] is None or c[4] > bcap]
    with open(out, "w") as fh:
        for ga, gb, sa, sb, nd in sorted(hi):
            fh.write("%s %s %s %s %s\n" % (ga, gb, sa, sb, "inf" if nd is None else nd))
    print("R3S7 B >= %s depth %d: FK cells %d (max need %.4f), OPEN %d, of which need > %s: %d"
          % (btarget, depth, nfk, float(worst), len(opened), bcap, len(hi)))
    if opened:
        nds = [c[4] for c in opened]
        print("open: gamma in [%.4f, %.4f], s in [%.4f, %.4f], max need %s"
              % (float(min(c[0] for c in opened)), float(max(c[1] for c in opened)),
                 float(min(c[2] for c in opened)), float(max(c[3] for c in opened)),
                 "inf" if None in nds else "%.4f" % float(max(nds))))
        # envelope in absolute L = s B with B <= min(need, bcap): L <= s_b * min(need, bcap)
        env, senv = {}, {}
        for ga, gb, sa, sb, nd in opened:
            b = bcap if nd is None else min(nd, bcap)
            key = int(ga)
            env[key] = max(env.get(key, F(0)), sb * b)
            senv[key] = max(senv.get(key, F(0)), sb)
        with open(out + ".bands", "w") as fh:
            for g_ in sorted(env):
                fh.write("%d %d %s %s\n" % (g_, g_ + 1, senv[g_], env[g_]))
        print("max L*  (= s B over open cells, B <= min(need, %s)) per integer gamma band:" % bcap)
        print("  " + " ".join("%d:%.0f" % (g_, float(v)) for g_, v in sorted(env.items())))
        smax = max(c[3] for c in opened)
        gm = max(c[1] for c in opened)
        print("R_low: 1 <= B <= %s, B <= C <= %s B, L <= %s B" % (bcap, gm, smax))


# ------------------------------------------------------------------ r3e7
# Exact sweep of one gamma band of R_low: 1 <= B <= 8, ga B <= C <= gb B,
# L <= smax B and L <= lcap.  Same verdict chain as Pass 6 r3e (product,
# pass3, AXIS, ZSPLIT, then FK on the closed piece via Sturm), but
#  * the state set S is COMPLETE for the box (no n, p < 10 truncation):
#    every state with Q <= L satisfies m^2 + n^2 + ga p^2 <= lcap and
#    m^2 / bmax + n^2 + ga p^2 <= smax because B >= 1, C >= ga B;
#  * crossing parameters are computed in exact integer arithmetic
#    (each crossing is t = -e0 / e1 with integers e0, e1).
R7 = {}


def _states(bmax, ga, smax, lcap):
    S = []
    p = 1
    while ga * p * p + 2 <= min(lcap, smax):
        n = 1
        while n * n + ga * p * p + 1 <= min(lcap, smax):
            m = 1
            while m * m + n * n + ga * p * p <= lcap and F(m * m) / bmax + n * n + ga * p * p <= smax:
                S.append((m * m, n * n, p * p))
                m += 1
            n += 1
        p += 1
    return S


def r3e7_task(i):
    S, (bmin, bmax, ga, gb, smax, lcap) = R7["S"], R7["lim"]
    q1 = S[i]
    res = []
    for q2 in S[i + 1:]:
        if q1[2] < 4 and q2[2] < 4:
            continue
        a0, a1, a2 = q1[0] - q2[0], q1[1] - q2[1], q1[2] - q2[2]
        # (B, C) = P0 + t P1 with integer-over-D coordinates
        if a2 != 0:
            P0, P1 = (F(0), F(-a0, a2)), (F(1), F(-a1, a2))
        elif a1 != 0:
            P0, P1 = (F(-a0, a1), F(0)), (F(0), F(1))
        else:
            continue
        Lc = (q1[0] + q1[1] * P0[0] + q1[2] * P0[1], q1[1] * P1[0] + q1[2] * P1[1])
        cons = [(P0[0] - bmin, P1[0]), (bmax - P0[0], -P1[0]),
                (P0[1] - ga * P0[0], P1[1] - ga * P1[0]), (gb * P0[0] - P0[1], gb * P1[0] - P1[1]),
                (smax * P0[0] - Lc[0], smax * P1[0] - Lc[1]), (lcap - Lc[0], -Lc[1])]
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
        # crossings: (q - q1) . (1, B, C) = 0 along the line; clear the
        # common denominator D of P0, P1 to get integers e0 + e1 t = 0
        D = 1
        for x in P0 + P1:
            D = D * x.denominator // __import__("math").gcd(D, x.denominator)
        u0, u1 = [int(x * D) for x in P0], [int(x * D) for x in P1]
        pts = {lo, hi}
        flo, fhi = float(lo), float(hi)
        for q in S:
            d0, d1, d2 = q[0] - q1[0], q[1] - q1[1], q[2] - q1[2]
            e1 = d1 * u1[0] + d2 * u1[1]
            if e1 == 0:
                continue
            e0 = d0 * D + d1 * u0[0] + d2 * u0[1]
            tf = -e0 / e1
            if flo - 1e-6 <= tf <= fhi + 1e-6:
                t = F(-e0, e1)
                if lo <= t <= hi:
                    pts.add(t)
        pts = sorted(pts)
        for t in pts:
            res.append(("pt", (P0[0] + t * P1[0], P0[1] + t * P1[1], Lc[0] + t * Lc[1])))
        for u, v in zip(pts, pts[1:]):
            w = (u + v) / 2
            B, C, L = P0[0] + w * P1[0], P0[1] + w * P1[1], Lc[0] + w * Lc[1]
            k = p6.k_of(L, B, C)
            E = sorted(p6.eigenspace(L, B, C))
            vd, tool = p6.r3e_verdict(E, k, L, B, C)
            if vd == "OPEN" or tool == "ZSPLIT":
                P = p6.padd([x * 16 * p6.PI_LO ** 2 * k * k for x in p6.pmul([P0[0], P1[0]], [P0[1], P1[1]])],
                            [-9 * x for x in p6.pmul(Lc, p6.pmul(Lc, Lc))])
                if p6.peval(P, u) > 0 and p6.peval(P, v) > 0 and not p6.roots_in(P, u, v):
                    vd, tool = "ELIM", "FK"
            Bu, Bv_ = P0[0] + u * P1[0], P0[0] + v * P1[0]
            Cu, Cv_ = P0[1] + u * P1[1], P0[1] + v * P1[1]
            cap = (min(Bu, Bv_), min(Cu, Cv_), max(Lc[0] + u * Lc[1], Lc[0] + v * Lc[1]))
            res.append(("pc", vd, tool, tuple(E), k, (q1, q2, u, v), cap, (B, C, L)))
    return res


def run_r3e7(ga, gb, smax, lcap, workers, out, bmin="1", bmax="8"):
    import multiprocessing as mp
    lim = tuple(F(x) for x in (bmin, bmax, ga, gb, smax, lcap))
    S = _states(lim[1], lim[2], lim[4], lim[5])
    R7["S"], R7["lim"] = S, lim
    print("R3E7 B in [%s, %s], %s B <= C <= %s B, L <= %s B, L <= %s: |S| = %d"
          % (bmin, bmax, ga, gb, smax, lcap, len(S)), flush=True)
    pieces, points = {}, set()
    with mp.Pool(workers) as pool:
        for part in pool.imap_unordered(r3e7_task, range(len(S)), chunksize=2):
            for r in part:
                if r[0] == "pt":
                    points.add(r[1])
                else:
                    pieces[(r[3], r[4], r[5])] = (r[1], r[2], r[6], r[7])
    tally, bad, grp = {}, [], {}

    def gadd(E, k, B, C, L, why):
        # group every non-ELIM (E, k) and every ZSPLIT (E, k) for the nodal
        # certifier; keep the largest FK cap L^3 / (B C) of the group
        key = (tuple(E), k)
        old = grp.get(key)
        if old is None or L ** 3 / (B * C) > old[2] ** 3 / (old[0] * old[1]):
            grp[key] = (B, C, L, why)

    for key, (vd, tool, cap, mid) in pieces.items():
        tally[("pc", vd, tool)] = tally.get(("pc", vd, tool), 0) + 1
        if tool == "ZSPLIT" or vd == "OPEN":
            gadd(key[0], key[1], *cap, why=tool)
        if vd != "ELIM":
            bad.append(("pc", vd, key[0], key[1], mid))
    for B, C, L in sorted(points):
        E = sorted(p6.eigenspace(L, B, C))
        if len(E) < 2 or max(s[2] for s in E) < 2:
            continue
        k = p6.k_of(L, B, C)
        vd, tool = p6.r3e_verdict(E, k, L, B, C)
        if (vd == "OPEN" or tool == "ZSPLIT") and p6.fk_kills3(L, B, C, k):
            vd, tool = "ELIM", "FK"
        tally[("pt", vd, tool)] = tally.get(("pt", vd, tool), 0) + 1
        if tool == "ZSPLIT" or vd == "OPEN":
            gadd(E, k, B, C, L, why=tool)
        if vd != "ELIM":
            bad.append(("pt", vd, tuple(E), k, (B, C, L)))
    with open(out, "w") as fh:
        for b in bad:
            fh.write("%s\n" % (b,))
    with open(out + ".cert", "w") as fh:
        for (E, k), (B, C, L, why) in sorted(grp.items()):
            fh.write(" ".join(str(x) for x in [B.numerator, B.denominator, C.numerator, C.denominator,
                                               L.numerator, L.denominator, k] + [c for st in E for c in st]) + "\n")
    for kk in sorted(tally):
        print("  %s %s %s: %d" % (kk[0], kk[1], kk[2], tally[kk]))
    cs = [b for b in bad if b[1] == "CS-PRODUCT"]
    print("pieces %d, points %d, not ELIM %d (CS-PRODUCT %d, OPEN %d), certifier groups %d"
          % (len(pieces), len(points), len(bad), len(cs), len(bad) - len(cs), len(grp)))


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "r2d7":
        run_r2d7(arg("--bmin", "1"), arg("--bmax", "8"), arg("--out", "r2d7.txt"))
    elif mode == "r3s7":
        run_r3s7(arg("--btarget", "1"), int(arg("--depth", "9")), arg("--bcap", "8"),
                 arg("--out", "r3s7_open.txt"))
    elif mode == "r3e7":
        run_r3e7(arg("--ga", "1"), arg("--gb", "2"), arg("--smax", "20"), arg("--lcap", "100"),
                 int(arg("--workers", "8")), arg("--out", "r3e7_bad.txt"))
    else:
        sys.exit(__doc__)

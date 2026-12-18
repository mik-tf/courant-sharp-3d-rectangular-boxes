#!/usr/bin/env python3
"""Pass 5 for Courant-sharp Dirichlet eigenvalues of [0,1]x[0,b]x[0,c],
B = 1/b^2, C = 1/c^2, 1 <= B <= C.  Pure Python, exact arithmetic
(Fractions; square roots are rational lower/upper bounds from isqrt, see
courant3d_pass4.sqrt_lo / sqrt_hi).  No floating point enters any
certified inequality; floats are used only for printing.

Modes
  r2x                       exact worst value of the 2D reduction
                            certificate (Pass 4 r2), returned as a Fraction.
  r3s [--btarget 37] [--depth 9] [--gmin 1] [--gmax 66]
                            p >= 2 region: every cell is certified either by
                            the 3D Faber-Krahn count (need <= btarget) or by
                            the Band Reduction Theorem (PASS5 markdown,
                            section 3).  Prints the number of OPEN cells.
  famfk                     family B = C = (M^2-1)/3, M >= 8 (B >= 21):
                            exact FK certificate on s = L/B in [10, smax],
                            plus the exact check of the inequality used in
                            the hand proof below s = 10.
  b7                        exact checks behind the hand proof of the
                            case B = 7, C = 56/3, L = 248/3, k = 13.
  slabx [--k 66]            Pass 1 slab lemma (C >= K B: no CS at L >= 1+B+4C),
                            redone in exact arithmetic.
  idx3                      exact data of the remaining index-3 cases.
"""
import sys
from fractions import Fraction as F
from math import isqrt

import courant3d_pass4 as p4
from courant3d_pass4 import PI_HI, GAP_LO
from courant3d_pass2 import PI_LO, k_of, eigenspace, k2, arg

sqrt_lo, sqrt_hi = p4.sqrt_lo, p4.sqrt_hi


# ------------------------------------------------------------------ r2x
def r2_exact():
    """Same certificate as courant3d_pass4.run_r2, returns the exact worst
    need (B_R2) as a Fraction, or None on failure."""
    c_hi = p4.PI_HI / p4.J0SQ_LO
    a = PI_LO / 4 - c_hi
    sig_end = F(int((2 / a) ** 2) + 1)
    h = F(1, 64)
    sa = F(9)
    worst = F(0)
    while sa < sig_end:
        sb = sa + h
        terms = sorted((sqrt_lo(sa - n * n) for n in range(1, isqrt(int(sb)) + 2)
                        if sa - n * n > 0), reverse=True)
        nd = p4.need_from_terms(terms, c_hi * sb)
        if nd is None:
            return None
        worst = max(worst, nd)
        sa = sb
    return worst


def run_r2x():
    w = r2_exact()
    print("B_R2 exact = %s ~ %.6f" % (w, float(w)))
    print("B_R2 < 37: %s" % (w is not None and w < 37))


# ------------------------------------------------------------------ r3s
def band_ok(sa, sb, ga, gb, btarget, br2):
    """Band Reduction Theorem hypotheses on the whole cell, for B > btarget:
    gamma >= 1 (gamma = 1 exactly is the family B = C, treated separately),
    s <= 1 + 9 gamma, s <= 4 + 4 gamma, sigma = s - gamma >= 9, B > B_R2.
    In the p >= 2 region s >= s0(gamma), and s0(g) - g is nondecreasing,
    so sigma >= max(sa - gb, s0(ga) - ga)."""
    if ga < 1 or btarget < br2:
        return False
    if sb > 1 + 9 * ga or sb > 4 + 4 * ga:
        return False
    return max(sa - gb, p4.s0_of(ga) - ga) >= 9


def run_r3s(btarget, depth, gmin, gmax):
    btarget = F(btarget)
    br2 = r2_exact()
    print("B_R2 exact ~ %.6f; band theorem usable: %s" % (float(br2), btarget >= br2))
    worst = F(0)
    nfk = nband = 0
    opened = []
    gstep = min(F(1, 6), gmax - gmin)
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
        if band_ok(sa, sb, ga, gb, btarget, br2):
            nband += 1
            continue
        if d >= depth:
            opened.append((ga, gb, sa, sb))
            continue
        sm, gm = (sa + sb) / 2, (ga + gb) / 2
        for c in ((sa, sm, ga, gm), (sm, sb, ga, gm), (sa, sm, gm, gb), (sm, sb, gm, gb)):
            stack.append(c + (d + 1,))
    print("R3S gamma in [%s, %s], B > %s, depth %d" % (gmin, gmax, btarget, depth))
    print("cells certified by FK: %d (max need %.4f)" % (nfk, float(worst)))
    print("cells certified by the band theorem: %d" % nband)
    print("OPEN cells: %d" % len(opened))
    for c in opened[:20]:
        print("  open gamma [%.5f, %.5f] s [%.5f, %.5f]" % tuple(float(x) for x in c))


# ------------------------------------------------------------------ slabx
def slab_G(t0, t1, e):
    """Exact lower bound, on t = L/C in [t0, t1], for (N(L) - FK(L)) / (C/sqrtB)
    with N(L) = #{Q < L} >= sum_p N2(L - C p^2),
    N2(R) >= (pi/4) R/sqrtB - sqrtR - sqrt(R/B), FK(L) = (3/(4 pi)) L^1.5/sqrt(BC),
    and e >= (1 + sqrtB)/sqrtC."""
    main = F(0)
    sq = F(0)
    p = 1
    while p * p < t1:
        main += max(F(0), t0 - p * p)
        sq += sqrt_hi(t1 - p * p)
        p += 1
    fkc = 3 / (4 * PI_LO)
    return (PI_LO / 4) * main - fkc * t1 * sqrt_hi(t1) - e * sq


def run_slabx(kk, depth):
    """Slab lemma, exact: C >= kk B, B >= 1 gives e = (1+sqrtB)/sqrtC <= 2/sqrt(kk).
    Analytic tail: G >= GAP t^1.5 - (pi/4)(1+e) t + pi/12 > 0 for
    sqrt t >= (pi/4)(1+e)/GAP.  Finite part [4, T] by exact bisection."""
    e = sqrt_hi(F(4, kk))
    T = ((PI_HI / 4) * (1 + e) / GAP_LO) ** 2
    T = F(int(T) + 1)
    print("slab K = %d: e <= %.6f, tail start T <= %s" % (kk, float(e), T))
    stack = []
    t = F(4)
    h = F(1, 8)
    while t < T:
        stack.append((t, t + h, 0))
        t += h
    ncell = 0
    nopen = 0
    worst = None
    while stack:
        a, b, d = stack.pop()
        g = slab_G(a, b, e)
        if g > 0:
            ncell += 1
            worst = g if worst is None else min(worst, g)
            continue
        if d >= depth:
            nopen += 1
            if nopen <= 10:
                print("  OPEN t in [%s, %s]" % (a, b))
            continue
        m = (a + b) / 2
        stack.append((a, m, d + 1))
        stack.append((m, b, d + 1))
    print("certified cells: %d, min margin %.6f, OPEN: %d" % (ncell, float(worst), nopen))
    print("SLAB K=%d: %s" % (kk, "PASS" if nopen == 0 else "FAIL"))


# ------------------------------------------------------------------ famfk
def run_famfk():
    B0 = F(21)                       # M = 8
    smax = p4.smax_of(F(1), B0)
    print("family B = C >= 21: smax(L0_cut / B) <= %.4f" % float(smax))
    h = F(1, 16)
    sa = F(10)
    worst = F(0)
    nfail = 0
    ncell = 0
    while sa < smax:
        sb = sa + h
        ncell += 1
        nd = p4.r3_need(sa, sb, F(1), F(1))
        if nd is None or nd >= B0:
            nfail += 1
            print("  FAIL s in [%s, %s] need %s" % (sa, sb, nd))
        else:
            worst = max(worst, nd)
        sa = sb
    print("FK cells on s in [10, %.4f], step 1/16: %d, failures %d, max need %.4f (< 21)"
          % (float(smax), ncell, nfail, float(worst)))
    # hand-proof inequality: sqrt(B) * f(2) > 3 with f(2) = sqrt8 + 2 sqrt5 - 3 sqrt2,
    # and f'(t) < 0 on (0, 2]: 1/(2 sqrt6) + 1/sqrt3 < 3/(2 sqrt2).
    f2 = sqrt_lo(8) + 2 * sqrt_lo(5) - 3 * sqrt_hi(2)
    d1 = 1 / (2 * sqrt_lo(6)) + 1 / sqrt_lo(3) - 3 / (2 * sqrt_hi(2))
    print("f(2) >= %.6f > 3/sqrt(21): %s" % (float(f2), f2 * sqrt_lo(21) > 3))
    print("sup f' on (0,2] <= %.6f < 0: %s" % (float(d1), d1 < 0))
    # exact small-M scan is done by courant3d_pass4.py family (M = 2..30)


# ------------------------------------------------------------------ b7
def U5(X):
    return 32 * X ** 5 - 32 * X ** 3 + 6 * X


def run_b7():
    B, C, L = F(7), F(56, 3), F(248, 3)
    E = eigenspace(L, B, C)
    k = k_of(L, B, C)
    print("B=7 C=56/3 L=248/3: E = %s, k = %d" % (sorted(E), k))
    ok = sorted(E) == sorted([(6, 2, 1), (1, 3, 1), (1, 1, 2)]) and k == 13
    # 2D data: A has eigenvalue L - C = 64 for -(dxx + 7 dyy), W has L - 4C = 8
    print("L - C = %s, L - 4C = %s, k2D(64; 1, 7) = %d" % (L - C, L - 4 * C, k2(L - C, B)))
    ok = ok and L - C == 64 and L - 4 * C == 8 and k2(F(64), B) == 13
    # U5 = U_5(cos), sin 6x / sin x.  U5' = 160 X^4 - 96 X^2 + 6, roots
    # X^2 = (96 +- sqrt(5376)) / 320, both in (0, 1): 4 interior critical points.
    disc = 96 * 96 - 4 * 160 * 6
    r_lo = [(96 - sqrt_hi(disc)) / 320, (96 + sqrt_lo(disc)) / 320]
    r_hi = [(96 - sqrt_lo(disc)) / 320, (96 + sqrt_hi(disc)) / 320]
    print("disc = %d > 0, X^2 roots in [%.6f, %.6f], [%.6f, %.6f]"
          % (disc, float(r_lo[0]), float(r_hi[0]), float(r_lo[1]), float(r_hi[1])))
    ok = ok and disc > 0 and r_lo[0] > 0 and r_hi[1] < 1 and r_hi[0] < r_lo[1]
    # |U5| at the 4 interior critical points (x = +-sqrt(root), U5 odd):
    # rational enclosure of x, then |U5(x)| <= |U5(end)| + sup|U5'| * width.
    for j in range(2):
        xl, xh = sqrt_lo(r_lo[j]), sqrt_hi(r_hi[j])
        # |U5'| <= 160 + 96 + 6 on [-1, 1]
        vmax = max(abs(U5(xl)), abs(U5(xh))) + 262 * (xh - xl)
        print("critical point %d: x in [%.8f, %.8f], |U5| <= %.6f < 6: %s"
              % (j, float(xl), float(xh), float(vmax), vmax < 6))
        ok = ok and vmax < 6
    print("U5(1) = %s, U5(-1) = %s" % (U5(F(1)), U5(F(-1))))
    ok = ok and U5(F(1)) == 6 and U5(F(-1)) == -6
    # nodal counts of the pure states: (6,2) -> 12, (1,3) -> 3; W = sin x sin y -> 1
    print("pure counts: 6*2 = 12, 1*3 = 3; mid-slice bound max(12, 7, 2*1) = 12 < k = 13")
    print("B7 CHECK: %s" % ("PASS" if ok else "FAIL"))


# ------------------------------------------------------------------ idx3
IDX3 = [                         # (k, B, C, status)
    (11, F(1), F(11, 8), "OPEN"),
    (15, F(75, 49), F(120, 49), "OPEN"),
    (10, F(8, 5), F(8, 5), "OPEN"),
    (13, F(3), F(3), "OPEN"),
    (12, F(1), F(1), "CLOSED (cube, Helffer-Kiwan)"),
]


def run_idx3():
    for kk, B, C, st in IDX3:
        # locate the eigenvalue: index k = kk, eigenspace with some index >= 3 on
        # every axis
        found = None
        lam = set()
        for m in range(1, 8):
            for n in range(1, 8):
                for p in range(1, 8):
                    lam.add(m * m + n * n * B + p * p * C)
        for L in sorted(lam):
            if k_of(L, B, C) != kk:
                continue
            E = eigenspace(L, B, C)
            if len(E) >= 2 and all(max(e[i] for e in E) >= 3 for i in range(3)):
                found = (L, E)
                break
        if found:
            L, E = found
            print("B=%s C=%s L=%s k=%d E=%s  %s"
                  % (B, C, L, k_of(L, B, C), sorted(E), st))
        else:
            print("B=%s C=%s: no index-3 eigenvalue found" % (B, C))


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    if mode == "r2x":
        run_r2x()
    elif mode == "r3s":
        run_r3s(F(arg("--btarget", "37")), int(arg("--depth", "9")),
                F(arg("--gmin", "1")), F(arg("--gmax", "66")))
    elif mode == "famfk":
        run_famfk()
    elif mode == "b7":
        run_b7()
    elif mode == "slabx":
        run_slabx(int(arg("--k", "66")), int(arg("--depth", "30")))
    elif mode == "idx3":
        run_idx3()
    else:
        print(__doc__)

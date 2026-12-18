#!/usr/bin/env python3
"""Pass 4 for Courant-sharp Dirichlet eigenvalues of [0,1]x[0,b]x[0,c],
B = 1/b^2, C = 1/c^2, 1 <= B <= C.  Pure Python, exact arithmetic
(Fractions; square roots are rational lower/upper bounds from isqrt).

Modes
  survivors FILE [FILE...]  Pass 3 survivors (full_b4 / full_b8 lists of the
                            Pass 2 output) re-examined with Z-split and AXIS.
  triples --bmin --bmax --mb [--workers 3]
                            exact triple-point sweep, Pass 3 + Z-split + AXIS.
  window   [--mmax 40]      Window Lemma checks (exact): every eigenvalue
                            1+4B+C < L < 1+min(9B+C, 4B+4C) with B >= 3 has
                            window shape and ATL bound < k.
  r2                        certificate: 2D reduction region, explicit B_R2.
  r3 [--btarget 1000] [--depth 9] [--gmin 1] [--gmax 66]
                            certificate: p >= 2 region, explicit B_R3 and the
                            residual FK-gap band.
  band [--b0 1000] [--mmax 80] [--gl --gh --exc]
                            exact eigenspaces inside the FK-gap band at
                            B > b0: two-state coincidence points with gamma
                            on the grid 1/24 (a sample, not exhaustive),
                            Pass 4 verdicts.
  family [--mmax 10]        B = C = (M^2-1)/3: full exact scan up to L0_cut.

New tool (valid for EVERY non-zero u in the eigenspace E):
  ZSPLIT  if every state has z-mode in {1,2}, u = sin z (A + 2 cos z W) and
          the positive set of u has as many components as {A + 2|W| > 0}
          = {A+2W > 0} u {A-2W > 0}; hence mu(u) <= mu(A+2W) + mu(A-2W)
          <= 2 * sup2D(P), P = projected (x,y) modes.  If only one z-mode p
          occurs, mu(u) = p * mu(h).  sup2D: single mode a*b; common
          ellipse a^2 + r b^2 = const (Courant, index k2); an axis with
          values {1,2} (same split in 2D plus the 1D bound: a sine
          polynomial of degree N has at most N nodal intervals); a single
          value v (v * max other); and the gcd reduction in every axis.
          PASS4 markdown, section 3.
  AXIS    if every state has at most one index != 1, then
          u / (sin x sin y sin z) = f(cos x) + h(cos y) + g(cos z); every
          component of {u > 0} contains a whole component of the local-max
          set of the sum on the closed cube, which is a product of 1D
          local-max sets; hence mu(u) <= Mx My Mz + Nx Ny Nz with per-axis
          M + N <= m, |M - N| <= 1.  PASS4 markdown, section 4.
"""
import sys
import random
from fractions import Fraction as F
from math import gcd, isqrt
from itertools import permutations

from courant3d_pass2 import (PI_LO, k_of, eigenspace, k2, fk_kills,
                             classify_point, triple_task, arg)
from courant3d_pass3 import pass3_verdict, mode_bound, atl_bound, parse_line

PI_HI = F(355, 113)
J0SQ_LO = F(5783, 1000)          # j_{0,1}^2 = 5.78318... >= 5.783
SC = 10 ** 12


def sqrt_lo(x):
    x = F(x)
    if x <= 0:
        return F(0)
    return F(isqrt(x.numerator * SC * SC // x.denominator), SC)


def sqrt_hi(x):
    return sqrt_lo(x) + F(1, SC)


# ------------------------------------------------------------ Z-split
def sup2d(P, depth=0):
    """Upper bound for mu(g) over all g in span{sin(a x) sin(b y): (a,b) in P}."""
    P = sorted(set(P))
    if not P:
        return 0
    if len(P) == 1:
        return P[0][0] * P[0][1]
    cands = []
    for i in (0, 1):
        vals = {q[i] for q in P}
        other = max(q[1 - i] for q in P)
        if len(vals) == 1:
            cands.append(vals.pop() * other)
        elif vals == {1, 2}:
            cands.append(2 * other)
    # common ellipse a^2 + r b^2 = const
    bs = sorted({q[1] for q in P})
    if len(bs) >= 2:
        q1 = next(q for q in P if q[1] == bs[0])
        q2 = next(q for q in P if q[1] == bs[1])
        r = F(q1[0] ** 2 - q2[0] ** 2, q2[1] ** 2 - q1[1] ** 2)
        if r > 0:
            lam = {q[0] ** 2 + r * q[1] ** 2 for q in P}
            if len(lam) == 1:
                cands.append(k2(lam.pop(), r))
    for i in (0, 1):
        g = 0
        for q in P:
            g = gcd(g, q[i])
        if g > 1 and depth < 4:
            Ps = [tuple(v // g if j == i else v for j, v in enumerate(q)) for q in P]
            b = sup2d(Ps, depth + 1)
            if b is not None:
                cands.append(g * b)
    return min(cands) if cands else None


def zsplit_direct(E):
    best = None
    for z in range(3):
        zs = {s[z] for s in E}
        o = [i for i in range(3) if i != z]
        P = [(s[o[0]], s[o[1]]) for s in E]
        if len(zs) == 1:
            sb = sup2d(P)
            if sb is None:
                continue
            bnd = zs.pop() * sb
        elif zs == {1, 2}:
            sb = sup2d(P)
            if sb is None:
                continue
            bnd = 2 * sb
        else:
            continue
        best = bnd if best is None else min(best, bnd)
    return best


def _ext_options(m):
    """(M, N): numbers of components of the local max / local min sets on
    [-1, 1] of a real polynomial of degree <= m - 1 (extrema alternate and
    there are at most m extremal points; a constant gives (1, 1))."""
    if m == 1:
        return [(1, 1)]
    return [(M, N) for M in range(1, m + 1) for N in range(1, m + 1)
            if M + N <= m and abs(M - N) <= 1] + [(1, 1)]


def axis_bound(E):
    """AXIS tool: if every state has at most one index != 1, then
    u / (sin x sin y sin z) = f(X) + h(Y) + g(Z), X = cos x, ...  Each
    component of {F > 0} (resp. {F < 0}) contains a whole component of the
    local max (min) set of F on the closed cube, which is the product of the
    1D sets.  So mu(u) <= Mx My Mz + Nx Ny Nz.  Valid for every u in span E."""
    if any(sum(1 for v in s if v != 1) > 1 for s in E):
        return None
    mm = [max([s[i] for s in E] + [1]) for i in range(3)]
    best = 0
    for a in _ext_options(mm[0]):
        for b in _ext_options(mm[1]):
            for c in _ext_options(mm[2]):
                best = max(best, a[0] * b[0] * c[0] + a[1] * b[1] * c[1])
    return best


def best4(E, depth=0):
    """min(Pass 3 mode bound, Z-split, AXIS), closed under the 3D gcd reduction."""
    cands = [b for b in (mode_bound(E), zsplit_direct(E), axis_bound(E)) if b is not None]
    for ax in range(3):
        g = 0
        for s in E:
            g = gcd(g, s[ax])
        if g > 1 and depth < 4:
            Es = [tuple(v // g if i == ax else v for i, v in enumerate(s)) for s in E]
            b = best4(Es, depth + 1)
            if b is not None:
                cands.append(g * b)
    return min(cands) if cands else None


def pass4_verdict(E, k, L=None, B=None, C=None):
    v, b, t = pass3_verdict(E, k, L, B, C)
    if v != "NEEDS-PDE":
        return v, b, t
    z = best4(E)
    if z is not None and z < k:
        return "ELIMINATED", z, "AXIS/ZSPLIT"
    return "NEEDS-PDE", (b if z is None else (z if b is None else min(b, z))), "none"


# ------------------------------------------------------------- survivors
def run_survivors(files):
    for fn in files:
        tally = {}
        left = []
        n = 0
        for line in open(fn):
            if "NEEDS-PDE" not in line:
                continue
            kind, k, E, L, B, C = parse_line(line)
            v3 = pass3_verdict(E, k, L, B, C)[0]
            if v3 != "NEEDS-PDE":
                continue                      # closed in Pass 3 already
            n += 1
            v, b, tool = pass4_verdict(E, k, L, B, C)
            tally[(v, tool)] = tally.get((v, tool), 0) + 1
            if v != "ELIMINATED":
                left.append((kind, k, E, b))
        print("%s: %d Pass 3 survivors" % (fn, n))
        for key in sorted(tally):
            print("  %-11s %-8s %d" % (key + (tally[key],)))
        nt = {}
        for kind, k, E, b in left:
            nt[len(E)] = nt.get(len(E), 0) + 1
        print("  still open: %d, by |E|: %s" % (len(left), sorted(nt.items())))
        for kind, k, E, b in left[:6]:
            print("    e.g. %s k=%d best=%s E=%s" % (kind, k, b, E))


def run_triples4(mb, bmin, bmax, workers):
    import multiprocessing as mp
    cand = set()
    with mp.Pool(workers) as pool:
        for part in pool.imap_unordered(
                triple_task, [(x, mb, F(bmin), F(bmax)) for x in range(1, mb + 1)]):
            cand.update(part)
    n3 = 0
    left = []
    tally = {}
    for B, C, L in sorted(cand):
        st, k, E = classify_point(L, B, C)
        if st != "NEEDS-PDE":
            continue
        if pass3_verdict(E, k, L, B, C)[0] != "NEEDS-PDE":
            continue
        n3 += 1
        v, b, tool = pass4_verdict(E, k, L, B, C)
        tally[(v, tool)] = tally.get((v, tool), 0) + 1
        if v != "ELIMINATED":
            left.append((B, C, L, k, E, b))
    print("triple points %s < B <= %s (mb=%d): %d, Pass 3 open: %d"
          % (bmin, bmax, mb, len(cand), n3))
    print("Pass 4 verdicts: %s" % sorted(tally.items()))
    print("still open: %d" % len(left))
    for B, C, L, k, E, b in left[:12]:
        print("  open B=%s C=%s L=%s k=%d best=%s E=%s" % (B, C, L, k, b, E))


# ---------------------------------------------------------------- window
def window_shape(E):
    return all((s[1], s[2]) in ((1, 1), (2, 1), (1, 2)) for s in E) and \
        len({(s[1], s[2]) for s in E}) == len(E)


def check_window_point(B, C, stats):
    lo = 1 + 4 * B + C
    hi = 1 + min(9 * B + C, 4 * B + 4 * C)
    Ls = set()
    for (n, p) in ((1, 1), (2, 1), (1, 2)):
        m = 1
        while True:
            L = m * m + n * n * B + p * p * C
            if L >= hi:
                break
            if L > lo:
                Ls.add(L)
            m += 1
    for L in Ls:
        E = eigenspace(L, B, C)
        k = k_of(L, B, C)
        stats["L"] += 1
        stats["multi"] += len(E) > 1
        if not window_shape(E):
            stats["shape_fail"] += 1
            print("SHAPE FAIL B=%s C=%s L=%s E=%s" % (B, C, L, E))
            continue
        a = atl_bound(E)
        if any(s[0] * s[1] * s[2] == k for s in E) or a is None or a >= k:
            stats["atl_fail"] += 1
            print("ATL FAIL B=%s C=%s L=%s k=%d atl=%s E=%s" % (B, C, L, k, a, E))


def run_window(mmax):
    stats = {"pts": 0, "L": 0, "multi": 0, "shape_fail": 0, "atl_fail": 0}
    # B = 3 boundary example
    B, C = F(3), F(10)
    L = 28 + C
    E = sorted(eigenspace(L, B, C))
    print("B=3 C=10 L=%s k=%d E=%s (CS via (4,2,1): product %d)"
          % (L, k_of(L, B, C), E, 4 * 2 * 1))
    # coincidence points: (m1,1,1) = (m2,2,1) and/or (m1,1,1) = (m3,1,2)
    pts = set()
    for m1 in range(2, mmax + 1):
        for m2 in range(1, m1):
            Bq = F(m1 * m1 - m2 * m2, 3)
            if Bq < 3:
                continue
            for m3 in range(1, m1):
                Cq = F(m1 * m1 - m3 * m3, 3)
                if Cq >= Bq:
                    pts.add((Bq, Cq))
            for g in (1, F(4, 3), F(5, 3), 2, F(8, 3), 3, 7, 66):
                pts.add((Bq, Bq * g))
    for m1 in range(2, mmax + 1):        # (m1,1,1) = (m3,1,2) alone
        for m3 in range(1, m1):
            Cq = F(m1 * m1 - m3 * m3, 3)
            for Bq in (F(3), F(7, 2), F(10), F(41, 3)):
                if Cq >= Bq:
                    pts.add((Bq, Cq))
    rnd = random.Random(4)
    for _ in range(300):                  # generic rationals
        Bq = F(rnd.randint(300, 20000), 100)
        pts.add((Bq, Bq * F(rnd.randint(100, 6600), 100)))
    for B, C in sorted(pts):
        stats["pts"] += 1
        check_window_point(B, C, stats)
    print("window check: %s" % stats)


# -------------------------------------------------------------------- r2
def need_from_terms(terms, fk_up):
    """terms: lower bounds of sqrt(s - pattern) > 0 sorted desc; returns the
    least B such that sqrtB * (sum_S - fk_up) > |S| - 1 for the best prefix S,
    or None if no prefix has positive defect."""
    best = None
    acc = F(0)
    for j, t in enumerate(terms, 1):
        acc += t
        D = acc - fk_up
        if D > 0:
            nd = (F(j - 1) / D) ** 2
            if best is None or nd < best:
                best = nd
    return best


def run_r2():
    c_hi = PI_HI / J0SQ_LO
    a = PI_LO / 4 - c_hi
    # tail for B >= 1: sqrt(sigma) >= 2/a
    st = (2 / a) ** 2
    sig_end = F(int(st) + 1)
    print("R2: 2D reduction, sigma = (L - C)/B >= 9; c_hi = %.6f, a = %.6f, "
          "analytic tail from sigma = %s" % (float(c_hi), float(a), sig_end))
    h = F(1, 64)
    sa = F(9)
    worst = F(0)
    worst_at = None
    while sa < sig_end:
        sb = sa + h
        terms = sorted((sqrt_lo(sa - n * n) for n in range(1, isqrt(int(sb)) + 2)
                        if sa - n * n > 0), reverse=True)
        nd = need_from_terms(terms, c_hi * sb)
        if nd is None:
            print("R2 FAIL at sigma in [%s,%s]" % (sa, sb))
            return
        if nd > worst:
            worst, worst_at = nd, (sa, sb)
        sa = sb
    print("R2 certified on [9, %s] with step 1/64: B_R2 = %.4f (attained on sigma in "
          "[%s, %s])" % (sig_end, float(worst), worst_at[0], worst_at[1]))


# -------------------------------------------------------------------- r3
GAP_LO = PI_LO / 6 - 3 / (4 * PI_LO)


def s0_of(g):
    if g <= F(5, 3):
        return 4 + 4 * g
    if g <= F(8, 3):
        return 9 + g
    return 1 + 4 * g


def smax_of(g, b0):
    """L0_cut / B (Pass 1) at B >= b0, rational upper bound."""
    return ((PI_HI / 4) * (1 / sqrt_lo(b0) + 1 + sqrt_hi(g)) / GAP_LO) ** 2


def r3_need(sa, sb, ga, gb):
    terms = []
    p = 1
    while gb * 0 + ga * p * p < sb:
        n = 1
        while n * n + ga * p * p < sb:
            x = sa - n * n - gb * p * p
            if x > 0:
                terms.append(sqrt_lo(x))
            n += 1
        p += 1
    terms.sort(reverse=True)
    fk_up = 3 * sb * sqrt_hi(sb) / (4 * PI_LO * sqrt_lo(ga))
    return need_from_terms(terms, fk_up)


def run_r3(btarget, depth, gmin=F(1), gmax=F(66)):
    btarget = F(btarget)
    worst = F(0)
    band = []
    ncell = 0
    gstep = min(F(1, 6), gmax - gmin)
    stack = []
    g = gmin
    while g < gmax:
        smx = smax_of(g + gstep, btarget)
        s = s0_of(g)
        while s < smx:
            stack.append((s, s + 4, g, g + gstep, 0))
            s += 4
        g += gstep
    while stack:
        sa, sb, ga, gb, d = stack.pop()
        if sb < s0_of(ga) or sa > smax_of(gb, btarget):
            continue
        ncell += 1
        nd = r3_need(sa, sb, ga, gb)
        if nd is not None and nd <= btarget:
            worst = max(worst, nd)
            continue
        if d >= depth:
            band.append((ga, gb, sa, sb))
            continue
        sm, gm = (sa + sb) / 2, (ga + gb) / 2
        for c in ((sa, sm, ga, gm), (sm, sb, ga, gm), (sa, sm, gm, gb), (sm, sb, gm, gb)):
            stack.append(c + (d + 1,))
    print("R3 (p >= 2 region), %s <= gamma <= %s, B >= %s: %d cells examined"
          % (gmin, gmax, btarget, ncell))
    print("certified cells need B > %.4f (max over certified cells)" % float(worst))
    print("uncertified (FK-gap band) cells at depth %d: %d" % (depth, len(band)))
    if band:
        gl = min(c[0] for c in band)
        gh = max(c[1] for c in band)
        print("band gamma range [%.5f, %.5f]" % (float(gl), float(gh)))
        # band profile: per gamma strip, s range and excess over s0
        strips = {}
        for ga, gb, sa, sb in band:
            key = (float(ga) // (1 / 12)) / 12
            lo, hi, ex = strips.get(key, (1e9, -1e9, -1e9))
            strips[key] = (min(lo, float(sa)), max(hi, float(sb)),
                           max(ex, float(sb) - float(s0_of(ga))))
        for key in sorted(strips):
            lo, hi, ex = strips[key]
            print("  gamma~%.4f  s in [%.4f, %.4f]  max s - s0(gamma) <= %.4f"
                  % (key, lo, hi, ex))


# ------------------------------------------------------------------ band
def run_band(b0, mmax, gl, gh, exc):
    """All coincidence points in the band region: two states with patterns in
    the band equal at some (B, C) with B > b0, gamma in [gl, gh] and
    s - s0(gamma) <= exc.  Pass 4 verdict for each."""
    b0 = F(b0)
    tally = {}
    left = []
    seen = set()
    # in the band (s < s0 + 1/4, gamma > 2) only these (n, p) patterns occur
    pats = [(1, 1), (2, 1), (3, 1), (1, 2)]
    for mA in range(1, mmax + 1):
        for mB in range(1, mmax + 1):
            for (nA, pA) in pats:
                for (nB, pB) in pats:
                    if (nA, pA) >= (nB, pB) or pA == pB and nA == nB:
                        continue
                    # mA^2 + nA^2 B + pA^2 C = mB^2 + nB^2 B + pB^2 C, C = g B
                    # => B (nA^2 - nB^2 + g (pA^2 - pB^2)) = mB^2 - mA^2
                    for gnum in range(int(gl * 24), int(gh * 24) + 1):
                        g = F(gnum, 24)
                        den = nA * nA - nB * nB + g * (pA * pA - pB * pB)
                        if den == 0:
                            continue
                        B = F(mB * mB - mA * mA) / den
                        if B <= b0:
                            continue
                        C = g * B
                        L = mA * mA + nA * nA * B + pA * pA * C
                        s = L / B
                        if s < s0_of(g) or s - s0_of(g) > exc:
                            continue
                        if (B, C, L) in seen:
                            continue
                        seen.add((B, C, L))
                        st, k, E = classify_point(L, B, C)
                        if st == "NEEDS-PDE":
                            v, b, t = pass4_verdict(E, k, L, B, C)
                            st = "open" if v != "ELIMINATED" else t
                            if v != "ELIMINATED":
                                left.append((B, C, L, k, E, b))
                        tally[st] = tally.get(st, 0) + 1
    print("band coincidence points (B > %s, gamma in [%s,%s], s - s0 <= %s): %d"
          % (b0, gl, gh, exc, len(seen)))
    print("verdicts: %s" % sorted(tally.items()))
    for B, C, L, k, E, b in left[:10]:
        print("  open B=%s C=%s L=%s k=%d best=%s E=%s" % (B, C, L, k, b, E))


# ---------------------------------------------------------------- family
def run_family(mmax):
    for M in range(2, mmax + 1):
        B = F(M * M - 1, 3)
        C = B
        L0 = ((PI_HI / 4) * (1 + 2 * sqrt_hi(B)) / GAP_LO) ** 2
        Qs = {}
        p = 1
        while p * p * C + B + 1 <= L0:
            n = 1
            while p * p * C + n * n * B + 1 <= L0:
                m = 1
                while m * m + n * n * B + p * p * C <= L0:
                    Qs.setdefault(m * m + n * n * B + p * p * C, []).append((m, n, p))
                    m += 1
                n += 1
            p += 1
        cnt = 0
        cs = []
        opn = []
        tools = {}
        for L in sorted(Qs):
            E = Qs[L]
            k = cnt + 1
            cnt += len(E)
            if fk_kills(L, B, C, k):
                tools["FK"] = tools.get("FK", 0) + 1
                continue
            v, b, t = pass4_verdict(E, k, L, B, C)
            tools[t] = tools.get(t, 0) + 1
            if v == "CS-PRODUCT":
                cs.append(k)
            elif v != "ELIMINATED":
                opn.append((k, L, E, b))
        print("M=%d B=C=%s L0=%.1f eigenvalues=%d CS indices=%s open=%d tools=%s"
              % (M, B, float(L0), len(Qs), cs, len(opn), sorted(tools.items())))
        for k, L, E, b in opn[:4]:
            print("    open k=%d L=%s best=%s E=%s" % (k, L, b, E))


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "survivors":
        run_survivors([f for f in sys.argv[2:] if not f.startswith("--")])
    elif mode == "triples":
        run_triples4(int(arg("--mb", "33")), F(arg("--bmin", "1")), F(arg("--bmax", "4")),
                     int(arg("--workers", "3")))
    elif mode == "window":
        run_window(int(arg("--mmax", "40")))
    elif mode == "r2":
        run_r2()
    elif mode == "r3":
        run_r3(int(arg("--btarget", "1000")), int(arg("--depth", "9")),
               F(arg("--gmin", "1")), F(arg("--gmax", "66")))
    elif mode == "band":
        run_band(F(arg("--b0", "1000")), int(arg("--mmax", "80")), F(arg("--gl", "1")),
                 F(arg("--gh", "5")), F(arg("--exc", "2")))
    elif mode == "family":
        run_family(int(arg("--mmax", "10")))
    else:
        raise SystemExit(__doc__)

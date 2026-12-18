#!/usr/bin/env python3
"""Pass 2 exact classifier for Courant-sharp Dirichlet eigenvalues of the box
[0,1]x[0,b]x[0,c], B = 1/b^2, C = 1/c^2, 1 <= B <= C <= 66 B.

Everything here is exact rational arithmetic (fractions.Fraction, Python ints).
pi enters only through pi_lo = 333/106 < pi, which makes every FK kill valid.

Input: the kept intervals of courant3d_pass2_prefilter.c (rigorous superset).
Tests, in order, each one rigorous for EVERY function of the eigenspace:
  FK   strict Faber-Krahn: 16 pi_lo^2 k^2 B C > 9 L^3 kills (Sturm sequence).
  CC   common coordinate: all states share value c on one axis, then
       mu <= c * k2(L') with k2 the exact 2D Courant bound; kill if < k.
  ACL  affine-cosine lemma: some axis z takes values {1,2}, exactly one state
       s* has z = 1, every z = 2 state has value 1 on a second axis y where s*
       has y >= 2; then mu <= m n p of s*; kill if < k.
  PROD a product state with m n p == k exists: the eigenvalue IS Courant-sharp.
Anything else is reported as NEEDS-PDE.

usage: courant3d_pass2.py segs <prefilter files...> --bmin 1 --bmax 4
       courant3d_pass2.py triples --bmin 1 --bmax 4 --mb 33 [--workers 4]
"""
import sys
from fractions import Fraction as F
from math import isqrt
from itertools import permutations

PI_LO = F(333, 106)
KMAX = 66
TG = F(40545, 1000)          # >= Pass 1 window constant T(1) + 1e-5
PB, NB = 6, 16


# ------------------------------------------------------------ exact basics
def count_lt(X):
    """#{m >= 1 : m^2 < X} for rational X."""
    if X <= 1:
        return 0
    a, b = X.numerator, X.denominator
    return isqrt((a - 1) // b)


def k_of(L, B, C):
    """1 + #{(m,n,p) >= 1 : m^2 + n^2 B + p^2 C < L}."""
    c = 0
    p = 1
    while C * p * p + B + 1 < L:
        n = 1
        while p * p * C + n * n * B + 1 < L:
            c += count_lt(L - n * n * B - p * p * C)
            n += 1
        p += 1
    return 1 + c


def eigenspace(L, B, C):
    """All (m,n,p) with m^2 + n^2 B + p^2 C == L."""
    out = []
    p = 1
    while p * p * C + B + 1 <= L:
        n = 1
        while p * p * C + n * n * B + 1 <= L:
            X = L - n * n * B - p * p * C
            if X.denominator == 1 and isqrt(X.numerator) ** 2 == X.numerator:
                out.append((isqrt(X.numerator), n, p))
            n += 1
        p += 1
    return out


def k2(L, B):
    """2D bound 1 + #{(m,n): m^2 + n^2 B < L} (the Courant index bound)."""
    c = 0
    n = 1
    while n * n * B + 1 < L:
        c += count_lt(L - n * n * B)
        n += 1
    return 1 + c


def fk_kills(L, B, C, k):
    return 16 * PI_LO ** 2 * k * k * B * C > 9 * L ** 3


def cc_bound(E, B, C):
    """Common-coordinate bound or None."""
    coef = (F(1), B, C)
    best = None
    for ax in range(3):
        vals = {s[ax] for s in E}
        if len(vals) == 1:
            c = vals.pop()
            o = [i for i in range(3) if i != ax]
            # 2D rectangle with coefficients coef[o0], coef[o1]; normalise o0 -> 1
            a0, a1 = coef[o[0]], coef[o[1]]
            Lp = (sum(coef[i] * s[i] ** 2 for i in range(3) for s in E[:1]) - coef[ax] * c * c)
            bnd = c * k2(Lp / a0, a1 / a0)
            best = bnd if best is None else min(best, bnd)
    return best


def acl_bound(E):
    """Affine-cosine lemma bound or None (all axis choices)."""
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
        bnd = s0[0] * s0[1] * s0[2]
        best = bnd if best is None else min(best, bnd)
    return best


def classify_point(L, B, C, k=None, E=None, do_fk=True):
    if k is None:
        k = k_of(L, B, C)
    if E is None:
        E = eigenspace(L, B, C)
    if do_fk and fk_kills(L, B, C, k):
        return "FK", k, E
    prods = [s for s in E if s[0] * s[1] * s[2] == k]
    if prods:
        return "CS-PRODUCT", k, E
    b = cc_bound(E, B, C)
    if b is not None and b < k:
        return "CC", k, E
    b = acl_bound(E)
    if b is not None and b < k:
        return "ACL", k, E
    return "NEEDS-PDE", k, E


# ------------------------------------------------------ polynomials, Sturm
def pmul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def ptrim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def peval(a, x):
    r = F(0)
    for c in reversed(a):
        r = r * x + c
    return r


def pderiv(a):
    return ptrim([i * a[i] for i in range(1, len(a))] or [F(0)])


def prem(a, b):
    a = ptrim(a)
    b = ptrim(b)
    while len(a) >= len(b) and any(a):
        q = a[-1] / b[-1]
        sh = len(a) - len(b)
        a = ptrim([a[i] - (q * b[i - sh] if i >= sh else 0) for i in range(len(a))])
        if len(a) < len(b) or (len(a) == 1 and a[0] == 0):
            break
    return a


def sturm(a):
    s = [ptrim(a), pderiv(a)]
    while len(s[-1]) > 1 or s[-1][0] != 0:
        r = prem(s[-2], s[-1])
        r = [-x for x in r]
        if len(r) == 1 and r[0] == 0:
            break
        s.append(ptrim(r))
        if len(s[-1]) == 1:
            break
    return s


def sign_changes(seq, x):
    v = [peval(p, x) for p in seq]
    v = [t for t in v if t != 0]
    return sum(1 for i in range(len(v) - 1) if (v[i] > 0) != (v[i + 1] > 0))


def roots_in(P, a, b, width=F(1, 10 ** 12)):
    """Isolating intervals (lo, hi) of the distinct real roots of P in (a, b]."""
    P = ptrim(P)
    if len(P) == 1:
        return []
    S = sturm(P)
    out = []
    stack = [(a, b)]
    while stack:
        lo, hi = stack.pop()
        n = sign_changes(S, lo) - sign_changes(S, hi)
        if n == 0:
            continue
        if n == 1 and hi - lo <= width:
            out.append((lo, hi))
            continue
        mid = (lo + hi) / 2
        stack.append((lo, mid))
        stack.append((mid, hi))
    return sorted(out)


# --------------------------------------------------------------- segments
def seg_pieces(s1, s2, a, b, bmin, bmax):
    """Exact analysis of one prefilter interval [a,b] of the pair s1, s2."""
    m1, n1, p1 = s1
    m2, n2, p2 = s2
    g = p2 * p2 - p1 * p1
    al = m1 * m1 - m2 * m2
    be = n1 * n1 - n2 * n2
    # exact domain: bmin <= B <= bmax, B <= C <= K B
    lo, hi = max(a, F(bmin)), min(b, F(bmax))
    for d, sgn in ((g - be, +1), (g * KMAX - be, -1)):
        # sgn=+1: al >= d B ; sgn=-1: d B >= al
        if d == 0:
            if (sgn == 1 and al < 0) or (sgn == -1 and al > 0):
                return None
            continue
        r = F(al, d)
        if (sgn == 1) == (d > 0):
            hi = min(hi, r)
        else:
            lo = max(lo, r)
    # exact window clip  m1^2 g + n1^2 g B + (p1^2 - TG)(al + be B) < 0
    w0 = m1 * m1 * g + (p1 * p1 - TG) * al
    w1 = n1 * n1 * g + (p1 * p1 - TG) * be
    if w1 == 0:
        if w0 >= 0:
            return None
    elif w1 > 0:
        hi = min(hi, -w0 / w1)
    else:
        lo = max(lo, -w0 / w1)
    if lo > hi:
        return None

    def C_of(B):
        return F(al + be * B, g)

    def L_of(B):
        return m1 * m1 + n1 * n1 * B + p1 * p1 * C_of(B)

    # crossings: other states with Q = L at an isolated B in [lo, hi]
    cross = set()
    p = 1
    Lmax = max(L_of(lo), L_of(hi))
    while p * p * min(C_of(lo), C_of(hi)) < Lmax:
        n = 1
        while p * p * min(C_of(lo), C_of(hi)) + n * n * lo < Lmax:
            A0 = g * m1 * m1 + (p1 * p1 - p * p) * al
            A1 = (n1 * n1 - n * n) * g + (p1 * p1 - p * p) * be
            if A1 != 0:
                xa, xb = F(A0 + A1 * lo, g), F(A0 + A1 * hi, g)
                for m in range(max(1, isqrt(max(0, int(min(xa, xb))))), isqrt(max(0, int(max(xa, xb)))) + 2):
                    Bs = F(g * m * m - A0, A1)
                    if lo <= Bs <= hi:
                        cross.add(Bs)
            n += 1
        p += 1
    pts = sorted(cross | {lo, hi})
    res = []
    # points
    for Bs in sorted(cross):
        Cs = C_of(Bs)
        res.append(("pt", Bs, Bs) + classify_point(L_of(Bs), Bs, Cs))
    # open pieces
    for u, v in zip(pts, pts[1:]):
        if u == v:
            continue
        w = (u + v) / 2
        Lw, Cw = L_of(w), C_of(w)
        k = k_of(Lw, w, Cw)
        E = eigenspace(Lw, w, Cw)
        # FK polynomial in B: 16 pi_lo^2 k^2 B C(B) - 9 L(B)^3 > 0 kills
        Cp = [F(al, g), F(be, g)]
        Lp = [F(m1 * m1) + p1 * p1 * Cp[0], F(n1 * n1) + p1 * p1 * Cp[1]]
        P = padd([x * 16 * PI_LO ** 2 * k * k for x in pmul([F(0), F(1)], Cp)],
                 [-9 * x for x in pmul(Lp, pmul(Lp, Lp))])
        rts = roots_in(P, u, v)
        # between consecutive root enclosures the sign of P is constant;
        # a gap with P <= 0 survives and is widened outward to the enclosures
        edges = [(u, u)] + rts + [(v, v)]
        merged = []
        for i in range(len(edges) - 1):
            x, y = edges[i][1], edges[i + 1][0]
            if x < y and peval(P, (x + y) / 2) > 0:
                continue
            if x == y and peval(P, x) > 0:
                continue
            lo_, hi_ = edges[i][0], edges[i + 1][1]
            if merged and merged[-1][1] >= lo_:
                merged[-1] = (merged[-1][0], hi_)
            else:
                merged.append((lo_, hi_))
        if not merged:
            res.append(("pc", u, v, "FK", k, E))
            continue
        st, _, _ = classify_point(Lw, w, Cw, k, E, do_fk=False)
        for x, y in merged:
            res.append(("pc", x, y, st, k, E))
    return res


def run_segs(files, bmin, bmax):
    items = []
    for fn in files:
        for line in open(fn):
            if line.startswith("#"):
                continue
            t = line.split()
            s1 = tuple(int(x) for x in t[0:3])
            s2 = tuple(int(x) for x in t[3:6])
            items.append((s1, s2, F(float.fromhex(t[6])), F(float.fromhex(t[7]))))
    print("prefilter intervals: %d on %d distinct pairs"
          % (len(items), len({(a, b) for a, b, _, _ in items})))
    tally = {}
    seg_status = {}
    pts = {}
    survivors = []
    order = ["CS-PRODUCT", "NEEDS-PDE", "ACL", "CC", "FK"]
    for s1, s2, a, b in items:
        res = seg_pieces(s1, s2, a, b, bmin, bmax) or []
        worst = "FK"
        for r in res:
            kind, x, y, st, k, E = r
            if kind == "pt":
                key = (x, tuple(sorted(E)))  # B and E determine C, L
                pts[key] = (st, k, E, x, s1, s2)
            else:
                tally[st] = tally.get(st, 0) + 1
                if order.index(st) < order.index(worst):
                    worst = st
                if st in ("CS-PRODUCT", "NEEDS-PDE"):
                    survivors.append((st, s1, s2, x, y, k, E))
        seg_status[(s1, s2, a, b)] = worst
    cnt = {}
    for v in seg_status.values():
        cnt[v] = cnt.get(v, 0) + 1
    print("interval verdict (worst piece): %s" % sorted(cnt.items()))
    print("open pieces by verdict: %s" % sorted(tally.items()))
    pc = {}
    for st, k, E, x, s1, s2 in pts.values():
        pc[st] = pc.get(st, 0) + 1
    print("crossing points (>= 3 states) by verdict: %s" % sorted(pc.items()))
    print("surviving pieces (CS-PRODUCT / NEEDS-PDE), at most 40 shown:")
    for st, s1, s2, x, y, k, E in survivors[:40]:
        C1 = F(s1[0] ** 2 - s2[0] ** 2 + (s1[1] ** 2 - s2[1] ** 2) * x, s2[2] ** 2 - s1[2] ** 2)
        print("  %-10s %s~%s B in [%.6f, %.6f] C(Bl)=%.4f k=%d E=%s"
              % (st, s1, s2, float(x), float(y), float(C1), k, E))
    bad = [v for v in pts.values() if v[0] in ("CS-PRODUCT", "NEEDS-PDE")]
    where = {}
    for st, k, E, B, s1, s2 in bad:
        w = "B=bmin" if B == bmin else ("B=bmax" if B == bmax else "interior")
        where[(w, st)] = where.get((w, st), 0) + 1
    print("surviving crossing points: %d  by location: %s" % (len(bad), sorted(where.items())))
    full = arg("--full", None)
    if full:
        with open(full, "w") as fh:
            for st, s1, s2, x, y, k, E in survivors:
                fh.write("piece %s %s~%s B=[%s,%s] k=%d E=%s\n" % (st, s1, s2, x, y, k, E))
            for st, k, E, B, s1, s2 in sorted(bad, key=lambda t: (t[3], t[1])):
                s = E[0]
                L = s[0] ** 2 + s[1] ** 2 * B  # + p^2 C, C from a second state below
                C = None
                for t in E[1:]:
                    if t[2] != s[2]:
                        C = F(t[0] ** 2 - s[0] ** 2 + (t[1] ** 2 - s[1] ** 2) * B, s[2] ** 2 - t[2] ** 2)
                        break
                fh.write("point %s B=%s C=%s k=%d E=%s\n" % (st, B, C, k, E))
    print("interior surviving points (at most 40 shown):")
    for st, k, E, B, s1, s2 in [v for v in bad if v[3] not in (bmin, bmax)][:40]:
        print("  %-10s B=%s k=%d E=%s" % (st, B, k, E))


# ---------------------------------------------------------------- triples
def triple_task(args):
    x, mb, bmin, bmax = args
    out = []
    for x2 in range(1, mb + 1):
        if x2 == x:
            continue
        d = x2 * x2 - x * x
        for y in range(1, NB + 1):
            for y2 in range(1, NB + 1):
                dy = y * y - y2 * y2
                if dy == 0 or (dy > 0) != (d > 0):
                    continue
                B = F(d, dy)
                if B < bmin or B > bmax:
                    continue
                for z in range(1, PB + 1):
                    for z2 in range(1, PB + 1):
                        dz = z * z - z2 * z2
                        if dz == 0 or (dz > 0) != (d > 0):
                            continue
                        C = F(d, dz)
                        if C < B or C > KMAX * B:
                            continue
                        L = x * x + y * y * B + z * z * C
                        if L >= TG * C:
                            continue
                        out.append((B, C, L))
    return out


def run_triples(mb, bmin, bmax, workers):
    import multiprocessing as mp
    cand = set()
    with mp.Pool(workers) as pool:
        for part in pool.imap_unordered(triple_task, [(x, mb, F(bmin), F(bmax)) for x in range(1, mb + 1)]):
            cand.update(part)
    print("triple points in window (exact): %d" % len(cand))
    res = {}
    rows = []
    for B, C, L in sorted(cand):
        st, k, E = classify_point(L, B, C)
        res[st] = res.get(st, 0) + 1
        if st != "FK":
            rows.append((st, B, C, L, k, E))
    print("by verdict: %s" % sorted(res.items()))
    print("non-FK triple points (at most 40 shown):")
    for st, B, C, L, k, E in rows[:40]:
        acl = acl_bound(E)
        cc = cc_bound(E, B, C)
        print("  %-10s B=%s C=%s L=%s k=%d |E|=%d prods=%s cc=%s acl=%s"
              % (st, B, C, L, k, len(E), sorted(s[0] * s[1] * s[2] for s in E), cc, acl))


def arg(name, default):
    a = sys.argv
    return a[a.index(name) + 1] if name in a else default


if __name__ == "__main__":
    mode = sys.argv[1]
    bmin, bmax = F(arg("--bmin", "1")), F(arg("--bmax", "4"))
    if mode == "segs":
        av = sys.argv[2:]
        files = [f for i, f in enumerate(av) if not f.startswith("--") and not (i and av[i - 1].startswith("--"))]
        run_segs(files, bmin, bmax)
    else:
        run_triples(int(arg("--mb", "33")), bmin, bmax, int(arg("--workers", "4")))

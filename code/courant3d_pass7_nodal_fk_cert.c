/*
 * courant3d_pass7_nodal_fk_cert.c  (Pass 7, Weapon (c))
 *
 * Zero-libm, hardware directed-rounding (x86-64 SSE2 MXCSR FE_UPWARD)
 * certified upper bound for the nodal domain count of EVERY eigenfunction in
 * an eigenspace of the Dirichlet box
 *     [0, pi] x [0, pi b] x [0, pi c],  B = 1/b^2, C = 1/c^2.
 *
 * Scaled coordinates (x, y, z) in [0, pi]^3, actual volume = b c dx dy dz.
 * u = sum_i a_i sin(m_i x) sin(n_i y) sin(p_i z), a on the unit sphere.
 * v = u / (sin x sin y sin z) = sum_i a_i f_{m_i}(x) f_{n_i}(y) f_{p_i}(z),
 * f_m(t) = sin(m t)/sin t = sum_{j=0}^{m-1} cos((m-1-2j) t), so v is smooth on
 * the CLOSED box and sign(u) = sign(v) in the open box.  |f_m'| <= floor(m^2/2).
 *
 * Parameter cover: u and -u have the same nodal domains, and every a != 0 has
 * a positive multiple w with w_j = 1 = max |w_i| for some j (after a sign flip).
 * So the faces {w_j = 1, |w_i| <= 1} (j = 1..d) cover the sphere mod sign.
 * Each face is covered by interval boxes, bisected adaptively.
 *
 * For one parameter box W and the N^3 grid of closed cells:
 *   cell sign +1 (-1): v > 0 (< 0) on the closed cell for every w in W
 *   (directed-rounding interval enclosure), else 0 (undecided).
 *   Certified components: face connected clusters of one sign.  Each lies in
 *   one nodal domain, distinct domains contain disjoint clusters.
 *   Undecided set U: 26 connected clusters U_j of undecided closed cells.
 *   A nodal domain meeting no certified cell lies inside one U_j, and has
 *   volume >= V_FK = (4 pi / 3) (pi / sqrt L)^3 (Faber-Krahn, lambda_1(D) = L).
 *   So mu <= M(W) = #clusters + sum_j floor(vol(U_j) / V_FK).
 * The case is certified when M(W) <= k - 1 on every box of the cover.
 *
 * Arithmetic soundness (MT-401, zero-libm):
 *   - Sets x86-64 SSE MXCSR rounding mode to FE_UPWARD (bits 13..14 = 0x4000)
 *     via stmxcsr/ldmxcsr (no libm / no fenv.h).
 *   - Every +, -, *, /, sqrt is an explicit SSE2 scalar instruction
 *     (addsd, subsd, mulsd, divsd, sqrtsd) under FE_UPWARD; lower bounds use
 *     exact negation: RD(a+b) = -RU((-a)+(-b)), RD(a-b) = -RU(b-a),
 *     RD(a*b) = -RU((-a)*b), RD(a/b) = -RU((-a)/b), RD(sqrt(a)) = RD(a/RU(sqrt(a))).
 *   - cos(theta) is enclosed purely in directed-rounding interval arithmetic
 *     via quadrant reduction modulo 53-bit [pi/2_lo, pi/2_hi] and degree-16/17
 *     Taylor polynomials with exact binary64 factorials 0!..18! and rigorous
 *     Lagrange remainders |r|^18/18! and |r|^19/19!.
 *   - Zero libm linkage (readelf -d: no libm.so.6), zero FMA (objdump -d: FMA=0),
 *     and byte-identical stdout at -O0 and -O2.
 *
 * Build (NO -lm):
 *   cc -std=c99 -O0|-O2 -ffp-contract=off -mno-fma -frounding-math \
 *      -fno-fast-math -fno-builtin -o cert courant3d_pass7_nodal_fk_cert.c
 *
 * Usage: cert CASE NMIN NMAX MAXDEPTH      (CASE = 1..4)
 *        cert 0 NMIN NMAX MAXDEPTH Bn Bd Cn Cd Ln Ld k m1 n1 p1 ... (d <= 6, m,n,p <= 20)
 *        cert -1 ... same arguments: cap mode, (B, C) = lower bounds and L = upper
 *        bound over a resonance piece (no on-L check; FK cap stays an upper bound)
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define DMAX 6

/* Exact 53-bit IEEE-754 outward enclosures of pi and pi/2 (adjacent doubles). */
#define IV_PI_LO      0x1.921fb54442d18p+1
#define IV_PI_HI      0x1.921fb54442d19p+1
#define IV_HALF_PI_LO 0x1.921fb54442d18p+0
#define IV_HALF_PI_HI 0x1.921fb54442d19p+0

typedef struct { double lo, hi; } iv;

/* ---- Zero-libm x86-64 SSE2 MXCSR rounding control & primitives ---- */
static unsigned int get_mxcsr(void)
{
    unsigned int m = 0;
    __asm__ __volatile__("stmxcsr %0" : "=m"(m));
    return m;
}

static void set_mxcsr_rc(unsigned int rc_bits)
{
    unsigned int m = get_mxcsr();
    m = (m & ~0x6000u) | (rc_bits & 0x6000u);
    __asm__ __volatile__("ldmxcsr %0" : : "m"(m) : "memory");
}

static void set_ru(void) { set_mxcsr_rc(0x4000u); } /* FE_UPWARD    */
static void set_rn(void) { set_mxcsr_rc(0x0000u); } /* FE_TONEAREST */

#define IV_INL __inline__ __attribute__((always_inline))

/* Every primitive assumes MXCSR is in FE_UPWARD. */
static IV_INL double ru_add(double a, double b)
{
    double r;
    __asm__ __volatile__("addsd %2, %0" : "=x"(r) : "0"(a), "x"(b));
    return r;
}

static IV_INL double ru_sub(double a, double b)
{
    double r;
    __asm__ __volatile__("subsd %2, %0" : "=x"(r) : "0"(a), "x"(b));
    return r;
}

static IV_INL double ru_mul(double a, double b)
{
    double r;
    __asm__ __volatile__("mulsd %2, %0" : "=x"(r) : "0"(a), "x"(b));
    return r;
}

static IV_INL double ru_div(double a, double b)
{
    double r;
    __asm__ __volatile__("divsd %2, %0" : "=x"(r) : "0"(a), "x"(b));
    return r;
}

static IV_INL double ru_sqrt(double a)
{
    double r;
    __asm__ __volatile__("sqrtsd %1, %0" : "=x"(r) : "x"(a));
    return r;
}

static IV_INL double dn_add(double a, double b) { return -ru_add(-a, -b); }
static IV_INL double dn_sub(double a, double b) { return -ru_sub(b, a); }
static IV_INL double dn_mul(double a, double b) { return -ru_mul(-a, b); }
static IV_INL double dn_div(double a, double b) { return -ru_div(-a, b); }

static IV_INL double dn_sqrt(double a)
{
    if (a <= 0.0) return 0.0;
    double s = ru_sqrt(a);
    return dn_div(a, s);
}

static void check_ru_active(void)
{
    /* Verify hardware FE_UPWARD is active (1 + 1e-300 rounds up strictly > 1). */
    double u = ru_add(1.0, 1e-300);
    double d = dn_add(1.0, 1e-300);
    double s = dn_sub(1.0, 1e-300);
    if (!(u > 1.0 && d == 1.0 && s < 1.0)) {
        set_rn();
        fprintf(stderr, "FATAL: SSE MXCSR FE_UPWARD self-check failed\n");
        exit(99);
    }
}

static inline iv iv_add(iv a, iv b)
{
    iv r = { dn_add(a.lo, b.lo), ru_add(a.hi, b.hi) };
    return r;
}

static inline iv iv_sub(iv a, iv b)
{
    iv r = { dn_sub(a.lo, b.hi), ru_sub(a.hi, b.lo) };
    return r;
}

static inline iv iv_neg(iv a)
{
    iv r = { -a.hi, -a.lo };
    return r;
}

static IV_INL iv imul(iv a, iv b)
{
    if (a.lo >= 0.0) {
        if (b.lo >= 0.0) { iv r = { dn_mul(a.lo, b.lo), ru_mul(a.hi, b.hi) }; return r; }
        if (b.hi <= 0.0) { iv r = { dn_mul(a.hi, b.lo), ru_mul(a.lo, b.hi) }; return r; }
        { iv r = { dn_mul(a.hi, b.lo), ru_mul(a.hi, b.hi) }; return r; }
    }
    if (a.hi <= 0.0) {
        if (b.lo >= 0.0) { iv r = { dn_mul(a.lo, b.hi), ru_mul(a.hi, b.lo) }; return r; }
        if (b.hi <= 0.0) { iv r = { dn_mul(a.hi, b.hi), ru_mul(a.lo, b.lo) }; return r; }
        { iv r = { dn_mul(a.lo, b.hi), ru_mul(a.lo, b.lo) }; return r; }
    }
    if (b.lo >= 0.0) { iv r = { dn_mul(a.lo, b.hi), ru_mul(a.hi, b.hi) }; return r; }
    if (b.hi <= 0.0) { iv r = { dn_mul(a.hi, b.lo), ru_mul(a.lo, b.lo) }; return r; }
    double p0 = ru_mul(a.lo, b.lo), p1 = ru_mul(a.hi, b.hi);
    double hi = p0 > p1 ? p0 : p1;
    double q0 = ru_mul(-a.lo, b.hi), q1 = ru_mul(-a.hi, b.lo);
    double mlo = q0 > q1 ? q0 : q1;
    iv r = { -mlo, hi };
    return r;
}

static inline iv iv_sq(iv a)
{
    if (a.lo >= 0.0) {
        iv r = { dn_mul(a.lo, a.lo), ru_mul(a.hi, a.hi) };
        return r;
    }
    if (a.hi <= 0.0) {
        iv r = { dn_mul(a.hi, a.hi), ru_mul(a.lo, a.lo) };
        return r;
    }
    double m = (-a.lo > a.hi) ? -a.lo : a.hi;
    iv r = { 0.0, ru_mul(m, m) };
    return r;
}

/* Outward-rounded cos(r) for |r| <= 1 via degree-16 Taylor + exact |r|^18 / 18! remainder. */
static iv iv_cos_small(iv r)
{
    static const double F[9] = {
        1.0, 2.0, 24.0, 720.0, 40320.0, 3628800.0,
        479001600.0, 87178291200.0, 20922789888000.0
    };
    iv r2 = iv_sq(r);
    iv p = { 1.0, 1.0 };
    iv pw = { 1.0, 1.0 };
    for (int j = 1; j <= 8; j++) {
        pw = imul(pw, r2);
        iv t = { dn_div(pw.lo, F[j]), ru_div(pw.hi, F[j]) };
        if (j & 1) p = iv_sub(p, t);
        else       p = iv_add(p, t);
    }
    double rabs = (-r.lo > r.hi) ? -r.lo : r.hi;
    double r2_hi = ru_mul(rabs, rabs);
    double r4_hi = ru_mul(r2_hi, r2_hi);
    double r8_hi = ru_mul(r4_hi, r4_hi);
    double r16_hi = ru_mul(r8_hi, r8_hi);
    double r18_hi = ru_mul(r16_hi, r2_hi);
    double rem = ru_div(r18_hi, 6402373705728000.0); /* 18! exact in binary64 */
    p.lo = dn_sub(p.lo, rem);
    p.hi = ru_add(p.hi, rem);
    return p;
}

/* Outward-rounded sin(r) for |r| <= 1 via degree-17 Taylor + exact |r|^19 / 19! remainder. */
static iv iv_sin_small(iv r)
{
    static const double F[9] = {
        1.0, 6.0, 120.0, 5040.0, 362880.0, 39916800.0,
        6227020800.0, 1307674368000.0, 355687428096000.0
    };
    iv r2 = iv_sq(r);
    iv p = r;
    iv pw = r;
    for (int j = 1; j <= 8; j++) {
        pw = imul(pw, r2);
        iv t = { dn_div(pw.lo, F[j]), ru_div(pw.hi, F[j]) };
        if (j & 1) p = iv_sub(p, t);
        else       p = iv_add(p, t);
    }
    double rabs = (-r.lo > r.hi) ? -r.lo : r.hi;
    double r2_hi = ru_mul(rabs, rabs);
    double r4_hi = ru_mul(r2_hi, r2_hi);
    double r8_hi = ru_mul(r4_hi, r4_hi);
    double r16_hi = ru_mul(r8_hi, r8_hi);
    double r18_hi = ru_mul(r16_hi, r2_hi);
    double r19_hi = ru_mul(r18_hi, rabs);
    double den_lo = dn_mul(19.0, 6402373705728000.0);
    double rem = ru_div(r19_hi, den_lo);
    p.lo = dn_sub(p.lo, rem);
    p.hi = ru_add(p.hi, rem);
    return p;
}

/* Outward-rounded enclosure of cos(theta) for theta >= 0 in [0, 65]. */
static iv iv_cos_nonneg(iv theta)
{
    double mid = ru_mul(0.5, ru_add(theta.lo, theta.hi));
    long q = (long)ru_add(ru_div(mid, IV_HALF_PI_LO), 0.5);
    if (q < 0) q = 0;
    iv q_hp = { dn_mul((double)q, IV_HALF_PI_LO), ru_mul((double)q, IV_HALF_PI_HI) };
    iv r = iv_sub(theta, q_hp);
    double rabs = (-r.lo > r.hi) ? -r.lo : r.hi;
    if (rabs > 1.0) {
        iv wide = { -1.0, 1.0 };
        return wide;
    }
    iv res;
    switch (q & 3L) {
    case 0: res = iv_cos_small(r); break;
    case 1: res = iv_neg(iv_sin_small(r)); break;
    case 2: res = iv_neg(iv_cos_small(r)); break;
    default: res = iv_sin_small(r); break;
    }
    if (res.lo < -1.0) res.lo = -1.0;
    if (res.hi > 1.0)  res.hi = 1.0;
    return res;
}

static int D, K;
static int ST[DMAX][3];
static double B_lo, B_hi, C_lo, C_hi, L_lo, L_hi;
static const char *NAME;

static int NG_CAP;                   /* allocated capacity (N) for SG/PAR/SZ */
static iv *F1_CACHE[12][21];         /* cached 1D enclosures for N = 1 << k */
static iv *F1[3][21];                /* F1[axis][m][cell] for current N */
static signed char *SG;
static int *PAR, *SZ;

static long n_boxes, n_fail, n_leaf;
static int max_M, max_depth_used, max_N_used;

static void check_exact_on_L(long long Bn, long long Bd, long long Cn, long long Cd,
                             long long Ln, long long Ld)
{
    for (int i = 0; i < D; i++) {
        __int128 m2 = (__int128)ST[i][0] * ST[i][0];
        __int128 n2 = (__int128)ST[i][1] * ST[i][1];
        __int128 p2 = (__int128)ST[i][2] * ST[i][2];
        __int128 lhs = m2 * Bd * Cd * Ld + (__int128)Bn * n2 * Cd * Ld + (__int128)Cn * p2 * Bd * Ld;
        __int128 rhs = (__int128)Ln * Bd * Cd;
        if (lhs != rhs) {
            set_rn();
            fprintf(stderr, "state %d not on L\n", i);
            exit(3);
        }
    }
}

static void set_rational_params(long long Bn, long long Bd, long long Cn, long long Cd,
                                long long Ln, long long Ld)
{
    if (Bn <= 0 || Bd <= 0 || Cn <= 0 || Cd <= 0 || Ln <= 0 || Ld <= 0) {
        set_rn();
        fprintf(stderr, "nonpositive rational parameter\n");
        exit(2);
    }
    if ((long long)(double)Bn != Bn || (long long)(double)Bd != Bd ||
        (long long)(double)Cn != Cn || (long long)(double)Cd != Cd ||
        (long long)(double)Ln != Ln || (long long)(double)Ld != Ld) {
        set_rn();
        fprintf(stderr, "rational parameter exceeds exact binary64 integer range\n");
        exit(2);
    }
    B_lo = dn_div((double)Bn, (double)Bd);
    B_hi = ru_div((double)Bn, (double)Bd);
    C_lo = dn_div((double)Cn, (double)Cd);
    C_hi = ru_div((double)Cn, (double)Cd);
    L_lo = dn_div((double)Ln, (double)Ld);
    L_hi = ru_div((double)Ln, (double)Ld);
}

static void set_case(int c)
{
    static const int s1[3][3] = {{1, 1, 3}, {2, 3, 1}, {3, 2, 1}};
    static const int s2[3][3] = {{1, 1, 3}, {1, 3, 2}, {4, 2, 1}};
    static const int s3[4][3] = {{1, 1, 3}, {1, 3, 1}, {3, 1, 2}, {3, 2, 1}};
    static const int s4[5][3] = {{1, 1, 3}, {1, 3, 1}, {4, 1, 2}, {4, 2, 1}, {5, 1, 1}};
    const int (*s)[3];
    long long Bn, Bd, Cn, Cd, Ln, Ld;
    switch (c) {
    case 1: D = 3; K = 11; Bn = 1;  Bd = 1;  Cn = 11;  Cd = 8;  Ln = 115; Ld = 8; s = s1; NAME = "B=1 C=11/8 L=115/8"; break;
    case 2: D = 3; K = 15; Bn = 75; Bd = 49; Cn = 120; Cd = 49; Ln = 172; Ld = 7; s = s2; NAME = "B=75/49 C=120/49 L=172/7"; break;
    case 3: D = 4; K = 10; Bn = 8;  Bd = 5;  Cn = 8;   Cd = 5;  Ln = 17;  Ld = 1; s = s3; NAME = "B=C=8/5 L=17"; break;
    case 4: D = 5; K = 13; Bn = 3;  Bd = 1;  Cn = 3;   Cd = 1;  Ln = 31;  Ld = 1; s = s4; NAME = "B=C=3 L=31"; break;
    default: set_rn(); fprintf(stderr, "case 1..4\n"); exit(2);
    }
    set_rational_params(Bn, Bd, Cn, Cd, Ln, Ld);
    for (int i = 0; i < D; i++)
        for (int j = 0; j < 3; j++)
            ST[i][j] = s[i][j];
    check_exact_on_L(Bn, Bd, Cn, Cd, Ln, Ld);
}

static iv fm_iv(int m, double t)
{
    iv s = { 0.0, 0.0 };
    for (int j = 0; j < m; j++) {
        int k = m - 1 - 2 * j;
        if (k < 0) k = -k;
        if (k == 0) {
            iv one = { 1.0, 1.0 };
            s = iv_add(s, one);
        } else {
            iv theta = { dn_mul((double)k, t), ru_mul((double)k, t) };
            iv c = iv_cos_nonneg(theta);
            s = iv_add(s, c);
        }
    }
    return s;
}

static void build_1d(int N)
{
    const int S = 16;
    for (int m = 1; m <= 20; m++) {
        double lip = (double)((m * m) / 2);
        iv *a = F1[0][m];
        for (int i = 0; i < N; i++) {
            double x0 = dn_div(dn_mul(IV_PI_LO, (double)i), (double)N);
            double x1 = ru_div(ru_mul(IV_PI_HI, (double)(i + 1)), (double)N);
            double span = ru_sub(x1, x0);
            double pts[17];
            pts[0] = x0;
            for (int r = 1; r < S; r++) {
                double tr = ru_add(x0, ru_div(ru_mul(span, (double)r), (double)S));
                if (tr < pts[r - 1]) tr = pts[r - 1];
                if (tr > x1) tr = x1;
                pts[r] = tr;
            }
            pts[S] = x1;
            double hmax = 0.0;
            for (int r = 0; r < S; r++) {
                double d = ru_sub(pts[r + 1], pts[r]);
                if (d > hmax) hmax = d;
            }
            double lo = 1e300, hi = -1e300;
            for (int r = 0; r <= S; r++) {
                iv f = fm_iv(m, pts[r]);
                if (f.lo < lo) lo = f.lo;
                if (f.hi > hi) hi = f.hi;
            }
            double rem = ru_mul(lip, ru_mul(0.5, hmax));
            a[i].lo = dn_sub(lo, rem);
            a[i].hi = ru_add(hi, rem);
        }
    }
}

static int find(int x)
{
    while (PAR[x] != x) { PAR[x] = PAR[PAR[x]]; x = PAR[x]; }
    return x;
}

static void unite(int a, int b)
{
    a = find(a); b = find(b);
    if (a == b) return;
    if (SZ[a] < SZ[b]) { int t = a; a = b; b = t; }
    PAR[b] = a; SZ[a] += SZ[b];
}

/* M(W) for parameter box w[] */
static int count_M(const iv *w, int N, int *ncomp, double *uvol)
{
    long n3 = (long)N * N * N;
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++) {
            iv pre[DMAX];
            for (int t = 0; t < D; t++)
                pre[t] = imul(w[t], imul(F1[0][ST[t][0]][i], F1[0][ST[t][1]][j]));
            for (int l = 0; l < N; l++) {
                iv s = { 0.0, 0.0 };
                for (int t = 0; t < D; t++) {
                    iv p = imul(pre[t], F1[0][ST[t][2]][l]);
                    s.lo = dn_add(s.lo, p.lo);
                    s.hi = ru_add(s.hi, p.hi);
                }
                long id = ((long)i * N + j) * N + l;
                SG[id] = s.lo > 0.0 ? 1 : (s.hi < 0.0 ? -1 : 0);
            }
        }
    for (long id = 0; id < n3; id++) { PAR[id] = (int)id; SZ[id] = 1; }
    long n2 = (long)N * N;
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            for (int l = 0; l < N; l++) {
                long id = ((long)i * N + j) * N + l;
                int s = SG[id];
                if (s != 0) {
                    if (l + 1 < N && SG[id + 1] == s) unite((int)id, (int)(id + 1));
                    if (j + 1 < N && SG[id + N] == s) unite((int)id, (int)(id + N));
                    if (i + 1 < N && SG[id + n2] == s) unite((int)id, (int)(id + n2));
                } else {
                    if (l + 1 < N && SG[id + 1] == 0) unite((int)id, (int)(id + 1));
                    if (j + 1 < N) {
                        for (int dl = -1; dl <= 1; dl++) {
                            int ll = l + dl;
                            if (ll >= 0 && ll < N && SG[id + N + dl] == 0)
                                unite((int)id, (int)(id + N + dl));
                        }
                    }
                    if (i + 1 < N) {
                        for (int dj = -1; dj <= 1; dj++) {
                            int jj = j + dj;
                            if (jj < 0 || jj >= N) continue;
                            for (int dl = -1; dl <= 1; dl++) {
                                int ll = l + dl;
                                if (ll >= 0 && ll < N && SG[id + n2 + dj * N + dl] == 0)
                                    unite((int)id, (int)(id + n2 + dj * N + dl));
                            }
                        }
                    }
                }
            }
    /* Rigorous upward FK unit: unit_hi >= 3 * L^(3/2) / (4 * pi * N^3 * sqrt(B * C)) */
    double sqrt_L_hi = ru_sqrt(L_hi);
    double num_hi = ru_mul(3.0, ru_mul(L_hi, sqrt_L_hi));
    double bc_lo = dn_mul(B_lo, C_lo);
    double sqrt_bc_lo = dn_sqrt(bc_lo);
    double den_lo = dn_mul(4.0, dn_mul(IV_PI_LO, dn_mul((double)n3, sqrt_bc_lo)));
    double unit_hi = ru_div(num_hi, den_lo);
    int nc = 0, M = 0;
    double uv = 0.0;
    for (long id = 0; id < n3; id++) {
        if (find((int)id) != id) continue;
        if (SG[id] != 0) {
            nc++;
            M++;
        } else {
            double r_hi = ru_mul((double)SZ[id], unit_hi);
            if (!(r_hi >= 0.0 && r_hi < 2147483647.0)) {
                set_rn();
                fprintf(stderr, "FK cap overflow\n");
                exit(5);
            }
            M += (int)r_hi;
            uv = ru_add(uv, r_hi);
        }
    }
    *ncomp = nc;
    *uvol = uv;
    return M;
}

static void ensure_grid(int N)
{
    int lg = 0;
    while ((1 << lg) < N && lg < 11) lg++;
    if ((1 << lg) != N) {
        set_rn(); fprintf(stderr, "N=%d must be power of 2 <= 2048\n", N); exit(4);
    }
    if (N > NG_CAP) {
        long n3 = (long)N * N * N;
        SG = realloc(SG, n3);
        PAR = realloc(PAR, sizeof(int) * n3);
        SZ = realloc(SZ, sizeof(int) * n3);
        if (!SG || !PAR || !SZ) { set_rn(); fprintf(stderr, "oom\n"); exit(4); }
        NG_CAP = N;
    }
    if (!F1_CACHE[lg][1]) {
        for (int m = 1; m <= 20; m++) {
            F1_CACHE[lg][m] = malloc(sizeof(iv) * N);
            if (!F1_CACHE[lg][m]) { set_rn(); fprintf(stderr, "oom\n"); exit(4); }
            F1[0][m] = F1_CACHE[lg][m];
        }
        build_1d(N);
    } else {
        for (int m = 1; m <= 20; m++) F1[0][m] = F1_CACHE[lg][m];
    }
}

static int NMIN, NMAX, MAXDEPTH;

/* Optional sharding (environment CERT_SHARD="i S SD", 0 <= i < S): the boxes
 * that reach depth SD are numbered in the fixed traversal order and only
 * those with number = i mod S are processed below depth SD.  The S runs
 * together cover exactly the same leaves as one unsharded run, so the case
 * is certified when every shard prints CERTIFIED.  Unset: no change. */
static int SH_I = 0, SH_S = 1, SH_D = 0;
static long sh_count = 0;

/* box: fixed coordinate jf = 1, free coords in lo[]/hi[] */
static void check(int jf, double *lo, double *hi, int depth)
{
    iv w[DMAX];
    for (int t = 0; t < D; t++) {
        if (t == jf) { w[t].lo = 1.0; w[t].hi = 1.0; }
        else { w[t].lo = lo[t]; w[t].hi = hi[t]; }
    }
    if (SH_S > 1 && depth == SH_D) {
        long c = sh_count++;
        if (c % SH_S != SH_I) return;
    }
    n_boxes++;
    int nc; double uv;
    int N = NMIN, M = 0;
    for (;;) {
        ensure_grid(N);
        M = count_M(w, N, &nc, &uv);
        if (M <= K - 1 || depth < MAXDEPTH || N >= NMAX) break;
        N *= 2;
    }
    if (M <= K - 1) {
        n_leaf++;
        if (M > max_M) max_M = M;
        if (depth > max_depth_used) max_depth_used = depth;
        if (N > max_N_used) max_N_used = N;
        return;
    }
    if (depth >= MAXDEPTH) {
        n_fail++;
        if (n_fail <= 20) {
            set_rn();
            printf("FAIL depth %d N %d M %d (clusters %d, undecided FK cap %.3f) w =", depth, N, M, nc, uv);
            for (int t = 0; t < D; t++) printf(" [%.6f,%.6f]", w[t].lo, w[t].hi);
            printf("\n");
            set_ru();
        }
        if (M > max_M) max_M = M;
        return;
    }
    int bt = -1; double bw = -1.0;
    for (int t = 0; t < D; t++) {
        if (t != jf) {
            double wid = ru_sub(hi[t], lo[t]);
            if (wid > bw) { bw = wid; bt = t; }
        }
    }
    double mid = ru_mul(0.5, ru_add(lo[bt], hi[bt]));
    if (!(lo[bt] < mid && mid < hi[bt])) {
        set_rn();
        fprintf(stderr, "bisection underflow\n");
        exit(6);
    }
    double save = hi[bt];
    hi[bt] = mid; check(jf, lo, hi, depth + 1); hi[bt] = save;
    save = lo[bt];
    lo[bt] = mid; check(jf, lo, hi, depth + 1); lo[bt] = save;
}

int main(int argc, char **argv)
{
    if (argc < 5) { fprintf(stderr, "usage: cert CASE NMIN NMAX MAXDEPTH\n"); return 2; }
    static char gname[128];
    set_ru();
    check_ru_active();

    int mode = atoi(argv[1]);
    if (mode == 0 || mode == -1) {
        if (argc < 15 || (argc - 12) % 3 != 0 || (argc - 12) / 3 > DMAX) {
            set_rn(); fprintf(stderr, "bad generic args\n"); return 2;
        }
        long long Bn = strtoll(argv[5], NULL, 10), Bd = strtoll(argv[6], NULL, 10);
        long long Cn = strtoll(argv[7], NULL, 10), Cd = strtoll(argv[8], NULL, 10);
        long long Ln = strtoll(argv[9], NULL, 10), Ld = strtoll(argv[10], NULL, 10);
        set_rational_params(Bn, Bd, Cn, Cd, Ln, Ld);
        K = atoi(argv[11]); D = (argc - 12) / 3;
        for (int i = 0; i < D; i++)
            for (int j = 0; j < 3; j++) {
                ST[i][j] = atoi(argv[12 + 3 * i + j]);
                if (ST[i][j] < 1 || ST[i][j] > 20) { set_rn(); fprintf(stderr, "index range\n"); return 2; }
            }
        /* mode -1 (cap mode): B, C, L are a lower bound for B and C and an
         * upper bound for L over a resonance piece; the scaled nodal function
         * does not depend on them, only the FK unit does, and that unit is
         * increasing in L and decreasing in B, C, so the cap stays valid. */
        if (mode == 0) check_exact_on_L(Bn, Bd, Cn, Cd, Ln, Ld);
        set_rn();
        snprintf(gname, sizeof gname, "%s B=%s/%s C=%s/%s L=%s/%s", mode ? "cap" : "pt",
                 argv[5], argv[6], argv[7], argv[8], argv[9], argv[10]);
        set_ru();
        NAME = gname;
    } else {
        set_case(mode);
    }
    NMIN = atoi(argv[2]); NMAX = atoi(argv[3]); MAXDEPTH = atoi(argv[4]);
    {
        const char *e = getenv("CERT_SHARD");
        if (e && sscanf(e, "%d %d %d", &SH_I, &SH_S, &SH_D) == 3 && SH_S > 1) {
            if (SH_I < 0 || SH_I >= SH_S || SH_D < 1 || SH_D > MAXDEPTH) {
                set_rn(); fprintf(stderr, "bad CERT_SHARD\n"); return 2;
            }
            set_rn();
            printf("shard %d of %d at depth %d\n", SH_I, SH_S, SH_D);
            set_ru();
        } else { SH_I = 0; SH_S = 1; SH_D = 0; }
    }
    set_rn();
    printf("case %s k=%d d=%d states:", NAME, K, D);
    for (int i = 0; i < D; i++) printf(" (%d,%d,%d)", ST[i][0], ST[i][1], ST[i][2]);
    printf("\n");
    set_ru();
    for (int jf = 0; jf < D; jf++) {
        double lo[DMAX], hi[DMAX];
        for (int t = 0; t < D; t++) { lo[t] = -1.0; hi[t] = 1.0; }
        check(jf, lo, hi, 0);
    }
    set_rn();
    printf("parameter boxes %ld, certified leaves %ld, FAILED %ld\n", n_boxes, n_leaf, n_fail);
    printf("max certified M = %d (k = %d), deepest leaf %d, finest N %d\n",
           max_M, K, max_depth_used, max_N_used);
    printf("%s\n", n_fail == 0 && max_M <= K - 1 ? "CERTIFIED: mu <= M_cert < k, NOT Courant sharp" : "NOT CERTIFIED");
    return n_fail ? 1 : 0;
}

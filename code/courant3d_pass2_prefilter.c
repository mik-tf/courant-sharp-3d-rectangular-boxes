/*
 * Pass 2 rigorous prefilter for genuinely 3D resonance segments of the box
 * [0,1]x[0,b]x[0,c], B = 1/b^2, C = 1/c^2, 1 <= B <= C.
 *
 * For every pair of lattice states s1=(m1,n1,p1), s2=(m2,n2,p2) that differ in
 * all three coordinates (p1 < p2 <= PB, n <= NB, m <= MB), the resonance
 * Q(s1) = Q(s2) is the line  g C = alpha + beta B  with g = p2^2-p1^2,
 * alpha = m1^2-m2^2, beta = n1^2-n2^2.  On the part of that line inside
 * BMIN <= B <= BMAX, B <= C <= K B, L < TG C (the Pass 1 window) we bisect in B
 * and drop a sub-interval only if the strict Faber-Krahn inequality
 *     k > (3/(4 pi)) L^{3/2} / sqrt(B C)
 * holds on all of it, where k = 1 + #{Q < L} is bounded BELOW by an exact
 * lattice count with every floating step rounded DOWN, and the right side is
 * bounded ABOVE with every step rounded UP (pi_lo = 333/106 < pi).
 * The kept intervals are a rigorous SUPERSET of the FK survivors.
 *
 * Arithmetic soundness (MT-401, zero-libm):
 *   - Sets x86-64 SSE MXCSR rounding mode via stmxcsr/ldmxcsr (no libm / fenv.h).
 *   - Every +, -, *, /, sqrt is an explicit SSE2 scalar instruction under
 *     FE_UPWARD (negation trick for downward bounds; RD(sqrt(x)) = RD(x/RU(sqrt(x)))).
 *   - Zero libm linkage (readelf -d: no libm.so.6), zero FMA (objdump -d: FMA=0),
 *     and byte-identical stdout at -O0 and -O2.
 *
 * Build (NO -lm):
 *   cc -std=c99 -O0|-O2 -ffp-contract=off -mno-fma -frounding-math \
 *      -fno-fast-math -fno-builtin -o pf courant3d_pass2_prefilter.c
 *
 * usage: pf BMIN BMAX MB P1  (P1 = the smaller p of the pair; run P1=1..5)
 * output: one line per kept merged interval:
 *   m1 n1 p1 m2 n2 p2 Ba Bb   (Ba, Bb in C99 hex float, exact)
 * last line: "#pairs <n> kept <n>"
 */
#include <stdio.h>
#include <stdlib.h>

#define PB 6
#define NB 16
#define KMAX 66
#define FDEPTH 12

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

static void set_ru(void) { set_mxcsr_rc(0x4000u); }
static void set_rn(void) { set_mxcsr_rc(0x0000u); }

static inline double ru_add(double a, double b) { double r; __asm__ __volatile__("addsd %2, %0" : "=x"(r) : "0"(a), "x"(b)); return r; }
static inline double ru_sub(double a, double b) { double r; __asm__ __volatile__("subsd %2, %0" : "=x"(r) : "0"(a), "x"(b)); return r; }
static inline double ru_mul(double a, double b) { double r; __asm__ __volatile__("mulsd %2, %0" : "=x"(r) : "0"(a), "x"(b)); return r; }
static inline double ru_div(double a, double b) { double r; __asm__ __volatile__("divsd %2, %0" : "=x"(r) : "0"(a), "x"(b)); return r; }
static inline double ru_sqrt(double a)          { double r; __asm__ __volatile__("sqrtsd %1, %0" : "=x"(r) : "x"(a)); return r; }

static inline double dn_add(double a, double b) { return -ru_add(-a, -b); }
static inline double dn_sub(double a, double b) { return -ru_sub(b, a); }
static inline double dn_mul(double a, double b) { return -ru_mul(-a, b); }
static inline double dn_div(double a, double b) { return -ru_div(-a, b); }
static inline double dn_sqrt(double a)          { if (a <= 0.0) return 0.0; return dn_div(a, ru_sqrt(a)); }

static double TG_HI;     /* window constant, >= Pass 1 Tg */
static double FKC_HI;    /* >= 3/(4 pi) */
static long g_, al_, be_, M1, N1, P1, M2, N2, P2;

/* C(B) bounds: (alpha + beta B)/g, g > 0 */
static double C_lo(double B)
{
    double t = dn_mul((double)be_, B);
    t = dn_add((double)al_, t);
    return dn_div(t, (double)g_);
}

static double C_hi(double B)
{
    double t = ru_mul((double)be_, B);
    t = ru_add((double)al_, t);
    return ru_div(t, (double)g_);
}

/* L(B) = m1^2 + n1^2 B + p1^2 C(B) */
static double L_lo(double B)
{
    double c = C_lo(B);
    double t = dn_mul((double)(N1 * N1), B);
    double u = dn_mul((double)(P1 * P1), c);
    t = dn_add(t, u);
    return dn_add((double)(M1 * M1), t);
}

static double L_hi(double B)
{
    double c = C_hi(B);
    double t = ru_mul((double)(N1 * N1), B);
    double u = ru_mul((double)(P1 * P1), c);
    t = ru_add(t, u);
    return ru_add((double)(M1 * M1), t);
}

/* lower bound of X(B) = (A0 + A1 B)/g, exact integers A0, A1 */
static double X_lo(long A0, long A1, double B)
{
    double t = dn_mul((double)A1, B);
    t = dn_add((double)A0, t);
    return dn_div(t, (double)g_);
}

static long isqrt_l(long v)
{
    if (v <= 0) return 0;
    long r = (long)ru_sqrt((double)v);
    while (r * r > v) r--;
    while ((r + 1) * (r + 1) <= v) r++;
    return r;
}

/* rigorous lower bound of k = 1 + #{(m,n,p): Q < L} valid on all of [a,b] */
static long k_low(double a, double b)
{
    long cnt = 0;
    for (long p = 1; ; p++) {
        long added_p = 0;
        for (long n = 1; ; n++) {
            long A0 = g_ * M1 * M1 + (P1 * P1 - p * p) * al_;
            long A1 = (N1 * N1 - n * n) * g_ + (P1 * P1 - p * p) * be_;
            double xa = X_lo(A0, A1, a), xb = X_lo(A0, A1, b);
            double xl = xa < xb ? xa : xb;
            if (xl <= 1.0) break;            /* no m >= 1 with m^2 < X */
            long c = (long)xl;               /* floor(xl); exact ceil(xl)-1 below */
            if ((double)c == xl) c--;        /* m^2 <= c implies m^2 < xl */
            long r = isqrt_l(c);
            cnt += r; added_p += r;
        }
        if (added_p == 0) break;
    }
    return 1 + cnt;
}

/* rigorous upper bound of the FK nodal count on [a,b] */
static double fk_hi(double a, double b)
{
    double l1 = L_hi(a), l2 = L_hi(b);
    double L = l1 > l2 ? l1 : l2;
    double c1 = C_lo(a), c2 = C_lo(b);
    double C = c1 < c2 ? c1 : c2;
    double den = dn_sqrt(dn_mul(a, C));
    double num = ru_mul(FKC_HI, ru_mul(L, ru_sqrt(L)));
    return ru_div(num, den);
}

/* window: drop only if L >= TG C on all of [a,b] (affine, so endpoints) */
static int outside_window(double a, double b)
{
    double e[2] = { a, b };
    for (int i = 0; i < 2; i++) {
        double l = L_lo(e[i]), c = C_hi(e[i]);
        double t = ru_mul(TG_HI, c);
        double d = dn_sub(l, t);
        if (!(d >= 0.0)) return 0;
    }
    return 1;
}

static double kept_a[1 << 14], kept_b[1 << 14];
static int nkept;

static void bisect(double a, double b, int depth)
{
    if (outside_window(a, b)) return;
    long k = k_low(a, b);
    double f = fk_hi(a, b);
    if ((double)k > f) return;               /* strict FK kill, rigorous */
    if (depth >= FDEPTH) {
        if (nkept > 0 && kept_b[nkept - 1] == a) kept_b[nkept - 1] = b;
        else { kept_a[nkept] = a; kept_b[nkept] = b; nkept++; }
        return;
    }
    double m = ru_add(a, ru_div(ru_sub(b, a), 2.0)); /* any split point is valid */
    if (!(a < m && m < b)) {
        if (nkept > 0 && kept_b[nkept - 1] == a) kept_b[nkept - 1] = b;
        else { kept_a[nkept] = a; kept_b[nkept] = b; nkept++; }
        return;
    }
    bisect(a, m, depth + 1);
    bisect(m, b, depth + 1);
}

int main(int argc, char **argv)
{
    if (argc < 5) { fprintf(stderr, "usage: pf BMIN BMAX MB P1\n"); return 1; }
    double BMIN = atof(argv[1]), BMAX = atof(argv[2]);
    long MB = atol(argv[3]);
    long p1 = atol(argv[4]);
    set_ru();
    if (!(ru_add(1.0, 1e-300) > 1.0 && dn_add(1.0, 1e-300) == 1.0)) {
        set_rn(); fprintf(stderr, "FATAL: FE_UPWARD self-check failed\n"); return 99;
    }
    TG_HI = 40.545;                          /* Pass 1: Tg = 40.5443.. + 1e-5 */
    FKC_HI = ru_div(318.0, 1332.0);          /* 3/(4*333/106) rounded up */
    long npairs = 0, nk = 0;
    for (long p2 = p1 + 1; p2 <= PB; p2++)
    for (long n1 = 1; n1 <= NB; n1++)
    for (long n2 = 1; n2 <= NB; n2++) {
        if (n2 == n1) continue;
        for (long m1 = 1; m1 <= MB; m1++)
        for (long m2 = 1; m2 <= MB; m2++) {
            if (m2 == m1) continue;
            g_ = p2 * p2 - p1 * p1; al_ = m1 * m1 - m2 * m2; be_ = n1 * n1 - n2 * n2;
            M1 = m1; N1 = n1; P1 = p1; M2 = m2; N2 = n2; P2 = p2;
            /* B range from C >= B, C <= K B, BMIN <= B <= BMAX, outward */
            double lo = BMIN, hi = BMAX, v;
            long d1 = g_ - be_;                /* alpha >= d1 B */
            if (d1 > 0) { v = ru_div((double)al_, (double)d1); if (v < hi) hi = v; }
            else if (d1 < 0) { v = dn_div((double)al_, (double)d1); if (v > lo) lo = v; }
            else if (al_ < 0) continue;
            long d2 = g_ * KMAX - be_;         /* d2 B >= alpha */
            if (d2 > 0) { v = dn_div((double)al_, (double)d2); if (v > lo) lo = v; }
            else if (d2 < 0) { v = ru_div((double)al_, (double)d2); if (v < hi) hi = v; }
            else if (al_ > 0) continue;
            if (lo > hi) continue;
            if (outside_window(lo, hi)) continue;
            npairs++;
            nkept = 0;
            bisect(lo, hi, 0);
            set_rn();
            for (int i = 0; i < nkept; i++) {
                printf("%ld %ld %ld %ld %ld %ld %a %a\n", m1, n1, p1, m2, n2, p2,
                       kept_a[i], kept_b[i]);
                nk++;
            }
            set_ru();
        }
    }
    set_rn();
    printf("#pairs %ld kept %ld\n", npairs, nk);
    return 0;
}

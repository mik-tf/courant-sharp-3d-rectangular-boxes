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
 * Every floating operation is a single IEEE operation under an explicit
 * rounding mode (fesetround), so the result is independent of -O level as
 * long as contraction is off:
 *   gcc -O0 -ffp-contract=off -frounding-math -o pf0 courant3d_pass2_prefilter.c -lm
 *   gcc -O2 -ffp-contract=off -frounding-math -o pf2 courant3d_pass2_prefilter.c -lm
 * and the two outputs must be byte identical.
 *
 * usage: pf BMIN BMAX MB P1  (P1 = the smaller p of the pair; run P1=1..5)
 * output: one line per kept merged interval:
 *   m1 n1 p1 m2 n2 p2 Ba Bb   (Ba, Bb in C99 hex float, exact)
 * last line: "#pairs <n> kept <n>"
 */
#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#pragma STDC FENV_ACCESS ON

#define PB 6
#define NB 16
#define KMAX 66
#define FDEPTH 12

static double TG_HI;     /* window constant, >= Pass 1 Tg */
static double FKC_HI;    /* >= 3/(4 pi) */
static long g_, al_, be_, M1, N1, P1, M2, N2, P2;

/* C(B) bounds: (alpha + beta B)/g, g > 0 */
static double C_lo(double B) {
    fesetround(FE_DOWNWARD);
    double t = (double)be_ * B; t = (double)al_ + t; t = t / (double)g_;
    return t;
}
static double C_hi(double B) {
    fesetround(FE_UPWARD);
    double t = (double)be_ * B; t = (double)al_ + t; t = t / (double)g_;
    return t;
}
/* L(B) = m1^2 + n1^2 B + p1^2 C(B) */
static double L_lo(double B) {
    double c = C_lo(B);
    fesetround(FE_DOWNWARD);
    double t = (double)(N1 * N1) * B; double u = (double)(P1 * P1) * c;
    t = t + u; t = (double)(M1 * M1) + t;
    return t;
}
static double L_hi(double B) {
    double c = C_hi(B);
    fesetround(FE_UPWARD);
    double t = (double)(N1 * N1) * B; double u = (double)(P1 * P1) * c;
    t = t + u; t = (double)(M1 * M1) + t;
    return t;
}

/* lower bound of X(B) = (A0 + A1 B)/g, exact integers A0, A1 */
static double X_lo(long A0, long A1, double B) {
    fesetround(FE_DOWNWARD);
    double t = (double)A1 * B; t = (double)A0 + t; t = t / (double)g_;
    return t;
}

static long isqrt_l(long v) {
    if (v <= 0) return 0;
    long r = (long)sqrt((double)v);
    while (r * r > v) r--;
    while ((r + 1) * (r + 1) <= v) r++;
    return r;
}

/* rigorous lower bound of k = 1 + #{(m,n,p): Q < L} valid on all of [a,b] */
static long k_low(double a, double b) {
    long cnt = 0;
    for (long p = 1; ; p++) {
        long added_p = 0;
        for (long n = 1; ; n++) {
            long A0 = g_ * M1 * M1 + (P1 * P1 - p * p) * al_;
            long A1 = (N1 * N1 - n * n) * g_ + (P1 * P1 - p * p) * be_;
            double xa = X_lo(A0, A1, a), xb = X_lo(A0, A1, b);
            double xl = xa < xb ? xa : xb;
            if (xl <= 1.0) break;            /* no m >= 1 with m^2 < X */
            long c = (long)ceil(xl) - 1;     /* m^2 <= c  implies m^2 < xl */
            long r = isqrt_l(c);
            cnt += r; added_p += r;
        }
        if (added_p == 0) break;
    }
    return 1 + cnt;
}

/* rigorous upper bound of the FK nodal count on [a,b] */
static double fk_hi(double a, double b) {
    double l1 = L_hi(a), l2 = L_hi(b);
    double L = l1 > l2 ? l1 : l2;
    double c1 = C_lo(a), c2 = C_lo(b);
    double C = c1 < c2 ? c1 : c2;
    fesetround(FE_DOWNWARD);
    double den = a * C; den = sqrt(den);
    fesetround(FE_UPWARD);
    double num = sqrt(L); num = L * num; num = FKC_HI * num;
    double r = num / den;
    return r;
}

/* window: drop only if L >= TG C on all of [a,b] (affine, so endpoints) */
static int outside_window(double a, double b) {
    double e[2] = {a, b};
    for (int i = 0; i < 2; i++) {
        double l = L_lo(e[i]), c = C_hi(e[i]);
        fesetround(FE_UPWARD);
        double t = TG_HI * c;
        fesetround(FE_DOWNWARD);
        double d = l - t;
        if (!(d >= 0.0)) return 0;
    }
    return 1;
}

static double kept_a[1 << 14], kept_b[1 << 14];
static int nkept;

static void bisect(double a, double b, int depth) {
    if (outside_window(a, b)) return;
    long k = k_low(a, b);
    double f = fk_hi(a, b);
    if ((double)k > f) return;               /* strict FK kill, rigorous */
    if (depth >= FDEPTH) {
        if (nkept > 0 && kept_b[nkept - 1] == a) kept_b[nkept - 1] = b;
        else { kept_a[nkept] = a; kept_b[nkept] = b; nkept++; }
        return;
    }
    double m = a + (b - a) / 2.0;            /* any split point is valid */
    bisect(a, m, depth + 1);
    bisect(m, b, depth + 1);
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: pf BMIN BMAX MB P1\n"); return 1; }
    double BMIN = atof(argv[1]), BMAX = atof(argv[2]);
    long MB = atol(argv[3]);
    long p1 = atol(argv[4]);
    volatile double num = 318.0, den = 1332.0;
    fesetround(FE_UPWARD);
    TG_HI = 40.545;                          /* Pass 1: Tg = 40.5443.. + 1e-5 */
    FKC_HI = num / den;                      /* 3/(4*333/106) rounded up */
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
            if (d1 > 0) { fesetround(FE_UPWARD); v = (double)al_ / (double)d1; if (v < hi) hi = v; }
            else if (d1 < 0) { fesetround(FE_DOWNWARD); v = (double)al_ / (double)d1; if (v > lo) lo = v; }
            else if (al_ < 0) continue;
            long d2 = g_ * KMAX - be_;         /* d2 B >= alpha */
            if (d2 > 0) { fesetround(FE_DOWNWARD); v = (double)al_ / (double)d2; if (v > lo) lo = v; }
            else if (d2 < 0) { fesetround(FE_UPWARD); v = (double)al_ / (double)d2; if (v < hi) hi = v; }
            else if (al_ > 0) continue;
            if (lo > hi) continue;
            if (outside_window(lo, hi)) continue;
            npairs++;
            nkept = 0;
            bisect(lo, hi, 0);
            for (int i = 0; i < nkept; i++) {
                printf("%ld %ld %ld %ld %ld %ld %a %a\n", m1, n1, p1, m2, n2, p2,
                       kept_a[i], kept_b[i]);
                nk++;
            }
        }
    }
    printf("#pairs %ld kept %ld\n", npairs, nk);
    return 0;
}

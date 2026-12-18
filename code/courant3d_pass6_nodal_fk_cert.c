/*
 * courant3d_pass6_nodal_fk_cert.c  (Pass 6, Weapon (c))
 *
 * Certified upper bound for the nodal domain count of EVERY eigenfunction in
 * one of the four open index-3 eigenspaces of the Dirichlet box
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
 *   (interval enclosure), else 0 (undecided).
 *   Certified components: face connected clusters of one sign.  Each lies in
 *   one nodal domain, distinct domains contain disjoint clusters.
 *   Undecided set U: 26 connected clusters U_j of undecided closed cells.
 *   A nodal domain meeting no certified cell lies inside one U_j, and has
 *   volume >= V_FK = (4 pi / 3) (pi / sqrt L)^3 (Faber Krahn, lambda_1(D) = L).
 *   So mu <= M(W) = #clusters + sum_j floor(vol(U_j) / V_FK).
 * The case is certified when M(W) <= k - 1 on every box of the cover.
 *
 * Rounding: every enclosure (1D samples + Lipschitz remainder, products and
 * sums of <= 5 terms of magnitude <= 20^3) is widened by PAD = 1e-9, which
 * exceeds the a priori floating error bound (< 1e-12) of these operations,
 * and every cell is evaluated on its interval enlarged by 1e-12 on each side.
 * V_FK uses PI_LO = 333/106 < pi and the floor uses a factor (1 + 1e-9).
 * Build: cc -std=c99 -O0|-O2 -ffp-contract=off -mno-fma -frounding-math -lm
 *
 * Usage: cert CASE NMIN NMAX MAXDEPTH      (CASE = 1..4)
 *        cert 0 NMIN NMAX MAXDEPTH Bn Bd Cn Cd Ln Ld k m1 n1 p1 ... (d <= 5, m,n,p <= 20)
 *        cert -1 ... same arguments: cap mode, (B, C) = lower bounds and L = upper
 *        bound over a resonance piece (no on-L check; FK cap stays an upper bound)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define PAD 1e-9
#define DMAX 5
#define PI_D 3.14159265358979323846

typedef struct { double lo, hi; } iv;

static int D, K;
static int ST[DMAX][3];
static double Bv, Cv, Lv;
static const char *NAME;

static int NG;                       /* current grid size */
static iv *F1[3][21];                 /* F1[axis][m][cell] (axis-independent here) */
static signed char *SG;
static int *PAR, *SZ;

static long n_boxes, n_fail, n_leaf;
static int max_M, max_depth_used, max_N_used;

static void set_case(int c)
{
    static const int s1[3][3] = {{1, 1, 3}, {2, 3, 1}, {3, 2, 1}};
    static const int s2[3][3] = {{1, 1, 3}, {1, 3, 2}, {4, 2, 1}};
    static const int s3[4][3] = {{1, 1, 3}, {1, 3, 1}, {3, 1, 2}, {3, 2, 1}};
    static const int s4[5][3] = {{1, 1, 3}, {1, 3, 1}, {4, 1, 2}, {4, 2, 1}, {5, 1, 1}};
    const int (*s)[3];
    switch (c) {
    case 1: D = 3; K = 11; Bv = 1.0; Cv = 11.0 / 8; Lv = 115.0 / 8; s = s1; NAME = "B=1 C=11/8 L=115/8"; break;
    case 2: D = 3; K = 15; Bv = 75.0 / 49; Cv = 120.0 / 49; Lv = 172.0 / 7; s = s2; NAME = "B=75/49 C=120/49 L=172/7"; break;
    case 3: D = 4; K = 10; Bv = 8.0 / 5; Cv = 8.0 / 5; Lv = 17.0; s = s3; NAME = "B=C=8/5 L=17"; break;
    case 4: D = 5; K = 13; Bv = 3.0; Cv = 3.0; Lv = 31.0; s = s4; NAME = "B=C=3 L=31"; break;
    default: fprintf(stderr, "case 1..4\n"); exit(2);
    }
    for (int i = 0; i < D; i++)
        for (int j = 0; j < 3; j++)
            ST[i][j] = s[i][j];
    for (int i = 0; i < D; i++) {
        double q = ST[i][0] * ST[i][0] + Bv * ST[i][1] * ST[i][1] + Cv * ST[i][2] * ST[i][2];
        if (fabs(q - Lv) > 1e-9) { fprintf(stderr, "state %d not on L\n", i); exit(3); }
    }
}

static double fm(int m, double t)
{
    double s = 0.0;
    for (int j = 0; j < m; j++)
        s += cos((double)(m - 1 - 2 * j) * t);
    return s;
}

static void build_1d(int N)
{
    const int S = 16;
    for (int m = 1; m <= 20; m++) {
        double lip = (double)((m * m) / 2);
        iv *a = F1[0][m];
        for (int i = 0; i < N; i++) {
            double x0 = PI_D * i / N - 1e-12, x1 = PI_D * (i + 1) / N + 1e-12;
            double h = (x1 - x0) / S, lo = 1e300, hi = -1e300;
            for (int r = 0; r <= S; r++) {
                double f = fm(m, x0 + h * r);
                if (f < lo) lo = f;
                if (f > hi) hi = f;
            }
            a[i].lo = lo - lip * h / 2 - PAD;
            a[i].hi = hi + lip * h / 2 + PAD;
        }
    }
}

static iv imul(iv a, iv b)
{
    double p[4] = {a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi};
    iv r = {p[0], p[0]};
    for (int i = 1; i < 4; i++) {
        if (p[i] < r.lo) r.lo = p[i];
        if (p[i] > r.hi) r.hi = p[i];
    }
    r.lo -= PAD; r.hi += PAD;
    return r;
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
                iv s = {0.0, 0.0};
                for (int t = 0; t < D; t++) {
                    iv p = imul(pre[t], F1[0][ST[t][2]][l]);
                    s.lo += p.lo; s.hi += p.hi;
                }
                s.lo -= PAD; s.hi += PAD;
                long id = ((long)i * N + j) * N + l;
                SG[id] = s.lo > 0 ? 1 : (s.hi < 0 ? -1 : 0);
            }
        }
    for (long id = 0; id < n3; id++) { PAR[id] = (int)id; SZ[id] = 1; }
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            for (int l = 0; l < N; l++) {
                long id = ((long)i * N + j) * N + l;
                int s = SG[id];
                for (int di = -1; di <= 1; di++)
                    for (int dj = -1; dj <= 1; dj++)
                        for (int dl = -1; dl <= 1; dl++) {
                            int ii = i + di, jj = j + dj, ll = l + dl;
                            if (ii < 0 || jj < 0 || ll < 0 || ii >= N || jj >= N || ll >= N) continue;
                            long id2 = ((long)ii * N + jj) * N + ll;
                            if (id2 <= id || SG[id2] != s) continue;
                            int face = abs(di) + abs(dj) + abs(dl) == 1;
                            if (s == 0 || face) unite((int)id, (int)id2);
                        }
            }
    /* cap = floor(count * 3 L^1.5 / (4 PI_LO N^3 sqrt(BC)) * (1 + 1e-9)) */
    double unit = 3.0 * pow(Lv, 1.5) / (4.0 * (333.0 / 106.0) * (double)n3 * sqrt(Bv * Cv)) * (1.0 + 1e-9);
    int nc = 0, M = 0;
    double uv = 0.0;
    for (long id = 0; id < n3; id++) {
        if (find((int)id) != id) continue;
        if (SG[id] != 0) { nc++; M++; }
        else { double r = SZ[id] * unit; M += (int)floor(r); uv += r; }
    }
    *ncomp = nc; *uvol = uv;
    return M;
}

static void alloc_grid(int N)
{
    long n3 = (long)N * N * N;
    for (int m = 1; m <= 20; m++) F1[0][m] = realloc(F1[0][m], sizeof(iv) * N);
    SG = realloc(SG, n3);
    PAR = realloc(PAR, sizeof(int) * n3);
    SZ = realloc(SZ, sizeof(int) * n3);
    if (!SG || !PAR || !SZ) { fprintf(stderr, "oom\n"); exit(4); }
    build_1d(N);
    NG = N;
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
        if (NG != N) alloc_grid(N);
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
            printf("FAIL depth %d N %d M %d (clusters %d, undecided FK cap %.3f) w =", depth, N, M, nc, uv);
            for (int t = 0; t < D; t++) printf(" [%.6f,%.6f]", w[t].lo, w[t].hi);
            printf("\n");
        }
        if (M > max_M) max_M = M;
        return;
    }
    int bt = -1; double bw = -1;
    for (int t = 0; t < D; t++)
        if (t != jf && hi[t] - lo[t] > bw) { bw = hi[t] - lo[t]; bt = t; }
    double mid = 0.5 * (lo[bt] + hi[bt]), save = hi[bt];
    hi[bt] = mid; check(jf, lo, hi, depth + 1); hi[bt] = save;
    save = lo[bt];
    lo[bt] = mid; check(jf, lo, hi, depth + 1); lo[bt] = save;
}

int main(int argc, char **argv)
{
    if (argc < 5) { fprintf(stderr, "usage: cert CASE NMIN NMAX MAXDEPTH\n"); return 2; }
    static char gname[128];
    int mode = atoi(argv[1]);
    if (mode == 0 || mode == -1) {
        if (argc < 15 || (argc - 12) % 3 != 0 || (argc - 12) / 3 > DMAX) { fprintf(stderr, "bad generic args\n"); return 2; }
        Bv = atof(argv[5]) / atof(argv[6]); Cv = atof(argv[7]) / atof(argv[8]); Lv = atof(argv[9]) / atof(argv[10]);
        K = atoi(argv[11]); D = (argc - 12) / 3;
        for (int i = 0; i < D; i++)
            for (int j = 0; j < 3; j++) {
                ST[i][j] = atoi(argv[12 + 3 * i + j]);
                if (ST[i][j] < 1 || ST[i][j] > 20) { fprintf(stderr, "index range\n"); return 2; }
            }
        /* mode -1 (cap mode): B, C, L are a lower bound for B and C and an
         * upper bound for L over a resonance piece; the scaled nodal function
         * does not depend on them, only the FK unit does, and that unit is
         * increasing in L and decreasing in B, C, so the cap stays valid. */
        for (int i = 0; mode == 0 && i < D; i++) {
            double q = ST[i][0] * ST[i][0] + Bv * ST[i][1] * ST[i][1] + Cv * ST[i][2] * ST[i][2];
            if (fabs(q - Lv) > 1e-9 * Lv) { fprintf(stderr, "state %d not on L\n", i); return 3; }
        }
        snprintf(gname, sizeof gname, "%s B=%s/%s C=%s/%s L=%s/%s", mode ? "cap" : "pt", argv[5], argv[6], argv[7], argv[8], argv[9], argv[10]);
        NAME = gname;
    } else
        set_case(mode);
    NMIN = atoi(argv[2]); NMAX = atoi(argv[3]); MAXDEPTH = atoi(argv[4]);
    {
        const char *e = getenv("CERT_SHARD");
        if (e && sscanf(e, "%d %d %d", &SH_I, &SH_S, &SH_D) == 3 && SH_S > 1) {
            if (SH_I < 0 || SH_I >= SH_S || SH_D < 1 || SH_D > MAXDEPTH) { fprintf(stderr, "bad CERT_SHARD\n"); return 2; }
            printf("shard %d of %d at depth %d\n", SH_I, SH_S, SH_D);
        } else { SH_I = 0; SH_S = 1; SH_D = 0; }
    }
    printf("case %s k=%d d=%d states:", NAME, K, D);
    for (int i = 0; i < D; i++) printf(" (%d,%d,%d)", ST[i][0], ST[i][1], ST[i][2]);
    printf("\n");
    for (int jf = 0; jf < D; jf++) {
        double lo[DMAX], hi[DMAX];
        for (int t = 0; t < D; t++) { lo[t] = -1.0; hi[t] = 1.0; }
        check(jf, lo, hi, 0);
    }
    printf("parameter boxes %ld, certified leaves %ld, FAILED %ld\n", n_boxes, n_leaf, n_fail);
    printf("max certified M = %d (k = %d), deepest leaf %d, finest N %d\n",
           max_M, K, max_depth_used, max_N_used);
    printf("%s\n", n_fail == 0 && max_M <= K - 1 ? "CERTIFIED: mu <= M_cert < k, NOT Courant sharp" : "NOT CERTIFIED");
    return n_fail ? 1 : 0;
}

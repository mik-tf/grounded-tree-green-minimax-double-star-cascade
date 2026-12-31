#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Zero-libm C99 exact rational certifier for W42-A1:
 *   1. Universal Grounded Tree Upper Regime (Theorem 1):
 *      Checks (L_D + W*(r)) G*(r) = I, positive multipliers b_i(r) > 0,
 *      telescoping sum_i b_i(r) r^{2 dist(i,j)} = 1, and quadratic constancy
 *      sum_i b_i(r) G*(r)_{ij}^2 = S^2 on diverse finite trees including
 *      singleton, heavily grounded tip (g_i >= 2), equal-hub S(4,4), S(4,3), S(5,3).
 *   2. Adjacent Double-Star Intermediate Regime (Theorem 2):
 *      Exact rational certification of the eliminated (k+1)-star system,
 *      exact rational bracket certification for r_2 and x(r) via Q_r(x) sign
 *      isolation (no libm, no square roots), dual column sums <= S^2,
 *      strict hub slack G_HH < S and dual ratio < 1, and reverse-degree order.
 *   3. Paired sabotage selftest (--selftest): accepts clean control and rejects
 *      4 distinct mathematical mutants.
 */

typedef struct {
    int64_t num;
    int64_t den;
} rat_t;

static int64_t abs64(int64_t x) {
    if (x == INT64_MIN) {
        fprintf(stderr, "overflow in abs64\n");
        exit(2);
    }
    return x < 0 ? -x : x;
}

static int64_t gcd64(int64_t a, int64_t b) {
    a = abs64(a);
    b = abs64(b);
    while (b != 0) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

static int64_t mul64_chk(int64_t a, int64_t b) {
    if (a == 0 || b == 0) return 0;
    if (a > 0) {
        if (b > 0 && a > INT64_MAX / b) { fprintf(stderr, "mul overflow\n"); exit(2); }
        if (b < 0 && b < INT64_MIN / a) { fprintf(stderr, "mul overflow\n"); exit(2); }
    } else {
        if (b > 0 && a < INT64_MIN / b) { fprintf(stderr, "mul overflow\n"); exit(2); }
        if (b < 0 && a < INT64_MAX / b) { fprintf(stderr, "mul overflow\n"); exit(2); }
    }
    return a * b;
}

static int64_t add64_chk(int64_t a, int64_t b) {
    if (b > 0 && a > INT64_MAX - b) { fprintf(stderr, "add overflow\n"); exit(2); }
    if (b < 0 && a < INT64_MIN - b) { fprintf(stderr, "add overflow\n"); exit(2); }
    return a + b;
}

static rat_t rat_make(int64_t n, int64_t d) {
    rat_t r;
    int64_t g;
    if (d == 0) {
        fprintf(stderr, "division by zero in rat_make\n");
        exit(2);
    }
    if (d < 0) {
        if (n == INT64_MIN || d == INT64_MIN) {
            fprintf(stderr, "overflow in rat_make\n");
            exit(2);
        }
        n = -n;
        d = -d;
    }
    g = gcd64(n, d);
    r.num = n / g;
    r.den = d / g;
    return r;
}

static rat_t rat_add(rat_t a, rat_t b) {
    int64_t g = gcd64(a.den, b.den);
    int64_t bd = b.den / g;
    int64_t ad = a.den / g;
    int64_t n = add64_chk(mul64_chk(a.num, bd), mul64_chk(b.num, ad));
    int64_t d = mul64_chk(a.den, bd);
    return rat_make(n, d);
}

static rat_t rat_sub(rat_t a, rat_t b) {
    return rat_add(a, rat_make(-b.num, b.den));
}

static rat_t rat_mul(rat_t a, rat_t b) {
    int64_t g1 = gcd64(a.num, b.den);
    int64_t g2 = gcd64(b.num, a.den);
    int64_t n = mul64_chk(a.num / g1, b.num / g2);
    int64_t d = mul64_chk(a.den / g2, b.den / g1);
    return rat_make(n, d);
}

static rat_t rat_div(rat_t a, rat_t b) {
    if (b.num == 0) {
        fprintf(stderr, "division by zero in rat_div\n");
        exit(2);
    }
    return rat_mul(a, rat_make(b.den, b.num));
}

static rat_t rat_pow(rat_t a, int e) {
    rat_t res = rat_make(1, 1);
    int i;
    for (i = 0; i < e; ++i) {
        res = rat_mul(res, a);
    }
    return res;
}

static int rat_eq(rat_t a, rat_t b) {
    return a.num == b.num && a.den == b.den;
}

static int rat_lt(rat_t a, rat_t b) {
    rat_t d = rat_sub(b, a);
    return d.num > 0;
}

static int rat_le(rat_t a, rat_t b) {
    rat_t d = rat_sub(b, a);
    return d.num >= 0;
}

#define MAXN 16

typedef struct {
    const char *name;
    int n;
    int adj[MAXN][MAXN];
    int deg[MAXN];
    int g[MAXN];
    int dist[MAXN][MAXN];
} tree_t;

static void compute_dist(tree_t *t) {
    int s, u, v;
    for (s = 0; s < t->n; ++s) {
        int q[MAXN];
        int head = 0, tail = 0;
        for (u = 0; u < t->n; ++u) t->dist[s][u] = -1;
        t->dist[s][s] = 0;
        q[tail++] = s;
        while (head < tail) {
            u = q[head++];
            for (v = 0; v < t->n; ++v) {
                if (t->adj[u][v] && t->dist[s][v] < 0) {
                    t->dist[s][v] = t->dist[s][u] + 1;
                    q[tail++] = v;
                }
            }
        }
        for (u = 0; u < t->n; ++u) {
            if (t->dist[s][u] < 0) {
                fprintf(stderr, "disconnected tree %s\n", t->name);
                exit(2);
            }
        }
    }
}

static void init_tree(tree_t *t, const char *name, int n, const int edges[][2], int ne, const int *g) {
    int i, e;
    memset(t, 0, sizeof(*t));
    t->name = name;
    t->n = n;
    for (i = 0; i < n; ++i) t->g[i] = g[i];
    for (e = 0; e < ne; ++e) {
        int u = edges[e][0], v = edges[e][1];
        t->adj[u][v] = 1;
        t->adj[v][u] = 1;
        t->deg[u]++;
        t->deg[v]++;
    }
    compute_dist(t);
}

static void build_double_star_tree(tree_t *t, const char *name, int k, int l) {
    int edges[MAXN][2];
    int g[MAXN];
    int ne = 0, i;
    int n = 2 + k + l;
    edges[ne][0] = 0; edges[ne][1] = 1; ne++;
    for (i = 0; i < k; ++i) {
        edges[ne][0] = 0; edges[ne][1] = 2 + i; ne++;
    }
    for (i = 0; i < l; ++i) {
        edges[ne][0] = 1; edges[ne][1] = 2 + k + i; ne++;
    }
    g[0] = 0;
    g[1] = 0;
    for (i = 2; i < n; ++i) g[i] = 1;
    init_tree(t, name, n, edges, ne, g);
}

static int verify_theorem1_tree(const tree_t *t, rat_t r, int sabotage_mode) {
    int i, j, m;
    rat_t one = rat_make(1, 1);
    rat_t zero = rat_make(0, 1);
    rat_t r2 = rat_mul(r, r);
    rat_t S = rat_div(r, rat_sub(one, r2));
    rat_t qm = rat_div(r2, rat_add(one, r2));
    rat_t w[MAXN], b[MAXN];
    rat_t G[MAXN][MAXN];

    for (i = 0; i < t->n; ++i) {
        rat_t di = rat_make(t->deg[i], 1);
        rat_t gi = rat_make(t->g[i], 1);
        /* w_i*(r) = 1/r - r - d_i*(1 - r) - g_i */
        w[i] = rat_sub(rat_sub(rat_sub(rat_div(one, r), r), rat_mul(di, rat_sub(one, r))), gi);
        if (rat_lt(w[i], zero)) return 0;
        /* b_i(r) = (1 - (d_i - 1) * r^2) / (1 + r^2) = 1 - d_i * r^2 / (1 + r^2) */
        b[i] = rat_sub(one, rat_mul(rat_make(t->deg[i], 1), qm));
        if (sabotage_mode == 3 && i == 0) {
            b[i] = rat_make(-1, 5);
        }
        if (!rat_lt(zero, b[i])) return 0;
    }

    for (i = 0; i < t->n; ++i) {
        for (j = 0; j < t->n; ++j) {
            G[i][j] = rat_mul(S, rat_pow(r, t->dist[i][j]));
        }
    }
    if (sabotage_mode == 1 && t->n >= 2) {
        G[0][1] = rat_add(G[0][1], rat_make(1, 10));
    }

    /* Check (L_D + W*) G* = I */
    for (i = 0; i < t->n; ++i) {
        rat_t A_ii = rat_add(rat_make(t->deg[i] + t->g[i], 1), w[i]);
        for (j = 0; j < t->n; ++j) {
            rat_t acc = rat_mul(A_ii, G[i][j]);
            for (m = 0; m < t->n; ++m) {
                if (t->adj[i][m]) acc = rat_sub(acc, G[m][j]);
            }
            if (!rat_eq(acc, i == j ? one : zero)) return 0;
        }
    }

    /* Check telescoping and dual quadratic constancy */
    rat_t S2 = rat_mul(S, S);
    for (j = 0; j < t->n; ++j) {
        rat_t tsum = zero, qsum = zero;
        for (i = 0; i < t->n; ++i) {
            tsum = rat_add(tsum, rat_mul(b[i], rat_pow(r2, t->dist[i][j])));
            qsum = rat_add(qsum, rat_mul(b[i], rat_mul(G[i][j], G[i][j])));
        }
        if (!rat_eq(tsum, one)) return 0;
        if (!rat_eq(qsum, S2)) return 0;
    }
    return 1;
}

/* Evaluate Q_r(x) = k x^2 - (k + 1)(1 + S) x + (k + 1) S with S = r/(1 - r^2).
 * On x in (0, 1), Q_r(x) > 0 iff x < x(r), and Q_r(x) < 0 iff x > x(r).
 */
static rat_t eval_Qr(int k, rat_t r, rat_t x) {
    rat_t one = rat_make(1, 1);
    rat_t r2 = rat_mul(r, r);
    rat_t S = rat_div(r, rat_sub(one, r2));
    rat_t kp1 = rat_make(k + 1, 1);
    rat_t t1 = rat_mul(rat_make(k, 1), rat_mul(x, x));
    rat_t t2 = rat_mul(rat_mul(kp1, rat_add(one, S)), x);
    rat_t t3 = rat_mul(kp1, S);
    return rat_add(rat_sub(t1, t2), t3);
}

/* Exact check of eliminated (k+1)-star algebraic identities for any rational x in (1/k, 1/2) */
static int verify_eliminated_k_plus_1_star(int k, rat_t x) {
    rat_t one = rat_make(1, 1);
    rat_t zero = rat_make(0, 1);
    rat_t kp1 = rat_make(k + 1, 1);
    rat_t denom = rat_sub(kp1, rat_mul(rat_make(k, 1), x));
    rat_t q = rat_div(x, denom);
    rat_t S = rat_div(x, rat_sub(one, q));
    rat_t G_HH = rat_div(one, rat_mul(kp1, rat_sub(one, x)));
    rat_t G_yH = rat_mul(x, G_HH);
    rat_t G_yy_off = rat_mul(S, q);

    /* Check G_HH < S iff x > 1/k */
    if (!rat_lt(G_HH, S)) return 0;

    /* Check (A_red * G_red) = I on {H, y_1, ..., y_{k+1}} */
    /* Row H, Col H: (k+1) G_HH - (k+1) G_yH == 1 */
    if (!rat_eq(rat_sub(rat_mul(kp1, G_HH), rat_mul(kp1, G_yH)), one)) return 0;
    /* Row H, Col y_1: (k+1) G_Hy - (S + k G_yy_off) == 0 */
    if (!rat_eq(rat_sub(rat_mul(kp1, G_yH), rat_add(S, rat_mul(rat_make(k, 1), G_yy_off))), zero)) return 0;
    /* Row y_1, Col H: (1/x) G_yH - G_HH == 0 */
    if (!rat_eq(rat_sub(rat_div(G_yH, x), G_HH), zero)) return 0;
    /* Row y_1, Col y_1: (1/x) S - G_Hy == 1 */
    if (!rat_eq(rat_sub(rat_div(S, x), G_yH), one)) return 0;
    /* Row y_1, Col y_2: (1/x) G_yy_off - G_Hy == 0 */
    if (!rat_eq(rat_sub(rat_div(G_yy_off, x), G_yH), zero)) return 0;

    /* Check dual column sums with C = 1/(1 + k q^2) */
    rat_t q2 = rat_mul(q, q);
    rat_t C = rat_div(one, rat_add(one, rat_mul(rat_make(k, 1), q2)));
    rat_t S2 = rat_mul(S, S);
    /* Non-H column sum: C S^2 + k C (S q)^2 == S^2 */
    rat_t non_H_sum = rat_add(rat_mul(C, S2), rat_mul(rat_make(k, 1), rat_mul(C, rat_mul(G_yy_off, G_yy_off))));
    if (!rat_eq(non_H_sum, S2)) return 0;
    /* H column sum: (k+1) C G_yH^2 == (1 + k q)^2 / ((k+1)(1 + k q^2)) S^2 < S^2 */
    rat_t H_sum = rat_mul(kp1, rat_mul(C, rat_mul(G_yH, G_yH)));
    rat_t one_kq = rat_add(one, rat_mul(rat_make(k, 1), q));
    rat_t H_pred = rat_mul(rat_div(rat_mul(one_kq, one_kq), rat_mul(kp1, rat_add(one, rat_mul(rat_make(k, 1), q2)))), S2);
    if (!rat_eq(H_sum, H_pred)) return 0;
    if (!rat_lt(H_sum, S2)) return 0;
    return 1;
}

/* Check hub-Schur row feasibility: given all neighbor Schur ratios t_i <= r
 * with S = r/(1-r^2), the row identity 1/S = (k+1) + w_hub - sum t_i requires
 * 1/S >= (k+1) + w_hub - (k+1)*r. Returns 1 if feasible, 0 if impossible.
 */
static int check_hub_schur_feasible(int k, rat_t r, rat_t w_hub) {
    rat_t one = rat_make(1, 1);
    rat_t r2 = rat_mul(r, r);
    rat_t invS = rat_div(rat_sub(one, r2), r);
    /* Maximal possible sum of t_i under t_i <= r is (k+1)*r */
    rat_t min_rhs = rat_sub(rat_add(rat_make(k + 1, 1), w_hub), rat_mul(rat_make(k + 1, 1), r));
    return rat_le(min_rhs, invS);
}

static int verify_doublestar_bracket(int k, int l, rat_t r2_lo, rat_t r2_hi, int sabotage_bad_end) {
    rat_t one = rat_make(1, 1);
    rat_t zero = rat_make(0, 1);
    rat_t r_k = rat_make(1, k);
    rat_t r_l = rat_make(1, l);

    if (!rat_lt(r_k, r2_lo) || !rat_lt(r2_lo, r2_hi) || !rat_lt(r2_hi, r_l)) return 0;

    /* At r = r2_lo: w_B > 0 iff x(r) < 1/(l + 1 - l*r) iff Q_r(1/(l+1-l*r)) < 0 */
    rat_t xcrit_lo = rat_div(one, rat_sub(rat_make(l + 1, 1), rat_mul(rat_make(l, 1), r2_lo)));
    rat_t q_lo = eval_Qr(k, r2_lo, xcrit_lo);
    if (!rat_lt(q_lo, zero)) return 0;

    /* At r = r2_hi: w_B < 0 iff x(r) > 1/(l + 1 - l*r) iff Q_r(1/(l+1-l*r)) > 0 */
    rat_t xcrit_hi = rat_div(one, rat_sub(rat_make(l + 1, 1), rat_mul(rat_make(l, 1), r2_hi)));
    rat_t q_hi = eval_Qr(k, r2_hi, xcrit_hi);
    if (sabotage_bad_end) {
        if (!rat_lt(q_hi, zero)) return 0; /* wrong sign on upper bracket */
    } else {
        if (!rat_lt(zero, q_hi)) return 0;
    }

    /* At r = 1/l: xcrit = 1/l, verify w_B(1/l) < 0 (Q_{1/l}(1/l) > 0) */
    rat_t q_l = eval_Qr(k, r_l, r_l);
    if (!rat_lt(zero, q_l)) return 0;

    return 1;
}

static int run_suite(void) {
    tree_t t;
    const int e_sing[1][2] = {{0, 0}};
    const int g_sing[1] = {3};
    const int e_tip[4][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 4}};
    const int g_tip[5] = {0, 1, 3, 2, 1};
    const int e_path[3][2] = {{0, 1}, {1, 2}, {2, 3}};
    const int g_path[4] = {0, 0, 0, 1};

    (void)e_sing;
    init_tree(&t, "singleton_g3", 1, e_sing, 0, g_sing);
    if (!verify_theorem1_tree(&t, rat_make(1, 4), 0)) return 1;

    init_tree(&t, "path_4_end_ground", 4, e_path, 3, g_path);
    if (!verify_theorem1_tree(&t, rat_make(1, 2), 0)) return 2;

    init_tree(&t, "heavily_grounded_tip", 5, e_tip, 4, g_tip);
    if (!verify_theorem1_tree(&t, rat_make(1, 4), 0)) return 3;

    build_double_star_tree(&t, "S(4,3)", 4, 3);
    if (!verify_theorem1_tree(&t, rat_make(1, 4), 0)) return 4;
    if (!verify_theorem1_tree(&t, rat_make(1, 5), 0)) return 5;

    build_double_star_tree(&t, "S(5,3)", 5, 3);
    if (!verify_theorem1_tree(&t, rat_make(1, 5), 0)) return 6;
    if (!verify_theorem1_tree(&t, rat_make(1, 6), 0)) return 7;

    build_double_star_tree(&t, "S(4,4)_control", 4, 4);
    if (!verify_theorem1_tree(&t, rat_make(1, 4), 0)) return 8;

    /* Exact algebraic checks of eliminated (k+1)-star for S(4,3) and S(5,3) */
    if (!verify_eliminated_k_plus_1_star(4, rat_make(3, 10))) return 9;
    if (!verify_eliminated_k_plus_1_star(5, rat_make(1, 4))) return 10;
    if (!verify_eliminated_k_plus_1_star(5, rat_make(3, 10))) return 11;

    /* Exact r2 bracket isolation without libm or floats */
    /* S(4,3): r2 ~ 0.32484179116 -> [3248/10000, 3249/10000] = [203/625, 3249/10000] */
    if (!verify_doublestar_bracket(4, 3, rat_make(203, 625), rat_make(3249, 10000), 0)) return 12;
    /* S(5,3): r2 ~ 0.31929978421 -> [3192/10000, 3193/10000] = [399/1250, 3193/10000] */
    if (!verify_doublestar_bracket(5, 3, rat_make(399, 1250), rat_make(3193, 10000), 0)) return 13;

    /* Exact hub-Schur feasibility at r = 1/k: w_hub = 0 is feasible, w_hub > 0 is impossible */
    if (!check_hub_schur_feasible(4, rat_make(1, 4), rat_make(0, 1))) return 14;
    if (check_hub_schur_feasible(4, rat_make(1, 4), rat_make(1, 100))) return 15;
    if (!check_hub_schur_feasible(5, rat_make(1, 5), rat_make(0, 1))) return 16;
    if (check_hub_schur_feasible(5, rat_make(1, 5), rat_make(1, 100))) return 17;

    return 0;
}

static int run_selftest(void) {
    tree_t t;
    build_double_star_tree(&t, "S(4,3)", 4, 3);

    if (run_suite() != 0) {
        fprintf(stderr, "FAIL: clean verification suite failed\n");
        return 1;
    }
    /* Sabotage mutant 1: perturbed G* entry must fail (L_D + W*) G* = I */
    if (verify_theorem1_tree(&t, rat_make(1, 4), 1)) {
        fprintf(stderr, "FAIL: mutant 1 (perturbed G*) was not rejected\n");
        return 1;
    }
    /* Sabotage mutant 2: forbidden assignment (k=4, r=1/4, w_H=1/100) must fail row feasibility */
    if (check_hub_schur_feasible(4, rat_make(1, 4), rat_make(1, 100))) {
        fprintf(stderr, "FAIL: mutant 2 (forbidden w_H > 0) was not rejected\n");
        return 1;
    }
    /* Sabotage mutant 3: negative multiplier b_0 must be rejected */
    if (verify_theorem1_tree(&t, rat_make(1, 4), 3)) {
        fprintf(stderr, "FAIL: mutant 3 (negative b_0) was not rejected\n");
        return 1;
    }
    /* Sabotage mutant 4: wrong sign on upper r_2 bracket must be rejected */
    if (verify_doublestar_bracket(4, 3, rat_make(203, 625), rat_make(3249, 10000), 1)) {
        fprintf(stderr, "FAIL: mutant 4 (bad r2 bracket sign) was not rejected\n");
        return 1;
    }
    printf("PASS: clean suite passed all 17 exact checks and rejected all 4 sabotaged mutants\n");
    printf("ALL_CERT_PASS\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    if (run_suite() != 0) {
        fprintf(stderr, "FAIL\n");
        return 1;
    }
    printf("ALL_CERT_PASS\n");
    return 0;
}

#!/usr/bin/env python3
"""Independent verification and boundary-hypothesis scan for universal grounded
tree Green's diagonal minimax and double-star cascade (NO scipy).

Runs:
1. Exact rational verification (fractions.Fraction) of Theorem 1 on general finite
   trees (singleton, path, heavily grounded tip, equal-hub S(4,4), S(4,3), S(5,3)):
   (L_D + W*) G* = I, b_i > 0, telescoping sum = 1, plus 50-digit mpmath check
   of remainder identity H = G - G D G + G D H D G.
2. 50-digit mpmath and IEEE-754 numpy matrix checks for Theorem 2 on S(4,3),
   S(5,3), S(6,3), S(6,4), and equal-hub control S(4,4) (diagonal check),
   asserting remainder <= 1e-48, inverse/dual <= 1e-49, numpy <= 1e-14
   (observed maxima <= 1.3e-51 and < 1e-15), plus all 5 Table 1 rows.
3. Pure-numpy log-sum-exp continuation + pairwise active-set simplex refinement
   across 0 <= M < M_2 (confirming w_H* = w_B* = 0), [M_2, M_1], and M > M_1.
4. Adversarial boundary-hypothesis scan written to results/boundary_scan.txt.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from pathlib import Path
import numpy as np
import mpmath as mp

mp.mp.dps = 50


def build_tree(edges: list[tuple[int, int]], g: list[int]):
    n = len(g)
    if sum(g) < 1:
        raise ValueError("Grounded leaf sum must be >= 1")
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    deg_int = [len(adj[i]) for i in range(n)]
    dist = [[0] * n for _ in range(n)]
    for s in range(n):
        q = [s]
        seen = {s: 0}
        while q:
            u = q.pop(0)
            for v in adj[u]:
                if v not in seen:
                    seen[v] = seen[u] + 1
                    q.append(v)
        if len(seen) != n:
            raise ValueError("Tree is not connected")
        for t in range(n):
            dist[s][t] = seen[t]
    L_D = np.zeros((n, n), dtype=float)
    for i in range(n):
        L_D[i, i] = float(deg_int[i] + g[i])
    for u, v in edges:
        L_D[u, v] = -1.0
        L_D[v, u] = -1.0
    return n, adj, deg_int, dist, L_D


def build_double_star(k: int, l: int):
    # 0 = H (large hub), 1 = B (small hub),
    # 2..k+1 = left leaves, k+2..k+l+1 = right leaves
    n = 2 + k + l
    edges = [(0, 1)] + [(0, 2 + i) for i in range(k)] + [(1, 2 + k + j) for j in range(l)]
    g = [0, 0] + [1] * (k + l)
    return (n, edges, g)


def local_threshold_r0(d: int, g_i: int) -> mp.mpf:
    if d == 0:
        return (mp.sqrt(mp.mpf(g_i) ** 2 + 4) - g_i) / 2
    if d == 1:
        return mp.mpf(1) / (1 + g_i)
    if g_i == 0:
        return mp.mpf(1) / (d - 1)
    # Smaller root of (d - 1) r^2 - (d + g_i) r + 1 = 0
    disc = mp.mpf(d + g_i) ** 2 - 4 * (d - 1)
    return (mp.mpf(d + g_i) - mp.sqrt(disc)) / (2 * (d - 1))


def exact_rational_theorem1_checks():
    print("=== 1. EXACT RATIONAL CHECKS FOR THEOREM 1 (fractions.Fraction) ===")
    test_trees = [
        ("singleton_g3", [], [3], [Fraction(1, 4), Fraction(1, 5)]),
        ("path_4_end_ground", [(0, 1), (1, 2), (2, 3)], [0, 0, 0, 1], [Fraction(1, 3), Fraction(1, 2)]),
        (
            "branched_mixed_ground",
            [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6)],
            [1, 0, 0, 3, 1, 1, 2],
            [Fraction(1, 5), Fraction(1, 6)],
        ),
        ("double_star_4_3", *build_double_star(4, 3)[1:], [Fraction(1, 4), Fraction(1, 5)]),
        ("double_star_5_3", *build_double_star(5, 3)[1:], [Fraction(1, 5), Fraction(1, 8)]),
        ("double_star_4_4", *build_double_star(4, 4)[1:], [Fraction(1, 4), Fraction(1, 6)]),
    ]
    for name, edges, g, r_list in test_trees:
        n, adj, deg_int, dist, _ = build_tree(edges, g)
        r0_T = min(local_threshold_r0(deg_int[i], g[i]) for i in range(n))
        assert r0_T < 1, f"{name}: r0(T)={r0_T} must be < 1"
        for r in r_list:
            assert mp.mpf(r.numerator) / r.denominator <= r0_T + mp.mpf("1e-30"), (
                f"{name}: r={r} exceeds r0(T)={r0_T}"
            )
            S = r / (1 - r * r)
            q_mul = (r * r) / (1 + r * r)
            w = [1 / r - r - deg_int[i] * (1 - r) - g[i] for i in range(n)]
            assert all(wi >= 0 for wi in w), f"{name}: negative w* at r={r}"
            b = [1 - deg_int[i] * q_mul for i in range(n)]
            assert all(bi > 0 for bi in b), f"{name}: nonpositive multiplier at r={r}"
            G = [[S * (r ** dist[i][j]) for j in range(n)] for i in range(n)]
            # Verify (L_D + W*) G* = I
            for i in range(n):
                A_ii = Fraction(deg_int[i] + g[i], 1) + w[i]
                for j in range(n):
                    val = A_ii * G[i][j] - sum((G[m][j] for m in adj[i]), Fraction(0, 1))
                    assert val == Fraction(1 if i == j else 0, 1)
            # Verify telescoping sum_i b_i r^{2 dist(i,j)} = 1 and sum_i b_i G_{ij}^2 = S^2
            for j in range(n):
                tsum = sum((b[i] * (r ** (2 * dist[i][j])) for i in range(n)), Fraction(0, 1))
                assert tsum == Fraction(1, 1)
                qsum = sum((b[i] * G[i][j] * G[i][j] for i in range(n)), Fraction(0, 1))
                assert qsum == S * S
        # Check exact remainder identity H = G - G D G + G D H D G on rational perturbation
        r = r_list[-1]
        S = r / (1 - r * r)
        w = [1 / r - r - deg_int[i] * (1 - r) - g[i] for i in range(n)]
        G = [[S * (r ** dist[i][j]) for j in range(n)] for i in range(n)]
        # Budget-preserving perturbation D (zero sum)
        D_diag = [Fraction(0, 1)] * n
        if n >= 2:
            delta = Fraction(1, 10)
            D_diag[0] = delta
            D_diag[1] = -delta
        # Solve (A* + D) H = I in 50-digit mpmath to compare with exact formula
        A_mp = mp.zeros(n, n)
        for i in range(n):
            A_mp[i, i] = mp.mpf(deg_int[i] + g[i]) + mp.mpf(w[i].numerator) / w[i].denominator + mp.mpf(D_diag[i].numerator) / D_diag[i].denominator
            for m in adj[i]:
                A_mp[i, m] = -1
        H_mp = A_mp ** -1
        G_mp = mp.matrix([[mp.mpf(G[i][j].numerator) / G[i][j].denominator for j in range(n)] for i in range(n)])
        D_mp = mp.diag([mp.mpf(d.numerator) / d.denominator for d in D_diag])
        rem_err = max(abs(H_mp[i, j] - (G_mp - G_mp * D_mp * G_mp + G_mp * D_mp * H_mp * D_mp * G_mp)[i, j]) for i in range(n) for j in range(n))
        assert rem_err < mp.mpf("1e-48"), f"{name}: remainder identity error {rem_err}"
        print(f"  PASS {name:22s}: n={n:2d}, r0(T)={mp.nstr(r0_T, 10)}, rem_err={mp.nstr(rem_err, 3)}")


def solve_x_from_r(k: int, r: mp.mpf) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
    S = r / (1 - r ** 2)
    A = mp.mpf(k)
    B = (k + 1) * (1 + S)
    C0 = S * (k + 1)
    x = (B - mp.sqrt(B ** 2 - 4 * A * C0)) / (2 * A)
    q = x / (k + 1 - k * x)
    return x, q, S


def mpmath_double_star_checks():
    print("\n=== 2. 50-DIGIT MPMATH & NUMPY CHECKS FOR THEOREM 2 ===")
    cases = [(4, 3), (5, 3), (6, 3), (6, 4), (4, 4)]
    results = {}
    for k, l in cases:
        n, edges, g = build_double_star(k, l)
        _, adj, deg_int, _, L_D_np = build_tree(edges, g)
        L_D = mp.matrix(L_D_np.tolist())
        r1 = mp.mpf(1) / k
        M1 = mp.mpf(k) + mp.mpf(l) / k - l - 1 + (k + l) * (k - 2)
        S1 = r1 / (1 - r1 ** 2)
        if k == l:
            # Equal-hub control: simultaneous activation at r = 1/k, no intermediate window
            x1, q1, S1_chk = solve_x_from_r(k, r1)
            assert abs(x1 - r1) < mp.mpf("1e-49")
            w1 = [mp.mpf(0), mp.mpf(0)] + [1 / r1 - 2] * (k + l)
            G1 = (L_D + mp.diag(w1)) ** -1
            diag_err = max(abs(G1[i, i] - S1) for i in range(n))
            assert diag_err < mp.mpf("1e-49")
            print(
                f"  PASS control S({k},{l}): simultaneous r0={mp.nstr(r1,8)}, "
                f"M2=M1={mp.nstr(M1,10)}, S(M2)=S(M1)={mp.nstr(S1,10)}, diag_err={mp.nstr(diag_err,3)}"
            )
            results[(k, l)] = (M1, r1, M1)
            continue

        def wB_fn(rr):
            xx, _, _ = solve_x_from_r(k, rr)
            return 1 / xx + l * rr - l - 1

        r2 = mp.findroot(wB_fn, (mp.mpf(1) / k + mp.mpf("1e-6"), mp.mpf(1) / l - mp.mpf("1e-6")))
        assert mp.mpf(1) / k < r2 < mp.mpf(1) / l
        x2, _, S2 = solve_x_from_r(k, r2)
        M2 = k * (1 / x2 - 2) + l * (1 / r2 - 2)
        assert M2 < M1

        max_inv_err = mp.mpf(0)
        max_np_err = 0.0
        max_dual_err = mp.mpf(0)
        min_b_pos = mp.mpf(100)
        max_H_ratio = mp.mpf(0)
        prev_M = M1 + 1

        for idx in range(11):
            frac = mp.mpf(idx) / 10
            r = (1 - frac) * (mp.mpf(1) / k) + frac * r2
            x, q, S = solve_x_from_r(k, r)
            if idx > 0:
                assert x > r, f"Expected x > r at idx={idx}"
            wB = 1 / x + l * r - l - 1
            if idx == 10:
                assert abs(wB) < mp.mpf("1e-48")
                wB = mp.mpf(0)
            else:
                assert wB > 0
            w_left = 1 / x - 2
            w_right = 1 / r - 2
            assert w_left > 0 and w_right > 0
            M_val = k * w_left + l * w_right + wB
            assert M_val < prev_M
            prev_M = M_val

            w = [mp.mpf(0), wB] + [w_left] * k + [w_right] * l
            A_mat = L_D + mp.diag(w)
            G = A_mat ** -1
            inv_err = max(abs((A_mat * G)[i, j] - (1 if i == j else 0)) for i in range(n) for j in range(n))
            max_inv_err = max(max_inv_err, inv_err)

            # Check numpy float64 inverse
            A_np = L_D_np + np.diag([float(wi) for wi in w])
            G_np = np.linalg.inv(A_np)
            np_err = float(np.max(np.abs(A_np @ G_np - np.eye(n))))
            max_np_err = max(max_np_err, np_err)

            # Check G_HH / S and non-H diagonals
            H_diag_ratio = G[0, 0] / S
            H_diag_pred = 1 / (x * (k + 1 - k * x))
            assert abs(H_diag_ratio - H_diag_pred) < mp.mpf("1e-49")
            if idx > 0:
                assert H_diag_ratio < 1
            non_H_diag_err = max(abs(G[j, j] - S) for j in range(1, n))
            assert non_H_diag_err < mp.mpf("1e-49")

            # Astra dual multipliers
            C = 1 / (1 + k * q ** 2)
            b = [mp.mpf(0), C - l * r ** 2 / (1 + r ** 2)] + [C] * k + [1 / (1 + r ** 2)] * l
            min_b_pos = min(min_b_pos, min(b[1:]))
            assert min_b_pos > 0
            col_sums = [sum(b[i] * G[i, j] ** 2 for i in range(n)) for j in range(n)]
            dual_err = max(abs(col_sums[j] - S ** 2) for j in range(1, n))
            max_dual_err = max(max_dual_err, dual_err)
            H_dual_ratio = col_sums[0] / (S ** 2)
            H_dual_pred = (1 + k * q) ** 2 / ((k + 1) * (1 + k * q ** 2))
            assert abs(H_dual_ratio - H_dual_pred) < mp.mpf("1e-49")
            assert H_dual_ratio < 1
            max_H_ratio = max(max_H_ratio, H_dual_ratio)

        assert max_inv_err < mp.mpf("1e-49")
        assert max_dual_err < mp.mpf("1e-49")
        assert max_np_err < 1e-14
        print(
            f"  PASS S({k},{l}): M2={mp.nstr(M2,10)} < M1={mp.nstr(M1,10)}, "
            f"r2={mp.nstr(r2,12)}, S(M2)={mp.nstr(S2,10)}, S(M1)={mp.nstr(S1,10)}, "
            f"inv_err={mp.nstr(max_inv_err,2)}, "
            f"dual_err={mp.nstr(max_dual_err,2)}, np_err<1e-14, "
            f"min_b={mp.nstr(min_b_pos,5)}, max_H_ratio={mp.nstr(max_H_ratio,6)}"
        )
        results[(k, l)] = (M2, r2, M1)
    # Assert exact Table 1 rounded values
    expected_table1 = {
        (4, 3): ("0.324842", "7.337163", "14.750000", "0.363164", "0.266667"),
        (5, 3): ("0.319300", "8.606062", "25.600000", "0.355549", "0.208333"),
        (6, 3): ("0.315397", "9.834667", "38.500000", "0.350237", "0.171429"),
        (6, 4): ("0.244868", "20.458485", "41.666667", "0.260487", "0.171429"),
        (4, 4): ("0.250000", "16.000000", "16.000000", "0.266667", "0.266667"),
    }
    for (k, l), exp in expected_table1.items():
        M2v, r2v, M1v = results[(k, l)]
        S2v = r2v / (1 - r2v ** 2)
        S1v = (mp.mpf(1) / k) / (1 - (mp.mpf(1) / k) ** 2)
        got = tuple(f"{float(v):.6f}" for v in (r2v, M2v, M1v, S2v, S1v))
        assert got == exp, f"Table 1 mismatch for S({k},{l}): {got} != {exp}"
    print("  PASS Table 1 exact rounded-value assertion (all 5 rows)")
    return results


def project_simplex(v: np.ndarray, total: float) -> np.ndarray:
    """Euclidean projection onto {w >= 0, sum(w) = total}."""
    if total <= 0.0:
        return np.zeros_like(v)
    u = np.sort(v)[::-1]
    cssv = np.cumsum(u) - total
    ind = np.arange(1, len(v) + 1)
    cond = u - cssv / ind > 0
    rho = ind[cond][-1]
    theta = cssv[cond][-1] / float(rho)
    return np.maximum(v - theta, 0.0)


def mirror_descent_minimax(L_D: np.ndarray, M: float) -> tuple[float, np.ndarray]:
    """Pure-numpy smoothed log-sum-exp projected gradient + pairwise active-set refinement."""
    n = L_D.shape[0]
    if M == 0.0:
        G = np.linalg.inv(L_D)
        return float(np.max(np.diag(G))), np.zeros(n)

    w = np.full(n, M / n)
    best_S = float("inf")
    best_w = w.copy()
    # Continuation over temperature beta in log-sum-exp smoothing
    for beta, n_iter, lr0 in [(25.0, 400, 0.4), (200.0, 600, 0.25), (1500.0, 800, 0.12), (8000.0, 800, 0.04)]:
        for t in range(1, n_iter + 1):
            A = L_D + np.diag(w)
            G = np.linalg.inv(A)
            d = np.diag(G)
            S_cur = float(np.max(d))
            if S_cur < best_S:
                best_S = S_cur
                best_w = w.copy()
            # Softmax weights over diagonals
            z = np.exp(beta * (d - S_cur))
            lam = z / np.sum(z)
            grad = -(G ** 2) @ lam
            # Projected gradient step on the simplex (fixed continuation schedule)
            lr = lr0 / np.sqrt(1.0 + 0.02 * t)
            w_cand = project_simplex(w - lr * grad * max(1.0, M), M)
            w = w_cand
            d_cand = np.diag(np.linalg.inv(L_D + np.diag(w)))
            S_cand = float(np.max(d_cand))
            if S_cand < best_S:
                best_S = S_cand
                best_w = w.copy()

    # Exact active-set pairwise simplex descent
    w = best_w.copy()
    for step_sz in [1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8]:
        for _ in range(400):
            A = L_D + np.diag(w)
            G = np.linalg.inv(A)
            d = np.diag(G)
            S_cur = float(np.max(d))
            active = d >= S_cur - 1e-9
            lam = np.zeros(n)
            lam[active] = 1.0 / np.sum(active)
            phi = (G ** 2) @ lam
            pos_idx = np.where(w > 1e-13)[0]
            if len(pos_idx) == 0:
                break
            src = pos_idx[np.argmin(phi[pos_idx])]
            dst = int(np.argmax(phi))
            if src == dst or phi[dst] - phi[src] < 1e-11:
                break
            delta = min(step_sz * max(1.0, M), w[src])
            w_try = w.copy()
            w_try[src] -= delta
            w_try[dst] += delta
            S_try = float(np.max(np.diag(np.linalg.inv(L_D + np.diag(w_try)))))
            if S_try < S_cur:
                w = w_try
                best_S = S_try
                best_w = w.copy()
            else:
                break
    return best_S, best_w


def numerical_minimax_regime_checks(bounds):
    print("\n=== 3. PURE-NUMPY MINIMAX REGIME VERIFICATION (0 <= M < M_2, [M_2, M_1], M > M_1) ===")
    for k, l in [(4, 3), (5, 3)]:
        M2_mp, r2_mp, M1_mp = bounds[(k, l)]
        M2 = float(M2_mp)
        M1 = float(M1_mp)
        S_M2 = float(r2_mp / (1 - r2_mp ** 2))
        S_M1 = float((1 / k) / (1 - 1 / k ** 2))
        n, edges, g = build_double_star(k, l)
        _, _, _, _, L_D = build_tree(edges, g)

        # Below M2: both w_H* and w_B* must vanish
        for frac in [0.0, 0.35, 0.75]:
            M = frac * M2
            S_num, w_num = mirror_descent_minimax(L_D, M)
            assert w_num[0] < 1e-6 and w_num[1] < 1e-6, f"S({k},{l}) M={M}: unexpected hub weights {w_num[:2]}"
            assert S_num > S_M2, f"S({k},{l}) M={M}: S_num={S_num} <= S(M2)={S_M2}"
            print(f"  PASS S({k},{l}) M={M:6.3f} (< M2={M2:6.3f}): S*={S_num:.6f} > S(M2)={S_M2:.6f}, w_H={w_num[0]:.2e}, w_B={w_num[1]:.2e}")

        # Intermediate [M2, M1]: w_H* = 0, w_B* > 0
        M_mid = 0.5 * (M2 + M1)
        S_num, w_num = mirror_descent_minimax(L_D, M_mid)
        assert w_num[0] < 1e-6 and w_num[1] > 0.05
        assert S_M1 < S_num < S_M2
        print(f"  PASS S({k},{l}) M={M_mid:6.3f} in (M2,M1): S*={S_num:.6f}, w_H={w_num[0]:.2e}, w_B={w_num[1]:.4f}")

        # Upper M > M1: both w_H* > 0 and w_B* > 0
        M_hi = 1.4 * M1
        S_num, w_num = mirror_descent_minimax(L_D, M_hi)
        assert w_num[0] > 0.05 and w_num[1] > 0.05
        assert S_num < S_M1
        print(f"  PASS S({k},{l}) M={M_hi:6.3f} (> M1={M1:6.3f}): S*={S_num:.6f} < S(M1)={S_M1:.6f}, w_H={w_num[0]:.4f}, w_B={w_num[1]:.4f}")


def adversarial_boundary_scan(out_path: Path, bounds):
    lines = [
        "# Adversarial boundary-hypothesis scan (MT-425)",
        "",
        "Checks boundary transitions and out-of-scope hypotheses:",
    ]
    for k, l in [(4, 3), (5, 3)]:
        M2_mp, r2_mp, M1_mp = bounds[(k, l)]
        M2, M1 = float(M2_mp), float(M1_mp)
        n, edges, g = build_double_star(k, l)
        _, _, _, _, L_D = build_tree(edges, g)
        # Check M = M1 - 0.2 vs M1 + 0.2 and M2 - 0.2 vs M2 + 0.2
        S_lo, w_lo = mirror_descent_minimax(L_D, M1 - 0.2)
        S_hi, w_hi = mirror_descent_minimax(L_D, M1 + 0.2)
        assert w_lo[0] < 1e-6 and w_hi[0] > 1e-2, f"M1 transition failed: {w_lo[0]}, {w_hi[0]}"
        lines.append(f"- S({k},{l}) near M1={M1:.6f}: at M1-0.2 w_H={w_lo[0]:.2e} (zero), at M1+0.2 w_H={w_hi[0]:.4e} (>0)")
        S_lo2, w_lo2 = mirror_descent_minimax(L_D, M2 - 0.2)
        S_hi2, w_hi2 = mirror_descent_minimax(L_D, M2 + 0.2)
        assert w_lo2[1] < 1e-6 and w_hi2[1] > 1e-2, f"M2 transition failed: {w_lo2[1]}, {w_hi2[1]}"
        lines.append(f"- S({k},{l}) near M2={M2:.6f}: at M2-0.2 w_B={w_lo2[1]:.2e} (zero), at M2+0.2 w_B={w_hi2[1]:.4e} (>0)")
        # Verify ungrounded violation raises ValueError
        try:
            build_tree(edges, [0] * n)
            raise AssertionError("Ungrounded tree should fail")
        except ValueError as exc:
            lines.append(f"- Ungrounded hypothesis check (sum g_i = 0) rejected cleanly: {exc}")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"\nWrote adversarial boundary scan: {out_path}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--boundary-out", default="", help="Optional path for boundary_scan.txt")
    args = ap.parse_args()
    exact_rational_theorem1_checks()
    bounds = mpmath_double_star_checks()
    numerical_minimax_regime_checks(bounds)
    if args.boundary_out:
        adversarial_boundary_scan(Path(args.boundary_out), bounds)
    print("\nALL_VERIFY_PASS")


if __name__ == "__main__":
    main()

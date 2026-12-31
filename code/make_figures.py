#!/usr/bin/env python3
"""Generate publication-grade figures for grounded-tree-green-minimax-double-star-cascade.
Pure NumPy + mpmath + Matplotlib (NO scipy).
"""
from __future__ import annotations

from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import mpmath as mp

mp.mp.dps = 40

ROOT = Path(__file__).resolve().parents[1]
FIG_DIR = ROOT / "figures"

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.9,
    "savefig.dpi": 240,
})


def solve_x_from_r(k: int, r: mp.mpf):
    S = r / (1 - r ** 2)
    A = mp.mpf(k)
    B = (k + 1) * (1 + S)
    C0 = S * (k + 1)
    x = (B - mp.sqrt(B ** 2 - 4 * A * C0)) / (2 * A)
    q = x / (k + 1 - k * x)
    return x, q, S


def find_r2(k: int, l: int) -> mp.mpf:
    def wB_fn(rr):
        x, _, _ = solve_x_from_r(k, rr)
        return 1 / x + l * rr - l - 1
    return mp.findroot(wB_fn, (mp.mpf(1) / k + mp.mpf("1e-6"), mp.mpf(1) / l - mp.mpf("1e-6")))


def build_double_star_LD(k: int, l: int) -> np.ndarray:
    n = 2 + k + l
    L_D = np.zeros((n, n), dtype=float)
    L_D[0, 0] = float(k + 1)
    L_D[1, 1] = float(l + 1)
    L_D[0, 1] = L_D[1, 0] = -1.0
    for i in range(k):
        u = 2 + i
        L_D[u, u] = 2.0
        L_D[0, u] = L_D[u, 0] = -1.0
    for j in range(l):
        v = 2 + k + j
        L_D[v, v] = 2.0
        L_D[1, v] = L_D[v, 1] = -1.0
    return L_D


def project_simplex(v: np.ndarray, total: float) -> np.ndarray:
    if total <= 0.0:
        return np.zeros_like(v)
    u = np.sort(v)[::-1]
    cssv = np.cumsum(u) - total
    ind = np.arange(1, len(v) + 1)
    cond = u - cssv / ind > 0
    rho = ind[cond][-1]
    theta = cssv[cond][-1] / float(rho)
    return np.maximum(v - theta, 0.0)


def solve_minimax_numeric(L_D: np.ndarray, M: float):
    n = L_D.shape[0]
    if M == 0.0:
        G = np.linalg.inv(L_D)
        return float(np.max(np.diag(G))), np.zeros(n), np.diag(G)
    w = np.full(n, M / n)
    best_S = float("inf")
    best_w = w.copy()
    for beta, n_iter, lr0 in [(25.0, 350, 0.4), (200.0, 500, 0.25), (1500.0, 600, 0.12), (8000.0, 600, 0.04)]:
        for t in range(1, n_iter + 1):
            G = np.linalg.inv(L_D + np.diag(w))
            d = np.diag(G)
            S_cur = float(np.max(d))
            if S_cur < best_S:
                best_S = S_cur
                best_w = w.copy()
            z = np.exp(beta * (d - S_cur))
            lam = z / np.sum(z)
            grad = -(G ** 2) @ lam
            lr = lr0 / np.sqrt(1.0 + 0.02 * t)
            w = project_simplex(w - lr * grad * max(1.0, M), M)
    G = np.linalg.inv(L_D + np.diag(best_w))
    return float(np.max(np.diag(G))), best_w, np.diag(G)


def curve_double_star(k: int, l: int, M_max: float = 30.0):
    r2 = find_r2(k, l)
    x2, _, S2 = solve_x_from_r(k, r2)
    M2 = float(k * (1 / x2 - 2) + l * (1 / r2 - 2))
    r1 = mp.mpf(1) / k
    M1 = float(mp.mpf(k) + mp.mpf(l) / k - l - 1 + (k + l) * (k - 2))
    L_D = build_double_star_LD(k, l)

    Ms, Ss, wHs, wBs = [], [], [], []
    # Lower regime [0, M2)
    for M in np.linspace(0.0, M2 * 0.96, 12):
        S_val, w_val, _ = solve_minimax_numeric(L_D, float(M))
        Ms.append(float(M))
        Ss.append(S_val)
        wHs.append(max(0.0, float(w_val[0])))
        wBs.append(max(0.0, float(w_val[1])))

    # Intermediate regime [M2, M1] (reverse r from r2 down to 1/k)
    for rr in np.linspace(float(r2), float(r1), 35):
        r = mp.mpf(str(rr))
        x, _, S = solve_x_from_r(k, r)
        wB = max(0.0, float(1 / x + l * r - l - 1))
        M_val = float(k * (1 / x - 2) + l * (1 / r - 2) + wB)
        Ms.append(M_val)
        Ss.append(float(S))
        wHs.append(0.0)
        wBs.append(wB)

    # Upper regime [M1, M_max]
    r_lo = float(r1) * 0.35
    for rr in np.linspace(float(r1), r_lo, 40):
        r = mp.mpf(str(rr))
        S = r / (1 - r ** 2)
        wH = 1 / r - r - (k + 1) * (1 - r)
        wB = 1 / r - r - (l + 1) * (1 - r)
        w_leaf = 1 / r - 2
        M_val = float(wH + wB + (k + l) * w_leaf)
        if M_val > M_max:
            break
        Ms.append(M_val)
        Ss.append(float(S))
        wHs.append(float(wH))
        wBs.append(float(wB))

    return (
        np.array(Ms),
        np.array(Ss),
        np.array(wHs),
        np.array(wBs),
        (M2, float(S2)),
        (M1, float(r1 / (1 - r1 ** 2))),
    )


def make_fig1():
    c43 = curve_double_star(4, 3, M_max=30.0)
    c53 = curve_double_star(5, 3, M_max=30.0)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))

    # Left: S_*(M)
    ax1.plot(c43[0], c43[1], color="#1b4f72", lw=2.0, label=r"$S(4,3;\,d=1,L=2)$")
    ax1.plot(c53[0], c53[1], color="#117a65", lw=2.0, ls="--", label=r"$S(5,3;\,d=1,L=2)$")
    for c, col, lbl in [(c43, "#1b4f72", "4,3"), (c53, "#117a65", "5,3")]:
        M2, S2 = c[4]
        M1, S1 = c[5]
        ax1.scatter([M2], [S2], color="#d35400", s=46, zorder=5, marker="s")
        ax1.scatter([M1], [S1], color=col, s=46, zorder=5, marker="o")
    ax1.scatter([], [], color="#d35400", marker="s", s=42, label=r"Small-hub onset $M_2$")
    ax1.scatter([], [], color="#333333", marker="o", s=42, label=r"Large-hub onset $M_1$")
    ax1.set_xlim(0.0, 30.0)
    ax1.set_ylim(0.12, 0.72)
    ax1.set_xlabel(r"Total potential budget $M$")
    ax1.set_ylabel(r"Minimax Green's diagonal $S_*(M)$")
    ax1.set_title(r"Minimax value $S_*(M)$ across all three regimes")
    ax1.grid(True, alpha=0.25, ls=":")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95)

    # Right: Reverse-degree hub activation weights
    ax2.plot(c43[0], c43[3], color="#d35400", lw=2.0, label=r"$w_B^*$ on $S(4,3)$ ($\deg_{\mathrm{int}}=4$)")
    ax2.plot(c43[0], c43[2], color="#1b4f72", lw=2.0, label=r"$w_H^*$ on $S(4,3)$ ($\deg_{\mathrm{int}}=5$)")
    ax2.plot(c53[0], c53[3], color="#d35400", lw=1.8, ls="--", label=r"$w_B^*$ on $S(5,3)$ ($\deg_{\mathrm{int}}=4$)")
    ax2.plot(c53[0], c53[2], color="#117a65", lw=1.8, ls="--", label=r"$w_H^*$ on $S(5,3)$ ($\deg_{\mathrm{int}}=6$)")
    ax2.axvline(c43[4][0], color="#d35400", ls=":", lw=1.0, alpha=0.6)
    ax2.axvline(c43[5][0], color="#1b4f72", ls=":", lw=1.0, alpha=0.6)
    ax2.set_xlim(0.0, 30.0)
    ax2.set_ylim(-0.15, 3.3)
    ax2.set_xlabel(r"Total potential budget $M$")
    ax2.set_ylabel(r"Optimal hub weight $w_{\mathrm{hub}}^*(M)$")
    ax2.set_title(r"Reverse-degree cascade: $B$ activates before $H$")
    ax2.grid(True, alpha=0.25, ls=":")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95)

    fig.tight_layout()
    for ext in ("png", "pdf"):
        fig.savefig(FIG_DIR / f"fig1_reverse_cascade.{ext}", bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))

    # Left: Theorem 1 vertex weights w_i*(r) on asymmetric 7-vertex tree
    # Vertices: v0(d=3,g=1), v1(d=3,g=0), v2(d=2,g=0), v3(d=1,g=3) [limiting!], v6(d=1,g=2)
    rs = np.linspace(0.18, 0.34, 200)
    specs = [
        (r"$d_i=1,\;g_i=3$ ($r_0=0.250$, limiting)", 1, 3, "#c0392b", "-"),
        (r"$d_i=3,\;g_i=1$ ($r_0\approx 0.293$)", 3, 1, "#1b4f72", "-."),
        (r"$d_i=1,\;g_i=2$ ($r_0\approx 0.333$)", 1, 2, "#7d3c98", "--"),
        (r"$d_i=3,\;g_i=0$ ($r_0=0.500$, off-plot)", 3, 0, "#117a65", ":"),
        (r"$d_i=2,\;g_i=0$ ($r_0=1.000$, double)", 2, 0, "#566573", (0, (3, 1, 1, 1))),
    ]
    rs_ok = np.linspace(0.18, 0.25, 100)
    rs_cont = np.linspace(0.25, 0.34, 100)
    for lbl, d, g, col, ls in specs:
        ws_ok = 1.0 / rs_ok - rs_ok - d * (1.0 - rs_ok) - g
        ws_cont = 1.0 / rs_cont - rs_cont - d * (1.0 - rs_cont) - g
        ax1.plot(rs_ok, ws_ok, color=col, ls=ls, lw=2.0, label=lbl)
        ax1.plot(rs_cont, ws_cont, color=col, ls=ls, lw=1.1, alpha=0.45)
    ax1.axhline(0.0, color="#222222", lw=0.9)
    ax1.axvline(0.25, color="#c0392b", lw=1.1, ls=":")
    ax1.scatter([0.25], [0.0], color="#c0392b", s=45, zorder=5)
    ax1.set_xlim(0.18, 0.34)
    ax1.set_ylim(-1.1, 4.4)
    ax1.set_xlabel(r"Decay parameter $r$ (solid: feasible $r\leq r_0(T)$; faded: continuation)")
    ax1.set_ylabel(r"Optimal vertex potential $w_i^*(r)$")
    ax1.set_title(r"Universal threshold $r_0(T)=\min_i r_0(i)$ on general tree")
    ax1.grid(True, alpha=0.25, ls=":")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95)

    # Right: Positive rooted-tree multipliers b_i(r)
    r_m = np.linspace(0.02, 0.42, 200)
    for d, col, ls in [(1, "#566573", "-"), (2, "#117a65", "--"), (3, "#1b4f72", "-."), (4, "#d35400", ":"), (5, "#8e44ad", (0, (5, 1.5)))]:
        b = (1.0 - (d - 1) * r_m ** 2) / (1.0 + r_m ** 2)
        ax2.plot(r_m, b, color=col, ls=ls, lw=1.9, label=rf"$d_i = {d}$")
    ax2.axhline(0.0, color="#222222", lw=0.9)
    ax2.set_xlim(0.02, 0.42)
    ax2.set_ylim(-0.42, 1.15)
    ax2.set_xlabel(r"Decay parameter $r$")
    ax2.set_ylabel(r"Dual multiplier $b_i(r)$")
    ax2.set_title(r"Positive rooted-tree multipliers $b_i(r) > 0$")
    ax2.grid(True, alpha=0.25, ls=":")
    ax2.legend(loc="lower left", ncol=3, frameon=True, framealpha=0.95)

    fig.tight_layout()
    for ext in ("png", "pdf"):
        fig.savefig(FIG_DIR / f"fig2_universal_tree_and_multipliers.{ext}", bbox_inches="tight")
    plt.close(fig)


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))

    # Left: Diagonal profiles on S(4,3) at M=0 (<M2), M=11 in (M2,M1), M=20 (>M1)
    L_D = build_double_star_LD(4, 3)
    classes = ["Left leaf\n($u_a$)", "Large hub\n($H$)", "Small hub\n($B$)", "Right leaf\n($v_b$)"]
    idx_rep = [2, 0, 1, 6]
    x_pos = np.arange(len(classes))
    width = 0.25
    configs = [
        (0.0, r"$M = 0 < M_2$", "#c0392b", -width),
        (11.0, r"$M = 11 \in (M_2, M_1)$", "#d35400", 0.0),
        (20.0, r"$M = 20 > M_1$", "#1b4f72", width),
    ]
    for M_val, lbl, col, offset in configs:
        _, _, diag = solve_minimax_numeric(L_D, M_val)
        vals = [diag[idx] for idx in idx_rep]
        ax1.bar(x_pos + offset, vals, width=width, color=col, alpha=0.88, label=lbl, edgecolor="none")
    ax1.set_xticks(x_pos)
    ax1.set_xticklabels(classes)
    ax1.set_ylim(0.0, 0.88)
    ax1.set_ylabel(r"Green's diagonal $G^*(w)_{vv}$")
    ax1.set_title(r"Diagonal equalization vs. slack hub $H$ on $S(4,3)$")
    ax1.grid(True, axis="y", alpha=0.25, ls=":")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95)

    # Right: Hub slack ratios across intermediate regime [1/k, r2]
    styles = [(4, 3, "#1b4f72", "-"), (5, 3, "#117a65", "--"), (6, 3, "#d35400", "-.")]
    for k, l, col, ls in styles:
        r2 = find_r2(k, l)
        ts = np.linspace(0.0, 1.0, 60)
        rs = [mp.mpf(1) / k + mp.mpf(str(t)) * (r2 - mp.mpf(1) / k) for t in ts]
        g_ratio = []
        d_ratio = []
        for r in rs:
            x, q, _ = solve_x_from_r(k, r)
            g_ratio.append(float(1 / (x * (k + 1 - k * x))))
            d_ratio.append(float((1 + k * q) ** 2 / ((k + 1) * (1 + k * q ** 2))))
        ax2.plot(ts, g_ratio, color=col, ls=ls, lw=2.0, label=rf"$G_{{HH}}/S$, $S({k},{l})$")
        ax2.plot(ts, d_ratio, color=col, ls=":", lw=1.6, label=rf"Dual, $S({k},{l})$")
    ax2.axhline(1.0, color="#222222", lw=0.9, ls="--")
    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(0.15, 1.58)
    ax2.set_xlabel(r"Normalized position $(r - 1/k)/(r_2 - 1/k) \in [0, 1]$")
    ax2.set_ylabel(r"Normalized ratio relative to $S$")
    ax2.set_title(r"Hub slackness $G_{HH}/S \leq 1$ and dual column ratio $< 1$")
    ax2.grid(True, alpha=0.25, ls=":")
    ax2.legend(loc="upper right", ncol=1, fontsize=7.6, frameon=True, framealpha=0.95)

    fig.tight_layout()
    for ext in ("png", "pdf"):
        fig.savefig(FIG_DIR / f"fig3_slack_hub_and_diagonals.{ext}", bbox_inches="tight")
    plt.close(fig)


def main():
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures (PNG + PDF) in", FIG_DIR)


if __name__ == "__main__":
    main()

---
title: "Why the smaller hub moves first: minimax Green's diagonals on trees and double-stars"
description: "A plain-language introduction to the paper: on any finite grounded tree, an exact exponential law governs peak voltage minimization above threshold, and when two unequal hubs meet directly, the smaller hub receives protection strictly before the larger one."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "Why the smaller hub moves first"
---

**Abstract.** Suppose we have a tree-shaped network of unit resistors where certain outer vertices are wired to ground, and we can attach extra grounding resistors $w_v \ge 0$ at each interior vertex $v$ subject to a total conductance budget $\sum_v w_v = M$. When we inject one ampere of current at any node $v$, the resulting self-voltage is the diagonal entry $G(w)_{vv}$ of the network's Green's matrix, and we seek to minimize the worst self-voltage across the tree. On **every** finite grounded tree, once the budget crosses an exact threshold $M_0(T)$, a single universal exponential formula equalizes all self-voltages. Even more surprisingly, when two unequal hubs $H$ (large) and $B$ (small) sit side by side on a double-star network, intuition suggests protecting the busier hub $H$ first. In truth, the optimal design activates the smaller hub $B$ strictly before the larger hub $H$, leaving $H$ completely unfunded across an entire intermediate budget window.

**Keywords.** resistor networks; discrete Green's function; tree Laplacians; double-star graphs; minimax optimization.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822634](https://doi.org/10.5281/zenodo.25822634). Preprint. This text is licensed under CC BY 4.0.*

# Equalizing peak voltages on any tree {#sec.tree}

Consider any finite connected network of unit resistors shaped like a tree, with $n$ interior vertices and one or more grounded outer leaves tied to zero voltage [CY00]. At interior vertex $i$, let $d_i$ count its interior neighbors and $g_i$ count its grounded leaves. Adding a shunt conductance $w_i \ge 0$ to ground at each vertex $i$ reduces the peak self-voltage $G(w)_{vv}$ produced by a unit current injected at $v$, and we minimize $\max_v G(w)_{vv}$ subject to $\sum_v w_v = M$ [GBS08].

Above a sharp threshold $M_0(T)$, one clean formula solves the problem on **every** finite grounded tree. Pick a decay factor $r \in (0, 1)$ and set
$$w_i^*(r) = \frac{1}{r} - r - d_i(1 - r) - g_i.$$
Because of a tree distance-matrix identity due to Bapat, Lal, and Pati [BLP06], these shunt weights turn the Green's matrix into a pure exponential kernel, $G_{ij} = \frac{r}{1 - r^2}\, r^{\mathrm{dist}(i,j)}$, so every interior node experiences the exact same self-voltage $r/(1 - r^2)$. The formula remains nonnegative for all $r \le r_0(T) = \min_i r_0(i)$, where the first vertex to hit zero weight (whether a high-degree hub or a heavily grounded tip) sets the tree's universal threshold $M_0(T)$.

![Optimal vertex weights on a seven-vertex asymmetric tree (left, full-opacity on feasible $r \le r_0(T) = 0.25$ and faded beyond) and positive dual multipliers across interior degrees (right).](../figures/fig2_universal_tree_and_multipliers.png){width=96%}

<!-- audio-description
Figure 1 shows two panels. Left: vertex shunt curves w_i^*(r) on an asymmetric tree, full-opacity for r <= 0.25 and faded on the infeasible continuation r > 0.25; three curves cross zero in [0.18, 0.34], led by (1,3) at r_0(T) = 0.250 and (3,1) at 1 - sqrt(2)/2 ≈ 0.293. Right: dual multipliers b_i(r) for interior degrees 1 through 5 staying positive across the range.
-->

Here the heavily grounded tip `(1,3)` crosses zero at $r = 0.250$ before the higher-degree hub `(3,1)` at $r \approx 0.293$, showing how boundary grounding can govern $M_0(T)$.

# Why a double-star activates the smaller hub first {#sec.doublestar}

Now join two hubs directly by an edge: a large hub $H$ with $k$ grounded two-step arms (total interior degree $k + 1$) and a smaller hub $B$ with $l$ grounded two-step arms (total interior degree $l + 1$), where $k > l \ge 3$.

| Double star | $k$ | $l$ | Small-hub onset $M_2$ | Large-hub onset $M_1$ | $S_*(M_2)$ | $S_*(M_1)$ |
|:---|:---:|:---:|---:|---:|---:|---:|
| $S(4, 3; 1, 2)$ | 4 | 3 | $7.337163$ | $14.750000$ | $0.363164$ | $0.266667$ |
| $S(5, 3; 1, 2)$ | 5 | 3 | $8.606062$ | $25.600000$ | $0.355549$ | $0.208333$ |
| $S(6, 3; 1, 2)$ | 6 | 3 | $9.834667$ | $38.500000$ | $0.350237$ | $0.171429$ |
| $S(6, 4; 1, 2)$ | 6 | 4 | $20.458485$ | $41.666667$ | $0.260487$ | $0.171429$ |
| $S(4, 4; 1, 2)^*$ | 4 | 4 | $16.000000$ | $16.000000$ | $0.266667$ | $0.266667$ |

: Activation thresholds $M_2 < M_1$ and minimax peak voltages across double-stars (rounded to six decimal places; $^*$ equal-hub control activates simultaneously).

Why does the smaller hub $B$ turn on at a strictly smaller budget $M_2 < M_1$ while $H$ stays at zero weight? Because $H$ has more parallel escape routes ($k + 1$ neighbors instead of $l + 1$), its unperturbed peak voltage is naturally lower than $B$'s and lower than the outer leaves'. As budget increases from zero, funding goes strictly into the leaves until $M_2$. At $M_2$ the small hub $B$ reaches the peak; its weight becomes positive above $M_2$. The large hub $H$ stays strictly below the peak on $[M_2, M_1)$, reaches it at $M_1$, and receives positive weight only above $M_1$.

![Minimax peak voltage $S_*(M)$ (left) and optimal hub weights $w_B^*$ and $w_H^*$ (right) on $S(4, 3)$ and $S(5, 3)$, showing $B$ activating at $M_2$ strictly before $H$ at $M_1$.](../figures/fig1_reverse_cascade.png){width=96%}

<!-- audio-description
Figure 2 has two panels. Left: S_*(M) decreases across all three regimes for S(4,3) and S(5,3), marking M_2 and M_1. Right: the small-hub weight w_B* stays zero on [0, M_2] and rises strictly above M_2 while w_H* remains zero on [0, M_1] and rises strictly above M_1.
-->

On $S(5, 3)$, keeping the large hub unfunded delays its activation budget nearly three-fold past the small hub ($M_1 = 25.60$ versus $M_2 \approx 8.61$).

# Scope {#sec.scope}

The universal upper-regime theorem applies to every finite connected unit-edge tree with at least one grounded leaf. The intermediate branch and reverse-degree cascade theorem covers adjacent double-stars $S(k, l; d = 1, L = 2)$ with $k > l \ge 3$; separated hubs ($d \ge 2$), unequal arm lengths in the intermediate regime, and explicit profiles below $M_2$ beyond $w_H^* = w_B^* = 0$ lie outside the scope of this work.

# Concluding remarks {#sec.concluding}

Once a tree network has enough budget, one universal exponential Green's kernel equalizes every interior node. Before that universal regime begins on an unequal double-star, the more connected hub enjoys an intrinsic parallel-path buffer that keeps it unfunded while the smaller hub activates first.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to R. B. Bapat, A. K. Lal, and S. Pati, whose exponential distance matrix inverse identity and distance-layer column-sum proof in *A $q$-analogue of the distance matrix of a tree*, *Linear Algebra and its Applications*, led us to the universal tree factorization on which the paper is built.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google) and ChatGPT (OpenAI) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

*Upper-Regime Minimax Green's Diagonals on Grounded Trees and Reverse-Degree Activation on Adjacent Double-Stars*, Michaël Perreault. Research paper, version 1.0, 2026-12-30 (in the same archive as this text). It contains the exact statements, full proofs, Lean 4 formalization, and C99 and Python verification scripts.

# References {#sec.refs .unnumbered}

- **[BLP06]** R. B. Bapat, A. K. Lal, S. Pati, *A $q$-analogue of the distance matrix of a tree*, Linear Algebra Appl. **416** (2006), no. 2-3, 799-814, doi:10.1016/j.laa.2005.12.023.
- **[CY00]** F. Chung, S.-T. Yau, *Discrete Green's functions*, J. Combin. Theory Ser. A **91** (2000), no. 1-2, 191-214, doi:10.1006/jcta.2000.3094.
- **[GBS08]** A. Ghosh, S. Boyd, A. Saberi, *Minimizing effective resistance of a graph*, SIAM Rev. **50** (2008), no. 1, 37-66, doi:10.1137/050645452.

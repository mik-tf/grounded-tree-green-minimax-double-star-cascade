---
title: "Upper-Regime Minimax Green's Diagonals on Grounded Trees and Reverse-Degree Activation on Adjacent Double-Stars"
description: "For any finite connected grounded tree, we solve the upper-regime Green's diagonal minimax problem in closed form via positive tree multipliers. On adjacent unequal double-stars S(k,l; d=1, L=2), we solve the full intermediate regime with slack large hub H and prove a reverse-degree cascade where the smaller hub activates strictly before the larger hub."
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
header_title: "Tree Green's minimax and double-star cascade"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Let $T$ be any finite connected unit-edge tree with interior vertex set $V_{\mathrm{int}}$, interior degrees $d_i$, and grounded leaf counts $g_i \ge 0$ ($\sum_{i \in V_{\mathrm{int}}} g_i \ge 1$). For a nonnegative vertex potential $w : V_{\mathrm{int}} \to [0, \infty)$ of budget $\sum_v w_v = M$, the grounded Laplacian $L_D + \mathrm{diag}(w)$ has Green's matrix $G(w) = (L_D + \mathrm{diag}(w))^{-1}$, and we study the minimax diagonal $S_*(M) := \min_{w \ge 0, \sum w_v = M} \max_{v \in V_{\mathrm{int}}} G(w)_{vv}$. Defining the exact local threshold $r_0(i)$ across all four degree-grounding regimes ($d_i = 0$; $d_i = 1$; $g_i = 0, d_i \ge 2$; and $d_i \ge 2, g_i \ge 1$) and setting $r_0(T) := \min_{i \in V_{\mathrm{int}}} r_0(i) < 1$, we prove that for every $r \in (0, r_0(T)]$ the unique global minimizer at budget $M(r)$ is $w_i^*(r) = 1/r - r - d_i(1 - r) - g_i \ge 0$, yielding the exponential kernel $G(w^*(r))_{ij} = \frac{r}{1-r^2} r^{\mathrm{dist}(i, j)}$ and $S_*(M(r)) = r/(1 - r^2)$, globally certified by positive tree multipliers $b_i(r) = \frac{1 - (d_i - 1)r^2}{1 + r^2} > 0$. On adjacent unequal double-stars $S(k, l; d = 1, L = 2)$ ($k > l \ge 3$), we solve the complete intermediate regime $1/k \le r \le r_2 < 1/l$ where the large hub $H$ remains unfunded ($w_H^* = 0$) and slack ($G_{HH}^* < S$ for $r > 1/k$) while all other diagonals equalize at $S = r/(1 - r^2)$, proving a reverse-degree activation cascade $M_2 < M_1$ in which the smaller-degree hub $B$ activates strictly before $H$.

**Keywords.** discrete Green's function, grounded Laplacian, minimax optimization, tree distance matrix, double-star graph, M-matrices.

**MSC 2020.** 05C50 (primary); 05C05, 15B48, 31C20, 90C47 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822634](https://doi.org/10.5281/zenodo.25822634). Preprint. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## Grounded trees and minimax Green's diagonals {#sec.problem}

Let $T = (V_{\mathrm{int}} \sqcup V_{\partial}, E)$ be a finite connected unit-edge tree partitioned into a nonempty connected interior subtree $T_{\mathrm{int}}$ on vertex set $V_{\mathrm{int}}$ ($n := |V_{\mathrm{int}}| \ge 1$) and a nonempty set $V_{\partial}$ of grounded boundary leaves carrying a homogeneous Dirichlet boundary condition $u = 0$. For each $i \in V_{\mathrm{int}}$, let $d_i := \deg_{T_{\mathrm{int}}}(i)$ denote its number of interior neighbors and let $g_i \ge 0$ denote the number of grounded boundary leaves in $V_{\partial}$ adjacent to $i$; we assume throughout that $\sum_{i \in V_{\mathrm{int}}} g_i \ge 1$. On $V_{\mathrm{int}}$, the grounded combinatorial Laplacian $L_D$ acts by
$$(L_D u)_i = (d_i + g_i) u_i - \sum_{m \sim_{\mathrm{int}} i} u_m, \qquad i \in V_{\mathrm{int}}, \tag{1}$$
where $m \sim_{\mathrm{int}} i$ ranges over the $d_i$ interior neighbors of $i$ in $T_{\mathrm{int}}$. Given any nonnegative vertex potential $w : V_{\mathrm{int}} \to [0, \infty)$ with total budget $\sum_{v \in V_{\mathrm{int}}} w_v = M$, the perturbed operator $A(w) := L_D + \mathrm{diag}(w)$ is symmetric positive definite with entrywise-positive inverse $G(w) := A(w)^{-1}$ (Lemma \ref{lem:spd}). We study the minimax diagonal problem
$$S_*(M) := \min_{\substack{w : V_{\mathrm{int}} \to [0, \infty) \\ \sum_{v \in V_{\mathrm{int}}} w_v = M}} \max_{v \in V_{\mathrm{int}}} G(w)_{vv}. \tag{2}$$

At large budgets $M$, intuition suggests that equalizing all diagonals $G(w)_{vv}$ forces a uniform exponential decay along tree paths. The first main theorem proves that this exponential mechanism is universal across **all** finite connected grounded trees $T$, with an exact local threshold $r_0(i)$ governing when the first potential $w_i^*(r)$ hits zero. At intermediate and small budgets, however, branching creates an unexpected multi-hub hierarchy: on an adjacent unequal double-star $S(k, l; d = 1, L = 2)$ with $k > l \ge 3$ (a large hub $H$ of interior degree $k + 1$ joined directly to a smaller hub $B$ of interior degree $l + 1$, each carrying $k$ or $l$ grounded length-2 arms), one might expect the highest-degree vertex $H$ to demand reinforcement first. In reality, the smaller-degree hub $B$ activates strictly **before** the larger-degree hub $H$ ($M_2 < M_1$), while $H$ stays unfunded ($w_H^* = 0$) on $[0, M_1]$ and strictly slack ($G_{HH}^* < S_*(M)$) on $[M_2, M_1)$, reaching $G_{HH}^* = S_*(M_1)$ at $M_1$.

## Main theorems {#sec.results}

For each interior vertex $i \in V_{\mathrm{int}}$, define the local decay threshold $r_0(i)$ across the four mutually exclusive degree-grounding cases by
$$r_0(i) := \begin{cases}
\dfrac{\sqrt{g_i^2 + 4} - g_i}{2}, & d_i = 0 \text{ (singleton interior, } g_i \ge 1\text{)}, \\[6pt]
\dfrac{1}{1 + g_i}, & d_i = 1, \; g_i \ge 0, \\[6pt]
\dfrac{1}{d_i - 1}, & d_i \ge 2, \; g_i = 0, \\[6pt]
\dfrac{d_i + g_i - \sqrt{(d_i + g_i)^2 - 4(d_i - 1)}}{2(d_i - 1)}, & d_i \ge 2, \; g_i \ge 1,
\end{cases} \tag{3}$$
where in the fourth case $r_0(i)$ is the smaller root of $(1 - r)(1 - (d_i - 1)r) - g_i r = 0$. Set
$$r_0(T) := \min_{i \in V_{\mathrm{int}}} r_0(i) < 1, \qquad M_0(T) := M(r_0(T)), \tag{4}$$
where for $r \in (0, r_0(T)]$ we define the vertex potential and total budget
$$\begin{aligned}
w_i^*(r) &:= \frac{1}{r} - r - d_i(1 - r) - g_i, \\
M(r) &:= \sum_{i \in V_{\mathrm{int}}} w_i^*(r) = \frac{n}{r} + (n - 2)r - 2(n - 1) - \sum_{i \in V_{\mathrm{int}}} g_i.
\end{aligned} \tag{5}$$

```{=latex}
\begin{theorem}[Universal grounded tree upper regime]\label{thm:universal}
```

Let $T$ be any finite connected unit-edge tree with interior vertex set $V_{\mathrm{int}}$ ($n = |V_{\mathrm{int}}| \ge 1$), interior degrees $d_i$, and grounded leaf counts $g_i \ge 0$ satisfying $\sum_{i \in V_{\mathrm{int}}} g_i \ge 1$. Then $r_0(T) < 1$, and $M : (0, r_0(T)] \to [M_0(T), \infty)$ in (5) is a strictly decreasing smooth bijection with $M(r_0(T)) = M_0(T)$. For every $r \in (0, r_0(T)]$, the potential $w^*(r)$ in (5) satisfies $w_i^*(r) \ge 0$ for all $i \in V_{\mathrm{int}}$ and is the unique global minimizer of (2) at budget $M = M(r)$. Its Green's matrix is the uniform-exponential kernel
$$G(w^*(r))_{ij} = \frac{r}{1 - r^2}\, r^{\mathrm{dist}(i, j)} \qquad \text{for all } i, j \in V_{\mathrm{int}}, \tag{6}$$
where $\mathrm{dist}(i, j)$ is the graph distance in $T_{\mathrm{int}}$, and the exact minimax value is $S_*(M(r)) = \frac{r}{1 - r^2}$. Optimality and uniqueness are certified globally by the strictly positive dual multipliers
$$b_i(r) := \frac{1 - (d_i - 1) r^2}{1 + r^2} > 0, \qquad \sum_{i \in V_{\mathrm{int}}} b_i(r) r^{2\,\mathrm{dist}(i, j)} = 1 \quad \text{for all } j \in V_{\mathrm{int}}, \tag{7}$$
together with the positive-remainder identity $H = G - G D G + G D H D G$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.universal
label: PROVED
-->

Notice that $r_0(T)$ can be pinned either by a high-degree hub ($d_i \ge 3$) or by a heavily grounded leaf or branch vertex ($g_i \ge 2$), even when every hub still carries strictly positive weight.

Next, specialize to the adjacent unequal double-star $S(k, l; d = 1, L = 2)$ with $k > l \ge 3$: two adjacent hubs $H$ (large, $\deg_{\mathrm{int}}(H) = k + 1$, $g_H = 0$) and $B$ (small, $\deg_{\mathrm{int}}(B) = l + 1$, $g_B = 0$), where $H$ carries $k$ interior leaves $u_1, \dots, u_k$ ($d = 1, g = 1$) and $B$ carries $l$ interior leaves $v_1, \dots, v_l$ ($d = 1, g = 1$). Here Theorem \ref{thm:universal} gives $r_0(T) = 1/k$ and $M_1 := M(1/k) = k + \frac{l}{k} - l - 1 + (k + l)(k - 2)$. For $r \in [1/k, 1/l]$ (allowing $w_B^*$ to take negative values on $(r_2, 1/l]$ outside the feasible intermediate branch), set $S := \frac{r}{1 - r^2}$ and let $x = x(r) \in (0, 1)$ be the unique solution of
$$q := \frac{x}{k + 1 - k x}, \qquad \frac{x}{1 - q} = S \quad \Longleftrightarrow \quad k x^2 - (k + 1)(1 + S) x + (k + 1) S = 0. \tag{8}$$
Define the intermediate potential profile $w^*(r)$ by
$$w_H^* = 0, \qquad w_B^* = \frac{1}{x} + l r - l - 1, \qquad w_{\mathrm{left}}^* = \frac{1}{x} - 2, \qquad w_{\mathrm{right}}^* = \frac{1}{r} - 2, \tag{9}$$
with total budget $M(r) := k w_{\mathrm{left}}^* + l w_{\mathrm{right}}^* + w_B^*$.

```{=latex}
\begin{theorem}[Adjacent double-star intermediate regime and reverse-degree cascade]\label{thm:doublestar}
```

Let $k > l \ge 3$ on $S(k, l; d = 1, L = 2)$. Then:
1. *(Intermediate breakpoint and monotonicity.)* The function $w_B^*(r)$ in (9) is strictly decreasing on $[1/k, 1/l]$ with $w_B^*(1/k) > 0$ and $w_B^*(1/l) < 0$, hence admits a unique zero $r_2 \in (1/k, 1/l)$. On $[1/k, r_2]$, $M(r)$ strictly decreases from $M_1 = M(1/k)$ down to $M_2 := M(r_2) < M_1$.
2. *(Exact intermediate minimax and global dual certificate.)* For every $r \in [1/k, r_2]$, we have $x \ge r$ (strict for $r > 1/k$), $w_{\mathrm{left}}^* > 0$, $w_{\mathrm{right}}^* > 0$, and $w_B^* \ge 0$ (strict for $r < r_2$). The potential $w^*(r)$ in (9) is the unique global minimizer of (2) at budget $M = M(r)$, achieving $S_*(M(r)) = S = \frac{r}{1 - r^2}$, $G^*(w^*(r))_{vv} = S$ for all $v \neq H$, and
$$\frac{G^*(w^*(r))_{HH}}{S} = \frac{1}{x(k + 1 - k x)} \le 1, \tag{10}$$
strictly $< 1$ on $[M_2, M_1)$ and equal to $1$ at $M_1$.
Global optimality and strict uniqueness on the closed interval $[M_2, M_1]$ are certified by the nonnegative dual weights
$$b_H = 0, \qquad b_{\mathrm{left}} = C := \frac{1}{1 + k q^2}, \qquad b_B = C - \frac{l r^2}{1 + r^2} > 0, \qquad b_{\mathrm{right}} = \frac{1}{1 + r^2} > 0, \tag{11}$$
which satisfy $\sum_i b_i (G^*_{ij})^2 = S^2$ for every $j \neq H$ and strict dual slackness $\sum_i b_i (G^*_{iH})^2 = \frac{(1 + k q)^2}{(k + 1)(1 + k q^2)} S^2 < S^2$ at $H$ throughout $[M_2, M_1]$ (including $M_1$).
3. *(Reverse-degree hub activation cascade.)* Every minimizer satisfies $w_B^* = 0$ for all $M \in [0, M_2]$ (with $w_B^* > 0$ for all $M > M_2$) and $w_H^* = 0$ for all $M \in [0, M_1]$ (with $w_H^* > 0$ for all $M > M_1$). Because $M_2 < M_1$, the smaller-degree hub $B$ activates strictly before the larger-degree hub $H$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.doublestar
label: PROVED
-->

Figure \ref{fig:cascade} illustrates all three budget regimes and the reverse-degree hub activation order on $S(4, 3; d = 1, L = 2)$ and $S(5, 3; d = 1, L = 2)$, comparing the exact analytic curves on $[M_2, \infty)$ with pure-NumPy minimax solutions on $[0, M_2)$.

![Minimax Green's diagonal $S_*(M)$ (left) and optimal hub weights $w_B^*(M)$ and $w_H^*(M)$ (right) for $S(4, 3; d = 1, L = 2)$ and $S(5, 3; d = 1, L = 2)$, showing the reverse-degree activation order $M_2 < M_1$.](figures/fig1_reverse_cascade.png){#fig:cascade width=88%}

<!-- audio-description
Figure 1 has two panels across budget M from 0 to 30 for S(4,3) and S(5,3). Left: S_*(M) decreases across all three regimes with square markers at small-hub onset M_2 and circle markers at large-hub onset M_1. Right: the small-hub weight w_B* stays zero on [0, M_2] and becomes strictly positive for M > M_2 (M_2 = 7.34 for S(4,3) and 8.61 for S(5,3)), while w_H* remains zero on [0, M_1] and turns strictly positive for M > M_1 (M_1 = 14.75 and 25.60 respectively).
-->

Notice that enlarging the larger hub from $k = 4$ to $k = 5$ (at fixed $l = 3$) increases $M_1$ sharply from $14.75$ to $25.60$ while nudging $M_2$ only from $7.337$ to $8.606$, widening the intermediate plateau $(M_2, M_1]$ in which only $B$ and the outer leaves carry positive grounding weights.

## Relation to earlier work {#sec.related}

Explicit discrete Green's functions on path networks with one or two boundary endpoints (and the associated path recurrence $2(1 + \alpha) = r + 1/r$) were obtained by Chung and Yau [CY00, Section 6 and Theorem 7]. For finite trees, Bapat, Lal, and Pati [BLP06] proved both the exact exponential distance matrix inverse identity $L_K(t) K(t) = (1 - t^2) I$ (Proposition 3.3 and Lemma 3.8, for $F = K(q)$ as distinct from the $q$-distance matrix) and, inside Step 1 of their Theorem 5.1 proof, the column-sum identity $(e - q z)^T K(q)_{\cdot, j} = 1 + q$ ($z = d - e$); dividing by $1 + q$ at $q = r^2$ yields our multiplier row sum (7). Bapat's monograph [Bap14] treats tree Laplacian minors and resistance matrices, and Bouafia [Bou26, Proposition 5, Corollary 2, and Proposition 10] independently derived the same weighting $\frac{1 - (d_i - 1)t}{1 + t}$ and branch-exclusion threshold $(d_i - 1) t \ge 1$ in the theory of tree magnitude, where probability weights vary over a fixed exponential similarity kernel $t^{\mathrm{dist}}$. By contrast, in our grounded-Laplacian problem changing the vertex potential $w$ alters the inverse kernel $G(w) = (L_D + \mathrm{diag}(w))^{-1}$ itself; our contribution in Theorem \ref{thm:universal} is pairing [BLP06]'s factorization with positivity $b_i(r) > 0$ and the grounded feasibility threshold $w_i^*(r) \ge 0$ up to $r_0(T)$ to certify global minimax optimality and uniqueness.

Inverse $M$-matrices on trees and Hadamard-function equilibrium properties are developed by Dellacherie, Martinez, and San Martin [DMS06, Theorem 2.1 and Section 3] and [DMS14]; in particular, [DMS06] gives an abstract equilibrium existence route for $(G^{\circ 2}) b \propto \mathbf{1}$ via Hadamard $M$-matrix convexity, without providing explicit rooted weights, feasibility cutoffs, or slack-hub constructions. On the optimization side, Ghosh, Boyd, and Saberi [GBS08, Eq. (6), Section 4.2, and Section 8] formulated convex semidefinite programs for minimizing total effective resistance and explicitly noted that maximum pairwise resistance and arbitrary convex increasing resistance objectives fit their framework (which encompasses (2) upon contracting grounded boundary leaves into a single ground node, without closed-form tree solutions). Related convex criteria appear in Boyd, Diaconis, and Xiao [BDX04, Sections 4.2 and 5.1] (Markov mixing spectral gaps), Rosa and Harman [RH25] (information functions on edge-weighted Laplacians), and Wang [Wan26] (principal minors and subset resistance maximization). None of these works derives the universal grounded-tree cutoff $r_0(T)$ or solves the adjacent unequal double-star intermediate branch and reverse-degree hub activation cascade.

# Universal grounded tree upper regime {#sec.universal}

## Tree distance-matrix factorization and positive multipliers {#sec.treeid}

We begin with positivity of $A(w) = L_D + \mathrm{diag}(w)$ and the universal tree distance identity.

```{=latex}
\begin{lemma}[SPD and entrywise positivity]\label{lem:spd}
```

For any finite connected unit-edge tree $T$ with $\sum_{i \in V_{\mathrm{int}}} g_i \ge 1$ and any $w : V_{\mathrm{int}} \to [0, \infty)$, the matrix $A(w) = L_D + \mathrm{diag}(w)$ is symmetric positive definite and its inverse $G(w) = A(w)^{-1}$ satisfies $G(w)_{uv} > 0$ for all $u, v \in V_{\mathrm{int}}$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.spd
label: PROVED
-->

*Proof of Lemma \ref{lem:spd}.* For any $u \in \mathbb{R}^{V_{\mathrm{int}}}$, summation by parts gives $u^T A(w) u = \sum_{\{i, m\} \in E_{\mathrm{int}}} (u_i - u_m)^2 + \sum_{i \in V_{\mathrm{int}}} (g_i + w_i) u_i^2 \ge 0$. If $u^T A(w) u = 0$, connectedness of $T_{\mathrm{int}}$ forces $u$ to be constant, and $\sum_{i \in V_{\mathrm{int}}} g_i \ge 1$ forces that constant to be zero. Thus $A(w)$ is symmetric positive definite with nonpositive off-diagonals and nonnegative excess row sums, hence an irreducibly diagonally dominant Stieltjes matrix; by standard $M$-matrix theory ([Bap14], [DMS14]), $G(w) = A(w)^{-1}$ is strictly entrywise positive. $\square$

Next, for any scalar $t \in \mathbb{R}$, define the symmetric matrix $K(t)$ on $V_{\mathrm{int}}$ by $K(t)_{ij} := t^{\mathrm{dist}(i, j)}$ and the matrix $L_K(t)$ by
$$L_K(t)_{ii} := 1 + (d_i - 1) t^2, \qquad L_K(t)_{im} := \begin{cases} -t, & m \sim_{\mathrm{int}} i, \\ 0, & \text{otherwise.} \end{cases} \tag{12}$$

```{=latex}
\begin{lemma}[Tree distance-matrix inverse and multiplier telescoping]\label{lem:treeid}
```

Let $T_{\mathrm{int}}$ be any finite connected tree on $V_{\mathrm{int}}$ ($n \ge 1$). For every $t \in \mathbb{R}$ and $i, j \in V_{\mathrm{int}}$,
$$\bigl(L_K(t) K(t)\bigr)_{ij} = (1 - t^2) \delta_{ij}. \tag{13}$$
Consequently, for every $r \in (0, 1)$, the multipliers $b_i(r) := \frac{1 - (d_i - 1) r^2}{1 + r^2}$ satisfy $\sum_{i \in V_{\mathrm{int}}} b_i(r) r^{2\,\mathrm{dist}(i, j)} = 1$ for every $j \in V_{\mathrm{int}}$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.treeid
label: PROVED
-->

*Proof.* When $i = j$, $K(t)_{ii} = 1$ and $K(t)_{mi} = t$ for all $d_i$ interior neighbors $m \sim_{\mathrm{int}} i$, so $(L_K(t) K(t))_{ii} = 1 + (d_i - 1) t^2 - d_i t^2 = 1 - t^2$. When $i \neq j$, the tree property provides a unique interior neighbor $p \sim_{\mathrm{int}} i$ with $\mathrm{dist}(p, j) = \mathrm{dist}(i, j) - 1$, while every remaining neighbor $m \in N_{\mathrm{int}}(i) \setminus \{p\}$ ($d_i - 1$ of them) has $\mathrm{dist}(m, j) = \mathrm{dist}(i, j) + 1$. Hence
$$\bigl(L_K(t) K(t)\bigr)_{ij} = \bigl(1 + (d_i - 1) t^2\bigr) t^{\mathrm{dist}(i,j)} - t \cdot t^{\mathrm{dist}(i,j) - 1} - (d_i - 1) t \cdot t^{\mathrm{dist}(i,j) + 1} = 0.$$
Now evaluate (13) at $t = r^2$ and sum over $i \in V_{\mathrm{int}}$ for a fixed $j \in V_{\mathrm{int}}$:
$$1 - r^4 = \sum_{i \in V_{\mathrm{int}}} \sum_{m \in V_{\mathrm{int}}} L_K(r^2)_{im} r^{2\,\mathrm{dist}(m, j)} = \sum_{m \in V_{\mathrm{int}}} \Bigl(\sum_{i \in V_{\mathrm{int}}} L_K(r^2)_{im}\Bigr) r^{2\,\mathrm{dist}(m, j)}.$$
Because column $m$ of $L_K(r^2)$ has diagonal $1 + (d_m - 1) r^4$ and $d_m$ off-diagonal entries $-r^2$, its sum is $(1 - r^2)(1 - (d_m - 1)r^2)$. Dividing by $1 - r^4 = (1 - r^2)(1 + r^2) > 0$ gives $\sum_m b_m(r) r^{2\,\mathrm{dist}(m, j)} = 1$. $\square$

## Local thresholds, global remainder certificate, and proof of Theorem 1 {#sec.proof1}

For $r \in (0, 1)$, set $P_i(r) := r w_i^*(r) = (1 - r)\bigl(1 - (d_i - 1) r\bigr) - g_i r$.

```{=latex}
\begin{lemma}[Local threshold ordering and multiplier positivity]\label{lem:thresholds}
```

Assume $\sum_{i \in V_{\mathrm{int}}} g_i \ge 1$. For each $i \in V_{\mathrm{int}}$ with $r_0(i)$ defined in (3), we have $w_i^*(r) \ge 0$ for all $r \in (0, r_0(i)]$, and $r_0(T) = \min_i r_0(i) < 1$. Moreover, for every $r \in (0, r_0(T)]$, every $w_i^*(r)$ is strictly decreasing in $r$ and every multiplier $b_i(r) = \frac{1 - (d_i - 1) r^2}{1 + r^2}$ is strictly positive.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.thresholds
label: PROVED
-->

*Proof.* We verify all four cases in (3). When $d_i = 0$ ($n = 1$, $g_i \ge 1$), $P_i(r) = 1 - g_i r - r^2$ is strictly decreasing on $(0, \infty)$ with $P_i(0) = 1$, $P_i(1) = -g_i < 0$, and unique positive root $r_0(i) = (\sqrt{g_i^2 + 4} - g_i)/2 < 1$. When $d_i = 1$, $P_i(r) = 1 - (1 + g_i)r$ vanishes at $r_0(i) = 1/(1 + g_i)$ (strictly $< 1$ if $g_i \ge 1$). When $d_i \ge 2$ and $g_i = 0$, $P_i(r) = (1 - r)(1 - (d_i - 1)r) \ge 0$ on $(0, 1/(d_i - 1)]$. When $d_i \ge 2$ and $g_i \ge 1$, $P_i(0) = 1 > 0$ while $P_i(\min(1, 1/(d_i - 1))) = -g_i \min(1, 1/(d_i - 1)) < 0$, so the smaller root $r_0(i)$ of the convex quadratic $P_i$ lies strictly in $(0, \min(1, 1/(d_i - 1)))$ and the second root exceeds $1$ because $P_i(1) = -g_i < 0$. Since at least one vertex has $g_i \ge 1$, its $r_0(i) < 1$, whence $r_0(T) < 1$.

For $r \in (0, r_0(T)]$, $\frac{d}{dr} w_i^*(r) = -r^{-2} + d_i - 1 < 0$ holds automatically when $d_i \le 1$, when $d_i = 2$ (as $r < 1$), and when $d_i \ge 3$ (as $r \le 1/(d_i - 1)$ implies $r^2 \le (d_i - 1)^{-2} < (d_i - 1)^{-1}$). The same bound $(d_i - 1) r^2 < 1$ gives $b_i(r) > 0$ in all cases. $\square$

The next lemma gives the unified convex duality and remainder certificate used in both Theorem \ref{thm:universal} and Theorem \ref{thm:doublestar}.

```{=latex}
\begin{lemma}[Weighted inverse remainder certificate with optional slack columns]\label{lem:remainder}
```

Let $A_*$ and $A = A_* + D$ be symmetric positive definite matrices on $V_{\mathrm{int}}$ with $D = \mathrm{diag}(w - w^*)$ and inverses $G = A_*^{-1}$ and $H = A^{-1}$. Suppose $b : V_{\mathrm{int}} \to [0, \infty)$ satisfies $\sum_i b_i > 0$, $G_{ii} = S$ whenever $b_i > 0$, and $\sum_{i \in V_{\mathrm{int}}} b_i G_{ij}^2 \le S^2$ for all $j \in V_{\mathrm{int}}$, with strict inequality at $j$ forcing $w^*_j = 0$. If $w \ge 0$ and $\sum_{j \in V_{\mathrm{int}}} w_j \le \sum_{j \in V_{\mathrm{int}}} w^*_j$, then $\max_{v \in V_{\mathrm{int}}} H_{vv} \ge S$. Equality $\max_v H_{vv} = S$ forces $w = w^*$ whenever either (a) $b_i > 0$ for all $i \in V_{\mathrm{int}}$, or (b) $G_{ij} > 0$ for all $i, j$ and every $j$ with $b_j = 0$ satisfies $\sum_i b_i G_{ij}^2 < S^2$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.remainder
label: PROVED
-->

*Proof.* From $A_* G = I$ and $(A_* + D) H = I$ together with symmetry of $A_*$ and $A$, both resolvent orientations give $G - H = G(A - A_*)H = G D H = H D G$. Substituting $H = G - H D G$ into the right factor of $H = G - G D H$ yields the exact remainder identity
$$H = G - G D G + G D H D G. \tag{14}$$
Taking the $b$-weighted diagonal trace of (14) and using $G_{ii} = S$ on $\{b_i > 0\}$ yields
$$\begin{aligned}
\Bigl(\sum_{i \in V_{\mathrm{int}}} b_i\Bigr) \max_{v \in V_{\mathrm{int}}} H_{vv} &\ge \sum_{i \in V_{\mathrm{int}}} b_i H_{ii} \\
&= \Bigl(\sum_{i \in V_{\mathrm{int}}} b_i\Bigr) S - \sum_{j \in V_{\mathrm{int}}} D_{jj} \Bigl(\sum_{i \in V_{\mathrm{int}}} b_i G_{ij}^2\Bigr) \\
&\quad + \sum_{i \in V_{\mathrm{int}}} b_i (D G e_i)^T H (D G e_i).
\end{aligned} \tag{15}$$
For each $j$, let $Q_j := \sum_i b_i G_{ij}^2 \le S^2$. If $Q_j = S^2$, then $D_{jj} Q_j = D_{jj} S^2$; if $Q_j < S^2$, then $w^*_j = 0$ gives $D_{jj} = w_j \ge 0$, so $D_{jj} Q_j \le D_{jj} S^2$. Summing over $j$ gives $\sum_j D_{jj} Q_j \le S^2 \sum_j (w_j - w^*_j) \le 0$. Since $H \succ 0$ and $b_i \ge 0$, every remainder term $(D G e_i)^T H (D G e_i)$ is nonnegative, proving $\max_v H_{vv} \ge S$.

At equality $\max_v H_{vv} = S$, every inequality in (15) must be tight. Thus $b_i > 0$ implies $(D G e_i)^T H (D G e_i) = 0$, hence $D G e_i = 0$ because $H \succ 0$. In case (a), $D G = 0$ and invertibility of $G$ gives $D = 0$. In case (b), tightness at every slack column $j$ ($b_j = 0$) where $Q_j < S^2$ forces $D_{jj} = w_j = 0$; picking any $i$ with $b_i > 0$, the remaining entries satisfy $D_{mm} G_{mi} = 0$ for all $m$ with $b_m > 0$, and $G_{mi} > 0$ forces $D_{mm} = 0$ as well, so $D = 0$. $\square$

*Proof of Theorem \ref{thm:universal}.* By Lemma \ref{lem:thresholds}, $r_0(T) < 1$ and $w_i^*(r) \ge 0$ is strictly decreasing on $(0, r_0(T)]$, with $M(r) \to \infty$ as $r \to 0^+$. Hence $M : (0, r_0(T)] \to [M_0(T), \infty)$ is a strictly decreasing smooth bijection. Comparing (1) and (12), the diagonal of $\frac{1}{r} L_K(r)$ is $\frac{1}{r} + (d_i - 1)r = d_i + g_i + w_i^*(r)$, so $\frac{1}{r} L_K(r) = L_D + \mathrm{diag}(w^*(r))$. Multiplying (13) at $t = r$ by $\frac{1}{1 - r^2}$ gives $(L_D + \mathrm{diag}(w^*(r))) G^*(r) = I$, verifying (6) with equal diagonal $S = \frac{r}{1 - r^2}$. By Lemmas \ref{lem:treeid} and \ref{lem:thresholds}, $b_i(r) > 0$ everywhere and $\sum_i b_i(r) (G^*(r)_{ij})^2 = S^2 \sum_i b_i(r) r^{2\,\mathrm{dist}(i,j)} = S^2$ for every $j \in V_{\mathrm{int}}$. Applying Lemma \ref{lem:remainder}(a) proves both global optimality $S_*(M(r)) = S$ and strict uniqueness $w = w^*(r)$. $\square$

Figure \ref{fig:tree} illustrates the universal vertex threshold $r_0(T)$ on a seven-vertex asymmetric tree whose threshold is pinned by a heavily grounded tip ($d_i = 1, g_i = 3$), alongside the strictly positive rooted-tree multipliers $b_i(r)$.

![Optimal vertex potentials $w_i^*(r)$ on a seven-vertex asymmetric grounded tree (left, with $r_0(T) = 1/4$ pinned by the heavily grounded tip $d_i = 1, g_i = 3$; full-opacity curves on $r \le r_0(T)$, faded infeasible continuations beyond $r_0(T)$) and positive dual multipliers $b_i(r)$ across interior degrees $d_i \in \{1, \dots, 5\}$ (right).](figures/fig2_universal_tree_and_multipliers.png){#fig:tree width=88%}

<!-- audio-description
Figure 2 has two panels. Left: five curves w_i^*(r) for vertex types on an asymmetric tree are shown at full opacity on the feasible range r <= 0.25 and faded on the infeasible continuation r > 0.25. Only three curves reach zero in [0.18, 0.34]: (1,3) at r_0 = 0.250, (3,1) at r_0 = 1 - sqrt(2)/2 ≈ 0.293, and (1,2) at r_0 = 1/3; (3,0) crosses at 0.500 and (2,0) has a double root at 1.000. Right: dual multipliers b_i(r) for d_i = 1 through 5 stay strictly positive across the valid decay range.
-->

In Figure \ref{fig:tree}, the tip $(d_i = 1, g_i = 3)$ hits zero strictly before the degree-three interior junction $(d_i = 3, g_i = 1)$, illustrating how heavy boundary grounding ($g_i \ge 2$) can govern $r_0(T)$ ahead of the maximum-degree hub. In the next section we study what happens beyond $r_0(T)$ when an adjacent pair of unequal hubs separates across a positive budget interval.

# Adjacent double-star intermediate regime and reverse-degree cascade {#sec.doublestar}

## Eliminated star solution and dual certificate {#sec.intermediate}

We now prove parts 1 and 2 of Theorem \ref{thm:doublestar} on $S(k, l; d = 1, L = 2)$ ($k > l \ge 3$). Let $f(x) := \frac{x}{1 - q(x)} = \frac{x(k + 1 - k x)}{(k + 1)(1 - x)}$ with $q(x) := \frac{x}{k + 1 - k x}$.

```{=latex}
\begin{lemma}[Coupling monotonicity, root bracket, and dual positivity]\label{lem:coupling}
```

Let $k > l \ge 3$. For every $r \in [1/k, 1/l]$ and $S = \frac{r}{1 - r^2}$, there is a unique $x = x(r) \in (0, 1)$ solving $f(x) = S$. It satisfies $x(1/k) = 1/k$, $r < x(r) < S \le 3/8$ for all $r \in (1/k, 1/l]$, and $\frac{dx}{dr} > \frac{1}{2}$. Moreover, $w_B^*(r) = \frac{1}{x} + l r - l - 1$ is strictly decreasing on $[1/k, 1/l]$ with $w_B^*(1/k) > 0$ and $w_B^*(1/l) < 0$, pinning a unique root $r_2 \in (1/k, 1/l)$, and the dual weights (11) satisfy $b_B > 0$ throughout $[1/k, 1/l]$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.coupling
label: PROVED
-->

*Proof.* On $(0, 1)$, $f(x) = \frac{1}{k+1}\bigl(k x + \frac{1}{1 - x} - 1\bigr)$ satisfies $f(0) = 0$, $\lim_{x \to 1^-} f(x) = \infty$, and $f'(x) = 1 + \frac{2 x - x^2}{(k + 1)(1 - x)^2} > 1$, so $f(x) = S$ has a unique root $x(r) \in (0, 1)$ smoothly increasing in $r$. At $r = 1/k$, $q(1/k) = 1/k^2 = r^2$, so $f(1/k) = S$ and $x(1/k) = 1/k$. For $r \in (1/k, 1/l]$,
$$r^2 - q(r) = \frac{r(k r - 1)(1 - r)}{k + 1 - k r} > 0 \implies f(r) = \frac{r}{1 - q(r)} < \frac{r}{1 - r^2} = S = f(x),$$
forcing $x(r) > r$. Since $q(x) > 0$, $x = (1 - q) S < S \le \frac{1/3}{1 - 1/9} = \frac{3}{8}$. With $k \ge 4$ and $x < 3/8$, $f'(x) < 1 + \frac{3/4 - 9/64}{5 (5/8)^2} = 1 + \frac{39}{125} < 2$, while $\frac{dS}{dr} = \frac{1 + r^2}{(1 - r^2)^2} > 1$, giving $\frac{dx}{dr} = \frac{dS/dr}{f'(x)} > \frac{1}{2}$. Because $l x^2 \le l S^2 \le \frac{l^3}{(l^2 - 1)^2} \le \frac{27}{64} < \frac{1}{2}$ for $l \ge 3$, we obtain
$$\frac{d}{dr} w_B^*(r) = -\frac{1}{x^2} \frac{dx}{dr} + l < -\frac{1}{2 x^2} + l < 0.$$
Since $w_B^*(1/k) = k + \frac{l}{k} - l - 1 = (k - l)(1 - 1/k) > 0$ and $x(1/l) > 1/l$ gives $w_B^*(1/l) = \frac{1}{x(1/l)} - l < 0$, $w_B^*$ has a unique root $r_2 \in (1/k, 1/l)$. Finally, $q < \frac{3/8}{k + 1 - 3k/8} = \frac{3}{5k + 8}$ gives $k q^2 < \frac{9 k}{(5k + 8)^2} < \frac{1}{10}$ ($C > \frac{10}{11}$), while $\frac{l r^2}{1 + r^2} \le \frac{l}{l^2 + 1} \le \frac{3}{10}$, so $b_B = C - \frac{l r^2}{1 + r^2} > \frac{67}{110} > 0$. $\square$

*Proof of Theorem \ref{thm:doublestar} (Parts 1 and 2).* Lemma \ref{lem:coupling} establishes Part 1, $x \ge r$, $w_B^* \ge 0$ on $[1/k, r_2]$, $w_{\mathrm{right}}^* = 1/r - 2 > 1$, and $w_{\mathrm{left}}^* = 1/x - 2 > 2/3$. Moreover, $M(r) = (k + 1)/x + l(1/r + r) - (2k + 3l + 1)$ strictly decreases on $[1/k, r_2]$ because $x$ increases and $1/r + r$ decreases on $(0, 1)$.

To verify $A^* G^* = I$ for $A^* = L_D + \mathrm{diag}(w^*)$, define $G^*$ symmetrically by
$$G^*_{HH} = \frac{1}{(k + 1)(1 - x)}, \qquad G^*_{yH} = \frac{x}{(k + 1)(1 - x)}, \qquad G^*_{yy} = S, \qquad G^*_{y y'} = S q \quad (y \neq y'),$$
for $y, y' \in \{u_1, \dots, u_k, B\}$, and for the right leaves $v_1, \dots, v_l$:
$$G^*_{v_b, j} = r G^*_{B, j} \quad (j \neq v_b), \qquad G^*_{v_b, v_b} = r + r^2 S = S.$$
At each right leaf $v_b$, $(A^*)_{v_b, v_b} = 2 + (1/r - 2) = 1/r$, so $\frac{1}{r} G^*_{v_b, j} - G^*_{B, j} = \delta_{v_b, j}$ holds immediately, and Schur elimination of $\{v_1, \dots, v_l\}$ reduces $B$'s diagonal to $(l + 1 + w_B^*) - l r = 1/x$, matching every left leaf's diagonal $2 + (1/x - 2) = 1/x$. On the resulting symmetric $(k + 1)$-star $\{H, y_1, \dots, y_{k+1}\}$ with $A^*_{HH} = k + 1$, direct substitution gives:
- row $H$, col $H$: $(k + 1) G^*_{HH} - (k + 1) G^*_{yH} = \frac{1 - x}{1 - x} = 1$;
- row $H$, col $y$: $(k + 1) G^*_{Hy} - S - k S q = \frac{(k + 1)x}{k + 1} \frac{1}{1 - x} - \frac{x(1 + k q)}{1 - q} = 0$, since $\frac{1}{1 - x} = \frac{k + 1 - k x}{(k + 1)(1 - x)} \frac{k + 1}{k + 1 - k x} = \frac{1}{1 - q} \frac{1 + k q}{1}$ (using $\frac{q}{x} = \frac{1}{k + 1 - k x} = \frac{1 + k q}{k + 1}$);
- row $y$, col $H$: $\frac{1}{x} G^*_{yH} - G^*_{HH} = 0$;
- row $y$, col $y$: $\frac{1}{x} S - G^*_{Hy} = \frac{1}{1 - q} - \frac{x}{(k + 1)(1 - x)} = \frac{k + 1 - k x - x}{(k + 1)(1 - x)} = 1$;
- row $y$, col $y'$ ($y \neq y'$): $\frac{1}{x} S q - G^*_{Hy} = \frac{q}{1 - q} - \frac{x}{(k + 1)(1 - x)} = 0$.

Also $G^*_{HH} / S = \frac{1}{x(k + 1 - k x)} \le 1$, strictly $< 1$ for $r > 1/k$ since $x(k + 1 - k x) - 1 = (k x - 1)(1 - x) > 0$.

Next we verify the dual column sums for (11). Using $G^*_{v_b, j} = r G^*_{B, j}$ for $j \notin \{v_1, \dots, v_l\}$, the right-leaf contribution plus $B$'s weight $b_B = C - \frac{l r^2}{1 + r^2}$ always sums to $C (G^*_{B, j})^2$:
- for $j = B$: $C S^2 + k C (S q)^2 = C(1 + k q^2) S^2 = S^2$;
- for $j = u_a$: $C (S q)^2 + C S^2 + (k - 1) C (S q)^2 = C(1 + k q^2) S^2 = S^2$;
- for $j = v_c$: since the non-right vertices sum to $\bigl(1 - \frac{l r^2}{1 + r^2}\bigr) S^2$ at $j = B$, they contribute $r^2 \bigl(1 - \frac{l r^2}{1 + r^2}\bigr) S^2$ at $j = v_c$, and adding $\frac{1}{1 + r^2} S^2 + (l - 1)\frac{r^4}{1 + r^2} S^2$ yields $\bigl(r^2 + \frac{1 - r^4}{1 + r^2}\bigr) S^2 = S^2$;
- for $j = H$: $G^*_{yH} = \frac{q}{x} S = \frac{1 + k q}{k + 1} S$, so $\sum_i b_i (G^*_{iH})^2 = (k + 1) C \bigl(\frac{1 + k q}{k + 1}\bigr)^2 S^2 = \frac{(1 + k q)^2}{(k + 1)(1 + k q^2)} S^2 < S^2$ because $(k + 1)(1 + k q^2) - (1 + k q)^2 = k(1 - q)^2 > 0$.

Since $w_H^* = 0$ and $G^*_{ij} > 0$, Lemma \ref{lem:remainder}(b) proves global optimality $S_*(M(r)) = S$ and strict uniqueness $w = w^*(r)$. $\square$

## No-earlier-activation proof and reverse-degree cascade {#sec.noearlier}

To prove Part 3 of Theorem \ref{thm:doublestar}, we first establish two structural properties of any finite tree minimizer.

```{=latex}
\begin{lemma}[Maximal-diagonal support and bridge Schur identity]\label{lem:bridge}
```

Let $w$ be any minimizer of (2) on a finite grounded tree $T$ with $S := \max_v G(w)_{vv}$.
1. Every vertex $i \in V_{\mathrm{int}}$ with $w_i > 0$ satisfies $G(w)_{ii} = S$.
2. Along any interior edge $\{i, u\}$ of $T_{\mathrm{int}}$, $G(w)_{iu}^2 + G(w)_{iu} = G(w)_{ii} G(w)_{uu}$, and if $S = \frac{r}{1 - r^2}$ ($r \in (0, 1)$) and $G(w)_{ii} = S$, then $t_{iu} := G(w)_{iu}/S \le r$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.bridge
label: PROVED
-->

*Proof of Lemma \ref{lem:bridge}.* For (1), each diagonal $G(w)_{vv} = \sup_{z \in \mathbb{R}^{V_{\mathrm{int}}}} \bigl(2 z_v - z^T A(w) z\bigr)$ is strictly convex on $w \ge 0$ and smooth with $\partial G_{vv} / \partial w_j = -G_{vj}^2$. If $M = 0$, $w_i > 0$ is vacuous; for $M > 0$, Danskin's theorem and the outward normal-cone condition on the compact simplex $\Delta_M = \{w \ge 0 : \sum w_v = M\}$ yield weights $\lambda_v \ge 0$ supported on $\mathcal{A} := \{v : G_{vv} = S\}$ with $\sum_{v \in \mathcal{A}} \lambda_v = 1$ such that $\Phi_j := \sum_{v \in \mathcal{A}} \lambda_v G_{vj}^2$ satisfies $\sum_j \Phi_j (u_j - w_j) \le 0$ for all $u \in \Delta_M$. Testing $u = M e_m$ shows that $\Phi_j$ attains $\Phi_{\max} := \max_m \Phi_m > 0$ at every $j$ with $w_j > 0$. If $i \notin \mathcal{A}$, then row $i$ of $A(w) G(w) = I$ gives $(d_i + g_i + w_i) G_{iv} = \sum_{m \sim_{\mathrm{int}} i} G_{mv}$ for all $v \in \mathcal{A}$. By the triangle inequality in $\ell^2(\lambda)$,
$$(d_i + g_i + w_i) \sqrt{\Phi_i} \le \sum_{m \sim_{\mathrm{int}} i} \sqrt{\Phi_m} \le d_i \sqrt{\Phi_{\max}},$$
so $w_i > 0$ forces $\Phi_i < \Phi_{\max}$, contradicting simplex optimality.

For (2), because $\{i, u\}$ is a bridge in $T_{\mathrm{int}}$, eliminating $V_{\mathrm{int}} \setminus \{i, u\}$ from $A(w)$ leaves a $2 \times 2$ Schur complement $\begin{pmatrix} \alpha_i & -1 \\ -1 & \alpha_u \end{pmatrix}$ with off-diagonal entry still equal to $-1$, whose inverse is $G_{\{i, u\}} = \frac{1}{\alpha_i \alpha_u - 1} \begin{pmatrix} \alpha_u & 1 \\ 1 & \alpha_i \end{pmatrix}$. Thus $G_{ii} G_{uu} - G_{iu}^2 = \frac{1}{\alpha_i \alpha_u - 1} = G_{iu}$. When $G_{ii} = S = r/(1 - r^2)$, dividing by $S$ gives $t_{iu} + S t_{iu}^2 = G_{uu} \le S$, i.e., $(t_{iu} - r)(1 + S(t_{iu} + r)) \le 0$, forcing $t_{iu} \le r$. $\square$

*Proof of Theorem \ref{thm:doublestar} (Part 3).* For $0 \le M' < M$, adding $s := (M - M')/n > 0$ uniformly to a minimizer $w'$ at budget $M'$ gives $A(w' + s\mathbf{1}) = A(w') + s I \succ A(w')$, so strict matrix-inverse monotonicity for SPD matrices (equivalently, $\frac{d}{ds} G(w' + s\mathbf{1})_{vv} = -\sum_j G(w' + s\mathbf{1})_{vj}^2 < 0$) implies $S_*(M) < S_*(M')$. Let $w$ be any minimizer at budget $M$, with $S = S_*(M) = r/(1 - r^2)$ for a unique $r \in (0, 1)$.

If a hub $i$ with $d_i$ interior neighbors and $g_i = 0$ has $w_i > 0$, Lemma \ref{lem:bridge} gives $G_{ii} = S$ and $t_{im} \le r$ for all $m \sim_{\mathrm{int}} i$, while row $i$ of $A(w) G(w) = I$ gives
$$\frac{1 - r^2}{r} = \frac{1}{S} = d_i + w_i - \sum_{m \sim_{\mathrm{int}} i} t_{im} > d_i (1 - r),$$
whence $1 + r > d_i r$, i.e., $r < \frac{1}{d_i - 1}$. Applying this to $i = H$ ($d_H = k + 1$) forces $r < 1/k$, so $S_*(M) < S_*(M_1)$, impossible for $M \le M_1$. Thus $w_H^* = 0$ for all $M \le M_1$.

Similarly, if $M \le M_2 < M_1$ and $w_B > 0$ ($d_B = l + 1$), then $w_H = 0$ and the same bound gives $r < 1/l$, while $M < M_2$ gives $S_*(M) > S_*(M_2)$, i.e., $r \in (r_2, 1/l)$ (at $M = M_2$, uniqueness in Part 2 already gives $w_B^* = 0$). Because $r < 1/l \le 1/3$, we have $S < 3/8 < 1/2$. Any leaf $v$ with $w_v = 0$ has $2 G_{vv} - G_{\text{hub}, v} = 1$, forcing $G_{vv} > 1/2 > S$, impossible. Thus $w_v > 0$ for every leaf, so Lemma \ref{lem:bridge}(1) gives $G_{vv} = S$ at all $k + l$ leaves and at $B$. At each right leaf $v_b$, $(2 + w_{v_b}) G_{v_b, B} = G_{BB} = S$ and $t_{B, v_b} + S t_{B, v_b}^2 = S$ force $t_{B, v_b} = r$ and $w_{v_b} = 1/r - 2$. Eliminating the $l$ right leaves leaves a $(k + 1)$-star centered at $H$ ($w_H = 0$) where each neighbor $y \in \{u_1, \dots, u_k, B\}$ has reduced diagonal $\alpha_y$ ($2 + w_{u_a}$ at $u_a$, or $l + 1 + w_B - l r$ at $B$) and satisfies $G_{yy} = \frac{1}{\alpha_y} + G_{HH} \frac{1}{\alpha_y^2} = S$. Since $t \mapsto t + G_{HH} t^2$ is strictly increasing on $(0, \infty)$, all $\alpha_y$ equal a common value $1/\tilde{x}$. Row $H$ then gives $G_{HH} = \frac{1}{(k + 1)(1 - \tilde{x})}$, so $\tilde{x}$ solves (8) and $\alpha_B = l + 1 + w_B - l r = 1/x(r)$ forces $w_B = w_B^*(r) < 0$ (since $r > r_2$), contradiction. Therefore $w_B^* = 0$ for all $M \le M_2$, and $M_2 < M_1$ proves $B$ activates strictly before $H$. $\square$

Figure \ref{fig:slack} confirms the diagonal profile on $S(4, 3; d = 1, L = 2)$ across all three regimes and verifies primal hub slackness $G_{HH}/S \le 1$ (strictly $< 1$ on $[M_2, M_1)$) and strict dual column slack $\frac{(1+kq)^2}{(k+1)(1+kq^2)} < 1$ across the closed intermediate regime $[M_2, M_1]$.

![Diagonal profiles on $S(4, 3; d = 1, L = 2)$ across the three budget regimes (left, showing $G_{HH}^* < S$ at $M = 11 \in (M_2, M_1)$) and hub slack ratios across $[1/k, r_2]$ for $S(4, 3)$, $S(5, 3)$, and $S(6, 3)$ (right).](figures/fig3_slack_hub_and_diagonals.png){#fig:slack width=88%}

<!-- audio-description
Figure 3 has two panels. Left: grouped bar chart on S(4,3) across left leaf, large hub H, small hub B, and right leaf at M = 0, M = 11, and M = 20, showing non-H diagonals equalized at M = 11 while H stays strictly lower, and all diagonals equalized at M = 20. Right: hub diagonal ratio G_HH/S (at most 1, equal to 1 at r = 1/k and strictly below 1 on (1/k, r_2]) and dual column ratio (below 0.36 across all of [1/k, r_2]) plotted over normalized intermediate position in [0, 1] for S(4,3), S(5,3), and S(6,3).
-->

To quantify the separation between the two activation thresholds across unequal hub pairs, Table \ref{tab:doublestar} lists exact onset budgets $M_2 < M_1$, critical intermediate parameters $r_2$, and minimax peak values $S_*(M_2)$ and $S_*(M_1)$ for four unequal double-stars alongside the equal-hub control.

| Tree / Double star | $n$ | $k$ | $l$ | $r_2$ | $M_2$ | $M_1$ | $S_*(M_2)$ | $S_*(M_1)$ |
|:---|:---:|:---:|:---:|---:|---:|---:|---:|---:|
| $S(4, 3; 1, 2)$ | 9 | 4 | 3 | $0.324842$ | $7.337163$ | $14.750000$ | $0.363164$ | $0.266667$ |
| $S(5, 3; 1, 2)$ | 10 | 5 | 3 | $0.319300$ | $8.606062$ | $25.600000$ | $0.355549$ | $0.208333$ |
| $S(6, 3; 1, 2)$ | 11 | 6 | 3 | $0.315397$ | $9.834667$ | $38.500000$ | $0.350237$ | $0.171429$ |
| $S(6, 4; 1, 2)$ | 12 | 6 | 4 | $0.244868$ | $20.458485$ | $41.666667$ | $0.260487$ | $0.171429$ |
| $S(4, 4; 1, 2)^*$ | 10 | 4 | 4 | $0.250000$ | $16.000000$ | $16.000000$ | $0.266667$ | $0.266667$ |

: Exact onset budgets $M_2 < M_1$, critical parameters $r_2$, and minimax values across unequal double-stars (decimal values rounded to six places; $^*$ equal-hub control $S(4,4)$ activates simultaneously at $M_2 = M_1 = 16$). \label{tab:doublestar}

Table \ref{tab:doublestar} compares four unequal double-stars against the equal-hub control $S(4, 4; d = 1, L = 2)$, where the intermediate window collapses to $M_2 = M_1 = 16$.

# Verification, formalization and scope {#sec.verify}

## Formalization in Lean 4 {#sec.lean}

The algebraic, tree-distance, duality, and scalar-contradiction lemmas underlying Theorems \ref{thm:universal} and \ref{thm:doublestar} are formalized in Lean 4 with Mathlib (`lean/`) and audited against the compact statement-only boundary file `lean/Challenge.lean`. Eight theorems compile with zero `sorry`, zero `native_decide`, and only standard foundational axioms, verified independently with `leanchecker`:
1. multiplier positivity $b_i(r) > 0$ under the local bound $3 \le d \implies r \le 1/(d - 1)$;
2. the finite-tree distance-matrix inverse identity $(L_K(t) K(t))_{uv} = (1 - t^2)\delta_{uv}$ under the axiomatized metric axioms;
3. multiplier telescoping $\sum_u b_u(r) r^{2\,\mathrm{dist}(u,v)} = 1$ under the same metric axioms;
4. the minimax lower bound $S \le M_{\mathrm{val}}$ from the symmetric positive definite remainder form assuming both inverse equations and column bounds;
5. the double-star clique inequality $(1 + k q)^2 \le (k + 1)(1 + k q^2)$;
6. conditional intermediate parameter ordering $r < x < S$, strict hub ratio $G_{HH}/S < 1$, positive weight $b_B > 0$, and interiority $1/k < r_2 < 1/l$ for supplied roots;
7. the rescaled edge Schur relation and hub-Schur degree exclusion $r < 1/(d - 1)$ blocking hub activation.

Neither main theorem is formalized end-to-end in Lean; the remaining analytic, matrix-assembly, and topological steps remain in paper prose and are inventoried lemma-by-lemma in `PROVENANCE.md` (covering Lemma \ref{lem:spd}, constructing the tree metric on finite graphs, the four threshold root cases and $M(r)$ bijectivity in Lemma \ref{lem:thresholds}, the remainder identity (14) and equality rigidity in Lemma \ref{lem:remainder}, existence and uniqueness of $x(r)$ and $r_2$ in Lemma \ref{lem:coupling}, intermediate leaf positivity and total budget formula $M(r) = (k+1)/x + l(1/r + r) - (2k+3l+1)$ with $M'(r) < 0$ and $M(1/k) = M_1$ giving $M_2 < M_1$ in Theorem \ref{thm:doublestar}(1), full $(2+k+l)$-vertex inverse and dual lifting including non-$H$ column equalities $\sum_i b_i (G^*_{ij})^2 = S^2$ ($j \neq H$) and strict dual deficit at $H$ in Theorem \ref{thm:doublestar}(2), Danskin normal-cone support and bridge Schur complement in Lemma \ref{lem:bridge}, and uniform-shift decrease plus the second-hub leaf-precision contradiction in Theorem \ref{thm:doublestar}(3)).

## Zero-libm C99 and numerical verification {#sec.c99}

An independent zero-libm C99 certifier (`code/certify_tree_doublestar.c`) performs checked 64-bit exact rational arithmetic without `math.h` or floating-point rounding. Compiled under GCC 13.3.0 and GCC 15.2.0 (`-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin`), it emits zero FMA instructions (`FMA=0`) and byte-identical SHA-256 outputs across `-O0`, `-O2`, and `-O1 -fsanitize=undefined,address`. It checks $(L_D + W^*) G^* = I$, $b_i > 0$, and telescoping sums on singleton, path, heavily grounded tip ($g_i \ge 2$), $S(4,3)$, $S(5,3)$, and equal-hub $S(4,4)$ trees, together with exact eliminated $(k+1)$-star dual checks, polynomial sign brackets for $r_2$ on $S(4,3)$ and $S(5,3)$, and a self-test suite rejecting four sabotaged mutants (including a forbidden positive large-hub weight at $r = 1/k$).

Complementing C99, `code/verify.py` verifies `Fraction` upper-regime inverse and telescoping identities, 50-digit `mpmath` remainder ($\le 10^{-48}$ asserted, observed $\le 1.3 \times 10^{-51}$) and lifted intermediate inverse/dual checks ($\le 10^{-49}$ asserted, observed $\le 1.2 \times 10^{-51}$), IEEE-754 `numpy` inverses ($\le 10^{-14}$ asserted, observed $< 10^{-15}$), Table 1 rounded assertions, pure-NumPy minimax sweeps across all three regimes confirming zero hub weights below $M_2$, and an adversarial boundary scan (`results/boundary_scan.txt`).

## Scope {#sec.scope}

Theorem \ref{thm:universal} holds for every finite connected unit-edge tree with grounded boundary leaves ($\sum g_i \ge 1$). Theorem \ref{thm:doublestar} covers adjacent double-stars $S(k, l; d = 1, L = 2)$ with $k > l \ge 3$ and uniform length-2 arms. Separated hubs ($d \ge 2$), unequal arm lengths in the intermediate regime, and explicit profiles below $M_2$ beyond $w_H^* = w_B^* = 0$ lie outside the scope of this article.

# Concluding remarks {#sec.concluding}

The exponential Green's kernel $G^*(r)_{ij} = \frac{r}{1 - r^2} r^{\mathrm{dist}(i,j)}$ solves the minimax diagonal problem on every finite connected grounded tree above its sharp threshold $M_0(T)$, certified universally by positive tree multipliers $b_i(r)$. When two unequal hubs meet directly on $S(k, l; d = 1, L = 2)$, discrete branching creates an intermediate regime $[M_2, M_1]$ on which the larger hub stays unfunded ($w_H^* = 0$ on $[0, M_1]$, strictly slack $G_{HH}^* < S_*(M)$ on $[M_2, M_1)$ and reaching $S_*(M_1)$ at $M_1$) while the smaller hub activates strictly earlier ($M_2 < M_1$).

# Code and data {#sec.code}

The Lean 4 formalization (`lean/`), zero-libm C99 certifier (`code/certify_tree_doublestar.c`), Python verification and figure scripts (`code/verify.py`, `code/make_figures.py`), and archived verification logs (`results/`) accompany this paper; `README.md` documents the `make check`, `make c99`, and Lean commands to reproduce all checks. The code and data are archived at https://github.com/mik-tf/grounded-tree-green-minimax-double-star-cascade (DOI: 10.5281/zenodo.25822634).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to R. B. Bapat, A. K. Lal, and S. Pati, whose exponential distance matrix inverse identity and distance-layer column-sum proof in *A $q$-analogue of the distance matrix of a tree*, *Linear Algebra and its Applications* [BLP06], are the starting point of the universal tree factorization and multiplier duality developed here.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google) and ChatGPT (OpenAI) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search, refereeing, figures and drafting.

# References {#sec.refs .unnumbered}

- **[Bap14]** R. B. Bapat, *Graphs and Matrices*, 2nd ed., Universitext, Springer, London, 2014, doi:10.1007/978-1-4471-6569-9.
- **[BDX04]** S. Boyd, P. Diaconis, L. Xiao, *Fastest mixing Markov chain on a graph*, SIAM Rev. **46** (2004), no. 4, 667-689, doi:10.1137/s0036144503423264.
- **[BLP06]** R. B. Bapat, A. K. Lal, S. Pati, *A $q$-analogue of the distance matrix of a tree*, Linear Algebra Appl. **416** (2006), no. 2-3, 799-814, doi:10.1016/j.laa.2005.12.023.
- **[Bou26]** P. Bouafia, *Magnitude and diversity of trees*, arXiv:2605.03681 (2026).
- **[CY00]** F. Chung, S.-T. Yau, *Discrete Green's functions*, J. Combin. Theory Ser. A **91** (2000), no. 1-2, 191-214, doi:10.1006/jcta.2000.3094.
- **[DMS06]** C. Dellacherie, S. Martinez, J. San Martin, *Hadamard functions of inverse $M$-matrices*, arXiv:math/0601688 (2006).
- **[DMS14]** C. Dellacherie, S. Martinez, J. San Martin, *Inverse M-Matrices and Ultrametric Matrices*, Lecture Notes in Mathematics **2118**, Springer, Cham, 2014, doi:10.1007/978-3-319-10298-6.
- **[GBS08]** A. Ghosh, S. Boyd, A. Saberi, *Minimizing effective resistance of a graph*, SIAM Rev. **50** (2008), no. 1, 37-66, doi:10.1137/050645452.
- **[RH25]** S. Rosa, R. Harman, *Laplacian network optimization via information functions*, arXiv:2512.19279 (2025).
- **[Wan26]** G. Wang, *Principal minors of effective-resistance matrices and local resistance radii*, arXiv:2606.18061 (2026).

# Provenance

This file records how the paper was made, how its checks can be reproduced, and how independent cross-family verification was performed.

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Timeline

| Date | Step |
|:--|:--|
| 2026-12-30 | Literature and priority searches across `lit-check` (arXiv, OpenAlex, Crossref, Zenodo, GitHub, Hexagon), direct Crossref DOI and arXiv lookups, and offline Lean Zulip archive search. |
| 2026-12-30 | Zero-libm C99 exact rational certifier (`code/certify_tree_doublestar.c`) compiled and checked across GCC 13.3 and GCC 15.2 (`-O0 == -O2 == UBSan+ASan`, `FMA=0`, paired sabotage `--selftest`). |
| 2026-12-30 | Pure-Python 50-digit `mpmath`, exact `Fraction`, IEEE-754 `numpy`, projected-gradient minimax sweeps, Table 1 assertion, and adversarial boundary scan (`code/verify.py`, `results/verify.txt`, `results/boundary_scan.txt`), plus publication figures (`figures/`). |
| 2026-12-30 | Standalone Lean 4 formalization (`lean/Challenge.lean`, `lean/TreeGreenDoublestar/`) compiled on Mathlib v4.36.0 (0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, replayed with `leanchecker` and `_ChallengeMatch`). |
| 2026-12-30 | Cross-family Rounds 1 to 4 refereeing and `MT-433` adversarial priority audit (`ChatGPT (OpenAI)`), together with Table 1 / Figure 2 corrections and `MT-45` writing review. |
| 2026-12-30 | Manuscript (`paper.md`) and plain-language companion introduction (`intro/intro.md`) compiled with `mdtexpdf`, verified with figure-collision checks, `pdf-clean-check`, `paper-lint`, and `bib-check`. |

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Status | Independent Referee |
|:--|:--|:--|
| Lemma 1 (`lem:spd`): positive definiteness and strict entrywise positivity $G(w)_{uv} > 0$ via irreducibly diagonally dominant Stieltjes / $M$-matrix theory | cited (`[Bap14]`, `[DMS14]`) | ChatGPT (OpenAI) |
| Graph-theoretic construction of `TreeMetric` on arbitrary finite connected trees $T_{\mathrm{int}}$ (used as structure hypothesis in `TreeIdentity.lean`) | new | ChatGPT (OpenAI) |
| Lemma 3 (`lem:thresholds`): four-case threshold root classification $r_0(i)$, $r_0(T) < 1$, strict decrease of $w_i^*(r)$, and smooth bijectivity of $r \mapsto M(r)$ onto $[M_0(T), \infty)$ | new | ChatGPT (OpenAI) |
| Lemma 4 (`lem:remainder`): symmetric resolvent remainder identity (14) $H = G - G D G + G D H D G$ and equality rigidity $\max_v H_{vv} = S \implies w = w^*$ in cases (a) and (b) (Lean `Minimax.lean` proves $S \le M_{\mathrm{val}}$ from the quadratic form) | new | ChatGPT (OpenAI) |
| Theorem 1 assembly: combining `TreeIdentity`, Lemma 3, and Lemma 4(a) into the end-to-end grounded tree statement | new | ChatGPT (OpenAI) |
| Lemma 5 (`lem:coupling`): existence and smooth uniqueness of $x(r) \in (0, 1)$, derivative lower bound $dx/dr > 1/2$, strict decrease of $w_B^*(r)$, and existence of $r_2 \in (1/k, 1/l)$ (Lean `DoubleStar.lean` proves conditional ordering, $b_B > 0$, and interiority of a supplied zero) | new | ChatGPT (OpenAI) |
| Theorem 2(1)-(2) intermediate budget, lifted inverse, and dual checks: positivity of $w_{\mathrm{left}}^*$ and $w_{\mathrm{right}}^*$, intermediate budget formula $M(r) = (k+1)/x + l(1/r + r) - (2k+3l+1)$ with $M'(r) < 0$ and $M(1/k) = M_1$ giving $M_2 < M_1$, lifted $(2 + k + l)$-vertex inverse $(L_D + \mathrm{diag}(w^*)) G^* = I$, non-$H$ column equalities $\sum_i b_i (G^*_{ij})^2 = S^2$ ($j \neq H$), strict dual slack $\sum_i b_i (G^*_{iH})^2 < S^2$ on $[M_2, M_1]$, and uniqueness assembly via Lemma 4(b) | new | ChatGPT (OpenAI) |
| Lemma 6(1) (`lem:bridge`): compactness of budget simplex $\Delta_M$, Danskin outward normal-cone condition $\Phi \cdot (u - w) \le 0$, and weighted-norm triangle inequality forcing $w_i > 0 \implies G(w)_{ii} = S$ | new | ChatGPT (OpenAI) |
| Lemma 6(2) (`lem:bridge`): $2 \times 2$ bridge Schur-complement elimination on $V_{\mathrm{int}} \setminus \{i, u\}$ along any tree edge $\{i, u\}$ yielding $G_{iu}^2 + G_{iu} = G_{ii} G_{uu}$ (Lean `edge_schur_ratio_bound` rescales this identity) | new | ChatGPT (OpenAI) |
| Theorem 2(3) full lower-budget cascade: strict SPD inverse-order monotonicity of $S_*(M)$, exclusion of unfunded leaves ($w_v = 0 \implies G_{vv} > 1/2 > S$), leaf-precision equalization forcing $w_B < 0$ on $(r_2, 1/l)$, and equal-hub control $S(4,4)$ | new | ChatGPT (OpenAI) |

## Cross-Family Adversarial Priority Audit

Auditor model family: ChatGPT (OpenAI)
Verdict: CLEAR (scoped to examined proof bodies and intermediate estimates; subject to disclosed access limits below).

Checked proof bodies and intermediate estimates (not merely title/abstract keyword searches) across `[BLP06]` (Proposition 3.3, Lemma 3.8, and Theorem 5.1 Step 1), `[Bou26]` (Proposition 5, Corollary 2, Proposition 10), `[CY00]` (Section 6 and Theorem 7), `[DMS06]` (`arXiv:math/0601688`, Theorem 2.1 and Section 3), `[GBS08]` (Eq. (6), Section 4.2, Section 8 p. 65), `[BDX04]` (Sections 4.2 and 5.1), `[RH25]` (Appendix 9, Lemmas 2-3, Theorems 3-4), and `[Wan26]` (Corollary 3.6, Theorems 4.3-4.4). Access boundaries: `[Bap14]` Chapter 10 (Lemmas 10.7-10.8 preview excerpts only) and `[DMS14]` Chapter 6 (subscription preview only, covered instead via the authors' open-access `[DMS06]`), while MathSciNet, zbMATH, and Google Scholar were not searched. Prior-art boundaries: `[BLP06]` Theorem 5.1 Step 1 already contains the tree-multiplier row-sum identity (7) via $(e - q z)^T K(q)_{\cdot, j} = 1 + q$, `[Bou26]` independently derives the same weighting and $(d_i - 1) t \ge 1$ branch-exclusion cutoff for fixed exponential similarity kernels, and `[GBS08]` Section 8 encompasses general convex resistance objectives with contracted ground nodes. Within all examined sources, no prior proof establishes the grounded-Laplacian feasibility threshold $r_0(T)$ and minimax solution on arbitrary finite trees (Theorem 1) or the adjacent unequal double-star intermediate branch with slack hub $H$ and reverse-degree cascade $M_2 < M_1$ (Theorem 2).

## Not done

- No human referee has examined the proof.
- Authorized full-text inspection of `[Bap14]` Chapter 10 and `[DMS14]` Chapter 6 and searches of MathSciNet, zbMATH, and Google Scholar were not performed.
- Separated hubs ($d \ge 2$), unequal arm lengths in the intermediate regime, and explicit profiles inside $0 < M < M_2$ beyond $w_H^* = w_B^* = 0$ are not determined.
- Finite checks in `code/` supplement, rather than replace, the general proofs and Lean 4 formalization.

## Authorship

The author is Michaël Perreault. The use of AI is stated in the paper.

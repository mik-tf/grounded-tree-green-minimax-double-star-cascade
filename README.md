# Upper-Regime Minimax Green's Diagonals on Grounded Trees and Reverse-Degree Activation on Adjacent Double-Stars

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31. (DOI: [10.5281/zenodo.25822634](https://doi.org/10.5281/zenodo.25822634))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25822634.svg)](https://doi.org/10.5281/zenodo.25822634)

On any finite connected unit-edge tree with grounded boundary leaves and on adjacent unequal double-star trees, this research paper characterizes the universal upper-regime minimax Green's diagonal potential and establishes the exact intermediate regime and reverse-degree hub activation cascade.

## Main results

- **Universal grounded tree upper regime (Theorem 1).** For any finite connected tree $T$ with interior vertex set $V_{\mathrm{int}}$, interior degrees $d_i$, and grounded leaf counts $g_i \ge 0$ ($\sum g_i \ge 1$), let $r_0(T) := \min_{i \in V_{\mathrm{int}}} r_0(i) < 1$ be the sharp threshold from the four local vertex cases. For every $r \in (0, r_0(T)]$, the unique minimizer of $\max_{v \in V_{\mathrm{int}}} (L_D + \mathrm{diag}(w))^{-1}_{vv}$ over $w \ge 0$ with $\sum_v w_v = M(r)$ is $w_i^*(r) = 1/r - r - d_i(1 - r) - g_i \ge 0$, producing the exponential kernel $G(w^*)_{ij} = \frac{r}{1-r^2} r^{\mathrm{dist}(i, j)}$ and $S_*(M(r)) = r/(1 - r^2)$, globally certified by positive multipliers $b_i(r) = \frac{1 - (d_i - 1) r^2}{1 + r^2} > 0$ satisfying $\sum_i b_i(r) r^{2\,\mathrm{dist}(i, j)} = 1$.
- **Adjacent double-star intermediate regime and reverse-degree cascade (Theorem 2).** On the adjacent double-star $S(k, l; d = 1, L = 2)$ with $k > l \ge 3$ (large hub $H$ of interior degree $k+1$ adjacent to small hub $B$ of interior degree $l+1$), on the intermediate interval $1/k \le r \le r_2 < 1/l$ where $r_2$ is the unique zero of $w_B(r) = 0$, the unique global minimizer sets $w_H^* = 0$ (on $[0, M_1]$) and achieves $G_{HH}^*/S = \frac{1}{x(k+1-kx)} \le 1$ (strictly $< 1$ on $[M_2, M_1)$, equal to $1$ at $M_1$) while equalizing all non-$H$ diagonals at $S = r/(1 - r^2)$. The smaller-degree hub $B$ activates at $M_2 < M_1$ strictly before the larger-degree hub $H$.

Separated hubs ($d \ge 2$), unequal arm lengths in the intermediate regime, and explicit profiles below $M_2$ beyond $w_H^* = w_B^* = 0$ lie outside the scope of this research paper.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `grounded-tree-green-minimax-double-star-cascade.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 project on Mathlib v4.36.0 with compact `Challenge.lean` audit |
| `code/` | zero-libm C99 certifier, Python verification, and figure scripts |
| `figures/` | the three figures, as PDF and PNG |
| `results/` | archived check outputs, boundary scan, Lean build log, and checksums |
| `PROVENANCE.md` | how the paper was made and what has not been done |

## Verification

```
pip install -r code/requirements.txt
make check      # exact rational, 50-digit mpmath, and boundary-scan checks
make c99        # GCC -O0 == -O2 == UBSan+ASan with FMA=0 and sabotage selftest
make figures    # redraws all three figures
make pdf        # compiles the paper and intro PDFs with mdtexpdf
make lean       # needs elan; downloads Mathlib cache and builds Lean 4 project
```

The Lean 4 project (`lean/`) build succeeds (with Mathlib manifest/import and unused-binder warnings), with zero `sorry`, zero `native_decide`, and standard axioms (`[propext, Classical.choice, Quot.sound]`) across all eight audited theorems in `lean/Challenge.lean` and `lean/AxiomsCheck.lean`, verified by `leanchecker`. The zero-libm C99 certifier (`code/certify_tree_doublestar.c`) passes `-std=c99 -ffp-contract=off -mno-fma -fno-builtin` across GCC 13.3 and GCC 15.2 with `FMA=0` and byte-identical SHA-256 outputs across `-O0`, `-O2`, and `UBSan+ASan`.

## Cite as

Michaël Perreault, *Upper-Regime Minimax Green's Diagonals on Grounded Trees and Reverse-Degree Activation on Adjacent Double-Stars*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The accompanying code and Lean project are licensed under the MIT License (`LICENSE`).

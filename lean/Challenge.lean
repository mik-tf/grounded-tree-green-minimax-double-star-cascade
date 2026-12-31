import Mathlib

namespace TreeGreenDoublestar

open Finset

noncomputable section

def treeDeg {V : Type*} [Fintype V] (adj : V → V → Bool) (u : V) : ℕ :=
  (Finset.univ.filter (fun w => adj u w = true)).card

def treeLkEntry {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (t : ℝ) (u w : V) : ℝ :=
  if u = w then 1 + ((treeDeg adj u : ℝ) - 1) * t ^ 2
  else if adj u w = true then -t
  else 0

def treeMultiplier {V : Type*} [Fintype V] (adj : V → V → Bool) (r : ℝ) (u : V) : ℝ :=
  (1 - ((treeDeg adj u : ℝ) - 1) * r ^ 2) / (1 + r ^ 2)

structure TreeMetric {V : Type*} [Fintype V] (adj : V → V → Bool) (dist : V → V → ℕ) : Prop where
  dist_self : ∀ u : V, dist u u = 0
  adj_symm : ∀ u w : V, adj u w = true → adj w u = true
  adj_irrefl : ∀ u : V, adj u u = false
  adj_dist_one : ∀ u w : V, adj u w = true → dist u w = 1
  step_down : ∀ u v : V, u ≠ v →
    ∃! p : V, adj u p = true ∧ dist p v + 1 = dist u v
  neighbor_dist : ∀ u v w : V, u ≠ v → adj u w = true →
    dist w v + 1 = dist u v ∨ dist w v = dist u v + 1

theorem tree_multiplier_positivity (d : ℕ) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hd : 3 ≤ d → r ≤ 1 / ((d : ℝ) - 1)) :
    0 < (1 - ((d : ℝ) - 1) * r ^ 2) / (1 + r ^ 2) := by
  sorry

theorem tree_kernel_inverse {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (dist : V → V → ℕ) (htree : TreeMetric adj dist)
    (t : ℝ) (u v : V) :
    ∑ w : V, treeLkEntry adj t u w * t ^ (dist w v) =
      if u = v then 1 - t ^ 2 else 0 := by
  sorry

theorem tree_multiplier_telescoping {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (dist : V → V → ℕ) (htree : TreeMetric adj dist)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (v : V) :
    ∑ u : V, treeMultiplier adj r u * r ^ (2 * dist u v) = 1 := by
  sorry

theorem variational_minimax_with_slack (N : ℕ) (b w w_star : Fin N → ℝ)
    (A A_star G G_star : Fin N → Fin N → ℝ) (S M_val : ℝ)
    (hb_nonneg : ∀ i, 0 ≤ b i)
    (hb_sum_pos : 0 < ∑ i, b i)
    (hA_symm : ∀ u v, A u v = A v u)
    (hA_psd : ∀ x : Fin N → ℝ, 0 ≤ ∑ u, ∑ v, x u * A u v * x v)
    (hAG : ∀ i j, ∑ m, A i m * G m j = if i = j then 1 else 0)
    (hA_diff : ∀ u v, A u v = A_star u v + if u = v then w u - w_star u else 0)
    (hAG_star : ∀ i j, ∑ m, A_star i m * G_star m j = if i = j then 1 else 0)
    (hG_star_symm : ∀ u v, G_star u v = G_star v u)
    (hG_star_diag : ∀ i, 0 < b i → G_star i i = S)
    (hquad_le : ∀ m, ∑ i, b i * (G_star i m) ^ 2 ≤ S ^ 2)
    (hslack : ∀ m, ∑ i, b i * (G_star i m) ^ 2 < S ^ 2 → w_star m = 0)
    (hw_nonneg : ∀ m, 0 ≤ w m)
    (hbudget : ∑ m, w m ≤ ∑ m, w_star m)
    (hM : ∀ i, G i i ≤ M_val) :
    S ≤ M_val := by
  sorry

theorem double_star_clique_ineq (k : ℕ) (hk : 1 ≤ k) (q : ℝ) :
    (1 + (k : ℝ) * q) ^ 2 ≤ ((k : ℝ) + 1) * (1 + (k : ℝ) * q ^ 2) := by
  sorry

theorem double_star_x_and_r2_ordering (k l : ℕ) (hk : l < k) (hl : 3 ≤ l)
    (r x : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hx0 : 0 < x) (hx1 : x < 1)
    (hcoup : x * ((k : ℝ) + 1 - (k : ℝ) * x) = (r / (1 - r ^ 2)) * ((k : ℝ) + 1) * (1 - x)) :
    (1 / (k : ℝ) < r → r < x) ∧
    (x < r / (1 - r ^ 2)) ∧
    (1 / (k : ℝ) < r → 1 < x * ((k : ℝ) + 1 - (k : ℝ) * x)) ∧
    (1 / (k : ℝ) ≤ r → r ≤ 1 / (l : ℝ) →
      0 < 1 / (1 + (k : ℝ) * (x / ((k : ℝ) + 1 - (k : ℝ) * x)) ^ 2) - (l : ℝ) * r ^ 2 / (1 + r ^ 2)) ∧
    (1 / (k : ℝ) ≤ r → r ≤ 1 / (l : ℝ) →
      1 / x + (l : ℝ) * r - (l : ℝ) - 1 = 0 →
      1 / (k : ℝ) < r ∧ r < 1 / (l : ℝ)) := by
  sorry

theorem edge_schur_ratio_bound (G_ii G_jj G_ij : ℝ) (hpos : 0 < G_ii)
    (hsq : G_ij ^ 2 + G_ij = G_ii * G_jj) :
    (G_ij / G_ii) + G_ii * (G_ij / G_ii) ^ 2 = G_jj := by
  sorry

theorem no_earlier_hub_activation (d : ℕ) (hd : 3 ≤ d) (r D w : ℝ) (t : Fin d → ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hD : D = r / (1 - r ^ 2)) (hw : 0 < w)
    (ht0 : ∀ i, 0 ≤ t i) (hschur : ∀ i, t i + D * (t i) ^ 2 ≤ D)
    (hrow : 1 / D = (d : ℝ) + w - ∑ i, t i) :
    (∀ i, t i ≤ r) ∧ r < 1 / ((d : ℝ) - 1) ∧ D < ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 2)) := by
  sorry

end

end TreeGreenDoublestar

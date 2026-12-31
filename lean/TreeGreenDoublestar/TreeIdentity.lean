import TreeGreenDoublestar.Defs

namespace TreeGreenDoublestar

open Finset

noncomputable section

theorem tree_multiplier_positivity (d : ℕ) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hd : 3 ≤ d → r ≤ 1 / ((d : ℝ) - 1)) :
    0 < (1 - ((d : ℝ) - 1) * r ^ 2) / (1 + r ^ 2) := by
  have hden : 0 < 1 + r ^ 2 := by positivity
  apply div_pos _ hden
  rcases le_or_gt d 2 with hd2 | hd3
  · have hdm : ((d : ℝ) - 1) ≤ 1 := by
      have : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
      linarith
    have hr2 : r ^ 2 < 1 := by nlinarith
    have hr2nn : 0 ≤ r ^ 2 := sq_nonneg r
    nlinarith
  · have hdr : r ≤ 1 / ((d : ℝ) - 1) := hd hd3
    have hdpos : 0 < (d : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      linarith
    have hmul : ((d : ℝ) - 1) * r ≤ 1 := by
      calc ((d : ℝ) - 1) * r ≤ ((d : ℝ) - 1) * (1 / ((d : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hdr hdpos.le
        _ = 1 := by field_simp [hdpos.ne']
    have hprod : ((d : ℝ) - 1) * r ^ 2 < 1 := by
      calc ((d : ℝ) - 1) * r ^ 2 = (((d : ℝ) - 1) * r) * r := by ring
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right hmul hr0.le
        _ = r := one_mul r
        _ < 1 := hr1
    linarith

private lemma sum_treeLkEntry_diag {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (dist : V → V → ℕ) (htree : TreeMetric adj dist)
    (t : ℝ) (u : V) :
    ∑ w : V, treeLkEntry adj t u w * t ^ (dist w u) = 1 - t ^ 2 := by
  let N : Finset V := Finset.univ.filter (fun w => adj u w = true)
  have huN : u ∉ N := by simp [N, htree.adj_irrefl u]
  have hsub : insert u N ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert huN]
    have hdeg : (N.card : ℝ) = (treeDeg adj u : ℝ) := by simp [N, treeDeg]
    have hself : treeLkEntry adj t u u * t ^ (dist u u) =
        1 + ((N.card : ℝ) - 1) * t ^ 2 := by
      simp [treeLkEntry, htree.dist_self u, hdeg]
    have hnbr : ∑ w ∈ N, treeLkEntry adj t u w * t ^ (dist w u) =
        -(N.card : ℝ) * t ^ 2 := by
      have hterm : ∀ w ∈ N, treeLkEntry adj t u w * t ^ (dist w u) = -t ^ 2 := by
        intro w hw
        have hwu : u ≠ w := by
          intro h
          subst h
          exact huN hw
        have hadj : adj u w = true := (Finset.mem_filter.mp hw).2
        have hdist : dist w u = 1 := htree.adj_dist_one w u (htree.adj_symm u w hadj)
        simp [treeLkEntry, hwu, hadj, hdist]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hself, hnbr]
    ring
  · intro w _ hwnot
    have hwu : u ≠ w := fun h => hwnot (by subst h; exact Finset.mem_insert_self u N)
    have hadj : adj u w ≠ true := by
      intro h
      exact hwnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩))
    simp [treeLkEntry, hwu, hadj]

private lemma sum_treeLkEntry_offdiag {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (dist : V → V → ℕ) (htree : TreeMetric adj dist)
    (t : ℝ) (u v : V) (huv : u ≠ v) :
    ∑ w : V, treeLkEntry adj t u w * t ^ (dist w v) = 0 := by
  let N : Finset V := Finset.univ.filter (fun w => adj u w = true)
  have huN : u ∉ N := by simp [N, htree.adj_irrefl u]
  have hsub : insert u N ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
  obtain ⟨p, ⟨hp_adj, hp_dist⟩, hp_uniq⟩ := htree.step_down u v huv
  have hpN : p ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_adj⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert huN, ← Finset.add_sum_erase N _ hpN]
    have hdeg : (N.card : ℝ) = (treeDeg adj u : ℝ) := by simp [N, treeDeg]
    have hself : treeLkEntry adj t u u * t ^ (dist u v) =
        (1 + ((N.card : ℝ) - 1) * t ^ 2) * t ^ (dist u v) := by
      simp [treeLkEntry, hdeg]
    have hp_ne : u ≠ p := fun h => by subst h; exact huN hpN
    have hp_term : treeLkEntry adj t u p * t ^ (dist p v) = -t ^ (dist u v) := by
      simp only [treeLkEntry, hp_ne, ↓reduceIte, hp_adj]
      rw [← hp_dist, pow_succ']
      ring
    have hrest : ∀ w ∈ N.erase p,
        treeLkEntry adj t u w * t ^ (dist w v) = -(t ^ 2 * t ^ (dist u v)) := by
      intro w hw
      have hwp : w ≠ p := (Finset.mem_erase.mp hw).1
      have hwN : w ∈ N := (Finset.mem_erase.mp hw).2
      have hwu : u ≠ w := fun h => by subst h; exact huN hwN
      have hadj : adj u w = true := (Finset.mem_filter.mp hwN).2
      have hcases := htree.neighbor_dist u v w huv hadj
      have hw_dist : dist w v = dist u v + 1 := by
        rcases hcases with h1 | h2
        · exfalso
          exact hwp (hp_uniq w ⟨hadj, h1⟩)
        · exact h2
      simp [treeLkEntry, hwu, hadj, hw_dist, pow_succ]
      ring
    rw [hself, hp_term, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((N.erase p).card : ℝ) = (N.card : ℝ) - 1 := by
      have h1 : 1 ≤ N.card := Finset.card_pos.mpr ⟨p, hpN⟩
      rw [Finset.card_erase_of_mem hpN, Nat.cast_sub h1]
      norm_num
    rw [hcard]
    ring
  · intro w _ hwnot
    have hwu : u ≠ w := fun h => hwnot (by subst h; exact Finset.mem_insert_self u N)
    have hadj : adj u w ≠ true := by
      intro h
      exact hwnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩))
    simp [treeLkEntry, hwu, hadj]

theorem tree_kernel_inverse {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (dist : V → V → ℕ) (htree : TreeMetric adj dist)
    (t : ℝ) (u v : V) :
    ∑ w : V, treeLkEntry adj t u w * t ^ (dist w v) =
      if u = v then 1 - t ^ 2 else 0 := by
  split_ifs with h
  · subst h
    exact sum_treeLkEntry_diag adj dist htree t u
  · exact sum_treeLkEntry_offdiag adj dist htree t u v h

private lemma col_sum_treeLkEntry {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (dist : V → V → ℕ) (htree : TreeMetric adj dist)
    (t : ℝ) (w : V) :
    ∑ u : V, treeLkEntry adj t u w = (1 - t) * (1 - ((treeDeg adj w : ℝ) - 1) * t) := by
  let N : Finset V := Finset.univ.filter (fun u => adj w u = true)
  have hwN : w ∉ N := by simp [N, htree.adj_irrefl w]
  have hsub : insert w N ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert hwN]
    have hdeg : (N.card : ℝ) = (treeDeg adj w : ℝ) := by simp [N, treeDeg]
    have hself : treeLkEntry adj t w w = 1 + ((N.card : ℝ) - 1) * t ^ 2 := by
      simp [treeLkEntry, hdeg]
    have hnbr : ∑ u ∈ N, treeLkEntry adj t u w = -(N.card : ℝ) * t := by
      have hterm : ∀ u ∈ N, treeLkEntry adj t u w = -t := by
        intro u hu
        have huw : u ≠ w := fun h => by subst h; exact hwN hu
        have hadj : adj u w = true := htree.adj_symm w u (Finset.mem_filter.mp hu).2
        simp [treeLkEntry, huw, hadj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hself, hnbr, hdeg]
    ring
  · intro u _ hunot
    have huw : u ≠ w := fun h => hunot (by rw [h]; exact Finset.mem_insert_self w N)
    have hadj : adj w u ≠ true := by
      intro h
      exact hunot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩))
    have hadj2 : adj u w ≠ true := fun h => hadj (htree.adj_symm u w h)
    simp [treeLkEntry, huw, hadj2]

theorem tree_multiplier_telescoping {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (dist : V → V → ℕ) (htree : TreeMetric adj dist)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (v : V) :
    ∑ u : V, treeMultiplier adj r u * r ^ (2 * dist u v) = 1 := by
  have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  have h1pr2 : 1 + r ^ 2 ≠ 0 := by positivity
  have hrow : ∑ u : V, ∑ w : V, treeLkEntry adj (r ^ 2) u w * (r ^ 2) ^ (dist w v) =
      1 - r ^ 4 := by
    have hfn : ∀ u : V, ∑ w : V, treeLkEntry adj (r ^ 2) u w * (r ^ 2) ^ (dist w v) =
        if u = v then 1 - (r ^ 2) ^ 2 else 0 :=
      fun u => tree_kernel_inverse adj dist htree (r ^ 2) u v
    rw [Finset.sum_congr rfl (fun u _ => hfn u)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hswap : ∑ u : V, ∑ w : V, treeLkEntry adj (r ^ 2) u w * (r ^ 2) ^ (dist w v) =
      (1 - r ^ 2) * (1 + r ^ 2) *
        ∑ w : V, treeMultiplier adj r w * r ^ (2 * dist w v) := by
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.sum_mul, col_sum_treeLkEntry adj dist htree (r ^ 2) w]
    have hpow : (r ^ 2) ^ (dist w v) = r ^ (2 * dist w v) := by
      rw [← pow_mul]
    rw [hpow]
    simp only [treeMultiplier]
    field_simp [h1pr2]
  rw [hswap] at hrow
  have hprod_ne : (1 - r ^ 2) * (1 + r ^ 2) ≠ 0 := mul_ne_zero h1r2 h1pr2
  apply mul_left_cancel₀ hprod_ne
  rw [mul_one]
  calc (1 - r ^ 2) * (1 + r ^ 2) * ∑ u : V, treeMultiplier adj r u * r ^ (2 * dist u v)
      = 1 - r ^ 4 := hrow
    _ = (1 - r ^ 2) * (1 + r ^ 2) := by ring

end

end TreeGreenDoublestar

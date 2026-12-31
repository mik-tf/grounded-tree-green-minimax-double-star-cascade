import Mathlib

namespace TreeGreenDoublestar

open Finset

noncomputable section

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
  let D : Fin N → ℝ := fun m => w m - w_star m
  have hpoint : ∀ i : Fin N, G_star i i - ∑ m, D m * (G_star i m) ^ 2 ≤ G i i := by
    intro i
    let z : Fin N → ℝ := fun u => G_star u i - G u i
    have hpsd := hA_psd z
    have hAz : ∀ u : Fin N, ∑ v, A u v * z v = D u * G_star u i := by
      intro u
      have h1 : ∑ v, A u v * G_star v i =
          (if u = i then 1 else 0) + D u * G_star u i := by
        have hsplit : ∑ v, A u v * G_star v i =
            ∑ v, (A_star u v * G_star v i +
              (if u = v then D u else 0) * G_star v i) := by
          apply Finset.sum_congr rfl
          intro v _
          rw [hA_diff u v]
          split_ifs <;> ring
        rw [hsplit, Finset.sum_add_distrib, hAG_star u i]
        congr 1
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      calc ∑ v, A u v * z v
          = ∑ v, (A u v * G_star v i - A u v * G v i) := by
              apply Finset.sum_congr rfl
              intro v _
              simp only [z]
              ring
        _ = (∑ v, A u v * G_star v i) - (∑ v, A u v * G v i) := by
              rw [Finset.sum_sub_distrib]
        _ = ((if u = i then 1 else 0) + D u * G_star u i) - (if u = i then 1 else 0) := by
              rw [h1, hAG u i]
        _ = D u * G_star u i := by ring
    have hquad_exp : ∑ u, ∑ v, z u * A u v * z v =
        G i i - G_star i i + ∑ u, D u * (G_star i u) ^ 2 := by
      have h_lhs : ∑ u, ∑ v, z u * A u v * z v =
          ∑ u, z u * (∑ v, A u v * z v) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
      rw [h_lhs]
      have hterm : ∑ u, z u * (∑ v, A u v * z v) =
          ∑ u, (G_star u i * (D u * G_star u i) - G u i * (D u * G_star u i)) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [hAz u]
        simp only [z]
        ring
      rw [hterm, Finset.sum_sub_distrib]
      have hG_cancel : ∑ u, G u i * (D u * G_star u i) = G_star i i - G i i := by
        have hstep : ∑ u, G u i * (D u * G_star u i) =
            ∑ u, G u i * (∑ v, A u v * z v) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [hAz u]
        rw [hstep]
        have hcomm : ∑ u, G u i * ∑ v, A u v * z v =
            ∑ v, (∑ u, A v u * G u i) * z v := by
          have h1 : ∑ u, G u i * ∑ v, A u v * z v =
              ∑ u, ∑ v, G u i * (A u v * z v) := by
            apply Finset.sum_congr rfl
            intro u _
            rw [Finset.mul_sum]
          rw [h1, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro u _
          rw [hA_symm u v]
          ring
        rw [hcomm]
        have hsum_z : ∑ v, (∑ u, A v u * G u i) * z v = z i := by
          have hterm2 : ∀ v : Fin N, (∑ u, A v u * G u i) * z v =
              if v = i then z i else 0 := by
            intro v
            rw [hAG v i]
            split_ifs with hvi
            · subst hvi; ring
            · ring
          rw [Finset.sum_congr rfl (fun v _ => hterm2 v)]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum_z]
      rw [hG_cancel]
      have hsym_sq : ∑ u, G_star u i * (D u * G_star u i) =
          ∑ u, D u * (G_star i u) ^ 2 := by
        apply Finset.sum_congr rfl
        intro u _
        rw [hG_star_symm u i]
        ring
      rw [hsym_sq]
      ring
    linarith
  have hsum_b : ∑ i, b i * (G_star i i - ∑ m, D m * (G_star i m) ^ 2) ≤
      ∑ i, b i * G i i := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hpoint i) (hb_nonneg i)
  have hlhs1 : ∑ i, b i * G_star i i = (∑ i, b i) * S := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rcases eq_or_lt_of_le (hb_nonneg i) with hb0 | hbpos
    · rw [← hb0]; ring
    · rw [hG_star_diag i hbpos]
  have hlhs2 : ∑ i, b i * ∑ m, D m * (G_star i m) ^ 2 =
      ∑ m, D m * ∑ i, b i * (G_star i m) ^ 2 := by
    have h1 : ∑ i, b i * ∑ m, D m * (G_star i m) ^ 2 =
        ∑ i, ∑ m, b i * (D m * (G_star i m) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hslack_sum : ∑ m, D m * ∑ i, b i * (G_star i m) ^ 2 ≤ S ^ 2 * ∑ m, D m := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    rcases eq_or_lt_of_le (hquad_le m) with hqeq | hqlt
    · rw [hqeq]; ring_nf; rfl
    · have hws0 : w_star m = 0 := hslack m hqlt
      have hDm : 0 ≤ D m := by simp only [D, hws0, sub_zero]; exact hw_nonneg m
      have hle := mul_le_mul_of_nonneg_left (le_of_lt hqlt) hDm
      linarith
  have hD_le : ∑ m, D m ≤ 0 := by
    simp only [D, Finset.sum_sub_distrib]
    linarith
  have hS2_nonneg : 0 ≤ S ^ 2 := sq_nonneg S
  have hquad_nonpos : ∑ m, D m * ∑ i, b i * (G_star i m) ^ 2 ≤ 0 := by
    have hmul : S ^ 2 * ∑ m, D m ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hS2_nonneg hD_le
    linarith
  have hrhs : ∑ i, b i * G i i ≤ (∑ i, b i) * M_val := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hM i) (hb_nonneg i)
  have hcomb : (∑ i, b i) * S ≤ (∑ i, b i) * M_val := by
    have hsub_eq : ∑ i, b i * (G_star i i - ∑ m, D m * (G_star i m) ^ 2) =
        (∑ i, b i) * S - ∑ m, D m * ∑ i, b i * (G_star i m) ^ 2 := by
      have hsplit : ∑ i, b i * (G_star i i - ∑ m, D m * (G_star i m) ^ 2) =
          (∑ i, b i * G_star i i) - ∑ i, b i * ∑ m, D m * (G_star i m) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsplit, hlhs1, hlhs2]
    linarith
  exact le_of_mul_le_mul_left hcomb hb_sum_pos

end

end TreeGreenDoublestar

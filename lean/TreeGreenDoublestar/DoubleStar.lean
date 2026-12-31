import Mathlib

namespace TreeGreenDoublestar

open Finset

noncomputable section

theorem double_star_clique_ineq (k : ℕ) (_hk : 1 ≤ k) (q : ℝ) :
    (1 + (k : ℝ) * q) ^ 2 ≤ ((k : ℝ) + 1) * (1 + (k : ℝ) * q ^ 2) := by
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsq : 0 ≤ (k : ℝ) * (1 - q) ^ 2 := mul_nonneg hk_nonneg (sq_nonneg (1 - q))
  linarith

private lemma coup_clear {k : ℕ} {r x : ℝ} (h1mr2 : 1 - r ^ 2 ≠ 0)
    (hcoup : x * ((k : ℝ) + 1 - (k : ℝ) * x) = (r / (1 - r ^ 2)) * ((k : ℝ) + 1) * (1 - x)) :
    x * ((k : ℝ) + 1 - (k : ℝ) * x) * (1 - r ^ 2) = r * ((k : ℝ) + 1) * (1 - x) := by
  rw [hcoup]
  field_simp [h1mr2]

private lemma ds_r_lt_x {k : ℕ} (hk_pos : (0 : ℝ) < k) {r x : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hx0 : 0 < x) (hx1 : x < 1)
    (hkr : 1 / (k : ℝ) < r)
    (hcoup_clr : x * ((k : ℝ) + 1 - (k : ℝ) * x) * (1 - r ^ 2) = r * ((k : ℝ) + 1) * (1 - x)) :
    r < x := by
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hkr1 : 1 < (k : ℝ) * r := by
    have := mul_lt_mul_of_pos_left hkr hk_pos
    rwa [mul_one_div_cancel hk_pos.ne'] at this
  by_contra hle
  push Not at hle
  have h1mr : 0 < 1 - r := by linarith
  have hpoly_num : 0 < r * ((k : ℝ) + 1) * (1 - r) - r * ((k : ℝ) + 1 - (k : ℝ) * r) * (1 - r ^ 2) := by
    have hfac : r * ((k : ℝ) + 1) * (1 - r) - r * ((k : ℝ) + 1 - (k : ℝ) * r) * (1 - r ^ 2) =
        r ^ 2 * ((k : ℝ) * r - 1) * (1 - r) := by ring
    rw [hfac]
    positivity
  have hdiff : (r * ((k : ℝ) + 1) * (1 - r) - r * ((k : ℝ) + 1 - (k : ℝ) * r) * (1 - r ^ 2)) -
      (r * ((k : ℝ) + 1) * (1 - x) - x * ((k : ℝ) + 1 - (k : ℝ) * x) * (1 - r ^ 2)) =
      -(r - x) * (((k : ℝ) + 1) * (1 - r ^ 2 + r) - (k : ℝ) * (r + x) * (1 - r ^ 2)) := by
    ring
  have h2r : 2 * r * (1 - r ^ 2) < 1 - r ^ 2 + r := by
    have hpos1 : 0 < (1 - r) * (1 - r ^ 2) + r ^ 3 := by positivity
    linarith
  have hrx2 : (r + x) * (1 - r ^ 2) ≤ 2 * r * (1 - r ^ 2) := by nlinarith
  have hslope : 0 < ((k : ℝ) + 1) * (1 - r ^ 2 + r) - (k : ℝ) * (r + x) * (1 - r ^ 2) := by
    have h1 : (k : ℝ) * (r + x) * (1 - r ^ 2) ≤ (k : ℝ) * (2 * r * (1 - r ^ 2)) := by
      calc (k : ℝ) * (r + x) * (1 - r ^ 2) = (k : ℝ) * ((r + x) * (1 - r ^ 2)) := mul_assoc _ _ _
        _ ≤ (k : ℝ) * (2 * r * (1 - r ^ 2)) := mul_le_mul_of_nonneg_left hrx2 hk_pos.le
    have h2 : (k : ℝ) * (2 * r * (1 - r ^ 2)) ≤ (k : ℝ) * (1 - r ^ 2 + r) := by
      exact mul_le_mul_of_nonneg_left h2r.le hk_pos.le
    have h3 : 0 < 1 - r ^ 2 + r := by positivity
    linarith
  have hprod_nonneg : 0 ≤ (r - x) * (((k : ℝ) + 1) * (1 - r ^ 2 + r) - (k : ℝ) * (r + x) * (1 - r ^ 2)) :=
    mul_nonneg (by linarith) hslope.le
  linarith

private lemma ds_x_lt_S {k : ℕ} (_hk_pos : (0 : ℝ) < k) {r x : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hx0 : 0 < x) (hx1 : x < 1)
    (hcoup_clr : x * ((k : ℝ) + 1 - (k : ℝ) * x) * (1 - r ^ 2) = r * ((k : ℝ) + 1) * (1 - x)) :
    x < r / (1 - r ^ 2) := by
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hkx_pos : 0 < (k : ℝ) + 1 - (k : ℝ) * x := by nlinarith
  have hcmp : ((k : ℝ) + 1) * (1 - x) < (k : ℝ) + 1 - (k : ℝ) * x := by nlinarith
  have hprod : x * ((k : ℝ) + 1 - (k : ℝ) * x) * (1 - r ^ 2) <
      r * ((k : ℝ) + 1 - (k : ℝ) * x) := by
    rw [hcoup_clr]
    nlinarith
  rw [lt_div_iff₀ h1mr2]
  have hfact : r * ((k : ℝ) + 1 - (k : ℝ) * x) - x * (1 - r ^ 2) * ((k : ℝ) + 1 - (k : ℝ) * x) =
      (r - x * (1 - r ^ 2)) * ((k : ℝ) + 1 - (k : ℝ) * x) := by ring
  have hdiff_pos : 0 < (r - x * (1 - r ^ 2)) * ((k : ℝ) + 1 - (k : ℝ) * x) := by linarith
  have hsub_pos : 0 < r - x * (1 - r ^ 2) := pos_of_mul_pos_left hdiff_pos hkx_pos.le
  linarith

private lemma ds_bB_pos {k l : ℕ} (hk4 : (4 : ℝ) ≤ k) (hl3 : (3 : ℝ) ≤ l) {r x : ℝ}
    (hr0 : 0 < r) (hrl : r ≤ 1 / (l : ℝ)) (hx0 : 0 < x)
    (hx_lt_S : x < r / (1 - r ^ 2)) :
    0 < 1 / (1 + (k : ℝ) * (x / ((k : ℝ) + 1 - (k : ℝ) * x)) ^ 2) - (l : ℝ) * r ^ 2 / (1 + r ^ 2) := by
  have hk_pos : (0 : ℝ) < k := by linarith
  have hl_pos : (0 : ℝ) < l := by linarith
  have hlr : (l : ℝ) * r ≤ 1 := by
    calc (l : ℝ) * r ≤ (l : ℝ) * (1 / (l : ℝ)) := mul_le_mul_of_nonneg_left hrl hl_pos.le
      _ = 1 := by field_simp [hl_pos.ne']
  have hr_le_third : r ≤ 1 / 3 := by
    have : 1 / (l : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hl3
    linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hS_le : r / (1 - r ^ 2) ≤ 3 / 8 := by
    rw [div_le_iff₀ h1mr2]
    nlinarith
  have hx_lt : x < 3 / 8 := lt_of_lt_of_le hx_lt_S hS_le
  have hkx_pos : 0 < (k : ℝ) + 1 - (k : ℝ) * x := by nlinarith
  have hden_ge : 5 * (k : ℝ) + 8 < 8 * ((k : ℝ) + 1 - (k : ℝ) * x) := by nlinarith
  let q := x / ((k : ℝ) + 1 - (k : ℝ) * x)
  have hq_nonneg : 0 ≤ q := div_nonneg hx0.le hkx_pos.le
  have hq_lt : q < 3 / (5 * (k : ℝ) + 8) := by
    change x / ((k : ℝ) + 1 - (k : ℝ) * x) < 3 / (5 * (k : ℝ) + 8)
    rw [div_lt_div_iff₀ hkx_pos (by linarith)]
    nlinarith
  have hkq2_lt : (k : ℝ) * q ^ 2 < 1 / 10 := by
    have hq2 : q ^ 2 < (3 / (5 * (k : ℝ) + 8)) ^ 2 := sq_lt_sq' (by linarith) hq_lt
    have hk_q2 : (k : ℝ) * q ^ 2 < (k : ℝ) * (3 / (5 * (k : ℝ) + 8)) ^ 2 :=
      mul_lt_mul_of_pos_left hq2 hk_pos
    have hbound : (k : ℝ) * (3 / (5 * (k : ℝ) + 8)) ^ 2 ≤ 1 / 10 := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hC_gt : 10 / 11 < 1 / (1 + (k : ℝ) * q ^ 2) := by
    have hden_q : 0 < 1 + (k : ℝ) * q ^ 2 := by positivity
    rw [div_lt_div_iff₀ (by norm_num) hden_q]
    linarith
  have hlr2_le : (l : ℝ) * r ^ 2 / (1 + r ^ 2) ≤ 3 / 10 := by
    have h1pr2 : 0 < 1 + r ^ 2 := by positivity
    rw [div_le_iff₀ h1pr2]
    have hlrr : (l : ℝ) * r ^ 2 ≤ r := by
      calc (l : ℝ) * r ^ 2 = ((l : ℝ) * r) * r := by ring
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right hlr hr0.le
        _ = r := one_mul r
    nlinarith
  change 0 < 1 / (1 + (k : ℝ) * q ^ 2) - (l : ℝ) * r ^ 2 / (1 + r ^ 2)
  linarith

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
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by
    have : 4 ≤ k := by omega
    exact_mod_cast this
  have hl3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := by linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hcoup_clr := coup_clear h1mr2.ne' hcoup
  have hr_lt_x : 1 / (k : ℝ) < r → r < x :=
    fun hkr => ds_r_lt_x hk_pos hr0 hr1 hx0 hx1 hkr hcoup_clr
  have hx_lt_S : x < r / (1 - r ^ 2) :=
    ds_x_lt_S hk_pos hr0 hr1 hx0 hx1 hcoup_clr
  have hGHH_ratio : 1 / (k : ℝ) < r → 1 < x * ((k : ℝ) + 1 - (k : ℝ) * x) := by
    intro hkr
    have hrx : r < x := hr_lt_x hkr
    have hkx1 : 1 < (k : ℝ) * x := by
      have : 1 < (k : ℝ) * r := by
        have := mul_lt_mul_of_pos_left hkr hk_pos
        rwa [mul_one_div_cancel hk_pos.ne'] at this
      nlinarith
    have hfac : x * ((k : ℝ) + 1 - (k : ℝ) * x) - 1 = ((k : ℝ) * x - 1) * (1 - x) := by ring
    nlinarith
  have hbB_pos : 1 / (k : ℝ) ≤ r → r ≤ 1 / (l : ℝ) →
      0 < 1 / (1 + (k : ℝ) * (x / ((k : ℝ) + 1 - (k : ℝ) * x)) ^ 2) - (l : ℝ) * r ^ 2 / (1 + r ^ 2) :=
    fun _ hrl => ds_bB_pos hk4 hl3 hr0 hrl hx0 hx_lt_S
  have hr2_ord : 1 / (k : ℝ) ≤ r → r ≤ 1 / (l : ℝ) →
      1 / x + (l : ℝ) * r - (l : ℝ) - 1 = 0 →
      1 / (k : ℝ) < r ∧ r < 1 / (l : ℝ) := by
    intro hkr hrl hwB
    have hne_k : r ≠ 1 / (k : ℝ) := by
      intro heq
      rw [heq] at hcoup_clr hwB
      have h_at_k : (1 / (k : ℝ)) * ((k : ℝ) + 1 - (k : ℝ) * (1 / (k : ℝ))) * (1 - (1 / (k : ℝ)) ^ 2) =
          (1 / (k : ℝ)) * ((k : ℝ) + 1) * (1 - 1 / (k : ℝ)) := by
        field_simp [hk_pos.ne']
        ring
      have hdiff_k : (x - 1 / (k : ℝ)) * (((k : ℝ) * (x + 1 / (k : ℝ)) - ((k : ℝ) + 1)) *
          (1 - (1 / (k : ℝ)) ^ 2) - ((k : ℝ) + 1) * (1 / (k : ℝ))) = 0 := by
        linear_combination -hcoup_clr + h_at_k
      have hkx_lt : (k : ℝ) * x < (k : ℝ) := by nlinarith
      have hkk : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp [hk_pos.ne']
      have hlin_neg : (k : ℝ) * (x + 1 / (k : ℝ)) - ((k : ℝ) + 1) < 0 := by linarith
      have h1mk2_pos : 0 < 1 - (1 / (k : ℝ)) ^ 2 := by
        have : 1 / (k : ℝ) < 1 := by rw [div_lt_one hk_pos]; linarith
        nlinarith
      have hkl_pos : 0 < ((k : ℝ) + 1) * (1 / (k : ℝ)) := by positivity
      have hfac_neg : ((k : ℝ) * (x + 1 / (k : ℝ)) - ((k : ℝ) + 1)) *
          (1 - (1 / (k : ℝ)) ^ 2) - ((k : ℝ) + 1) * (1 / (k : ℝ)) < 0 := by
        have hm := mul_neg_of_neg_of_pos hlin_neg h1mk2_pos
        linarith
      have hxk : x = 1 / (k : ℝ) := by
        rcases mul_eq_zero.mp hdiff_k with h1 | h2
        · linarith
        · linarith
      rw [hxk, one_div_one_div] at hwB
      have hkl : (k : ℝ) ≥ (l : ℝ) + 1 := by
        have : l + 1 ≤ k := hk
        exact_mod_cast this
      have hlr_pos : 0 < (l : ℝ) * (1 / (k : ℝ)) := by positivity
      linarith
    have hne_l : r ≠ 1 / (l : ℝ) := by
      intro heq
      have hkl_lt : 1 / (k : ℝ) < 1 / (l : ℝ) :=
        one_div_lt_one_div_of_lt hl_pos (by exact_mod_cast hk)
      have hr_gt_k : 1 / (k : ℝ) < r := by rw [heq]; exact hkl_lt
      have hrx : r < x := hr_lt_x hr_gt_k
      have h1x_lt : 1 / x < (l : ℝ) := by
        rw [heq] at hrx
        calc 1 / x < 1 / (1 / (l : ℝ)) := one_div_lt_one_div_of_lt (by positivity) hrx
          _ = (l : ℝ) := one_div_one_div (l : ℝ)
      have hlr_eq : (l : ℝ) * r = 1 := by rw [heq]; field_simp [hl_pos.ne']
      linarith
    exact ⟨lt_of_le_of_ne hkr (Ne.symm hne_k), lt_of_le_of_ne hrl hne_l⟩
  exact ⟨hr_lt_x, hx_lt_S, hGHH_ratio, hbB_pos, hr2_ord⟩

theorem edge_schur_ratio_bound (G_ii G_jj G_ij : ℝ) (hpos : 0 < G_ii)
    (hsq : G_ij ^ 2 + G_ij = G_ii * G_jj) :
    (G_ij / G_ii) + G_ii * (G_ij / G_ii) ^ 2 = G_jj := by
  field_simp [hpos.ne']
  linear_combination hsq

theorem no_earlier_hub_activation (d : ℕ) (hd : 3 ≤ d) (r D w : ℝ) (t : Fin d → ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hD : D = r / (1 - r ^ 2)) (hw : 0 < w)
    (ht0 : ∀ i, 0 ≤ t i) (hschur : ∀ i, t i + D * (t i) ^ 2 ≤ D)
    (hrow : 1 / D = (d : ℝ) + w - ∑ i, t i) :
    (∀ i, t i ≤ r) ∧ r < 1 / ((d : ℝ) - 1) ∧ D < ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 2)) := by
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hD_pos : 0 < D := by rw [hD]; exact div_pos hr0 h1mr2
  have hDr : D * (1 - r ^ 2) = r := by rw [hD]; field_simp [h1mr2.ne']
  have ht_le : ∀ i, t i ≤ r := by
    intro i
    have hfac : (t i - r) * (1 + D * (t i + r)) = t i + D * (t i) ^ 2 - D := by
      nlinarith [hDr]
    have hneg : (t i - r) * (1 + D * (t i + r)) ≤ 0 := by linarith [hschur i]
    have hpos : 0 < 1 + D * (t i + r) := by nlinarith [ht0 i]
    have hsub : t i - r ≤ 0 := nonpos_of_mul_nonpos_left hneg hpos
    linarith
  have hsum_le : ∑ i, t i ≤ (d : ℝ) * r := by
    have h1 : ∑ i : Fin d, t i ≤ ∑ _i : Fin d, r := Finset.sum_le_sum (fun i _ => ht_le i)
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have h1D : 1 / D = (1 - r ^ 2) / r := by rw [hD]; field_simp [hr0.ne', h1mr2.ne']
  have hstrict : (1 - r ^ 2) / r > (d : ℝ) * (1 - r) := by
    have : 1 / D ≥ (d : ℝ) + w - (d : ℝ) * r := by linarith
    rw [h1D] at this
    linarith
  have h1mr : 0 < 1 - r := by linarith
  have hmul : 1 - r ^ 2 > (d : ℝ) * r * (1 - r) := by
    have := mul_lt_mul_of_pos_right hstrict hr0
    rw [div_mul_cancel₀ _ hr0.ne'] at this
    linarith
  have hfac2 : (1 + r) * (1 - r) > (d : ℝ) * r * (1 - r) := by nlinarith
  have h1pr : 1 + r > (d : ℝ) * r := lt_of_mul_lt_mul_right hfac2 h1mr.le
  have hdm1 : 0 < (d : ℝ) - 1 := by linarith
  have hr_lt : r < 1 / ((d : ℝ) - 1) := by
    rw [lt_div_iff₀ hdm1]
    linarith
  have hdm2 : 0 < (d : ℝ) - 2 := by linarith
  have hD_lt : D < ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 2)) := by
    rw [hD, div_lt_div_iff₀ h1mr2 (by positivity)]
    have hmul1 : ((d : ℝ) - 1) * r < 1 := by
      calc ((d : ℝ) - 1) * r < ((d : ℝ) - 1) * (1 / ((d : ℝ) - 1)) :=
            mul_lt_mul_of_pos_left hr_lt hdm1
        _ = 1 := by field_simp [hdm1.ne']
    have hsq : ((d : ℝ) - 1) ^ 2 * r ^ 2 < 1 := by
      have h0 : 0 ≤ ((d : ℝ) - 1) * r := mul_nonneg hdm1.le hr0.le
      nlinarith
    nlinarith
  exact ⟨ht_le, hr_lt, hD_lt⟩

end

end TreeGreenDoublestar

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

end

end TreeGreenDoublestar

import Mathlib

/-!
# Lower the upper bound 13.327 on the average coordination number of sphere packings

Source: https://arxiv.org/abs/2610.36675 (Bockhaus and Glazyrin, 2026)
Problem page: https://lefttosolve.com/chemistry/p/ball-packing-average-coordination-upper-bound
Credit: @nlhoahiep

A finite ball packing in `ℝ³` is a finite set of closed balls, of any radii, with pairwise disjoint interiors. If it has
`n` balls and `E` pairs of touching balls, its average coordination number is `2E / n`. Let `κ₃` be the supremum of
`2E / n` over all finite ball packings in `ℝ³`. The task is to prove `κ₃ ≤ B` for an explicit rational number
`B ≤ 13.326` (the published bound is `13.327`).

The packing is given by `n` centres `c i` and radii `r i > 0`. The interior of the closed ball of radius `r i > 0` about
`c i` is the open ball of the same radius, so the interiors are disjoint exactly when the open balls are. Disjoint
interiors make the `n` balls pairwise distinct. Two balls touch when the closed balls meet; `2E` is the number of
ordered pairs `(i, j)`, `i ≠ j`, of touching balls.
-/

namespace OMA.S_ball_packing_average_coordination_upper_bound

/-- Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `n` closed balls with centres `c` and radii `r` form a packing: positive radii, pairwise disjoint interiors. -/
def IsPacking {n : ℕ} (c : Fin n → E3) (r : Fin n → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j))

open scoped Classical in
/-- Twice the number of touching pairs: the ordered pairs `(i, j)`, `i ≠ j`, whose closed balls meet. -/
noncomputable def twiceContacts {n : ℕ} (c : Fin n → E3) (r : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ (Metric.closedBall (c p.1) (r p.1) ∩ Metric.closedBall (c p.2) (r p.2)).Nonempty).card

/-- Some rational `B ≤ 13.326` bounds the average coordination number of every finite ball packing in `ℝ³`:
`2E ≤ B n`. -/
theorem main : ∃ B : ℚ, B ≤ 13326 / 1000 ∧
    ∀ (n : ℕ) (c : Fin n → E3) (r : Fin n → ℝ), IsPacking c r → (twiceContacts c r : ℝ) ≤ B * n := by
  sorry

end OMA.S_ball_packing_average_coordination_upper_bound

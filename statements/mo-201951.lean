import Mathlib

/-!
# Least sum of perpendicular distances to a line versus least sum of squared distances
Source: https://mathoverflow.net/questions/201951
For a finite point set `p_1, ..., p_n` in `R^d` the asker compares a unit vector `s_1` minimising
`sum_i (‖p_i‖^2 - <p_i, s_1>^2)` (sum of squared perpendicular distances to the line `R s_1`, solved
by the top right singular vector) with a unit vector `s_2` minimising
`sum_i sqrt(‖p_i‖^2 - <p_i, s_2>^2)` (sum of perpendicular distances), and asks whether there is a
non-trivial bound on the difference of `s_1` and `s_2`.
The claim below answers this in the negative, in every dimension `d >= 2`: there is a set of
distinct points in `R^d` for which both objectives have minimisers on the unit sphere, and EVERY
minimiser `s_1` of the squared objective and EVERY minimiser `s_2` of the unsquared objective are
orthogonal (the lines are as far apart as two lines can be).
-/

namespace OMA.S_mo_201951

/-- Sum of squared perpendicular distances from the points `p i` to the line `R s`. -/
noncomputable def sqObj {d n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, (‖p i‖ ^ 2 - (inner ℝ (p i) s) ^ 2)

/-- Sum of perpendicular distances from the points `p i` to the line `R s`. -/
noncomputable def absObj {d n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, Real.sqrt (‖p i‖ ^ 2 - (inner ℝ (p i) s) ^ 2)

theorem main : ∀ d : ℕ, 2 ≤ d → ∃ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin d)),
    Function.Injective p ∧
    (∃ s₁ : EuclideanSpace ℝ (Fin d), ‖s₁‖ = 1 ∧
      ∀ s : EuclideanSpace ℝ (Fin d), ‖s‖ = 1 → sqObj p s₁ ≤ sqObj p s) ∧
    (∃ s₂ : EuclideanSpace ℝ (Fin d), ‖s₂‖ = 1 ∧
      ∀ s : EuclideanSpace ℝ (Fin d), ‖s‖ = 1 → absObj p s₂ ≤ absObj p s) ∧
    ∀ s₁ s₂ : EuclideanSpace ℝ (Fin d), ‖s₁‖ = 1 → ‖s₂‖ = 1 →
      (∀ s : EuclideanSpace ℝ (Fin d), ‖s‖ = 1 → sqObj p s₁ ≤ sqObj p s) →
      (∀ s : EuclideanSpace ℝ (Fin d), ‖s‖ = 1 → absObj p s₂ ≤ absObj p s) →
      inner ℝ s₁ s₂ = 0 := by
  sorry

end OMA.S_mo_201951

import Mathlib

/-!
# Finite differences for the asymmetric peak in MathOverflow 477605

Source: https://mathoverflow.net/questions/477605 (ACR).
Equation: https://i.sstatic.net/M4zf00pB.png
Formalization: thomasharvey94

For positive width and shape and nonzero skew, normalize the peak to unit
height at its location parameter and use the affine support coordinate
`u = 1 + (x-a₁) a₄ a₂^(-1/2-1/p)`, where `p = a₃`. On the support its
shape is `exp(-k |log u|^p)/u` for a positive constant k. This theorem
addresses location derivatives, relevant to a column of the LM Jacobian.
It also supplies an explicit edge bound for safely evaluating the support
cutoff. The question does not specify data, an initial iterate, or a
convergence criterion for a complete optimizer.
-/

namespace OMA.S_mo_477605

open Filter Topology

noncomputable def peak (k p u : ℝ) : ℝ :=
  if 0 < u then Real.exp (-k * |Real.log u| ^ p - Real.log u) else 0

theorem main : ∀ k : ℝ, 0 < k →
    (∀ p : ℝ, 1 < p → HasDerivAt (peak k p) (-1) 1) ∧
    (HasDerivWithinAt (peak k 1) (k - 1) (Set.Iic 1) 1 ∧
     HasDerivWithinAt (peak k 1) (-k - 1) (Set.Ici 1) 1 ∧
     ¬ DifferentiableAt ℝ (peak k 1) 1 ∧
     Tendsto (fun h : ℝ => (peak k 1 (1+h) - peak k 1 (1-h)) / (2*h))
       (𝓝[>] 0) (𝓝 (-1))) ∧
    (∀ p : ℝ, 0 < p → p < 1 → ¬ DifferentiableAt ℝ (peak k p) 1) ∧
    (∀ u : ℝ, 0 < u → u ≤ 1 → peak k 1 u = u ^ (k - 1)) ∧
    (∀ p m u : ℝ, 1 < p → 0 < u → u < 1 →
      m + 1 ≤ k * (-Real.log u) ^ (p - 1) → peak k p u ≤ u ^ m) := by
  sorry

end OMA.S_mo_477605

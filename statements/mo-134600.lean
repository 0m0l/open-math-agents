import Mathlib
/-! # Recovering completed zeta and xi from zeta derivatives
Source: https://mathoverflow.net/questions/134600

`Gammaℝ s = π^(-s/2) Γ(s/2)`. The two choices are the symmetrized zeta and Riemann xi weights. The logarithmic derivative of the weight is used instead of expanding it with the digamma function. The xi formula is stated away from the removable singularities 0 and 1.
-/
namespace OMA.S_mo_134600
noncomputable def weight (xi : Bool) (s : ℂ) : ℂ :=
  (if xi then s * (s - 1) / 2 else 1) * Complex.Gammaℝ s
noncomputable def completed (xi : Bool) (s : ℂ) : ℂ :=
  (if xi then s * (s - 1) / 2 else 1) * completedRiemannZeta s
theorem main : ∀ (xi : Bool) (s : ℂ),
    s ≠ 0 → s ≠ 1 →
    DifferentiableAt ℂ (weight xi) s →
    DifferentiableAt ℂ (weight xi) (1-s) →
    weight xi s ≠ 0 → weight xi (1-s) ≠ 0 →
    let D := deriv (weight xi) s / weight xi s + deriv (weight xi) (1-s) / weight xi (1-s)
    let N := weight xi s * deriv riemannZeta s + weight xi (1-s) * deriv riemannZeta (1-s)
    D ≠ 0 → completed xi s = -N / D ∧ (completed xi s = 0 ↔ N = 0) := by sorry
end OMA.S_mo_134600

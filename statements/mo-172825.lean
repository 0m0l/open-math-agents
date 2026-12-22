import Mathlib

/-!
# Existence of solutions of an ODE inequality system

Source: https://mathoverflow.net/questions/172825 (littlelittlelittle)
Credit: @MattGaiser

The question asks whether, for positive small epsilon and delta, there are real
functions satisfying the two displayed differential inequalities eventually,
with the stated super-Gaussian decay of u and positive limsup growth of w.
The theorem gives the negative answer for every positive epsilon and delta.
The functions are required to be twice differentiable on an eventual
half-line, and u is nonzero there so the quotients in the source are defined.
The limsup condition is expressed by a positive lower bound attained arbitrarily
far out. Big-O is taken at positive infinity. No sign is imposed on u or w.
-/

namespace OMA.S_mo_172825

open Set Filter Asymptotics

def GrowthCondition (w : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ R : ℝ, ∃ r : ℝ, R < r ∧
    η < |r ^ (-1-δ) * w r|

theorem main :
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ¬ ∃ (u w : ℝ → ℝ) (C R : ℝ),
        (∀ r > R, DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ (deriv u) r) ∧
        (∀ r > R, DifferentiableAt ℝ w r ∧ DifferentiableAt ℝ (deriv w) r) ∧
        (∀ r > R, u r ≠ 0) ∧
        (∀ r > R, -(deriv (deriv u) r) / u r + deriv (deriv w) r ≥ -C) ∧
        (∀ r > R, -(deriv (deriv u) r) / u r +
          (deriv u r / u r) * deriv w r ≥ -C) ∧
        u =O[atTop] (fun r : ℝ => Real.exp (-(r ^ (2+ε)))) ∧
        GrowthCondition w δ := by
  sorry

end OMA.S_mo_172825

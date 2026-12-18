import Mathlib

/-!
# The reciprocal of zeta under a finite-height Riemann hypothesis

Source: https://mathoverflow.net/questions/345245
Credit: @romechenko

The hypothesis restricts only zeros up to height T + 100. A concrete
quantitative answer is that the reciprocal grows more slowly than any
positive power of the height on either of the two lines in the question.
It is extended by zero at the pole.
-/

namespace OMA.S_mo_345245

def RiemannHypothesisUpTo (height : ℝ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
    |ρ.im| ≤ height → ρ.re = 1 / 2

noncomputable def inverseZeta (s : ℂ) : ℂ :=
  if s = 1 then 0 else (riemannZeta s)⁻¹

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ T : ℝ, 0 ≤ T → RiemannHypothesisUpTo (T + 100) →
        ∀ σ t : ℝ, (σ = 3 / 4 ∨ σ = 1) → |t| ≤ T →
          ‖inverseZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * (|t| + 3) ^ ε := by
  sorry

end OMA.S_mo_345245

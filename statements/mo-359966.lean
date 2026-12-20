import Mathlib

/-!
Title: Asymptotic behaviour of solutions to system of ODEs
Source: https://mathoverflow.net/questions/359966

This formalizes a concrete regular-singular counterexample: a nonzero constant
coupling matrix produces a logarithmic resonant term.
-/
namespace OMA.S_mo_359966

/-- A two-component first-order jet for the displayed second-order system. -/
noncomputable def regularSingularSystem (y₁ y₂ p₁ p₂ q₁ q₂ : ℝ → ℝ) (r : ℝ) : Prop :=
  -q₁ r - (1 / r) * p₁ r + (1 / r ^ 2) * y₁ r + y₂ r = 0 ∧
  -q₂ r - (1 / r) * p₂ r + (1 / r ^ 2) * y₂ r = 0

theorem main :
    ∃ (y₁ y₂ p₁ p₂ q₁ q₂ : ℝ → ℝ),
      y₁ = (fun r => r * Real.log r / 2) ∧
      y₂ = (fun r => 1 / r) ∧
      p₁ = (fun r => (Real.log r + 1) / 2) ∧
      p₂ = (fun r => -1 / r ^ 2) ∧
      q₁ = (fun r => 1 / (2 * r)) ∧
      q₂ = (fun r => 2 / r ^ 3) ∧
      (∀ r : ℝ, 0 < r →
        HasDerivAt y₁ (p₁ r) r ∧ HasDerivAt p₁ (q₁ r) r ∧
        HasDerivAt y₂ (p₂ r) r ∧ HasDerivAt p₂ (q₂ r) r ∧
        regularSingularSystem y₁ y₂ p₁ p₂ q₁ q₂ r) ∧
      (∀ M : ℝ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ M < |y₁ r / r|) := by
  sorry

end OMA.S_mo_359966

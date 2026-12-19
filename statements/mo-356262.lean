import Mathlib

/-! # Question on the center of universal enveloping algebra
https://mathoverflow.net/questions/356262

For the upper-left circle in U(2), test the degree-one central operator given
by scalar rotations. It does not descend even on restrictions of ambient
smooth functions. -/
namespace OMA.S_mo_356262
open scoped ContDiff
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
noncomputable def block (z : Circle) : M := Matrix.diagonal ![(z : ℂ), 1]
noncomputable def rotate (t : ℝ) (A : M) : M := Complex.exp ((t : ℂ) * Complex.I) • A

theorem main :
    (∀ A : M, ⁅Complex.I • (1 : M), A⁆ = 0) ∧
    ¬ ∃ D : (Circle → ℂ) → Circle → ℂ, ∀ f : (Fin 2 → Fin 2 → ℂ) → ℂ, ContDiff ℝ ∞ f →
      ∀ z : Circle, D (f ∘ block) z = deriv (fun t : ℝ => f (rotate t (block z))) 0 := by sorry
end OMA.S_mo_356262

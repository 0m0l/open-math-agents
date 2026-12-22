import Mathlib

/-! # Dirichlet series of a lattice `∑ a |det a|^{-s}`
Source: https://mathoverflow.net/questions/260131

Counterexample to the existence of a functional equation in general: the series need not converge anywhere. The image of the injective integer-linear parametrization is the rank-two lattice.
-/
namespace OMA.S_mo_260131

abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

theorem main : ∃ L : (ℤ × ℤ) →ₗ[ℤ] Mat, Function.Injective L ∧
    (∀ A ∈ LinearMap.range L, A ≠ 0 → A.det ≠ 0) ∧
    ∀ s : ℂ, ¬ Summable (fun A : {A : Mat // A ∈ LinearMap.range L ∧ A ≠ 0} =>
      ((|A.val.det| : ℚ) : ℂ) ^ (-s)) := by sorry

end OMA.S_mo_260131

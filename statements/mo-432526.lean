import Mathlib

/-!
Source: https://mathoverflow.net/questions/432526
Credit: @Kay0k1

Nodal curve normalization model: the index of an operator with matching conditions imposed at nodes equals the original index minus the number of independent jumps. Finite-dimensional reduction with surjective jump map; does not construct an analytic KK cycle.
-/

namespace OMA.S_mo_432526

theorem main :
  ∀ (E F : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (n : ℕ) (D : E →ₗ[ℂ] F) (J : E →ₗ[ℂ] (Fin n → ℂ)), Function.Surjective J →
    let T := D.domRestrict (LinearMap.ker J)
    (Module.finrank ℂ (LinearMap.ker T) : ℤ) -
      (Module.finrank ℂ F - (Module.finrank ℂ (LinearMap.range T) : ℤ)) =
    (Module.finrank ℂ (LinearMap.ker D) : ℤ) -
      (Module.finrank ℂ F - (Module.finrank ℂ (LinearMap.range D) : ℤ)) - n := by
  sorry

end OMA.S_mo_432526

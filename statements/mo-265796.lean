import Mathlib

/-!
Source: https://mathoverflow.net/questions/265796
Credit: @Kay0k1

Conditional Honda-Tate count over F5. Given realization of each Hasse trace and the trace criterion for isogeny, construct a bijection from the class set to nine indices. Does not prove the classification or the trace formula.
-/

namespace OMA.S_mo_265796

theorem main :
  ∀ (C : Type) (t : C → ℤ), Function.Injective t → (∀ c, t c ^ 2 ≤ 20) →
    (∀ z : ℤ, z ^ 2 ≤ 20 → ∃ c, t c = z) → Nonempty (C ≃ Fin 9) := by
  sorry

end OMA.S_mo_265796

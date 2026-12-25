import Mathlib

/-!
Source: https://mathoverflow.net/questions/439747
Credit: @Kay0k1

Split inertia model with additive wild group and cyclic tame generator acting by T: the restriction of every abelian character kills T minus identity, and conversely every invariant character extends for a given semidirect product law. No identification of local field inertia.
-/

namespace OMA.S_mo_439747

theorem main :
  ∀ (W A : Type) [AddCommGroup W] [AddCommGroup A] (T : ℤ → W → W) (f : W →+ A) (_ : T 0 0 = 0),
    (∀ n x, f (T n x - x) = 0) ↔
    ∃ F : W → ℤ → A, (∀ x, F x 0 = f x) ∧
      ∀ x y n m, F (x + T n y) (n+m) = F x n + F y m := by
  sorry

end OMA.S_mo_439747

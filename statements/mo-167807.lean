import Mathlib

/-!
Source: https://mathoverflow.net/questions/167807
Credit: @Kay0k1

Numerical multisection criterion: in a real cohomology model with fiber pairing detecting classes, positive degree gives generation; a nonzero invisible class obstructs it. No sheaf comparison.
-/

namespace OMA.S_mo_167807

theorem main :
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (L : V →ₗ[ℝ] ℝ) (s : V),
    0 < L s → ((∀ x : V, ∃ c : ℝ, x = c • s) ↔ Function.Injective L) := by
  sorry

end OMA.S_mo_167807

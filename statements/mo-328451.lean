import Mathlib

/-!
Source: https://mathoverflow.net/questions/328451
Credit: @Kay0k1

Finite classification criterion for fixed dimension: given a surjection from deformation families onto realized diffeomorphism types, a counterexample exists exactly when the first count is larger. No geometric counts or existence assertion.
-/

namespace OMA.S_mo_328451

theorem main :
  ∀ (F D : Type) [Fintype F] [Fintype D] (f : F → D), Function.Surjective f →
    ((∃ x y, x ≠ y ∧ f x = f y) ↔ Fintype.card D < Fintype.card F) := by
  sorry

end OMA.S_mo_328451

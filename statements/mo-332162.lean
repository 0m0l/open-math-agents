import Mathlib

/-!
Source: https://mathoverflow.net/questions/332162
Credit: @Kay0k1

Two-chart upper triangular extension case. For additive off-diagonal transition f, holomorphic adjustment by unipotent gauges from two allowed spaces exists exactly when f belongs to their sum with the holomorphic transitions. This is a restricted gauge criterion, not a Hodge sufficiency theorem.
-/

namespace OMA.S_mo_332162

theorem main :
  ∀ (E : Type) [AddCommGroup E] (A B H : AddSubgroup E) (f : E),
    (∃ a ∈ A, ∃ b ∈ B, f + a - b ∈ H) ↔ f ∈ (A ⊔ B) ⊔ H := by
  sorry

end OMA.S_mo_332162

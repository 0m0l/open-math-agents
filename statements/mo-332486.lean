import Mathlib

/-!
Source: https://mathoverflow.net/questions/332486
Credit: @Kay0k1

Exact obstruction criterion in an additive long exact Ext segment: the quotient map is nonzero iff the connecting map is not injective. Gives the vanishing-of-next-Ext case, not general category O.
-/

namespace OMA.S_mo_332486

theorem main :
  ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (q : A →+ B) (δ : B →+ C), (∀ b, δ b = 0 ↔ ∃ a, q a = b) →
    (q ≠ 0 ↔ ¬ Function.Injective δ) := by
  sorry

end OMA.S_mo_332486

import Mathlib

/-!
Source: https://mathoverflow.net/questions/306397
Credit: @Kay0k1

Conditional lifting criterion for reduction of cusp forms: given exactness at reduced sections and at the next cohomology group, surjectivity is equivalent to absence of p-torsion there. No geometric exactness or weight bound asserted.
-/

namespace OMA.S_mo_306397

theorem main :
  ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (r : A →+ B) (δ : B →+ C) (p : ℕ),
    (∀ b, δ b = 0 ↔ ∃ a, r a = b) →
    (∀ c, p • c = 0 ↔ ∃ b, δ b = c) →
    (Function.Surjective r ↔ ∀ c : C, p • c = 0 → c = 0) := by
  sorry

end OMA.S_mo_306397

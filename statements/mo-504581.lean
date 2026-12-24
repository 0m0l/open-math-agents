import Mathlib

/-!
Source: https://mathoverflow.net/questions/504581
Credit: @Kay0k1

Abstract internal complexity levels with least failure for definable determinacy predicates. A standard-level schema with a failure has a nonstandard first failure and a nonstandard successful predecessor if every nonzero level has a predecessor. No consistency comparison or existence of such a model is asserted.
-/

namespace OMA.S_mo_504581

theorem main :
  ∀ (L : Type) [LinearOrder L] (s : ℕ → L) (D : L → Prop),
    StrictMono s → (∀ n, D (s n)) → (∀ n x, x ≤ s n → ∃ k, x = s k) →
    (∀ x, s 0 < x → ∃ y, y < x ∧ ∀ z, z < x → z ≤ y) →
    (∃ x, ¬ D x ∧ ∀ z, z < x → D z) →
    ∃ y x, D y ∧ ¬ D x ∧ y < x ∧ (∀ n, s n < y) ∧ ∀ z, z < x → z ≤ y := by
  sorry

end OMA.S_mo_504581

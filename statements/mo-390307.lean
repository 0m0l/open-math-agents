import Mathlib

/-!
Source: https://mathoverflow.net/questions/390307
Credit: @Kay0k1

Reduced determinant units for C2 over fields of characteristic different from two. In coefficient coordinates a+b*s, s squared equals one, the ratio of sign to trivial evaluation is surjective with precisely scalar kernel on units. This computes a quotient detected by determinant, not higher K-theory.
-/

namespace OMA.S_mo_390307

theorem main :
  ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
    (∀ a b : K, a+b ≠ 0 → a-b ≠ 0 → ((a-b)/(a+b) = 1 ↔ b = 0)) ∧
    (∀ u : K, u ≠ 0 → ∃ a b : K, a+b ≠ 0 ∧ a-b ≠ 0 ∧ (a-b)/(a+b) = u) := by
  sorry

end OMA.S_mo_390307

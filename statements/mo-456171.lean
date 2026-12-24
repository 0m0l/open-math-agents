import Mathlib

/-!
Source: https://mathoverflow.net/questions/456171
Credit: @Kay0k1

Shape-free thin case: natural transformations between principal downsets (expressed as predicate inclusions) recover the order, and every inclusion between arbitrary unions of representables is tested on their generators. No higher mapping spaces.
-/

namespace OMA.S_mo_456171

theorem main :
  ∀ (P : Type) [PartialOrder P] (A B : Set P),
    ((∀ x, (∃ a ∈ A, x ≤ a) → ∃ b ∈ B, x ≤ b) ↔
      ∀ a ∈ A, ∃ b ∈ B, a ≤ b) ∧
    (∀ a b : P, (∀ x, x ≤ a ↔ x ≤ b) ↔ a = b) := by
  sorry

end OMA.S_mo_456171

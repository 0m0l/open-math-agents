import Mathlib

/-!
Source: https://mathoverflow.net/questions/137947
Credit: @Kay0k1

Split BRST extension case: adjoining a contractible pair to any additive complex preserves cohomology. Every extended cycle admits a base representative, and two base representatives differ by an extended boundary exactly when they differ by a base boundary. No OPE computation or general W-algebra splitting asserted.
-/

namespace OMA.S_mo_137947

theorem main :
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (d : A →+ A),
    (∀ x, d (d x) = 0) →
    let D : A × B × B → A × B × B := fun z => (d z.1, z.2.2, 0)
    (∀ z, D (D z) = 0) ∧
    (∀ z, D z = 0 → ∃ x, d x = 0 ∧ ∃ w, z = (x,0,0) + D w) ∧
    (∀ x y : A, (∃ w, (x, (0 : B), (0 : B)) = (y,0,0) + D w) ↔
      ∃ a, x = y + d a) := by
  sorry

end OMA.S_mo_137947

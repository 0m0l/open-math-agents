import Mathlib

/-!
Source: https://mathoverflow.net/questions/343626
Credit: @Kay0k1

Split K-zero of a point presented by the trivial groupoid, in the dimension model for finite dimensional complex vector spaces. Formal differences modulo stabilization are classified bijectively by integers. No general stack descent.
-/

namespace OMA.S_mo_343626

theorem main :
  (∀ a b c d : ℕ, (a : ℤ) - b = (c : ℤ) - d ↔
    ∃ k : ℕ, a + d + k = c + b + k) ∧
    (∀ z : ℤ, ∃ a b : ℕ, z = (a : ℤ) - b) := by
  sorry

end OMA.S_mo_343626

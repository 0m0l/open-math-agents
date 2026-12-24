import Mathlib

namespace OMA.S_mo_38044

abbrev Partition (k n r : ℕ) := {s : Setoid (Fin k) //
  Nat.card (Quotient s) = n ∧ ∀ x, r ≤ Nat.card {y : Fin k // s.r y x}}

abbrev Assignments (k n r : ℕ) := {f : Fin k → Fin n //
  ∀ b, r ≤ Nat.card {x : Fin k // f x = b}}

theorem main : ∃ S : ℕ → ℕ → ℕ → ℕ, ∀ (k n r : ℕ), 0 < r →
    S k n r = Nat.card (Partition k n r) ∧
    S k n r = Nat.card (Assignments k n r) / n.factorial := by sorry

end OMA.S_mo_38044

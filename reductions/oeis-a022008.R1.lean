import OMAStatements.S_oeis_a022008
import Mathlib

namespace OMA.R_oeis_a022008_R1

def H1 : Prop :=
  ∃ p : ℕ, 1000 ≤ p ∧ (Nat.Prime p ∧ Nat.Prime (p + 4) ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 10) ∧ Nat.Prime (p + 12) ∧ Nat.Prime (p + 16))

def H2 : Prop :=
  ∀ M : ℕ, 1000 ≤ M → ∃ p : ℕ, M < p ∧ (Nat.Prime p ∧ Nat.Prime (p + 4) ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 10) ∧ Nat.Prime (p + 12) ∧ Nat.Prime (p + 16))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a022008.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro a
  by_cases ha : a < 1000
  · obtain ⟨p, hge, hp⟩ := h1
    exact ⟨p, hp, by omega⟩
  · obtain ⟨p, hgt, hp⟩ := h2 a (by omega)
    exact ⟨p, hp, hgt⟩

end OMA.R_oeis_a022008_R1

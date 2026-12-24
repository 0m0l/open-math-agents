import OMAReductions.R_oeis_a106575_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 450 < m at m = 750.
-/

namespace OMA.R_oeis_a106575_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 450 < m → m ≤ 750 → 0 < m → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p)

def H2 : Prop :=
  ∀ m : ℕ, 750 < m → 0 < m → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p)

theorem main : H1 → H2 → OMA.R_oeis_a106575_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm h0
  by_cases hle : m ≤ 750
  · exact h1 m hm hle h0
  · exact h2 m (by omega) h0

end OMA.R_oeis_a106575_R1_H2_R1_H2_R1_H2_R1

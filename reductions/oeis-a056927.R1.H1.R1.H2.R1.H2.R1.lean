import OMAReductions.R_oeis_a056927_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 363 < m at m = 663.
-/

namespace OMA.R_oeis_a056927_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 363 < m → m ≤ 663 → Even m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

def H2 : Prop :=
  ∀ m : ℕ, 663 < m → Even m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

theorem main : H1 → H2 → OMA.R_oeis_a056927_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hm he
  by_cases hle : m ≤ 663
  · exact h1 m hm hle he
  · exact h2 m (by omega) he

end OMA.R_oeis_a056927_R1_H1_R1_H2_R1_H2_R1

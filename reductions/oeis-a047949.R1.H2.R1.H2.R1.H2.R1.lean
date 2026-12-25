import OMAReductions.R_oeis_a047949_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1651 < n at n = 1951.
-/

namespace OMA.R_oeis_a047949_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1651 < n → n ≤ 1951 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

def H2 : Prop :=
  ∀ n : ℕ, 1951 < n → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

theorem main : H1 → H2 → OMA.R_oeis_a047949_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1951
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a047949_R1_H2_R1_H2_R1_H2_R1

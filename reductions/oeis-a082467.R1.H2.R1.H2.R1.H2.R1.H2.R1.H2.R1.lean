import OMAReductions.R_oeis_a082467_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 9250 < n at n = 9550.
-/

namespace OMA.R_oeis_a082467_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 9250 < n → n ≤ 9550 → Nat.Prime n → ¬ Nat.Prime (2 * n - 3) → ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t)

def H2 : Prop :=
  ∀ n : ℕ, 9550 < n → Nat.Prime n → ¬ Nat.Prime (2 * n - 3) → ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t)

theorem main : H1 → H2 → OMA.R_oeis_a082467_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hp hnp
  by_cases hle : n ≤ 9550
  · exact h1 n hn hle hp hnp
  · exact h2 n (by omega) hp hnp

end OMA.R_oeis_a082467_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

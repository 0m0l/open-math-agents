import OMAReductions.R_oeis_a237712_R1
import Mathlib

/-!
Split tail 2000 < n at n = 2300.
-/

namespace OMA.R_oeis_a237712_R1_H2_R1

open OMA.S_oeis_a237712

def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 2300 → ∃ k : ℕ, 0 < k ∧ k < n ∧ (k * n + Nat.primeCounting (k * n)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2300 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (k * n + Nat.primeCounting (k * n)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a237712_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a237712_R1_H2_R1

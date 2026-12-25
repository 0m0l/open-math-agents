import OMAReductions.R_oeis_a085053_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1670 < n at n = 1970.
-/

namespace OMA.R_oeis_a085053_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1670 < n → n ≤ 1970 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1)

def H2 : Prop :=
  ∀ n : ℕ, 1970 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a085053_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1970
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a085053_R1_H2_R1_H2_R1_H2_R1_H2_R1

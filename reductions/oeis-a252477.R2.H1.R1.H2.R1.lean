import OMAReductions.R_oeis_a252477_R2_H1_R1
import Mathlib

/-!
Split tail 150 < n at n = 450.
-/

namespace OMA.R_oeis_a252477_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 450 → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

theorem main : H1 → H2 → OMA.R_oeis_a252477_R2_H1_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 450
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a252477_R2_H1_R1_H2_R1

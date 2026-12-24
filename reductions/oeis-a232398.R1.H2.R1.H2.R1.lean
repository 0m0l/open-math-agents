import OMAReductions.R_oeis_a232398_R1_H2_R1
import Mathlib

/-!
Split tail 50150 < n at n = 50450.
-/

namespace OMA.R_oeis_a232398_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 50150 < n → n ≤ 50450 → ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m)

def H2 : Prop :=
  ∀ n : ℕ, 50450 < n → ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2 ^ k - k) + (2 ^ m - m)

theorem main : H1 → H2 → OMA.R_oeis_a232398_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 50450
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a232398_R1_H2_R1_H2_R1

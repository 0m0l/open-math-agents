import OMAReductions.R_oeis_a088018_R2_H2_R1
import Mathlib

/-!
Split tail 100150 < n at n = 100450.
-/

namespace OMA.R_oeis_a088018_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 100150 < n → n ≤ 100450 → n % 2 = 1 → ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 100450 < n → n % 2 = 1 → ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a088018_R2_H2_R1.H2 := by
  intro h1 h2 n hn hm
  by_cases hle : n ≤ 100450
  · exact h1 n hn hle hm
  · exact h2 n (by omega) hm

end OMA.R_oeis_a088018_R2_H2_R1_H2_R1

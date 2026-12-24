import OMAReductions.R_oeis_a242444_R1_H2_R1
import Mathlib

/-!
Split tail 2250 < n at n = 2550.
-/

namespace OMA.R_oeis_a242444_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2250 < n → n ≤ 2550 → 1848 < n → ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

def H2 : Prop :=
  ∀ n : ℕ, 2550 < n → 1848 < n → ∃ k p : ℕ, k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

theorem main : H1 → H2 → OMA.R_oeis_a242444_R1_H2_R1.H2 := by
  intro h1 h2 n hn h1848
  by_cases hle : n ≤ 2550
  · exact h1 n hn hle h1848
  · exact h2 n (by omega) h1848

end OMA.R_oeis_a242444_R1_H2_R1_H2_R1

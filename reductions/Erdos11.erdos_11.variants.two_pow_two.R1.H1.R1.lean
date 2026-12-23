import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1
import Mathlib

-- Reduction of Erdos11.erdos_11.variants.two_pow_two.R1.H1
-- Credit: @vantawhiteout
-- Splits n at one million.

namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, n % 8 = 1 → 1 < n → n ≤ 1000000 →
  ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

def H2 : Prop := ∀ n : ℕ, n % 8 = 1 → 1000000 < n →
  ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1.H1 := by
  intro h1 h2 n hmod hn
  by_cases h : n ≤ 1000000
  · exact h1 n hmod hn h
  · exact h2 n hmod (by omega)

end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R1

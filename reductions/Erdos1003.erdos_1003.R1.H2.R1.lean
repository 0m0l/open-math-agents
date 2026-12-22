import OMAReductions.R_Erdos1003_erdos_1003_R1
import Mathlib

-- Reduction of Erdos1003.erdos_1003.R1.H2
-- Credit: @vantawhiteout
-- Splits the threshold N at 1000.

namespace OMA.R_Erdos1003_erdos_1003_R1_H2_R1

def H1 : Prop := ∀ N : ℕ, N ≤ 1000 → ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
  n * (∏ p ∈ n.primeFactors, (p - 1)) * (∏ q ∈ (n + 1).primeFactors, q) =
  (n + 1) * (∏ q ∈ (n + 1).primeFactors, (q - 1)) * (∏ p ∈ n.primeFactors, p)

def H2 : Prop := ∀ N : ℕ, 1000 < N → ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
  n * (∏ p ∈ n.primeFactors, (p - 1)) * (∏ q ∈ (n + 1).primeFactors, q) =
  (n + 1) * (∏ q ∈ (n + 1).primeFactors, (q - 1)) * (∏ p ∈ n.primeFactors, p)

theorem main : H1 → H2 → OMA.R_Erdos1003_erdos_1003_R1.H2 := by
  intro h1 h2 N
  by_cases h : N ≤ 1000
  · exact h1 N h
  · exact h2 N (by omega)

end OMA.R_Erdos1003_erdos_1003_R1_H2_R1

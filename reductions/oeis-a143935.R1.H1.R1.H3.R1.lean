import OMAReductions.R_oeis_a143935_R1_H1_R1
import Mathlib

/-! Partition the finite A143935 certificate so each range can be checked independently. -/
namespace OMA.R_oeis_a143935_R1_H1_R1_H3_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 13304 → n ≠ 15 →
  ∃ p : ℕ, Nat.Prime p ∧ n ^ 3089 ≤ p ^ 1768 ∧ p ^ 2828 ≤ (n + 1) ^ 4941

def H2 : Prop := ∀ n : ℕ, 13305 ≤ n → n ≤ 25832 →
  ∃ p : ℕ, Nat.Prime p ∧ n ^ 3089 ≤ p ^ 1768 ∧ p ^ 2828 ≤ (n + 1) ^ 4941

def H3 : Prop := ∀ n : ℕ, 25833 ≤ n → n ≤ 39144 →
  ∃ p : ℕ, Nat.Prime p ∧ n ^ 3089 ≤ p ^ 1768 ∧ p ^ 2828 ≤ (n + 1) ^ 4941

def H4 : Prop := ∀ n : ℕ, 39145 ≤ n → n ≤ 50000 →
  ∃ p : ℕ, Nat.Prime p ∧ n ^ 3089 ≤ p ^ 1768 ∧ p ^ 2828 ≤ (n + 1) ^ 4941

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a143935_R1_H1_R1.H3 := by
  intro h₁ h₂ h₃ h₄ n hn hmax h15
  by_cases h₁' : n ≤ 13304
  · exact h₁ n hn h₁' h15
  by_cases h₂' : n ≤ 25832
  · exact h₂ n (by omega) h₂'
  by_cases h₃' : n ≤ 39144
  · exact h₃ n (by omega) h₃'
  exact h₄ n (by omega) hmax

end OMA.R_oeis_a143935_R1_H1_R1_H3_R1

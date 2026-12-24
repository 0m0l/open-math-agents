import OMAReductions.R_oeis_a037069_R2
import Mathlib

/-! Threshold split for H1 of oeis-a037069.R2 at n = 6. -/

namespace OMA.R_oeis_a037069_R2_H1_R1

open OMA.S_oeis_a037069 (countDigit)

def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 6 → (∃ p : ℕ, Nat.Prime p ∧ countDigit 8 p = n) →
  ∃ q : ℕ, Nat.Prime q ∧ countDigit 8 q = n ∧ q ≤ (10 ^ (n + 1) / 9) * 80 + 9

def H2 : Prop := ∀ n : ℕ, 6 < n → (∃ p : ℕ, Nat.Prime p ∧ countDigit 8 p = n) →
  ∃ q : ℕ, Nat.Prime q ∧ countDigit 8 q = n ∧ q ≤ (10 ^ (n + 1) / 9) * 80 + 9

theorem H1_holds : H1 := by
  intro n hlo hhi _
  interval_cases n
  · exact ⟨83, by norm_num, by decide, by norm_num⟩
  · exact ⟨881, by norm_num, by decide, by norm_num⟩
  · exact ⟨8887, by norm_num, by decide, by norm_num⟩
  · exact ⟨88883, by norm_num, by decide, by norm_num⟩
  · exact ⟨888887, by norm_num, by decide, by norm_num⟩
  · exact ⟨28888883, by norm_num, by decide, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a037069_R2.H1 := by
  intro h1 h2 n hlo hp
  rcases Nat.lt_or_ge 6 n with h | h
  · exact h2 n h hp
  · exact h1 n hlo h hp

end OMA.R_oeis_a037069_R2_H1_R1

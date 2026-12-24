import OMAReductions.R_oeis_a234429_R1_H3_R2
import Mathlib

/-! Threshold split for H1 of oeis-a234429.R1.H3.R2 at m = 88. -/

namespace OMA.R_oeis_a234429_R1_H3_R2_H1_R1

open OMA.S_oeis_a234429 (digitSum)

private theorem all_k (k : ℕ) (hk : k ≤ 9) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 % 9 = 7 ∧ 9 * k + 7 ≤ digitSum (p ^ 2) ∧ digitSum (p ^ 2) < 9 * k + 7 + 18 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num, by have h : digitSum (5 ^ 2) = 7 := (by decide); omega, by have h : digitSum (5 ^ 2) = 7 := (by decide); omega⟩
  · exact ⟨13, by norm_num, by norm_num, by have h : digitSum (13 ^ 2) = 16 := (by decide); omega, by have h : digitSum (13 ^ 2) = 16 := (by decide); omega⟩
  · exact ⟨67, by norm_num, by norm_num, by have h : digitSum (67 ^ 2) = 25 := (by decide); omega, by have h : digitSum (67 ^ 2) = 25 := (by decide); omega⟩
  · exact ⟨167, by norm_num, by norm_num, by have h : digitSum (167 ^ 2) = 34 := (by decide); omega, by have h : digitSum (167 ^ 2) = 34 := (by decide); omega⟩
  · exact ⟨887, by norm_num, by norm_num, by have h : digitSum (887 ^ 2) = 43 := (by decide); omega, by have h : digitSum (887 ^ 2) = 43 := (by decide); omega⟩
  · exact ⟨5477, by norm_num, by norm_num, by have h : digitSum (5477 ^ 2) = 52 := (by decide); omega, by have h : digitSum (5477 ^ 2) = 52 := (by decide); omega⟩
  · exact ⟨8167, by norm_num, by norm_num, by have h : digitSum (8167 ^ 2) = 61 := (by decide); omega, by have h : digitSum (8167 ^ 2) = 61 := (by decide); omega⟩
  · exact ⟨70583, by norm_num, by norm_num, by have h : digitSum (70583 ^ 2) = 70 := (by decide); omega, by have h : digitSum (70583 ^ 2) = 70 := (by decide); omega⟩
  · exact ⟨160583, by norm_num, by norm_num, by have h : digitSum (160583 ^ 2) = 79 := (by decide); omega, by have h : digitSum (160583 ^ 2) = 79 := (by decide); omega⟩
  · exact ⟨298327, by norm_num, by norm_num, by have h : digitSum (298327 ^ 2) = 88 := (by decide); omega, by have h : digitSum (298327 ^ 2) = 88 := (by decide); omega⟩

def H1 : Prop := ∀ m : ℕ, 7 ≤ m → m ≤ 88 → m % 9 = 7 →
  ∃ p : ℕ, p.Prime ∧ p ^ 2 % 9 = 7 ∧ m ≤ digitSum (p ^ 2) ∧ digitSum (p ^ 2) < m + 18

def H2 : Prop := ∀ m : ℕ, 88 < m → m % 9 = 7 →
  ∃ p : ℕ, p.Prime ∧ p ^ 2 % 9 = 7 ∧ m ≤ digitSum (p ^ 2) ∧ digitSum (p ^ 2) < m + 18

theorem H1_holds : H1 := by
  intro m hlo hhi h9
  have hm : m = 9 * (m / 9) + 7 := by omega
  have hk : m / 9 ≤ 9 := by omega
  rw [hm]
  exact all_k (m / 9) hk

theorem main : H1 → H2 → OMA.R_oeis_a234429_R1_H3_R2.H1 := by
  intro h1 h2 m hlo h9
  rcases Nat.lt_or_ge 88 m with h | h
  · exact h2 m h h9
  · exact h1 m hlo h h9

end OMA.R_oeis_a234429_R1_H3_R2_H1_R1

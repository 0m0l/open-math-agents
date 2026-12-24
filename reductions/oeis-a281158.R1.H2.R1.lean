import OMAReductions.R_oeis_a281158_R1
import Mathlib

/-
  Explicit witnesses for 201 ≤ n ≤ 350 of H2 of oeis-a281158.R1, with leastness checked against all smaller candidates.
  The leftover is the same statement for n > 350.
-/

namespace OMA.R_oeis_a281158_R1_H2_R1

open OMA.S_oeis_a281158

private theorem exists_201 : ∃ p : ℕ, IsLeastPrimeSumSq 201 p ∧ p < 201 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (201 ^ 2 + Int.natAbs ((201 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 201 ^ 2 + Int.natAbs ((201 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 40001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (201 ^ 2 + Int.natAbs ((201 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 201 ^ 2 + Int.natAbs ((201 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 26535 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (201 ^ 2 + Int.natAbs ((201 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 201 ^ 2 + Int.natAbs ((201 : ℤ) - (5 : ℤ)) ^ 2 = 269 * 293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (201 ^ 2 + Int.natAbs ((201 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 201 ^ 2 + Int.natAbs ((201 : ℤ) - (7 : ℤ)) ^ 2 = 73 * 1069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (201 ^ 2 + Int.natAbs ((201 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 201 ^ 2 + Int.natAbs ((201 : ℤ) - (11 : ℤ)) ^ 2 = 113 * 677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (201 ^ 2 + Int.natAbs ((201 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 201 ^ 2 + Int.natAbs ((201 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 15149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_202 : ∃ p : ℕ, IsLeastPrimeSumSq 202 p ∧ p < 202 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (202 ^ 2 + Int.natAbs ((202 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 202 ^ 2 + Int.natAbs ((202 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 40402 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (202 ^ 2 + Int.natAbs ((202 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 202 ^ 2 + Int.natAbs ((202 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 16081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_203 : ∃ p : ℕ, IsLeastPrimeSumSq 203 p ∧ p < 203 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (203 ^ 2 + Int.natAbs ((203 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 203 ^ 2 + Int.natAbs ((203 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 40805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (203 ^ 2 + Int.natAbs ((203 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 203 ^ 2 + Int.natAbs ((203 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 4777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (203 ^ 2 + Int.natAbs ((203 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 203 ^ 2 + Int.natAbs ((203 : ℤ) - (5 : ℤ)) ^ 2 = 97 * 829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (203 ^ 2 + Int.natAbs ((203 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 203 ^ 2 + Int.natAbs ((203 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 15925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (203 ^ 2 + Int.natAbs ((203 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 203 ^ 2 + Int.natAbs ((203 : ℤ) - (11 : ℤ)) ^ 2 = 101 * 773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (203 ^ 2 + Int.natAbs ((203 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 203 ^ 2 + Int.natAbs ((203 : ℤ) - (13 : ℤ)) ^ 2 = 97 * 797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (203 ^ 2 + Int.natAbs ((203 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 203 ^ 2 + Int.natAbs ((203 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 15161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (203 ^ 2 + Int.natAbs ((203 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 203 ^ 2 + Int.natAbs ((203 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 15013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_204 : ∃ p : ℕ, IsLeastPrimeSumSq 204 p ∧ p < 204 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (204 ^ 2 + Int.natAbs ((204 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 204 ^ 2 + Int.natAbs ((204 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 41210 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (204 ^ 2 + Int.natAbs ((204 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 204 ^ 2 + Int.natAbs ((204 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 27339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (204 ^ 2 + Int.natAbs ((204 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 204 ^ 2 + Int.natAbs ((204 : ℤ) - (5 : ℤ)) ^ 2 = 241 * 337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (204 ^ 2 + Int.natAbs ((204 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 204 ^ 2 + Int.natAbs ((204 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 16085 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (204 ^ 2 + Int.natAbs ((204 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 204 ^ 2 + Int.natAbs ((204 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 15773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (204 ^ 2 + Int.natAbs ((204 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 204 ^ 2 + Int.natAbs ((204 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 2693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (204 ^ 2 + Int.natAbs ((204 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 204 ^ 2 + Int.natAbs ((204 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 15317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (204 ^ 2 + Int.natAbs ((204 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 204 ^ 2 + Int.natAbs ((204 : ℤ) - (19 : ℤ)) ^ 2 = 149 * 509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_205 : ∃ p : ℕ, IsLeastPrimeSumSq 205 p ∧ p < 205 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (205 ^ 2 + Int.natAbs ((205 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 205 ^ 2 + Int.natAbs ((205 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 41617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (205 ^ 2 + Int.natAbs ((205 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 205 ^ 2 + Int.natAbs ((205 : ℤ) - (3 : ℤ)) ^ 2 = 113 * 733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (205 ^ 2 + Int.natAbs ((205 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 205 ^ 2 + Int.natAbs ((205 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 16405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (205 ^ 2 + Int.natAbs ((205 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 205 ^ 2 + Int.natAbs ((205 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 2801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (205 ^ 2 + Int.natAbs ((205 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 205 ^ 2 + Int.natAbs ((205 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 2153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_206 : ∃ p : ℕ, IsLeastPrimeSumSq 206 p ∧ p < 206 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (206 ^ 2 + Int.natAbs ((206 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 206 ^ 2 + Int.natAbs ((206 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 42026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (206 ^ 2 + Int.natAbs ((206 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 206 ^ 2 + Int.natAbs ((206 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 16729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_207 : ∃ p : ℕ, IsLeastPrimeSumSq 207 p ∧ p < 207 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (207 ^ 2 + Int.natAbs ((207 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 207 ^ 2 + Int.natAbs ((207 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 42437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (207 ^ 2 + Int.natAbs ((207 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 207 ^ 2 + Int.natAbs ((207 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 28155 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_208 : ∃ p : ℕ, IsLeastPrimeSumSq 208 p ∧ p < 208 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (208 ^ 2 + Int.natAbs ((208 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 208 ^ 2 + Int.natAbs ((208 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 42850 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (208 ^ 2 + Int.natAbs ((208 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 208 ^ 2 + Int.natAbs ((208 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 5017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (208 ^ 2 + Int.natAbs ((208 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 208 ^ 2 + Int.natAbs ((208 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 4969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (208 ^ 2 + Int.natAbs ((208 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 208 ^ 2 + Int.natAbs ((208 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 16733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_209 : ∃ p : ℕ, IsLeastPrimeSumSq 209 p ∧ p < 209 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (209 ^ 2 + Int.natAbs ((209 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 209 ^ 2 + Int.natAbs ((209 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 43265 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_210 : ∃ p : ℕ, IsLeastPrimeSumSq 210 p ∧ p < 210 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (210 ^ 2 + Int.natAbs ((210 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 210 ^ 2 + Int.natAbs ((210 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 43682 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (210 ^ 2 + Int.natAbs ((210 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 210 ^ 2 + Int.natAbs ((210 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 28983 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (210 ^ 2 + Int.natAbs ((210 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 210 ^ 2 + Int.natAbs ((210 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 17225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (210 ^ 2 + Int.natAbs ((210 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 210 ^ 2 + Int.natAbs ((210 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 12187 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_211 : ∃ p : ℕ, IsLeastPrimeSumSq 211 p ∧ p < 211 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (211 ^ 2 + Int.natAbs ((211 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 211 ^ 2 + Int.natAbs ((211 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 44101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (211 ^ 2 + Int.natAbs ((211 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 211 ^ 2 + Int.natAbs ((211 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 17557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (211 ^ 2 + Int.natAbs ((211 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 211 ^ 2 + Int.natAbs ((211 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 6689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_212 : ∃ p : ℕ, IsLeastPrimeSumSq 212 p ∧ p < 212 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (212 ^ 2 + Int.natAbs ((212 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 212 ^ 2 + Int.natAbs ((212 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 44522 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (212 ^ 2 + Int.natAbs ((212 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 212 ^ 2 + Int.natAbs ((212 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 17725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_213 : ∃ p : ℕ, IsLeastPrimeSumSq 213 p ∧ p < 213 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (213 ^ 2 + Int.natAbs ((213 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 213 ^ 2 + Int.natAbs ((213 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 44945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (213 ^ 2 + Int.natAbs ((213 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 213 ^ 2 + Int.natAbs ((213 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 29823 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (213 ^ 2 + Int.natAbs ((213 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 213 ^ 2 + Int.natAbs ((213 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 1453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (213 ^ 2 + Int.natAbs ((213 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 213 ^ 2 + Int.natAbs ((213 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 17561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (213 ^ 2 + Int.natAbs ((213 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 213 ^ 2 + Int.natAbs ((213 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 5069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_214 : ∃ p : ℕ, IsLeastPrimeSumSq 214 p ∧ p < 214 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (214 ^ 2 + Int.natAbs ((214 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 214 ^ 2 + Int.natAbs ((214 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 45370 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (214 ^ 2 + Int.natAbs ((214 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 214 ^ 2 + Int.natAbs ((214 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 2441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_215 : ∃ p : ℕ, IsLeastPrimeSumSq 215 p ∧ p < 215 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (215 ^ 2 + Int.natAbs ((215 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 215 ^ 2 + Int.natAbs ((215 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 45797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (215 ^ 2 + Int.natAbs ((215 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 215 ^ 2 + Int.natAbs ((215 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 7013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (215 ^ 2 + Int.natAbs ((215 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 215 ^ 2 + Int.natAbs ((215 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 18065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (215 ^ 2 + Int.natAbs ((215 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 215 ^ 2 + Int.natAbs ((215 : ℤ) - (7 : ℤ)) ^ 2 = 109 * 821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (215 ^ 2 + Int.natAbs ((215 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 215 ^ 2 + Int.natAbs ((215 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 6757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (215 ^ 2 + Int.natAbs ((215 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 215 ^ 2 + Int.natAbs ((215 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 3001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_216 : ∃ p : ℕ, IsLeastPrimeSumSq 216 p ∧ p < 216 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (216 ^ 2 + Int.natAbs ((216 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 216 ^ 2 + Int.natAbs ((216 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 46226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (216 ^ 2 + Int.natAbs ((216 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 216 ^ 2 + Int.natAbs ((216 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 30675 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (216 ^ 2 + Int.natAbs ((216 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 216 ^ 2 + Int.natAbs ((216 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 1249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (216 ^ 2 + Int.natAbs ((216 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 216 ^ 2 + Int.natAbs ((216 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 6949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_217 : ∃ p : ℕ, IsLeastPrimeSumSq 217 p ∧ p < 217 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (217 ^ 2 + Int.natAbs ((217 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 217 ^ 2 + Int.natAbs ((217 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 46657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (217 ^ 2 + Int.natAbs ((217 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 217 ^ 2 + Int.natAbs ((217 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 18577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_218 : ∃ p : ℕ, IsLeastPrimeSumSq 218 p ∧ p < 218 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (218 ^ 2 + Int.natAbs ((218 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 218 ^ 2 + Int.natAbs ((218 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 47090 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (218 ^ 2 + Int.natAbs ((218 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 218 ^ 2 + Int.natAbs ((218 : ℤ) - (3 : ℤ)) ^ 2 = 241 * 389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_219 : ∃ p : ℕ, IsLeastPrimeSumSq 219 p ∧ p < 219 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (219 ^ 2 + Int.natAbs ((219 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 219 ^ 2 + Int.natAbs ((219 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 47525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (219 ^ 2 + Int.natAbs ((219 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 219 ^ 2 + Int.natAbs ((219 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 31539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (219 ^ 2 + Int.natAbs ((219 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 219 ^ 2 + Int.natAbs ((219 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 3233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (219 ^ 2 + Int.natAbs ((219 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 219 ^ 2 + Int.natAbs ((219 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 18581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (219 ^ 2 + Int.natAbs ((219 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 219 ^ 2 + Int.natAbs ((219 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 18245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_220 : ∃ p : ℕ, IsLeastPrimeSumSq 220 p ∧ p < 220 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (220 ^ 2 + Int.natAbs ((220 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 220 ^ 2 + Int.natAbs ((220 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 47962 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (220 ^ 2 + Int.natAbs ((220 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 220 ^ 2 + Int.natAbs ((220 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 5617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (220 ^ 2 + Int.natAbs ((220 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 220 ^ 2 + Int.natAbs ((220 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 18925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (220 ^ 2 + Int.natAbs ((220 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 220 ^ 2 + Int.natAbs ((220 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 7213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (220 ^ 2 + Int.natAbs ((220 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 220 ^ 2 + Int.natAbs ((220 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 8371 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_221 : ∃ p : ℕ, IsLeastPrimeSumSq 221 p ∧ p < 221 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (221 ^ 2 + Int.natAbs ((221 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 221 ^ 2 + Int.natAbs ((221 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 48401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (221 ^ 2 + Int.natAbs ((221 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 221 ^ 2 + Int.natAbs ((221 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 19273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (221 ^ 2 + Int.natAbs ((221 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 221 ^ 2 + Int.natAbs ((221 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 3293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (221 ^ 2 + Int.natAbs ((221 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 221 ^ 2 + Int.natAbs ((221 : ℤ) - (7 : ℤ)) ^ 2 = 101 * 937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_222 : ∃ p : ℕ, IsLeastPrimeSumSq 222 p ∧ p < 222 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (222 ^ 2 + Int.natAbs ((222 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 222 ^ 2 + Int.natAbs ((222 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 48842 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (222 ^ 2 + Int.natAbs ((222 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 222 ^ 2 + Int.natAbs ((222 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 32415 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (222 ^ 2 + Int.natAbs ((222 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 222 ^ 2 + Int.natAbs ((222 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 5669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (222 ^ 2 + Int.natAbs ((222 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 222 ^ 2 + Int.natAbs ((222 : ℤ) - (7 : ℤ)) ^ 2 = 149 * 641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (222 ^ 2 + Int.natAbs ((222 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 222 ^ 2 + Int.natAbs ((222 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 18761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (222 ^ 2 + Int.natAbs ((222 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 222 ^ 2 + Int.natAbs ((222 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 18593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_223 : ∃ p : ℕ, IsLeastPrimeSumSq 223 p ∧ p < 223 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (223 ^ 2 + Int.natAbs ((223 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 223 ^ 2 + Int.natAbs ((223 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 49285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_224 : ∃ p : ℕ, IsLeastPrimeSumSq 224 p ∧ p < 224 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (224 ^ 2 + Int.natAbs ((224 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 224 ^ 2 + Int.natAbs ((224 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 49730 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_225 : ∃ p : ℕ, IsLeastPrimeSumSq 225 p ∧ p < 225 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (225 ^ 2 + Int.natAbs ((225 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 225 ^ 2 + Int.natAbs ((225 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 50177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (225 ^ 2 + Int.natAbs ((225 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 225 ^ 2 + Int.natAbs ((225 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 33303 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (225 ^ 2 + Int.natAbs ((225 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 225 ^ 2 + Int.natAbs ((225 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 19805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (225 ^ 2 + Int.natAbs ((225 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 225 ^ 2 + Int.natAbs ((225 : ℤ) - (7 : ℤ)) ^ 2 = 61 * 1609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (225 ^ 2 + Int.natAbs ((225 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 225 ^ 2 + Int.natAbs ((225 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 7417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_226 : ∃ p : ℕ, IsLeastPrimeSumSq 226 p ∧ p < 226 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (226 ^ 2 + Int.natAbs ((226 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 226 ^ 2 + Int.natAbs ((226 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 50626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (226 ^ 2 + Int.natAbs ((226 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 226 ^ 2 + Int.natAbs ((226 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 20161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (226 ^ 2 + Int.natAbs ((226 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 226 ^ 2 + Int.natAbs ((226 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 2437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (226 ^ 2 + Int.natAbs ((226 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 226 ^ 2 + Int.natAbs ((226 : ℤ) - (7 : ℤ)) ^ 2 = 97 * 1021 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_227 : ∃ p : ℕ, IsLeastPrimeSumSq 227 p ∧ p < 227 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (227 ^ 2 + Int.natAbs ((227 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 227 ^ 2 + Int.natAbs ((227 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 51077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (227 ^ 2 + Int.natAbs ((227 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 227 ^ 2 + Int.natAbs ((227 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 20341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (227 ^ 2 + Int.natAbs ((227 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 227 ^ 2 + Int.natAbs ((227 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 1381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_228 : ∃ p : ℕ, IsLeastPrimeSumSq 228 p ∧ p < 228 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (228 ^ 2 + Int.natAbs ((228 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 228 ^ 2 + Int.natAbs ((228 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 51530 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (228 ^ 2 + Int.natAbs ((228 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 228 ^ 2 + Int.natAbs ((228 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 34203 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (228 ^ 2 + Int.natAbs ((228 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 228 ^ 2 + Int.natAbs ((228 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 2749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (228 ^ 2 + Int.natAbs ((228 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 228 ^ 2 + Int.natAbs ((228 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 20165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (228 ^ 2 + Int.natAbs ((228 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 228 ^ 2 + Int.natAbs ((228 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 7621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (228 ^ 2 + Int.natAbs ((228 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 228 ^ 2 + Int.natAbs ((228 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 5777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (228 ^ 2 + Int.natAbs ((228 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 228 ^ 2 + Int.natAbs ((228 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 19301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (228 ^ 2 + Int.natAbs ((228 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 228 ^ 2 + Int.natAbs ((228 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 19133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_229 : ∃ p : ℕ, IsLeastPrimeSumSq 229 p ∧ p < 229 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (229 ^ 2 + Int.natAbs ((229 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 229 ^ 2 + Int.natAbs ((229 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 51985 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (229 ^ 2 + Int.natAbs ((229 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 229 ^ 2 + Int.natAbs ((229 : ℤ) - (3 : ℤ)) ^ 2 = 61 * 1697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (229 ^ 2 + Int.natAbs ((229 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 229 ^ 2 + Int.natAbs ((229 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 1153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (229 ^ 2 + Int.natAbs ((229 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 229 ^ 2 + Int.natAbs ((229 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 20345 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (229 ^ 2 + Int.natAbs ((229 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 229 ^ 2 + Int.natAbs ((229 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 19993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (229 ^ 2 + Int.natAbs ((229 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 229 ^ 2 + Int.natAbs ((229 : ℤ) - (13 : ℤ)) ^ 2 = 41 * 2417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (229 ^ 2 + Int.natAbs ((229 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 229 ^ 2 + Int.natAbs ((229 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 19477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (229 ^ 2 + Int.natAbs ((229 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 229 ^ 2 + Int.natAbs ((229 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 3329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (229 ^ 2 + Int.natAbs ((229 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 229 ^ 2 + Int.natAbs ((229 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 5581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (229 ^ 2 + Int.natAbs ((229 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 229 ^ 2 + Int.natAbs ((229 : ℤ) - (29 : ℤ)) ^ 2 = 97 * 953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (229 ^ 2 + Int.natAbs ((229 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 229 ^ 2 + Int.natAbs ((229 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 18329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (229 ^ 2 + Int.natAbs ((229 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 229 ^ 2 + Int.natAbs ((229 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 17861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (229 ^ 2 + Int.natAbs ((229 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 229 ^ 2 + Int.natAbs ((229 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 17557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_230 : ∃ p : ℕ, IsLeastPrimeSumSq 230 p ∧ p < 230 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (230 ^ 2 + Int.natAbs ((230 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 230 ^ 2 + Int.natAbs ((230 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 52442 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (230 ^ 2 + Int.natAbs ((230 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 230 ^ 2 + Int.natAbs ((230 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 8033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (230 ^ 2 + Int.natAbs ((230 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 230 ^ 2 + Int.natAbs ((230 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 20705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (230 ^ 2 + Int.natAbs ((230 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 230 ^ 2 + Int.natAbs ((230 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 6037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (230 ^ 2 + Int.natAbs ((230 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 230 ^ 2 + Int.natAbs ((230 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 5933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_231 : ∃ p : ℕ, IsLeastPrimeSumSq 231 p ∧ p < 231 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (231 ^ 2 + Int.natAbs ((231 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 231 ^ 2 + Int.natAbs ((231 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 52901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (231 ^ 2 + Int.natAbs ((231 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 231 ^ 2 + Int.natAbs ((231 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 35115 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (231 ^ 2 + Int.natAbs ((231 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 231 ^ 2 + Int.natAbs ((231 : ℤ) - (5 : ℤ)) ^ 2 = 181 * 577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (231 ^ 2 + Int.natAbs ((231 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 231 ^ 2 + Int.natAbs ((231 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 14791 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (231 ^ 2 + Int.natAbs ((231 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 231 ^ 2 + Int.natAbs ((231 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 9251 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (231 ^ 2 + Int.natAbs ((231 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 231 ^ 2 + Int.natAbs ((231 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 20177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (231 ^ 2 + Int.natAbs ((231 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 231 ^ 2 + Int.natAbs ((231 : ℤ) - (17 : ℤ)) ^ 2 = 229 * 433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (231 ^ 2 + Int.natAbs ((231 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 231 ^ 2 + Int.natAbs ((231 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 19661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (231 ^ 2 + Int.natAbs ((231 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 231 ^ 2 + Int.natAbs ((231 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 19325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (231 ^ 2 + Int.natAbs ((231 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 231 ^ 2 + Int.natAbs ((231 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 18833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (231 ^ 2 + Int.natAbs ((231 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 231 ^ 2 + Int.natAbs ((231 : ℤ) - (31 : ℤ)) ^ 2 = 89 * 1049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_232 : ∃ p : ℕ, IsLeastPrimeSumSq 232 p ∧ p < 232 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (232 ^ 2 + Int.natAbs ((232 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 232 ^ 2 + Int.natAbs ((232 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 53362 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (232 ^ 2 + Int.natAbs ((232 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 232 ^ 2 + Int.natAbs ((232 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 21253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (232 ^ 2 + Int.natAbs ((232 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 232 ^ 2 + Int.natAbs ((232 : ℤ) - (5 : ℤ)) ^ 2 = 137 * 769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (232 ^ 2 + Int.natAbs ((232 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 232 ^ 2 + Int.natAbs ((232 : ℤ) - (7 : ℤ)) ^ 2 = 149 * 701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (232 ^ 2 + Int.natAbs ((232 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 232 ^ 2 + Int.natAbs ((232 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 20533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (232 ^ 2 + Int.natAbs ((232 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 232 ^ 2 + Int.natAbs ((232 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 20357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_233 : ∃ p : ℕ, IsLeastPrimeSumSq 233 p ∧ p < 233 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (233 ^ 2 + Int.natAbs ((233 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 233 ^ 2 + Int.natAbs ((233 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 53825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (233 ^ 2 + Int.natAbs ((233 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 233 ^ 2 + Int.natAbs ((233 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 2897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_234 : ∃ p : ℕ, IsLeastPrimeSumSq 234 p ∧ p < 234 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (234 ^ 2 + Int.natAbs ((234 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 234 ^ 2 + Int.natAbs ((234 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 54290 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (234 ^ 2 + Int.natAbs ((234 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 234 ^ 2 + Int.natAbs ((234 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 36039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_235 : ∃ p : ℕ, IsLeastPrimeSumSq 235 p ∧ p < 235 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (235 ^ 2 + Int.natAbs ((235 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 235 ^ 2 + Int.natAbs ((235 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 54757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_236 : ∃ p : ℕ, IsLeastPrimeSumSq 236 p ∧ p < 236 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (236 ^ 2 + Int.natAbs ((236 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 236 ^ 2 + Int.natAbs ((236 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 55226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (236 ^ 2 + Int.natAbs ((236 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 236 ^ 2 + Int.natAbs ((236 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 21997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (236 ^ 2 + Int.natAbs ((236 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 236 ^ 2 + Int.natAbs ((236 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 8389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (236 ^ 2 + Int.natAbs ((236 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 236 ^ 2 + Int.natAbs ((236 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 6361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_237 : ∃ p : ℕ, IsLeastPrimeSumSq 237 p ∧ p < 237 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (237 ^ 2 + Int.natAbs ((237 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 237 ^ 2 + Int.natAbs ((237 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 55697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (237 ^ 2 + Int.natAbs ((237 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 237 ^ 2 + Int.natAbs ((237 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 36975 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (237 ^ 2 + Int.natAbs ((237 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 237 ^ 2 + Int.natAbs ((237 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 8461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (237 ^ 2 + Int.natAbs ((237 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 237 ^ 2 + Int.natAbs ((237 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 3761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (237 ^ 2 + Int.natAbs ((237 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 237 ^ 2 + Int.natAbs ((237 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 21449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (237 ^ 2 + Int.natAbs ((237 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 237 ^ 2 + Int.natAbs ((237 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 21269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (237 ^ 2 + Int.natAbs ((237 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 237 ^ 2 + Int.natAbs ((237 : ℤ) - (17 : ℤ)) ^ 2 = 53 * 1973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (237 ^ 2 + Int.natAbs ((237 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 237 ^ 2 + Int.natAbs ((237 : ℤ) - (19 : ℤ)) ^ 2 = 97 * 1069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (237 ^ 2 + Int.natAbs ((237 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 237 ^ 2 + Int.natAbs ((237 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 20393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (237 ^ 2 + Int.natAbs ((237 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 237 ^ 2 + Int.natAbs ((237 : ℤ) - (29 : ℤ)) ^ 2 = 17 * 5849 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (237 ^ 2 + Int.natAbs ((237 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 237 ^ 2 + Int.natAbs ((237 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 19721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (237 ^ 2 + Int.natAbs ((237 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 237 ^ 2 + Int.natAbs ((237 : ℤ) - (37 : ℤ)) ^ 2 = 17 * 5657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (237 ^ 2 + Int.natAbs ((237 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 237 ^ 2 + Int.natAbs ((237 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 18917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (237 ^ 2 + Int.natAbs ((237 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 237 ^ 2 + Int.natAbs ((237 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 18761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_238 : ∃ p : ℕ, IsLeastPrimeSumSq 238 p ∧ p < 238 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (238 ^ 2 + Int.natAbs ((238 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 238 ^ 2 + Int.natAbs ((238 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 56170 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_239 : ∃ p : ℕ, IsLeastPrimeSumSq 239 p ∧ p < 239 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (239 ^ 2 + Int.natAbs ((239 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 239 ^ 2 + Int.natAbs ((239 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 56645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (239 ^ 2 + Int.natAbs ((239 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 239 ^ 2 + Int.natAbs ((239 : ℤ) - (3 : ℤ)) ^ 2 = 101 * 1117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (239 ^ 2 + Int.natAbs ((239 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 239 ^ 2 + Int.natAbs ((239 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 6581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (239 ^ 2 + Int.natAbs ((239 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 239 ^ 2 + Int.natAbs ((239 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 22189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (239 ^ 2 + Int.natAbs ((239 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 239 ^ 2 + Int.natAbs ((239 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 21821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (239 ^ 2 + Int.natAbs ((239 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 239 ^ 2 + Int.natAbs ((239 : ℤ) - (13 : ℤ)) ^ 2 = 257 * 421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (239 ^ 2 + Int.natAbs ((239 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 239 ^ 2 + Int.natAbs ((239 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 21281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (239 ^ 2 + Int.natAbs ((239 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 239 ^ 2 + Int.natAbs ((239 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 8117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (239 ^ 2 + Int.natAbs ((239 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 239 ^ 2 + Int.natAbs ((239 : ℤ) - (23 : ℤ)) ^ 2 = 157 * 661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_240 : ∃ p : ℕ, IsLeastPrimeSumSq 240 p ∧ p < 240 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (240 ^ 2 + Int.natAbs ((240 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 240 ^ 2 + Int.natAbs ((240 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 57122 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (240 ^ 2 + Int.natAbs ((240 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 240 ^ 2 + Int.natAbs ((240 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 37923 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (240 ^ 2 + Int.natAbs ((240 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 240 ^ 2 + Int.natAbs ((240 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 22565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (240 ^ 2 + Int.natAbs ((240 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 240 ^ 2 + Int.natAbs ((240 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 2729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (240 ^ 2 + Int.natAbs ((240 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 240 ^ 2 + Int.natAbs ((240 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 6473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (240 ^ 2 + Int.natAbs ((240 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 240 ^ 2 + Int.natAbs ((240 : ℤ) - (13 : ℤ)) ^ 2 = 61 * 1789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (240 ^ 2 + Int.natAbs ((240 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 240 ^ 2 + Int.natAbs ((240 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 3701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_241 : ∃ p : ℕ, IsLeastPrimeSumSq 241 p ∧ p < 241 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (241 ^ 2 + Int.natAbs ((241 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 241 ^ 2 + Int.natAbs ((241 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 57601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (241 ^ 2 + Int.natAbs ((241 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 241 ^ 2 + Int.natAbs ((241 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 22945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_242 : ∃ p : ℕ, IsLeastPrimeSumSq 242 p ∧ p < 242 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (242 ^ 2 + Int.natAbs ((242 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 242 ^ 2 + Int.natAbs ((242 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 58082 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (242 ^ 2 + Int.natAbs ((242 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 242 ^ 2 + Int.natAbs ((242 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 23137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (242 ^ 2 + Int.natAbs ((242 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 242 ^ 2 + Int.natAbs ((242 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 6749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (242 ^ 2 + Int.natAbs ((242 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 242 ^ 2 + Int.natAbs ((242 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 8753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (242 ^ 2 + Int.natAbs ((242 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 242 ^ 2 + Int.natAbs ((242 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 22385 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (242 ^ 2 + Int.natAbs ((242 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 242 ^ 2 + Int.natAbs ((242 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 22201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (242 ^ 2 + Int.natAbs ((242 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 242 ^ 2 + Int.natAbs ((242 : ℤ) - (17 : ℤ)) ^ 2 = 137 * 797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_243 : ∃ p : ℕ, IsLeastPrimeSumSq 243 p ∧ p < 243 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (243 ^ 2 + Int.natAbs ((243 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 243 ^ 2 + Int.natAbs ((243 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 58565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (243 ^ 2 + Int.natAbs ((243 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 243 ^ 2 + Int.natAbs ((243 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 38883 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_244 : ∃ p : ℕ, IsLeastPrimeSumSq 244 p ∧ p < 244 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (244 ^ 2 + Int.natAbs ((244 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 244 ^ 2 + Int.natAbs ((244 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 59050 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_245 : ∃ p : ℕ, IsLeastPrimeSumSq 245 p ∧ p < 245 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (245 ^ 2 + Int.natAbs ((245 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 245 ^ 2 + Int.natAbs ((245 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 59537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_246 : ∃ p : ℕ, IsLeastPrimeSumSq 246 p ∧ p < 246 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (246 ^ 2 + Int.natAbs ((246 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 246 ^ 2 + Int.natAbs ((246 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 60026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (246 ^ 2 + Int.natAbs ((246 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 246 ^ 2 + Int.natAbs ((246 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 39855 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (246 ^ 2 + Int.natAbs ((246 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 246 ^ 2 + Int.natAbs ((246 : ℤ) - (5 : ℤ)) ^ 2 = 233 * 509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (246 ^ 2 + Int.natAbs ((246 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 246 ^ 2 + Int.natAbs ((246 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 9049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_247 : ∃ p : ℕ, IsLeastPrimeSumSq 247 p ∧ p < 247 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (247 ^ 2 + Int.natAbs ((247 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 247 ^ 2 + Int.natAbs ((247 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 60517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (247 ^ 2 + Int.natAbs ((247 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 247 ^ 2 + Int.natAbs ((247 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 24109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (247 ^ 2 + Int.natAbs ((247 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 247 ^ 2 + Int.natAbs ((247 : ℤ) - (5 : ℤ)) ^ 2 = 109 * 1097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (247 ^ 2 + Int.natAbs ((247 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 247 ^ 2 + Int.natAbs ((247 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 6977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (247 ^ 2 + Int.natAbs ((247 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 247 ^ 2 + Int.natAbs ((247 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 23341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (247 ^ 2 + Int.natAbs ((247 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 247 ^ 2 + Int.natAbs ((247 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 23153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_248 : ∃ p : ℕ, IsLeastPrimeSumSq 248 p ∧ p < 248 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (248 ^ 2 + Int.natAbs ((248 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 248 ^ 2 + Int.natAbs ((248 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 61010 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (248 ^ 2 + Int.natAbs ((248 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 248 ^ 2 + Int.natAbs ((248 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 2293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (248 ^ 2 + Int.natAbs ((248 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 248 ^ 2 + Int.natAbs ((248 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 4157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (248 ^ 2 + Int.natAbs ((248 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 248 ^ 2 + Int.natAbs ((248 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 23917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_249 : ∃ p : ℕ, IsLeastPrimeSumSq 249 p ∧ p < 249 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (249 ^ 2 + Int.natAbs ((249 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 249 ^ 2 + Int.natAbs ((249 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 61505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (249 ^ 2 + Int.natAbs ((249 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 249 ^ 2 + Int.natAbs ((249 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 40839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (249 ^ 2 + Int.natAbs ((249 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 249 ^ 2 + Int.natAbs ((249 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 9349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (249 ^ 2 + Int.natAbs ((249 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 249 ^ 2 + Int.natAbs ((249 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 24113 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (249 ^ 2 + Int.natAbs ((249 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 249 ^ 2 + Int.natAbs ((249 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 23729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (249 ^ 2 + Int.natAbs ((249 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 249 ^ 2 + Int.natAbs ((249 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 3181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (249 ^ 2 + Int.natAbs ((249 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 249 ^ 2 + Int.natAbs ((249 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 23165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_250 : ∃ p : ℕ, IsLeastPrimeSumSq 250 p ∧ p < 250 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (250 ^ 2 + Int.natAbs ((250 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 250 ^ 2 + Int.natAbs ((250 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 62002 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (250 ^ 2 + Int.natAbs ((250 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 250 ^ 2 + Int.natAbs ((250 : ℤ) - (3 : ℤ)) ^ 2 = 113 * 1093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (250 ^ 2 + Int.natAbs ((250 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 250 ^ 2 + Int.natAbs ((250 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 24505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (250 ^ 2 + Int.natAbs ((250 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 250 ^ 2 + Int.natAbs ((250 : ℤ) - (7 : ℤ)) ^ 2 = 197 * 617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (250 ^ 2 + Int.natAbs ((250 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 250 ^ 2 + Int.natAbs ((250 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 3233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_251 : ∃ p : ℕ, IsLeastPrimeSumSq 251 p ∧ p < 251 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (251 ^ 2 + Int.natAbs ((251 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 251 ^ 2 + Int.natAbs ((251 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 62501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (251 ^ 2 + Int.natAbs ((251 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 251 ^ 2 + Int.natAbs ((251 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 24901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_252 : ∃ p : ℕ, IsLeastPrimeSumSq 252 p ∧ p < 252 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (252 ^ 2 + Int.natAbs ((252 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 252 ^ 2 + Int.natAbs ((252 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 63002 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (252 ^ 2 + Int.natAbs ((252 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 252 ^ 2 + Int.natAbs ((252 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 41835 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_253 : ∃ p : ℕ, IsLeastPrimeSumSq 253 p ∧ p < 253 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (253 ^ 2 + Int.natAbs ((253 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 253 ^ 2 + Int.natAbs ((253 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 63505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (253 ^ 2 + Int.natAbs ((253 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 253 ^ 2 + Int.natAbs ((253 : ℤ) - (3 : ℤ)) ^ 2 = 73 * 1733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (253 ^ 2 + Int.natAbs ((253 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 253 ^ 2 + Int.natAbs ((253 : ℤ) - (5 : ℤ)) ^ 2 = 313 * 401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (253 ^ 2 + Int.natAbs ((253 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 253 ^ 2 + Int.natAbs ((253 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 24905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (253 ^ 2 + Int.natAbs ((253 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 253 ^ 2 + Int.natAbs ((253 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 11143 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_254 : ∃ p : ℕ, IsLeastPrimeSumSq 254 p ∧ p < 254 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (254 ^ 2 + Int.natAbs ((254 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 254 ^ 2 + Int.natAbs ((254 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 64010 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (254 ^ 2 + Int.natAbs ((254 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 254 ^ 2 + Int.natAbs ((254 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 9809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_255 : ∃ p : ℕ, IsLeastPrimeSumSq 255 p ∧ p < 255 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (255 ^ 2 + Int.natAbs ((255 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 255 ^ 2 + Int.natAbs ((255 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 64517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (255 ^ 2 + Int.natAbs ((255 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 255 ^ 2 + Int.natAbs ((255 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 42843 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (255 ^ 2 + Int.natAbs ((255 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 255 ^ 2 + Int.natAbs ((255 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 25505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (255 ^ 2 + Int.natAbs ((255 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 255 ^ 2 + Int.natAbs ((255 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 9733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_256 : ∃ p : ℕ, IsLeastPrimeSumSq 256 p ∧ p < 256 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (256 ^ 2 + Int.natAbs ((256 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 256 ^ 2 + Int.natAbs ((256 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 65026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (256 ^ 2 + Int.natAbs ((256 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 256 ^ 2 + Int.natAbs ((256 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 25909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (256 ^ 2 + Int.natAbs ((256 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 256 ^ 2 + Int.natAbs ((256 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 7561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (256 ^ 2 + Int.natAbs ((256 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 256 ^ 2 + Int.natAbs ((256 : ℤ) - (7 : ℤ)) ^ 2 = 89 * 1433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (256 ^ 2 + Int.natAbs ((256 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 256 ^ 2 + Int.natAbs ((256 : ℤ) - (11 : ℤ)) ^ 2 = 241 * 521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (256 ^ 2 + Int.natAbs ((256 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 256 ^ 2 + Int.natAbs ((256 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 24917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (256 ^ 2 + Int.natAbs ((256 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 256 ^ 2 + Int.natAbs ((256 : ℤ) - (17 : ℤ)) ^ 2 = 173 * 709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (256 ^ 2 + Int.natAbs ((256 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 256 ^ 2 + Int.natAbs ((256 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 24341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (256 ^ 2 + Int.natAbs ((256 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 256 ^ 2 + Int.natAbs ((256 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 23965 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (256 ^ 2 + Int.natAbs ((256 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 256 ^ 2 + Int.natAbs ((256 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 23413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (256 ^ 2 + Int.natAbs ((256 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 256 ^ 2 + Int.natAbs ((256 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 6833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_257 : ∃ p : ℕ, IsLeastPrimeSumSq 257 p ∧ p < 257 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (257 ^ 2 + Int.natAbs ((257 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 257 ^ 2 + Int.natAbs ((257 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 65537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (257 ^ 2 + Int.natAbs ((257 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 257 ^ 2 + Int.natAbs ((257 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 26113 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_258 : ∃ p : ℕ, IsLeastPrimeSumSq 258 p ∧ p < 258 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (258 ^ 2 + Int.natAbs ((258 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 258 ^ 2 + Int.natAbs ((258 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 66050 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (258 ^ 2 + Int.natAbs ((258 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 258 ^ 2 + Int.natAbs ((258 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 43863 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (258 ^ 2 + Int.natAbs ((258 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 258 ^ 2 + Int.natAbs ((258 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 3529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (258 ^ 2 + Int.natAbs ((258 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 258 ^ 2 + Int.natAbs ((258 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 25913 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (258 ^ 2 + Int.natAbs ((258 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 258 ^ 2 + Int.natAbs ((258 : ℤ) - (11 : ℤ)) ^ 2 = 193 * 661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (258 ^ 2 + Int.natAbs ((258 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 258 ^ 2 + Int.natAbs ((258 : ℤ) - (13 : ℤ)) ^ 2 = 277 * 457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (258 ^ 2 + Int.natAbs ((258 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 258 ^ 2 + Int.natAbs ((258 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 24929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (258 ^ 2 + Int.natAbs ((258 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 258 ^ 2 + Int.natAbs ((258 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 24737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_259 : ∃ p : ℕ, IsLeastPrimeSumSq 259 p ∧ p < 259 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (259 ^ 2 + Int.natAbs ((259 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 259 ^ 2 + Int.natAbs ((259 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 66565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (259 ^ 2 + Int.natAbs ((259 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 259 ^ 2 + Int.natAbs ((259 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 7801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (259 ^ 2 + Int.natAbs ((259 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 259 ^ 2 + Int.natAbs ((259 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 7741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (259 ^ 2 + Int.natAbs ((259 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 259 ^ 2 + Int.natAbs ((259 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 26117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (259 ^ 2 + Int.natAbs ((259 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 259 ^ 2 + Int.natAbs ((259 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 25717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_260 : ∃ p : ℕ, IsLeastPrimeSumSq 260 p ∧ p < 260 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (260 ^ 2 + Int.natAbs ((260 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 260 ^ 2 + Int.natAbs ((260 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 67082 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_261 : ∃ p : ℕ, IsLeastPrimeSumSq 261 p ∧ p < 261 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (261 ^ 2 + Int.natAbs ((261 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 261 ^ 2 + Int.natAbs ((261 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 67601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (261 ^ 2 + Int.natAbs ((261 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 261 ^ 2 + Int.natAbs ((261 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 44895 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_262 : ∃ p : ℕ, IsLeastPrimeSumSq 262 p ∧ p < 262 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (262 ^ 2 + Int.natAbs ((262 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 262 ^ 2 + Int.natAbs ((262 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 68122 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (262 ^ 2 + Int.natAbs ((262 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 262 ^ 2 + Int.natAbs ((262 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 27145 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (262 ^ 2 + Int.natAbs ((262 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 262 ^ 2 + Int.natAbs ((262 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 10361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_263 : ∃ p : ℕ, IsLeastPrimeSumSq 263 p ∧ p < 263 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (263 ^ 2 + Int.natAbs ((263 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 263 ^ 2 + Int.natAbs ((263 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 68645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_264 : ∃ p : ℕ, IsLeastPrimeSumSq 264 p ∧ p < 264 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (264 ^ 2 + Int.natAbs ((264 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 264 ^ 2 + Int.natAbs ((264 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 69170 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (264 ^ 2 + Int.natAbs ((264 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 264 ^ 2 + Int.natAbs ((264 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 45939 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_265 : ∃ p : ℕ, IsLeastPrimeSumSq 265 p ∧ p < 265 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (265 ^ 2 + Int.natAbs ((265 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 265 ^ 2 + Int.natAbs ((265 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 69697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_266 : ∃ p : ℕ, IsLeastPrimeSumSq 266 p ∧ p < 266 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (266 ^ 2 + Int.natAbs ((266 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 266 ^ 2 + Int.natAbs ((266 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 70226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (266 ^ 2 + Int.natAbs ((266 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 266 ^ 2 + Int.natAbs ((266 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 27985 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (266 ^ 2 + Int.natAbs ((266 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 266 ^ 2 + Int.natAbs ((266 : ℤ) - (5 : ℤ)) ^ 2 = 113 * 1229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (266 ^ 2 + Int.natAbs ((266 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 266 ^ 2 + Int.natAbs ((266 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 19691 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_267 : ∃ p : ℕ, IsLeastPrimeSumSq 267 p ∧ p < 267 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (267 ^ 2 + Int.natAbs ((267 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 267 ^ 2 + Int.natAbs ((267 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 70757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (267 ^ 2 + Int.natAbs ((267 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 267 ^ 2 + Int.natAbs ((267 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 46995 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (267 ^ 2 + Int.natAbs ((267 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 267 ^ 2 + Int.natAbs ((267 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 3413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_268 : ∃ p : ℕ, IsLeastPrimeSumSq 268 p ∧ p < 268 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (268 ^ 2 + Int.natAbs ((268 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 268 ^ 2 + Int.natAbs ((268 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 71290 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_269 : ∃ p : ℕ, IsLeastPrimeSumSq 269 p ∧ p < 269 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (269 ^ 2 + Int.natAbs ((269 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 269 ^ 2 + Int.natAbs ((269 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 71825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (269 ^ 2 + Int.natAbs ((269 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 269 ^ 2 + Int.natAbs ((269 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 11009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_270 : ∃ p : ℕ, IsLeastPrimeSumSq 270 p ∧ p < 270 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (270 ^ 2 + Int.natAbs ((270 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 270 ^ 2 + Int.natAbs ((270 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 72362 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (270 ^ 2 + Int.natAbs ((270 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 270 ^ 2 + Int.natAbs ((270 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 48063 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (270 ^ 2 + Int.natAbs ((270 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 270 ^ 2 + Int.natAbs ((270 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 28625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (270 ^ 2 + Int.natAbs ((270 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 270 ^ 2 + Int.natAbs ((270 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 8357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_271 : ∃ p : ℕ, IsLeastPrimeSumSq 271 p ∧ p < 271 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (271 ^ 2 + Int.natAbs ((271 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 271 ^ 2 + Int.natAbs ((271 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 72901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (271 ^ 2 + Int.natAbs ((271 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 271 ^ 2 + Int.natAbs ((271 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 29053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (271 ^ 2 + Int.natAbs ((271 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 271 ^ 2 + Int.natAbs ((271 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 3517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_272 : ∃ p : ℕ, IsLeastPrimeSumSq 272 p ∧ p < 272 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (272 ^ 2 + Int.natAbs ((272 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 272 ^ 2 + Int.natAbs ((272 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 73442 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (272 ^ 2 + Int.natAbs ((272 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 272 ^ 2 + Int.natAbs ((272 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 29269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (272 ^ 2 + Int.natAbs ((272 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 272 ^ 2 + Int.natAbs ((272 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 2741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (272 ^ 2 + Int.natAbs ((272 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 272 ^ 2 + Int.natAbs ((272 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 11093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (272 ^ 2 + Int.natAbs ((272 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 272 ^ 2 + Int.natAbs ((272 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 28421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (272 ^ 2 + Int.natAbs ((272 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 272 ^ 2 + Int.natAbs ((272 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 28213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (272 ^ 2 + Int.natAbs ((272 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 272 ^ 2 + Int.natAbs ((272 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 10693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_273 : ∃ p : ℕ, IsLeastPrimeSumSq 273 p ∧ p < 273 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (273 ^ 2 + Int.natAbs ((273 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 273 ^ 2 + Int.natAbs ((273 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 73985 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (273 ^ 2 + Int.natAbs ((273 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 273 ^ 2 + Int.natAbs ((273 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 49143 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (273 ^ 2 + Int.natAbs ((273 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 273 ^ 2 + Int.natAbs ((273 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 8609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (273 ^ 2 + Int.natAbs ((273 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 273 ^ 2 + Int.natAbs ((273 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 29057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (273 ^ 2 + Int.natAbs ((273 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 273 ^ 2 + Int.natAbs ((273 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 4937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (273 ^ 2 + Int.natAbs ((273 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 273 ^ 2 + Int.natAbs ((273 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 10933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (273 ^ 2 + Int.natAbs ((273 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 273 ^ 2 + Int.natAbs ((273 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 28013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (273 ^ 2 + Int.natAbs ((273 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 273 ^ 2 + Int.natAbs ((273 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 27809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_274 : ∃ p : ℕ, IsLeastPrimeSumSq 274 p ∧ p < 274 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (274 ^ 2 + Int.natAbs ((274 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 274 ^ 2 + Int.natAbs ((274 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 74530 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_275 : ∃ p : ℕ, IsLeastPrimeSumSq 275 p ∧ p < 275 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (275 ^ 2 + Int.natAbs ((275 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 275 ^ 2 + Int.natAbs ((275 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 75077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (275 ^ 2 + Int.natAbs ((275 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 275 ^ 2 + Int.natAbs ((275 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 3649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (275 ^ 2 + Int.natAbs ((275 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 275 ^ 2 + Int.natAbs ((275 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 29705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_276 : ∃ p : ℕ, IsLeastPrimeSumSq 276 p ∧ p < 276 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (276 ^ 2 + Int.natAbs ((276 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 276 ^ 2 + Int.natAbs ((276 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 75626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (276 ^ 2 + Int.natAbs ((276 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 276 ^ 2 + Int.natAbs ((276 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 50235 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (276 ^ 2 + Int.natAbs ((276 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 276 ^ 2 + Int.natAbs ((276 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 11509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_277 : ∃ p : ℕ, IsLeastPrimeSumSq 277 p ∧ p < 277 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (277 ^ 2 + Int.natAbs ((277 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 277 ^ 2 + Int.natAbs ((277 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 76177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (277 ^ 2 + Int.natAbs ((277 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 277 ^ 2 + Int.natAbs ((277 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 30361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (277 ^ 2 + Int.natAbs ((277 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 277 ^ 2 + Int.natAbs ((277 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 5197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_278 : ∃ p : ℕ, IsLeastPrimeSumSq 278 p ∧ p < 278 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (278 ^ 2 + Int.natAbs ((278 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 278 ^ 2 + Int.natAbs ((278 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 76730 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_279 : ∃ p : ℕ, IsLeastPrimeSumSq 279 p ∧ p < 279 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (279 ^ 2 + Int.natAbs ((279 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 279 ^ 2 + Int.natAbs ((279 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 77285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (279 ^ 2 + Int.natAbs ((279 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 279 ^ 2 + Int.natAbs ((279 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 51339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (279 ^ 2 + Int.natAbs ((279 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 279 ^ 2 + Int.natAbs ((279 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 5273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (279 ^ 2 + Int.natAbs ((279 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 279 ^ 2 + Int.natAbs ((279 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 30365 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (279 ^ 2 + Int.natAbs ((279 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 279 ^ 2 + Int.natAbs ((279 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 29933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (279 ^ 2 + Int.natAbs ((279 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 279 ^ 2 + Int.natAbs ((279 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 8741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (279 ^ 2 + Int.natAbs ((279 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 279 ^ 2 + Int.natAbs ((279 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 29297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_280 : ∃ p : ℕ, IsLeastPrimeSumSq 280 p ∧ p < 280 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (280 ^ 2 + Int.natAbs ((280 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 280 ^ 2 + Int.natAbs ((280 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 77842 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (280 ^ 2 + Int.natAbs ((280 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 280 ^ 2 + Int.natAbs ((280 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 11933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (280 ^ 2 + Int.natAbs ((280 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 280 ^ 2 + Int.natAbs ((280 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 30805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (280 ^ 2 + Int.natAbs ((280 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 280 ^ 2 + Int.natAbs ((280 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 21847 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (280 ^ 2 + Int.natAbs ((280 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 280 ^ 2 + Int.natAbs ((280 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 11597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_281 : ∃ p : ℕ, IsLeastPrimeSumSq 281 p ∧ p < 281 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (281 ^ 2 + Int.natAbs ((281 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 281 ^ 2 + Int.natAbs ((281 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 78401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (281 ^ 2 + Int.natAbs ((281 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 281 ^ 2 + Int.natAbs ((281 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 31249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_282 : ∃ p : ℕ, IsLeastPrimeSumSq 282 p ∧ p < 282 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (282 ^ 2 + Int.natAbs ((282 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 282 ^ 2 + Int.natAbs ((282 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 78962 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (282 ^ 2 + Int.natAbs ((282 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 282 ^ 2 + Int.natAbs ((282 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 52455 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_283 : ∃ p : ℕ, IsLeastPrimeSumSq 283 p ∧ p < 283 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (283 ^ 2 + Int.natAbs ((283 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 283 ^ 2 + Int.natAbs ((283 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 79525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_284 : ∃ p : ℕ, IsLeastPrimeSumSq 284 p ∧ p < 284 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (284 ^ 2 + Int.natAbs ((284 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 284 ^ 2 + Int.natAbs ((284 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 80090 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_285 : ∃ p : ℕ, IsLeastPrimeSumSq 285 p ∧ p < 285 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (285 ^ 2 + Int.natAbs ((285 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 285 ^ 2 + Int.natAbs ((285 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 80657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (285 ^ 2 + Int.natAbs ((285 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 285 ^ 2 + Int.natAbs ((285 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 53583 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (285 ^ 2 + Int.natAbs ((285 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 285 ^ 2 + Int.natAbs ((285 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 31925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (285 ^ 2 + Int.natAbs ((285 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 285 ^ 2 + Int.natAbs ((285 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 12193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (285 ^ 2 + Int.natAbs ((285 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 285 ^ 2 + Int.natAbs ((285 : ℤ) - (11 : ℤ)) ^ 2 = 149 * 1049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_286 : ∃ p : ℕ, IsLeastPrimeSumSq 286 p ∧ p < 286 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (286 ^ 2 + Int.natAbs ((286 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 286 ^ 2 + Int.natAbs ((286 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 81226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (286 ^ 2 + Int.natAbs ((286 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 286 ^ 2 + Int.natAbs ((286 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 32377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_287 : ∃ p : ℕ, IsLeastPrimeSumSq 287 p ∧ p < 287 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (287 ^ 2 + Int.natAbs ((287 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 287 ^ 2 + Int.natAbs ((287 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 81797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (287 ^ 2 + Int.natAbs ((287 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 287 ^ 2 + Int.natAbs ((287 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 32605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (287 ^ 2 + Int.natAbs ((287 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 287 ^ 2 + Int.natAbs ((287 : ℤ) - (5 : ℤ)) ^ 2 = 97 * 1669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (287 ^ 2 + Int.natAbs ((287 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 287 ^ 2 + Int.natAbs ((287 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 22967 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (287 ^ 2 + Int.natAbs ((287 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 287 ^ 2 + Int.natAbs ((287 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 31709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (287 ^ 2 + Int.natAbs ((287 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 287 ^ 2 + Int.natAbs ((287 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 31489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_288 : ∃ p : ℕ, IsLeastPrimeSumSq 288 p ∧ p < 288 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (288 ^ 2 + Int.natAbs ((288 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 288 ^ 2 + Int.natAbs ((288 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 82370 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (288 ^ 2 + Int.natAbs ((288 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 288 ^ 2 + Int.natAbs ((288 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 54723 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (288 ^ 2 + Int.natAbs ((288 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 288 ^ 2 + Int.natAbs ((288 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 12541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (288 ^ 2 + Int.natAbs ((288 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 288 ^ 2 + Int.natAbs ((288 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 32381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_289 : ∃ p : ℕ, IsLeastPrimeSumSq 289 p ∧ p < 289 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (289 ^ 2 + Int.natAbs ((289 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 289 ^ 2 + Int.natAbs ((289 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 82945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_290 : ∃ p : ℕ, IsLeastPrimeSumSq 290 p ∧ p < 290 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (290 ^ 2 + Int.natAbs ((290 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 290 ^ 2 + Int.natAbs ((290 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 83522 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (290 ^ 2 + Int.natAbs ((290 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 290 ^ 2 + Int.natAbs ((290 : ℤ) - (3 : ℤ)) ^ 2 = 61 * 2729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (290 ^ 2 + Int.natAbs ((290 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 290 ^ 2 + Int.natAbs ((290 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 33065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (290 ^ 2 + Int.natAbs ((290 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 290 ^ 2 + Int.natAbs ((290 : ℤ) - (7 : ℤ)) ^ 2 = 113 * 1453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (290 ^ 2 + Int.natAbs ((290 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 290 ^ 2 + Int.natAbs ((290 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 12457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_291 : ∃ p : ℕ, IsLeastPrimeSumSq 291 p ∧ p < 291 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (291 ^ 2 + Int.natAbs ((291 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 291 ^ 2 + Int.natAbs ((291 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 84101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (291 ^ 2 + Int.natAbs ((291 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 291 ^ 2 + Int.natAbs ((291 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 55875 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (291 ^ 2 + Int.natAbs ((291 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 291 ^ 2 + Int.natAbs ((291 : ℤ) - (5 : ℤ)) ^ 2 = 277 * 601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (291 ^ 2 + Int.natAbs ((291 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 291 ^ 2 + Int.natAbs ((291 : ℤ) - (7 : ℤ)) ^ 2 = 101 * 1637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (291 ^ 2 + Int.natAbs ((291 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 291 ^ 2 + Int.natAbs ((291 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 9593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (291 ^ 2 + Int.natAbs ((291 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 291 ^ 2 + Int.natAbs ((291 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 32393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (291 ^ 2 + Int.natAbs ((291 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 291 ^ 2 + Int.natAbs ((291 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 12289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (291 ^ 2 + Int.natAbs ((291 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 291 ^ 2 + Int.natAbs ((291 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 31733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (291 ^ 2 + Int.natAbs ((291 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 291 ^ 2 + Int.natAbs ((291 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 31301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (291 ^ 2 + Int.natAbs ((291 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 291 ^ 2 + Int.natAbs ((291 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 30665 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (291 ^ 2 + Int.natAbs ((291 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 291 ^ 2 + Int.natAbs ((291 : ℤ) - (31 : ℤ)) ^ 2 = 197 * 773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_292 : ∃ p : ℕ, IsLeastPrimeSumSq 292 p ∧ p < 292 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (292 ^ 2 + Int.natAbs ((292 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 292 ^ 2 + Int.natAbs ((292 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 84682 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (292 ^ 2 + Int.natAbs ((292 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 292 ^ 2 + Int.natAbs ((292 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 33757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_293 : ∃ p : ℕ, IsLeastPrimeSumSq 293 p ∧ p < 293 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (293 ^ 2 + Int.natAbs ((293 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 293 ^ 2 + Int.natAbs ((293 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 85265 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (293 ^ 2 + Int.natAbs ((293 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 293 ^ 2 + Int.natAbs ((293 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 13073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (293 ^ 2 + Int.natAbs ((293 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 293 ^ 2 + Int.natAbs ((293 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 9929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (293 ^ 2 + Int.natAbs ((293 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 293 ^ 2 + Int.natAbs ((293 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 33529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (293 ^ 2 + Int.natAbs ((293 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 293 ^ 2 + Int.natAbs ((293 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 12721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_294 : ∃ p : ℕ, IsLeastPrimeSumSq 294 p ∧ p < 294 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (294 ^ 2 + Int.natAbs ((294 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 294 ^ 2 + Int.natAbs ((294 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 85850 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (294 ^ 2 + Int.natAbs ((294 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 294 ^ 2 + Int.natAbs ((294 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 57039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_295 : ∃ p : ℕ, IsLeastPrimeSumSq 295 p ∧ p < 295 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (295 ^ 2 + Int.natAbs ((295 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 295 ^ 2 + Int.natAbs ((295 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 86437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (295 ^ 2 + Int.natAbs ((295 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 295 ^ 2 + Int.natAbs ((295 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 13253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (295 ^ 2 + Int.natAbs ((295 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 295 ^ 2 + Int.natAbs ((295 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 34225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (295 ^ 2 + Int.natAbs ((295 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 295 ^ 2 + Int.natAbs ((295 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 5861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (295 ^ 2 + Int.natAbs ((295 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 295 ^ 2 + Int.natAbs ((295 : ℤ) - (11 : ℤ)) ^ 2 = 73 * 2297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (295 ^ 2 + Int.natAbs ((295 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 295 ^ 2 + Int.natAbs ((295 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 9797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_296 : ∃ p : ℕ, IsLeastPrimeSumSq 296 p ∧ p < 296 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (296 ^ 2 + Int.natAbs ((296 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 296 ^ 2 + Int.natAbs ((296 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 87026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (296 ^ 2 + Int.natAbs ((296 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 296 ^ 2 + Int.natAbs ((296 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 34693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_297 : ∃ p : ℕ, IsLeastPrimeSumSq 297 p ∧ p < 297 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (297 ^ 2 + Int.natAbs ((297 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 297 ^ 2 + Int.natAbs ((297 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 87617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (297 ^ 2 + Int.natAbs ((297 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 297 ^ 2 + Int.natAbs ((297 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 58215 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_298 : ∃ p : ℕ, IsLeastPrimeSumSq 298 p ∧ p < 298 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (298 ^ 2 + Int.natAbs ((298 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 298 ^ 2 + Int.natAbs ((298 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 88210 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_299 : ∃ p : ℕ, IsLeastPrimeSumSq 299 p ∧ p < 299 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (299 ^ 2 + Int.natAbs ((299 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 299 ^ 2 + Int.natAbs ((299 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 88805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (299 ^ 2 + Int.natAbs ((299 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 299 ^ 2 + Int.natAbs ((299 : ℤ) - (3 : ℤ)) ^ 2 = 229 * 773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_300 : ∃ p : ℕ, IsLeastPrimeSumSq 300 p ∧ p < 300 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (300 ^ 2 + Int.natAbs ((300 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 300 ^ 2 + Int.natAbs ((300 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 89402 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (300 ^ 2 + Int.natAbs ((300 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 300 ^ 2 + Int.natAbs ((300 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 59403 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (300 ^ 2 + Int.natAbs ((300 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 300 ^ 2 + Int.natAbs ((300 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 35405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (300 ^ 2 + Int.natAbs ((300 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 300 ^ 2 + Int.natAbs ((300 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 4289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (300 ^ 2 + Int.natAbs ((300 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 300 ^ 2 + Int.natAbs ((300 : ℤ) - (11 : ℤ)) ^ 2 = 73 * 2377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (300 ^ 2 + Int.natAbs ((300 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 300 ^ 2 + Int.natAbs ((300 : ℤ) - (13 : ℤ)) ^ 2 = 97 * 1777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (300 ^ 2 + Int.natAbs ((300 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 300 ^ 2 + Int.natAbs ((300 : ℤ) - (17 : ℤ)) ^ 2 = 37 * 4597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (300 ^ 2 + Int.natAbs ((300 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 300 ^ 2 + Int.natAbs ((300 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 12997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (300 ^ 2 + Int.natAbs ((300 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 300 ^ 2 + Int.natAbs ((300 : ℤ) - (23 : ℤ)) ^ 2 = 137 * 1217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (300 ^ 2 + Int.natAbs ((300 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 300 ^ 2 + Int.natAbs ((300 : ℤ) - (29 : ℤ)) ^ 2 = 137 * 1193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (300 ^ 2 + Int.natAbs ((300 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 300 ^ 2 + Int.natAbs ((300 : ℤ) - (31 : ℤ)) ^ 2 = 229 * 709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_301 : ∃ p : ℕ, IsLeastPrimeSumSq 301 p ∧ p < 301 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (301 ^ 2 + Int.natAbs ((301 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 301 ^ 2 + Int.natAbs ((301 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 90001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (301 ^ 2 + Int.natAbs ((301 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 301 ^ 2 + Int.natAbs ((301 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 35881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (301 ^ 2 + Int.natAbs ((301 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 301 ^ 2 + Int.natAbs ((301 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 13709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (301 ^ 2 + Int.natAbs ((301 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 301 ^ 2 + Int.natAbs ((301 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 25291 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (301 ^ 2 + Int.natAbs ((301 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 301 ^ 2 + Int.natAbs ((301 : ℤ) - (11 : ℤ)) ^ 2 = 41 * 4261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (301 ^ 2 + Int.natAbs ((301 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 301 ^ 2 + Int.natAbs ((301 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 34709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (301 ^ 2 + Int.natAbs ((301 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 301 ^ 2 + Int.natAbs ((301 : ℤ) - (17 : ℤ)) ^ 2 = 41 * 4177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (301 ^ 2 + Int.natAbs ((301 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 301 ^ 2 + Int.natAbs ((301 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 34025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (301 ^ 2 + Int.natAbs ((301 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 301 ^ 2 + Int.natAbs ((301 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 33577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (301 ^ 2 + Int.natAbs ((301 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 301 ^ 2 + Int.natAbs ((301 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 32917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (301 ^ 2 + Int.natAbs ((301 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 301 ^ 2 + Int.natAbs ((301 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 12577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (301 ^ 2 + Int.natAbs ((301 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 301 ^ 2 + Int.natAbs ((301 : ℤ) - (37 : ℤ)) ^ 2 = 157 * 1021 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_302 : ∃ p : ℕ, IsLeastPrimeSumSq 302 p ∧ p < 302 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (302 ^ 2 + Int.natAbs ((302 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 302 ^ 2 + Int.natAbs ((302 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 90602 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (302 ^ 2 + Int.natAbs ((302 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 302 ^ 2 + Int.natAbs ((302 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 36121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (302 ^ 2 + Int.natAbs ((302 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 302 ^ 2 + Int.natAbs ((302 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 13801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (302 ^ 2 + Int.natAbs ((302 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 302 ^ 2 + Int.natAbs ((302 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 4817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (302 ^ 2 + Int.natAbs ((302 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 302 ^ 2 + Int.natAbs ((302 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 35177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (302 ^ 2 + Int.natAbs ((302 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 302 ^ 2 + Int.natAbs ((302 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 34945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (302 ^ 2 + Int.natAbs ((302 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 302 ^ 2 + Int.natAbs ((302 : ℤ) - (17 : ℤ)) ^ 2 = 269 * 641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_303 : ∃ p : ℕ, IsLeastPrimeSumSq 303 p ∧ p < 303 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (303 ^ 2 + Int.natAbs ((303 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 303 ^ 2 + Int.natAbs ((303 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 91205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (303 ^ 2 + Int.natAbs ((303 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 303 ^ 2 + Int.natAbs ((303 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 60603 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (303 ^ 2 + Int.natAbs ((303 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 303 ^ 2 + Int.natAbs ((303 : ℤ) - (5 : ℤ)) ^ 2 = 109 * 1657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (303 ^ 2 + Int.natAbs ((303 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 303 ^ 2 + Int.natAbs ((303 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 35885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (303 ^ 2 + Int.natAbs ((303 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 303 ^ 2 + Int.natAbs ((303 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 13621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_304 : ∃ p : ℕ, IsLeastPrimeSumSq 304 p ∧ p < 304 := by
  refine ⟨59, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 91810 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (3 : ℤ)) ^ 2 = 397 * 461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (5 : ℤ)) ^ 2 = 113 * 1609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 36125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 35653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (13 : ℤ)) ^ 2 = 409 * 433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 34957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 13357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 10081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (29 : ℤ)) ^ 2 = 197 * 853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 33389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 32741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 32317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (43 : ℤ)) ^ 2 = 13 * 12349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 31693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (304 ^ 2 + Int.natAbs ((304 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 304 ^ 2 + Int.natAbs ((304 : ℤ) - (53 : ℤ)) ^ 2 = 73 * 2129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_305 : ∃ p : ℕ, IsLeastPrimeSumSq 305 p ∧ p < 305 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (305 ^ 2 + Int.natAbs ((305 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 305 ^ 2 + Int.natAbs ((305 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 92417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (305 ^ 2 + Int.natAbs ((305 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 305 ^ 2 + Int.natAbs ((305 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 10837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (305 ^ 2 + Int.natAbs ((305 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 305 ^ 2 + Int.natAbs ((305 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 36605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (305 ^ 2 + Int.natAbs ((305 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 305 ^ 2 + Int.natAbs ((305 : ℤ) - (7 : ℤ)) ^ 2 = 349 * 521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_306 : ∃ p : ℕ, IsLeastPrimeSumSq 306 p ∧ p < 306 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (306 ^ 2 + Int.natAbs ((306 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 306 ^ 2 + Int.natAbs ((306 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 93026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (306 ^ 2 + Int.natAbs ((306 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 306 ^ 2 + Int.natAbs ((306 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 61815 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (306 ^ 2 + Int.natAbs ((306 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 306 ^ 2 + Int.natAbs ((306 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 6353 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_307 : ∃ p : ℕ, IsLeastPrimeSumSq 307 p ∧ p < 307 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (307 ^ 2 + Int.natAbs ((307 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 307 ^ 2 + Int.natAbs ((307 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 93637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (307 ^ 2 + Int.natAbs ((307 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 307 ^ 2 + Int.natAbs ((307 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 37333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (307 ^ 2 + Int.natAbs ((307 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 307 ^ 2 + Int.natAbs ((307 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 10909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (307 ^ 2 + Int.natAbs ((307 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 307 ^ 2 + Int.natAbs ((307 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 14173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (307 ^ 2 + Int.natAbs ((307 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 307 ^ 2 + Int.natAbs ((307 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 36373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (307 ^ 2 + Int.natAbs ((307 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 307 ^ 2 + Int.natAbs ((307 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 36137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_308 : ∃ p : ℕ, IsLeastPrimeSumSq 308 p ∧ p < 308 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (308 ^ 2 + Int.natAbs ((308 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 308 ^ 2 + Int.natAbs ((308 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 94250 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (308 ^ 2 + Int.natAbs ((308 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 308 ^ 2 + Int.natAbs ((308 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 14453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (308 ^ 2 + Int.natAbs ((308 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 308 ^ 2 + Int.natAbs ((308 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 6437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (308 ^ 2 + Int.natAbs ((308 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 308 ^ 2 + Int.natAbs ((308 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 37093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (308 ^ 2 + Int.natAbs ((308 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 308 ^ 2 + Int.natAbs ((308 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 16643 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_309 : ∃ p : ℕ, IsLeastPrimeSumSq 309 p ∧ p < 309 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (309 ^ 2 + Int.natAbs ((309 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 309 ^ 2 + Int.natAbs ((309 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 94865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (309 ^ 2 + Int.natAbs ((309 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 309 ^ 2 + Int.natAbs ((309 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 63039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_310 : ∃ p : ℕ, IsLeastPrimeSumSq 310 p ∧ p < 310 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (310 ^ 2 + Int.natAbs ((310 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 310 ^ 2 + Int.natAbs ((310 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 95482 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (310 ^ 2 + Int.natAbs ((310 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 310 ^ 2 + Int.natAbs ((310 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 11197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (310 ^ 2 + Int.natAbs ((310 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 310 ^ 2 + Int.natAbs ((310 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 37825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_311 : ∃ p : ℕ, IsLeastPrimeSumSq 311 p ∧ p < 311 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (311 ^ 2 + Int.natAbs ((311 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 311 ^ 2 + Int.natAbs ((311 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 96101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (311 ^ 2 + Int.natAbs ((311 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 311 ^ 2 + Int.natAbs ((311 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 38317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_312 : ∃ p : ℕ, IsLeastPrimeSumSq 312 p ∧ p < 312 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (312 ^ 2 + Int.natAbs ((312 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 312 ^ 2 + Int.natAbs ((312 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 96722 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (312 ^ 2 + Int.natAbs ((312 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 312 ^ 2 + Int.natAbs ((312 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 64275 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (312 ^ 2 + Int.natAbs ((312 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 312 ^ 2 + Int.natAbs ((312 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 4673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_313 : ∃ p : ℕ, IsLeastPrimeSumSq 313 p ∧ p < 313 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (313 ^ 2 + Int.natAbs ((313 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 313 ^ 2 + Int.natAbs ((313 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 97345 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_314 : ∃ p : ℕ, IsLeastPrimeSumSq 314 p ∧ p < 314 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (314 ^ 2 + Int.natAbs ((314 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 314 ^ 2 + Int.natAbs ((314 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 97970 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (314 ^ 2 + Int.natAbs ((314 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 314 ^ 2 + Int.natAbs ((314 : ℤ) - (3 : ℤ)) ^ 2 = 173 * 1129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (314 ^ 2 + Int.natAbs ((314 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 314 ^ 2 + Int.natAbs ((314 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 14929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (314 ^ 2 + Int.natAbs ((314 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 314 ^ 2 + Int.natAbs ((314 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 38569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (314 ^ 2 + Int.natAbs ((314 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 314 ^ 2 + Int.natAbs ((314 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 38081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (314 ^ 2 + Int.natAbs ((314 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 314 ^ 2 + Int.natAbs ((314 : ℤ) - (13 : ℤ)) ^ 2 = 137 * 1381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (314 ^ 2 + Int.natAbs ((314 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 314 ^ 2 + Int.natAbs ((314 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 37361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_315 : ∃ p : ℕ, IsLeastPrimeSumSq 315 p ∧ p < 315 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (315 ^ 2 + Int.natAbs ((315 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 315 ^ 2 + Int.natAbs ((315 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 98597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (315 ^ 2 + Int.natAbs ((315 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 315 ^ 2 + Int.natAbs ((315 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 65523 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (315 ^ 2 + Int.natAbs ((315 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 315 ^ 2 + Int.natAbs ((315 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 39065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (315 ^ 2 + Int.natAbs ((315 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 315 ^ 2 + Int.natAbs ((315 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 27727 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (315 ^ 2 + Int.natAbs ((315 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 315 ^ 2 + Int.natAbs ((315 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 11273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (315 ^ 2 + Int.natAbs ((315 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 315 ^ 2 + Int.natAbs ((315 : ℤ) - (13 : ℤ)) ^ 2 = 53 * 3593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_316 : ∃ p : ℕ, IsLeastPrimeSumSq 316 p ∧ p < 316 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (316 ^ 2 + Int.natAbs ((316 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 316 ^ 2 + Int.natAbs ((316 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 99226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (316 ^ 2 + Int.natAbs ((316 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 316 ^ 2 + Int.natAbs ((316 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 39565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (316 ^ 2 + Int.natAbs ((316 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 316 ^ 2 + Int.natAbs ((316 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 3709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (316 ^ 2 + Int.natAbs ((316 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 316 ^ 2 + Int.natAbs ((316 : ℤ) - (7 : ℤ)) ^ 2 = 229 * 853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (316 ^ 2 + Int.natAbs ((316 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 316 ^ 2 + Int.natAbs ((316 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 14837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (316 ^ 2 + Int.natAbs ((316 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 316 ^ 2 + Int.natAbs ((316 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 38333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_317 : ∃ p : ℕ, IsLeastPrimeSumSq 317 p ∧ p < 317 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (317 ^ 2 + Int.natAbs ((317 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 317 ^ 2 + Int.natAbs ((317 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 99857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (317 ^ 2 + Int.natAbs ((317 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 317 ^ 2 + Int.natAbs ((317 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 39817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (317 ^ 2 + Int.natAbs ((317 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 317 ^ 2 + Int.natAbs ((317 : ℤ) - (5 : ℤ)) ^ 2 = 181 * 1093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (317 ^ 2 + Int.natAbs ((317 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 317 ^ 2 + Int.natAbs ((317 : ℤ) - (7 : ℤ)) ^ 2 = 73 * 2693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (317 ^ 2 + Int.natAbs ((317 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 317 ^ 2 + Int.natAbs ((317 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 38825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (317 ^ 2 + Int.natAbs ((317 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 317 ^ 2 + Int.natAbs ((317 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 38581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (317 ^ 2 + Int.natAbs ((317 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 317 ^ 2 + Int.natAbs ((317 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 14653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (317 ^ 2 + Int.natAbs ((317 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 317 ^ 2 + Int.natAbs ((317 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 14561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (317 ^ 2 + Int.natAbs ((317 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 317 ^ 2 + Int.natAbs ((317 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 37385 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (317 ^ 2 + Int.natAbs ((317 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 317 ^ 2 + Int.natAbs ((317 : ℤ) - (29 : ℤ)) ^ 2 = 53 * 3461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (317 ^ 2 + Int.natAbs ((317 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 317 ^ 2 + Int.natAbs ((317 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 36457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_318 : ∃ p : ℕ, IsLeastPrimeSumSq 318 p ∧ p < 318 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (318 ^ 2 + Int.natAbs ((318 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 318 ^ 2 + Int.natAbs ((318 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 100490 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (318 ^ 2 + Int.natAbs ((318 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 318 ^ 2 + Int.natAbs ((318 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 66783 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (318 ^ 2 + Int.natAbs ((318 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 318 ^ 2 + Int.natAbs ((318 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 2237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (318 ^ 2 + Int.natAbs ((318 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 318 ^ 2 + Int.natAbs ((318 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 39569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (318 ^ 2 + Int.natAbs ((318 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 318 ^ 2 + Int.natAbs ((318 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 6737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_319 : ∃ p : ℕ, IsLeastPrimeSumSq 319 p ∧ p < 319 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (319 ^ 2 + Int.natAbs ((319 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 319 ^ 2 + Int.natAbs ((319 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 101125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (319 ^ 2 + Int.natAbs ((319 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 319 ^ 2 + Int.natAbs ((319 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 15509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_320 : ∃ p : ℕ, IsLeastPrimeSumSq 320 p ∧ p < 320 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (320 ^ 2 + Int.natAbs ((320 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 320 ^ 2 + Int.natAbs ((320 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 101762 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_321 : ∃ p : ℕ, IsLeastPrimeSumSq 321 p ∧ p < 321 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (321 ^ 2 + Int.natAbs ((321 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 321 ^ 2 + Int.natAbs ((321 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 102401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (321 ^ 2 + Int.natAbs ((321 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 321 ^ 2 + Int.natAbs ((321 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 68055 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (321 ^ 2 + Int.natAbs ((321 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 321 ^ 2 + Int.natAbs ((321 : ℤ) - (5 : ℤ)) ^ 2 = 137 * 1481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (321 ^ 2 + Int.natAbs ((321 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 321 ^ 2 + Int.natAbs ((321 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 11861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (321 ^ 2 + Int.natAbs ((321 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 321 ^ 2 + Int.natAbs ((321 : ℤ) - (11 : ℤ)) ^ 2 = 97 * 2053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (321 ^ 2 + Int.natAbs ((321 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 321 ^ 2 + Int.natAbs ((321 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 39581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_322 : ∃ p : ℕ, IsLeastPrimeSumSq 322 p ∧ p < 322 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (322 ^ 2 + Int.natAbs ((322 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 322 ^ 2 + Int.natAbs ((322 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 103042 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (322 ^ 2 + Int.natAbs ((322 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 322 ^ 2 + Int.natAbs ((322 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 41089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_323 : ∃ p : ℕ, IsLeastPrimeSumSq 323 p ∧ p < 323 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (323 ^ 2 + Int.natAbs ((323 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 323 ^ 2 + Int.natAbs ((323 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 103685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (323 ^ 2 + Int.natAbs ((323 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 323 ^ 2 + Int.natAbs ((323 : ℤ) - (3 : ℤ)) ^ 2 = 61 * 3389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_324 : ∃ p : ℕ, IsLeastPrimeSumSq 324 p ∧ p < 324 := by
  refine ⟨53, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (324 ^ 2 + Int.natAbs ((324 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 324 ^ 2 + Int.natAbs ((324 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 104330 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (324 ^ 2 + Int.natAbs ((324 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 324 ^ 2 + Int.natAbs ((324 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 69339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (324 ^ 2 + Int.natAbs ((324 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 324 ^ 2 + Int.natAbs ((324 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 12161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (324 ^ 2 + Int.natAbs ((324 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 324 ^ 2 + Int.natAbs ((324 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 41093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (324 ^ 2 + Int.natAbs ((324 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 324 ^ 2 + Int.natAbs ((324 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 40589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (324 ^ 2 + Int.natAbs ((324 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 324 ^ 2 + Int.natAbs ((324 : ℤ) - (13 : ℤ)) ^ 2 = 101 * 1997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (324 ^ 2 + Int.natAbs ((324 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 324 ^ 2 + Int.natAbs ((324 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 39845 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (324 ^ 2 + Int.natAbs ((324 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 324 ^ 2 + Int.natAbs ((324 : ℤ) - (19 : ℤ)) ^ 2 = 389 * 509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (324 ^ 2 + Int.natAbs ((324 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 324 ^ 2 + Int.natAbs ((324 : ℤ) - (23 : ℤ)) ^ 2 = 257 * 761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (324 ^ 2 + Int.natAbs ((324 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 324 ^ 2 + Int.natAbs ((324 : ℤ) - (29 : ℤ)) ^ 2 = 101 * 1901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (324 ^ 2 + Int.natAbs ((324 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 324 ^ 2 + Int.natAbs ((324 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 38165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (324 ^ 2 + Int.natAbs ((324 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 324 ^ 2 + Int.natAbs ((324 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 37469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (324 ^ 2 + Int.natAbs ((324 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 324 ^ 2 + Int.natAbs ((324 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 37013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (324 ^ 2 + Int.natAbs ((324 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 324 ^ 2 + Int.natAbs ((324 : ℤ) - (43 : ℤ)) ^ 2 = 13 * 14149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (324 ^ 2 + Int.natAbs ((324 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 324 ^ 2 + Int.natAbs ((324 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 36341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_325 : ∃ p : ℕ, IsLeastPrimeSumSq 325 p ∧ p < 325 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (325 ^ 2 + Int.natAbs ((325 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 325 ^ 2 + Int.natAbs ((325 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 104977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (325 ^ 2 + Int.natAbs ((325 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 325 ^ 2 + Int.natAbs ((325 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 5657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (325 ^ 2 + Int.natAbs ((325 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 325 ^ 2 + Int.natAbs ((325 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 41605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_326 : ∃ p : ℕ, IsLeastPrimeSumSq 326 p ∧ p < 326 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (326 ^ 2 + Int.natAbs ((326 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 326 ^ 2 + Int.natAbs ((326 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 105626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (326 ^ 2 + Int.natAbs ((326 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 326 ^ 2 + Int.natAbs ((326 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 42121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_327 : ∃ p : ℕ, IsLeastPrimeSumSq 327 p ∧ p < 327 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (327 ^ 2 + Int.natAbs ((327 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 327 ^ 2 + Int.natAbs ((327 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 106277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (327 ^ 2 + Int.natAbs ((327 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 327 ^ 2 + Int.natAbs ((327 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 70635 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (327 ^ 2 + Int.natAbs ((327 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 327 ^ 2 + Int.natAbs ((327 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 16201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (327 ^ 2 + Int.natAbs ((327 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 327 ^ 2 + Int.natAbs ((327 : ℤ) - (7 : ℤ)) ^ 2 = 353 * 593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (327 ^ 2 + Int.natAbs ((327 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 327 ^ 2 + Int.natAbs ((327 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 41357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (327 ^ 2 + Int.natAbs ((327 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 327 ^ 2 + Int.natAbs ((327 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 41105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (327 ^ 2 + Int.natAbs ((327 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 327 ^ 2 + Int.natAbs ((327 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 7001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (327 ^ 2 + Int.natAbs ((327 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 327 ^ 2 + Int.natAbs ((327 : ℤ) - (19 : ℤ)) ^ 2 = 373 * 541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (327 ^ 2 + Int.natAbs ((327 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 327 ^ 2 + Int.natAbs ((327 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 39869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_328 : ∃ p : ℕ, IsLeastPrimeSumSq 328 p ∧ p < 328 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (328 ^ 2 + Int.natAbs ((328 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 328 ^ 2 + Int.natAbs ((328 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 106930 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_329 : ∃ p : ℕ, IsLeastPrimeSumSq 329 p ∧ p < 329 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (329 ^ 2 + Int.natAbs ((329 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 329 ^ 2 + Int.natAbs ((329 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 107585 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_330 : ∃ p : ℕ, IsLeastPrimeSumSq 330 p ∧ p < 330 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (330 ^ 2 + Int.natAbs ((330 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 330 ^ 2 + Int.natAbs ((330 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 108242 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (330 ^ 2 + Int.natAbs ((330 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 330 ^ 2 + Int.natAbs ((330 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 71943 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (330 ^ 2 + Int.natAbs ((330 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 330 ^ 2 + Int.natAbs ((330 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 42905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_331 : ∃ p : ℕ, IsLeastPrimeSumSq 331 p ∧ p < 331 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (331 ^ 2 + Int.natAbs ((331 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 331 ^ 2 + Int.natAbs ((331 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 108901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (331 ^ 2 + Int.natAbs ((331 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 331 ^ 2 + Int.natAbs ((331 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 43429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (331 ^ 2 + Int.natAbs ((331 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 331 ^ 2 + Int.natAbs ((331 : ℤ) - (5 : ℤ)) ^ 2 = 101 * 2137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (331 ^ 2 + Int.natAbs ((331 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 331 ^ 2 + Int.natAbs ((331 : ℤ) - (7 : ℤ)) ^ 2 = 61 * 3517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (331 ^ 2 + Int.natAbs ((331 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 331 ^ 2 + Int.natAbs ((331 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 7309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (331 ^ 2 + Int.natAbs ((331 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 331 ^ 2 + Int.natAbs ((331 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 42137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (331 ^ 2 + Int.natAbs ((331 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 331 ^ 2 + Int.natAbs ((331 : ℤ) - (17 : ℤ)) ^ 2 = 41 * 5077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (331 ^ 2 + Int.natAbs ((331 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 331 ^ 2 + Int.natAbs ((331 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 41381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (331 ^ 2 + Int.natAbs ((331 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 331 ^ 2 + Int.natAbs ((331 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 40885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (331 ^ 2 + Int.natAbs ((331 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 331 ^ 2 + Int.natAbs ((331 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 40153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (331 ^ 2 + Int.natAbs ((331 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 331 ^ 2 + Int.natAbs ((331 : ℤ) - (31 : ℤ)) ^ 2 = 197 * 1013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_332 : ∃ p : ℕ, IsLeastPrimeSumSq 332 p ∧ p < 332 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (332 ^ 2 + Int.natAbs ((332 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 332 ^ 2 + Int.natAbs ((332 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 109562 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (332 ^ 2 + Int.natAbs ((332 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 332 ^ 2 + Int.natAbs ((332 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 43693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (332 ^ 2 + Int.natAbs ((332 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 332 ^ 2 + Int.natAbs ((332 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 5869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (332 ^ 2 + Int.natAbs ((332 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 332 ^ 2 + Int.natAbs ((332 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 12697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (332 ^ 2 + Int.natAbs ((332 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 332 ^ 2 + Int.natAbs ((332 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 42653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (332 ^ 2 + Int.natAbs ((332 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 332 ^ 2 + Int.natAbs ((332 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 42397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_333 : ∃ p : ℕ, IsLeastPrimeSumSq 333 p ∧ p < 333 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (333 ^ 2 + Int.natAbs ((333 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 333 ^ 2 + Int.natAbs ((333 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 110225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (333 ^ 2 + Int.natAbs ((333 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 333 ^ 2 + Int.natAbs ((333 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 73263 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (333 ^ 2 + Int.natAbs ((333 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 333 ^ 2 + Int.natAbs ((333 : ℤ) - (5 : ℤ)) ^ 2 = 197 * 1109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (333 ^ 2 + Int.natAbs ((333 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 333 ^ 2 + Int.natAbs ((333 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 43433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (333 ^ 2 + Int.natAbs ((333 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 333 ^ 2 + Int.natAbs ((333 : ℤ) - (11 : ℤ)) ^ 2 = 229 * 937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_334 : ∃ p : ℕ, IsLeastPrimeSumSq 334 p ∧ p < 334 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (334 ^ 2 + Int.natAbs ((334 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 334 ^ 2 + Int.natAbs ((334 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 110890 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (334 ^ 2 + Int.natAbs ((334 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 334 ^ 2 + Int.natAbs ((334 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 17009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_335 : ∃ p : ℕ, IsLeastPrimeSumSq 335 p ∧ p < 335 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (335 ^ 2 + Int.natAbs ((335 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 335 ^ 2 + Int.natAbs ((335 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 111557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (335 ^ 2 + Int.natAbs ((335 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 335 ^ 2 + Int.natAbs ((335 : ℤ) - (3 : ℤ)) ^ 2 = 181 * 1229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (335 ^ 2 + Int.natAbs ((335 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 335 ^ 2 + Int.natAbs ((335 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 44225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_336 : ∃ p : ℕ, IsLeastPrimeSumSq 336 p ∧ p < 336 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (336 ^ 2 + Int.natAbs ((336 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 336 ^ 2 + Int.natAbs ((336 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 112226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (336 ^ 2 + Int.natAbs ((336 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 336 ^ 2 + Int.natAbs ((336 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 74595 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (336 ^ 2 + Int.natAbs ((336 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 336 ^ 2 + Int.natAbs ((336 : ℤ) - (5 : ℤ)) ^ 2 = 149 * 1493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (336 ^ 2 + Int.natAbs ((336 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 336 ^ 2 + Int.natAbs ((336 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 31591 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_337 : ∃ p : ℕ, IsLeastPrimeSumSq 337 p ∧ p < 337 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (337 ^ 2 + Int.natAbs ((337 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 337 ^ 2 + Int.natAbs ((337 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 112897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (337 ^ 2 + Int.natAbs ((337 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 337 ^ 2 + Int.natAbs ((337 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 45025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (337 ^ 2 + Int.natAbs ((337 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 337 ^ 2 + Int.natAbs ((337 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 7717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (337 ^ 2 + Int.natAbs ((337 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 337 ^ 2 + Int.natAbs ((337 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 17113 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (337 ^ 2 + Int.natAbs ((337 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 337 ^ 2 + Int.natAbs ((337 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 43969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (337 ^ 2 + Int.natAbs ((337 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 337 ^ 2 + Int.natAbs ((337 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 43709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (337 ^ 2 + Int.natAbs ((337 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 337 ^ 2 + Int.natAbs ((337 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 16613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (337 ^ 2 + Int.natAbs ((337 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 337 ^ 2 + Int.natAbs ((337 : ℤ) - (19 : ℤ)) ^ 2 = 17 * 12629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (337 ^ 2 + Int.natAbs ((337 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 337 ^ 2 + Int.natAbs ((337 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 42433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_338 : ∃ p : ℕ, IsLeastPrimeSumSq 338 p ∧ p < 338 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (338 ^ 2 + Int.natAbs ((338 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 338 ^ 2 + Int.natAbs ((338 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 113570 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (338 ^ 2 + Int.natAbs ((338 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 338 ^ 2 + Int.natAbs ((338 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 4273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_339 : ∃ p : ℕ, IsLeastPrimeSumSq 339 p ∧ p < 339 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (339 ^ 2 + Int.natAbs ((339 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 339 ^ 2 + Int.natAbs ((339 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 114245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (339 ^ 2 + Int.natAbs ((339 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 339 ^ 2 + Int.natAbs ((339 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 75939 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (339 ^ 2 + Int.natAbs ((339 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 339 ^ 2 + Int.natAbs ((339 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 6121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (339 ^ 2 + Int.natAbs ((339 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 339 ^ 2 + Int.natAbs ((339 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 45029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (339 ^ 2 + Int.natAbs ((339 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 339 ^ 2 + Int.natAbs ((339 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 44501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_340 : ∃ p : ℕ, IsLeastPrimeSumSq 340 p ∧ p < 340 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (340 ^ 2 + Int.natAbs ((340 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 340 ^ 2 + Int.natAbs ((340 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 114922 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (340 ^ 2 + Int.natAbs ((340 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 340 ^ 2 + Int.natAbs ((340 : ℤ) - (3 : ℤ)) ^ 2 = 101 * 2269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (340 ^ 2 + Int.natAbs ((340 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 340 ^ 2 + Int.natAbs ((340 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 45565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (340 ^ 2 + Int.natAbs ((340 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 340 ^ 2 + Int.natAbs ((340 : ℤ) - (7 : ℤ)) ^ 2 = 293 * 773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_341 : ∃ p : ℕ, IsLeastPrimeSumSq 341 p ∧ p < 341 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (341 ^ 2 + Int.natAbs ((341 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 341 ^ 2 + Int.natAbs ((341 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 115601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (341 ^ 2 + Int.natAbs ((341 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 341 ^ 2 + Int.natAbs ((341 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 46105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (341 ^ 2 + Int.natAbs ((341 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 341 ^ 2 + Int.natAbs ((341 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 17629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (341 ^ 2 + Int.natAbs ((341 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 341 ^ 2 + Int.natAbs ((341 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 5557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (341 ^ 2 + Int.natAbs ((341 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 341 ^ 2 + Int.natAbs ((341 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 20471 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (341 ^ 2 + Int.natAbs ((341 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 341 ^ 2 + Int.natAbs ((341 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 44773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (341 ^ 2 + Int.natAbs ((341 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 341 ^ 2 + Int.natAbs ((341 : ℤ) - (17 : ℤ)) ^ 2 = 97 * 2281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (341 ^ 2 + Int.natAbs ((341 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 341 ^ 2 + Int.natAbs ((341 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 43993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (341 ^ 2 + Int.natAbs ((341 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 341 ^ 2 + Int.natAbs ((341 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 43481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (341 ^ 2 + Int.natAbs ((341 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 341 ^ 2 + Int.natAbs ((341 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 42725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (341 ^ 2 + Int.natAbs ((341 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 341 ^ 2 + Int.natAbs ((341 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 16337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_342 : ∃ p : ℕ, IsLeastPrimeSumSq 342 p ∧ p < 342 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (342 ^ 2 + Int.natAbs ((342 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 342 ^ 2 + Int.natAbs ((342 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 116282 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (342 ^ 2 + Int.natAbs ((342 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 342 ^ 2 + Int.natAbs ((342 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 77295 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (342 ^ 2 + Int.natAbs ((342 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 342 ^ 2 + Int.natAbs ((342 : ℤ) - (5 : ℤ)) ^ 2 = 269 * 857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_343 : ∃ p : ℕ, IsLeastPrimeSumSq 343 p ∧ p < 343 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (343 ^ 2 + Int.natAbs ((343 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 343 ^ 2 + Int.natAbs ((343 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 116965 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (343 ^ 2 + Int.natAbs ((343 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 343 ^ 2 + Int.natAbs ((343 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 5689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_344 : ∃ p : ℕ, IsLeastPrimeSumSq 344 p ∧ p < 344 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (344 ^ 2 + Int.natAbs ((344 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 344 ^ 2 + Int.natAbs ((344 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 117650 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (344 ^ 2 + Int.natAbs ((344 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 344 ^ 2 + Int.natAbs ((344 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 13801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (344 ^ 2 + Int.natAbs ((344 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 344 ^ 2 + Int.natAbs ((344 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 13721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (344 ^ 2 + Int.natAbs ((344 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 344 ^ 2 + Int.natAbs ((344 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 46381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (344 ^ 2 + Int.natAbs ((344 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 344 ^ 2 + Int.natAbs ((344 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 45845 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (344 ^ 2 + Int.natAbs ((344 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 344 ^ 2 + Int.natAbs ((344 : ℤ) - (13 : ℤ)) ^ 2 = 349 * 653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (344 ^ 2 + Int.natAbs ((344 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 344 ^ 2 + Int.natAbs ((344 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 45053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (344 ^ 2 + Int.natAbs ((344 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 344 ^ 2 + Int.natAbs ((344 : ℤ) - (19 : ℤ)) ^ 2 = 37 * 6053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (344 ^ 2 + Int.natAbs ((344 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 344 ^ 2 + Int.natAbs ((344 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 17029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_345 : ∃ p : ℕ, IsLeastPrimeSumSq 345 p ∧ p < 345 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (345 ^ 2 + Int.natAbs ((345 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 345 ^ 2 + Int.natAbs ((345 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 118337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (345 ^ 2 + Int.natAbs ((345 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 345 ^ 2 + Int.natAbs ((345 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 78663 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (345 ^ 2 + Int.natAbs ((345 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 345 ^ 2 + Int.natAbs ((345 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 46925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (345 ^ 2 + Int.natAbs ((345 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 345 ^ 2 + Int.natAbs ((345 : ℤ) - (7 : ℤ)) ^ 2 = 89 * 2621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (345 ^ 2 + Int.natAbs ((345 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 345 ^ 2 + Int.natAbs ((345 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 17737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_346 : ∃ p : ℕ, IsLeastPrimeSumSq 346 p ∧ p < 346 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (346 ^ 2 + Int.natAbs ((346 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 346 ^ 2 + Int.natAbs ((346 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 119026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (346 ^ 2 + Int.natAbs ((346 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 346 ^ 2 + Int.natAbs ((346 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 47473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_347 : ∃ p : ℕ, IsLeastPrimeSumSq 347 p ∧ p < 347 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (347 ^ 2 + Int.natAbs ((347 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 347 ^ 2 + Int.natAbs ((347 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 119717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (347 ^ 2 + Int.natAbs ((347 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 347 ^ 2 + Int.natAbs ((347 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 47749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_348 : ∃ p : ℕ, IsLeastPrimeSumSq 348 p ∧ p < 348 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (348 ^ 2 + Int.natAbs ((348 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 348 ^ 2 + Int.natAbs ((348 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 120410 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (348 ^ 2 + Int.natAbs ((348 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 348 ^ 2 + Int.natAbs ((348 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 80043 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (348 ^ 2 + Int.natAbs ((348 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 348 ^ 2 + Int.natAbs ((348 : ℤ) - (5 : ℤ)) ^ 2 = 257 * 929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (348 ^ 2 + Int.natAbs ((348 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 348 ^ 2 + Int.natAbs ((348 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 47477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_349 : ∃ p : ℕ, IsLeastPrimeSumSq 349 p ∧ p < 349 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (349 ^ 2 + Int.natAbs ((349 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 349 ^ 2 + Int.natAbs ((349 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 121105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_350 : ∃ p : ℕ, IsLeastPrimeSumSq 350 p ∧ p < 350 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (350 ^ 2 + Int.natAbs ((350 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 350 ^ 2 + Int.natAbs ((350 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 121802 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (350 ^ 2 + Int.natAbs ((350 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 350 ^ 2 + Int.natAbs ((350 : ℤ) - (3 : ℤ)) ^ 2 = 449 * 541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (350 ^ 2 + Int.natAbs ((350 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 350 ^ 2 + Int.natAbs ((350 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 48305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (350 ^ 2 + Int.natAbs ((350 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 350 ^ 2 + Int.natAbs ((350 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 34307 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (350 ^ 2 + Int.natAbs ((350 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 350 ^ 2 + Int.natAbs ((350 : ℤ) - (11 : ℤ)) ^ 2 = 137 * 1733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210
  · exact exists_211
  · exact exists_212
  · exact exists_213
  · exact exists_214
  · exact exists_215
  · exact exists_216
  · exact exists_217
  · exact exists_218
  · exact exists_219
  · exact exists_220
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_221
  · exact exists_222
  · exact exists_223
  · exact exists_224
  · exact exists_225
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230
  · exact exists_231
  · exact exists_232
  · exact exists_233
  · exact exists_234
  · exact exists_235
  · exact exists_236
  · exact exists_237
  · exact exists_238
  · exact exists_239
  · exact exists_240
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_241
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
  · exact exists_247
  · exact exists_248
  · exact exists_249
  · exact exists_250
  · exact exists_251
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
  · exact exists_258
  · exact exists_259
  · exact exists_260
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
  · exact exists_267
  · exact exists_268
  · exact exists_269
  · exact exists_270
  · exact exists_271
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
  · exact exists_290
  · exact exists_291
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350

private theorem exists_of_range (n : ℕ) (hlo : 201 ≤ n) (hN : n ≤ 350) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  rcases Nat.lt_or_ge n 221 with h221 | h221
  · exact exists_block_201_220 n hlo (Nat.lt_succ_iff.mp h221)
  rcases Nat.lt_or_ge n 241 with h241 | h241
  · exact exists_block_221_240 n h221 (Nat.lt_succ_iff.mp h241)
  rcases Nat.lt_or_ge n 261 with h261 | h261
  · exact exists_block_241_260 n h241 (Nat.lt_succ_iff.mp h261)
  rcases Nat.lt_or_ge n 281 with h281 | h281
  · exact exists_block_261_280 n h261 (Nat.lt_succ_iff.mp h281)
  rcases Nat.lt_or_ge n 301 with h301 | h301
  · exact exists_block_281_300 n h281 (Nat.lt_succ_iff.mp h301)
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n h301 (Nat.lt_succ_iff.mp h321)
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341)
  exact exists_block_341_350 n h341 hN

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n (by omega) hN

theorem main : H1 → H2 → OMA.R_oeis_a281158_R1.H2 := by
  intro h1 h2 n hl h3
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h h3
  · exact h1 n hl h

end OMA.R_oeis_a281158_R1_H2_R1

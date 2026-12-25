import OMAReductions.R_oeis_a281158_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281158.R1.H2.R1 at n = 500 (cases in [351, 500]). -/

namespace OMA.R_oeis_a281158_R1_H2_R1_H2_R1

open OMA.S_oeis_a281158

private theorem exists_351 (h3 : 3 < 351) : ∃ p : ℕ, IsLeastPrimeSumSq 351 p ∧ p < 351 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (351 ^ 2 + Int.natAbs ((351 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 351 ^ 2 + Int.natAbs ((351 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 122501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (351 ^ 2 + Int.natAbs ((351 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 351 ^ 2 + Int.natAbs ((351 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 81435 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (351 ^ 2 + Int.natAbs ((351 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 351 ^ 2 + Int.natAbs ((351 : ℤ) - (5 : ℤ)) ^ 2 = 421 * 577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_352 (h3 : 3 < 352) : ∃ p : ℕ, IsLeastPrimeSumSq 352 p ∧ p < 352 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (352 ^ 2 + Int.natAbs ((352 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 352 ^ 2 + Int.natAbs ((352 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 123202 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (352 ^ 2 + Int.natAbs ((352 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 352 ^ 2 + Int.natAbs ((352 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 49141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_353 (h3 : 3 < 353) : ∃ p : ℕ, IsLeastPrimeSumSq 353 p ∧ p < 353 := by
  have _ := h3
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (353 ^ 2 + Int.natAbs ((353 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 353 ^ 2 + Int.natAbs ((353 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 123905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (353 ^ 2 + Int.natAbs ((353 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 353 ^ 2 + Int.natAbs ((353 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 8521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (353 ^ 2 + Int.natAbs ((353 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 353 ^ 2 + Int.natAbs ((353 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 18901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (353 ^ 2 + Int.natAbs ((353 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 353 ^ 2 + Int.natAbs ((353 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 48865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (353 ^ 2 + Int.natAbs ((353 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 353 ^ 2 + Int.natAbs ((353 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 6529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_354 (h3 : 3 < 354) : ∃ p : ℕ, IsLeastPrimeSumSq 354 p ∧ p < 354 := by
  have _ := h3
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (354 ^ 2 + Int.natAbs ((354 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 354 ^ 2 + Int.natAbs ((354 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 124610 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (354 ^ 2 + Int.natAbs ((354 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 354 ^ 2 + Int.natAbs ((354 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 82839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (354 ^ 2 + Int.natAbs ((354 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 354 ^ 2 + Int.natAbs ((354 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 19009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (354 ^ 2 + Int.natAbs ((354 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 354 ^ 2 + Int.natAbs ((354 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 49145 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (354 ^ 2 + Int.natAbs ((354 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 354 ^ 2 + Int.natAbs ((354 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 48593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_355 (h3 : 3 < 355) : ∃ p : ℕ, IsLeastPrimeSumSq 355 p ∧ p < 355 := by
  have _ := h3
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (355 ^ 2 + Int.natAbs ((355 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 355 ^ 2 + Int.natAbs ((355 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 125317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (355 ^ 2 + Int.natAbs ((355 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 355 ^ 2 + Int.natAbs ((355 : ℤ) - (3 : ℤ)) ^ 2 = 293 * 853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (355 ^ 2 + Int.natAbs ((355 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 355 ^ 2 + Int.natAbs ((355 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 49705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (355 ^ 2 + Int.natAbs ((355 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 355 ^ 2 + Int.natAbs ((355 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 14537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (355 ^ 2 + Int.natAbs ((355 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 355 ^ 2 + Int.natAbs ((355 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 18797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_356 (h3 : 3 < 356) : ∃ p : ℕ, IsLeastPrimeSumSq 356 p ∧ p < 356 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (356 ^ 2 + Int.natAbs ((356 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 356 ^ 2 + Int.natAbs ((356 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 126026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (356 ^ 2 + Int.natAbs ((356 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 356 ^ 2 + Int.natAbs ((356 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 50269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (356 ^ 2 + Int.natAbs ((356 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 356 ^ 2 + Int.natAbs ((356 : ℤ) - (5 : ℤ)) ^ 2 = 109 * 2293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_357 (h3 : 3 < 357) : ∃ p : ℕ, IsLeastPrimeSumSq 357 p ∧ p < 357 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (357 ^ 2 + Int.natAbs ((357 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 357 ^ 2 + Int.natAbs ((357 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 126737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (357 ^ 2 + Int.natAbs ((357 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 357 ^ 2 + Int.natAbs ((357 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 84255 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_358 (h3 : 3 < 358) : ∃ p : ℕ, IsLeastPrimeSumSq 358 p ∧ p < 358 := by
  have _ := h3
  refine ⟨61, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 127450 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 19553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 14869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 50273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 19121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (13 : ℤ)) ^ 2 = 41 * 6029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 48889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 48617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (23 : ℤ)) ^ 2 = 37 * 6497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 47281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 13829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 46241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (41 : ℤ)) ^ 2 = 137 * 1669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (43 : ℤ)) ^ 2 = 29 * 7841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 44977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (53 : ℤ)) ^ 2 = 373 * 593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (358 ^ 2 + Int.natAbs ((358 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 358 ^ 2 + Int.natAbs ((358 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 43513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_359 (h3 : 3 < 359) : ∃ p : ℕ, IsLeastPrimeSumSq 359 p ∧ p < 359 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (359 ^ 2 + Int.natAbs ((359 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 359 ^ 2 + Int.natAbs ((359 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 128165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_360 (h3 : 3 < 360) : ∃ p : ℕ, IsLeastPrimeSumSq 360 p ∧ p < 360 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (360 ^ 2 + Int.natAbs ((360 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 360 ^ 2 + Int.natAbs ((360 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 128882 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (360 ^ 2 + Int.natAbs ((360 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 360 ^ 2 + Int.natAbs ((360 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 85683 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (360 ^ 2 + Int.natAbs ((360 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 360 ^ 2 + Int.natAbs ((360 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 51125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_361 (h3 : 3 < 361) : ∃ p : ℕ, IsLeastPrimeSumSq 361 p ∧ p < 361 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (361 ^ 2 + Int.natAbs ((361 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 361 ^ 2 + Int.natAbs ((361 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 129601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (361 ^ 2 + Int.natAbs ((361 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 361 ^ 2 + Int.natAbs ((361 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 51697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (361 ^ 2 + Int.natAbs ((361 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 361 ^ 2 + Int.natAbs ((361 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 15121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_362 (h3 : 3 < 362) : ∃ p : ℕ, IsLeastPrimeSumSq 362 p ∧ p < 362 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (362 ^ 2 + Int.natAbs ((362 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 362 ^ 2 + Int.natAbs ((362 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 130322 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (362 ^ 2 + Int.natAbs ((362 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 362 ^ 2 + Int.natAbs ((362 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 51985 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (362 ^ 2 + Int.natAbs ((362 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 362 ^ 2 + Int.natAbs ((362 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 3541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_363 (h3 : 3 < 363) : ∃ p : ℕ, IsLeastPrimeSumSq 363 p ∧ p < 363 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (363 ^ 2 + Int.natAbs ((363 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 363 ^ 2 + Int.natAbs ((363 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 131045 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (363 ^ 2 + Int.natAbs ((363 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 363 ^ 2 + Int.natAbs ((363 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 87123 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_364 (h3 : 3 < 364) : ∃ p : ℕ, IsLeastPrimeSumSq 364 p ∧ p < 364 := by
  have _ := h3
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (364 ^ 2 + Int.natAbs ((364 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 364 ^ 2 + Int.natAbs ((364 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 131770 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (364 ^ 2 + Int.natAbs ((364 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 364 ^ 2 + Int.natAbs ((364 : ℤ) - (3 : ℤ)) ^ 2 = 89 * 2953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (364 ^ 2 + Int.natAbs ((364 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 364 ^ 2 + Int.natAbs ((364 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 9013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (364 ^ 2 + Int.natAbs ((364 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 364 ^ 2 + Int.natAbs ((364 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 51989 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (364 ^ 2 + Int.natAbs ((364 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 364 ^ 2 + Int.natAbs ((364 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 51421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (364 ^ 2 + Int.natAbs ((364 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 364 ^ 2 + Int.natAbs ((364 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 19669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (364 ^ 2 + Int.natAbs ((364 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 364 ^ 2 + Int.natAbs ((364 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 50581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (364 ^ 2 + Int.natAbs ((364 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 364 ^ 2 + Int.natAbs ((364 : ℤ) - (19 : ℤ)) ^ 2 = 97 * 2593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (364 ^ 2 + Int.natAbs ((364 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 364 ^ 2 + Int.natAbs ((364 : ℤ) - (23 : ℤ)) ^ 2 = 193 * 1289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_365 (h3 : 3 < 365) : ∃ p : ℕ, IsLeastPrimeSumSq 365 p ∧ p < 365 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (365 ^ 2 + Int.natAbs ((365 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 365 ^ 2 + Int.natAbs ((365 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 132497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_366 (h3 : 3 < 366) : ∃ p : ℕ, IsLeastPrimeSumSq 366 p ∧ p < 366 := by
  have _ := h3
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (366 ^ 2 + Int.natAbs ((366 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 366 ^ 2 + Int.natAbs ((366 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 133226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (366 ^ 2 + Int.natAbs ((366 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 366 ^ 2 + Int.natAbs ((366 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 88575 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (366 ^ 2 + Int.natAbs ((366 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 366 ^ 2 + Int.natAbs ((366 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 20329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (366 ^ 2 + Int.natAbs ((366 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 366 ^ 2 + Int.natAbs ((366 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 15461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (366 ^ 2 + Int.natAbs ((366 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 366 ^ 2 + Int.natAbs ((366 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 15293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (366 ^ 2 + Int.natAbs ((366 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 366 ^ 2 + Int.natAbs ((366 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 51713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_367 (h3 : 3 < 367) : ∃ p : ℕ, IsLeastPrimeSumSq 367 p ∧ p < 367 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (367 ^ 2 + Int.natAbs ((367 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 367 ^ 2 + Int.natAbs ((367 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 133957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (367 ^ 2 + Int.natAbs ((367 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 367 ^ 2 + Int.natAbs ((367 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 53437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (367 ^ 2 + Int.natAbs ((367 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 367 ^ 2 + Int.natAbs ((367 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 20441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_368 (h3 : 3 < 368) : ∃ p : ℕ, IsLeastPrimeSumSq 368 p ∧ p < 368 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (368 ^ 2 + Int.natAbs ((368 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 368 ^ 2 + Int.natAbs ((368 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 134690 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (368 ^ 2 + Int.natAbs ((368 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 368 ^ 2 + Int.natAbs ((368 : ℤ) - (3 : ℤ)) ^ 2 = 233 * 1153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_369 (h3 : 3 < 369) : ∃ p : ℕ, IsLeastPrimeSumSq 369 p ∧ p < 369 := by
  have _ := h3
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (369 ^ 2 + Int.natAbs ((369 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 369 ^ 2 + Int.natAbs ((369 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 135425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (369 ^ 2 + Int.natAbs ((369 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 369 ^ 2 + Int.natAbs ((369 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 90039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (369 ^ 2 + Int.natAbs ((369 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 369 ^ 2 + Int.natAbs ((369 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 7261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (369 ^ 2 + Int.natAbs ((369 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 369 ^ 2 + Int.natAbs ((369 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 53441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (369 ^ 2 + Int.natAbs ((369 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 369 ^ 2 + Int.natAbs ((369 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 52865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_370 (h3 : 3 < 370) : ∃ p : ℕ, IsLeastPrimeSumSq 370 p ∧ p < 370 := by
  have _ := h3
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (370 ^ 2 + Int.natAbs ((370 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 370 ^ 2 + Int.natAbs ((370 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 136162 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (370 ^ 2 + Int.natAbs ((370 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 370 ^ 2 + Int.natAbs ((370 : ℤ) - (3 : ℤ)) ^ 2 = 101 * 2689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (370 ^ 2 + Int.natAbs ((370 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 370 ^ 2 + Int.natAbs ((370 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 54025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (370 ^ 2 + Int.natAbs ((370 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 370 ^ 2 + Int.natAbs ((370 : ℤ) - (7 : ℤ)) ^ 2 = 173 * 1553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_371 (h3 : 3 < 371) : ∃ p : ℕ, IsLeastPrimeSumSq 371 p ∧ p < 371 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (371 ^ 2 + Int.natAbs ((371 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 371 ^ 2 + Int.natAbs ((371 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 136901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (371 ^ 2 + Int.natAbs ((371 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 371 ^ 2 + Int.natAbs ((371 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 54613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_372 (h3 : 3 < 372) : ∃ p : ℕ, IsLeastPrimeSumSq 372 p ∧ p < 372 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (372 ^ 2 + Int.natAbs ((372 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 372 ^ 2 + Int.natAbs ((372 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 137642 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (372 ^ 2 + Int.natAbs ((372 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 372 ^ 2 + Int.natAbs ((372 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 91515 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_373 (h3 : 3 < 373) : ∃ p : ℕ, IsLeastPrimeSumSq 373 p ∧ p < 373 := by
  have _ := h3
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (373 ^ 2 + Int.natAbs ((373 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 373 ^ 2 + Int.natAbs ((373 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 138385 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (373 ^ 2 + Int.natAbs ((373 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 373 ^ 2 + Int.natAbs ((373 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 21233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (373 ^ 2 + Int.natAbs ((373 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 373 ^ 2 + Int.natAbs ((373 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 3761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (373 ^ 2 + Int.natAbs ((373 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 373 ^ 2 + Int.natAbs ((373 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 54617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (373 ^ 2 + Int.natAbs ((373 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 373 ^ 2 + Int.natAbs ((373 : ℤ) - (11 : ℤ)) ^ 2 = 73 * 3701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_374 (h3 : 3 < 374) : ∃ p : ℕ, IsLeastPrimeSumSq 374 p ∧ p < 374 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (374 ^ 2 + Int.natAbs ((374 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 374 ^ 2 + Int.natAbs ((374 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 139130 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (374 ^ 2 + Int.natAbs ((374 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 374 ^ 2 + Int.natAbs ((374 : ℤ) - (3 : ℤ)) ^ 2 = 97 * 2861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_375 (h3 : 3 < 375) : ∃ p : ℕ, IsLeastPrimeSumSq 375 p ∧ p < 375 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (375 ^ 2 + Int.natAbs ((375 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 375 ^ 2 + Int.natAbs ((375 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 139877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (375 ^ 2 + Int.natAbs ((375 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 375 ^ 2 + Int.natAbs ((375 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 93003 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (375 ^ 2 + Int.natAbs ((375 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 375 ^ 2 + Int.natAbs ((375 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 55505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_376 (h3 : 3 < 376) : ∃ p : ℕ, IsLeastPrimeSumSq 376 p ∧ p < 376 := by
  have _ := h3
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (376 ^ 2 + Int.natAbs ((376 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 376 ^ 2 + Int.natAbs ((376 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 140626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (376 ^ 2 + Int.natAbs ((376 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 376 ^ 2 + Int.natAbs ((376 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 56101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (376 ^ 2 + Int.natAbs ((376 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 376 ^ 2 + Int.natAbs ((376 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 7541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (376 ^ 2 + Int.natAbs ((376 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 376 ^ 2 + Int.natAbs ((376 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 21349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (376 ^ 2 + Int.natAbs ((376 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 376 ^ 2 + Int.natAbs ((376 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 16153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (376 ^ 2 + Int.natAbs ((376 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 376 ^ 2 + Int.natAbs ((376 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 54629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (376 ^ 2 + Int.natAbs ((376 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 376 ^ 2 + Int.natAbs ((376 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 20789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (376 ^ 2 + Int.natAbs ((376 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 376 ^ 2 + Int.natAbs ((376 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 53765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (376 ^ 2 + Int.natAbs ((376 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 376 ^ 2 + Int.natAbs ((376 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 53197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (376 ^ 2 + Int.natAbs ((376 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 376 ^ 2 + Int.natAbs ((376 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 52357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (376 ^ 2 + Int.natAbs ((376 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 376 ^ 2 + Int.natAbs ((376 : ℤ) - (31 : ℤ)) ^ 2 = 109 * 2389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (376 ^ 2 + Int.natAbs ((376 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 376 ^ 2 + Int.natAbs ((376 : ℤ) - (37 : ℤ)) ^ 2 = 197 * 1301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_377 (h3 : 3 < 377) : ∃ p : ℕ, IsLeastPrimeSumSq 377 p ∧ p < 377 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (377 ^ 2 + Int.natAbs ((377 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 377 ^ 2 + Int.natAbs ((377 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 141377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (377 ^ 2 + Int.natAbs ((377 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 377 ^ 2 + Int.natAbs ((377 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 56401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_378 (h3 : 3 < 378) : ∃ p : ℕ, IsLeastPrimeSumSq 378 p ∧ p < 378 := by
  have _ := h3
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (378 ^ 2 + Int.natAbs ((378 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 378 ^ 2 + Int.natAbs ((378 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 142130 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (378 ^ 2 + Int.natAbs ((378 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 378 ^ 2 + Int.natAbs ((378 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 94503 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (378 ^ 2 + Int.natAbs ((378 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 378 ^ 2 + Int.natAbs ((378 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 16589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (378 ^ 2 + Int.natAbs ((378 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 378 ^ 2 + Int.natAbs ((378 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 56105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (378 ^ 2 + Int.natAbs ((378 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 378 ^ 2 + Int.natAbs ((378 : ℤ) - (11 : ℤ)) ^ 2 = 197 * 1409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (378 ^ 2 + Int.natAbs ((378 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 378 ^ 2 + Int.natAbs ((378 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 9521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (378 ^ 2 + Int.natAbs ((378 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 378 ^ 2 + Int.natAbs ((378 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 54641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (378 ^ 2 + Int.natAbs ((378 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 378 ^ 2 + Int.natAbs ((378 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 54353 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_379 (h3 : 3 < 379) : ∃ p : ℕ, IsLeastPrimeSumSq 379 p ∧ p < 379 := by
  have _ := h3
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (379 ^ 2 + Int.natAbs ((379 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 379 ^ 2 + Int.natAbs ((379 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 142885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (379 ^ 2 + Int.natAbs ((379 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 379 ^ 2 + Int.natAbs ((379 : ℤ) - (3 : ℤ)) ^ 2 = 421 * 677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (379 ^ 2 + Int.natAbs ((379 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 379 ^ 2 + Int.natAbs ((379 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 21809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (379 ^ 2 + Int.natAbs ((379 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 379 ^ 2 + Int.natAbs ((379 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 56405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (379 ^ 2 + Int.natAbs ((379 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 379 ^ 2 + Int.natAbs ((379 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 55813 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_380 (h3 : 3 < 380) : ∃ p : ℕ, IsLeastPrimeSumSq 380 p ∧ p < 380 := by
  have _ := h3
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (380 ^ 2 + Int.natAbs ((380 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 380 ^ 2 + Int.natAbs ((380 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 143642 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (380 ^ 2 + Int.natAbs ((380 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 380 ^ 2 + Int.natAbs ((380 : ℤ) - (3 : ℤ)) ^ 2 = 349 * 821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (380 ^ 2 + Int.natAbs ((380 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 380 ^ 2 + Int.natAbs ((380 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 57005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (380 ^ 2 + Int.natAbs ((380 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 380 ^ 2 + Int.natAbs ((380 : ℤ) - (7 : ℤ)) ^ 2 = 281 * 1009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_381 (h3 : 3 < 381) : ∃ p : ℕ, IsLeastPrimeSumSq 381 p ∧ p < 381 := by
  have _ := h3
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (381 ^ 2 + Int.natAbs ((381 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 381 ^ 2 + Int.natAbs ((381 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 144401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (381 ^ 2 + Int.natAbs ((381 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 381 ^ 2 + Int.natAbs ((381 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 96015 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (381 ^ 2 + Int.natAbs ((381 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 381 ^ 2 + Int.natAbs ((381 : ℤ) - (5 : ℤ)) ^ 2 = 101 * 2837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (381 ^ 2 + Int.natAbs ((381 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 381 ^ 2 + Int.natAbs ((381 : ℤ) - (7 : ℤ)) ^ 2 = 149 * 1913 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (381 ^ 2 + Int.natAbs ((381 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 381 ^ 2 + Int.natAbs ((381 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 21697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (381 ^ 2 + Int.natAbs ((381 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 381 ^ 2 + Int.natAbs ((381 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 56117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_382 (h3 : 3 < 382) : ∃ p : ℕ, IsLeastPrimeSumSq 382 p ∧ p < 382 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (382 ^ 2 + Int.natAbs ((382 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 382 ^ 2 + Int.natAbs ((382 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 145162 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (382 ^ 2 + Int.natAbs ((382 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 382 ^ 2 + Int.natAbs ((382 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 57913 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_383 (h3 : 3 < 383) : ∃ p : ℕ, IsLeastPrimeSumSq 383 p ∧ p < 383 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (383 ^ 2 + Int.natAbs ((383 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 383 ^ 2 + Int.natAbs ((383 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 145925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_384 (h3 : 3 < 384) : ∃ p : ℕ, IsLeastPrimeSumSq 384 p ∧ p < 384 := by
  have _ := h3
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (384 ^ 2 + Int.natAbs ((384 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 384 ^ 2 + Int.natAbs ((384 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 146690 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (384 ^ 2 + Int.natAbs ((384 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 384 ^ 2 + Int.natAbs ((384 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 97539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (384 ^ 2 + Int.natAbs ((384 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 384 ^ 2 + Int.natAbs ((384 : ℤ) - (5 : ℤ)) ^ 2 = 97 * 3001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (384 ^ 2 + Int.natAbs ((384 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 384 ^ 2 + Int.natAbs ((384 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 57917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (384 ^ 2 + Int.natAbs ((384 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 384 ^ 2 + Int.natAbs ((384 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 57317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (384 ^ 2 + Int.natAbs ((384 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 384 ^ 2 + Int.natAbs ((384 : ℤ) - (13 : ℤ)) ^ 2 = 137 * 2081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (384 ^ 2 + Int.natAbs ((384 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 384 ^ 2 + Int.natAbs ((384 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 56429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_385 (h3 : 3 < 385) : ∃ p : ℕ, IsLeastPrimeSumSq 385 p ∧ p < 385 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (385 ^ 2 + Int.natAbs ((385 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 385 ^ 2 + Int.natAbs ((385 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 147457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_386 (h3 : 3 < 386) : ∃ p : ℕ, IsLeastPrimeSumSq 386 p ∧ p < 386 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (386 ^ 2 + Int.natAbs ((386 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 386 ^ 2 + Int.natAbs ((386 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 148226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (386 ^ 2 + Int.natAbs ((386 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 386 ^ 2 + Int.natAbs ((386 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 59137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_387 (h3 : 3 < 387) : ∃ p : ℕ, IsLeastPrimeSumSq 387 p ∧ p < 387 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (387 ^ 2 + Int.natAbs ((387 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 387 ^ 2 + Int.natAbs ((387 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 148997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (387 ^ 2 + Int.natAbs ((387 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 387 ^ 2 + Int.natAbs ((387 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 99075 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_388 (h3 : 3 < 388) : ∃ p : ℕ, IsLeastPrimeSumSq 388 p ∧ p < 388 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (388 ^ 2 + Int.natAbs ((388 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 388 ^ 2 + Int.natAbs ((388 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 149770 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (388 ^ 2 + Int.natAbs ((388 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 388 ^ 2 + Int.natAbs ((388 : ℤ) - (3 : ℤ)) ^ 2 = 109 * 2741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_389 (h3 : 3 < 389) : ∃ p : ℕ, IsLeastPrimeSumSq 389 p ∧ p < 389 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (389 ^ 2 + Int.natAbs ((389 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 389 ^ 2 + Int.natAbs ((389 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 150545 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_390 (h3 : 3 < 390) : ∃ p : ℕ, IsLeastPrimeSumSq 390 p ∧ p < 390 := by
  have _ := h3
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (390 ^ 2 + Int.natAbs ((390 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 390 ^ 2 + Int.natAbs ((390 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 151322 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (390 ^ 2 + Int.natAbs ((390 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 390 ^ 2 + Int.natAbs ((390 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 100623 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (390 ^ 2 + Int.natAbs ((390 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 390 ^ 2 + Int.natAbs ((390 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 60065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (390 ^ 2 + Int.natAbs ((390 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 390 ^ 2 + Int.natAbs ((390 : ℤ) - (7 : ℤ)) ^ 2 = 73 * 4093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (390 ^ 2 + Int.natAbs ((390 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 390 ^ 2 + Int.natAbs ((390 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 7993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (390 ^ 2 + Int.natAbs ((390 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 390 ^ 2 + Int.natAbs ((390 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 22633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (390 ^ 2 + Int.natAbs ((390 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 390 ^ 2 + Int.natAbs ((390 : ℤ) - (17 : ℤ)) ^ 2 = 181 * 1609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_391 (h3 : 3 < 391) : ∃ p : ℕ, IsLeastPrimeSumSq 391 p ∧ p < 391 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (391 ^ 2 + Int.natAbs ((391 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 391 ^ 2 + Int.natAbs ((391 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 152101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (391 ^ 2 + Int.natAbs ((391 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 391 ^ 2 + Int.natAbs ((391 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 60685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_392 (h3 : 3 < 392) : ∃ p : ℕ, IsLeastPrimeSumSq 392 p ∧ p < 392 := by
  have _ := h3
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (392 ^ 2 + Int.natAbs ((392 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 392 ^ 2 + Int.natAbs ((392 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 152882 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (392 ^ 2 + Int.natAbs ((392 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 392 ^ 2 + Int.natAbs ((392 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 60997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (392 ^ 2 + Int.natAbs ((392 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 392 ^ 2 + Int.natAbs ((392 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 23341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (392 ^ 2 + Int.natAbs ((392 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 392 ^ 2 + Int.natAbs ((392 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 43127 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (392 ^ 2 + Int.natAbs ((392 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 392 ^ 2 + Int.natAbs ((392 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 59765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (392 ^ 2 + Int.natAbs ((392 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 392 ^ 2 + Int.natAbs ((392 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 59461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_393 (h3 : 3 < 393) : ∃ p : ℕ, IsLeastPrimeSumSq 393 p ∧ p < 393 := by
  have _ := h3
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (393 ^ 2 + Int.natAbs ((393 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 393 ^ 2 + Int.natAbs ((393 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 153665 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (393 ^ 2 + Int.natAbs ((393 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 393 ^ 2 + Int.natAbs ((393 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 102183 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (393 ^ 2 + Int.natAbs ((393 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 393 ^ 2 + Int.natAbs ((393 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 23461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (393 ^ 2 + Int.natAbs ((393 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 393 ^ 2 + Int.natAbs ((393 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 60689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (393 ^ 2 + Int.natAbs ((393 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 393 ^ 2 + Int.natAbs ((393 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 17669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (393 ^ 2 + Int.natAbs ((393 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 393 ^ 2 + Int.natAbs ((393 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 8077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (393 ^ 2 + Int.natAbs ((393 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 393 ^ 2 + Int.natAbs ((393 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 59165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (393 ^ 2 + Int.natAbs ((393 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 393 ^ 2 + Int.natAbs ((393 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 58865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_394 (h3 : 3 < 394) : ∃ p : ℕ, IsLeastPrimeSumSq 394 p ∧ p < 394 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (394 ^ 2 + Int.natAbs ((394 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 394 ^ 2 + Int.natAbs ((394 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 154450 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_395 (h3 : 3 < 395) : ∃ p : ℕ, IsLeastPrimeSumSq 395 p ∧ p < 395 := by
  have _ := h3
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (395 ^ 2 + Int.natAbs ((395 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 395 ^ 2 + Int.natAbs ((395 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 155237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (395 ^ 2 + Int.natAbs ((395 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 395 ^ 2 + Int.natAbs ((395 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 18217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (395 ^ 2 + Int.natAbs ((395 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 395 ^ 2 + Int.natAbs ((395 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 61625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (395 ^ 2 + Int.natAbs ((395 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 395 ^ 2 + Int.natAbs ((395 : ℤ) - (7 : ℤ)) ^ 2 = 113 * 2713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (395 ^ 2 + Int.natAbs ((395 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 395 ^ 2 + Int.natAbs ((395 : ℤ) - (11 : ℤ)) ^ 2 = 157 * 1933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_396 (h3 : 3 < 396) : ∃ p : ℕ, IsLeastPrimeSumSq 396 p ∧ p < 396 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (396 ^ 2 + Int.natAbs ((396 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 396 ^ 2 + Int.natAbs ((396 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 156026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (396 ^ 2 + Int.natAbs ((396 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 396 ^ 2 + Int.natAbs ((396 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 103755 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (396 ^ 2 + Int.natAbs ((396 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 396 ^ 2 + Int.natAbs ((396 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 5077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_397 (h3 : 3 < 397) : ∃ p : ℕ, IsLeastPrimeSumSq 397 p ∧ p < 397 := by
  have _ := h3
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (397 ^ 2 + Int.natAbs ((397 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 397 ^ 2 + Int.natAbs ((397 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 156817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (397 ^ 2 + Int.natAbs ((397 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 397 ^ 2 + Int.natAbs ((397 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 62569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (397 ^ 2 + Int.natAbs ((397 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 397 ^ 2 + Int.natAbs ((397 : ℤ) - (5 : ℤ)) ^ 2 = 97 * 3209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (397 ^ 2 + Int.natAbs ((397 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 397 ^ 2 + Int.natAbs ((397 : ℤ) - (7 : ℤ)) ^ 2 = 317 * 977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (397 ^ 2 + Int.natAbs ((397 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 397 ^ 2 + Int.natAbs ((397 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 61321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (397 ^ 2 + Int.natAbs ((397 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 397 ^ 2 + Int.natAbs ((397 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 61013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_398 (h3 : 3 < 398) : ∃ p : ℕ, IsLeastPrimeSumSq 398 p ∧ p < 398 := by
  have _ := h3
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (398 ^ 2 + Int.natAbs ((398 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 398 ^ 2 + Int.natAbs ((398 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 157610 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (398 ^ 2 + Int.natAbs ((398 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 398 ^ 2 + Int.natAbs ((398 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 7669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (398 ^ 2 + Int.natAbs ((398 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 398 ^ 2 + Int.natAbs ((398 : ℤ) - (5 : ℤ)) ^ 2 = 193 * 1621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (398 ^ 2 + Int.natAbs ((398 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 398 ^ 2 + Int.natAbs ((398 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 62257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (398 ^ 2 + Int.natAbs ((398 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 398 ^ 2 + Int.natAbs ((398 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 8329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (398 ^ 2 + Int.natAbs ((398 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 398 ^ 2 + Int.natAbs ((398 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 18037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (398 ^ 2 + Int.natAbs ((398 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 398 ^ 2 + Int.natAbs ((398 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 60713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (398 ^ 2 + Int.natAbs ((398 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 398 ^ 2 + Int.natAbs ((398 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 60409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_399 (h3 : 3 < 399) : ∃ p : ℕ, IsLeastPrimeSumSq 399 p ∧ p < 399 := by
  have _ := h3
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (399 ^ 2 + Int.natAbs ((399 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 399 ^ 2 + Int.natAbs ((399 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 158405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (399 ^ 2 + Int.natAbs ((399 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 399 ^ 2 + Int.natAbs ((399 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 105339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (399 ^ 2 + Int.natAbs ((399 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 399 ^ 2 + Int.natAbs ((399 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 3533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (399 ^ 2 + Int.natAbs ((399 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 399 ^ 2 + Int.natAbs ((399 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 62573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (399 ^ 2 + Int.natAbs ((399 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 399 ^ 2 + Int.natAbs ((399 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 61949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (399 ^ 2 + Int.natAbs ((399 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 399 ^ 2 + Int.natAbs ((399 : ℤ) - (13 : ℤ)) ^ 2 = 41 * 7517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (399 ^ 2 + Int.natAbs ((399 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 399 ^ 2 + Int.natAbs ((399 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 61025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (399 ^ 2 + Int.natAbs ((399 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 399 ^ 2 + Int.natAbs ((399 : ℤ) - (19 : ℤ)) ^ 2 = 19 * 15979 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (399 ^ 2 + Int.natAbs ((399 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 399 ^ 2 + Int.natAbs ((399 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 17681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (399 ^ 2 + Int.natAbs ((399 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 399 ^ 2 + Int.natAbs ((399 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 22777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (399 ^ 2 + Int.natAbs ((399 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 399 ^ 2 + Int.natAbs ((399 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 58925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (399 ^ 2 + Int.natAbs ((399 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 399 ^ 2 + Int.natAbs ((399 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 58049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (399 ^ 2 + Int.natAbs ((399 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 399 ^ 2 + Int.natAbs ((399 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 57473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_400 (h3 : 3 < 400) : ∃ p : ℕ, IsLeastPrimeSumSq 400 p ∧ p < 400 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (400 ^ 2 + Int.natAbs ((400 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 400 ^ 2 + Int.natAbs ((400 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 159202 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_401 (h3 : 3 < 401) : ∃ p : ℕ, IsLeastPrimeSumSq 401 p ∧ p < 401 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (401 ^ 2 + Int.natAbs ((401 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 401 ^ 2 + Int.natAbs ((401 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 160001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (401 ^ 2 + Int.natAbs ((401 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 401 ^ 2 + Int.natAbs ((401 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 63841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_402 (h3 : 3 < 402) : ∃ p : ℕ, IsLeastPrimeSumSq 402 p ∧ p < 402 := by
  have _ := h3
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (402 ^ 2 + Int.natAbs ((402 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 402 ^ 2 + Int.natAbs ((402 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 160802 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (402 ^ 2 + Int.natAbs ((402 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 402 ^ 2 + Int.natAbs ((402 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 106935 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (402 ^ 2 + Int.natAbs ((402 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 402 ^ 2 + Int.natAbs ((402 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 5233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (402 ^ 2 + Int.natAbs ((402 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 402 ^ 2 + Int.natAbs ((402 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 24433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (402 ^ 2 + Int.natAbs ((402 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 402 ^ 2 + Int.natAbs ((402 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 62897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (402 ^ 2 + Int.natAbs ((402 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 402 ^ 2 + Int.natAbs ((402 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 62585 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (402 ^ 2 + Int.natAbs ((402 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 402 ^ 2 + Int.natAbs ((402 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 23833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_403 (h3 : 3 < 403) : ∃ p : ℕ, IsLeastPrimeSumSq 403 p ∧ p < 403 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (403 ^ 2 + Int.natAbs ((403 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 403 ^ 2 + Int.natAbs ((403 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 161605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_404 (h3 : 3 < 404) : ∃ p : ℕ, IsLeastPrimeSumSq 404 p ∧ p < 404 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (404 ^ 2 + Int.natAbs ((404 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 404 ^ 2 + Int.natAbs ((404 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 162410 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (404 ^ 2 + Int.natAbs ((404 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 404 ^ 2 + Int.natAbs ((404 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 11173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_405 (h3 : 3 < 405) : ∃ p : ℕ, IsLeastPrimeSumSq 405 p ∧ p < 405 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (405 ^ 2 + Int.natAbs ((405 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 405 ^ 2 + Int.natAbs ((405 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 163217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (405 ^ 2 + Int.natAbs ((405 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 405 ^ 2 + Int.natAbs ((405 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 108543 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (405 ^ 2 + Int.natAbs ((405 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 405 ^ 2 + Int.natAbs ((405 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 64805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_406 (h3 : 3 < 406) : ∃ p : ℕ, IsLeastPrimeSumSq 406 p ∧ p < 406 := by
  have _ := h3
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (406 ^ 2 + Int.natAbs ((406 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 406 ^ 2 + Int.natAbs ((406 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 164026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (406 ^ 2 + Int.natAbs ((406 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 406 ^ 2 + Int.natAbs ((406 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 65449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (406 ^ 2 + Int.natAbs ((406 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 406 ^ 2 + Int.natAbs ((406 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 25049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (406 ^ 2 + Int.natAbs ((406 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 406 ^ 2 + Int.natAbs ((406 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 46291 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_407 (h3 : 3 < 407) : ∃ p : ℕ, IsLeastPrimeSumSq 407 p ∧ p < 407 := by
  have _ := h3
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (407 ^ 2 + Int.natAbs ((407 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 407 ^ 2 + Int.natAbs ((407 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 164837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (407 ^ 2 + Int.natAbs ((407 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 407 ^ 2 + Int.natAbs ((407 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 65773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (407 ^ 2 + Int.natAbs ((407 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 407 ^ 2 + Int.natAbs ((407 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 3677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (407 ^ 2 + Int.natAbs ((407 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 407 ^ 2 + Int.natAbs ((407 : ℤ) - (7 : ℤ)) ^ 2 = 137 * 2377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (407 ^ 2 + Int.natAbs ((407 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 407 ^ 2 + Int.natAbs ((407 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 64493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (407 ^ 2 + Int.natAbs ((407 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 407 ^ 2 + Int.natAbs ((407 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 64177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (407 ^ 2 + Int.natAbs ((407 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 407 ^ 2 + Int.natAbs ((407 : ℤ) - (17 : ℤ)) ^ 2 = 61 * 5209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_408 (h3 : 3 < 408) : ∃ p : ℕ, IsLeastPrimeSumSq 408 p ∧ p < 408 := by
  have _ := h3
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (408 ^ 2 + Int.natAbs ((408 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 408 ^ 2 + Int.natAbs ((408 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 165650 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (408 ^ 2 + Int.natAbs ((408 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 408 ^ 2 + Int.natAbs ((408 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 110163 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (408 ^ 2 + Int.natAbs ((408 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 408 ^ 2 + Int.natAbs ((408 : ℤ) - (5 : ℤ)) ^ 2 = 173 * 1901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (408 ^ 2 + Int.natAbs ((408 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 408 ^ 2 + Int.natAbs ((408 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 65453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_409 (h3 : 3 < 409) : ∃ p : ℕ, IsLeastPrimeSumSq 409 p ∧ p < 409 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (409 ^ 2 + Int.natAbs ((409 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 409 ^ 2 + Int.natAbs ((409 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 166465 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_410 (h3 : 3 < 410) : ∃ p : ℕ, IsLeastPrimeSumSq 410 p ∧ p < 410 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (410 ^ 2 + Int.natAbs ((410 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 410 ^ 2 + Int.natAbs ((410 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 167282 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (410 ^ 2 + Int.natAbs ((410 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 410 ^ 2 + Int.natAbs ((410 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 25673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (410 ^ 2 + Int.natAbs ((410 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 410 ^ 2 + Int.natAbs ((410 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 66425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_411 (h3 : 3 < 411) : ∃ p : ℕ, IsLeastPrimeSumSq 411 p ∧ p < 411 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (411 ^ 2 + Int.natAbs ((411 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 411 ^ 2 + Int.natAbs ((411 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 168101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (411 ^ 2 + Int.natAbs ((411 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 411 ^ 2 + Int.natAbs ((411 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 111795 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_412 (h3 : 3 < 412) : ∃ p : ℕ, IsLeastPrimeSumSq 412 p ∧ p < 412 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (412 ^ 2 + Int.natAbs ((412 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 412 ^ 2 + Int.natAbs ((412 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 168922 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (412 ^ 2 + Int.natAbs ((412 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 412 ^ 2 + Int.natAbs ((412 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 67405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (412 ^ 2 + Int.natAbs ((412 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 412 ^ 2 + Int.natAbs ((412 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 19729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_413 (h3 : 3 < 413) : ∃ p : ℕ, IsLeastPrimeSumSq 413 p ∧ p < 413 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (413 ^ 2 + Int.natAbs ((413 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 413 ^ 2 + Int.natAbs ((413 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 169745 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_414 (h3 : 3 < 414) : ∃ p : ℕ, IsLeastPrimeSumSq 414 p ∧ p < 414 := by
  have _ := h3
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (414 ^ 2 + Int.natAbs ((414 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 414 ^ 2 + Int.natAbs ((414 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 170570 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (414 ^ 2 + Int.natAbs ((414 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 414 ^ 2 + Int.natAbs ((414 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 113439 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (414 ^ 2 + Int.natAbs ((414 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 414 ^ 2 + Int.natAbs ((414 : ℤ) - (5 : ℤ)) ^ 2 = 149 * 2273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (414 ^ 2 + Int.natAbs ((414 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 414 ^ 2 + Int.natAbs ((414 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 67409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (414 ^ 2 + Int.natAbs ((414 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 414 ^ 2 + Int.natAbs ((414 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 66761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (414 ^ 2 + Int.natAbs ((414 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 414 ^ 2 + Int.natAbs ((414 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 19541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (414 ^ 2 + Int.natAbs ((414 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 414 ^ 2 + Int.natAbs ((414 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 65801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_415 (h3 : 3 < 415) : ∃ p : ℕ, IsLeastPrimeSumSq 415 p ∧ p < 415 := by
  have _ := h3
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (415 ^ 2 + Int.natAbs ((415 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 415 ^ 2 + Int.natAbs ((415 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 171397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (415 ^ 2 + Int.natAbs ((415 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 415 ^ 2 + Int.natAbs ((415 : ℤ) - (3 : ℤ)) ^ 2 = 569 * 601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (415 ^ 2 + Int.natAbs ((415 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 415 ^ 2 + Int.natAbs ((415 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 68065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (415 ^ 2 + Int.natAbs ((415 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 415 ^ 2 + Int.natAbs ((415 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 26053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (415 ^ 2 + Int.natAbs ((415 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 415 ^ 2 + Int.natAbs ((415 : ℤ) - (11 : ℤ)) ^ 2 = 89 * 3769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (415 ^ 2 + Int.natAbs ((415 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 415 ^ 2 + Int.natAbs ((415 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 19637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (415 ^ 2 + Int.natAbs ((415 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 415 ^ 2 + Int.natAbs ((415 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 25433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (415 ^ 2 + Int.natAbs ((415 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 415 ^ 2 + Int.natAbs ((415 : ℤ) - (19 : ℤ)) ^ 2 = 37 * 8893 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_416 (h3 : 3 < 416) : ∃ p : ℕ, IsLeastPrimeSumSq 416 p ∧ p < 416 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (416 ^ 2 + Int.natAbs ((416 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 416 ^ 2 + Int.natAbs ((416 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 172226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (416 ^ 2 + Int.natAbs ((416 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 416 ^ 2 + Int.natAbs ((416 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 68725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (416 ^ 2 + Int.natAbs ((416 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 416 ^ 2 + Int.natAbs ((416 : ℤ) - (5 : ℤ)) ^ 2 = 281 * 1217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_417 (h3 : 3 < 417) : ∃ p : ℕ, IsLeastPrimeSumSq 417 p ∧ p < 417 := by
  have _ := h3
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (417 ^ 2 + Int.natAbs ((417 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 417 ^ 2 + Int.natAbs ((417 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 173057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (417 ^ 2 + Int.natAbs ((417 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 417 ^ 2 + Int.natAbs ((417 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 115095 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (417 ^ 2 + Int.natAbs ((417 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 417 ^ 2 + Int.natAbs ((417 : ℤ) - (5 : ℤ)) ^ 2 = 113 * 3041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (417 ^ 2 + Int.natAbs ((417 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 417 ^ 2 + Int.natAbs ((417 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 20117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (417 ^ 2 + Int.natAbs ((417 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 417 ^ 2 + Int.natAbs ((417 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 67745 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (417 ^ 2 + Int.natAbs ((417 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 417 ^ 2 + Int.natAbs ((417 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 67421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (417 ^ 2 + Int.natAbs ((417 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 417 ^ 2 + Int.natAbs ((417 : ℤ) - (17 : ℤ)) ^ 2 = 233 * 1433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (417 ^ 2 + Int.natAbs ((417 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 417 ^ 2 + Int.natAbs ((417 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 25561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (417 ^ 2 + Int.natAbs ((417 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 417 ^ 2 + Int.natAbs ((417 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 65825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (417 ^ 2 + Int.natAbs ((417 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 417 ^ 2 + Int.natAbs ((417 : ℤ) - (29 : ℤ)) ^ 2 = 41 * 7913 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (417 ^ 2 + Int.natAbs ((417 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 417 ^ 2 + Int.natAbs ((417 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 64577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_418 (h3 : 3 < 418) : ∃ p : ℕ, IsLeastPrimeSumSq 418 p ∧ p < 418 := by
  have _ := h3
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (418 ^ 2 + Int.natAbs ((418 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 418 ^ 2 + Int.natAbs ((418 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 173890 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (418 ^ 2 + Int.natAbs ((418 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 418 ^ 2 + Int.natAbs ((418 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 9377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (418 ^ 2 + Int.natAbs ((418 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 418 ^ 2 + Int.natAbs ((418 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 26561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (418 ^ 2 + Int.natAbs ((418 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 418 ^ 2 + Int.natAbs ((418 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 68729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (418 ^ 2 + Int.natAbs ((418 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 418 ^ 2 + Int.natAbs ((418 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 30943 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (418 ^ 2 + Int.natAbs ((418 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 418 ^ 2 + Int.natAbs ((418 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 11681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (418 ^ 2 + Int.natAbs ((418 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 418 ^ 2 + Int.natAbs ((418 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 67105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (418 ^ 2 + Int.natAbs ((418 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 418 ^ 2 + Int.natAbs ((418 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 66785 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_419 (h3 : 3 < 419) : ∃ p : ℕ, IsLeastPrimeSumSq 419 p ∧ p < 419 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (419 ^ 2 + Int.natAbs ((419 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 419 ^ 2 + Int.natAbs ((419 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 174725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_420 (h3 : 3 < 420) : ∃ p : ℕ, IsLeastPrimeSumSq 420 p ∧ p < 420 := by
  have _ := h3
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (420 ^ 2 + Int.natAbs ((420 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 420 ^ 2 + Int.natAbs ((420 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 175562 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (420 ^ 2 + Int.natAbs ((420 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 420 ^ 2 + Int.natAbs ((420 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 116763 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (420 ^ 2 + Int.natAbs ((420 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 420 ^ 2 + Int.natAbs ((420 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 69725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (420 ^ 2 + Int.natAbs ((420 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 420 ^ 2 + Int.natAbs ((420 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 49567 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (420 ^ 2 + Int.natAbs ((420 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 420 ^ 2 + Int.natAbs ((420 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 26437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_421 (h3 : 3 < 421) : ∃ p : ℕ, IsLeastPrimeSumSq 421 p ∧ p < 421 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (421 ^ 2 + Int.natAbs ((421 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 421 ^ 2 + Int.natAbs ((421 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 176401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (421 ^ 2 + Int.natAbs ((421 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 421 ^ 2 + Int.natAbs ((421 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 70393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (421 ^ 2 + Int.natAbs ((421 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 421 ^ 2 + Int.natAbs ((421 : ℤ) - (5 : ℤ)) ^ 2 = 433 * 809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_422 (h3 : 3 < 422) : ∃ p : ℕ, IsLeastPrimeSumSq 422 p ∧ p < 422 := by
  have _ := h3
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (422 ^ 2 + Int.natAbs ((422 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 422 ^ 2 + Int.natAbs ((422 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 177242 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (422 ^ 2 + Int.natAbs ((422 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 422 ^ 2 + Int.natAbs ((422 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 70729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (422 ^ 2 + Int.natAbs ((422 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 422 ^ 2 + Int.natAbs ((422 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 12137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (422 ^ 2 + Int.natAbs ((422 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 422 ^ 2 + Int.natAbs ((422 : ℤ) - (7 : ℤ)) ^ 2 = 137 * 2557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (422 ^ 2 + Int.natAbs ((422 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 422 ^ 2 + Int.natAbs ((422 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 69401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (422 ^ 2 + Int.natAbs ((422 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 422 ^ 2 + Int.natAbs ((422 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 69073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (422 ^ 2 + Int.natAbs ((422 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 422 ^ 2 + Int.natAbs ((422 : ℤ) - (17 : ℤ)) ^ 2 = 313 * 1093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (422 ^ 2 + Int.natAbs ((422 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 422 ^ 2 + Int.natAbs ((422 : ℤ) - (19 : ℤ)) ^ 2 = 17 * 20029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (422 ^ 2 + Int.natAbs ((422 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 422 ^ 2 + Int.natAbs ((422 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 67457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (422 ^ 2 + Int.natAbs ((422 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 422 ^ 2 + Int.natAbs ((422 : ℤ) - (29 : ℤ)) ^ 2 = 317 * 1049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (422 ^ 2 + Int.natAbs ((422 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 422 ^ 2 + Int.natAbs ((422 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 66193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_423 (h3 : 3 < 423) : ∃ p : ℕ, IsLeastPrimeSumSq 423 p ∧ p < 423 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (423 ^ 2 + Int.natAbs ((423 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 423 ^ 2 + Int.natAbs ((423 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 178085 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (423 ^ 2 + Int.natAbs ((423 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 423 ^ 2 + Int.natAbs ((423 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 118443 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_424 (h3 : 3 < 424) : ∃ p : ℕ, IsLeastPrimeSumSq 424 p ∧ p < 424 := by
  have _ := h3
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (424 ^ 2 + Int.natAbs ((424 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 424 ^ 2 + Int.natAbs ((424 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 178930 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (424 ^ 2 + Int.natAbs ((424 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 424 ^ 2 + Int.natAbs ((424 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 21001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (424 ^ 2 + Int.natAbs ((424 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 424 ^ 2 + Int.natAbs ((424 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 12253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (424 ^ 2 + Int.natAbs ((424 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 424 ^ 2 + Int.natAbs ((424 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 70733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (424 ^ 2 + Int.natAbs ((424 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 424 ^ 2 + Int.natAbs ((424 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 70069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (424 ^ 2 + Int.natAbs ((424 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 424 ^ 2 + Int.natAbs ((424 : ℤ) - (13 : ℤ)) ^ 2 = 157 * 2221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (424 ^ 2 + Int.natAbs ((424 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 424 ^ 2 + Int.natAbs ((424 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 69085 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_425 (h3 : 3 < 425) : ∃ p : ℕ, IsLeastPrimeSumSq 425 p ∧ p < 425 := by
  have _ := h3
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (425 ^ 2 + Int.natAbs ((425 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 425 ^ 2 + Int.natAbs ((425 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 179777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (425 ^ 2 + Int.natAbs ((425 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 425 ^ 2 + Int.natAbs ((425 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 27593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (425 ^ 2 + Int.natAbs ((425 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 425 ^ 2 + Int.natAbs ((425 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 71405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (425 ^ 2 + Int.natAbs ((425 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 425 ^ 2 + Int.natAbs ((425 : ℤ) - (7 : ℤ)) ^ 2 = 269 * 1321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_426 (h3 : 3 < 426) : ∃ p : ℕ, IsLeastPrimeSumSq 426 p ∧ p < 426 := by
  have _ := h3
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (426 ^ 2 + Int.natAbs ((426 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 426 ^ 2 + Int.natAbs ((426 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 180626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (426 ^ 2 + Int.natAbs ((426 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 426 ^ 2 + Int.natAbs ((426 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 120135 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (426 ^ 2 + Int.natAbs ((426 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 426 ^ 2 + Int.natAbs ((426 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 21101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (426 ^ 2 + Int.natAbs ((426 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 426 ^ 2 + Int.natAbs ((426 : ℤ) - (7 : ℤ)) ^ 2 = 557 * 641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (426 ^ 2 + Int.natAbs ((426 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 426 ^ 2 + Int.natAbs ((426 : ℤ) - (11 : ℤ)) ^ 2 = 577 * 613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (426 ^ 2 + Int.natAbs ((426 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 426 ^ 2 + Int.natAbs ((426 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 70409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_427 (h3 : 3 < 427) : ∃ p : ℕ, IsLeastPrimeSumSq 427 p ∧ p < 427 := by
  have _ := h3
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (427 ^ 2 + Int.natAbs ((427 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 427 ^ 2 + Int.natAbs ((427 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 181477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (427 ^ 2 + Int.natAbs ((427 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 427 ^ 2 + Int.natAbs ((427 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 72421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (427 ^ 2 + Int.natAbs ((427 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 427 ^ 2 + Int.natAbs ((427 : ℤ) - (5 : ℤ)) ^ 2 = 353 * 1021 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (427 ^ 2 + Int.natAbs ((427 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 427 ^ 2 + Int.natAbs ((427 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 51247 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (427 ^ 2 + Int.natAbs ((427 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 427 ^ 2 + Int.natAbs ((427 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 71077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (427 ^ 2 + Int.natAbs ((427 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 427 ^ 2 + Int.natAbs ((427 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 70745 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_428 (h3 : 3 < 428) : ∃ p : ℕ, IsLeastPrimeSumSq 428 p ∧ p < 428 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (428 ^ 2 + Int.natAbs ((428 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 428 ^ 2 + Int.natAbs ((428 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 182330 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_429 (h3 : 3 < 429) : ∃ p : ℕ, IsLeastPrimeSumSq 429 p ∧ p < 429 := by
  have _ := h3
  refine ⟨59, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 183185 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 121839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 21401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 72425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 71753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 27469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 70757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (19 : ℤ)) ^ 2 = 349 * 1009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (23 : ℤ)) ^ 2 = 409 * 853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (29 : ℤ)) ^ 2 = 149 * 2309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 68489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 67541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 66917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (43 : ℤ)) ^ 2 = 37 * 9001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 65993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (429 ^ 2 + Int.natAbs ((429 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 429 ^ 2 + Int.natAbs ((429 : ℤ) - (53 : ℤ)) ^ 2 = 41 * 7937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_430 (h3 : 3 < 430) : ∃ p : ℕ, IsLeastPrimeSumSq 430 p ∧ p < 430 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (430 ^ 2 + Int.natAbs ((430 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 430 ^ 2 + Int.natAbs ((430 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 184042 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_431 (h3 : 3 < 431) : ∃ p : ℕ, IsLeastPrimeSumSq 431 p ∧ p < 431 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (431 ^ 2 + Int.natAbs ((431 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 431 ^ 2 + Int.natAbs ((431 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 184901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (431 ^ 2 + Int.natAbs ((431 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 431 ^ 2 + Int.natAbs ((431 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 73789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (431 ^ 2 + Int.natAbs ((431 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 431 ^ 2 + Int.natAbs ((431 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 28249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_432 (h3 : 3 < 432) : ∃ p : ℕ, IsLeastPrimeSumSq 432 p ∧ p < 432 := by
  have _ := h3
  refine ⟨59, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 185762 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 123555 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 28381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (7 : ℤ)) ^ 2 = 181 * 2029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 72773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 72437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (17 : ℤ)) ^ 2 = 241 * 1489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 12317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 70781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (29 : ℤ)) ^ 2 = 41 * 8513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 69485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (37 : ℤ)) ^ 2 = 277 * 1237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 67901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 67589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (47 : ℤ)) ^ 2 = 17 * 19697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (432 ^ 2 + Int.natAbs ((432 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 432 ^ 2 + Int.natAbs ((432 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 66053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_433 (h3 : 3 < 433) : ∃ p : ℕ, IsLeastPrimeSumSq 433 p ∧ p < 433 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (433 ^ 2 + Int.natAbs ((433 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 433 ^ 2 + Int.natAbs ((433 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 186625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (433 ^ 2 + Int.natAbs ((433 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 433 ^ 2 + Int.natAbs ((433 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 12841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_434 (h3 : 3 < 434) : ∃ p : ℕ, IsLeastPrimeSumSq 434 p ∧ p < 434 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (434 ^ 2 + Int.natAbs ((434 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 434 ^ 2 + Int.natAbs ((434 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 187490 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_435 (h3 : 3 < 435) : ∃ p : ℕ, IsLeastPrimeSumSq 435 p ∧ p < 435 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (435 ^ 2 + Int.natAbs ((435 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 435 ^ 2 + Int.natAbs ((435 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 188357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (435 ^ 2 + Int.natAbs ((435 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 435 ^ 2 + Int.natAbs ((435 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 125283 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (435 ^ 2 + Int.natAbs ((435 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 435 ^ 2 + Int.natAbs ((435 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 74825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_436 (h3 : 3 < 436) : ∃ p : ℕ, IsLeastPrimeSumSq 436 p ∧ p < 436 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (436 ^ 2 + Int.natAbs ((436 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 436 ^ 2 + Int.natAbs ((436 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 189226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (436 ^ 2 + Int.natAbs ((436 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 436 ^ 2 + Int.natAbs ((436 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 75517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_437 (h3 : 3 < 437) : ∃ p : ℕ, IsLeastPrimeSumSq 437 p ∧ p < 437 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (437 ^ 2 + Int.natAbs ((437 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 437 ^ 2 + Int.natAbs ((437 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 190097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (437 ^ 2 + Int.natAbs ((437 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 437 ^ 2 + Int.natAbs ((437 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 75865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_438 (h3 : 3 < 438) : ∃ p : ℕ, IsLeastPrimeSumSq 438 p ∧ p < 438 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (438 ^ 2 + Int.natAbs ((438 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 438 ^ 2 + Int.natAbs ((438 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 190970 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (438 ^ 2 + Int.natAbs ((438 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 438 ^ 2 + Int.natAbs ((438 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 127023 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_439 (h3 : 3 < 439) : ∃ p : ℕ, IsLeastPrimeSumSq 439 p ∧ p < 439 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (439 ^ 2 + Int.natAbs ((439 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 439 ^ 2 + Int.natAbs ((439 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 191845 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (439 ^ 2 + Int.natAbs ((439 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 439 ^ 2 + Int.natAbs ((439 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 9337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_440 (h3 : 3 < 440) : ∃ p : ℕ, IsLeastPrimeSumSq 440 p ∧ p < 440 := by
  have _ := h3
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (440 ^ 2 + Int.natAbs ((440 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 440 ^ 2 + Int.natAbs ((440 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 192722 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (440 ^ 2 + Int.natAbs ((440 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 440 ^ 2 + Int.natAbs ((440 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 13261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (440 ^ 2 + Int.natAbs ((440 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 440 ^ 2 + Int.natAbs ((440 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 76565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (440 ^ 2 + Int.natAbs ((440 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 440 ^ 2 + Int.natAbs ((440 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 22417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (440 ^ 2 + Int.natAbs ((440 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 440 ^ 2 + Int.natAbs ((440 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 34331 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (440 ^ 2 + Int.natAbs ((440 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 440 ^ 2 + Int.natAbs ((440 : ℤ) - (13 : ℤ)) ^ 2 = 41 * 9169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (440 ^ 2 + Int.natAbs ((440 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 440 ^ 2 + Int.natAbs ((440 : ℤ) - (17 : ℤ)) ^ 2 = 401 * 929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (440 ^ 2 + Int.natAbs ((440 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 440 ^ 2 + Int.natAbs ((440 : ℤ) - (19 : ℤ)) ^ 2 = 53 * 6997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (440 ^ 2 + Int.natAbs ((440 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 440 ^ 2 + Int.natAbs ((440 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 21617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_441 (h3 : 3 < 441) : ∃ p : ℕ, IsLeastPrimeSumSq 441 p ∧ p < 441 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (441 ^ 2 + Int.natAbs ((441 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 441 ^ 2 + Int.natAbs ((441 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 193601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (441 ^ 2 + Int.natAbs ((441 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 441 ^ 2 + Int.natAbs ((441 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 128775 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_442 (h3 : 3 < 442) : ∃ p : ℕ, IsLeastPrimeSumSq 442 p ∧ p < 442 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (442 ^ 2 + Int.natAbs ((442 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 442 ^ 2 + Int.natAbs ((442 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 194482 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (442 ^ 2 + Int.natAbs ((442 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 442 ^ 2 + Int.natAbs ((442 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 77617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_443 (h3 : 3 < 443) : ∃ p : ℕ, IsLeastPrimeSumSq 443 p ∧ p < 443 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (443 ^ 2 + Int.natAbs ((443 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 443 ^ 2 + Int.natAbs ((443 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 195365 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_444 (h3 : 3 < 444) : ∃ p : ℕ, IsLeastPrimeSumSq 444 p ∧ p < 444 := by
  have _ := h3
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (444 ^ 2 + Int.natAbs ((444 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 444 ^ 2 + Int.natAbs ((444 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 196250 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (444 ^ 2 + Int.natAbs ((444 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 444 ^ 2 + Int.natAbs ((444 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 130539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (444 ^ 2 + Int.natAbs ((444 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 444 ^ 2 + Int.natAbs ((444 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 29989 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (444 ^ 2 + Int.natAbs ((444 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 444 ^ 2 + Int.natAbs ((444 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 77621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (444 ^ 2 + Int.natAbs ((444 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 444 ^ 2 + Int.natAbs ((444 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 76925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (444 ^ 2 + Int.natAbs ((444 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 444 ^ 2 + Int.natAbs ((444 : ℤ) - (13 : ℤ)) ^ 2 = 61 * 6277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (444 ^ 2 + Int.natAbs ((444 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 444 ^ 2 + Int.natAbs ((444 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 75893 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_445 (h3 : 3 < 445) : ∃ p : ℕ, IsLeastPrimeSumSq 445 p ∧ p < 445 := by
  have _ := h3
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (445 ^ 2 + Int.natAbs ((445 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 445 ^ 2 + Int.natAbs ((445 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 197137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (445 ^ 2 + Int.natAbs ((445 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 445 ^ 2 + Int.natAbs ((445 : ℤ) - (3 : ℤ)) ^ 2 = 61 * 6449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (445 ^ 2 + Int.natAbs ((445 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 445 ^ 2 + Int.natAbs ((445 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 78325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (445 ^ 2 + Int.natAbs ((445 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 445 ^ 2 + Int.natAbs ((445 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 10537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_446 (h3 : 3 < 446) : ∃ p : ℕ, IsLeastPrimeSumSq 446 p ∧ p < 446 := by
  have _ := h3
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (446 ^ 2 + Int.natAbs ((446 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 446 ^ 2 + Int.natAbs ((446 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 198026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (446 ^ 2 + Int.natAbs ((446 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 446 ^ 2 + Int.natAbs ((446 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 79033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (446 ^ 2 + Int.natAbs ((446 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 446 ^ 2 + Int.natAbs ((446 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 23141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (446 ^ 2 + Int.natAbs ((446 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 446 ^ 2 + Int.natAbs ((446 : ℤ) - (7 : ℤ)) ^ 2 = 109 * 3593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (446 ^ 2 + Int.natAbs ((446 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 446 ^ 2 + Int.natAbs ((446 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 29857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (446 ^ 2 + Int.natAbs ((446 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 446 ^ 2 + Int.natAbs ((446 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 77281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (446 ^ 2 + Int.natAbs ((446 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 446 ^ 2 + Int.natAbs ((446 : ℤ) - (17 : ℤ)) ^ 2 = 113 * 3389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (446 ^ 2 + Int.natAbs ((446 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 446 ^ 2 + Int.natAbs ((446 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 76249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (446 ^ 2 + Int.natAbs ((446 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 446 ^ 2 + Int.natAbs ((446 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 75569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (446 ^ 2 + Int.natAbs ((446 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 446 ^ 2 + Int.natAbs ((446 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 74561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_447 (h3 : 3 < 447) : ∃ p : ℕ, IsLeastPrimeSumSq 447 p ∧ p < 447 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (447 ^ 2 + Int.natAbs ((447 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 447 ^ 2 + Int.natAbs ((447 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 198917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (447 ^ 2 + Int.natAbs ((447 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 447 ^ 2 + Int.natAbs ((447 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 132315 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_448 (h3 : 3 < 448) : ∃ p : ℕ, IsLeastPrimeSumSq 448 p ∧ p < 448 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (448 ^ 2 + Int.natAbs ((448 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 448 ^ 2 + Int.natAbs ((448 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 199810 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_449 (h3 : 3 < 449) : ∃ p : ℕ, IsLeastPrimeSumSq 449 p ∧ p < 449 := by
  have _ := h3
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (449 ^ 2 + Int.natAbs ((449 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 449 ^ 2 + Int.natAbs ((449 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 200705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (449 ^ 2 + Int.natAbs ((449 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 449 ^ 2 + Int.natAbs ((449 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 30809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (449 ^ 2 + Int.natAbs ((449 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 449 ^ 2 + Int.natAbs ((449 : ℤ) - (5 : ℤ)) ^ 2 = 373 * 1069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (449 ^ 2 + Int.natAbs ((449 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 449 ^ 2 + Int.natAbs ((449 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 79393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (449 ^ 2 + Int.natAbs ((449 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 449 ^ 2 + Int.natAbs ((449 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 78689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (449 ^ 2 + Int.natAbs ((449 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 449 ^ 2 + Int.natAbs ((449 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 23041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (449 ^ 2 + Int.natAbs ((449 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 449 ^ 2 + Int.natAbs ((449 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 77645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_450 (h3 : 3 < 450) : ∃ p : ℕ, IsLeastPrimeSumSq 450 p ∧ p < 450 := by
  have _ := h3
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (450 ^ 2 + Int.natAbs ((450 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 450 ^ 2 + Int.natAbs ((450 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 201602 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (450 ^ 2 + Int.natAbs ((450 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 450 ^ 2 + Int.natAbs ((450 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 134103 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (450 ^ 2 + Int.natAbs ((450 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 450 ^ 2 + Int.natAbs ((450 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 80105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (450 ^ 2 + Int.natAbs ((450 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 450 ^ 2 + Int.natAbs ((450 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 30673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (450 ^ 2 + Int.natAbs ((450 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 450 ^ 2 + Int.natAbs ((450 : ℤ) - (11 : ℤ)) ^ 2 = 53 * 7457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (450 ^ 2 + Int.natAbs ((450 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 450 ^ 2 + Int.natAbs ((450 : ℤ) - (13 : ℤ)) ^ 2 = 89 * 4421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_451 (h3 : 3 < 451) : ∃ p : ℕ, IsLeastPrimeSumSq 451 p ∧ p < 451 := by
  have _ := h3
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (451 ^ 2 + Int.natAbs ((451 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 451 ^ 2 + Int.natAbs ((451 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 202501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (451 ^ 2 + Int.natAbs ((451 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 451 ^ 2 + Int.natAbs ((451 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 80821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (451 ^ 2 + Int.natAbs ((451 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 451 ^ 2 + Int.natAbs ((451 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 13873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (451 ^ 2 + Int.natAbs ((451 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 451 ^ 2 + Int.natAbs ((451 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 23561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (451 ^ 2 + Int.natAbs ((451 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 451 ^ 2 + Int.natAbs ((451 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 36091 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (451 ^ 2 + Int.natAbs ((451 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 451 ^ 2 + Int.natAbs ((451 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 79049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_452 (h3 : 3 < 452) : ∃ p : ℕ, IsLeastPrimeSumSq 452 p ∧ p < 452 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (452 ^ 2 + Int.natAbs ((452 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 452 ^ 2 + Int.natAbs ((452 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 203402 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (452 ^ 2 + Int.natAbs ((452 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 452 ^ 2 + Int.natAbs ((452 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 81181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_453 (h3 : 3 < 453) : ∃ p : ℕ, IsLeastPrimeSumSq 453 p ∧ p < 453 := by
  have _ := h3
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (453 ^ 2 + Int.natAbs ((453 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 453 ^ 2 + Int.natAbs ((453 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 204305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (453 ^ 2 + Int.natAbs ((453 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 453 ^ 2 + Int.natAbs ((453 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 135903 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (453 ^ 2 + Int.natAbs ((453 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 453 ^ 2 + Int.natAbs ((453 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 13997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (453 ^ 2 + Int.natAbs ((453 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 453 ^ 2 + Int.natAbs ((453 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 80825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (453 ^ 2 + Int.natAbs ((453 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 453 ^ 2 + Int.natAbs ((453 : ℤ) - (11 : ℤ)) ^ 2 = 397 * 1009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (453 ^ 2 + Int.natAbs ((453 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 453 ^ 2 + Int.natAbs ((453 : ℤ) - (13 : ℤ)) ^ 2 = 89 * 4481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (453 ^ 2 + Int.natAbs ((453 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 453 ^ 2 + Int.natAbs ((453 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 79061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (453 ^ 2 + Int.natAbs ((453 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 453 ^ 2 + Int.natAbs ((453 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 78713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_454 (h3 : 3 < 454) : ∃ p : ℕ, IsLeastPrimeSumSq 454 p ∧ p < 454 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (454 ^ 2 + Int.natAbs ((454 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 454 ^ 2 + Int.natAbs ((454 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 205210 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_455 (h3 : 3 < 455) : ∃ p : ℕ, IsLeastPrimeSumSq 455 p ∧ p < 455 := by
  have _ := h3
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (455 ^ 2 + Int.natAbs ((455 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 455 ^ 2 + Int.natAbs ((455 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 206117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (455 ^ 2 + Int.natAbs ((455 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 455 ^ 2 + Int.natAbs ((455 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 11117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (455 ^ 2 + Int.natAbs ((455 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 455 ^ 2 + Int.natAbs ((455 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 81905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (455 ^ 2 + Int.natAbs ((455 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 455 ^ 2 + Int.natAbs ((455 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 58247 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_456 (h3 : 3 < 456) : ∃ p : ℕ, IsLeastPrimeSumSq 456 p ∧ p < 456 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (456 ^ 2 + Int.natAbs ((456 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 456 ^ 2 + Int.natAbs ((456 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 207026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (456 ^ 2 + Int.natAbs ((456 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 456 ^ 2 + Int.natAbs ((456 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 137715 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_457 (h3 : 3 < 457) : ∃ p : ℕ, IsLeastPrimeSumSq 457 p ∧ p < 457 := by
  have _ := h3
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (457 ^ 2 + Int.natAbs ((457 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 457 ^ 2 + Int.natAbs ((457 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 207937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (457 ^ 2 + Int.natAbs ((457 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 457 ^ 2 + Int.natAbs ((457 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 82993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (457 ^ 2 + Int.natAbs ((457 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 457 ^ 2 + Int.natAbs ((457 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 31781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (457 ^ 2 + Int.natAbs ((457 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 457 ^ 2 + Int.natAbs ((457 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 24197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (457 ^ 2 + Int.natAbs ((457 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 457 ^ 2 + Int.natAbs ((457 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 81553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (457 ^ 2 + Int.natAbs ((457 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 457 ^ 2 + Int.natAbs ((457 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 81197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (457 ^ 2 + Int.natAbs ((457 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 457 ^ 2 + Int.natAbs ((457 : ℤ) - (17 : ℤ)) ^ 2 = 37 * 10877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (457 ^ 2 + Int.natAbs ((457 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 457 ^ 2 + Int.natAbs ((457 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 13817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (457 ^ 2 + Int.natAbs ((457 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 457 ^ 2 + Int.natAbs ((457 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 79441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_458 (h3 : 3 < 458) : ∃ p : ℕ, IsLeastPrimeSumSq 458 p ∧ p < 458 := by
  have _ := h3
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (458 ^ 2 + Int.natAbs ((458 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 458 ^ 2 + Int.natAbs ((458 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 208850 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (458 ^ 2 + Int.natAbs ((458 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 458 ^ 2 + Int.natAbs ((458 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 24517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (458 ^ 2 + Int.natAbs ((458 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 458 ^ 2 + Int.natAbs ((458 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 31921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (458 ^ 2 + Int.natAbs ((458 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 458 ^ 2 + Int.natAbs ((458 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 82633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_459 (h3 : 3 < 459) : ∃ p : ℕ, IsLeastPrimeSumSq 459 p ∧ p < 459 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (459 ^ 2 + Int.natAbs ((459 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 459 ^ 2 + Int.natAbs ((459 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 209765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (459 ^ 2 + Int.natAbs ((459 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 459 ^ 2 + Int.natAbs ((459 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 139539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_460 (h3 : 3 < 460) : ∃ p : ℕ, IsLeastPrimeSumSq 460 p ∧ p < 460 := by
  have _ := h3
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (460 ^ 2 + Int.natAbs ((460 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 460 ^ 2 + Int.natAbs ((460 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 210682 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (460 ^ 2 + Int.natAbs ((460 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 460 ^ 2 + Int.natAbs ((460 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 7933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (460 ^ 2 + Int.natAbs ((460 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 460 ^ 2 + Int.natAbs ((460 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 83725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (460 ^ 2 + Int.natAbs ((460 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 460 ^ 2 + Int.natAbs ((460 : ℤ) - (7 : ℤ)) ^ 2 = 97 * 4297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_461 (h3 : 3 < 461) : ∃ p : ℕ, IsLeastPrimeSumSq 461 p ∧ p < 461 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (461 ^ 2 + Int.natAbs ((461 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 461 ^ 2 + Int.natAbs ((461 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 211601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (461 ^ 2 + Int.natAbs ((461 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 461 ^ 2 + Int.natAbs ((461 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 84457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_462 (h3 : 3 < 462) : ∃ p : ℕ, IsLeastPrimeSumSq 462 p ∧ p < 462 := by
  have _ := h3
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (462 ^ 2 + Int.natAbs ((462 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 462 ^ 2 + Int.natAbs ((462 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 212522 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (462 ^ 2 + Int.natAbs ((462 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 462 ^ 2 + Int.natAbs ((462 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 141375 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (462 ^ 2 + Int.natAbs ((462 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 462 ^ 2 + Int.natAbs ((462 : ℤ) - (5 : ℤ)) ^ 2 = 173 * 2441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (462 ^ 2 + Int.natAbs ((462 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 462 ^ 2 + Int.natAbs ((462 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 60067 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (462 ^ 2 + Int.natAbs ((462 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 462 ^ 2 + Int.natAbs ((462 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 83369 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (462 ^ 2 + Int.natAbs ((462 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 462 ^ 2 + Int.natAbs ((462 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 83009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_463 (h3 : 3 < 463) : ∃ p : ℕ, IsLeastPrimeSumSq 463 p ∧ p < 463 := by
  have _ := h3
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (463 ^ 2 + Int.natAbs ((463 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 463 ^ 2 + Int.natAbs ((463 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 213445 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (463 ^ 2 + Int.natAbs ((463 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 463 ^ 2 + Int.natAbs ((463 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 25057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (463 ^ 2 + Int.natAbs ((463 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 463 ^ 2 + Int.natAbs ((463 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 24949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (463 ^ 2 + Int.natAbs ((463 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 463 ^ 2 + Int.natAbs ((463 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 84461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (463 ^ 2 + Int.natAbs ((463 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 463 ^ 2 + Int.natAbs ((463 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 14437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (463 ^ 2 + Int.natAbs ((463 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 463 ^ 2 + Int.natAbs ((463 : ℤ) - (13 : ℤ)) ^ 2 = 337 * 1237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (463 ^ 2 + Int.natAbs ((463 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 463 ^ 2 + Int.natAbs ((463 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 82657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (463 ^ 2 + Int.natAbs ((463 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 463 ^ 2 + Int.natAbs ((463 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 82301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_464 (h3 : 3 < 464) : ∃ p : ℕ, IsLeastPrimeSumSq 464 p ∧ p < 464 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (464 ^ 2 + Int.natAbs ((464 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 464 ^ 2 + Int.natAbs ((464 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 214370 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (464 ^ 2 + Int.natAbs ((464 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 464 ^ 2 + Int.natAbs ((464 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 32909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_465 (h3 : 3 < 465) : ∃ p : ℕ, IsLeastPrimeSumSq 465 p ∧ p < 465 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (465 ^ 2 + Int.natAbs ((465 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 465 ^ 2 + Int.natAbs ((465 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 215297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (465 ^ 2 + Int.natAbs ((465 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 465 ^ 2 + Int.natAbs ((465 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 143223 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (465 ^ 2 + Int.natAbs ((465 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 465 ^ 2 + Int.natAbs ((465 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 85565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_466 (h3 : 3 < 466) : ∃ p : ℕ, IsLeastPrimeSumSq 466 p ∧ p < 466 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (466 ^ 2 + Int.natAbs ((466 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 466 ^ 2 + Int.natAbs ((466 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 216226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (466 ^ 2 + Int.natAbs ((466 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 466 ^ 2 + Int.natAbs ((466 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 86305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_467 (h3 : 3 < 467) : ∃ p : ℕ, IsLeastPrimeSumSq 467 p ∧ p < 467 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (467 ^ 2 + Int.natAbs ((467 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 467 ^ 2 + Int.natAbs ((467 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 217157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (467 ^ 2 + Int.natAbs ((467 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 467 ^ 2 + Int.natAbs ((467 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 86677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_468 (h3 : 3 < 468) : ∃ p : ℕ, IsLeastPrimeSumSq 468 p ∧ p < 468 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (468 ^ 2 + Int.natAbs ((468 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 468 ^ 2 + Int.natAbs ((468 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 218090 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (468 ^ 2 + Int.natAbs ((468 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 468 ^ 2 + Int.natAbs ((468 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 145083 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_469 (h3 : 3 < 469) : ∃ p : ℕ, IsLeastPrimeSumSq 469 p ∧ p < 469 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (469 ^ 2 + Int.natAbs ((469 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 469 ^ 2 + Int.natAbs ((469 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 219025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (469 ^ 2 + Int.natAbs ((469 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 469 ^ 2 + Int.natAbs ((469 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 15073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_470 (h3 : 3 < 470) : ∃ p : ℕ, IsLeastPrimeSumSq 470 p ∧ p < 470 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (470 ^ 2 + Int.natAbs ((470 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 470 ^ 2 + Int.natAbs ((470 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 219962 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_471 (h3 : 3 < 471) : ∃ p : ℕ, IsLeastPrimeSumSq 471 p ∧ p < 471 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (471 ^ 2 + Int.natAbs ((471 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 471 ^ 2 + Int.natAbs ((471 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 220901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (471 ^ 2 + Int.natAbs ((471 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 471 ^ 2 + Int.natAbs ((471 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 146955 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (471 ^ 2 + Int.natAbs ((471 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 471 ^ 2 + Int.natAbs ((471 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 33769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_472 (h3 : 3 < 472) : ∃ p : ℕ, IsLeastPrimeSumSq 472 p ∧ p < 472 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (472 ^ 2 + Int.natAbs ((472 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 472 ^ 2 + Int.natAbs ((472 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 221842 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (472 ^ 2 + Int.natAbs ((472 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 472 ^ 2 + Int.natAbs ((472 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 88549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (472 ^ 2 + Int.natAbs ((472 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 472 ^ 2 + Int.natAbs ((472 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 10753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_473 (h3 : 3 < 473) : ∃ p : ℕ, IsLeastPrimeSumSq 473 p ∧ p < 473 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (473 ^ 2 + Int.natAbs ((473 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 473 ^ 2 + Int.natAbs ((473 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 222785 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (473 ^ 2 + Int.natAbs ((473 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 473 ^ 2 + Int.natAbs ((473 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 12017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_474 (h3 : 3 < 474) : ∃ p : ℕ, IsLeastPrimeSumSq 474 p ∧ p < 474 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (474 ^ 2 + Int.natAbs ((474 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 474 ^ 2 + Int.natAbs ((474 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 223730 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (474 ^ 2 + Int.natAbs ((474 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 474 ^ 2 + Int.natAbs ((474 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 148839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_475 (h3 : 3 < 475) : ∃ p : ℕ, IsLeastPrimeSumSq 475 p ∧ p < 475 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (475 ^ 2 + Int.natAbs ((475 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 475 ^ 2 + Int.natAbs ((475 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 224677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (475 ^ 2 + Int.natAbs ((475 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 475 ^ 2 + Int.natAbs ((475 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 34493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (475 ^ 2 + Int.natAbs ((475 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 475 ^ 2 + Int.natAbs ((475 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 89305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_476 (h3 : 3 < 476) : ∃ p : ℕ, IsLeastPrimeSumSq 476 p ∧ p < 476 := by
  have _ := h3
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (476 ^ 2 + Int.natAbs ((476 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 476 ^ 2 + Int.natAbs ((476 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 225626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (476 ^ 2 + Int.natAbs ((476 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 476 ^ 2 + Int.natAbs ((476 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 90061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (476 ^ 2 + Int.natAbs ((476 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 476 ^ 2 + Int.natAbs ((476 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 10937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (476 ^ 2 + Int.natAbs ((476 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 476 ^ 2 + Int.natAbs ((476 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 63791 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (476 ^ 2 + Int.natAbs ((476 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 476 ^ 2 + Int.natAbs ((476 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 15269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (476 ^ 2 + Int.natAbs ((476 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 476 ^ 2 + Int.natAbs ((476 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 88189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (476 ^ 2 + Int.natAbs ((476 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 476 ^ 2 + Int.natAbs ((476 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 25721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (476 ^ 2 + Int.natAbs ((476 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 476 ^ 2 + Int.natAbs ((476 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 87085 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (476 ^ 2 + Int.natAbs ((476 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 476 ^ 2 + Int.natAbs ((476 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 86357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (476 ^ 2 + Int.natAbs ((476 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 476 ^ 2 + Int.natAbs ((476 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 85277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_477 (h3 : 3 < 477) : ∃ p : ℕ, IsLeastPrimeSumSq 477 p ∧ p < 477 := by
  have _ := h3
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (477 ^ 2 + Int.natAbs ((477 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 477 ^ 2 + Int.natAbs ((477 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 226577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (477 ^ 2 + Int.natAbs ((477 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 477 ^ 2 + Int.natAbs ((477 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 150735 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (477 ^ 2 + Int.natAbs ((477 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 477 ^ 2 + Int.natAbs ((477 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 26489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (477 ^ 2 + Int.natAbs ((477 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 477 ^ 2 + Int.natAbs ((477 : ℤ) - (7 : ℤ)) ^ 2 = 509 * 881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (477 ^ 2 + Int.natAbs ((477 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 477 ^ 2 + Int.natAbs ((477 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 88937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (477 ^ 2 + Int.natAbs ((477 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 477 ^ 2 + Int.natAbs ((477 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 88565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (477 ^ 2 + Int.natAbs ((477 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 477 ^ 2 + Int.natAbs ((477 : ℤ) - (17 : ℤ)) ^ 2 = 157 * 2797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_478 (h3 : 3 < 478) : ∃ p : ℕ, IsLeastPrimeSumSq 478 p ∧ p < 478 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (478 ^ 2 + Int.natAbs ((478 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 478 ^ 2 + Int.natAbs ((478 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 227530 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_479 (h3 : 3 < 479) : ∃ p : ℕ, IsLeastPrimeSumSq 479 p ∧ p < 479 := by
  have _ := h3
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (479 ^ 2 + Int.natAbs ((479 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 479 ^ 2 + Int.natAbs ((479 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 228485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (479 ^ 2 + Int.natAbs ((479 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 479 ^ 2 + Int.natAbs ((479 : ℤ) - (3 : ℤ)) ^ 2 = 593 * 769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (479 ^ 2 + Int.natAbs ((479 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 479 ^ 2 + Int.natAbs ((479 : ℤ) - (5 : ℤ)) ^ 2 = 233 * 1949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (479 ^ 2 + Int.natAbs ((479 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 479 ^ 2 + Int.natAbs ((479 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 90445 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (479 ^ 2 + Int.natAbs ((479 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 479 ^ 2 + Int.natAbs ((479 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 89693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_480 (h3 : 3 < 480) : ∃ p : ℕ, IsLeastPrimeSumSq 480 p ∧ p < 480 := by
  have _ := h3
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (480 ^ 2 + Int.natAbs ((480 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 480 ^ 2 + Int.natAbs ((480 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 229442 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (480 ^ 2 + Int.natAbs ((480 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 480 ^ 2 + Int.natAbs ((480 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 152643 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (480 ^ 2 + Int.natAbs ((480 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 480 ^ 2 + Int.natAbs ((480 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 91205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (480 ^ 2 + Int.natAbs ((480 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 480 ^ 2 + Int.natAbs ((480 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 34933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_481 (h3 : 3 < 481) : ∃ p : ℕ, IsLeastPrimeSumSq 481 p ∧ p < 481 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (481 ^ 2 + Int.natAbs ((481 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 481 ^ 2 + Int.natAbs ((481 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 230401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (481 ^ 2 + Int.natAbs ((481 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 481 ^ 2 + Int.natAbs ((481 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 91969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (481 ^ 2 + Int.natAbs ((481 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 481 ^ 2 + Int.natAbs ((481 : ℤ) - (5 : ℤ)) ^ 2 = 97 * 4721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_482 (h3 : 3 < 482) : ∃ p : ℕ, IsLeastPrimeSumSq 482 p ∧ p < 482 := by
  have _ := h3
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (482 ^ 2 + Int.natAbs ((482 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 482 ^ 2 + Int.natAbs ((482 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 231362 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (482 ^ 2 + Int.natAbs ((482 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 482 ^ 2 + Int.natAbs ((482 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 92353 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (482 ^ 2 + Int.natAbs ((482 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 482 ^ 2 + Int.natAbs ((482 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 15857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (482 ^ 2 + Int.natAbs ((482 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 482 ^ 2 + Int.natAbs ((482 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 12377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (482 ^ 2 + Int.natAbs ((482 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 482 ^ 2 + Int.natAbs ((482 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 90833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (482 ^ 2 + Int.natAbs ((482 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 482 ^ 2 + Int.natAbs ((482 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 90457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (482 ^ 2 + Int.natAbs ((482 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 482 ^ 2 + Int.natAbs ((482 : ℤ) - (17 : ℤ)) ^ 2 = 157 * 2857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (482 ^ 2 + Int.natAbs ((482 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 482 ^ 2 + Int.natAbs ((482 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 34361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (482 ^ 2 + Int.natAbs ((482 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 482 ^ 2 + Int.natAbs ((482 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 88601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_483 (h3 : 3 < 483) : ∃ p : ℕ, IsLeastPrimeSumSq 483 p ∧ p < 483 := by
  have _ := h3
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (483 ^ 2 + Int.natAbs ((483 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 483 ^ 2 + Int.natAbs ((483 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 232325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (483 ^ 2 + Int.natAbs ((483 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 483 ^ 2 + Int.natAbs ((483 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 154563 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (483 ^ 2 + Int.natAbs ((483 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 483 ^ 2 + Int.natAbs ((483 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 35521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (483 ^ 2 + Int.natAbs ((483 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 483 ^ 2 + Int.natAbs ((483 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 91973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (483 ^ 2 + Int.natAbs ((483 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 483 ^ 2 + Int.natAbs ((483 : ℤ) - (11 : ℤ)) ^ 2 = 137 * 3329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (483 ^ 2 + Int.natAbs ((483 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 483 ^ 2 + Int.natAbs ((483 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 26717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (483 ^ 2 + Int.natAbs ((483 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 483 ^ 2 + Int.natAbs ((483 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 90089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (483 ^ 2 + Int.natAbs ((483 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 483 ^ 2 + Int.natAbs ((483 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 89717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (483 ^ 2 + Int.natAbs ((483 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 483 ^ 2 + Int.natAbs ((483 : ℤ) - (23 : ℤ)) ^ 2 = 23 * 19343 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (483 ^ 2 + Int.natAbs ((483 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 483 ^ 2 + Int.natAbs ((483 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 87881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (483 ^ 2 + Int.natAbs ((483 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 483 ^ 2 + Int.natAbs ((483 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 33661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (483 ^ 2 + Int.natAbs ((483 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 483 ^ 2 + Int.natAbs ((483 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 86441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (483 ^ 2 + Int.natAbs ((483 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 483 ^ 2 + Int.natAbs ((483 : ℤ) - (41 : ℤ)) ^ 2 = 193 * 2221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_484 (h3 : 3 < 484) : ∃ p : ℕ, IsLeastPrimeSumSq 484 p ∧ p < 484 := by
  have _ := h3
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (484 ^ 2 + Int.natAbs ((484 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 484 ^ 2 + Int.natAbs ((484 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 233290 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (484 ^ 2 + Int.natAbs ((484 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 484 ^ 2 + Int.natAbs ((484 : ℤ) - (3 : ℤ)) ^ 2 = 281 * 1657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (484 ^ 2 + Int.natAbs ((484 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 484 ^ 2 + Int.natAbs ((484 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 35669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (484 ^ 2 + Int.natAbs ((484 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 484 ^ 2 + Int.natAbs ((484 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 92357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (484 ^ 2 + Int.natAbs ((484 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 484 ^ 2 + Int.natAbs ((484 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 91597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (484 ^ 2 + Int.natAbs ((484 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 484 ^ 2 + Int.natAbs ((484 : ℤ) - (13 : ℤ)) ^ 2 = 61 * 7477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (484 ^ 2 + Int.natAbs ((484 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 484 ^ 2 + Int.natAbs ((484 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 90469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_485 (h3 : 3 < 485) : ∃ p : ℕ, IsLeastPrimeSumSq 485 p ∧ p < 485 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (485 ^ 2 + Int.natAbs ((485 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 485 ^ 2 + Int.natAbs ((485 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 234257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_486 (h3 : 3 < 486) : ∃ p : ℕ, IsLeastPrimeSumSq 486 p ∧ p < 486 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (486 ^ 2 + Int.natAbs ((486 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 486 ^ 2 + Int.natAbs ((486 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 235226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (486 ^ 2 + Int.natAbs ((486 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 486 ^ 2 + Int.natAbs ((486 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 156495 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_487 (h3 : 3 < 487) : ∃ p : ℕ, IsLeastPrimeSumSq 487 p ∧ p < 487 := by
  have _ := h3
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (487 ^ 2 + Int.natAbs ((487 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 487 ^ 2 + Int.natAbs ((487 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 236197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (487 ^ 2 + Int.natAbs ((487 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 487 ^ 2 + Int.natAbs ((487 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 94285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (487 ^ 2 + Int.natAbs ((487 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 487 ^ 2 + Int.natAbs ((487 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 12689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (487 ^ 2 + Int.natAbs ((487 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 487 ^ 2 + Int.natAbs ((487 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 12637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (487 ^ 2 + Int.natAbs ((487 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 487 ^ 2 + Int.natAbs ((487 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 92749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (487 ^ 2 + Int.natAbs ((487 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 487 ^ 2 + Int.natAbs ((487 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 92369 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_488 (h3 : 3 < 488) : ∃ p : ℕ, IsLeastPrimeSumSq 488 p ∧ p < 488 := by
  have _ := h3
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (488 ^ 2 + Int.natAbs ((488 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 488 ^ 2 + Int.natAbs ((488 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 237170 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (488 ^ 2 + Int.natAbs ((488 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 488 ^ 2 + Int.natAbs ((488 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 36413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (488 ^ 2 + Int.natAbs ((488 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 488 ^ 2 + Int.natAbs ((488 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 5297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (488 ^ 2 + Int.natAbs ((488 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 488 ^ 2 + Int.natAbs ((488 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 93901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (488 ^ 2 + Int.natAbs ((488 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 488 ^ 2 + Int.natAbs ((488 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 35821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (488 ^ 2 + Int.natAbs ((488 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 488 ^ 2 + Int.natAbs ((488 : ℤ) - (13 : ℤ)) ^ 2 = 73 * 6353 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (488 ^ 2 + Int.natAbs ((488 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 488 ^ 2 + Int.natAbs ((488 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 91997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (488 ^ 2 + Int.natAbs ((488 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 488 ^ 2 + Int.natAbs ((488 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 91621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (488 ^ 2 + Int.natAbs ((488 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 488 ^ 2 + Int.natAbs ((488 : ℤ) - (23 : ℤ)) ^ 2 = 53 * 8573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (488 ^ 2 + Int.natAbs ((488 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 488 ^ 2 + Int.natAbs ((488 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 89765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (488 ^ 2 + Int.natAbs ((488 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 488 ^ 2 + Int.natAbs ((488 : ℤ) - (31 : ℤ)) ^ 2 = 197 * 2269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (488 ^ 2 + Int.natAbs ((488 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 488 ^ 2 + Int.natAbs ((488 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 88309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_489 (h3 : 3 < 489) : ∃ p : ℕ, IsLeastPrimeSumSq 489 p ∧ p < 489 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (489 ^ 2 + Int.natAbs ((489 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 489 ^ 2 + Int.natAbs ((489 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 238145 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (489 ^ 2 + Int.natAbs ((489 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 489 ^ 2 + Int.natAbs ((489 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 158439 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_490 (h3 : 3 < 490) : ∃ p : ℕ, IsLeastPrimeSumSq 490 p ∧ p < 490 := by
  have _ := h3
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (490 ^ 2 + Int.natAbs ((490 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 490 ^ 2 + Int.natAbs ((490 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 239122 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (490 ^ 2 + Int.natAbs ((490 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 490 ^ 2 + Int.natAbs ((490 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 36713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (490 ^ 2 + Int.natAbs ((490 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 490 ^ 2 + Int.natAbs ((490 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 95065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (490 ^ 2 + Int.natAbs ((490 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 490 ^ 2 + Int.natAbs ((490 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 67627 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_491 (h3 : 3 < 491) : ∃ p : ℕ, IsLeastPrimeSumSq 491 p ∧ p < 491 := by
  have _ := h3
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (491 ^ 2 + Int.natAbs ((491 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 491 ^ 2 + Int.natAbs ((491 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 240101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (491 ^ 2 + Int.natAbs ((491 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 491 ^ 2 + Int.natAbs ((491 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 95845 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_492 (h3 : 3 < 492) : ∃ p : ℕ, IsLeastPrimeSumSq 492 p ∧ p < 492 := by
  have _ := h3
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (492 ^ 2 + Int.natAbs ((492 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 492 ^ 2 + Int.natAbs ((492 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 241082 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (492 ^ 2 + Int.natAbs ((492 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 492 ^ 2 + Int.natAbs ((492 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 160395 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (492 ^ 2 + Int.natAbs ((492 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 492 ^ 2 + Int.natAbs ((492 : ℤ) - (5 : ℤ)) ^ 2 = 113 * 4241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (492 ^ 2 + Int.natAbs ((492 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 492 ^ 2 + Int.natAbs ((492 : ℤ) - (7 : ℤ)) ^ 2 = 193 * 2473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (492 ^ 2 + Int.natAbs ((492 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 492 ^ 2 + Int.natAbs ((492 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 94685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (492 ^ 2 + Int.natAbs ((492 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 492 ^ 2 + Int.natAbs ((492 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 94301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_493 (h3 : 3 < 493) : ∃ p : ℕ, IsLeastPrimeSumSq 493 p ∧ p < 493 := by
  have _ := h3
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (493 ^ 2 + Int.natAbs ((493 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 493 ^ 2 + Int.natAbs ((493 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 242065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (493 ^ 2 + Int.natAbs ((493 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 493 ^ 2 + Int.natAbs ((493 : ℤ) - (3 : ℤ)) ^ 2 = 397 * 1217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (493 ^ 2 + Int.natAbs ((493 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 493 ^ 2 + Int.natAbs ((493 : ℤ) - (5 : ℤ)) ^ 2 = 389 * 1237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (493 ^ 2 + Int.natAbs ((493 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 493 ^ 2 + Int.natAbs ((493 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 95849 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (493 ^ 2 + Int.natAbs ((493 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 493 ^ 2 + Int.natAbs ((493 : ℤ) - (11 : ℤ)) ^ 2 = 61 * 7793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (493 ^ 2 + Int.natAbs ((493 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 493 ^ 2 + Int.natAbs ((493 : ℤ) - (13 : ℤ)) ^ 2 = 53 * 8933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (493 ^ 2 + Int.natAbs ((493 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 493 ^ 2 + Int.natAbs ((493 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 93925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (493 ^ 2 + Int.natAbs ((493 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 493 ^ 2 + Int.natAbs ((493 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 93545 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_494 (h3 : 3 < 494) : ∃ p : ℕ, IsLeastPrimeSumSq 494 p ∧ p < 494 := by
  have _ := h3
  refine ⟨53, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (494 ^ 2 + Int.natAbs ((494 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 494 ^ 2 + Int.natAbs ((494 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 243050 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (494 ^ 2 + Int.natAbs ((494 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 494 ^ 2 + Int.natAbs ((494 : ℤ) - (3 : ℤ)) ^ 2 = 137 * 3541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (494 ^ 2 + Int.natAbs ((494 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 494 ^ 2 + Int.natAbs ((494 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 28421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (494 ^ 2 + Int.natAbs ((494 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 494 ^ 2 + Int.natAbs ((494 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 96241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (494 ^ 2 + Int.natAbs ((494 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 494 ^ 2 + Int.natAbs ((494 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 95465 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (494 ^ 2 + Int.natAbs ((494 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 494 ^ 2 + Int.natAbs ((494 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 36569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (494 ^ 2 + Int.natAbs ((494 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 494 ^ 2 + Int.natAbs ((494 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 94313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (494 ^ 2 + Int.natAbs ((494 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 494 ^ 2 + Int.natAbs ((494 : ℤ) - (19 : ℤ)) ^ 2 = 19 * 24719 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (494 ^ 2 + Int.natAbs ((494 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 494 ^ 2 + Int.natAbs ((494 : ℤ) - (23 : ℤ)) ^ 2 = 373 * 1249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (494 ^ 2 + Int.natAbs ((494 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 494 ^ 2 + Int.natAbs ((494 : ℤ) - (29 : ℤ)) ^ 2 = 149 * 3089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (494 ^ 2 + Int.natAbs ((494 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 494 ^ 2 + Int.natAbs ((494 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 91681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (494 ^ 2 + Int.natAbs ((494 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 494 ^ 2 + Int.natAbs ((494 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 90577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (494 ^ 2 + Int.natAbs ((494 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 494 ^ 2 + Int.natAbs ((494 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 89849 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (494 ^ 2 + Int.natAbs ((494 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 494 ^ 2 + Int.natAbs ((494 : ℤ) - (43 : ℤ)) ^ 2 = 257 * 1741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (494 ^ 2 + Int.natAbs ((494 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 494 ^ 2 + Int.natAbs ((494 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 88769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_495 (h3 : 3 < 495) : ∃ p : ℕ, IsLeastPrimeSumSq 495 p ∧ p < 495 := by
  have _ := h3
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (495 ^ 2 + Int.natAbs ((495 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 495 ^ 2 + Int.natAbs ((495 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 244037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (495 ^ 2 + Int.natAbs ((495 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 495 ^ 2 + Int.natAbs ((495 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 162363 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (495 ^ 2 + Int.natAbs ((495 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 495 ^ 2 + Int.natAbs ((495 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 97025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (495 ^ 2 + Int.natAbs ((495 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 495 ^ 2 + Int.natAbs ((495 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 16661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (495 ^ 2 + Int.natAbs ((495 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 495 ^ 2 + Int.natAbs ((495 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 43571 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (495 ^ 2 + Int.natAbs ((495 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 495 ^ 2 + Int.natAbs ((495 : ℤ) - (13 : ℤ)) ^ 2 = 557 * 857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (495 ^ 2 + Int.natAbs ((495 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 495 ^ 2 + Int.natAbs ((495 : ℤ) - (17 : ℤ)) ^ 2 = 41 * 11549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (495 ^ 2 + Int.natAbs ((495 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 495 ^ 2 + Int.natAbs ((495 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 36277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (495 ^ 2 + Int.natAbs ((495 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 495 ^ 2 + Int.natAbs ((495 : ℤ) - (23 : ℤ)) ^ 2 = 61 * 7669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_496 (h3 : 3 < 496) : ∃ p : ℕ, IsLeastPrimeSumSq 496 p ∧ p < 496 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (496 ^ 2 + Int.natAbs ((496 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 496 ^ 2 + Int.natAbs ((496 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 245026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (496 ^ 2 + Int.natAbs ((496 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 496 ^ 2 + Int.natAbs ((496 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 97813 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (496 ^ 2 + Int.natAbs ((496 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 496 ^ 2 + Int.natAbs ((496 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 37469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_497 (h3 : 3 < 497) : ∃ p : ℕ, IsLeastPrimeSumSq 497 p ∧ p < 497 := by
  have _ := h3
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (497 ^ 2 + Int.natAbs ((497 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 497 ^ 2 + Int.natAbs ((497 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 246017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (497 ^ 2 + Int.natAbs ((497 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 497 ^ 2 + Int.natAbs ((497 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 98209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (497 ^ 2 + Int.natAbs ((497 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 497 ^ 2 + Int.natAbs ((497 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 37621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (497 ^ 2 + Int.natAbs ((497 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 497 ^ 2 + Int.natAbs ((497 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 69587 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (497 ^ 2 + Int.natAbs ((497 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 497 ^ 2 + Int.natAbs ((497 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 96641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (497 ^ 2 + Int.natAbs ((497 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 497 ^ 2 + Int.natAbs ((497 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 96253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_498 (h3 : 3 < 498) : ∃ p : ℕ, IsLeastPrimeSumSq 498 p ∧ p < 498 := by
  have _ := h3
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (498 ^ 2 + Int.natAbs ((498 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 498 ^ 2 + Int.natAbs ((498 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 247010 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (498 ^ 2 + Int.natAbs ((498 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 498 ^ 2 + Int.natAbs ((498 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 164343 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (498 ^ 2 + Int.natAbs ((498 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 498 ^ 2 + Int.natAbs ((498 : ℤ) - (5 : ℤ)) ^ 2 = 181 * 2713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (498 ^ 2 + Int.natAbs ((498 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 498 ^ 2 + Int.natAbs ((498 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 97817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (498 ^ 2 + Int.natAbs ((498 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 498 ^ 2 + Int.natAbs ((498 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 37321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_499 (h3 : 3 < 499) : ∃ p : ℕ, IsLeastPrimeSumSq 499 p ∧ p < 499 := by
  have _ := h3
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (499 ^ 2 + Int.natAbs ((499 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 499 ^ 2 + Int.natAbs ((499 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 248005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_500 (h3 : 3 < 500) : ∃ p : ℕ, IsLeastPrimeSumSq 500 p ∧ p < 500 := by
  have _ := h3
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (500 ^ 2 + Int.natAbs ((500 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 500 ^ 2 + Int.natAbs ((500 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 249002 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (500 ^ 2 + Int.natAbs ((500 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 500 ^ 2 + Int.natAbs ((500 : ℤ) - (3 : ℤ)) ^ 2 = 701 * 709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (500 ^ 2 + Int.natAbs ((500 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 500 ^ 2 + Int.natAbs ((500 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 99005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)

private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_351 h0
  · exact exists_352 h0
  · exact exists_353 h0
  · exact exists_354 h0
  · exact exists_355 h0
  · exact exists_356 h0
  · exact exists_357 h0
  · exact exists_358 h0
  · exact exists_359 h0
  · exact exists_360 h0
  · exact exists_361 h0
  · exact exists_362 h0
  · exact exists_363 h0
  · exact exists_364 h0
  · exact exists_365 h0
  · exact exists_366 h0
  · exact exists_367 h0
  · exact exists_368 h0
  · exact exists_369 h0
  · exact exists_370 h0
  · exact exists_371 h0
  · exact exists_372 h0
  · exact exists_373 h0
  · exact exists_374 h0
  · exact exists_375 h0
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_376 h0
  · exact exists_377 h0
  · exact exists_378 h0
  · exact exists_379 h0
  · exact exists_380 h0
  · exact exists_381 h0
  · exact exists_382 h0
  · exact exists_383 h0
  · exact exists_384 h0
  · exact exists_385 h0
  · exact exists_386 h0
  · exact exists_387 h0
  · exact exists_388 h0
  · exact exists_389 h0
  · exact exists_390 h0
  · exact exists_391 h0
  · exact exists_392 h0
  · exact exists_393 h0
  · exact exists_394 h0
  · exact exists_395 h0
  · exact exists_396 h0
  · exact exists_397 h0
  · exact exists_398 h0
  · exact exists_399 h0
  · exact exists_400 h0
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_401 h0
  · exact exists_402 h0
  · exact exists_403 h0
  · exact exists_404 h0
  · exact exists_405 h0
  · exact exists_406 h0
  · exact exists_407 h0
  · exact exists_408 h0
  · exact exists_409 h0
  · exact exists_410 h0
  · exact exists_411 h0
  · exact exists_412 h0
  · exact exists_413 h0
  · exact exists_414 h0
  · exact exists_415 h0
  · exact exists_416 h0
  · exact exists_417 h0
  · exact exists_418 h0
  · exact exists_419 h0
  · exact exists_420 h0
  · exact exists_421 h0
  · exact exists_422 h0
  · exact exists_423 h0
  · exact exists_424 h0
  · exact exists_425 h0
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_426 h0
  · exact exists_427 h0
  · exact exists_428 h0
  · exact exists_429 h0
  · exact exists_430 h0
  · exact exists_431 h0
  · exact exists_432 h0
  · exact exists_433 h0
  · exact exists_434 h0
  · exact exists_435 h0
  · exact exists_436 h0
  · exact exists_437 h0
  · exact exists_438 h0
  · exact exists_439 h0
  · exact exists_440 h0
  · exact exists_441 h0
  · exact exists_442 h0
  · exact exists_443 h0
  · exact exists_444 h0
  · exact exists_445 h0
  · exact exists_446 h0
  · exact exists_447 h0
  · exact exists_448 h0
  · exact exists_449 h0
  · exact exists_450 h0
private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_451 h0
  · exact exists_452 h0
  · exact exists_453 h0
  · exact exists_454 h0
  · exact exists_455 h0
  · exact exists_456 h0
  · exact exists_457 h0
  · exact exists_458 h0
  · exact exists_459 h0
  · exact exists_460 h0
  · exact exists_461 h0
  · exact exists_462 h0
  · exact exists_463 h0
  · exact exists_464 h0
  · exact exists_465 h0
  · exact exists_466 h0
  · exact exists_467 h0
  · exact exists_468 h0
  · exact exists_469 h0
  · exact exists_470 h0
  · exact exists_471 h0
  · exact exists_472 h0
  · exact exists_473 h0
  · exact exists_474 h0
  · exact exists_475 h0
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_476 h0
  · exact exists_477 h0
  · exact exists_478 h0
  · exact exists_479 h0
  · exact exists_480 h0
  · exact exists_481 h0
  · exact exists_482 h0
  · exact exists_483 h0
  · exact exists_484 h0
  · exact exists_485 h0
  · exact exists_486 h0
  · exact exists_487 h0
  · exact exists_488 h0
  · exact exists_489 h0
  · exact exists_490 h0
  · exact exists_491 h0
  · exact exists_492 h0
  · exact exists_493 h0
  · exact exists_494 h0
  · exact exists_495 h0
  · exact exists_496 h0
  · exact exists_497 h0
  · exact exists_498 h0
  · exact exists_499 h0
  · exact exists_500 h0

private theorem of_range (n : ℕ) (hlo : 351 ≤ n) (hN : n ≤ 500) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n hlo (Nat.lt_succ_iff.mp h376) h0
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401) h0
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426) h0
  rcases Nat.lt_or_ge n 451 with h451 | h451
  · exact block_426_450 n h426 (Nat.lt_succ_iff.mp h451) h0
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n h451 (Nat.lt_succ_iff.mp h476) h0
  exact block_476_500 n h476 hN h0

def H1 : Prop := ∀ n : ℕ, 350 < n → n ≤ 500 → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

def H2 : Prop := ∀ n : ℕ, 500 < n → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 351 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a281158_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 500
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a281158_R1_H2_R1_H2_R1

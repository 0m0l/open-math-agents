import OMAReductions.R_oeis_a094709_R1
import Mathlib

-- Credit: @wqty123

open OMA.R_oeis_a094709_R1 in
theorem OMA.solution : OMA.R_oeis_a094709_R1.H1 := by
  intro n hn1 hn3
  have hp1 : OMA.S_oeis_a094709.primorial 1 = 2 := by
    simp [OMA.S_oeis_a094709.primorial, Nat.nth_prime_zero_eq_two]
  have hp2 : OMA.S_oeis_a094709.primorial 2 = 6 := by
    rw [OMA.S_oeis_a094709.primorial]
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    simp [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  have hp3 : OMA.S_oeis_a094709.primorial 3 = 30 := by
    rw [OMA.S_oeis_a094709.primorial]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    simp [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  interval_cases n
  · use 0
    rw [hp1]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  · use 1
    rw [hp2]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  · use 1
    rw [hp3]
    exact ⟨by norm_num, by norm_num, by norm_num⟩

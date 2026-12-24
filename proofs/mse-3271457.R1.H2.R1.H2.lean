import OMAReductions.R_mse_3271457_R1_H2_R1

open OMA.S_mse_3271457

theorem OMA.solution : OMA.R_mse_3271457_R1_H2_R1.H2 := by
  intro n _ hn
  rcases hn with rfl | rfl
  · have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    have h1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
    have : alternatingPrimePowerSum 2 = 23 := by
      simp [alternatingPrimePowerSum, Finset.sum_range_succ, h0, h1]
    rw [this]
    show Nat.Prime 23; norm_num
  · have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    have h1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
    have h2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
    have h3 : Nat.nth Nat.Prime 3 = 7 := Nat.nth_prime_three_eq_seven
    have : alternatingPrimePowerSum 4 = 820441 := by
      simp [alternatingPrimePowerSum, Finset.sum_range_succ, h0, h1, h2, h3]
    rw [this]
    show Nat.Prime 820441; norm_num

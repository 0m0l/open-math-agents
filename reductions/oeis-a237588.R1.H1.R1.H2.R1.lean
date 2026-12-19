import OMAReductions.R_oeis_a237588_R1_H1_R1
import Mathlib

/-
  No odd square n = k^2 ≤ 99^2 that is not divisible by 3 is almost perfect:
  a(n) = sigma(n) - 2n + 1 is nonzero.  The leftover is the same claim
  for odd squares not divisible by 3 that exceed 9801.
-/

namespace OMA.R_oeis_a237588_R1_H1_R1_H2_R1

open ArithmeticFunction OMA.S_oeis_a237588

private theorem a_ne_zero_5 : OMA.S_oeis_a237588.a (5 * 5) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (5 * 5) = 31 := by
    rw [show 5 * 5 = (5 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (5 * 5) = -18 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_7 : OMA.S_oeis_a237588.a (7 * 7) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (7 * 7) = 57 := by
    rw [show 7 * 7 = (7 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (7 * 7) = -40 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_11 : OMA.S_oeis_a237588.a (11 * 11) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (11 * 11) = 133 := by
    rw [show 11 * 11 = (11 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (11 * 11) = -108 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_13 : OMA.S_oeis_a237588.a (13 * 13) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (13 * 13) = 183 := by
    rw [show 13 * 13 = (13 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (13 * 13) = -154 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_17 : OMA.S_oeis_a237588.a (17 * 17) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (17 * 17) = 307 := by
    rw [show 17 * 17 = (17 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (17 * 17) = -270 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_19 : OMA.S_oeis_a237588.a (19 * 19) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (19 * 19) = 381 := by
    rw [show 19 * 19 = (19 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (19 * 19) = -340 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_23 : OMA.S_oeis_a237588.a (23 * 23) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (23 * 23) = 553 := by
    rw [show 23 * 23 = (23 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (23 * 23) = -504 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_25 : OMA.S_oeis_a237588.a (25 * 25) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (25 * 25) = 781 := by
    rw [show 25 * 25 = (5 ^ 4) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (25 * 25) = -468 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_29 : OMA.S_oeis_a237588.a (29 * 29) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (29 * 29) = 871 := by
    rw [show 29 * 29 = (29 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (29 * 29) = -810 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_31 : OMA.S_oeis_a237588.a (31 * 31) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (31 * 31) = 993 := by
    rw [show 31 * 31 = (31 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 31)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (31 * 31) = -928 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_35 : OMA.S_oeis_a237588.a (35 * 35) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (35 * 35) = 1767 := by
    rw [show 35 * 35 = (5 ^ 2) * ((7 ^ 2)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 2) ((7 ^ 2)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (35 * 35) = -682 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_37 : OMA.S_oeis_a237588.a (37 * 37) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (37 * 37) = 1407 := by
    rw [show 37 * 37 = (37 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 37)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (37 * 37) = -1330 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_41 : OMA.S_oeis_a237588.a (41 * 41) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (41 * 41) = 1723 := by
    rw [show 41 * 41 = (41 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 41)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (41 * 41) = -1638 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_43 : OMA.S_oeis_a237588.a (43 * 43) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (43 * 43) = 1893 := by
    rw [show 43 * 43 = (43 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 43)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (43 * 43) = -1804 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_47 : OMA.S_oeis_a237588.a (47 * 47) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (47 * 47) = 2257 := by
    rw [show 47 * 47 = (47 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 47)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (47 * 47) = -2160 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_49 : OMA.S_oeis_a237588.a (49 * 49) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (49 * 49) = 2801 := by
    rw [show 49 * 49 = (7 ^ 4) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (49 * 49) = -2000 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_53 : OMA.S_oeis_a237588.a (53 * 53) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (53 * 53) = 2863 := by
    rw [show 53 * 53 = (53 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 53)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (53 * 53) = -2754 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_55 : OMA.S_oeis_a237588.a (55 * 55) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (55 * 55) = 4123 := by
    rw [show 55 * 55 = (5 ^ 2) * ((11 ^ 2)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 2) ((11 ^ 2)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (55 * 55) = -1926 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_59 : OMA.S_oeis_a237588.a (59 * 59) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (59 * 59) = 3541 := by
    rw [show 59 * 59 = (59 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 59)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (59 * 59) = -3420 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_61 : OMA.S_oeis_a237588.a (61 * 61) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (61 * 61) = 3783 := by
    rw [show 61 * 61 = (61 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (61 * 61) = -3658 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_65 : OMA.S_oeis_a237588.a (65 * 65) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (65 * 65) = 5673 := by
    rw [show 65 * 65 = (5 ^ 2) * ((13 ^ 2)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 2) ((13 ^ 2)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (65 * 65) = -2776 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_67 : OMA.S_oeis_a237588.a (67 * 67) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (67 * 67) = 4557 := by
    rw [show 67 * 67 = (67 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 67)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (67 * 67) = -4420 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_71 : OMA.S_oeis_a237588.a (71 * 71) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (71 * 71) = 5113 := by
    rw [show 71 * 71 = (71 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 71)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (71 * 71) = -4968 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_73 : OMA.S_oeis_a237588.a (73 * 73) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (73 * 73) = 5403 := by
    rw [show 73 * 73 = (73 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 73)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (73 * 73) = -5254 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_77 : OMA.S_oeis_a237588.a (77 * 77) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (77 * 77) = 7581 := by
    rw [show 77 * 77 = (7 ^ 2) * ((11 ^ 2)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 2) ((11 ^ 2)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (77 * 77) = -4276 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_79 : OMA.S_oeis_a237588.a (79 * 79) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (79 * 79) = 6321 := by
    rw [show 79 * 79 = (79 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 79)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (79 * 79) = -6160 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_83 : OMA.S_oeis_a237588.a (83 * 83) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (83 * 83) = 6973 := by
    rw [show 83 * 83 = (83 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 83)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (83 * 83) = -6804 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_85 : OMA.S_oeis_a237588.a (85 * 85) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (85 * 85) = 9517 := by
    rw [show 85 * 85 = (5 ^ 2) * ((17 ^ 2)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 2) ((17 ^ 2)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (85 * 85) = -4932 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_89 : OMA.S_oeis_a237588.a (89 * 89) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (89 * 89) = 8011 := by
    rw [show 89 * 89 = (89 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 89)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (89 * 89) = -7830 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_91 : OMA.S_oeis_a237588.a (91 * 91) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (91 * 91) = 10431 := by
    rw [show 91 * 91 = (7 ^ 2) * ((13 ^ 2)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 2) ((13 ^ 2)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (91 * 91) = -6130 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_95 : OMA.S_oeis_a237588.a (95 * 95) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (95 * 95) = 11811 := by
    rw [show 95 * 95 = (5 ^ 2) * ((19 ^ 2)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 2) ((19 ^ 2)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (95 * 95) = -6238 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega
private theorem a_ne_zero_97 : OMA.S_oeis_a237588.a (97 * 97) ≠ 0 := by
  have hs : ArithmeticFunction.sigma 1 (97 * 97) = 9507 := by
    rw [show 97 * 97 = (97 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97)]
    norm_num
  have ha : OMA.S_oeis_a237588.a (97 * 97) = -9310 := by
    unfold OMA.S_oeis_a237588.a
    rw [hs]
    norm_num
  omega

private theorem k_le_of_sq_le {k : ℕ} (h : k * k ≤ 99 * 99) : k ≤ 99 := by
  contrapose! h
  exact Nat.mul_self_lt_mul_self h

private theorem k_mod_6 {k : ℕ} (ho : Odd k) (h3 : ¬ 3 ∣ k) :
    k % 6 = 1 ∨ k % 6 = 5 := by
  have h2 : k % 2 = 1 := Nat.odd_iff.mp ho
  have h3' : k % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  omega

private theorem mem_ks {k : ℕ} (ho : Odd (k * k)) (hn : 1 < k * k) (h3 : ¬ 3 ∣ k * k)
    (hN : k * k ≤ 99 * 99) : k ∈ ({5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 61, 65, 67, 71, 73, 77, 79, 83, 85, 89, 91, 95, 97} : Finset ℕ) := by
  have hk : k ≤ 99 := k_le_of_sq_le hN
  have hodd : Odd k := (Nat.odd_mul.mp ho).1
  have hk3 : ¬ 3 ∣ k := by
    intro h
    exact h3 (Nat.dvd_mul_right_of_dvd h k)
  have hm := k_mod_6 hodd hk3
  rcases hm with hm | hm
  · have eq : k = 6 * (k / 6) + 1 := by
      have := Nat.div_add_mod k 6
      omega
    generalize hq : k / 6 = t
    have eqk : k = 6 * t + 1 := by omega
    have hge : 1 ≤ t := by
      cases t with
      | zero =>
        have hk1 : k = 1 := by simpa using eqk
        subst hk1
        exact (lt_irrefl _ hn).elim
      | succ t =>
        exact Nat.succ_le_succ (Nat.zero_le _)
    have hle : t ≤ 16 := by omega
    subst k
    interval_cases t <;> decide
  · have eq : k = 6 * (k / 6) + 5 := by
      have := Nat.div_add_mod k 6
      omega
    generalize hq : k / 6 = t
    have eqk : k = 6 * t + 5 := by omega
    have hle : t ≤ 15 := by omega
    subst k
    interval_cases t <;> decide

private theorem a_ne_zero_of_mem {k : ℕ} (h : k ∈ ({5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 61, 65, 67, 71, 73, 77, 79, 83, 85, 89, 91, 95, 97} : Finset ℕ)) :
    a (k * k) ≠ 0 := by
  fin_cases h
  · exact a_ne_zero_5
  · exact a_ne_zero_7
  · exact a_ne_zero_11
  · exact a_ne_zero_13
  · exact a_ne_zero_17
  · exact a_ne_zero_19
  · exact a_ne_zero_23
  · exact a_ne_zero_25
  · exact a_ne_zero_29
  · exact a_ne_zero_31
  · exact a_ne_zero_35
  · exact a_ne_zero_37
  · exact a_ne_zero_41
  · exact a_ne_zero_43
  · exact a_ne_zero_47
  · exact a_ne_zero_49
  · exact a_ne_zero_53
  · exact a_ne_zero_55
  · exact a_ne_zero_59
  · exact a_ne_zero_61
  · exact a_ne_zero_65
  · exact a_ne_zero_67
  · exact a_ne_zero_71
  · exact a_ne_zero_73
  · exact a_ne_zero_77
  · exact a_ne_zero_79
  · exact a_ne_zero_83
  · exact a_ne_zero_85
  · exact a_ne_zero_89
  · exact a_ne_zero_91
  · exact a_ne_zero_95
  · exact a_ne_zero_97

/-- Odd squares not divisible by 3 and at most 9801 are not almost perfect. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → IsSquare n → ¬ 3 ∣ n → n ≤ 99 * 99 → a n ≠ 0

/-- Odd squares not divisible by 3 and larger than 9801 are not almost perfect. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → IsSquare n → ¬ 3 ∣ n → 99 * 99 < n → a n ≠ 0

theorem H1_holds : H1 := by
  intro n ho hn hsq h3 hN
  obtain ⟨k, hk⟩ := hsq
  rw [hk] at ho hn h3 hN ⊢
  exact a_ne_zero_of_mem (mem_ks ho hn h3 hN)

theorem main : H1 → H2 → OMA.R_oeis_a237588_R1_H1_R1.H2 := by
  intro h1 h2 n ho hn hsq h3
  rcases le_or_gt n (99 * 99) with hN | hN
  · exact h1 n ho hn hsq h3 hN
  · exact h2 n ho hn hsq h3 hN

end OMA.R_oeis_a237588_R1_H1_R1_H2_R1

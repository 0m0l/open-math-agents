import OMAReductions.R_oeis_a259915_R1

/-!
The witnesses from the A259915 table are checked independently, using
prime-power formulas and coprime multiplicativity on both arithmetic
functions. This covers a bounded part of the open tail.
Source: https://oeis.org/A259915/b259915.txt
-/

namespace OMA.R_oeis_a259915_R1_H2_R1

open ArithmeticFunction

private abbrev GoalAt (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ IsSquare (Nat.totient k) ∧ IsSquare (sigma 1 (k * n))

set_option maxHeartbeats 12000000 in
private theorem bounded (n : ℕ) (hn : 140 < n) (hb : n ≤ 192) : GoalAt n := by
    interval_cases n
    · refine ⟨2, by decide, ⟨1, ?_⟩, ⟨24, ?_⟩⟩
      ·
        rw [show 2 = (2 ^ 1 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 282 = _
        rw [show 282 = ((2 ^ 1 : ℕ) * ((3 ^ 1 : ℕ) * (47 ^ 1 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 1 : ℕ) ((3 ^ 1 : ℕ) * (47 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) (47 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 47 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨5, by decide, ⟨2, ?_⟩, ⟨36, ?_⟩⟩
      ·
        rw [show 5 = (5 ^ 1 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 710 = _
        rw [show 710 = ((2 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * (71 ^ 1 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * (71 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) (71 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 71 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨60, by decide, ⟨4, ?_⟩, ⟨168, ?_⟩⟩
      ·
        rw [show 60 = ((2 ^ 2 : ℕ) * ((3 ^ 1 : ℕ) * (5 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 2 : ℕ) ((3 ^ 1 : ℕ) * (5 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 1 : ℕ) (5 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 2 (by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 8580 = _
        rw [show 8580 = ((2 ^ 2 : ℕ) * ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((11 ^ 1 : ℕ) * (13 ^ 1 : ℕ))))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 2 : ℕ) ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((11 ^ 1 : ℕ) * (13 ^ 1 : ℕ)))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * ((11 ^ 1 : ℕ) * (13 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) ((11 ^ 1 : ℕ) * (13 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (11 ^ 1 : ℕ) (13 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 11 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 13 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨10178, by decide, ⟨66, ?_⟩, ⟨2184, ?_⟩⟩
      ·
        rw [show 10178 = ((2 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * (727 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 1 : ℕ) ((7 ^ 1 : ℕ) * (727 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (7 ^ 1 : ℕ) (727 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 7 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 727 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 1465632 = _
        rw [show 1465632 = ((2 ^ 5 : ℕ) * ((3 ^ 2 : ℕ) * ((7 ^ 1 : ℕ) * (727 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 5 : ℕ) ((3 ^ 2 : ℕ) * ((7 ^ 1 : ℕ) * (727 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 2 : ℕ) ((7 ^ 1 : ℕ) * (727 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (7 ^ 1 : ℕ) (727 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 5 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 7 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 727 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨57, by decide, ⟨6, ?_⟩, ⟨120, ?_⟩⟩
      ·
        rw [show 57 = ((3 ^ 1 : ℕ) * (19 ^ 1 : ℕ)) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 1 : ℕ) (19 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 19 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 8265 = _
        rw [show 8265 = ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((19 ^ 1 : ℕ) * (29 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * ((19 ^ 1 : ℕ) * (29 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) ((19 ^ 1 : ℕ) * (29 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (19 ^ 1 : ℕ) (29 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 19 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 29 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨1041233, by decide, ⟨968, ?_⟩, ⟨15984, ?_⟩⟩
      ·
        rw [show 1041233 = ((17 ^ 1 : ℕ) * ((23 ^ 1 : ℕ) * (2663 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (17 ^ 1 : ℕ) ((23 ^ 1 : ℕ) * (2663 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (23 ^ 1 : ℕ) (2663 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 17 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 23 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 2663 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 152020018 = _
        rw [show 152020018 = ((2 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * ((23 ^ 1 : ℕ) * ((73 ^ 1 : ℕ) * (2663 ^ 1 : ℕ))))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 1 : ℕ) ((17 ^ 1 : ℕ) * ((23 ^ 1 : ℕ) * ((73 ^ 1 : ℕ) * (2663 ^ 1 : ℕ)))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (17 ^ 1 : ℕ) ((23 ^ 1 : ℕ) * ((73 ^ 1 : ℕ) * (2663 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (23 ^ 1 : ℕ) ((73 ^ 1 : ℕ) * (2663 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (73 ^ 1 : ℕ) (2663 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 23 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 73 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 2663 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨185, by decide, ⟨12, ?_⟩, ⟨228, ?_⟩⟩
      ·
        rw [show 185 = ((5 ^ 1 : ℕ) * (37 ^ 1 : ℕ)) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (5 ^ 1 : ℕ) (37 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 37 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 27195 = _
        rw [show 27195 = ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((7 ^ 2 : ℕ) * (37 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * ((7 ^ 2 : ℕ) * (37 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) ((7 ^ 2 : ℕ) * (37 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (7 ^ 2 : ℕ) (37 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 7 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 37 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨31113, by decide, ⟨144, ?_⟩, ⟨3458, ?_⟩⟩
      ·
        rw [show 31113 = ((3 ^ 2 : ℕ) * (3457 ^ 1 : ℕ)) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 2 : ℕ) (3457 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 2 (by decide)]
        rw [@Nat.totient_prime_pow 3457 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 4604724 = _
        rw [show 4604724 = ((2 ^ 2 : ℕ) * ((3 ^ 2 : ℕ) * ((37 ^ 1 : ℕ) * (3457 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 2 : ℕ) ((3 ^ 2 : ℕ) * ((37 ^ 1 : ℕ) * (3457 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 2 : ℕ) ((37 ^ 1 : ℕ) * (3457 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (37 ^ 1 : ℕ) (3457 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 37 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3457 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨5, by decide, ⟨2, ?_⟩, ⟨30, ?_⟩⟩
      ·
        rw [show 5 = (5 ^ 1 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 745 = _
        rw [show 745 = ((5 ^ 1 : ℕ) * (149 ^ 1 : ℕ)) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) (149 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 149 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨8, by decide, ⟨2, ?_⟩, ⟨62, ?_⟩⟩
      ·
        rw [show 8 = (2 ^ 3 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 3 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 1200 = _
        rw [show 1200 = ((2 ^ 4 : ℕ) * ((3 ^ 1 : ℕ) * (5 ^ 2 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 4 : ℕ) ((3 ^ 1 : ℕ) * (5 ^ 2 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) (5 ^ 2 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 4 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 2 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨37, by decide, ⟨6, ?_⟩, ⟨76, ?_⟩⟩
      ·
        rw [show 37 = (37 ^ 1 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 37 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 5587 = _
        rw [show 5587 = ((37 ^ 1 : ℕ) * (151 ^ 1 : ℕ)) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (37 ^ 1 : ℕ) (151 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 37 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 151 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨85, by decide, ⟨8, ?_⟩, ⟨180, ?_⟩⟩
      ·
        rw [show 85 = ((5 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (5 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 17 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 12920 = _
        rw [show 12920 = ((2 ^ 3 : ℕ) * ((5 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * (19 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 3 : ℕ) ((5 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * (19 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) ((17 ^ 1 : ℕ) * (19 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (17 ^ 1 : ℕ) (19 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 19 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨57, by decide, ⟨6, ?_⟩, ⟨120, ?_⟩⟩
      ·
        rw [show 57 = ((3 ^ 1 : ℕ) * (19 ^ 1 : ℕ)) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 1 : ℕ) (19 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 19 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 8721 = _
        rw [show 8721 = ((3 ^ 3 : ℕ) * ((17 ^ 1 : ℕ) * (19 ^ 1 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 3 : ℕ) ((17 ^ 1 : ℕ) * (19 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (17 ^ 1 : ℕ) (19 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 3 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 19 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨17, by decide, ⟨4, ?_⟩, ⟨72, ?_⟩⟩
      ·
        rw [show 17 = (17 ^ 1 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 17 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 2618 = _
        rw [show 2618 = ((2 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * ((11 ^ 1 : ℕ) * (17 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 1 : ℕ) ((7 ^ 1 : ℕ) * ((11 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (7 ^ 1 : ℕ) ((11 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (11 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 7 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 11 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨2, by decide, ⟨1, ?_⟩, ⟨24, ?_⟩⟩
      ·
        rw [show 2 = (2 ^ 1 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 310 = _
        rw [show 310 = ((2 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * (31 ^ 1 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * (31 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) (31 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 31 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨17, by decide, ⟨4, ?_⟩, ⟨84, ?_⟩⟩
      ·
        rw [show 17 = (17 ^ 1 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 17 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 2652 = _
        rw [show 2652 = ((2 ^ 2 : ℕ) * ((3 ^ 1 : ℕ) * ((13 ^ 1 : ℕ) * (17 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 2 : ℕ) ((3 ^ 1 : ℕ) * ((13 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((13 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (13 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 13 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨448010, by decide, ⟨420, ?_⟩, ⟨11376, ?_⟩⟩
      ·
        rw [show 448010 = ((2 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((71 ^ 1 : ℕ) * (631 ^ 1 : ℕ)))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * ((71 ^ 1 : ℕ) * (631 ^ 1 : ℕ))) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (5 ^ 1 : ℕ) ((71 ^ 1 : ℕ) * (631 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (71 ^ 1 : ℕ) (631 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 71 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 631 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 70337570 = _
        rw [show 70337570 = ((2 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((71 ^ 1 : ℕ) * ((157 ^ 1 : ℕ) * (631 ^ 1 : ℕ))))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * ((71 ^ 1 : ℕ) * ((157 ^ 1 : ℕ) * (631 ^ 1 : ℕ)))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) ((71 ^ 1 : ℕ) * ((157 ^ 1 : ℕ) * (631 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (71 ^ 1 : ℕ) ((157 ^ 1 : ℕ) * (631 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (157 ^ 1 : ℕ) (631 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 71 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 157 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 631 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨1020, by decide, ⟨16, ?_⟩, ⟨720, ?_⟩⟩
      ·
        rw [show 1020 = ((2 ^ 2 : ℕ) * ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * (17 ^ 1 : ℕ)))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 2 : ℕ) ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (5 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 2 (by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 17 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 161160 = _
        rw [show 161160 = ((2 ^ 3 : ℕ) * ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * (79 ^ 1 : ℕ))))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 3 : ℕ) ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * (79 ^ 1 : ℕ)))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * (79 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) ((17 ^ 1 : ℕ) * (79 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (17 ^ 1 : ℕ) (79 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 79 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨5, by decide, ⟨2, ?_⟩, ⟨36, ?_⟩⟩
      ·
        rw [show 5 = (5 ^ 1 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 795 = _
        rw [show 795 = ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * (53 ^ 1 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * (53 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) (53 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 53 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨26691, by decide, ⟨120, ?_⟩, ⟨4032, ?_⟩⟩
      ·
        rw [show 26691 = ((3 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * ((31 ^ 1 : ℕ) * (41 ^ 1 : ℕ)))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 1 : ℕ) ((7 ^ 1 : ℕ) * ((31 ^ 1 : ℕ) * (41 ^ 1 : ℕ))) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (7 ^ 1 : ℕ) ((31 ^ 1 : ℕ) * (41 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (31 ^ 1 : ℕ) (41 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 7 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 31 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 41 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 4270560 = _
        rw [show 4270560 = ((2 ^ 5 : ℕ) * ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * ((31 ^ 1 : ℕ) * (41 ^ 1 : ℕ)))))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 5 : ℕ) ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * ((31 ^ 1 : ℕ) * (41 ^ 1 : ℕ))))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * ((31 ^ 1 : ℕ) * (41 ^ 1 : ℕ)))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) ((7 ^ 1 : ℕ) * ((31 ^ 1 : ℕ) * (41 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (7 ^ 1 : ℕ) ((31 ^ 1 : ℕ) * (41 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (31 ^ 1 : ℕ) (41 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 5 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 7 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 31 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 41 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨2, by decide, ⟨1, ?_⟩, ⟨24, ?_⟩⟩
      ·
        rw [show 2 = (2 ^ 1 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 322 = _
        rw [show 322 = ((2 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * (23 ^ 1 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 1 : ℕ) ((7 ^ 1 : ℕ) * (23 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (7 ^ 1 : ℕ) (23 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 7 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 23 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨85, by decide, ⟨8, ?_⟩, ⟨198, ?_⟩⟩
      ·
        rw [show 85 = ((5 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (5 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 17 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 13770 = _
        rw [show 13770 = ((2 ^ 1 : ℕ) * ((3 ^ 4 : ℕ) * ((5 ^ 1 : ℕ) * (17 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 1 : ℕ) ((3 ^ 4 : ℕ) * ((5 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 4 : ℕ) ((5 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 4 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨5401, by decide, ⟨70, ?_⟩, ⟨984, ?_⟩⟩
      ·
        rw [show 5401 = ((11 ^ 1 : ℕ) * (491 ^ 1 : ℕ)) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (11 ^ 1 : ℕ) (491 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 11 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 491 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 880363 = _
        rw [show 880363 = ((11 ^ 1 : ℕ) * ((163 ^ 1 : ℕ) * (491 ^ 1 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (11 ^ 1 : ℕ) ((163 ^ 1 : ℕ) * (491 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (163 ^ 1 : ℕ) (491 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 11 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 163 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 491 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨5, by decide, ⟨2, ?_⟩, ⟨42, ?_⟩⟩
      ·
        rw [show 5 = (5 ^ 1 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 820 = _
        rw [show 820 = ((2 ^ 2 : ℕ) * ((5 ^ 1 : ℕ) * (41 ^ 1 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 2 : ℕ) ((5 ^ 1 : ℕ) * (41 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) (41 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 41 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨17, by decide, ⟨4, ?_⟩, ⟨72, ?_⟩⟩
      ·
        rw [show 17 = (17 ^ 1 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 17 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 2805 = _
        rw [show 2805 = ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((11 ^ 1 : ℕ) * (17 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * ((11 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) ((11 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (11 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 11 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨170, by decide, ⟨8, ?_⟩, ⟨252, ?_⟩⟩
      ·
        rw [show 170 = ((2 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (5 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 17 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 28220 = _
        rw [show 28220 = ((2 ^ 2 : ℕ) * ((5 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * (83 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 2 : ℕ) ((5 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * (83 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) ((17 ^ 1 : ℕ) * (83 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (17 ^ 1 : ℕ) (83 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 83 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨60, by decide, ⟨4, ?_⟩, ⟨168, ?_⟩⟩
      ·
        rw [show 60 = ((2 ^ 2 : ℕ) * ((3 ^ 1 : ℕ) * (5 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 2 : ℕ) ((3 ^ 1 : ℕ) * (5 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 1 : ℕ) (5 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 2 (by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 10020 = _
        rw [show 10020 = ((2 ^ 2 : ℕ) * ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * (167 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 2 : ℕ) ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * (167 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * (167 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) (167 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 167 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨2331, by decide, ⟨36, ?_⟩, ⟨1140, ?_⟩⟩
      ·
        rw [show 2331 = ((3 ^ 2 : ℕ) * ((7 ^ 1 : ℕ) * (37 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 2 : ℕ) ((7 ^ 1 : ℕ) * (37 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (7 ^ 1 : ℕ) (37 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 2 (by decide)]
        rw [@Nat.totient_prime_pow 7 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 37 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 391608 = _
        rw [show 391608 = ((2 ^ 3 : ℕ) * ((3 ^ 3 : ℕ) * ((7 ^ 2 : ℕ) * (37 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 3 : ℕ) ((3 ^ 3 : ℕ) * ((7 ^ 2 : ℕ) * (37 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 3 : ℕ) ((7 ^ 2 : ℕ) * (37 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (7 ^ 2 : ℕ) (37 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 7 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 37 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨6818, by decide, ⟨54, ?_⟩, ⟨1464, ?_⟩⟩
      ·
        rw [show 6818 = ((2 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * (487 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 1 : ℕ) ((7 ^ 1 : ℕ) * (487 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (7 ^ 1 : ℕ) (487 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 7 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 487 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 1152242 = _
        rw [show 1152242 = ((2 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * ((13 ^ 2 : ℕ) * (487 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 1 : ℕ) ((7 ^ 1 : ℕ) * ((13 ^ 2 : ℕ) * (487 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (7 ^ 1 : ℕ) ((13 ^ 2 : ℕ) * (487 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (13 ^ 2 : ℕ) (487 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 7 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 13 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 487 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨1, by decide, ⟨1, ?_⟩, ⟨18, ?_⟩⟩
      ·
        rw [show 1 = (1 : ℕ) by norm_num]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 170 = _
        rw [show 170 = ((2 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨1000, by decide, ⟨20, ?_⟩, ⟨780, ?_⟩⟩
      ·
        rw [show 1000 = ((2 ^ 3 : ℕ) * (5 ^ 3 : ℕ)) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 3 : ℕ) (5 ^ 3 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 3 (by decide)]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 3 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 171000 = _
        rw [show 171000 = ((2 ^ 3 : ℕ) * ((3 ^ 2 : ℕ) * ((5 ^ 3 : ℕ) * (19 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 3 : ℕ) ((3 ^ 2 : ℕ) * ((5 ^ 3 : ℕ) * (19 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 2 : ℕ) ((5 ^ 3 : ℕ) * (19 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 3 : ℕ) (19 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 19 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨74338, by decide, ⟨180, ?_⟩, ⟨5280, ?_⟩⟩
      ·
        rw [show 74338 = ((2 ^ 1 : ℕ) * ((11 ^ 1 : ℕ) * ((31 ^ 1 : ℕ) * (109 ^ 1 : ℕ)))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 1 : ℕ) ((11 ^ 1 : ℕ) * ((31 ^ 1 : ℕ) * (109 ^ 1 : ℕ))) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (11 ^ 1 : ℕ) ((31 ^ 1 : ℕ) * (109 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (31 ^ 1 : ℕ) (109 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 11 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 31 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 109 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 12786136 = _
        rw [show 12786136 = ((2 ^ 3 : ℕ) * ((11 ^ 1 : ℕ) * ((31 ^ 1 : ℕ) * ((43 ^ 1 : ℕ) * (109 ^ 1 : ℕ))))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 3 : ℕ) ((11 ^ 1 : ℕ) * ((31 ^ 1 : ℕ) * ((43 ^ 1 : ℕ) * (109 ^ 1 : ℕ)))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (11 ^ 1 : ℕ) ((31 ^ 1 : ℕ) * ((43 ^ 1 : ℕ) * (109 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (31 ^ 1 : ℕ) ((43 ^ 1 : ℕ) * (109 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (43 ^ 1 : ℕ) (109 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 11 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 31 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 43 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 109 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨33251, by decide, ⟨180, ?_⟩, ⟨2436, ?_⟩⟩
      ·
        rw [show 33251 = ((41 ^ 1 : ℕ) * (811 ^ 1 : ℕ)) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (41 ^ 1 : ℕ) (811 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 41 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 811 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 5752423 = _
        rw [show 5752423 = ((41 ^ 1 : ℕ) * ((173 ^ 1 : ℕ) * (811 ^ 1 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (41 ^ 1 : ℕ) ((173 ^ 1 : ℕ) * (811 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (173 ^ 1 : ℕ) (811 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 41 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 173 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 811 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨1071, by decide, ⟨24, ?_⟩, ⟨720, ?_⟩⟩
      ·
        rw [show 1071 = ((3 ^ 2 : ℕ) * ((7 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 2 : ℕ) ((7 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (7 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 2 (by decide)]
        rw [@Nat.totient_prime_pow 7 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 17 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 186354 = _
        rw [show 186354 = ((2 ^ 1 : ℕ) * ((3 ^ 3 : ℕ) * ((7 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * (29 ^ 1 : ℕ))))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 1 : ℕ) ((3 ^ 3 : ℕ) * ((7 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * (29 ^ 1 : ℕ)))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 3 : ℕ) ((7 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * (29 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (7 ^ 1 : ℕ) ((17 ^ 1 : ℕ) * (29 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (17 ^ 1 : ℕ) (29 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 7 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 29 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨816, by decide, ⟨16, ?_⟩, ⟨744, ?_⟩⟩
      ·
        rw [show 816 = ((2 ^ 4 : ℕ) * ((3 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 4 : ℕ) ((3 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 4 (by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 17 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 142800 = _
        rw [show 142800 = ((2 ^ 4 : ℕ) * ((3 ^ 1 : ℕ) * ((5 ^ 2 : ℕ) * ((7 ^ 1 : ℕ) * (17 ^ 1 : ℕ))))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 4 : ℕ) ((3 ^ 1 : ℕ) * ((5 ^ 2 : ℕ) * ((7 ^ 1 : ℕ) * (17 ^ 1 : ℕ)))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((5 ^ 2 : ℕ) * ((7 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 2 : ℕ) ((7 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (7 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 4 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 7 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨46410, by decide, ⟨96, ?_⟩, ⟨6048, ?_⟩⟩
      ·
        rw [show 46410 = ((2 ^ 1 : ℕ) * ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * ((13 ^ 1 : ℕ) * (17 ^ 1 : ℕ)))))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 1 : ℕ) ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * ((13 ^ 1 : ℕ) * (17 ^ 1 : ℕ))))) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * ((13 ^ 1 : ℕ) * (17 ^ 1 : ℕ)))) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (5 ^ 1 : ℕ) ((7 ^ 1 : ℕ) * ((13 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (7 ^ 1 : ℕ) ((13 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (13 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 7 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 13 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 17 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 8168160 = _
        rw [show 8168160 = ((2 ^ 5 : ℕ) * ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * ((11 ^ 1 : ℕ) * ((13 ^ 1 : ℕ) * (17 ^ 1 : ℕ))))))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 5 : ℕ) ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * ((11 ^ 1 : ℕ) * ((13 ^ 1 : ℕ) * (17 ^ 1 : ℕ)))))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * ((11 ^ 1 : ℕ) * ((13 ^ 1 : ℕ) * (17 ^ 1 : ℕ))))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) ((7 ^ 1 : ℕ) * ((11 ^ 1 : ℕ) * ((13 ^ 1 : ℕ) * (17 ^ 1 : ℕ)))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (7 ^ 1 : ℕ) ((11 ^ 1 : ℕ) * ((13 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (11 ^ 1 : ℕ) ((13 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (13 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 5 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 7 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 11 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 13 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨8, by decide, ⟨2, ?_⟩, ⟨60, ?_⟩⟩
      ·
        rw [show 8 = (2 ^ 3 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 3 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 1416 = _
        rw [show 1416 = ((2 ^ 3 : ℕ) * ((3 ^ 1 : ℕ) * (59 ^ 1 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 3 : ℕ) ((3 ^ 1 : ℕ) * (59 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) (59 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 59 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨60, by decide, ⟨4, ?_⟩, ⟨180, ?_⟩⟩
      ·
        rw [show 60 = ((2 ^ 2 : ℕ) * ((3 ^ 1 : ℕ) * (5 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 2 : ℕ) ((3 ^ 1 : ℕ) * (5 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 1 : ℕ) (5 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 2 (by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 10680 = _
        rw [show 10680 = ((2 ^ 3 : ℕ) * ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * (89 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 3 : ℕ) ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * (89 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * (89 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) (89 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 89 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨57, by decide, ⟨6, ?_⟩, ⟨120, ?_⟩⟩
      ·
        rw [show 57 = ((3 ^ 1 : ℕ) * (19 ^ 1 : ℕ)) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 1 : ℕ) (19 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 19 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 10203 = _
        rw [show 10203 = ((3 ^ 1 : ℕ) * ((19 ^ 1 : ℕ) * (179 ^ 1 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((19 ^ 1 : ℕ) * (179 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (19 ^ 1 : ℕ) (179 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 19 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 179 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨7425, by decide, ⟨60, ?_⟩, ⟨2184, ?_⟩⟩
      ·
        rw [show 7425 = ((3 ^ 3 : ℕ) * ((5 ^ 2 : ℕ) * (11 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 3 : ℕ) ((5 ^ 2 : ℕ) * (11 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (5 ^ 2 : ℕ) (11 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 3 (by decide)]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 2 (by decide)]
        rw [@Nat.totient_prime_pow 11 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 1336500 = _
        rw [show 1336500 = ((2 ^ 2 : ℕ) * ((3 ^ 5 : ℕ) * ((5 ^ 3 : ℕ) * (11 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 2 : ℕ) ((3 ^ 5 : ℕ) * ((5 ^ 3 : ℕ) * (11 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 5 : ℕ) ((5 ^ 3 : ℕ) * (11 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 3 : ℕ) (11 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 5 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 11 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨2016, by decide, ⟨24, ?_⟩, ⟨1092, ?_⟩⟩
      ·
        rw [show 2016 = ((2 ^ 5 : ℕ) * ((3 ^ 2 : ℕ) * (7 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 5 : ℕ) ((3 ^ 2 : ℕ) * (7 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 2 : ℕ) (7 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 5 (by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 2 (by decide)]
        rw [@Nat.totient_prime_pow 7 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 364896 = _
        rw [show 364896 = ((2 ^ 5 : ℕ) * ((3 ^ 2 : ℕ) * ((7 ^ 1 : ℕ) * (181 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 5 : ℕ) ((3 ^ 2 : ℕ) * ((7 ^ 1 : ℕ) * (181 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 2 : ℕ) ((7 ^ 1 : ℕ) * (181 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (7 ^ 1 : ℕ) (181 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 5 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 7 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 181 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨2, by decide, ⟨1, ?_⟩, ⟨28, ?_⟩⟩
      ·
        rw [show 2 = (2 ^ 1 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 364 = _
        rw [show 364 = ((2 ^ 2 : ℕ) * ((7 ^ 1 : ℕ) * (13 ^ 1 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 2 : ℕ) ((7 ^ 1 : ℕ) * (13 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (7 ^ 1 : ℕ) (13 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 2 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 7 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 13 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨7344, by decide, ⟨48, ?_⟩, ⟨2046, ?_⟩⟩
      ·
        rw [show 7344 = ((2 ^ 4 : ℕ) * ((3 ^ 3 : ℕ) * (17 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 4 : ℕ) ((3 ^ 3 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 3 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 4 (by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 3 (by decide)]
        rw [@Nat.totient_prime_pow 17 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 1343952 = _
        rw [show 1343952 = ((2 ^ 4 : ℕ) * ((3 ^ 4 : ℕ) * ((17 ^ 1 : ℕ) * (61 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 4 : ℕ) ((3 ^ 4 : ℕ) * ((17 ^ 1 : ℕ) * (61 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 4 : ℕ) ((17 ^ 1 : ℕ) * (61 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (17 ^ 1 : ℕ) (61 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 4 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 4 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 61 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨969, by decide, ⟨24, ?_⟩, ⟨720, ?_⟩⟩
      ·
        rw [show 969 = ((3 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * (19 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 1 : ℕ) ((17 ^ 1 : ℕ) * (19 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (17 ^ 1 : ℕ) (19 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 17 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 19 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 178296 = _
        rw [show 178296 = ((2 ^ 3 : ℕ) * ((3 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * ((19 ^ 1 : ℕ) * (23 ^ 1 : ℕ))))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 3 : ℕ) ((3 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * ((19 ^ 1 : ℕ) * (23 ^ 1 : ℕ)))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((17 ^ 1 : ℕ) * ((19 ^ 1 : ℕ) * (23 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (17 ^ 1 : ℕ) ((19 ^ 1 : ℕ) * (23 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (19 ^ 1 : ℕ) (23 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 19 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 23 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨2114, by decide, ⟨30, ?_⟩, ⟨912, ?_⟩⟩
      ·
        rw [show 2114 = ((2 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * (151 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 1 : ℕ) ((7 ^ 1 : ℕ) * (151 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (7 ^ 1 : ℕ) (151 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 7 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 151 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 391090 = _
        rw [show 391090 = ((2 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * ((37 ^ 1 : ℕ) * (151 ^ 1 : ℕ))))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * ((37 ^ 1 : ℕ) * (151 ^ 1 : ℕ)))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) ((7 ^ 1 : ℕ) * ((37 ^ 1 : ℕ) * (151 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (7 ^ 1 : ℕ) ((37 ^ 1 : ℕ) * (151 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (37 ^ 1 : ℕ) (151 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 7 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 37 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 151 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨5, by decide, ⟨2, ?_⟩, ⟨48, ?_⟩⟩
      ·
        rw [show 5 = (5 ^ 1 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 930 = _
        rw [show 930 = ((2 ^ 1 : ℕ) * ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * (31 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 1 : ℕ) ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * (31 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * (31 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) (31 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 31 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨5, by decide, ⟨2, ?_⟩, ⟨36, ?_⟩⟩
      ·
        rw [show 5 = (5 ^ 1 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 935 = _
        rw [show 935 = ((5 ^ 1 : ℕ) * ((11 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) ((11 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (11 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 11 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨114, by decide, ⟨6, ?_⟩, ⟨240, ?_⟩⟩
      ·
        rw [show 114 = ((2 ^ 1 : ℕ) * ((3 ^ 1 : ℕ) * (19 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 1 : ℕ) ((3 ^ 1 : ℕ) * (19 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 1 : ℕ) (19 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 19 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 21432 = _
        rw [show 21432 = ((2 ^ 3 : ℕ) * ((3 ^ 1 : ℕ) * ((19 ^ 1 : ℕ) * (47 ^ 1 : ℕ)))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 3 : ℕ) ((3 ^ 1 : ℕ) * ((19 ^ 1 : ℕ) * (47 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((19 ^ 1 : ℕ) * (47 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (19 ^ 1 : ℕ) (47 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 19 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 47 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨680, by decide, ⟨16, ?_⟩, ⟨720, ?_⟩⟩
      ·
        rw [show 680 = ((2 ^ 3 : ℕ) * ((5 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 3 : ℕ) ((5 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (5 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 3 (by decide)]
        rw [@Nat.totient_prime_pow 5 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 17 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 128520 = _
        rw [show 128520 = ((2 ^ 3 : ℕ) * ((3 ^ 3 : ℕ) * ((5 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * (17 ^ 1 : ℕ))))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 3 : ℕ) ((3 ^ 3 : ℕ) * ((5 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * (17 ^ 1 : ℕ)))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 3 : ℕ) ((5 ^ 1 : ℕ) * ((7 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) ((7 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (7 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 7 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨204, by decide, ⟨8, ?_⟩, ⟨360, ?_⟩⟩
      ·
        rw [show 204 = ((2 ^ 2 : ℕ) * ((3 ^ 1 : ℕ) * (17 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 2 : ℕ) ((3 ^ 1 : ℕ) * (17 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 1 : ℕ) (17 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 2 (by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 1 (by decide)]
        rw [@Nat.totient_prime_pow 17 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 38760 = _
        rw [show 38760 = ((2 ^ 3 : ℕ) * ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * (19 ^ 1 : ℕ))))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 3 : ℕ) ((3 ^ 1 : ℕ) * ((5 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * (19 ^ 1 : ℕ)))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 1 : ℕ) ((5 ^ 1 : ℕ) * ((17 ^ 1 : ℕ) * (19 ^ 1 : ℕ))) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (5 ^ 1 : ℕ) ((17 ^ 1 : ℕ) * (19 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (17 ^ 1 : ℕ) (19 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 5 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 17 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 19 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨2, by decide, ⟨1, ?_⟩, ⟨24, ?_⟩⟩
      ·
        rw [show 2 = (2 ^ 1 : ℕ) by norm_num]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 382 = _
        rw [show 382 = ((2 ^ 1 : ℕ) * (191 ^ 1 : ℕ)) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 1 : ℕ) (191 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 1 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 191 1 (by norm_num)]; norm_num [Finset.sum_range_succ]
    · refine ⟨209376, by decide, ⟨264, ?_⟩, ⟨10920, ?_⟩⟩
      ·
        rw [show 209376 = ((2 ^ 5 : ℕ) * ((3 ^ 2 : ℕ) * (727 ^ 1 : ℕ))) by norm_num]
        rw [Nat.totient_mul (show Nat.Coprime (2 ^ 5 : ℕ) ((3 ^ 2 : ℕ) * (727 ^ 1 : ℕ)) by decide)]
        rw [Nat.totient_mul (show Nat.Coprime (3 ^ 2 : ℕ) (727 ^ 1 : ℕ) by decide)]
        rw [@Nat.totient_prime_pow 2 (by norm_num) 5 (by decide)]
        rw [@Nat.totient_prime_pow 3 (by norm_num) 2 (by decide)]
        rw [@Nat.totient_prime_pow 727 (by norm_num) 1 (by decide)]; norm_num [Finset.sum_range_succ]
      ·
        change sigma 1 40200192 = _
        rw [show 40200192 = ((2 ^ 11 : ℕ) * ((3 ^ 3 : ℕ) * (727 ^ 1 : ℕ))) by norm_num]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (2 ^ 11 : ℕ) ((3 ^ 3 : ℕ) * (727 ^ 1 : ℕ)) by decide)]
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (show Nat.Coprime (3 ^ 3 : ℕ) (727 ^ 1 : ℕ) by decide)]
        rw [@sigma_apply_prime_pow 1 2 11 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 3 3 (by norm_num)]
        rw [@sigma_apply_prime_pow 1 727 1 (by norm_num)]; norm_num [Finset.sum_range_succ]

def H1 : Prop := ∀ n : ℕ, 192 < n → Even n → GoalAt n

def H2 : Prop := ∀ n : ℕ, 192 < n → Odd n → GoalAt n

theorem main : H1 → H2 → OMA.R_oeis_a259915_R1.H2 := by
  intro e o n hn
  by_cases hb : n ≤ 192
  · exact bounded n hn hb
  · rcases Nat.even_or_odd n with en | on
    · exact e n (by omega) en
    · exact o n (by omega) on

end OMA.R_oeis_a259915_R1_H2_R1

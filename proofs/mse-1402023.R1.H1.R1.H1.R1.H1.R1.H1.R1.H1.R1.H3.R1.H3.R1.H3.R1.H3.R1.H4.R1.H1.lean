import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

/-- `powMod v f b e = b ^ e % v` when `e < 256 ^ f` (eight exponent bits per step). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem zpow_one_iff (p a e : ℕ) (hp : 1 < p) :
    ((a : ZMod p) ^ e = 1) ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

/-- Lucas (Pratt) primality certificate with a full list `L` of prime factors of `p - 1`. -/
theorem lucas_cert (p a f : ℕ) (L : List ℕ) (hp : 1 < p) (hL : ∀ q ∈ L, q.Prime)
    (hfac : L.prod = p - 1) (hf : p - 1 < 256 ^ f) (ha : powMod p f a (p - 1) = 1)
    (hd : ∀ q ∈ L, powMod p f a ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [zpow_one_iff p a _ hp, ← powMod_eq p f a _ hf, ha]
  · intro q hq hdvd
    rw [← hfac] at hdvd
    obtain ⟨b, hb, hqb⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    have hqb' : q = b := (Nat.prime_dvd_prime_iff_eq hq (hL b hb)).mp hqb
    subst hqb'
    rw [ne_eq, zpow_one_iff p a _ hp, ← powMod_eq p f a _
      (lt_of_le_of_lt (Nat.div_le_self _ _) hf)]
    exact hd q hb

/-- The filter hypothesis fails once the factorization of `2 ^ (2 * t) - 1` is given as an
explicit list of primes; the binomial coefficients are computed as descending factorials. -/
theorem filter_false (t : ℕ) (l : List ℕ) (hprod : l.prod = 2 ^ (2 * t) - 1)
    (hp : ∀ p ∈ l, p.Prime)
    (hc : (∏ p ∈ l.toFinset, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      (l.count p * t).descFactorial (j + 1) / (j + 1).factorial * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * t + 1) ≠ 1) :
    (∏ p ∈ (2 ^ (2 * t) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * t) - 1).factorization p * t).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * t + 1) ≠ 1 := by
  have hperm := Nat.primeFactorsList_unique hprod hp
  rw [← Nat.toFinset_factors, ← List.toFinset_eq_of_perm _ _ hperm]
  simp only [← Nat.primeFactorsList_count_eq, ← hperm.count_eq,
    Nat.choose_eq_descFactorial_div_factorial]
  exact hc

theorem pr_2 : Nat.Prime 2 := Nat.prime_two

theorem pr_3 : Nat.Prime 3 := by norm_num

theorem pr_5 : Nat.Prime 5 := by norm_num

theorem pr_7 : Nat.Prime 7 := by norm_num

theorem pr_11 : Nat.Prime 11 := by norm_num

theorem pr_13 : Nat.Prime 13 := by norm_num

theorem pr_17 : Nat.Prime 17 := by norm_num

theorem pr_19 : Nat.Prime 19 := by norm_num

theorem pr_23 : Nat.Prime 23 := by norm_num

theorem pr_29 : Nat.Prime 29 := by norm_num

theorem pr_31 : Nat.Prime 31 := by norm_num

theorem pr_37 : Nat.Prime 37 := by norm_num

theorem pr_41 : Nat.Prime 41 := by norm_num

theorem pr_43 : Nat.Prime 43 := by norm_num

theorem pr_47 : Nat.Prime 47 := by norm_num

theorem pr_53 : Nat.Prime 53 := by norm_num

theorem pr_59 : Nat.Prime 59 := by norm_num

theorem pr_61 : Nat.Prime 61 := by norm_num

theorem pr_67 : Nat.Prime 67 := by norm_num

theorem pr_71 : Nat.Prime 71 := by norm_num

theorem pr_73 : Nat.Prime 73 := by norm_num

theorem pr_79 : Nat.Prime 79 := by norm_num

theorem pr_83 : Nat.Prime 83 := by norm_num

theorem pr_89 : Nat.Prime 89 := by norm_num

theorem pr_101 : Nat.Prime 101 := by norm_num

theorem pr_107 : Nat.Prime 107 := by norm_num

theorem pr_109 : Nat.Prime 109 := by norm_num

theorem pr_113 : Nat.Prime 113 := by norm_num

theorem pr_127 : Nat.Prime 127 := by norm_num

theorem pr_131 : Nat.Prime 131 := by norm_num

theorem pr_137 : Nat.Prime 137 := by norm_num

theorem pr_151 : Nat.Prime 151 := by norm_num

theorem pr_157 : Nat.Prime 157 := by norm_num

theorem pr_163 : Nat.Prime 163 := by norm_num

theorem pr_167 : Nat.Prime 167 := by norm_num

theorem pr_173 : Nat.Prime 173 := by norm_num

theorem pr_179 : Nat.Prime 179 := by norm_num

theorem pr_181 : Nat.Prime 181 := by norm_num

theorem pr_191 : Nat.Prime 191 := by norm_num

theorem pr_193 : Nat.Prime 193 := by norm_num

theorem pr_197 : Nat.Prime 197 := by norm_num

theorem pr_199 : Nat.Prime 199 := by norm_num

theorem pr_211 : Nat.Prime 211 := by norm_num

theorem pr_223 : Nat.Prime 223 := by norm_num

theorem pr_227 : Nat.Prime 227 := by norm_num

theorem pr_229 : Nat.Prime 229 := by norm_num

theorem pr_233 : Nat.Prime 233 := by norm_num

theorem pr_251 : Nat.Prime 251 := by norm_num

theorem pr_257 : Nat.Prime 257 := by norm_num

theorem pr_263 : Nat.Prime 263 := by norm_num

theorem pr_269 : Nat.Prime 269 := by norm_num

theorem pr_277 : Nat.Prime 277 := by norm_num

theorem pr_281 : Nat.Prime 281 := by norm_num

theorem pr_293 : Nat.Prime 293 := by norm_num

theorem pr_313 : Nat.Prime 313 := by norm_num

theorem pr_317 : Nat.Prime 317 := by norm_num

theorem pr_331 : Nat.Prime 331 := by norm_num

theorem pr_347 : Nat.Prime 347 := by norm_num

theorem pr_349 : Nat.Prime 349 := by norm_num

theorem pr_359 : Nat.Prime 359 := by norm_num

theorem pr_367 : Nat.Prime 367 := by norm_num

theorem pr_379 : Nat.Prime 379 := by norm_num

theorem pr_383 : Nat.Prime 383 := by norm_num

theorem pr_389 : Nat.Prime 389 := by norm_num

theorem pr_397 : Nat.Prime 397 := by norm_num

theorem pr_443 : Nat.Prime 443 := by norm_num

theorem pr_449 : Nat.Prime 449 := by norm_num

theorem pr_461 : Nat.Prime 461 := by norm_num

theorem pr_467 : Nat.Prime 467 := by norm_num

theorem pr_491 : Nat.Prime 491 := by norm_num

theorem pr_499 : Nat.Prime 499 := by norm_num

theorem pr_503 : Nat.Prime 503 := by norm_num

theorem pr_509 : Nat.Prime 509 := by norm_num

theorem pr_521 : Nat.Prime 521 := by norm_num

theorem pr_523 : Nat.Prime 523 := by norm_num

theorem pr_557 : Nat.Prime 557 := by norm_num

theorem pr_563 : Nat.Prime 563 := by norm_num

theorem pr_571 : Nat.Prime 571 := by norm_num

theorem pr_599 : Nat.Prime 599 := by norm_num

theorem pr_601 : Nat.Prime 601 := by norm_num

theorem pr_617 : Nat.Prime 617 := by norm_num

theorem pr_661 : Nat.Prime 661 := by norm_num

theorem pr_683 : Nat.Prime 683 := by norm_num

theorem pr_691 : Nat.Prime 691 := by norm_num

theorem pr_701 : Nat.Prime 701 := by norm_num

theorem pr_709 : Nat.Prime 709 := by norm_num

theorem pr_727 : Nat.Prime 727 := by norm_num

theorem pr_733 : Nat.Prime 733 := by norm_num

theorem pr_739 : Nat.Prime 739 := by norm_num

theorem pr_743 : Nat.Prime 743 := by norm_num

theorem pr_761 : Nat.Prime 761 := by norm_num

theorem pr_769 : Nat.Prime 769 := by norm_num

theorem pr_787 : Nat.Prime 787 := by norm_num

theorem pr_881 : Nat.Prime 881 := by norm_num

theorem pr_929 : Nat.Prime 929 := by norm_num

theorem pr_947 : Nat.Prime 947 := by norm_num

theorem pr_971 : Nat.Prime 971 := by norm_num

theorem pr_991 : Nat.Prime 991 := by norm_num

theorem pr_1013 : Nat.Prime 1013 := by norm_num

theorem pr_1019 : Nat.Prime 1019 := by norm_num

theorem pr_1033 : Nat.Prime 1033 := by norm_num

theorem pr_1051 : Nat.Prime 1051 := by norm_num

theorem pr_1069 : Nat.Prime 1069 := by norm_num

theorem pr_1103 : Nat.Prime 1103 := by norm_num

theorem pr_1123 : Nat.Prime 1123 := by norm_num

theorem pr_1187 : Nat.Prime 1187 := by norm_num

theorem pr_1201 : Nat.Prime 1201 := by norm_num

theorem pr_1237 : Nat.Prime 1237 := by norm_num

theorem pr_1279 : Nat.Prime 1279 := by norm_num

theorem pr_1283 : Nat.Prime 1283 := by norm_num

theorem pr_1321 : Nat.Prime 1321 := by norm_num

theorem pr_1367 : Nat.Prime 1367 := by norm_num

theorem pr_1381 : Nat.Prime 1381 := by norm_num

theorem pr_1433 : Nat.Prime 1433 := by norm_num

theorem pr_1471 : Nat.Prime 1471 := by norm_num

theorem pr_1487 : Nat.Prime 1487 := by norm_num

theorem pr_1499 : Nat.Prime 1499 := by norm_num

theorem pr_1613 : Nat.Prime 1613 := by norm_num

theorem pr_1663 : Nat.Prime 1663 := by norm_num

theorem pr_1697 : Nat.Prime 1697 := by norm_num

theorem pr_1787 : Nat.Prime 1787 := by norm_num

theorem pr_1823 : Nat.Prime 1823 := by norm_num

theorem pr_2273 : Nat.Prime 2273 := by norm_num

theorem pr_2399 : Nat.Prime 2399 := by norm_num

theorem pr_2437 : Nat.Prime 2437 := by norm_num

theorem pr_2671 : Nat.Prime 2671 := by norm_num

theorem pr_2731 : Nat.Prime 2731 := by norm_num

theorem pr_2741 : Nat.Prime 2741 := by norm_num

theorem pr_2753 : Nat.Prime 2753 := by norm_num

theorem pr_2767 : Nat.Prime 2767 := by norm_num

theorem pr_2819 : Nat.Prime 2819 := by norm_num

theorem pr_2887 : Nat.Prime 2887 := by norm_num

theorem pr_3191 : Nat.Prime 3191 := by norm_num

theorem pr_3251 : Nat.Prime 3251 := by norm_num

theorem pr_3391 : Nat.Prime 3391 := by norm_num

theorem pr_3527 : Nat.Prime 3527 := by norm_num

theorem pr_3673 : Nat.Prime 3673 := by norm_num

theorem pr_3793 : Nat.Prime 3793 := by norm_num

theorem pr_4007 : Nat.Prime 4007 := by norm_num

theorem pr_4231 : Nat.Prime 4231 := by norm_num

theorem pr_4357 : Nat.Prime 4357 := by norm_num

theorem pr_4409 : Nat.Prime 4409 := by norm_num

theorem pr_4519 : Nat.Prime 4519 := by norm_num

theorem pr_4759 : Nat.Prime 4759 := by norm_num

theorem pr_4831 : Nat.Prime 4831 := by norm_num

theorem pr_4957 : Nat.Prime 4957 := by norm_num

theorem pr_5189 : Nat.Prime 5189 := by norm_num

theorem pr_5197 : Nat.Prime 5197 := by norm_num

theorem pr_5927 : Nat.Prime 5927 := by norm_num

theorem pr_6043 : Nat.Prime 6043 := by norm_num

theorem pr_6053 : Nat.Prime 6053 := by norm_num

theorem pr_6317 : Nat.Prime 6317 := by norm_num

theorem pr_6353 : Nat.Prime 6353 := by norm_num

theorem pr_6971 : Nat.Prime 6971 := by norm_num

theorem pr_7019 : Nat.Prime 7019 := by norm_num

theorem pr_7129 : Nat.Prime 7129 := by norm_num

theorem pr_7211 : Nat.Prime 7211 := by norm_num

theorem pr_7331 : Nat.Prime 7331 := by norm_num

theorem pr_7507 : Nat.Prime 7507 := by norm_num

theorem pr_7867 : Nat.Prime 7867 := by norm_num

theorem pr_8191 : Nat.Prime 8191 := by norm_num

theorem pr_8233 : Nat.Prime 8233 := by norm_num

theorem pr_8887 : Nat.Prime 8887 := by norm_num

theorem pr_9011 : Nat.Prime 9011 := by norm_num

theorem pr_10723 : Nat.Prime 10723 :=
  lucas_cert 10723 2 2 [2, 3, 1787]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1787])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10739 : Nat.Prime 10739 :=
  lucas_cert 10739 6 2 [2, 7, 13, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11069 : Nat.Prime 11069 :=
  lucas_cert 11069 2 2 [2, 2, 2767]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2767])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11549 : Nat.Prime 11549 :=
  lucas_cert 11549 2 2 [2, 2, 2887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11987 : Nat.Prime 11987 :=
  lucas_cert 11987 2 2 [2, 13, 461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12101 : Nat.Prime 12101 :=
  lucas_cert 12101 3 2 [2, 2, 5, 5, 11, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_11, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13297 : Nat.Prime 13297 :=
  lucas_cert 13297 5 2 [2, 2, 2, 2, 3, 277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14639 : Nat.Prime 14639 :=
  lucas_cert 14639 11 2 [2, 13, 563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15173 : Nat.Prime 15173 :=
  lucas_cert 15173 2 2 [2, 2, 3793]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3793])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16447 : Nat.Prime 16447 :=
  lucas_cert 16447 3 2 [2, 3, 2741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17957 : Nat.Prime 17957 :=
  lucas_cert 17957 2 2 [2, 2, 67, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_67, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20789 : Nat.Prime 20789 :=
  lucas_cert 20789 2 2 [2, 2, 5197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22039 : Nat.Prime 22039 :=
  lucas_cert 22039 6 2 [2, 3, 3673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23431 : Nat.Prime 23431 :=
  lucas_cert 23431 3 2 [2, 3, 5, 11, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_11, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23609 : Nat.Prime 23609 :=
  lucas_cert 23609 6 2 [2, 2, 2, 13, 227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24043 : Nat.Prime 24043 :=
  lucas_cert 24043 2 2 [2, 3, 4007]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_4007])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24203 : Nat.Prime 24203 :=
  lucas_cert 24203 2 2 [2, 12101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_12101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24223 : Nat.Prime 24223 :=
  lucas_cert 24223 3 2 [2, 3, 11, 367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25237 : Nat.Prime 25237 :=
  lucas_cert 25237 2 2 [2, 2, 3, 3, 701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26597 : Nat.Prime 26597 :=
  lucas_cert 26597 2 2 [2, 2, 61, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_61, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28201 : Nat.Prime 28201 :=
  lucas_cert 28201 11 2 [2, 2, 2, 3, 5, 5, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28517 : Nat.Prime 28517 :=
  lucas_cert 28517 2 2 [2, 2, 7129]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7129])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28789 : Nat.Prime 28789 :=
  lucas_cert 28789 7 2 [2, 2, 3, 2399]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_2399])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28793 : Nat.Prime 28793 :=
  lucas_cert 28793 3 2 [2, 2, 2, 59, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_59, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29741 : Nat.Prime 29741 :=
  lucas_cert 29741 2 2 [2, 2, 5, 1487]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_1487])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30347 : Nat.Prime 30347 :=
  lucas_cert 30347 2 2 [2, 15173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_15173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31123 : Nat.Prime 31123 :=
  lucas_cert 31123 3 2 [2, 3, 3, 7, 13, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_13, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36191 : Nat.Prime 36191 :=
  lucas_cert 36191 7 2 [2, 5, 7, 11, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_11, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37813 : Nat.Prime 37813 :=
  lucas_cert 37813 2 2 [2, 2, 3, 23, 137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_23, pr_137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39989 : Nat.Prime 39989 :=
  lucas_cert 39989 2 2 [2, 2, 13, 769]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_769])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42641 : Nat.Prime 42641 :=
  lucas_cert 42641 3 2 [2, 2, 2, 2, 5, 13, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_13, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45481 : Nat.Prime 45481 :=
  lucas_cert 45481 13 2 [2, 2, 2, 3, 5, 379]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_379])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_46327 : Nat.Prime 46327 :=
  lucas_cert 46327 3 2 [2, 3, 7, 1103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_1103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48119 : Nat.Prime 48119 :=
  lucas_cert 48119 7 2 [2, 7, 7, 491]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_491])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48407 : Nat.Prime 48407 :=
  lucas_cert 48407 5 2 [2, 24203]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_24203])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49481 : Nat.Prime 49481 :=
  lucas_cert 49481 3 2 [2, 2, 2, 5, 1237]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_1237])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49663 : Nat.Prime 49663 :=
  lucas_cert 49663 3 2 [2, 3, 3, 31, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_31, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51481 : Nat.Prime 51481 :=
  lucas_cert 51481 17 2 [2, 2, 2, 3, 3, 5, 11, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_11, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51647 : Nat.Prime 51647 :=
  lucas_cert 51647 7 2 [2, 7, 7, 17, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_17, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52973 : Nat.Prime 52973 :=
  lucas_cert 52973 2 2 [2, 2, 17, 19, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_19, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53881 : Nat.Prime 53881 :=
  lucas_cert 53881 31 2 [2, 2, 2, 3, 5, 449]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_449])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61681 : Nat.Prime 61681 :=
  lucas_cert 61681 29 2 [2, 2, 2, 2, 3, 5, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_69067 : Nat.Prime 69067 :=
  lucas_cert 69067 2 3 [2, 3, 3, 3, 1279]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_1279])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_76831 : Nat.Prime 76831 :=
  lucas_cert 76831 29 3 [2, 3, 5, 13, 197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_13, pr_197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79979 : Nat.Prime 79979 :=
  lucas_cert 79979 2 3 [2, 39989]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_39989])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_84467 : Nat.Prime 84467 :=
  lucas_cert 84467 2 3 [2, 157, 269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_157, pr_269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86959 : Nat.Prime 86959 :=
  lucas_cert 86959 3 3 [2, 3, 3, 4831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_4831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_96893 : Nat.Prime 96893 :=
  lucas_cert 96893 2 3 [2, 2, 24223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_24223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_98443 : Nat.Prime 98443 :=
  lucas_cert 98443 2 3 [2, 3, 3, 3, 1823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_1823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_119039 : Nat.Prime 119039 :=
  lucas_cert 119039 7 3 [2, 53, 1123]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_53, pr_1123])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_132971 : Nat.Prime 132971 :=
  lucas_cert 132971 6 3 [2, 5, 13297]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13297])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_140587 : Nat.Prime 140587 :=
  lucas_cert 140587 2 3 [2, 3, 23431]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23431])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_149899 : Nat.Prime 149899 :=
  lucas_cert 149899 2 3 [2, 3, 7, 43, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_43, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_158791 : Nat.Prime 158791 :=
  lucas_cert 158791 3 3 [2, 3, 5, 67, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_67, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_164471 : Nat.Prime 164471 :=
  lucas_cert 164471 13 3 [2, 5, 16447]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_16447])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_185309 : Nat.Prime 185309 :=
  lucas_cert 185309 2 3 [2, 2, 46327]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_46327])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_206249 : Nat.Prime 206249 :=
  lucas_cert 206249 3 3 [2, 2, 2, 7, 29, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_29, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_217981 : Nat.Prime 217981 :=
  lucas_cert 217981 2 3 [2, 2, 3, 3, 5, 7, 173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_7, pr_173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_238079 : Nat.Prime 238079 :=
  lucas_cert 238079 7 3 [2, 119039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_119039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_238163 : Nat.Prime 238163 :=
  lucas_cert 238163 2 3 [2, 193, 617]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_193, pr_617])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_370619 : Nat.Prime 370619 :=
  lucas_cert 370619 2 3 [2, 185309]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_185309])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_409891 : Nat.Prime 409891 :=
  lucas_cert 409891 14 3 [2, 3, 5, 13, 1051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_13, pr_1051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_415631 : Nat.Prime 415631 :=
  lucas_cert 415631 13 3 [2, 5, 89, 467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_89, pr_467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_508243 : Nat.Prime 508243 :=
  lucas_cert 508243 2 3 [2, 3, 7, 12101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_12101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_595957 : Nat.Prime 595957 :=
  lucas_cert 595957 5 3 [2, 2, 3, 49663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_49663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_599597 : Nat.Prime 599597 :=
  lucas_cert 599597 2 3 [2, 2, 149899]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_149899])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_634861 : Nat.Prime 634861 :=
  lucas_cert 634861 2 3 [2, 2, 3, 3, 5, 3527]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_3527])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_786701 : Nat.Prime 786701 :=
  lucas_cert 786701 2 3 [2, 2, 5, 5, 7867]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_7867])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_858001 : Nat.Prime 858001 :=
  lucas_cert 858001 17 3 [2, 2, 2, 2, 3, 5, 5, 5, 11, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_11, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_862097 : Nat.Prime 862097 :=
  lucas_cert 862097 3 3 [2, 2, 2, 2, 53881]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_53881])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_862249 : Nat.Prime 862249 :=
  lucas_cert 862249 14 3 [2, 2, 2, 3, 37, 971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_37, pr_971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_907513 : Nat.Prime 907513 :=
  lucas_cert 907513 5 3 [2, 2, 2, 3, 37813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_37813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1428979 : Nat.Prime 1428979 :=
  lucas_cert 1428979 2 3 [2, 3, 238163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_238163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1456657 : Nat.Prime 1456657 :=
  lucas_cert 1456657 7 3 [2, 2, 2, 2, 3, 30347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_30347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1508389 : Nat.Prime 1508389 :=
  lucas_cert 1508389 6 3 [2, 2, 3, 7, 17957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_17957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1525873 : Nat.Prime 1525873 :=
  lucas_cert 1525873 10 3 [2, 2, 2, 2, 3, 83, 383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_83, pr_383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1588163 : Nat.Prime 1588163 :=
  lucas_cert 1588163 2 3 [2, 43, 59, 313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_43, pr_59, pr_313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1595653 : Nat.Prime 1595653 :=
  lucas_cert 1595653 2 3 [2, 2, 3, 132971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_132971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1913099 : Nat.Prime 1913099 :=
  lucas_cert 1913099 2 3 [2, 11, 86959]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_86959])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1944961 : Nat.Prime 1944961 :=
  lucas_cert 1944961 22 3 [2, 2, 2, 2, 2, 2, 2, 3, 5, 1013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_1013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1962049 : Nat.Prime 1962049 :=
  lucas_cert 1962049 7 3 [2, 2, 2, 2, 2, 2, 3, 11, 929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2032973 : Nat.Prime 2032973 :=
  lucas_cert 2032973 2 3 [2, 2, 508243]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_508243])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2066551 : Nat.Prime 2066551 :=
  lucas_cert 2066551 6 3 [2, 3, 5, 5, 23, 599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_23, pr_599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2448389 : Nat.Prime 2448389 :=
  lucas_cert 2448389 2 3 [2, 2, 53, 11549]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_53, pr_11549])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2507339 : Nat.Prime 2507339 :=
  lucas_cert 2507339 2 3 [2, 167, 7507]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_167, pr_7507])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2995763 : Nat.Prime 2995763 :=
  lucas_cert 2995763 2 3 [2, 7, 7, 7, 11, 397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_7, pr_11, pr_397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3397103 : Nat.Prime 3397103 :=
  lucas_cert 3397103 5 3 [2, 59, 28789]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_59, pr_28789])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5746001 : Nat.Prime 5746001 :=
  lucas_cert 5746001 15 3 [2, 2, 2, 2, 5, 5, 5, 13, 13, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_5, pr_13, pr_13, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6033557 : Nat.Prime 6033557 :=
  lucas_cert 6033557 2 3 [2, 2, 1508389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1508389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6111967 : Nat.Prime 6111967 :=
  lucas_cert 6111967 3 3 [2, 3, 7, 7, 20789]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_20789])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6523511 : Nat.Prime 6523511 :=
  lucas_cert 6523511 7 3 [2, 5, 7, 41, 2273]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_41, pr_2273])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7481359 : Nat.Prime 7481359 :=
  lucas_cert 7481359 3 3 [2, 3, 3, 415631]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_415631])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7623851 : Nat.Prime 7623851 :=
  lucas_cert 7623851 6 3 [2, 5, 5, 13, 37, 317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_13, pr_37, pr_317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8620289 : Nat.Prime 8620289 :=
  lucas_cert 8620289 3 3 [2, 2, 2, 2, 2, 2, 2, 2, 151, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_151, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8941249 : Nat.Prime 8941249 :=
  lucas_cert 8941249 13 3 [2, 2, 2, 2, 2, 2, 3, 3, 19, 19, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_19, pr_19, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9211861 : Nat.Prime 9211861 :=
  lucas_cert 9211861 2 3 [2, 2, 3, 3, 3, 5, 7, 2437]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_7, pr_2437])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9291617 : Nat.Prime 9291617 :=
  lucas_cert 9291617 3 3 [2, 2, 2, 2, 2, 293, 991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_293, pr_991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12619129 : Nat.Prime 12619129 :=
  lucas_cert 12619129 7 3 [2, 2, 2, 3, 509, 1033]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_509, pr_1033])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13109599 : Nat.Prime 13109599 :=
  lucas_cert 13109599 3 3 [2, 3, 3, 101, 7211]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_101, pr_7211])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15316351 : Nat.Prime 15316351 :=
  lucas_cert 15316351 12 3 [2, 3, 5, 5, 7, 29, 503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_7, pr_29, pr_503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17440741 : Nat.Prime 17440741 :=
  lucas_cert 17440741 2 4 [2, 2, 3, 3, 5, 96893]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_96893])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21333089 : Nat.Prime 21333089 :=
  lucas_cert 21333089 6 4 [2, 2, 2, 2, 2, 7, 131, 727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_131, pr_727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30869723 : Nat.Prime 30869723 :=
  lucas_cert 30869723 2 4 [2, 13, 17, 211, 331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_17, pr_211, pr_331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32448047 : Nat.Prime 32448047 :=
  lucas_cert 32448047 5 4 [2, 179, 233, 389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_179, pr_233, pr_389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34110701 : Nat.Prime 34110701 :=
  lucas_cert 34110701 15 4 [2, 2, 5, 5, 13, 19, 1381]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_13, pr_19, pr_1381])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34164491 : Nat.Prime 34164491 :=
  lucas_cert 34164491 6 4 [2, 5, 71, 48119]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_71, pr_48119])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36667531 : Nat.Prime 36667531 :=
  lucas_cert 36667531 10 4 [2, 3, 3, 5, 19, 41, 523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_19, pr_41, pr_523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42506501 : Nat.Prime 42506501 :=
  lucas_cert 42506501 2 4 [2, 2, 5, 5, 5, 151, 563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_5, pr_151, pr_563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44071003 : Nat.Prime 44071003 :=
  lucas_cert 44071003 2 4 [2, 3, 3, 2448389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_2448389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65833297 : Nat.Prime 65833297 :=
  lucas_cert 65833297 5 4 [2, 2, 2, 2, 3, 1069, 1283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_1069, pr_1283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_81003721 : Nat.Prime 81003721 :=
  lucas_cert 81003721 13 4 [2, 2, 2, 3, 5, 7, 73, 1321]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_73, pr_1321])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_83207209 : Nat.Prime 83207209 :=
  lucas_cert 83207209 11 4 [2, 2, 2, 3, 7, 523, 947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_523, pr_947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_85013003 : Nat.Prime 85013003 :=
  lucas_cert 85013003 2 4 [2, 42506501]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_42506501])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_88324679 : Nat.Prime 88324679 :=
  lucas_cert 88324679 7 4 [2, 13, 3397103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_3397103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_93665879 : Nat.Prime 93665879 :=
  lucas_cert 93665879 13 4 [2, 4231, 11069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_4231, pr_11069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_103107203 : Nat.Prime 103107203 :=
  lucas_cert 103107203 2 4 [2, 11, 61, 76831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_61, pr_76831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106658809 : Nat.Prime 106658809 :=
  lucas_cert 106658809 7 4 [2, 2, 2, 3, 1367, 3251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_1367, pr_3251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_108467129 : Nat.Prime 108467129 :=
  lucas_cert 108467129 3 4 [2, 2, 2, 7, 11, 37, 4759]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_11, pr_37, pr_4759])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_116446963 : Nat.Prime 116446963 :=
  lucas_cert 116446963 2 4 [2, 3, 281, 69067]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_281, pr_69067])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_119791717 : Nat.Prime 119791717 :=
  lucas_cert 119791717 2 4 [2, 2, 3, 11, 907513]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_907513])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_129175771 : Nat.Prime 129175771 :=
  lucas_cert 129175771 10 4 [2, 3, 5, 523, 8233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_523, pr_8233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_187331759 : Nat.Prime 187331759 :=
  lucas_cert 187331759 19 4 [2, 93665879]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_93665879])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_239213419 : Nat.Prime 239213419 :=
  lucas_cert 239213419 7 4 [2, 3, 1499, 26597]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1499, pr_26597])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_250494073 : Nat.Prime 250494073 :=
  lucas_cert 250494073 5 4 [2, 2, 2, 3, 1487, 7019]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_1487, pr_7019])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_304588003 : Nat.Prime 304588003 :=
  lucas_cert 304588003 3 4 [2, 3, 601, 84467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_601, pr_84467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_308761441 : Nat.Prime 308761441 :=
  lucas_cert 308761441 17 4 [2, 2, 2, 2, 2, 3, 5, 13, 49481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_13, pr_49481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_346260007 : Nat.Prime 346260007 :=
  lucas_cert 346260007 3 4 [2, 3, 3, 41, 313, 1499]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_41, pr_313, pr_1499])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_384095693 : Nat.Prime 384095693 :=
  lucas_cert 384095693 2 4 [2, 2, 4357, 22039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_4357, pr_22039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_444842053 : Nat.Prime 444842053 :=
  lucas_cert 444842053 2 4 [2, 2, 3, 43, 862097]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_43, pr_862097])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_489958319 : Nat.Prime 489958319 :=
  lucas_cert 489958319 7 4 [2, 661, 370619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_661, pr_370619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_549003313 : Nat.Prime 549003313 :=
  lucas_cert 549003313 10 4 [2, 2, 2, 2, 3, 3, 3, 11, 13, 8887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_11, pr_13, pr_8887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_718750303 : Nat.Prime 718750303 :=
  lucas_cert 718750303 3 4 [2, 3, 119791717]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_119791717])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_900244519 : Nat.Prime 900244519 :=
  lucas_cert 900244519 3 4 [2, 3, 23, 6523511]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_6523511])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1239696167 : Nat.Prime 1239696167 :=
  lucas_cert 1239696167 5 4 [2, 4409, 140587]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_4409, pr_140587])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1340786011 : Nat.Prime 1340786011 :=
  lucas_cert 1340786011 3 4 [2, 3, 5, 43, 71, 14639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_43, pr_71, pr_14639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1622402351 : Nat.Prime 1622402351 :=
  lucas_cert 1622402351 11 4 [2, 5, 5, 32448047]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_32448047])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1750638007 : Nat.Prime 1750638007 :=
  lucas_cert 1750638007 3 4 [2, 3, 3, 13, 7481359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_7481359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1913211497 : Nat.Prime 1913211497 :=
  lucas_cert 1913211497 3 4 [2, 2, 2, 7, 34164491]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_34164491])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2307249257 : Nat.Prime 2307249257 :=
  lucas_cert 2307249257 3 4 [2, 2, 2, 13, 37, 599597]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_37, pr_599597])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2400573761 : Nat.Prime 2400573761 :=
  lucas_cert 2400573761 3 4 [2, 2, 2, 2, 2, 2, 5, 13, 347, 1663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_13, pr_347, pr_1663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2534364967 : Nat.Prime 2534364967 :=
  lucas_cert 2534364967 3 4 [2, 3, 7, 7, 8620289]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_8620289])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2664817613 : Nat.Prime 2664817613 :=
  lucas_cert 2664817613 2 4 [2, 2, 109, 6111967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_109, pr_6111967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3061830983 : Nat.Prime 3061830983 :=
  lucas_cert 3061830983 5 4 [2, 7, 6043, 36191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_6043, pr_36191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3767822347 : Nat.Prime 3767822347 :=
  lucas_cert 3767822347 3 4 [2, 3, 41, 15316351]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_41, pr_15316351])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6738083383 : Nat.Prime 6738083383 :=
  lucas_cert 6738083383 5 5 [2, 3, 17, 7331, 9011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_7331, pr_9011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11694270587 : Nat.Prime 11694270587 :=
  lucas_cert 11694270587 5 5 [2, 443, 523, 25237]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_443, pr_523, pr_25237])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12083727361 : Nat.Prime 12083727361 :=
  lucas_cert 12083727361 14 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 786701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_786701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15988905679 : Nat.Prime 15988905679 :=
  lucas_cert 15988905679 6 5 [2, 3, 2664817613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2664817613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24098228377 : Nat.Prime 24098228377 :=
  lucas_cert 24098228377 7 5 [2, 2, 2, 3, 109, 9211861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_109, pr_9211861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35528809699 : Nat.Prime 35528809699 :=
  lucas_cert 35528809699 10 5 [2, 3, 3, 1237, 1595653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1237, pr_1595653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57770189611 : Nat.Prime 57770189611 :=
  lucas_cert 57770189611 3 5 [2, 3, 5, 7, 257, 599, 1787]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_257, pr_599, pr_1787])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58052548129 : Nat.Prime 58052548129 :=
  lucas_cert 58052548129 31 5 [2, 2, 2, 2, 2, 3, 41, 523, 28201]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_41, pr_523, pr_28201])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61558782359 : Nat.Prime 61558782359 :=
  lucas_cert 61558782359 7 5 [2, 51647, 595957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_51647, pr_595957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65427463921 : Nat.Prime 65427463921 :=
  lucas_cert 65427463921 17 5 [2, 2, 2, 2, 3, 5, 7, 13, 2995763]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_13, pr_2995763])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_107964468959 : Nat.Prime 107964468959 :=
  lucas_cert 107964468959 7 5 [2, 23, 389, 6033557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_389, pr_6033557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_138465579319 : Nat.Prime 138465579319 :=
  lucas_cert 138465579319 7 5 [2, 3, 11, 1321, 1588163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_1321, pr_1588163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_225252049849 : Nat.Prime 225252049849 :=
  lucas_cert 225252049849 11 5 [2, 2, 2, 3, 7, 1340786011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_1340786011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_341693128417 : Nat.Prime 341693128417 :=
  lucas_cert 341693128417 10 5 [2, 2, 2, 2, 2, 3, 19, 187331759]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_19, pr_187331759])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_495299811313 : Nat.Prime 495299811313 :=
  lucas_cert 495299811313 5 5 [2, 2, 2, 2, 3, 3, 3, 6971, 164471]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_6971, pr_164471])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_674750394557 : Nat.Prime 674750394557 :=
  lucas_cert 674750394557 2 5 [2, 2, 7, 24098228377]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_24098228377])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1530718179499 : Nat.Prime 1530718179499 :=
  lucas_cert 1530718179499 3 6 [2, 3, 3, 23, 499, 691, 10723]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_23, pr_499, pr_691, pr_10723])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1607783857717 : Nat.Prime 1607783857717 :=
  lucas_cert 1607783857717 2 6 [2, 2, 3, 83, 113, 2753, 5189]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_83, pr_113, pr_2753, pr_5189])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2466122881997 : Nat.Prime 2466122881997 :=
  lucas_cert 2466122881997 2 6 [2, 2, 1123, 549003313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1123, pr_549003313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2657428722107 : Nat.Prime 2657428722107 :=
  lucas_cert 2657428722107 2 6 [2, 23, 57770189611]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_57770189611])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5551296520489 : Nat.Prime 5551296520489 :=
  lucas_cert 5551296520489 7 6 [2, 2, 2, 3, 158791, 1456657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_158791, pr_1456657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5695956229133 : Nat.Prime 5695956229133 :=
  lucas_cert 5695956229133 2 6 [2, 2, 13, 743, 4957, 29741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_743, pr_4957, pr_29741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12834120094409 : Nat.Prime 12834120094409 :=
  lucas_cert 12834120094409 3 6 [2, 2, 2, 23, 229, 304588003]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_229, pr_304588003])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22205186081957 : Nat.Prime 22205186081957 :=
  lucas_cert 22205186081957 2 6 [2, 2, 5551296520489]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5551296520489])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23160168622817 : Nat.Prime 23160168622817 :=
  lucas_cert 23160168622817 3 6 [2, 2, 2, 2, 2, 61, 167, 5927, 11987]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_61, pr_167, pr_5927, pr_11987])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23827121776417 : Nat.Prime 23827121776417 :=
  lucas_cert 23827121776417 10 6 [2, 2, 2, 2, 2, 3, 7, 19, 107, 17440741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_19, pr_107, pr_17440741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25668240188819 : Nat.Prime 25668240188819 :=
  lucas_cert 25668240188819 2 6 [2, 12834120094409]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_12834120094409])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39045112069853 : Nat.Prime 39045112069853 :=
  lucas_cert 39045112069853 2 6 [2, 2, 7, 47, 349, 85013003]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_47, pr_349, pr_85013003])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_83739304533559 : Nat.Prime 83739304533559 :=
  lucas_cert 83739304533559 3 6 [2, 3, 23, 263, 2307249257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_263, pr_2307249257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_108140989558681 : Nat.Prime 108140989558681 :=
  lucas_cert 108140989558681 17 6 [2, 2, 2, 3, 3, 5, 13, 683, 1433, 23609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_13, pr_683, pr_1433, pr_23609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_145295143558111 : Nat.Prime 145295143558111 :=
  lucas_cert 145295143558111 7 6 [2, 3, 3, 5, 7, 7, 13, 2534364967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_7, pr_13, pr_2534364967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_233201267074403 : Nat.Prime 233201267074403 :=
  lucas_cert 233201267074403 5 6 [2, 11, 11, 11, 11, 23, 346260007]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_11, pr_11, pr_11, pr_23, pr_346260007])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_388438835620981 : Nat.Prime 388438835620981 :=
  lucas_cert 388438835620981 2 7 [2, 2, 3, 5, 29, 3391, 65833297]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_29, pr_3391, pr_65833297])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_399693349475227 : Nat.Prime 399693349475227 :=
  lucas_cert 399693349475227 2 7 [2, 3, 3, 22205186081957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_22205186081957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1038250504856297 : Nat.Prime 1038250504856297 :=
  lucas_cert 1038250504856297 3 7 [2, 2, 2, 6317, 10739, 1913099]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_6317, pr_10739, pr_1913099])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1537090178605187 : Nat.Prime 1537090178605187 :=
  lucas_cert 1537090178605187 2 7 [2, 733, 79979, 13109599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_733, pr_79979, pr_13109599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3213684984979279 : Nat.Prime 3213684984979279 :=
  lucas_cert 3213684984979279 3 7 [2, 3, 3, 53, 503, 2671, 2507339]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_53, pr_503, pr_2671, pr_2507339])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7877057376209393 : Nat.Prime 7877057376209393 :=
  lucas_cert 7877057376209393 3 7 [2, 2, 2, 2, 7, 157, 173, 1697, 1525873]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_157, pr_173, pr_1697, pr_1525873])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13093594291836941 : Nat.Prime 13093594291836941 :=
  lucas_cert 13093594291836941 2 7 [2, 2, 5, 7, 862249, 108467129]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_862249, pr_108467129])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62802266052329939 : Nat.Prime 62802266052329939 :=
  lucas_cert 62802266052329939 6 7 [2, 523, 1944961, 30869723]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_523, pr_1944961, pr_30869723])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_361725589517273017 : Nat.Prime 361725589517273017 :=
  lucas_cert 361725589517273017 17 8 [2, 2, 2, 3, 7, 3191, 674750394557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_3191, pr_674750394557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1835285673254593279 : Nat.Prime 1835285673254593279 :=
  lucas_cert 1835285673254593279 6 8 [2, 3, 199, 1537090178605187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_199, pr_1537090178605187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4741372682513107637 : Nat.Prime 4741372682513107637 :=
  lucas_cert 4741372682513107637 2 8 [2, 2, 17, 17, 6053, 6353, 106658809]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_17, pr_6053, pr_6353, pr_106658809])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6271807006853575093 : Nat.Prime 6271807006853575093 :=
  lucas_cert 6271807006853575093 2 8 [2, 2, 3, 3, 317, 45481, 12083727361]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_317, pr_45481, pr_12083727361])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6877540648309770757 : Nat.Prime 6877540648309770757 :=
  lucas_cert 6877540648309770757 2 8 [2, 2, 3, 3, 31, 109, 251, 225252049849]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_31, pr_109, pr_251, pr_225252049849])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6975335691027713329 : Nat.Prime 6975335691027713329 :=
  lucas_cert 6975335691027713329 7 8 [2, 2, 2, 2, 3, 11, 17, 206249, 3767822347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_17, pr_206249, pr_3767822347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12158987054135300783 : Nat.Prime 12158987054135300783 :=
  lucas_cert 12158987054135300783 15 8 [2, 13, 13, 29, 503, 2466122881997]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_13, pr_29, pr_503, pr_2466122881997])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19089479845124902223 : Nat.Prime 19089479845124902223 :=
  lucas_cert 19089479845124902223 5 9 [2, 509, 787, 23827121776417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_509, pr_787, pr_23827121776417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38500327744256720753 : Nat.Prime 38500327744256720753 :=
  lucas_cert 38500327744256720753 3 9 [2, 2, 2, 2, 359, 48407, 138465579319]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_359, pr_48407, pr_138465579319])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43433514867474352219 : Nat.Prime 43433514867474352219 :=
  lucas_cert 43433514867474352219 2 9 [2, 3, 13, 24043, 23160168622817]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_24043, pr_23160168622817])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_77000655488513441507 : Nat.Prime 77000655488513441507 :=
  lucas_cert 77000655488513441507 2 9 [2, 38500327744256720753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_38500327744256720753])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_95331649631319807599 : Nat.Prime 95331649631319807599 :=
  lucas_cert 95331649631319807599 11 9 [2, 1201, 81003721, 489958319]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_1201, pr_81003721, pr_489958319])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1873030665061080894263 : Nat.Prime 1873030665061080894263 :=
  lucas_cert 1873030665061080894263 5 9 [2, 503, 116446963, 15988905679]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_503, pr_116446963, pr_15988905679])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5875142473519530662461 : Nat.Prime 5875142473519530662461 :=
  lucas_cert 5875142473519530662461 2 10 [2, 2, 3, 5, 41, 79, 281, 557, 98443, 1962049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_41, pr_79, pr_281, pr_557, pr_98443, pr_1962049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58751424735195306624611 : Nat.Prime 58751424735195306624611 :=
  lucas_cert 58751424735195306624611 2 10 [2, 5, 5875142473519530662461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5875142473519530662461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_647125715643884876759057 : Nat.Prime 647125715643884876759057 :=
  lucas_cert 647125715643884876759057 3 10 [2, 2, 2, 2, 59, 71, 509, 739, 25668240188819]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_59, pr_71, pr_509, pr_739, pr_25668240188819])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23174907773396680910696641 : Nat.Prime 23174907773396680910696641 :=
  lucas_cert 23174907773396680910696641 26 11 [2, 2, 2, 2, 2, 2, 3, 5, 7, 88324679, 39045112069853]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_88324679, pr_39045112069853])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79834181804307294870204091 : Nat.Prime 79834181804307294870204091 :=
  lucas_cert 79834181804307294870204091 15 11 [2, 3, 3, 5, 7, 37, 491, 6975335691027713329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_37, pr_491, pr_6975335691027713329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_173308343918874810521923841 : Nat.Prime 173308343918874810521923841 :=
  lucas_cert 173308343918874810521923841 3 11 [2, 2, 2, 2, 2, 2, 2, 2, 5, 13, 28793, 361725589517273017]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_13, pr_28793, pr_361725589517273017])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_258323482083574896334212089 : Nat.Prime 258323482083574896334212089 :=
  lucas_cert 258323482083574896334212089 3 11 [2, 2, 2, 211, 1237, 4519, 8941249, 3061830983]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_211, pr_1237, pr_4519, pr_8941249, pr_3061830983])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_591871795250546594361729427 : Nat.Prime 591871795250546594361729427 :=
  lucas_cert 591871795250546594361729427 2 12 [2, 3, 11, 709, 31123, 250494073, 1622402351]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_709, pr_31123, pr_250494073, pr_1622402351])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_691386766283778368358422249 : Nat.Prime 691386766283778368358422249 :=
  lucas_cert 691386766283778368358422249 3 12 [2, 2, 2, 1471, 58751424735195306624611]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_1471, pr_58751424735195306624611])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_148303187871007639689529584041 : Nat.Prime 148303187871007639689529584041 :=
  lucas_cert 148303187871007639689529584041 3 13 [2, 2, 2, 5, 13, 191, 238079, 6271807006853575093]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_13, pr_191, pr_238079, pr_6271807006853575093])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6270704729006676661038654327481 : Nat.Prime 6270704729006676661038654327481 :=
  lucas_cert 6270704729006676661038654327481 7 13 [2, 2, 2, 3, 5, 37, 9291617, 444842053, 341693128417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_37, pr_9291617, pr_444842053, pr_341693128417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32349139974684497036511089889187 : Nat.Prime 32349139974684497036511089889187 :=
  lucas_cert 32349139974684497036511089889187 2 14 [2, 3, 13, 67, 2819, 28517, 77000655488513441507]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_67, pr_2819, pr_28517, pr_77000655488513441507])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1171175995519938934637486085538049 : Nat.Prime 1171175995519938934637486085538049 :=
  lucas_cert 1171175995519938934637486085538049 3 14 [2, 2, 2, 2, 2, 2, 2, 2, 13, 509, 691386766283778368358422249]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_509, pr_691386766283778368358422249])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2303681883162970761448984413336653 : Nat.Prime 2303681883162970761448984413336653 :=
  lucas_cert 2303681883162970761448984413336653 2 14 [2, 2, 83739304533559, 6877540648309770757]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_83739304533559, pr_6877540648309770757])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1361819408144719449481389286120184635103 : Nat.Prime 1361819408144719449481389286120184635103 :=
  lucas_cert 1361819408144719449481389286120184635103 5 17 [2, 191, 193, 571, 32349139974684497036511089889187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_191, pr_193, pr_571, pr_32349139974684497036511089889187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9979814114375534308854781621093962301519 : Nat.Prime 9979814114375534308854781621093962301519 :=
  lucas_cert 9979814114375534308854781621093962301519 15 17 [2, 3, 3, 3, 181, 239213419, 900244519, 4741372682513107637]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_181, pr_239213419, pr_900244519, pr_4741372682513107637])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2049744746263568646584566175908385907415012329005298331 : Nat.Prime 2049744746263568646584566175908385907415012329005298331 :=
  lucas_cert 2049744746263568646584566175908385907415012329005298331 10 23 [2, 3, 5, 61, 317, 503, 44071003, 384095693, 399693349475227, 1038250504856297]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_61, pr_317, pr_503, pr_44071003, pr_384095693, pr_399693349475227, pr_1038250504856297])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3703475052523658068630550261604652625816099792333770891 : Nat.Prime 3703475052523658068630550261604652625816099792333770891 :=
  lucas_cert 3703475052523658068630550261604652625816099792333770891 2 23 [2, 3, 3, 3, 5, 23174907773396680910696641, 591871795250546594361729427]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_23174907773396680910696641, pr_591871795250546594361729427])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54902764852321494205592151582495820002270380026117874647 : Nat.Prime 54902764852321494205592151582495820002270380026117874647 :=
  lucas_cert 54902764852321494205592151582495820002270380026117874647 3 24 [2, 3, 11, 11, 37, 109, 601, 634861, 21333089, 2303681883162970761448984413336653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_11, pr_37, pr_109, pr_601, pr_634861, pr_21333089, pr_2303681883162970761448984413336653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1836923626051734402040752929755907702404785496997550361937 : Nat.Prime 1836923626051734402040752929755907702404785496997550361937 :=
  lucas_cert 1836923626051734402040752929755907702404785496997550361937 3 24 [2, 2, 2, 2, 31, 3703475052523658068630550261604652625816099792333770891]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_31, pr_3703475052523658068630550261604652625816099792333770891])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2542837172318731628187081739987892997740835013324273901381 : Nat.Prime 2542837172318731628187081739987892997740835013324273901381 :=
  lucas_cert 2542837172318731628187081739987892997740835013324273901381 3 24 [2, 2, 5, 227, 881, 1530718179499, 1607783857717, 258323482083574896334212089]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_227, pr_881, pr_1530718179499, pr_1607783857717, pr_258323482083574896334212089])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3427077365678068013828047118678935346022043098254262290927 : Nat.Prime 3427077365678068013828047118678935346022043098254262290927 :=
  lucas_cert 3427077365678068013828047118678935346022043098254262290927 5 24 [2, 718750303, 1750638007, 1361819408144719449481389286120184635103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_718750303, pr_1750638007, pr_1361819408144719449481389286120184635103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_160188778313202118610543685368878688932828701136501444932217468039063 : Nat.Prime 160188778313202118610543685368878688932828701136501444932217468039063 :=
  lucas_cert 160188778313202118610543685368878688932828701136501444932217468039063 5 29 [2, 3, 3, 523, 2066551, 7877057376209393, 13093594291836941, 79834181804307294870204091]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_523, pr_2066551, pr_7877057376209393, pr_13093594291836941, pr_79834181804307294870204091])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_396575044874501150534222313135464959590803578961829714073620084538673 : Nat.Prime 396575044874501150534222313135464959590803578961829714073620084538673 :=
  lucas_cert 396575044874501150534222313135464959590803578961829714073620084538673 3 29 [2, 2, 2, 2, 67, 6738083383, 54902764852321494205592151582495820002270380026117874647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_67, pr_6738083383, pr_54902764852321494205592151582495820002270380026117874647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1063766013041427965500453324498215395467333589192276427441394370045282255351 : Nat.Prime 1063766013041427965500453324498215395467333589192276427441394370045282255351 :=
  lucas_cert 1063766013041427965500453324498215395467333589192276427441394370045282255351 7 32 [2, 5, 5, 7, 1913211497, 2657428722107, 95331649631319807599, 6270704729006676661038654327481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_1913211497, pr_2657428722107, pr_95331649631319807599, pr_6270704729006676661038654327481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_171417691861249198128317096534322116476165056718630345094896620367860006486977101859504089 : Nat.Prime 171417691861249198128317096534322116476165056718630345094896620367860006486977101859504089 :=
  lucas_cert 171417691861249198128317096534322116476165056718630345094896620367860006486977101859504089 11 38 [2, 2, 2, 3, 3, 523, 5695956229133, 233201267074403, 3427077365678068013828047118678935346022043098254262290927]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_523, pr_5695956229133, pr_233201267074403, pr_3427077365678068013828047118678935346022043098254262290927])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_357801561527383951750371336247776228772287580084037416747290336593974702826921943012497755232377 : Nat.Prime 357801561527383951750371336247776228772287580084037416747290336593974702826921943012497755232377 :=
  lucas_cert 357801561527383951750371336247776228772287580084037416747290336593974702826921943012497755232377 5 40 [2, 2, 2, 3, 3, 71, 503, 761, 1187, 388438835620981, 396575044874501150534222313135464959590803578961829714073620084538673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_71, pr_503, pr_761, pr_1187, pr_388438835620981, pr_396575044874501150534222313135464959590803578961829714073620084538673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_544719662970007779805376120664747628742720078814297043502004257169059582129081332956507664967611 : Nat.Prime 544719662970007779805376120664747628742720078814297043502004257169059582129081332956507664967611 :=
  lucas_cert 544719662970007779805376120664747628742720078814297043502004257169059582129081332956507664967611 3 40 [2, 3, 3, 5, 11, 523, 52973, 217981, 61558782359, 148303187871007639689529584041, 9979814114375534308854781621093962301519]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_11, pr_523, pr_52973, pr_217981, pr_61558782359, pr_148303187871007639689529584041, pr_9979814114375534308854781621093962301519])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4258599338755882853705022267394772292118428065125200532700547515369564538820068351214617555345713 : Nat.Prime 4258599338755882853705022267394772292118428065125200532700547515369564538820068351214617555345713 :=
  lucas_cert 4258599338755882853705022267394772292118428065125200532700547515369564538820068351214617555345713 3 41 [2, 2, 2, 2, 17, 163, 379, 503, 107964468959, 1835285673254593279, 2542837172318731628187081739987892997740835013324273901381]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_17, pr_163, pr_379, pr_503, pr_107964468959, pr_1835285673254593279, pr_2542837172318731628187081739987892997740835013324273901381])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10751168288022146026259956092344345159681167846281852853736470411971627982051345994439553634116438524169 : Nat.Prime 10751168288022146026259956092344345159681167846281852853736470411971627982051345994439553634116438524169 :=
  lucas_cert 10751168288022146026259956092344345159681167846281852853736470411971627982051345994439553634116438524169 13 43 [2, 2, 2, 3, 3, 47, 109, 509, 1428979, 1239696167, 35528809699, 495299811313, 1836923626051734402040752929755907702404785496997550361937]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_47, pr_109, pr_509, pr_1428979, pr_1239696167, pr_35528809699, pr_495299811313, pr_1836923626051734402040752929755907702404785496997550361937])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_468112449895548021548864710726149283478136440239246483382456856901748562723514088747358115401736810547301505840641041 : Nat.Prime 468112449895548021548864710726149283478136440239246483382456856901748562723514088747358115401736810547301505840641041 :=
  lucas_cert 468112449895548021548864710726149283478136440239246483382456856901748562723514088747358115401736810547301505840641041 3 49 [2, 2, 2, 2, 5, 509, 1187, 2032973, 103107203, 43433514867474352219, 1063766013041427965500453324498215395467333589192276427441394370045282255351]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_509, pr_1187, pr_2032973, pr_103107203, pr_43433514867474352219, pr_1063766013041427965500453324498215395467333589192276427441394370045282255351])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 : Nat.Prime 6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 :=
  lucas_cert 6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 3 66 [2, 3, 5, 5, 11, 17, 31, 41, 53, 131, 157, 521, 1613, 2731, 8191, 42641, 51481, 61681, 409891, 858001, 5746001, 7623851, 34110701, 308761441, 2400573761, 65427463921, 108140989558681, 145295143558111, 173308343918874810521923841]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_11, pr_17, pr_31, pr_41, pr_53, pr_131, pr_157, pr_521, pr_1613, pr_2731, pr_8191, pr_42641, pr_51481, pr_61681, pr_409891, pr_858001, pr_5746001, pr_7623851, pr_34110701, pr_308761441, pr_2400573761, pr_65427463921, pr_108140989558681, pr_145295143558111, pr_173308343918874810521923841])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro t ht hlt hto htp hmc
  have key : ∀ l : List ℕ, l.prod = 2 ^ (2 * t) - 1 → (∀ p ∈ l, p.Prime) →
      (∏ p ∈ l.toFinset, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
        (l.count p * t).descFactorial (j + 1) / (j + 1).factorial * (p ^ 2 - 1) ^ j)) %
          2 ^ min 16 (2 * t + 1) ≠ 1 →
      (let A := 2 ^ t - 1
      let B := (2 ^ t + 1) / 3
      let poly (p e r : ℕ) :=
        1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
      let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
      let r := (2 * t + 2) / 3
      product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
      (poly 3 t r * product A r * product B r) % 2 ^ (2 * t + 1) ≠ 1) := by
    intro l h1 h2 h3 _ _ _ _ _ hf
    exact absurd hf (filter_false t l h1 h2 h3)
  interval_cases t <;>
    first
    | (exfalso; revert hto; decide)
    | (exfalso; revert htp; norm_num; done)
    | skip
  · exact key [3, 3213684984979279, 12158987054135300783, 1873030665061080894263, 2049744746263568646584566175908385907415012329005298331, 357801561527383951750371336247776228772287580084037416747290336593974702826921943012497755232377, 4258599338755882853705022267394772292118428065125200532700547515369564538820068351214617555345713]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3213684984979279, pr_12158987054135300783, pr_1873030665061080894263, pr_2049744746263568646584566175908385907415012329005298331, pr_357801561527383951750371336247776228772287580084037416747290336593974702826921943012497755232377, pr_4258599338755882853705022267394772292118428065125200532700547515369564538820068351214617555345713])
      (by decide +kernel)
  · exact key [3, 1019, 12619129, 19089479845124902223, 647125715643884876759057, 1171175995519938934637486085538049, 10751168288022146026259956092344345159681167846281852853736470411971627982051345994439553634116438524169, 468112449895548021548864710726149283478136440239246483382456856901748562723514088747358115401736810547301505840641041]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_1019, pr_12619129, pr_19089479845124902223, pr_647125715643884876759057, pr_1171175995519938934637486085538049, pr_10751168288022146026259956092344345159681167846281852853736470411971627982051345994439553634116438524169, pr_468112449895548021548864710726149283478136440239246483382456856901748562723514088747358115401736810547301505840641041])
      (by decide +kernel)
  · exfalso
    apply hmc
    rw [show (2 : ℕ) ^ 521 - 1 = 6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151 by decide +kernel]
    exact pr_6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151
  · exact key [3, 36667531, 83207209, 129175771, 11694270587, 58052548129, 62802266052329939, 160188778313202118610543685368878688932828701136501444932217468039063, 171417691861249198128317096534322116476165056718630345094896620367860006486977101859504089, 544719662970007779805376120664747628742720078814297043502004257169059582129081332956507664967611]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_36667531, pr_83207209, pr_129175771, pr_11694270587, pr_58052548129, pr_62802266052329939, pr_160188778313202118610543685368878688932828701136501444932217468039063, pr_171417691861249198128317096534322116476165056718630345094896620367860006486977101859504089, pr_544719662970007779805376120664747628742720078814297043502004257169059582129081332956507664967611])
      (by decide +kernel)

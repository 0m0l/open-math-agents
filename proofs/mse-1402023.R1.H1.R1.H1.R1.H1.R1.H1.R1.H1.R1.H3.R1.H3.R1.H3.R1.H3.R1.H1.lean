import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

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

theorem pr_97 : Nat.Prime 97 := by norm_num

theorem pr_101 : Nat.Prime 101 := by norm_num

theorem pr_103 : Nat.Prime 103 := by norm_num

theorem pr_107 : Nat.Prime 107 := by norm_num

theorem pr_109 : Nat.Prime 109 := by norm_num

theorem pr_113 : Nat.Prime 113 := by norm_num

theorem pr_127 : Nat.Prime 127 := by norm_num

theorem pr_131 : Nat.Prime 131 := by norm_num

theorem pr_137 : Nat.Prime 137 := by norm_num

theorem pr_139 : Nat.Prime 139 := by norm_num

theorem pr_149 : Nat.Prime 149 := by norm_num

theorem pr_151 : Nat.Prime 151 := by norm_num

theorem pr_157 : Nat.Prime 157 := by norm_num

theorem pr_163 : Nat.Prime 163 := by norm_num

theorem pr_167 : Nat.Prime 167 := by norm_num

theorem pr_173 : Nat.Prime 173 := by norm_num

theorem pr_179 : Nat.Prime 179 := by norm_num

theorem pr_181 : Nat.Prime 181 := by norm_num

theorem pr_197 : Nat.Prime 197 := by norm_num

theorem pr_211 : Nat.Prime 211 := by norm_num

theorem pr_229 : Nat.Prime 229 := by norm_num

theorem pr_233 : Nat.Prime 233 := by norm_num

theorem pr_239 : Nat.Prime 239 := by norm_num

theorem pr_241 : Nat.Prime 241 := by norm_num

theorem pr_251 : Nat.Prime 251 := by norm_num

theorem pr_263 : Nat.Prime 263 := by norm_num

theorem pr_271 : Nat.Prime 271 := by norm_num

theorem pr_277 : Nat.Prime 277 := by norm_num

theorem pr_281 : Nat.Prime 281 := by norm_num

theorem pr_283 : Nat.Prime 283 := by norm_num

theorem pr_293 : Nat.Prime 293 := by norm_num

theorem pr_307 : Nat.Prime 307 := by norm_num

theorem pr_311 : Nat.Prime 311 := by norm_num

theorem pr_317 : Nat.Prime 317 := by norm_num

theorem pr_331 : Nat.Prime 331 := by norm_num

theorem pr_337 : Nat.Prime 337 := by norm_num

theorem pr_347 : Nat.Prime 347 := by norm_num

theorem pr_349 : Nat.Prime 349 := by norm_num

theorem pr_353 : Nat.Prime 353 := by norm_num

theorem pr_359 : Nat.Prime 359 := by norm_num

theorem pr_367 : Nat.Prime 367 := by norm_num

theorem pr_373 : Nat.Prime 373 := by norm_num

theorem pr_379 : Nat.Prime 379 := by norm_num

theorem pr_383 : Nat.Prime 383 := by norm_num

theorem pr_389 : Nat.Prime 389 := by norm_num

theorem pr_397 : Nat.Prime 397 := by norm_num

theorem pr_401 : Nat.Prime 401 := by norm_num

theorem pr_409 : Nat.Prime 409 := by norm_num

theorem pr_419 : Nat.Prime 419 := by norm_num

theorem pr_431 : Nat.Prime 431 := by norm_num

theorem pr_433 : Nat.Prime 433 := by norm_num

theorem pr_439 : Nat.Prime 439 := by norm_num

theorem pr_443 : Nat.Prime 443 := by norm_num

theorem pr_449 : Nat.Prime 449 := by norm_num

theorem pr_457 : Nat.Prime 457 := by norm_num

theorem pr_461 : Nat.Prime 461 := by norm_num

theorem pr_467 : Nat.Prime 467 := by norm_num

theorem pr_479 : Nat.Prime 479 := by norm_num

theorem pr_487 : Nat.Prime 487 := by norm_num

theorem pr_499 : Nat.Prime 499 := by norm_num

theorem pr_503 : Nat.Prime 503 := by norm_num

theorem pr_523 : Nat.Prime 523 := by norm_num

theorem pr_541 : Nat.Prime 541 := by norm_num

theorem pr_557 : Nat.Prime 557 := by norm_num

theorem pr_563 : Nat.Prime 563 := by norm_num

theorem pr_569 : Nat.Prime 569 := by norm_num

theorem pr_571 : Nat.Prime 571 := by norm_num

theorem pr_577 : Nat.Prime 577 := by norm_num

theorem pr_599 : Nat.Prime 599 := by norm_num

theorem pr_641 : Nat.Prime 641 := by norm_num

theorem pr_643 : Nat.Prime 643 := by norm_num

theorem pr_647 : Nat.Prime 647 := by norm_num

theorem pr_653 : Nat.Prime 653 := by norm_num

theorem pr_659 : Nat.Prime 659 := by norm_num

theorem pr_673 : Nat.Prime 673 := by norm_num

theorem pr_683 : Nat.Prime 683 := by norm_num

theorem pr_709 : Nat.Prime 709 := by norm_num

theorem pr_719 : Nat.Prime 719 := by norm_num

theorem pr_727 : Nat.Prime 727 := by norm_num

theorem pr_733 : Nat.Prime 733 := by norm_num

theorem pr_751 : Nat.Prime 751 := by norm_num

theorem pr_797 : Nat.Prime 797 := by norm_num

theorem pr_823 : Nat.Prime 823 := by norm_num

theorem pr_829 : Nat.Prime 829 := by norm_num

theorem pr_839 : Nat.Prime 839 := by norm_num

theorem pr_857 : Nat.Prime 857 := by norm_num

theorem pr_877 : Nat.Prime 877 := by norm_num

theorem pr_881 : Nat.Prime 881 := by norm_num

theorem pr_887 : Nat.Prime 887 := by norm_num

theorem pr_941 : Nat.Prime 941 := by norm_num

theorem pr_947 : Nat.Prime 947 := by norm_num

theorem pr_967 : Nat.Prime 967 := by norm_num

theorem pr_977 : Nat.Prime 977 := by norm_num

theorem pr_983 : Nat.Prime 983 := by norm_num

theorem pr_991 : Nat.Prime 991 := by norm_num

theorem pr_1009 : Nat.Prime 1009 := by norm_num

theorem pr_1013 : Nat.Prime 1013 := by norm_num

theorem pr_1021 : Nat.Prime 1021 := by norm_num

theorem pr_1031 : Nat.Prime 1031 := by norm_num

theorem pr_1033 : Nat.Prime 1033 := by norm_num

theorem pr_1109 : Nat.Prime 1109 := by norm_num

theorem pr_1123 : Nat.Prime 1123 := by norm_num

theorem pr_1163 : Nat.Prime 1163 := by norm_num

theorem pr_1181 : Nat.Prime 1181 := by norm_num

theorem pr_1217 : Nat.Prime 1217 := by norm_num

theorem pr_1231 : Nat.Prime 1231 := by norm_num

theorem pr_1279 : Nat.Prime 1279 := by norm_num

theorem pr_1303 : Nat.Prime 1303 := by norm_num

theorem pr_1319 : Nat.Prime 1319 := by norm_num

theorem pr_1361 : Nat.Prime 1361 := by norm_num

theorem pr_1381 : Nat.Prime 1381 := by norm_num

theorem pr_1409 : Nat.Prime 1409 := by norm_num

theorem pr_1423 : Nat.Prime 1423 := by norm_num

theorem pr_1429 : Nat.Prime 1429 := by norm_num

theorem pr_1489 : Nat.Prime 1489 := by norm_num

theorem pr_1543 : Nat.Prime 1543 := by norm_num

theorem pr_1549 : Nat.Prime 1549 := by norm_num

theorem pr_1567 : Nat.Prime 1567 := by norm_num

theorem pr_1571 : Nat.Prime 1571 := by norm_num

theorem pr_1579 : Nat.Prime 1579 := by norm_num

theorem pr_1601 : Nat.Prime 1601 := by norm_num

theorem pr_1619 : Nat.Prime 1619 := by norm_num

theorem pr_1621 : Nat.Prime 1621 := by norm_num

theorem pr_1693 : Nat.Prime 1693 := by norm_num

theorem pr_1709 : Nat.Prime 1709 := by norm_num

theorem pr_1733 : Nat.Prime 1733 := by norm_num

theorem pr_1871 : Nat.Prime 1871 := by norm_num

theorem pr_1877 : Nat.Prime 1877 := by norm_num

theorem pr_1973 : Nat.Prime 1973 := by norm_num

theorem pr_1979 : Nat.Prime 1979 := by norm_num

theorem pr_1987 : Nat.Prime 1987 := by norm_num

theorem pr_1999 : Nat.Prime 1999 := by norm_num

theorem pr_2029 : Nat.Prime 2029 := by norm_num

theorem pr_2053 : Nat.Prime 2053 := by norm_num

theorem pr_2081 : Nat.Prime 2081 := by norm_num

theorem pr_2161 : Nat.Prime 2161 := by norm_num

theorem pr_2203 : Nat.Prime 2203 := by norm_num

theorem pr_2239 : Nat.Prime 2239 := by norm_num

theorem pr_2341 : Nat.Prime 2341 := by norm_num

theorem pr_2383 : Nat.Prime 2383 := by norm_num

theorem pr_2399 : Nat.Prime 2399 := by norm_num

theorem pr_2411 : Nat.Prime 2411 := by norm_num

theorem pr_2441 : Nat.Prime 2441 := by norm_num

theorem pr_2503 : Nat.Prime 2503 := by norm_num

theorem pr_2521 : Nat.Prime 2521 := by norm_num

theorem pr_2543 : Nat.Prime 2543 := by norm_num

theorem pr_2657 : Nat.Prime 2657 := by norm_num

theorem pr_2699 : Nat.Prime 2699 := by norm_num

theorem pr_2767 : Nat.Prime 2767 := by norm_num

theorem pr_3019 : Nat.Prime 3019 := by norm_num

theorem pr_3079 : Nat.Prime 3079 := by norm_num

theorem pr_3137 : Nat.Prime 3137 := by norm_num

theorem pr_3221 : Nat.Prime 3221 := by norm_num

theorem pr_3229 : Nat.Prime 3229 := by norm_num

theorem pr_3361 : Nat.Prime 3361 := by norm_num

theorem pr_3529 : Nat.Prime 3529 := by norm_num

theorem pr_3583 : Nat.Prime 3583 := by norm_num

theorem pr_3769 : Nat.Prime 3769 := by norm_num

theorem pr_3863 : Nat.Prime 3863 := by norm_num

theorem pr_4003 : Nat.Prime 4003 := by norm_num

theorem pr_4051 : Nat.Prime 4051 := by norm_num

theorem pr_4073 : Nat.Prime 4073 := by norm_num

theorem pr_4261 : Nat.Prime 4261 := by norm_num

theorem pr_4703 : Nat.Prime 4703 := by norm_num

theorem pr_4933 : Nat.Prime 4933 := by norm_num

theorem pr_4957 : Nat.Prime 4957 := by norm_num

theorem pr_5237 : Nat.Prime 5237 := by norm_num

theorem pr_5347 : Nat.Prime 5347 := by norm_num

theorem pr_5483 : Nat.Prime 5483 := by norm_num

theorem pr_5591 : Nat.Prime 5591 := by norm_num

theorem pr_5623 : Nat.Prime 5623 := by norm_num

theorem pr_5693 : Nat.Prime 5693 := by norm_num

theorem pr_5791 : Nat.Prime 5791 := by norm_num

theorem pr_6121 : Nat.Prime 6121 := by norm_num

theorem pr_6329 : Nat.Prime 6329 := by norm_num

theorem pr_6353 : Nat.Prime 6353 := by norm_num

theorem pr_6451 : Nat.Prime 6451 := by norm_num

theorem pr_6551 : Nat.Prime 6551 := by norm_num

theorem pr_7211 : Nat.Prime 7211 := by norm_num

theorem pr_7243 : Nat.Prime 7243 := by norm_num

theorem pr_7621 : Nat.Prime 7621 := by norm_num

theorem pr_7817 : Nat.Prime 7817 := by norm_num

theorem pr_7841 : Nat.Prime 7841 := by norm_num

theorem pr_8111 : Nat.Prime 8111 := by norm_num

theorem pr_8231 : Nat.Prime 8231 := by norm_num

theorem pr_8263 : Nat.Prime 8263 := by norm_num

theorem pr_8419 : Nat.Prime 8419 := by norm_num

theorem pr_8431 : Nat.Prime 8431 := by norm_num

theorem pr_8627 : Nat.Prime 8627 := by norm_num

theorem pr_9029 : Nat.Prime 9029 := by norm_num

theorem pr_9467 : Nat.Prime 9467 := by norm_num

theorem pr_9629 : Nat.Prime 9629 := by norm_num

theorem pr_10601 : Nat.Prime 10601 :=
  lucas_cert 10601 3 2 [2, 2, 2, 5, 5, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10651 : Nat.Prime 10651 :=
  lucas_cert 10651 7 2 [2, 3, 5, 5, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11173 : Nat.Prime 11173 :=
  lucas_cert 11173 5 2 [2, 2, 3, 7, 7, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_7, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11743 : Nat.Prime 11743 :=
  lucas_cert 11743 3 2 [2, 3, 19, 103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11981 : Nat.Prime 11981 :=
  lucas_cert 11981 2 2 [2, 2, 5, 599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12433 : Nat.Prime 12433 :=
  lucas_cert 12433 13 2 [2, 2, 2, 2, 3, 7, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12479 : Nat.Prime 12479 :=
  lucas_cert 12479 23 2 [2, 17, 367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12637 : Nat.Prime 12637 :=
  lucas_cert 12637 2 2 [2, 2, 3, 3, 3, 3, 3, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12659 : Nat.Prime 12659 :=
  lucas_cert 12659 2 2 [2, 6329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_6329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12821 : Nat.Prime 12821 :=
  lucas_cert 12821 2 2 [2, 2, 5, 641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13313 : Nat.Prime 13313 :=
  lucas_cert 13313 3 2 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13499 : Nat.Prime 13499 :=
  lucas_cert 13499 6 2 [2, 17, 397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13669 : Nat.Prime 13669 :=
  lucas_cert 13669 6 2 [2, 2, 3, 17, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_17, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14153 : Nat.Prime 14153 :=
  lucas_cert 14153 3 2 [2, 2, 2, 29, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_29, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14423 : Nat.Prime 14423 :=
  lucas_cert 14423 5 2 [2, 7211]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_7211])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14519 : Nat.Prime 14519 :=
  lucas_cert 14519 13 2 [2, 7, 17, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_17, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15121 : Nat.Prime 15121 :=
  lucas_cert 15121 11 2 [2, 2, 2, 2, 3, 3, 3, 5, 7]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_7])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15473 : Nat.Prime 15473 :=
  lucas_cert 15473 3 2 [2, 2, 2, 2, 967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15791 : Nat.Prime 15791 :=
  lucas_cert 15791 29 2 [2, 5, 1579]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_1579])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16087 : Nat.Prime 16087 :=
  lucas_cert 16087 5 2 [2, 3, 7, 383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16573 : Nat.Prime 16573 :=
  lucas_cert 16573 2 2 [2, 2, 3, 1381]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1381])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17077 : Nat.Prime 17077 :=
  lucas_cert 17077 2 2 [2, 2, 3, 1423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19819 : Nat.Prime 19819 :=
  lucas_cert 19819 3 2 [2, 3, 3, 3, 367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19867 : Nat.Prime 19867 :=
  lucas_cert 19867 2 2 [2, 3, 7, 11, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20287 : Nat.Prime 20287 :=
  lucas_cert 20287 5 2 [2, 3, 3, 7, 7, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_7, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20357 : Nat.Prime 20357 :=
  lucas_cert 20357 2 2 [2, 2, 7, 727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20407 : Nat.Prime 20407 :=
  lucas_cert 20407 5 2 [2, 3, 19, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21101 : Nat.Prime 21101 :=
  lucas_cert 21101 2 2 [2, 2, 5, 5, 211]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_211])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22453 : Nat.Prime 22453 :=
  lucas_cert 22453 5 2 [2, 2, 3, 1871]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1871])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23041 : Nat.Prime 23041 :=
  lucas_cert 23041 11 2 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23081 : Nat.Prime 23081 :=
  lucas_cert 23081 3 2 [2, 2, 2, 5, 577]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_577])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23677 : Nat.Prime 23677 :=
  lucas_cert 23677 5 2 [2, 2, 3, 1973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23761 : Nat.Prime 23761 :=
  lucas_cert 23761 7 2 [2, 2, 2, 2, 3, 3, 3, 5, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23893 : Nat.Prime 23893 :=
  lucas_cert 23893 5 2 [2, 2, 3, 11, 181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24019 : Nat.Prime 24019 :=
  lucas_cert 24019 2 2 [2, 3, 4003]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_4003])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24379 : Nat.Prime 24379 :=
  lucas_cert 24379 2 2 [2, 3, 17, 239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25633 : Nat.Prime 25633 :=
  lucas_cert 25633 5 2 [2, 2, 2, 2, 2, 3, 3, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26627 : Nat.Prime 26627 :=
  lucas_cert 26627 2 2 [2, 13313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_13313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26849 : Nat.Prime 26849 :=
  lucas_cert 26849 3 2 [2, 2, 2, 2, 2, 839]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_839])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27437 : Nat.Prime 27437 :=
  lucas_cert 27437 2 2 [2, 2, 19, 19, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_19, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28307 : Nat.Prime 28307 :=
  lucas_cert 28307 2 2 [2, 14153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_14153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28859 : Nat.Prime 28859 :=
  lucas_cert 28859 2 2 [2, 47, 307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_47, pr_307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29327 : Nat.Prime 29327 :=
  lucas_cert 29327 5 2 [2, 11, 31, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_31, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33053 : Nat.Prime 33053 :=
  lucas_cert 33053 2 2 [2, 2, 8263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_8263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33461 : Nat.Prime 33461 :=
  lucas_cert 33461 3 2 [2, 2, 5, 7, 239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33547 : Nat.Prime 33547 :=
  lucas_cert 33547 2 2 [2, 3, 5591]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5591])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36457 : Nat.Prime 36457 :=
  lucas_cert 36457 5 2 [2, 2, 2, 3, 7, 7, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38707 : Nat.Prime 38707 :=
  lucas_cert 38707 2 2 [2, 3, 6451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_6451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38971 : Nat.Prime 38971 :=
  lucas_cert 38971 2 2 [2, 3, 3, 5, 433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39371 : Nat.Prime 39371 :=
  lucas_cert 39371 2 2 [2, 5, 31, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_31, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39607 : Nat.Prime 39607 :=
  lucas_cert 39607 3 2 [2, 3, 7, 23, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_23, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48221 : Nat.Prime 48221 :=
  lucas_cert 48221 2 2 [2, 2, 5, 2411]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_2411])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50023 : Nat.Prime 50023 :=
  lucas_cert 50023 3 2 [2, 3, 3, 7, 397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52121 : Nat.Prime 52121 :=
  lucas_cert 52121 3 2 [2, 2, 2, 5, 1303]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_1303])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53093 : Nat.Prime 53093 :=
  lucas_cert 53093 2 2 [2, 2, 13, 1021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_1021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53993 : Nat.Prime 53993 :=
  lucas_cert 53993 3 2 [2, 2, 2, 17, 397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54217 : Nat.Prime 54217 :=
  lucas_cert 54217 5 2 [2, 2, 2, 3, 3, 3, 251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54319 : Nat.Prime 54319 :=
  lucas_cert 54319 3 2 [2, 3, 11, 823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57719 : Nat.Prime 57719 :=
  lucas_cert 57719 7 2 [2, 28859]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_28859])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_60343 : Nat.Prime 60343 :=
  lucas_cert 60343 3 2 [2, 3, 89, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_89, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_60427 : Nat.Prime 60427 :=
  lucas_cert 60427 3 2 [2, 3, 3, 3, 3, 373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_60457 : Nat.Prime 60457 :=
  lucas_cert 60457 13 2 [2, 2, 2, 3, 11, 229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_63907 : Nat.Prime 63907 :=
  lucas_cert 63907 2 2 [2, 3, 10651]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_10651])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_64301 : Nat.Prime 64301 :=
  lucas_cert 64301 2 2 [2, 2, 5, 5, 643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65111 : Nat.Prime 65111 :=
  lucas_cert 65111 7 2 [2, 5, 17, 383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65843 : Nat.Prime 65843 :=
  lucas_cert 65843 2 3 [2, 7, 4703]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_4703])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_66923 : Nat.Prime 66923 :=
  lucas_cert 66923 2 3 [2, 33461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_33461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_69383 : Nat.Prime 69383 :=
  lucas_cert 69383 5 3 [2, 113, 307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_113, pr_307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_73681 : Nat.Prime 73681 :=
  lucas_cert 73681 14 3 [2, 2, 2, 2, 3, 5, 307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_80209 : Nat.Prime 80209 :=
  lucas_cert 80209 14 3 [2, 2, 2, 2, 3, 3, 557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_81097 : Nat.Prime 81097 :=
  lucas_cert 81097 5 3 [2, 2, 2, 3, 31, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_31, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_81629 : Nat.Prime 81629 :=
  lucas_cert 81629 2 3 [2, 2, 20407]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_20407])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_82903 : Nat.Prime 82903 :=
  lucas_cert 82903 3 3 [2, 3, 41, 337]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_41, pr_337])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_84697 : Nat.Prime 84697 :=
  lucas_cert 84697 11 3 [2, 2, 2, 3, 3529]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3529])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86441 : Nat.Prime 86441 :=
  lucas_cert 86441 3 3 [2, 2, 2, 5, 2161]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_2161])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86539 : Nat.Prime 86539 :=
  lucas_cert 86539 3 3 [2, 3, 14423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_14423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_87359 : Nat.Prime 87359 :=
  lucas_cert 87359 19 3 [2, 31, 1409]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_31, pr_1409])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_94747 : Nat.Prime 94747 :=
  lucas_cert 94747 2 3 [2, 3, 15791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_15791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_98737 : Nat.Prime 98737 :=
  lucas_cert 98737 5 3 [2, 2, 2, 2, 3, 11, 11, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_11, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_99439 : Nat.Prime 99439 :=
  lucas_cert 99439 3 3 [2, 3, 16573]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_16573])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106187 : Nat.Prime 106187 :=
  lucas_cert 106187 2 3 [2, 53093]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_53093])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106291 : Nat.Prime 106291 :=
  lucas_cert 106291 2 3 [2, 3, 3, 5, 1181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_1181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_114479 : Nat.Prime 114479 :=
  lucas_cert 114479 7 3 [2, 7, 13, 17, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13, pr_17, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_129401 : Nat.Prime 129401 :=
  lucas_cert 129401 3 3 [2, 2, 2, 5, 5, 647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_148711 : Nat.Prime 148711 :=
  lucas_cert 148711 15 3 [2, 3, 5, 4957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_4957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_149057 : Nat.Prime 149057 :=
  lucas_cert 149057 3 3 [2, 2, 2, 2, 2, 2, 17, 137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_17, pr_137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_150791 : Nat.Prime 150791 :=
  lucas_cert 150791 7 3 [2, 5, 17, 887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_151909 : Nat.Prime 151909 :=
  lucas_cert 151909 2 3 [2, 2, 3, 12659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_12659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_159403 : Nat.Prime 159403 :=
  lucas_cert 159403 5 3 [2, 3, 31, 857]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_857])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_161149 : Nat.Prime 161149 :=
  lucas_cert 161149 2 3 [2, 2, 3, 13, 1033]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_13, pr_1033])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_171263 : Nat.Prime 171263 :=
  lucas_cert 171263 5 3 [2, 7, 13, 941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13, pr_941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_175963 : Nat.Prime 175963 :=
  lucas_cert 175963 2 3 [2, 3, 29327]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_29327])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_178643 : Nat.Prime 178643 :=
  lucas_cert 178643 2 3 [2, 179, 499]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_179, pr_499])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_178831 : Nat.Prime 178831 :=
  lucas_cert 178831 6 3 [2, 3, 3, 5, 1987]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_1987])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_192581 : Nat.Prime 192581 :=
  lucas_cert 192581 3 3 [2, 2, 5, 9629]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_9629])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_202471 : Nat.Prime 202471 :=
  lucas_cert 202471 15 3 [2, 3, 5, 17, 397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_244381 : Nat.Prime 244381 :=
  lucas_cert 244381 13 3 [2, 2, 3, 5, 4073]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_4073])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_254021 : Nat.Prime 254021 :=
  lucas_cert 254021 2 3 [2, 2, 5, 13, 977]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_13, pr_977])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_277427 : Nat.Prime 277427 :=
  lucas_cert 277427 2 3 [2, 23, 37, 163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_37, pr_163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_295769 : Nat.Prime 295769 :=
  lucas_cert 295769 3 3 [2, 2, 2, 11, 3361]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_3361])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_303341 : Nat.Prime 303341 :=
  lucas_cert 303341 2 3 [2, 2, 5, 29, 523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_29, pr_523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_312779 : Nat.Prime 312779 :=
  lucas_cert 312779 2 3 [2, 19, 8231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_8231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_320293 : Nat.Prime 320293 :=
  lucas_cert 320293 11 3 [2, 2, 3, 3, 7, 31, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_7, pr_31, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_321571 : Nat.Prime 321571 :=
  lucas_cert 321571 3 3 [2, 3, 3, 3, 3, 5, 397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_323801 : Nat.Prime 323801 :=
  lucas_cert 323801 3 3 [2, 2, 2, 5, 5, 1619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_1619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_338431 : Nat.Prime 338431 :=
  lucas_cert 338431 3 3 [2, 3, 5, 29, 389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_29, pr_389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_342527 : Nat.Prime 342527 :=
  lucas_cert 342527 5 3 [2, 171263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_171263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_374399 : Nat.Prime 374399 :=
  lucas_cert 374399 7 3 [2, 131, 1429]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_131, pr_1429])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_382709 : Nat.Prime 382709 :=
  lucas_cert 382709 2 3 [2, 2, 241, 397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_241, pr_397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_401539 : Nat.Prime 401539 :=
  lucas_cert 401539 3 3 [2, 3, 66923]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_66923])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_423281 : Nat.Prime 423281 :=
  lucas_cert 423281 3 3 [2, 2, 2, 2, 5, 11, 13, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_11, pr_13, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_431833 : Nat.Prime 431833 :=
  lucas_cert 431833 5 3 [2, 2, 2, 3, 19, 947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_19, pr_947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_446921 : Nat.Prime 446921 :=
  lucas_cert 446921 3 3 [2, 2, 2, 5, 11173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_11173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_476401 : Nat.Prime 476401 :=
  lucas_cert 476401 17 3 [2, 2, 2, 2, 3, 5, 5, 397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_481693 : Nat.Prime 481693 :=
  lucas_cert 481693 2 3 [2, 2, 3, 137, 293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_137, pr_293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_486583 : Nat.Prime 486583 :=
  lucas_cert 486583 3 3 [2, 3, 81097]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_81097])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_510157 : Nat.Prime 510157 :=
  lucas_cert 510157 2 3 [2, 2, 3, 3, 37, 383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_37, pr_383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_600109 : Nat.Prime 600109 :=
  lucas_cert 600109 7 3 [2, 2, 3, 43, 1163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_43, pr_1163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_603563 : Nat.Prime 603563 :=
  lucas_cert 603563 2 3 [2, 307, 983]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_307, pr_983])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_645149 : Nat.Prime 645149 :=
  lucas_cert 645149 2 3 [2, 2, 7, 23041]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_23041])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_661061 : Nat.Prime 661061 :=
  lucas_cert 661061 2 3 [2, 2, 5, 33053]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_33053])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_678599 : Nat.Prime 678599 :=
  lucas_cert 678599 11 3 [2, 139, 2441]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_139, pr_2441])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_688561 : Nat.Prime 688561 :=
  lucas_cert 688561 7 3 [2, 2, 2, 2, 3, 5, 19, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_19, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_696929 : Nat.Prime 696929 :=
  lucas_cert 696929 3 3 [2, 2, 2, 2, 2, 29, 751]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_29, pr_751])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_827447 : Nat.Prime 827447 :=
  lucas_cert 827447 5 3 [2, 79, 5237]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_79, pr_5237])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_832969 : Nat.Prime 832969 :=
  lucas_cert 832969 13 3 [2, 2, 2, 3, 3, 23, 503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_23, pr_503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_846563 : Nat.Prime 846563 :=
  lucas_cert 846563 2 3 [2, 423281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_423281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_855397 : Nat.Prime 855397 :=
  lucas_cert 855397 2 3 [2, 2, 3, 3, 23761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_23761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_855857 : Nat.Prime 855857 :=
  lucas_cert 855857 3 3 [2, 2, 2, 2, 149, 359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_149, pr_359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_931921 : Nat.Prime 931921 :=
  lucas_cert 931921 47 3 [2, 2, 2, 2, 3, 5, 11, 353]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_11, pr_353])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_979549 : Nat.Prime 979549 :=
  lucas_cert 979549 2 3 [2, 2, 3, 81629]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_81629])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_994391 : Nat.Prime 994391 :=
  lucas_cert 994391 13 3 [2, 5, 99439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_99439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1003241 : Nat.Prime 1003241 :=
  lucas_cert 1003241 3 3 [2, 2, 2, 5, 7, 3583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_7, pr_3583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1290299 : Nat.Prime 1290299 :=
  lucas_cert 1290299 2 3 [2, 645149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_645149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1325771 : Nat.Prime 1325771 :=
  lucas_cert 1325771 2 3 [2, 5, 233, 569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_233, pr_569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1326449 : Nat.Prime 1326449 :=
  lucas_cert 1326449 3 3 [2, 2, 2, 2, 82903]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_82903])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1393103 : Nat.Prime 1393103 :=
  lucas_cert 1393103 5 3 [2, 29, 24019]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_24019])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1440847 : Nat.Prime 1440847 :=
  lucas_cert 1440847 17 3 [2, 3, 3, 11, 19, 383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_19, pr_383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1602827 : Nat.Prime 1602827 :=
  lucas_cert 1602827 2 3 [2, 53, 15121]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_53, pr_15121])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1664563 : Nat.Prime 1664563 :=
  lucas_cert 1664563 3 3 [2, 3, 277427]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_277427])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1678231 : Nat.Prime 1678231 :=
  lucas_cert 1678231 12 3 [2, 3, 3, 5, 29, 643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_29, pr_643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1926773 : Nat.Prime 1926773 :=
  lucas_cert 1926773 2 3 [2, 2, 481693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_481693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2038373 : Nat.Prime 2038373 :=
  lucas_cert 2038373 2 3 [2, 2, 7, 43, 1693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_43, pr_1693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2163653 : Nat.Prime 2163653 :=
  lucas_cert 2163653 2 3 [2, 2, 41, 79, 167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_41, pr_79, pr_167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2172761 : Nat.Prime 2172761 :=
  lucas_cert 2172761 3 3 [2, 2, 2, 5, 54319]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_54319])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2223187 : Nat.Prime 2223187 :=
  lucas_cert 2223187 2 3 [2, 3, 7, 43, 1231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_43, pr_1231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2478703 : Nat.Prime 2478703 :=
  lucas_cert 2478703 5 3 [2, 3, 17, 19, 1279]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_19, pr_1279])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2810257 : Nat.Prime 2810257 :=
  lucas_cert 2810257 5 3 [2, 2, 2, 2, 3, 127, 461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_127, pr_461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4021751 : Nat.Prime 4021751 :=
  lucas_cert 4021751 13 3 [2, 5, 5, 5, 16087]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_16087])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4035107 : Nat.Prime 4035107 :=
  lucas_cert 4035107 2 3 [2, 19, 106187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_106187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4706591 : Nat.Prime 4706591 :=
  lucas_cert 4706591 7 3 [2, 5, 7, 71, 947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_71, pr_947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4846339 : Nat.Prime 4846339 :=
  lucas_cert 4846339 2 3 [2, 3, 3, 3, 7, 12821]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_12821])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4925419 : Nat.Prime 4925419 :=
  lucas_cert 4925419 2 3 [2, 3, 29, 28307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_29, pr_28307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5024009 : Nat.Prime 5024009 :=
  lucas_cert 5024009 3 3 [2, 2, 2, 11, 37, 1543]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_37, pr_1543])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5495387 : Nat.Prime 5495387 :=
  lucas_cert 5495387 2 3 [2, 13, 17, 12433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_17, pr_12433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5748167 : Nat.Prime 5748167 :=
  lucas_cert 5748167 5 3 [2, 73, 39371]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_73, pr_39371])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5877983 : Nat.Prime 5877983 :=
  lucas_cert 5877983 5 3 [2, 11, 397, 673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_397, pr_673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7912547 : Nat.Prime 7912547 :=
  lucas_cert 7912547 2 3 [2, 1489, 2657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_1489, pr_2657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8498143 : Nat.Prime 8498143 :=
  lucas_cert 8498143 5 3 [2, 3, 3, 3, 241, 653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_241, pr_653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8892749 : Nat.Prime 8892749 :=
  lucas_cert 8892749 2 3 [2, 2, 2223187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2223187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9068551 : Nat.Prime 9068551 :=
  lucas_cert 9068551 6 3 [2, 3, 5, 5, 60457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_60457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9266197 : Nat.Prime 9266197 :=
  lucas_cert 9266197 2 3 [2, 2, 3, 29, 26627]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_29, pr_26627])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9947207 : Nat.Prime 9947207 :=
  lucas_cert 9947207 5 3 [2, 79, 157, 401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_79, pr_157, pr_401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10048019 : Nat.Prime 10048019 :=
  lucas_cert 10048019 2 3 [2, 5024009]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_5024009])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15538661 : Nat.Prime 15538661 :=
  lucas_cert 15538661 2 3 [2, 2, 5, 347, 2239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_347, pr_2239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17414009 : Nat.Prime 17414009 :=
  lucas_cert 17414009 3 4 [2, 2, 2, 397, 5483]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_397, pr_5483])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17785499 : Nat.Prime 17785499 :=
  lucas_cert 17785499 2 4 [2, 8892749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_8892749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19221607 : Nat.Prime 19221607 :=
  lucas_cert 19221607 5 4 [2, 3, 3, 23, 29, 1601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_23, pr_29, pr_1601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21726121 : Nat.Prime 21726121 :=
  lucas_cert 21726121 11 4 [2, 2, 2, 3, 5, 13, 19, 733]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_13, pr_19, pr_733])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23725283 : Nat.Prime 23725283 :=
  lucas_cert 23725283 2 4 [2, 7, 23, 73681]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_23, pr_73681])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24200861 : Nat.Prime 24200861 :=
  lucas_cert 24200861 2 4 [2, 2, 5, 17, 17, 53, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_17, pr_17, pr_53, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25569151 : Nat.Prime 25569151 :=
  lucas_cert 25569151 3 4 [2, 3, 5, 5, 373, 457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_373, pr_457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26417693 : Nat.Prime 26417693 :=
  lucas_cert 26417693 2 4 [2, 2, 7, 89, 10601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_89, pr_10601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28438247 : Nat.Prime 28438247 :=
  lucas_cert 28438247 5 4 [2, 17, 107, 7817]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_107, pr_7817])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29197247 : Nat.Prime 29197247 :=
  lucas_cert 29197247 5 4 [2, 13, 47, 23893]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_47, pr_23893])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37064789 : Nat.Prime 37064789 :=
  lucas_cert 37064789 2 4 [2, 2, 9266197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_9266197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37652729 : Nat.Prime 37652729 :=
  lucas_cert 37652729 3 4 [2, 2, 2, 4706591]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_4706591])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38123159 : Nat.Prime 38123159 :=
  lucas_cert 38123159 7 4 [2, 19, 1003241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_1003241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_47450567 : Nat.Prime 47450567 :=
  lucas_cert 47450567 5 4 [2, 23725283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_23725283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50008943 : Nat.Prime 50008943 :=
  lucas_cert 50008943 5 4 [2, 73, 342527]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_73, pr_342527])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51791041 : Nat.Prime 51791041 :=
  lucas_cert 51791041 37 4 [2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 7, 367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_7, pr_7, pr_367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55470463 : Nat.Prime 55470463 :=
  lucas_cert 55470463 3 4 [2, 3, 19, 486583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_486583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55803211 : Nat.Prime 55803211 :=
  lucas_cert 55803211 12 4 [2, 3, 5, 991, 1877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_991, pr_1877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_56478911 : Nat.Prime 56478911 :=
  lucas_cert 56478911 11 4 [2, 5, 389, 14519]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_389, pr_14519])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_72391519 : Nat.Prime 72391519 :=
  lucas_cert 72391519 3 4 [2, 3, 3, 4021751]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_4021751])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_75190217 : Nat.Prime 75190217 :=
  lucas_cert 75190217 3 4 [2, 2, 2, 37, 254021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_37, pr_254021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_76246319 : Nat.Prime 76246319 :=
  lucas_cert 76246319 7 4 [2, 38123159]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_38123159])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_83257871 : Nat.Prime 83257871 :=
  lucas_cert 83257871 7 4 [2, 5, 709, 11743]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_709, pr_11743])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_91870409 : Nat.Prime 91870409 :=
  lucas_cert 91870409 3 4 [2, 2, 2, 7, 37, 101, 439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_37, pr_101, pr_439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_93231967 : Nat.Prime 93231967 :=
  lucas_cert 93231967 3 4 [2, 3, 15538661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_15538661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_100017887 : Nat.Prime 100017887 :=
  lucas_cert 100017887 5 4 [2, 50008943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_50008943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_120444451 : Nat.Prime 120444451 :=
  lucas_cert 120444451 15 4 [2, 3, 5, 5, 7, 7, 7, 2341]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_7, pr_7, pr_7, pr_2341])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_124094549 : Nat.Prime 124094549 :=
  lucas_cert 124094549 2 4 [2, 2, 19, 331, 4933]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_331, pr_4933])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_130356727 : Nat.Prime 130356727 :=
  lucas_cert 130356727 3 4 [2, 3, 21726121]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_21726121])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_132235403 : Nat.Prime 132235403 :=
  lucas_cert 132235403 2 4 [2, 13, 13, 19, 59, 349]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_13, pr_19, pr_59, pr_349])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_144433171 : Nat.Prime 144433171 :=
  lucas_cert 144433171 7 4 [2, 3, 3, 5, 7, 71, 3229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_71, pr_3229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_154133359 : Nat.Prime 154133359 :=
  lucas_cert 154133359 3 4 [2, 3, 19, 431, 3137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_431, pr_3137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_154799371 : Nat.Prime 154799371 :=
  lucas_cert 154799371 2 4 [2, 3, 3, 3, 5, 11, 52121]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_11, pr_52121])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_166669457 : Nat.Prime 166669457 :=
  lucas_cert 166669457 3 4 [2, 2, 2, 2, 163, 63907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_163, pr_63907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_197113801 : Nat.Prime 197113801 :=
  lucas_cert 197113801 14 4 [2, 2, 2, 3, 5, 5, 13, 37, 683]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_13, pr_37, pr_683])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_201885847 : Nat.Prime 201885847 :=
  lucas_cert 201885847 3 4 [2, 3, 17, 59, 33547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_59, pr_33547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_256395049 : Nat.Prime 256395049 :=
  lucas_cert 256395049 17 4 [2, 2, 2, 3, 7, 7, 13, 31, 541]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_13, pr_31, pr_541])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_261702307 : Nat.Prime 261702307 :=
  lucas_cert 261702307 5 4 [2, 3, 3, 3, 4846339]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_4846339])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_263962063 : Nat.Prime 263962063 :=
  lucas_cert 263962063 3 4 [2, 3, 3, 7, 13, 161149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_13, pr_161149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_287818499 : Nat.Prime 287818499 :=
  lucas_cert 287818499 2 4 [2, 11, 19, 688561]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_19, pr_688561])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_289362433 : Nat.Prime 289362433 :=
  lucas_cert 289362433 10 4 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 31, 59, 103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_31, pr_59, pr_103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_312316579 : Nat.Prime 312316579 :=
  lucas_cert 312316579 2 4 [2, 3, 3, 7, 2478703]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_2478703])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_317012317 : Nat.Prime 317012317 :=
  lucas_cert 317012317 5 4 [2, 2, 3, 26417693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_26417693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_323335919 : Nat.Prime 323335919 :=
  lucas_cert 323335919 7 4 [2, 9467, 17077]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_9467, pr_17077])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_378764059 : Nat.Prime 378764059 :=
  lucas_cert 378764059 11 4 [2, 3, 353, 178831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_353, pr_178831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_505568951 : Nat.Prime 505568951 :=
  lucas_cert 505568951 58 4 [2, 5, 5, 17, 41, 89, 163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_17, pr_41, pr_89, pr_163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_778165529 : Nat.Prime 778165529 :=
  lucas_cert 778165529 3 4 [2, 2, 2, 7, 359, 38707]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_359, pr_38707])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_790943663 : Nat.Prime 790943663 :=
  lucas_cert 790943663 5 4 [2, 659, 600109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_659, pr_600109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_922838687 : Nat.Prime 922838687 :=
  lucas_cert 922838687 5 4 [2, 7, 11, 11, 89, 6121]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_11, pr_89, pr_6121])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1002640523 : Nat.Prime 1002640523 :=
  lucas_cert 1002640523 2 4 [2, 13, 103, 374399]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_103, pr_374399])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1046809229 : Nat.Prime 1046809229 :=
  lucas_cert 1046809229 2 4 [2, 2, 261702307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_261702307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1154257183 : Nat.Prime 1154257183 :=
  lucas_cert 1154257183 3 4 [2, 3, 3, 3, 13, 19, 86539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_13, pr_19, pr_86539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1164598319 : Nat.Prime 1164598319 :=
  lucas_cert 1164598319 11 4 [2, 13, 281, 159403]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_281, pr_159403])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1425149569 : Nat.Prime 1425149569 :=
  lucas_cert 1425149569 11 4 [2, 2, 2, 2, 2, 2, 2, 3, 3, 19, 65111]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_19, pr_65111])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1581887327 : Nat.Prime 1581887327 :=
  lucas_cert 1581887327 5 4 [2, 790943663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_790943663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1665157421 : Nat.Prime 1665157421 :=
  lucas_cert 1665157421 3 4 [2, 2, 5, 83257871]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_83257871])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2508718931 : Nat.Prime 2508718931 :=
  lucas_cert 2508718931 2 4 [2, 5, 109, 1163, 1979]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_109, pr_1163, pr_1979])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3215302751 : Nat.Prime 3215302751 :=
  lucas_cert 3215302751 11 4 [2, 5, 5, 5, 11, 11, 106291]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_11, pr_11, pr_106291])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3330314843 : Nat.Prime 3330314843 :=
  lucas_cert 3330314843 2 4 [2, 1665157421]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_1665157421])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3356350813 : Nat.Prime 3356350813 :=
  lucas_cert 3356350813 2 4 [2, 2, 3, 3, 93231967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_93231967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3536450843 : Nat.Prime 3536450843 :=
  lucas_cert 3536450843 5 4 [2, 359, 4925419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_359, pr_4925419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4643981131 : Nat.Prime 4643981131 :=
  lucas_cert 4643981131 2 5 [2, 3, 5, 154799371]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_154799371])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4765678679 : Nat.Prime 4765678679 :=
  lucas_cert 4765678679 11 5 [2, 389, 2029, 3019]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_389, pr_2029, pr_3019])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5477933693 : Nat.Prime 5477933693 :=
  lucas_cert 5477933693 3 5 [2, 2, 7, 11, 17785499]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_11, pr_17785499])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5640691079 : Nat.Prime 5640691079 :=
  lucas_cert 5640691079 7 5 [2, 11, 256395049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_256395049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6066827413 : Nat.Prime 6066827413 :=
  lucas_cert 6066827413 5 5 [2, 2, 3, 505568951]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_505568951])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7435494593 : Nat.Prime 7435494593 :=
  lucas_cert 7435494593 3 5 [2, 2, 2, 2, 2, 2, 383, 303341]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_383, pr_303341])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8373791011 : Nat.Prime 8373791011 :=
  lucas_cert 8373791011 2 5 [2, 3, 5, 13, 23, 467, 1999]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_13, pr_23, pr_467, pr_1999])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9700077571 : Nat.Prime 9700077571 :=
  lucas_cert 9700077571 10 5 [2, 3, 5, 323335919]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_323335919])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10219797293 : Nat.Prime 10219797293 :=
  lucas_cert 10219797293 2 5 [2, 2, 19, 53, 113, 22453]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_53, pr_113, pr_22453])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11281382159 : Nat.Prime 11281382159 :=
  lucas_cert 11281382159 11 5 [2, 5640691079]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_5640691079])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15625216421 : Nat.Prime 15625216421 :=
  lucas_cert 15625216421 2 5 [2, 2, 5, 11, 11, 107, 60343]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_11, pr_11, pr_107, pr_60343])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25217964347 : Nat.Prime 25217964347 :=
  lucas_cert 25217964347 2 5 [2, 89, 317, 446921]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_89, pr_317, pr_446921])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25722422009 : Nat.Prime 25722422009 :=
  lucas_cert 25722422009 3 5 [2, 2, 2, 3215302751]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3215302751])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26245739171 : Nat.Prime 26245739171 :=
  lucas_cert 26245739171 2 5 [2, 5, 7, 7, 7, 7, 17, 64301]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_7, pr_7, pr_7, pr_17, pr_64301])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41243528377 : Nat.Prime 41243528377 :=
  lucas_cert 41243528377 5 5 [2, 2, 2, 3, 3, 3, 61, 229, 13669]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_61, pr_229, pr_13669])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_47710562083 : Nat.Prime 47710562083 :=
  lucas_cert 47710562083 2 5 [2, 3, 61, 130356727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_61, pr_130356727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50595285799 : Nat.Prime 50595285799 :=
  lucas_cert 50595285799 3 5 [2, 3, 3, 3, 3, 312316579]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_312316579])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_115641277439 : Nat.Prime 115641277439 :=
  lucas_cert 115641277439 7 5 [2, 401, 461, 312779]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_401, pr_461, pr_312779])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_172824978113 : Nat.Prime 172824978113 :=
  lucas_cert 172824978113 3 5 [2, 2, 2, 2, 2, 2, 8431, 320293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_8431, pr_320293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_180818808679 : Nat.Prime 180818808679 :=
  lucas_cert 180818808679 13 5 [2, 3, 3, 3, 379, 571, 15473]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_379, pr_571, pr_15473])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_221215801129 : Nat.Prime 221215801129 :=
  lucas_cert 221215801129 19 5 [2, 2, 2, 3, 7, 17, 83, 389, 2399]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_17, pr_83, pr_389, pr_2399])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_225506518669 : Nat.Prime 225506518669 :=
  lucas_cert 225506518669 7 5 [2, 2, 3, 3, 3, 31, 31, 2172761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_31, pr_31, pr_2172761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_231282554879 : Nat.Prime 231282554879 :=
  lucas_cert 231282554879 17 5 [2, 115641277439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_115641277439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_266923867957 : Nat.Prime 266923867957 :=
  lucas_cert 266923867957 5 5 [2, 2, 3, 401, 55470463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_401, pr_55470463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_298500932791 : Nat.Prime 298500932791 :=
  lucas_cert 298500932791 6 5 [2, 3, 3, 5, 19, 19, 71, 129401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_19, pr_19, pr_71, pr_129401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_586709129399 : Nat.Prime 586709129399 :=
  lucas_cert 586709129399 7 5 [2, 7, 7, 2767, 2163653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_2767, pr_2163653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_884056588267 : Nat.Prime 884056588267 :=
  lucas_cert 884056588267 2 5 [2, 3, 25633, 5748167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_25633, pr_5748167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1074456464321 : Nat.Prime 1074456464321 :=
  lucas_cert 1074456464321 13 5 [2, 2, 2, 2, 2, 2, 5, 179, 389, 48221]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_179, pr_389, pr_48221])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1174847646803 : Nat.Prime 1174847646803 :=
  lucas_cert 1174847646803 2 6 [2, 17, 109, 317012317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_109, pr_317012317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1199171293673 : Nat.Prime 1199171293673 :=
  lucas_cert 1199171293673 5 6 [2, 2, 2, 11, 43, 467, 678599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_43, pr_467, pr_678599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1537722691381 : Nat.Prime 1537722691381 :=
  lucas_cert 1537722691381 6 6 [2, 2, 3, 3, 5, 37, 1549, 149057]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_37, pr_1549, pr_149057])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2059549314937 : Nat.Prime 2059549314937 :=
  lucas_cert 2059549314937 5 6 [2, 2, 2, 3, 8627, 9947207]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_8627, pr_9947207])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2120289124633 : Nat.Prime 2120289124633 :=
  lucas_cert 2120289124633 5 6 [2, 2, 2, 3, 7, 83, 151, 379, 2657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_83, pr_151, pr_379, pr_2657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2220790820093 : Nat.Prime 2220790820093 :=
  lucas_cert 2220790820093 2 6 [2, 2, 13, 37, 1154257183]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_37, pr_1154257183])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2715569877173 : Nat.Prime 2715569877173 :=
  lucas_cert 2715569877173 2 6 [2, 2, 9029, 75190217]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_9029, pr_75190217])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2873676471761 : Nat.Prime 2873676471761 :=
  lucas_cert 2873676471761 3 6 [2, 2, 2, 2, 5, 73, 307, 1602827]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_73, pr_307, pr_1602827])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3678143526661 : Nat.Prime 3678143526661 :=
  lucas_cert 3678143526661 6 6 [2, 2, 3, 5, 311, 197113801]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_311, pr_197113801])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4195047948233 : Nat.Prime 4195047948233 :=
  lucas_cert 4195047948233 3 6 [2, 2, 2, 523, 1002640523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_523, pr_1002640523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4814691023231 : Nat.Prime 4814691023231 :=
  lucas_cert 4814691023231 11 6 [2, 5, 11, 331, 132235403]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_331, pr_132235403])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9002847703151 : Nat.Prime 9002847703151 :=
  lucas_cert 9002847703151 7 6 [2, 5, 5, 7, 25722422009]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_25722422009])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15012732261073 : Nat.Prime 15012732261073 :=
  lucas_cert 15012732261073 5 6 [2, 2, 2, 2, 3, 7, 13, 379, 9068551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_13, pr_379, pr_9068551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22165207135937 : Nat.Prime 22165207135937 :=
  lucas_cert 22165207135937 3 6 [2, 2, 2, 2, 2, 2, 659, 1217, 431833]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_659, pr_1217, pr_431833])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24276644805109 : Nat.Prime 24276644805109 :=
  lucas_cert 24276644805109 6 6 [2, 2, 3, 271, 7621, 979549]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_271, pr_7621, pr_979549])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27679008444859 : Nat.Prime 27679008444859 :=
  lucas_cert 27679008444859 2 6 [2, 3, 3, 1537722691381]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1537722691381])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32417413304323 : Nat.Prime 32417413304323 :=
  lucas_cert 32417413304323 2 6 [2, 3, 131, 41243528377]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_131, pr_41243528377])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34741995377293 : Nat.Prime 34741995377293 :=
  lucas_cert 34741995377293 2 6 [2, 2, 3, 3, 7, 479, 287818499]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_7, pr_479, pr_287818499])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65860940399843 : Nat.Prime 65860940399843 :=
  lucas_cert 65860940399843 2 6 [2, 7, 1013, 4643981131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_1013, pr_4643981131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78138581882953 : Nat.Prime 78138581882953 :=
  lucas_cert 78138581882953 13 6 [2, 2, 2, 3, 19, 367, 11981, 38971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_19, pr_367, pr_11981, pr_38971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_91751156027689 : Nat.Prime 91751156027689 :=
  lucas_cert 91751156027689 13 6 [2, 2, 2, 3, 23, 29, 139, 5693, 7243]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_23, pr_29, pr_139, pr_5693, pr_7243])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_92071043090977 : Nat.Prime 92071043090977 :=
  lucas_cert 92071043090977 5 6 [2, 2, 2, 2, 2, 3, 31, 3079, 10048019]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_31, pr_3079, pr_10048019])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_92513754504767 : Nat.Prime 92513754504767 :=
  lucas_cert 92513754504767 5 6 [2, 7, 89, 2543, 29197247]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_89, pr_2543, pr_29197247])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_123212705920819 : Nat.Prime 123212705920819 :=
  lucas_cert 123212705920819 2 6 [2, 3, 54217, 378764059]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_54217, pr_378764059])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_126853533934943 : Nat.Prime 126853533934943 :=
  lucas_cert 126853533934943 5 6 [2, 367, 172824978113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_367, pr_172824978113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_146264881313513 : Nat.Prime 146264881313513 :=
  lucas_cert 146264881313513 3 6 [2, 2, 2, 13, 73, 353, 367, 148711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_73, pr_353, pr_367, pr_148711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_152074087892029 : Nat.Prime 152074087892029 :=
  lucas_cert 152074087892029 10 6 [2, 2, 3, 3, 17, 192581, 1290299]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_17, pr_192581, pr_1290299])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_169046589102427 : Nat.Prime 169046589102427 :=
  lucas_cert 169046589102427 5 6 [2, 3, 3, 7, 37, 94747, 382709]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_37, pr_94747, pr_382709])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_253707067869887 : Nat.Prime 253707067869887 :=
  lucas_cert 253707067869887 5 6 [2, 126853533934943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_126853533934943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_254310299393971 : Nat.Prime 254310299393971 :=
  lucas_cert 254310299393971 2 6 [2, 3, 5, 151909, 55803211]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_151909, pr_55803211])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_402145604367937 : Nat.Prime 402145604367937 :=
  lucas_cert 402145604367937 5 7 [2, 2, 2, 2, 2, 2, 3, 11, 13, 389, 37652729]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_13, pr_389, pr_37652729])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_962648102279807 : Nat.Prime 962648102279807 :=
  lucas_cert 962648102279807 5 7 [2, 19, 97, 283, 922838687]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_97, pr_283, pr_922838687])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1110671633637523 : Nat.Prime 1110671633637523 :=
  lucas_cert 1110671633637523 3 7 [2, 3, 3, 11, 359, 15625216421]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_359, pr_15625216421])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1231705128402607 : Nat.Prime 1231705128402607 :=
  lucas_cert 1231705128402607 3 7 [2, 3, 11, 13, 855397, 1678231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_13, pr_855397, pr_1678231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1369379108017267 : Nat.Prime 1369379108017267 :=
  lucas_cert 1369379108017267 22 7 [2, 3, 389, 586709129399]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_389, pr_586709129399])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2217828706574743 : Nat.Prime 2217828706574743 :=
  lucas_cert 2217828706574743 6 7 [2, 3, 3, 123212705920819]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_123212705920819])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2508962376866371 : Nat.Prime 2508962376866371 :=
  lucas_cert 2508962376866371 2 7 [2, 3, 5, 17, 1567, 3769, 832969]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_1567, pr_3769, pr_832969])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2550149892000107 : Nat.Prime 2550149892000107 :=
  lucas_cert 2550149892000107 2 7 [2, 11, 487, 84697, 2810257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_487, pr_84697, pr_2810257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2742094407638203 : Nat.Prime 2742094407638203 :=
  lucas_cert 2742094407638203 3 7 [2, 3, 389, 1174847646803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_389, pr_1174847646803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2908227372377843 : Nat.Prime 2908227372377843 :=
  lucas_cert 2908227372377843 2 7 [2, 23, 419, 295769, 510157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_419, pr_295769, pr_510157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3889230207761233 : Nat.Prime 3889230207761233 :=
  lucas_cert 3889230207761233 5 7 [2, 2, 2, 2, 3, 3, 3, 9002847703151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_9002847703151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4716712594128737 : Nat.Prime 4716712594128737 :=
  lucas_cert 4716712594128737 3 7 [2, 2, 2, 2, 2, 53, 1033, 3863, 696929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_53, pr_1033, pr_3863, pr_696929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7629308981819131 : Nat.Prime 7629308981819131 :=
  lucas_cert 7629308981819131 3 7 [2, 3, 5, 254310299393971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_254310299393971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12438156370623001 : Nat.Prime 12438156370623001 :=
  lucas_cert 12438156370623001 11 7 [2, 2, 2, 3, 5, 5, 5, 113, 139, 263962063]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_113, pr_139, pr_263962063])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26374190065290937 : Nat.Prime 26374190065290937 :=
  lucas_cert 26374190065290937 5 7 [2, 2, 2, 3, 3, 11, 2699, 36457, 338431]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_11, pr_2699, pr_36457, pr_338431])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26725390864718827 : Nat.Prime 26725390864718827 :=
  lucas_cert 26725390864718827 5 7 [2, 3, 7, 173, 3678143526661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_173, pr_3678143526661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31111563197501993 : Nat.Prime 31111563197501993 :=
  lucas_cert 31111563197501993 3 7 [2, 2, 2, 19, 21101, 9700077571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_19, pr_21101, pr_9700077571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32905631896866103 : Nat.Prime 32905631896866103 :=
  lucas_cert 32905631896866103 3 7 [2, 3, 11, 17, 175963, 166669457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_17, pr_175963, pr_166669457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50376660274917943 : Nat.Prime 50376660274917943 :=
  lucas_cert 50376660274917943 6 7 [2, 3, 7, 37, 32417413304323]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_37, pr_32417413304323])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55354967992698557 : Nat.Prime 55354967992698557 :=
  lucas_cert 55354967992698557 3 7 [2, 2, 7, 13, 152074087892029]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_13, pr_152074087892029])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65877330027880703 : Nat.Prime 65877330027880703 :=
  lucas_cert 65877330027880703 5 7 [2, 359, 91751156027689]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_359, pr_91751156027689])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_239369970169036633 : Nat.Prime 239369970169036633 :=
  lucas_cert 239369970169036633 7 8 [2, 2, 2, 3, 59, 169046589102427]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_59, pr_169046589102427])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_320888913534692887 : Nat.Prime 320888913534692887 :=
  lucas_cert 320888913534692887 3 8 [2, 3, 97, 65843, 8373791011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_97, pr_65843, pr_8373791011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_347836857717457517 : Nat.Prime 347836857717457517 :=
  lucas_cert 347836857717457517 2 8 [2, 2, 2503, 34741995377293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2503, pr_34741995377293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_373144691118690031 : Nat.Prime 373144691118690031 :=
  lucas_cert 373144691118690031 7 8 [2, 3, 5, 12438156370623001]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_12438156370623001])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_384857218739830721 : Nat.Prime 384857218739830721 :=
  lucas_cert 384857218739830721 6 8 [2, 2, 2, 2, 2, 2, 5, 13, 92513754504767]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_13, pr_92513754504767])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_528763405897385023 : Nat.Prime 528763405897385023 :=
  lucas_cert 528763405897385023 3 8 [2, 3, 7, 13, 229, 27437, 154133359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_13, pr_229, pr_27437, pr_154133359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2129404445910945163 : Nat.Prime 2129404445910945163 :=
  lucas_cert 2129404445910945163 2 8 [2, 3, 3, 3, 37, 43, 23677, 1046809229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_37, pr_43, pr_23677, pr_1046809229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2394738056271424697 : Nat.Prime 2394738056271424697 :=
  lucas_cert 2394738056271424697 3 8 [2, 2, 2, 7, 23, 647, 2873676471761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_23, pr_647, pr_2873676471761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2678321640121184737 : Nat.Prime 2678321640121184737 :=
  lucas_cert 2678321640121184737 10 8 [2, 2, 2, 2, 2, 3, 3, 7, 61, 150791, 144433171]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_61, pr_150791, pr_144433171])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4892110018404599447 : Nat.Prime 4892110018404599447 :=
  lucas_cert 4892110018404599447 5 8 [2, 8431, 86441, 3356350813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_8431, pr_86441, pr_3356350813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5776000443624471967 : Nat.Prime 5776000443624471967 :=
  lucas_cert 5776000443624471967 6 8 [2, 3, 3, 320888913534692887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_320888913534692887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8517617783643780653 : Nat.Prime 8517617783643780653 :=
  lucas_cert 8517617783643780653 2 8 [2, 2, 2129404445910945163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2129404445910945163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9742474366714946033 : Nat.Prime 9742474366714946033 :=
  lucas_cert 9742474366714946033 3 8 [2, 2, 2, 2, 11, 55354967992698557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_55354967992698557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19484948733429892067 : Nat.Prime 19484948733429892067 :=
  lucas_cert 19484948733429892067 2 9 [2, 9742474366714946033]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_9742474366714946033])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20837062885084633147 : Nat.Prime 20837062885084633147 :=
  lucas_cert 20837062885084633147 3 9 [2, 3, 367, 4261, 2220790820093]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_367, pr_4261, pr_2220790820093])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_85993956971263322921 : Nat.Prime 85993956971263322921 :=
  lucas_cert 85993956971263322921 3 9 [2, 2, 2, 5, 1109, 1664563, 1164598319]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_1109, pr_1664563, pr_1164598319])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_111708701131719646469 : Nat.Prime 111708701131719646469 :=
  lucas_cert 111708701131719646469 2 9 [2, 2, 1009, 23081, 1199171293673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1009, pr_23081, pr_1199171293673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_194193974563158088483 : Nat.Prime 194193974563158088483 :=
  lucas_cert 194193974563158088483 3 9 [2, 3, 31, 359, 2908227372377843]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_359, pr_2908227372377843])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_205140569426098150331 : Nat.Prime 205140569426098150331 :=
  lucas_cert 205140569426098150331 2 9 [2, 5, 103, 4051, 1326449, 37064789]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_103, pr_4051, pr_1326449, pr_37064789])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1132281811773914951887 : Nat.Prime 1132281811773914951887 :=
  lucas_cert 1132281811773914951887 3 9 [2, 3, 11, 263, 244381, 266923867957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_263, pr_244381, pr_266923867957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3769060251490168346563 : Nat.Prime 3769060251490168346563 :=
  lucas_cert 3769060251490168346563 2 9 [2, 3, 80209, 5495387, 1425149569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_80209, pr_5495387, pr_1425149569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3788164904236941194713 : Nat.Prime 3788164904236941194713 :=
  lucas_cert 3788164904236941194713 5 9 [2, 2, 2, 3, 3, 3, 47, 373144691118690031]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_47, pr_373144691118690031])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4529127247095659807549 : Nat.Prime 4529127247095659807549 :=
  lucas_cert 4529127247095659807549 2 9 [2, 2, 1132281811773914951887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1132281811773914951887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6222915670543936202743 : Nat.Prime 6222915670543936202743 :=
  lucas_cert 6222915670543936202743 5 10 [2, 3, 43, 733, 32905631896866103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_43, pr_733, pr_32905631896866103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17005950272305426030373 : Nat.Prime 17005950272305426030373 :=
  lucas_cert 17005950272305426030373 2 10 [2, 2, 443, 1581887327, 6066827413]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_443, pr_1581887327, pr_6066827413])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_167684356644379501823569 : Nat.Prime 167684356644379501823569 :=
  lucas_cert 167684356644379501823569 11 10 [2, 2, 2, 2, 3, 3, 7, 5347, 31111563197501993]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_5347, pr_31111563197501993])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_178947180476089819999717 : Nat.Prime 178947180476089819999717 :=
  lucas_cert 178947180476089819999717 6 10 [2, 2, 3, 7, 7, 197, 281, 24379, 225506518669]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_7, pr_197, pr_281, pr_24379, pr_225506518669])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_341702028605736977908133 : Nat.Prime 341702028605736977908133 :=
  lucas_cert 341702028605736977908133 2 10 [2, 2, 13, 17, 401539, 962648102279807]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_17, pr_401539, pr_962648102279807])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_733963491028309531788691 : Nat.Prime 733963491028309531788691 :=
  lucas_cert 733963491028309531788691 2 10 [2, 3, 5, 127, 178643, 323801, 3330314843]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_127, pr_178643, pr_323801, pr_3330314843])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1274316975003805884449279 : Nat.Prime 1274316975003805884449279 :=
  lucas_cert 1274316975003805884449279 7 11 [2, 26245739171, 24276644805109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_26245739171, pr_24276644805109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1351710731785981752792617 : Nat.Prime 1351710731785981752792617 :=
  lucas_cert 1351710731785981752792617 3 11 [2, 2, 2, 19, 97, 383, 239369970169036633]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_19, pr_97, pr_383, pr_239369970169036633])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1564547425052099194794317 : Nat.Prime 1564547425052099194794317 :=
  lucas_cert 1564547425052099194794317 2 11 [2, 2, 23, 17005950272305426030373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_17005950272305426030373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5609122817914313723820539 : Nat.Prime 5609122817914313723820539 :=
  lucas_cert 5609122817914313723820539 6 11 [2, 19, 383, 91870409, 4195047948233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_383, pr_91870409, pr_4195047948233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11648456912957035141403401 : Nat.Prime 11648456912957035141403401 :=
  lucas_cert 11648456912957035141403401 13 11 [2, 2, 2, 3, 5, 5, 11, 23, 107, 28438247, 25217964347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_11, pr_23, pr_107, pr_28438247, pr_25217964347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18016468766341558904475787 : Nat.Prime 18016468766341558904475787 :=
  lucas_cert 18016468766341558904475787 3 11 [2, 3, 13, 2508718931, 92071043090977]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_2508718931, pr_92071043090977])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18026449458214662311346107 : Nat.Prime 18026449458214662311346107 :=
  lucas_cert 18026449458214662311346107 2 11 [2, 37, 50595285799, 4814691023231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_37, pr_50595285799, pr_4814691023231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20390349929234344504446761 : Nat.Prime 20390349929234344504446761 :=
  lucas_cert 20390349929234344504446761 15 11 [2, 2, 2, 5, 11, 19, 83, 1325771, 22165207135937]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_11, pr_19, pr_83, pr_1325771, pr_22165207135937])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21271911853625663669896337 : Nat.Prime 21271911853625663669896337 :=
  lucas_cert 21271911853625663669896337 3 11 [2, 2, 2, 2, 11, 31, 877, 19221607, 231282554879]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_31, pr_877, pr_19221607, pr_231282554879])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55487598481688885324350543 : Nat.Prime 55487598481688885324350543 :=
  lucas_cert 55487598481688885324350543 5 11 [2, 3, 3, 17, 457, 1031, 384857218739830721]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_17, pr_457, pr_1031, pr_384857218739830721])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_503823044204581129045587727 : Nat.Prime 503823044204581129045587727 :=
  lucas_cert 503823044204581129045587727 35 12 [2, 3, 13, 31, 383, 2029, 98737, 2715569877173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_31, pr_383, pr_2029, pr_98737, pr_2715569877173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_595536216624426920959058177 : Nat.Prime 595536216624426920959058177 :=
  lucas_cert 595536216624426920959058177 3 12 [2, 2, 2, 2, 2, 2, 2, 2, 13, 178947180476089819999717]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_178947180476089819999717])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_275147293999869680461604952733 : Nat.Prime 275147293999869680461604952733 :=
  lucas_cert 275147293999869680461604952733 2 13 [2, 2, 3, 3, 13, 29, 29, 163, 8111, 528763405897385023]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_13, pr_29, pr_29, pr_163, pr_8111, pr_528763405897385023])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_301311116540899114446723859201 : Nat.Prime 301311116540899114446723859201 :=
  lucas_cert 301311116540899114446723859201 7 13 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 367, 1163, 1926773, 2120289124633]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_5, pr_367, pr_1163, pr_1926773, pr_2120289124633])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_345483221976332569120059799607 : Nat.Prime 345483221976332569120059799607 :=
  lucas_cert 345483221976332569120059799607 5 13 [2, 241, 124094549, 5776000443624471967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_241, pr_124094549, pr_5776000443624471967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_707754318670818112749105181291 : Nat.Prime 707754318670818112749105181291 :=
  lucas_cert 707754318670818112749105181291 10 13 [2, 3, 5, 17, 887, 1564547425052099194794317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_887, pr_1564547425052099194794317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_728040923721821697586308784409 : Nat.Prime 728040923721821697586308784409 :=
  lucas_cert 728040923721821697586308784409 7 13 [2, 2, 2, 109, 379, 5477933693, 402145604367937]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_109, pr_379, pr_5477933693, pr_402145604367937])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_813962575696431157515531164237 : Nat.Prime 813962575696431157515531164237 :=
  lucas_cert 813962575696431157515531164237 2 13 [2, 2, 7, 39607, 733963491028309531788691]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_39607, pr_733963491028309531788691])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_814132872808522587940886856743 : Nat.Prime 814132872808522587940886856743 :=
  lucas_cert 814132872808522587940886856743 5 13 [2, 397, 47450567, 72391519, 298500932791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_397, pr_47450567, pr_72391519, pr_298500932791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1234904213576000272542841146073 : Nat.Prime 1234904213576000272542841146073 :=
  lucas_cert 1234904213576000272542841146073 7 13 [2, 2, 2, 3, 397, 1319, 47710562083, 2059549314937]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_397, pr_1319, pr_47710562083, pr_2059549314937])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1887648956206005770950101697123 : Nat.Prime 1887648956206005770950101697123 :=
  lucas_cert 1887648956206005770950101697123 2 13 [2, 3, 2053, 3221, 19867, 2394738056271424697]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2053, pr_3221, pr_19867, pr_2394738056271424697])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6597485910270326519900042655193 : Nat.Prime 6597485910270326519900042655193 :=
  lucas_cert 6597485910270326519900042655193 5 13 [2, 2, 2, 3, 127, 397, 1123, 1361, 4035107, 884056588267]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_127, pr_397, pr_1123, pr_1361, pr_4035107, pr_884056588267])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20082463082328193596587029406597 : Nat.Prime 20082463082328193596587029406597 :=
  lucas_cert 20082463082328193596587029406597 2 13 [2, 2, 11, 201885847, 10219797293, 221215801129]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_201885847, pr_10219797293, pr_221215801129])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27862517585222514399929848174373 : Nat.Prime 27862517585222514399929848174373 :=
  lucas_cert 27862517585222514399929848174373 2 14 [2, 2, 7, 19, 73, 563, 1274316975003805884449279]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_19, pr_73, pr_563, pr_1274316975003805884449279])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36688762204826664130649919705443 : Nat.Prime 36688762204826664130649919705443 :=
  lucas_cert 36688762204826664130649919705443 2 14 [2, 3889230207761233, 4716712594128737]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3889230207761233, pr_4716712594128737])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_97675509083571738901863739708441 : Nat.Prime 97675509083571738901863739708441 :=
  lucas_cert 97675509083571738901863739708441 23 14 [2, 2, 2, 3, 5, 813962575696431157515531164237]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_813962575696431157515531164237])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_114430409720832537537848394312611 : Nat.Prime 114430409720832537537848394312611 :=
  lucas_cert 114430409720832537537848394312611 10 14 [2, 5, 7, 17, 1733, 55487598481688885324350543]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_17, pr_1733, pr_55487598481688885324350543])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_276823591405160149942214289505763 : Nat.Prime 276823591405160149942214289505763 :=
  lucas_cert 276823591405160149942214289505763 6 14 [2, 7, 7, 7, 11, 1033, 7841, 4529127247095659807549]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_7, pr_11, pr_1033, pr_7841, pr_4529127247095659807549])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_458634687734059988877722086847819 : Nat.Prime 458634687734059988877722086847819 :=
  lucas_cert 458634687734059988877722086847819 2 14 [2, 73, 113, 1543, 18016468766341558904475787]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_73, pr_113, pr_1543, pr_18016468766341558904475787])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_460233616861852066165180033789571 : Nat.Prime 460233616861852066165180033789571 :=
  lucas_cert 460233616861852066165180033789571 7 14 [2, 5, 7, 19, 367, 5623, 167684356644379501823569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_19, pr_367, pr_5623, pr_167684356644379501823569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2927455476800301964116805545194017 : Nat.Prime 2927455476800301964116805545194017 :=
  lucas_cert 2927455476800301964116805545194017 5 14 [2, 2, 2, 2, 2, 3, 23, 353, 603563, 6222915670543936202743]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_23, pr_353, pr_603563, pr_6222915670543936202743])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5423152464465178750100516010065731 : Nat.Prime 5423152464465178750100516010065731 :=
  lucas_cert 5423152464465178750100516010065731 2 15 [2, 3, 5, 8498143, 21271911853625663669896337]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_8498143, pr_21271911853625663669896337])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15174923558680812616818436353130417 : Nat.Prime 15174923558680812616818436353130417 :=
  lucas_cert 15174923558680812616818436353130417 7 15 [2, 2, 2, 2, 3, 3, 383, 275147293999869680461604952733]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_383, pr_275147293999869680461604952733])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37094361248291460092256714793772243 : Nat.Prime 37094361248291460092256714793772243 :=
  lucas_cert 37094361248291460092256714793772243 2 15 [2, 67, 276823591405160149942214289505763]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_67, pr_276823591405160149942214289505763])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_64270484976990204197426340728154179 : Nat.Prime 64270484976990204197426340728154179 :=
  lucas_cert 64270484976990204197426340728154179 2 15 [2, 7, 47, 97675509083571738901863739708441]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_47, pr_97675509083571738901863739708441])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_129671235879539588972164430609587651 : Nat.Prime 129671235879539588972164430609587651 :=
  lucas_cert 129671235879539588972164430609587651 2 15 [2, 3, 3, 3, 5, 5, 19, 1621, 827447, 3769060251490168346563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_5, pr_19, pr_1621, pr_827447, pr_3769060251490168346563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_370906580744492785430299503112990447 : Nat.Prime 370906580744492785430299503112990447 :=
  lucas_cert 370906580744492785430299503112990447 3 15 [2, 3, 17, 359, 2081, 6551, 11281382159, 65860940399843]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_359, pr_2081, pr_6551, pr_11281382159, pr_65860940399843])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1636198597169607245088331633873083979 : Nat.Prime 1636198597169607245088331633873083979 :=
  lucas_cert 1636198597169607245088331633873083979 3 16 [2, 3, 37, 367, 20082463082328193596587029406597]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_37, pr_367, pr_20082463082328193596587029406597])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3803909572078746837295094051706948091 : Nat.Prime 3803909572078746837295094051706948091 :=
  lucas_cert 3803909572078746837295094051706948091 10 16 [2, 3, 5, 23, 31, 31, 353, 797, 20390349929234344504446761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_23, pr_31, pr_31, pr_353, pr_797, pr_20390349929234344504446761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_100361196281293745682520861860411315001 : Nat.Prime 100361196281293745682520861860411315001 :=
  lucas_cert 100361196281293745682520861860411315001 17 16 [2, 2, 2, 3, 3, 5, 5, 5, 5, 7, 11, 359, 24200861, 120444451, 27679008444859]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_5, pr_5, pr_7, pr_11, pr_359, pr_24200861, pr_120444451, pr_27679008444859])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_240522700235167893496900256599634325263 : Nat.Prime 240522700235167893496900256599634325263 :=
  lucas_cert 240522700235167893496900256599634325263 5 16 [2, 383, 829, 881, 20287, 7912547, 2678321640121184737]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_383, pr_829, pr_881, pr_20287, pr_7912547, pr_2678321640121184737])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_695584613242994303996782694406793633639 : Nat.Prime 695584613242994303996782694406793633639 :=
  lucas_cert 695584613242994303996782694406793633639 3 17 [2, 3, 12637, 26374190065290937, 347836857717457517]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_12637, pr_26374190065290937, pr_347836857717457517])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1687225393452108756895264691696893909451 : Nat.Prime 1687225393452108756895264691696893909451 :=
  lucas_cert 1687225393452108756895264691696893909451 2 17 [2, 5, 5, 11, 31, 89, 1571, 707754318670818112749105181291]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_11, pr_31, pr_89, pr_1571, pr_707754318670818112749105181291])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4711510687119640060322655181016060346667 : Nat.Prime 4711510687119640060322655181016060346667 :=
  lucas_cert 4711510687119640060322655181016060346667 2 17 [2, 3, 3, 433, 449, 26725390864718827, 50376660274917943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_433, pr_449, pr_26725390864718827, pr_50376660274917943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18846042748478560241290620724064241386669 : Nat.Prime 18846042748478560241290620724064241386669 :=
  lucas_cert 18846042748478560241290620724064241386669 2 17 [2, 2, 4711510687119640060322655181016060346667]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_4711510687119640060322655181016060346667])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54733412703264370909432846151205240471277069 : Nat.Prime 54733412703264370909432846151205240471277069 :=
  lucas_cert 54733412703264370909432846151205240471277069 6 19 [2, 2, 3, 19, 113, 76246319, 27862517585222514399929848174373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_19, pr_113, pr_76246319, pr_27862517585222514399929848174373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9304316315086597925913736634208140156955254473 : Nat.Prime 9304316315086597925913736634208140156955254473 :=
  lucas_cert 9304316315086597925913736634208140156955254473 5 20 [2, 2, 2, 3, 3, 3, 69383, 114479, 5423152464465178750100516010065731]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_69383, pr_114479, pr_5423152464465178750100516010065731])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_694579497316894264425661243659806371972188318857 : Nat.Prime 694579497316894264425661243659806371972188318857 :=
  lucas_cert 694579497316894264425661243659806371972188318857 3 20 [2, 2, 2, 19, 53, 137, 373, 1687225393452108756895264691696893909451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_19, pr_53, pr_137, pr_373, pr_1687225393452108756895264691696893909451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16512527344081910300359282558549210613750163996363667 : Nat.Prime 16512527344081910300359282558549210613750163996363667 :=
  lucas_cert 16512527344081910300359282558549210613750163996363667 5 22 [2, 3, 3, 277, 100017887, 289362433, 114430409720832537537848394312611]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_277, pr_100017887, pr_289362433, pr_114430409720832537537848394312611])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2521466861066124066063469119228606939494800458020787113 : Nat.Prime 2521466861066124066063469119228606939494800458020787113 :=
  lucas_cert 2521466861066124066063469119228606939494800458020787113 3 23 [2, 2, 2, 5791, 994391, 54733412703264370909432846151205240471277069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5791, pr_994391, pr_54733412703264370909432846151205240471277069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19755740081951910036006278827509875120092863638283602681 : Nat.Prime 19755740081951910036006278827509875120092863638283602681 :=
  lucas_cert 19755740081951910036006278827509875120092863638283602681 3 23 [2, 2, 2, 5, 17, 367, 1231705128402607, 64270484976990204197426340728154179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_17, pr_367, pr_1231705128402607, pr_64270484976990204197426340728154179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_152505025828775800108013162015748930552065056180394865457 : Nat.Prime 152505025828775800108013162015748930552065056180394865457 :=
  lucas_cert 152505025828775800108013162015748930552065056180394865457 5 24 [2, 2, 2, 2, 3, 47, 79, 661061, 3788164904236941194713, 341702028605736977908133]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_47, pr_79, pr_661061, pr_3788164904236941194713, pr_341702028605736977908133])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_152796756325290043462779779478758328705905947521327614399129 : Nat.Prime 152796756325290043462779779478758328705905947521327614399129 :=
  lucas_cert 152796756325290043462779779478758328705905947521327614399129 3 25 [2, 2, 2, 7, 373, 443, 16512527344081910300359282558549210613750163996363667]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_373, pr_443, pr_16512527344081910300359282558549210613750163996363667])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_513166304713999751217560795536588367248925043527782042775106649 : Nat.Prime 513166304713999751217560795536588367248925043527782042775106649 :=
  lucas_cert 513166304713999751217560795536588367248925043527782042775106649 11 27 [2, 2, 2, 3, 61, 359, 409, 2508962376866371, 8517617783643780653, 111708701131719646469]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_61, pr_359, pr_409, pr_2508962376866371, pr_8517617783643780653, pr_111708701131719646469])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5884395509021124465848989328765060414356841047509264759800695529 : Nat.Prime 5884395509021124465848989328765060414356841047509264759800695529 :=
  lucas_cert 5884395509021124465848989328765060414356841047509264759800695529 3 27 [2, 2, 2, 31, 2550149892000107, 9304316315086597925913736634208140156955254473]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_31, pr_2550149892000107, pr_9304316315086597925913736634208140156955254473])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_866140553743041477859225887851118773868045256339779536563782349481 : Nat.Prime 866140553743041477859225887851118773868045256339779536563782349481 :=
  lucas_cert 866140553743041477859225887851118773868045256339779536563782349481 3 28 [2, 2, 2, 5, 11, 383, 2038373, 2521466861066124066063469119228606939494800458020787113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_11, pr_383, pr_2038373, pr_2521466861066124066063469119228606939494800458020787113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6725414756111955781503880188940925566051960039574573675843402666863 : Nat.Prime 6725414756111955781503880188940925566051960039574573675843402666863 :=
  lucas_cert 6725414756111955781503880188940925566051960039574573675843402666863 3 28 [2, 3, 211, 353, 2521, 57719, 846563, 205140569426098150331, 595536216624426920959058177]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_211, pr_353, pr_2521, pr_57719, pr_846563, pr_205140569426098150331, pr_595536216624426920959058177])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37969869367488308229529179287828685666281669723575279971464368583351 : Nat.Prime 37969869367488308229529179287828685666281669723575279971464368583351 :=
  lucas_cert 37969869367488308229529179287828685666281669723575279971464368583351 23 29 [2, 5, 5, 13, 87359, 18026449458214662311346107, 37094361248291460092256714793772243]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_13, pr_87359, pr_18026449458214662311346107, pr_37094361248291460092256714793772243])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1607818533384485707707842837146335251451162017762519557029955613946641 : Nat.Prime 1607818533384485707707842837146335251451162017762519557029955613946641 :=
  lucas_cert 1607818533384485707707842837146335251451162017762519557029955613946641 3 29 [2, 2, 2, 2, 5, 23, 353, 26849, 4892110018404599447, 18846042748478560241290620724064241386669]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_23, pr_353, pr_26849, pr_4892110018404599447, pr_18846042748478560241290620724064241386669])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37551870149160225933510841998425767070380445542467219009673638189257459 : Nat.Prime 37551870149160225933510841998425767070380445542467219009673638189257459 :=
  lucas_cert 37551870149160225933510841998425767070380445542467219009673638189257459 6 30 [2, 379, 8419, 5884395509021124465848989328765060414356841047509264759800695529]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_379, pr_8419, pr_5884395509021124465848989328765060414356841047509264759800695529])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_104172271624747746548384503060864377451510556358244794631358260793846207851 : Nat.Prime 104172271624747746548384503060864377451510556358244794631358260793846207851 :=
  lucas_cert 104172271624747746548384503060864377451510556358244794631358260793846207851 3 31 [2, 3, 3, 3, 5, 5, 19, 29, 389, 2217828706574743, 85993956971263322921, 1887648956206005770950101697123]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_5, pr_19, pr_29, pr_389, pr_2217828706574743, pr_85993956971263322921, pr_1887648956206005770950101697123])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1174395362079820686335442948993842199115291497081136465719225973124522284748287466437084369553 : Nat.Prime 1174395362079820686335442948993842199115291497081136465719225973124522284748287466437084369553 :=
  lucas_cert 1174395362079820686335442948993842199115291497081136465719225973124522284748287466437084369553 3 39 [2, 2, 2, 2, 1393103, 345483221976332569120059799607, 152505025828775800108013162015748930552065056180394865457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_1393103, pr_345483221976332569120059799607, pr_152505025828775800108013162015748930552065056180394865457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2987700923630097562980586992334019407474107496457911519874033978814696991281878568281932889979331 : Nat.Prime 2987700923630097562980586992334019407474107496457911519874033978814696991281878568281932889979331 :=
  lucas_cert 2987700923630097562980586992334019407474107496457911519874033978814696991281878568281932889979331 3 41 [2, 3, 5, 7, 59, 103, 397, 20357, 7629308981819131, 37969869367488308229529179287828685666281669723575279971464368583351]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_59, pr_103, pr_397, pr_20357, pr_7629308981819131, pr_37969869367488308229529179287828685666281669723575279971464368583351])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4684435266636161232578932847604331726884269415306219621279642876954933236537677535849040755779223719 : Nat.Prime 4684435266636161232578932847604331726884269415306219621279642876954933236537677535849040755779223719 :=
  lucas_cert 4684435266636161232578932847604331726884269415306219621279642876954933236537677535849040755779223719 13 42 [2, 3, 389, 1709, 1174395362079820686335442948993842199115291497081136465719225973124522284748287466437084369553]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_389, pr_1709, pr_1174395362079820686335442948993842199115291497081136465719225973124522284748287466437084369553])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6809649408891001685768937590233308625949604176033855796938978177320539702698633946720428389517879894953 : Nat.Prime 6809649408891001685768937590233308625949604176033855796938978177320539702698633946720428389517879894953 :=
  lucas_cert 6809649408891001685768937590233308625949604176033855796938978177320539702698633946720428389517879894953 5 43 [2, 2, 2, 3, 3, 3, 379, 253707067869887, 19484948733429892067, 36688762204826664130649919705443, 458634687734059988877722086847819]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_379, pr_253707067869887, pr_19484948733429892067, pr_36688762204826664130649919705443, pr_458634687734059988877722086847819])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_752440346497356983142327449546457327748644897934114291899411428982990336039662496766303354959577078458241 : Nat.Prime 752440346497356983142327449546457327748644897934114291899411428982990336039662496766303354959577078458241 :=
  lucas_cert 752440346497356983142327449546457327748644897934114291899411428982990336039662496766303354959577078458241 7 44 [2, 2, 2, 2, 2, 2, 2, 3, 5, 373, 11648456912957035141403401, 129671235879539588972164430609587651, 695584613242994303996782694406793633639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_373, pr_11648456912957035141403401, pr_129671235879539588972164430609587651, pr_695584613242994303996782694406793633639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  · exact key [3, 931921, 2927455476800301964116805545194017, 3803909572078746837295094051706948091, 6725414756111955781503880188940925566051960039574573675843402666863, 1607818533384485707707842837146335251451162017762519557029955613946641]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_931921, pr_2927455476800301964116805545194017, pr_3803909572078746837295094051706948091, pr_6725414756111955781503880188940925566051960039574573675843402666863, pr_1607818533384485707707842837146335251451162017762519557029955613946641])
      (by decide +kernel)
  · exact key [3, 719, 855857, 778165529, 3536450843, 1110671633637523, 65877330027880703, 194193974563158088483, 370906580744492785430299503112990447, 100361196281293745682520861860411315001, 513166304713999751217560795536588367248925043527782042775106649]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_719, pr_855857, pr_778165529, pr_3536450843, pr_1110671633637523, pr_65877330027880703, pr_194193974563158088483, pr_370906580744492785430299503112990447, pr_100361196281293745682520861860411315001, pr_513166304713999751217560795536588367248925043527782042775106649])
      (by decide +kernel)
  · exact key [3, 2203, 12479, 19819, 51791041, 78138581882953, 146264881313513, 20837062885084633147, 301311116540899114446723859201, 460233616861852066165180033789571, 1636198597169607245088331633873083979, 19755740081951910036006278827509875120092863638283602681]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_2203, pr_12479, pr_19819, pr_51791041, pr_78138581882953, pr_146264881313513, pr_20837062885084633147, pr_301311116540899114446723859201, pr_460233616861852066165180033789571, pr_1636198597169607245088331633873083979, pr_19755740081951910036006278827509875120092863638283602681])
      (by decide +kernel)
  · exact key [3, 60427, 25569151, 694579497316894264425661243659806371972188318857, 152796756325290043462779779478758328705905947521327614399129, 752440346497356983142327449546457327748644897934114291899411428982990336039662496766303354959577078458241]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_60427, pr_25569151, pr_694579497316894264425661243659806371972188318857, pr_152796756325290043462779779478758328705905947521327614399129, pr_752440346497356983142327449546457327748644897934114291899411428982990336039662496766303354959577078458241])
      (by decide +kernel)
  · exact key [3, 180818808679, 15012732261073, 728040923721821697586308784409, 37551870149160225933510841998425767070380445542467219009673638189257459, 6809649408891001685768937590233308625949604176033855796938978177320539702698633946720428389517879894953]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_180818808679, pr_15012732261073, pr_728040923721821697586308784409, pr_37551870149160225933510841998425767070380445542467219009673638189257459, pr_6809649408891001685768937590233308625949604176033855796938978177320539702698633946720428389517879894953])
      (by decide +kernel)
  · exact key [3, 1440847, 7435494593, 1351710731785981752792617, 5609122817914313723820539, 503823044204581129045587727, 15174923558680812616818436353130417, 240522700235167893496900256599634325263, 866140553743041477859225887851118773868045256339779536563782349481]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_1440847, pr_7435494593, pr_1351710731785981752792617, pr_5609122817914313723820539, pr_503823044204581129045587727, pr_15174923558680812616818436353130417, pr_240522700235167893496900256599634325263, pr_866140553743041477859225887851118773868045256339779536563782349481])
      (by decide +kernel)
  · exact key [3, 56478911, 4765678679, 1074456464321, 1369379108017267, 2742094407638203, 104172271624747746548384503060864377451510556358244794631358260793846207851, 4684435266636161232578932847604331726884269415306219621279642876954933236537677535849040755779223719]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_56478911, pr_4765678679, pr_1074456464321, pr_1369379108017267, pr_2742094407638203, pr_104172271624747746548384503060864377451510556358244794631358260793846207851, pr_4684435266636161232578932847604331726884269415306219621279642876954933236537677535849040755779223719])
      (by decide +kernel)
  · exact key [3, 2383, 6353, 13499, 50023, 53993, 202471, 321571, 476401, 5877983, 17414009, 814132872808522587940886856743, 1234904213576000272542841146073, 6597485910270326519900042655193, 2987700923630097562980586992334019407474107496457911519874033978814696991281878568281932889979331]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_2383, pr_6353, pr_13499, pr_50023, pr_53993, pr_202471, pr_321571, pr_476401, pr_5877983, pr_17414009, pr_814132872808522587940886856743, pr_1234904213576000272542841146073, pr_6597485910270326519900042655193, pr_2987700923630097562980586992334019407474107496457911519874033978814696991281878568281932889979331])
      (by decide +kernel)

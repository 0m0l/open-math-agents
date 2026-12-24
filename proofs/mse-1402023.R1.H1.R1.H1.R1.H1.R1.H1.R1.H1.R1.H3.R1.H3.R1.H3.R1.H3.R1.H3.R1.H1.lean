import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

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

theorem pr_137 : Nat.Prime 137 := by norm_num

theorem pr_139 : Nat.Prime 139 := by norm_num

theorem pr_149 : Nat.Prime 149 := by norm_num

theorem pr_151 : Nat.Prime 151 := by norm_num

theorem pr_157 : Nat.Prime 157 := by norm_num

theorem pr_163 : Nat.Prime 163 := by norm_num

theorem pr_167 : Nat.Prime 167 := by norm_num

theorem pr_179 : Nat.Prime 179 := by norm_num

theorem pr_181 : Nat.Prime 181 := by norm_num

theorem pr_191 : Nat.Prime 191 := by norm_num

theorem pr_197 : Nat.Prime 197 := by norm_num

theorem pr_199 : Nat.Prime 199 := by norm_num

theorem pr_223 : Nat.Prime 223 := by norm_num

theorem pr_229 : Nat.Prime 229 := by norm_num

theorem pr_233 : Nat.Prime 233 := by norm_num

theorem pr_239 : Nat.Prime 239 := by norm_num

theorem pr_241 : Nat.Prime 241 := by norm_num

theorem pr_251 : Nat.Prime 251 := by norm_num

theorem pr_257 : Nat.Prime 257 := by norm_num

theorem pr_269 : Nat.Prime 269 := by norm_num

theorem pr_271 : Nat.Prime 271 := by norm_num

theorem pr_281 : Nat.Prime 281 := by norm_num

theorem pr_293 : Nat.Prime 293 := by norm_num

theorem pr_311 : Nat.Prime 311 := by norm_num

theorem pr_313 : Nat.Prime 313 := by norm_num

theorem pr_317 : Nat.Prime 317 := by norm_num

theorem pr_331 : Nat.Prime 331 := by norm_num

theorem pr_337 : Nat.Prime 337 := by norm_num

theorem pr_349 : Nat.Prime 349 := by norm_num

theorem pr_353 : Nat.Prime 353 := by norm_num

theorem pr_359 : Nat.Prime 359 := by norm_num

theorem pr_367 : Nat.Prime 367 := by norm_num

theorem pr_389 : Nat.Prime 389 := by norm_num

theorem pr_397 : Nat.Prime 397 := by norm_num

theorem pr_421 : Nat.Prime 421 := by norm_num

theorem pr_431 : Nat.Prime 431 := by norm_num

theorem pr_439 : Nat.Prime 439 := by norm_num

theorem pr_443 : Nat.Prime 443 := by norm_num

theorem pr_449 : Nat.Prime 449 := by norm_num

theorem pr_457 : Nat.Prime 457 := by norm_num

theorem pr_461 : Nat.Prime 461 := by norm_num

theorem pr_463 : Nat.Prime 463 := by norm_num

theorem pr_467 : Nat.Prime 467 := by norm_num

theorem pr_479 : Nat.Prime 479 := by norm_num

theorem pr_487 : Nat.Prime 487 := by norm_num

theorem pr_491 : Nat.Prime 491 := by norm_num

theorem pr_509 : Nat.Prime 509 := by norm_num

theorem pr_521 : Nat.Prime 521 := by norm_num

theorem pr_523 : Nat.Prime 523 := by norm_num

theorem pr_563 : Nat.Prime 563 := by norm_num

theorem pr_569 : Nat.Prime 569 := by norm_num

theorem pr_571 : Nat.Prime 571 := by norm_num

theorem pr_599 : Nat.Prime 599 := by norm_num

theorem pr_613 : Nat.Prime 613 := by norm_num

theorem pr_631 : Nat.Prime 631 := by norm_num

theorem pr_659 : Nat.Prime 659 := by norm_num

theorem pr_677 : Nat.Prime 677 := by norm_num

theorem pr_683 : Nat.Prime 683 := by norm_num

theorem pr_701 : Nat.Prime 701 := by norm_num

theorem pr_719 : Nat.Prime 719 := by norm_num

theorem pr_727 : Nat.Prime 727 := by norm_num

theorem pr_733 : Nat.Prime 733 := by norm_num

theorem pr_757 : Nat.Prime 757 := by norm_num

theorem pr_761 : Nat.Prime 761 := by norm_num

theorem pr_797 : Nat.Prime 797 := by norm_num

theorem pr_811 : Nat.Prime 811 := by norm_num

theorem pr_823 : Nat.Prime 823 := by norm_num

theorem pr_827 : Nat.Prime 827 := by norm_num

theorem pr_859 : Nat.Prime 859 := by norm_num

theorem pr_919 : Nat.Prime 919 := by norm_num

theorem pr_947 : Nat.Prime 947 := by norm_num

theorem pr_971 : Nat.Prime 971 := by norm_num

theorem pr_977 : Nat.Prime 977 := by norm_num

theorem pr_983 : Nat.Prime 983 := by norm_num

theorem pr_1013 : Nat.Prime 1013 := by norm_num

theorem pr_1021 : Nat.Prime 1021 := by norm_num

theorem pr_1031 : Nat.Prime 1031 := by norm_num

theorem pr_1049 : Nat.Prime 1049 := by norm_num

theorem pr_1069 : Nat.Prime 1069 := by norm_num

theorem pr_1129 : Nat.Prime 1129 := by norm_num

theorem pr_1181 : Nat.Prime 1181 := by norm_num

theorem pr_1193 : Nat.Prime 1193 := by norm_num

theorem pr_1213 : Nat.Prime 1213 := by norm_num

theorem pr_1223 : Nat.Prime 1223 := by norm_num

theorem pr_1237 : Nat.Prime 1237 := by norm_num

theorem pr_1259 : Nat.Prime 1259 := by norm_num

theorem pr_1279 : Nat.Prime 1279 := by norm_num

theorem pr_1319 : Nat.Prime 1319 := by norm_num

theorem pr_1327 : Nat.Prime 1327 := by norm_num

theorem pr_1409 : Nat.Prime 1409 := by norm_num

theorem pr_1523 : Nat.Prime 1523 := by norm_num

theorem pr_1559 : Nat.Prime 1559 := by norm_num

theorem pr_1571 : Nat.Prime 1571 := by norm_num

theorem pr_1609 : Nat.Prime 1609 := by norm_num

theorem pr_1621 : Nat.Prime 1621 := by norm_num

theorem pr_1657 : Nat.Prime 1657 := by norm_num

theorem pr_1699 : Nat.Prime 1699 := by norm_num

theorem pr_1721 : Nat.Prime 1721 := by norm_num

theorem pr_1753 : Nat.Prime 1753 := by norm_num

theorem pr_1823 : Nat.Prime 1823 := by norm_num

theorem pr_1867 : Nat.Prime 1867 := by norm_num

theorem pr_1877 : Nat.Prime 1877 := by norm_num

theorem pr_1879 : Nat.Prime 1879 := by norm_num

theorem pr_1951 : Nat.Prime 1951 := by norm_num

theorem pr_1973 : Nat.Prime 1973 := by norm_num

theorem pr_1987 : Nat.Prime 1987 := by norm_num

theorem pr_2039 : Nat.Prime 2039 := by norm_num

theorem pr_2087 : Nat.Prime 2087 := by norm_num

theorem pr_2089 : Nat.Prime 2089 := by norm_num

theorem pr_2207 : Nat.Prime 2207 := by norm_num

theorem pr_2237 : Nat.Prime 2237 := by norm_num

theorem pr_2411 : Nat.Prime 2411 := by norm_num

theorem pr_2543 : Nat.Prime 2543 := by norm_num

theorem pr_2621 : Nat.Prime 2621 := by norm_num

theorem pr_2657 : Nat.Prime 2657 := by norm_num

theorem pr_2767 : Nat.Prime 2767 := by norm_num

theorem pr_2939 : Nat.Prime 2939 := by norm_num

theorem pr_3251 : Nat.Prime 3251 := by norm_num

theorem pr_3301 : Nat.Prime 3301 := by norm_num

theorem pr_3389 : Nat.Prime 3389 := by norm_num

theorem pr_3391 : Nat.Prime 3391 := by norm_num

theorem pr_3463 : Nat.Prime 3463 := by norm_num

theorem pr_3499 : Nat.Prime 3499 := by norm_num

theorem pr_3769 : Nat.Prime 3769 := by norm_num

theorem pr_3797 : Nat.Prime 3797 := by norm_num

theorem pr_3821 : Nat.Prime 3821 := by norm_num

theorem pr_3833 : Nat.Prime 3833 := by norm_num

theorem pr_3967 : Nat.Prime 3967 := by norm_num

theorem pr_4057 : Nat.Prime 4057 := by norm_num

theorem pr_4091 : Nat.Prime 4091 := by norm_num

theorem pr_4337 : Nat.Prime 4337 := by norm_num

theorem pr_4729 : Nat.Prime 4729 := by norm_num

theorem pr_4903 : Nat.Prime 4903 := by norm_num

theorem pr_4933 : Nat.Prime 4933 := by norm_num

theorem pr_4951 : Nat.Prime 4951 := by norm_num

theorem pr_5273 : Nat.Prime 5273 := by norm_num

theorem pr_5431 : Nat.Prime 5431 := by norm_num

theorem pr_5507 : Nat.Prime 5507 := by norm_num

theorem pr_6089 : Nat.Prime 6089 := by norm_num

theorem pr_6367 : Nat.Prime 6367 := by norm_num

theorem pr_6733 : Nat.Prime 6733 := by norm_num

theorem pr_7253 : Nat.Prime 7253 := by norm_num

theorem pr_7541 : Nat.Prime 7541 := by norm_num

theorem pr_8447 : Nat.Prime 8447 := by norm_num

theorem pr_8623 : Nat.Prime 8623 := by norm_num

theorem pr_10139 : Nat.Prime 10139 :=
  lucas_cert 10139 2 2 [2, 37, 137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_37, pr_137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10949 : Nat.Prime 10949 :=
  lucas_cert 10949 2 2 [2, 2, 7, 17, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_17, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11113 : Nat.Prime 11113 :=
  lucas_cert 11113 13 2 [2, 2, 2, 3, 463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11287 : Nat.Prime 11287 :=
  lucas_cert 11287 3 2 [2, 3, 3, 3, 11, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_11, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11551 : Nat.Prime 11551 :=
  lucas_cert 11551 7 2 [2, 3, 5, 5, 7, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_7, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11633 : Nat.Prime 11633 :=
  lucas_cert 11633 3 2 [2, 2, 2, 2, 727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11923 : Nat.Prime 11923 :=
  lucas_cert 11923 5 2 [2, 3, 1987]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1987])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11987 : Nat.Prime 11987 :=
  lucas_cert 11987 2 2 [2, 13, 461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12113 : Nat.Prime 12113 :=
  lucas_cert 12113 3 2 [2, 2, 2, 2, 757]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_757])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12301 : Nat.Prime 12301 :=
  lucas_cert 12301 2 2 [2, 2, 3, 5, 5, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12323 : Nat.Prime 12323 :=
  lucas_cert 12323 2 2 [2, 61, 101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_61, pr_101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12619 : Nat.Prime 12619 :=
  lucas_cert 12619 2 2 [2, 3, 3, 701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12791 : Nat.Prime 12791 :=
  lucas_cert 12791 7 2 [2, 5, 1279]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_1279])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13859 : Nat.Prime 13859 :=
  lucas_cert 13859 2 2 [2, 13, 13, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_13, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14153 : Nat.Prime 14153 :=
  lucas_cert 14153 3 2 [2, 2, 2, 29, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_29, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15259 : Nat.Prime 15259 :=
  lucas_cert 15259 2 2 [2, 3, 2543]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2543])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15271 : Nat.Prime 15271 :=
  lucas_cert 15271 11 2 [2, 3, 5, 509]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_509])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15313 : Nat.Prime 15313 :=
  lucas_cert 15313 5 2 [2, 2, 2, 2, 3, 11, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15649 : Nat.Prime 15649 :=
  lucas_cert 15649 11 2 [2, 2, 2, 2, 2, 3, 163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16111 : Nat.Prime 16111 :=
  lucas_cert 16111 7 2 [2, 3, 3, 5, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17881 : Nat.Prime 17881 :=
  lucas_cert 17881 7 2 [2, 2, 2, 3, 5, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18043 : Nat.Prime 18043 :=
  lucas_cert 18043 2 2 [2, 3, 31, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18523 : Nat.Prime 18523 :=
  lucas_cert 18523 3 2 [2, 3, 3, 3, 7, 7, 7]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_7, pr_7])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18719 : Nat.Prime 18719 :=
  lucas_cert 18719 7 2 [2, 7, 7, 191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18913 : Nat.Prime 18913 :=
  lucas_cert 18913 7 2 [2, 2, 2, 2, 2, 3, 197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19309 : Nat.Prime 19309 :=
  lucas_cert 19309 6 2 [2, 2, 3, 1609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19777 : Nat.Prime 19777 :=
  lucas_cert 19777 11 2 [2, 2, 2, 2, 2, 2, 3, 103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20323 : Nat.Prime 20323 :=
  lucas_cert 20323 2 2 [2, 3, 3, 1129]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1129])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22709 : Nat.Prime 22709 :=
  lucas_cert 22709 2 2 [2, 2, 7, 811]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_811])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24851 : Nat.Prime 24851 :=
  lucas_cert 24851 2 2 [2, 5, 5, 7, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25583 : Nat.Prime 25583 :=
  lucas_cert 25583 5 2 [2, 12791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_12791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26153 : Nat.Prime 26153 :=
  lucas_cert 26153 3 2 [2, 2, 2, 7, 467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26407 : Nat.Prime 26407 :=
  lucas_cert 26407 5 2 [2, 3, 3, 3, 3, 163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27143 : Nat.Prime 27143 :=
  lucas_cert 27143 5 2 [2, 41, 331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27409 : Nat.Prime 27409 :=
  lucas_cert 27409 13 2 [2, 2, 2, 2, 3, 571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28547 : Nat.Prime 28547 :=
  lucas_cert 28547 2 2 [2, 7, 2039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_2039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29131 : Nat.Prime 29131 :=
  lucas_cert 29131 2 2 [2, 3, 5, 971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34849 : Nat.Prime 34849 :=
  lucas_cert 34849 7 2 [2, 2, 2, 2, 2, 3, 3, 11, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_11, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37181 : Nat.Prime 37181 :=
  lucas_cert 37181 2 2 [2, 2, 5, 11, 13, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_11, pr_13, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38321 : Nat.Prime 38321 :=
  lucas_cert 38321 3 2 [2, 2, 2, 2, 5, 479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40693 : Nat.Prime 40693 :=
  lucas_cert 40693 2 2 [2, 2, 3, 3391]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3391])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41243 : Nat.Prime 41243 :=
  lucas_cert 41243 2 2 [2, 17, 1213]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_1213])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42019 : Nat.Prime 42019 :=
  lucas_cert 42019 2 2 [2, 3, 47, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_47, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43753 : Nat.Prime 43753 :=
  lucas_cert 43753 7 2 [2, 2, 2, 3, 1823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_1823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44641 : Nat.Prime 44641 :=
  lucas_cert 44641 19 2 [2, 2, 2, 2, 2, 3, 3, 5, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45119 : Nat.Prime 45119 :=
  lucas_cert 45119 7 2 [2, 17, 1327]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_1327])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45691 : Nat.Prime 45691 :=
  lucas_cert 45691 7 2 [2, 3, 5, 1523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_1523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48221 : Nat.Prime 48221 :=
  lucas_cert 48221 2 2 [2, 2, 5, 2411]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_2411])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48859 : Nat.Prime 48859 :=
  lucas_cert 48859 2 2 [2, 3, 17, 479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51551 : Nat.Prime 51551 :=
  lucas_cert 51551 11 2 [2, 5, 5, 1031]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_1031])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55439 : Nat.Prime 55439 :=
  lucas_cert 55439 13 2 [2, 53, 523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_53, pr_523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_56171 : Nat.Prime 56171 :=
  lucas_cert 56171 2 2 [2, 5, 41, 137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_41, pr_137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61121 : Nat.Prime 61121 :=
  lucas_cert 61121 3 2 [2, 2, 2, 2, 2, 2, 5, 191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61253 : Nat.Prime 61253 :=
  lucas_cert 61253 2 2 [2, 2, 15313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_15313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62003 : Nat.Prime 62003 :=
  lucas_cert 62003 2 2 [2, 29, 1069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_1069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62983 : Nat.Prime 62983 :=
  lucas_cert 62983 5 2 [2, 3, 3, 3499]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3499])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67733 : Nat.Prime 67733 :=
  lucas_cert 67733 2 3 [2, 2, 7, 41, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_41, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68737 : Nat.Prime 68737 :=
  lucas_cert 68737 5 3 [2, 2, 2, 2, 2, 2, 2, 3, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_69109 : Nat.Prime 69109 :=
  lucas_cert 69109 2 3 [2, 2, 3, 13, 443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_13, pr_443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70753 : Nat.Prime 70753 :=
  lucas_cert 70753 5 3 [2, 2, 2, 2, 2, 3, 11, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_72547 : Nat.Prime 72547 :=
  lucas_cert 72547 2 3 [2, 3, 107, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_107, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_73939 : Nat.Prime 73939 :=
  lucas_cert 73939 2 3 [2, 3, 12323]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_12323])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_82487 : Nat.Prime 82487 :=
  lucas_cert 82487 5 3 [2, 41243]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_41243])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_99577 : Nat.Prime 99577 :=
  lucas_cert 99577 5 3 [2, 2, 2, 3, 3, 3, 461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_104087 : Nat.Prime 104087 :=
  lucas_cert 104087 5 3 [2, 71, 733]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_71, pr_733])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_108533 : Nat.Prime 108533 :=
  lucas_cert 108533 2 3 [2, 2, 43, 631]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_43, pr_631])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_110641 : Nat.Prime 110641 :=
  lucas_cert 110641 13 3 [2, 2, 2, 2, 3, 5, 461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_110647 : Nat.Prime 110647 :=
  lucas_cert 110647 3 3 [2, 3, 3, 3, 3, 683]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_683])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_117701 : Nat.Prime 117701 :=
  lucas_cert 117701 2 3 [2, 2, 5, 5, 11, 107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_11, pr_107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_118259 : Nat.Prime 118259 :=
  lucas_cert 118259 2 3 [2, 7, 8447]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_8447])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_119827 : Nat.Prime 119827 :=
  lucas_cert 119827 3 3 [2, 3, 3, 3, 7, 317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_126127 : Nat.Prime 126127 :=
  lucas_cert 126127 5 3 [2, 3, 3, 7, 7, 11, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_7, pr_11, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_141871 : Nat.Prime 141871 :=
  lucas_cert 141871 6 3 [2, 3, 5, 4729]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_4729])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_143461 : Nat.Prime 143461 :=
  lucas_cert 143461 10 3 [2, 2, 3, 3, 5, 797]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_797])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_148073 : Nat.Prime 148073 :=
  lucas_cert 148073 3 3 [2, 2, 2, 83, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_83, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_151429 : Nat.Prime 151429 :=
  lucas_cert 151429 6 3 [2, 2, 3, 12619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_12619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_153151 : Nat.Prime 153151 :=
  lucas_cert 153151 3 3 [2, 3, 5, 5, 1021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_1021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_156491 : Nat.Prime 156491 :=
  lucas_cert 156491 2 3 [2, 5, 15649]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_15649])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_163901 : Nat.Prime 163901 :=
  lucas_cert 163901 3 3 [2, 2, 5, 5, 11, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_11, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_194027 : Nat.Prime 194027 :=
  lucas_cert 194027 2 3 [2, 7, 13859]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13859])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_212633 : Nat.Prime 212633 :=
  lucas_cert 212633 3 3 [2, 2, 2, 7, 3797]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_3797])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_224629 : Nat.Prime 224629 :=
  lucas_cert 224629 23 3 [2, 2, 3, 18719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_18719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_235901 : Nat.Prime 235901 :=
  lucas_cert 235901 2 3 [2, 2, 5, 5, 7, 337]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_7, pr_337])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_243121 : Nat.Prime 243121 :=
  lucas_cert 243121 13 3 [2, 2, 2, 2, 3, 5, 1013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_1013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_251347 : Nat.Prime 251347 :=
  lucas_cert 251347 2 3 [2, 3, 163, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_163, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_267763 : Nat.Prime 267763 :=
  lucas_cert 267763 5 3 [2, 3, 11, 4057]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_4057])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_292231 : Nat.Prime 292231 :=
  lucas_cert 292231 11 3 [2, 3, 3, 5, 17, 191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_17, pr_191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_345311 : Nat.Prime 345311 :=
  lucas_cert 345311 13 3 [2, 5, 7, 4933]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_4933])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_363463 : Nat.Prime 363463 :=
  lucas_cert 363463 3 3 [2, 3, 11, 5507]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_5507])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_366217 : Nat.Prime 366217 :=
  lucas_cert 366217 5 3 [2, 2, 2, 3, 15259]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_15259])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_373273 : Nat.Prime 373273 :=
  lucas_cert 373273 7 3 [2, 2, 2, 3, 103, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_103, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_408763 : Nat.Prime 408763 :=
  lucas_cert 408763 3 3 [2, 3, 3, 22709]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_22709])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_424519 : Nat.Prime 424519 :=
  lucas_cert 424519 3 3 [2, 3, 70753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_70753])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_443237 : Nat.Prime 443237 :=
  lucas_cert 443237 2 3 [2, 2, 29, 3821]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_29, pr_3821])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_451921 : Nat.Prime 451921 :=
  lucas_cert 451921 13 3 [2, 2, 2, 2, 3, 5, 7, 269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_499729 : Nat.Prime 499729 :=
  lucas_cert 499729 11 3 [2, 2, 2, 2, 3, 29, 359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_29, pr_359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_538751 : Nat.Prime 538751 :=
  lucas_cert 538751 11 3 [2, 5, 5, 5, 5, 431]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_5, pr_431])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_613993 : Nat.Prime 613993 :=
  lucas_cert 613993 5 3 [2, 2, 2, 3, 25583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_25583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_632459 : Nat.Prime 632459 :=
  lucas_cert 632459 2 3 [2, 463, 683]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_463, pr_683])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_643303 : Nat.Prime 643303 :=
  lucas_cert 643303 6 3 [2, 3, 3, 3, 3, 11, 19, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_11, pr_19, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_694651 : Nat.Prime 694651 :=
  lucas_cert 694651 12 3 [2, 3, 5, 5, 11, 421]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_11, pr_421])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_728209 : Nat.Prime 728209 :=
  lucas_cert 728209 19 3 [2, 2, 2, 2, 3, 3, 13, 389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_13, pr_389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_828829 : Nat.Prime 828829 :=
  lucas_cert 828829 2 3 [2, 2, 3, 3, 7, 11, 13, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_7, pr_11, pr_13, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_840473 : Nat.Prime 840473 :=
  lucas_cert 840473 3 3 [2, 2, 2, 31, 3389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_31, pr_3389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1001549 : Nat.Prime 1001549 :=
  lucas_cert 1001549 2 3 [2, 2, 31, 41, 197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_31, pr_41, pr_197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1071053 : Nat.Prime 1071053 :=
  lucas_cert 1071053 2 3 [2, 2, 267763]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_267763])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1108781 : Nat.Prime 1108781 :=
  lucas_cert 1108781 3 3 [2, 2, 5, 55439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_55439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1151473 : Nat.Prime 1151473 :=
  lucas_cert 1151473 30 3 [2, 2, 2, 2, 3, 7, 23, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_23, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1195189 : Nat.Prime 1195189 :=
  lucas_cert 1195189 11 3 [2, 2, 3, 137, 727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_137, pr_727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1203329 : Nat.Prime 1203329 :=
  lucas_cert 1203329 3 3 [2, 2, 2, 2, 2, 2, 2, 7, 17, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_17, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1642339 : Nat.Prime 1642339 :=
  lucas_cert 1642339 2 3 [2, 3, 3, 23, 3967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_23, pr_3967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1693889 : Nat.Prime 1693889 :=
  lucas_cert 1693889 3 3 [2, 2, 2, 2, 2, 2, 7, 19, 199]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_19, pr_199])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1998917 : Nat.Prime 1998917 :=
  lucas_cert 1998917 2 3 [2, 2, 499729]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_499729])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2017019 : Nat.Prime 2017019 :=
  lucas_cert 2017019 2 3 [2, 37, 97, 281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_37, pr_97, pr_281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2212633 : Nat.Prime 2212633 :=
  lucas_cert 2212633 5 3 [2, 2, 2, 3, 3, 79, 389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_79, pr_389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2239639 : Nat.Prime 2239639 :=
  lucas_cert 2239639 6 3 [2, 3, 373273]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_373273])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2458031 : Nat.Prime 2458031 :=
  lucas_cert 2458031 11 3 [2, 5, 17, 19, 761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_19, pr_761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2594869 : Nat.Prime 2594869 :=
  lucas_cert 2594869 6 3 [2, 2, 3, 19, 19, 599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_19, pr_19, pr_599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2643457 : Nat.Prime 2643457 :=
  lucas_cert 2643457 15 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1721]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_1721])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2713411 : Nat.Prime 2713411 :=
  lucas_cert 2713411 7 3 [2, 3, 3, 5, 7, 59, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_59, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2715997 : Nat.Prime 2715997 :=
  lucas_cert 2715997 5 3 [2, 2, 3, 239, 947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_239, pr_947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3140911 : Nat.Prime 3140911 :=
  lucas_cert 3140911 7 3 [2, 3, 3, 3, 5, 11633]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_11633])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3142019 : Nat.Prime 3142019 :=
  lucas_cert 3142019 2 3 [2, 11, 251, 569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_251, pr_569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3315317 : Nat.Prime 3315317 :=
  lucas_cert 3315317 2 3 [2, 2, 828829]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_828829])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3407681 : Nat.Prime 3407681 :=
  lucas_cert 3407681 3 3 [2, 2, 2, 2, 2, 2, 5, 23, 463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_23, pr_463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3545897 : Nat.Prime 3545897 :=
  lucas_cert 3545897 3 3 [2, 2, 2, 443237]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_443237])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4176217 : Nat.Prime 4176217 :=
  lucas_cert 4176217 7 3 [2, 2, 2, 3, 3, 11, 5273]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_11, pr_5273])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4605893 : Nat.Prime 4605893 :=
  lucas_cert 4605893 2 3 [2, 2, 1151473]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1151473])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4916063 : Nat.Prime 4916063 :=
  lucas_cert 4916063 5 3 [2, 2458031]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_2458031])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5051999 : Nat.Prime 5051999 :=
  lucas_cert 5051999 7 3 [2, 7, 7, 51551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_51551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5444797 : Nat.Prime 5444797 :=
  lucas_cert 5444797 5 3 [2, 2, 3, 7, 53, 1223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_53, pr_1223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6501217 : Nat.Prime 6501217 :=
  lucas_cert 6501217 5 3 [2, 2, 2, 2, 2, 3, 241, 281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_241, pr_281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6561857 : Nat.Prime 6561857 :=
  lucas_cert 6561857 3 3 [2, 2, 2, 2, 2, 2, 7, 97, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_97, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6632413 : Nat.Prime 6632413 :=
  lucas_cert 6632413 2 3 [2, 2, 3, 439, 1259]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_439, pr_1259])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7701247 : Nat.Prime 7701247 :=
  lucas_cert 7701247 3 3 [2, 3, 3, 7, 61121]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_61121])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8659121 : Nat.Prime 8659121 :=
  lucas_cert 8659121 15 3 [2, 2, 2, 2, 5, 17, 6367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_17, pr_6367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9730951 : Nat.Prime 9730951 :=
  lucas_cert 9730951 12 3 [2, 3, 5, 5, 29, 2237]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_29, pr_2237])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10211083 : Nat.Prime 10211083 :=
  lucas_cert 10211083 2 3 [2, 3, 7, 243121]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_243121])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12735571 : Nat.Prime 12735571 :=
  lucas_cert 12735571 2 3 [2, 3, 5, 424519]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_424519])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12757981 : Nat.Prime 12757981 :=
  lucas_cert 12757981 2 3 [2, 2, 3, 5, 212633]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_212633])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13551113 : Nat.Prime 13551113 :=
  lucas_cert 13551113 3 3 [2, 2, 2, 1693889]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_1693889])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13897943 : Nat.Prime 13897943 :=
  lucas_cert 13897943 5 3 [2, 17, 408763]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_408763])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14597161 : Nat.Prime 14597161 :=
  lucas_cert 14597161 7 3 [2, 2, 2, 3, 5, 103, 1181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_103, pr_1181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18625349 : Nat.Prime 18625349 :=
  lucas_cert 18625349 2 4 [2, 2, 7, 47, 14153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_47, pr_14153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21936791 : Nat.Prime 21936791 :=
  lucas_cert 21936791 13 4 [2, 5, 59, 37181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_59, pr_37181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30190243 : Nat.Prime 30190243 :=
  lucas_cert 30190243 5 4 [2, 3, 61, 82487]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_61, pr_82487])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31313141 : Nat.Prime 31313141 :=
  lucas_cert 31313141 2 4 [2, 2, 5, 19, 19, 4337]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_19, pr_19, pr_4337])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33385343 : Nat.Prime 33385343 :=
  lucas_cert 33385343 5 4 [2, 479, 34849]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_479, pr_34849])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33702457 : Nat.Prime 33702457 :=
  lucas_cert 33702457 5 4 [2, 2, 2, 3, 31, 97, 467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_31, pr_97, pr_467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49272059 : Nat.Prime 49272059 :=
  lucas_cert 49272059 6 4 [2, 11, 2239639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_2239639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49418381 : Nat.Prime 49418381 :=
  lucas_cert 49418381 3 4 [2, 2, 5, 11, 224629]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_11, pr_224629])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52943941 : Nat.Prime 52943941 :=
  lucas_cert 52943941 2 4 [2, 2, 3, 3, 5, 7, 42019]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_7, pr_42019])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54442987 : Nat.Prime 54442987 :=
  lucas_cert 54442987 3 4 [2, 3, 13, 677, 1031]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_677, pr_1031])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_83207381 : Nat.Prime 83207381 :=
  lucas_cert 83207381 3 4 [2, 2, 5, 29, 143461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_29, pr_143461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_99759313 : Nat.Prime 99759313 :=
  lucas_cert 99759313 7 4 [2, 2, 2, 2, 3, 3, 43, 16111]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_43, pr_16111])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_110290009 : Nat.Prime 110290009 :=
  lucas_cert 110290009 17 4 [2, 2, 2, 3, 257, 17881]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_257, pr_17881])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_121606801 : Nat.Prime 121606801 :=
  lucas_cert 121606801 19 4 [2, 2, 2, 2, 3, 5, 5, 7, 31, 467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_7, pr_31, pr_467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_131918263 : Nat.Prime 131918263 :=
  lucas_cert 131918263 3 4 [2, 3, 7, 3140911]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_3140911])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_142510153 : Nat.Prime 142510153 :=
  lucas_cert 142510153 10 4 [2, 2, 2, 3, 61, 311, 313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_61, pr_311, pr_313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_150327409 : Nat.Prime 150327409 :=
  lucas_cert 150327409 39 4 [2, 2, 2, 2, 3, 7, 11, 89, 457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_11, pr_89, pr_457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_157581869 : Nat.Prime 157581869 :=
  lucas_cert 157581869 2 4 [2, 2, 167, 235901]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_167, pr_235901])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_213548833 : Nat.Prime 213548833 :=
  lucas_cert 213548833 10 4 [2, 2, 2, 2, 2, 3, 3, 3, 7, 17, 31, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_17, pr_31, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_222625201 : Nat.Prime 222625201 :=
  lucas_cert 222625201 11 4 [2, 2, 2, 2, 3, 5, 5, 7, 17, 1559]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_7, pr_17, pr_1559])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_306253741 : Nat.Prime 306253741 :=
  lucas_cert 306253741 2 4 [2, 2, 3, 5, 13, 23, 43, 397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_13, pr_23, pr_43, pr_397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_475150199 : Nat.Prime 475150199 :=
  lucas_cert 475150199 17 4 [2, 67, 3545897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_67, pr_3545897])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_488618569 : Nat.Prime 488618569 :=
  lucas_cert 488618569 7 4 [2, 2, 2, 3, 3, 3, 3, 3, 251347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_251347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_501578941 : Nat.Prime 501578941 :=
  lucas_cert 501578941 2 4 [2, 2, 3, 5, 23, 363463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_23, pr_363463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_542499493 : Nat.Prime 542499493 :=
  lucas_cert 542499493 2 4 [2, 2, 3, 233, 194027]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_233, pr_194027])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_570040613 : Nat.Prime 570040613 :=
  lucas_cert 570040613 2 4 [2, 2, 142510153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_142510153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_604808053 : Nat.Prime 604808053 :=
  lucas_cert 604808053 2 4 [2, 2, 3, 83, 509, 1193]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_83, pr_509, pr_1193])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_653835179 : Nat.Prime 653835179 :=
  lucas_cert 653835179 2 4 [2, 67, 1409, 3463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_67, pr_1409, pr_3463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_740072539 : Nat.Prime 740072539 :=
  lucas_cert 740072539 2 4 [2, 3, 3, 3, 3, 3, 919, 1657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_919, pr_1657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_899824199 : Nat.Prime 899824199 :=
  lucas_cert 899824199 7 4 [2, 7, 13, 113, 43753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13, pr_113, pr_43753])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_909876787 : Nat.Prime 909876787 :=
  lucas_cert 909876787 5 4 [2, 3, 7, 7, 7, 13, 71, 479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_7, pr_13, pr_71, pr_479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1502797379 : Nat.Prime 1502797379 :=
  lucas_cert 1502797379 2 4 [2, 59, 12735571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_59, pr_12735571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2460746021 : Nat.Prime 2460746021 :=
  lucas_cert 2460746021 2 4 [2, 2, 5, 4951, 24851]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_4951, pr_24851])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2469726529 : Nat.Prime 2469726529 :=
  lucas_cert 2469726529 19 4 [2, 2, 2, 2, 2, 2, 3, 229, 56171]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_229, pr_56171])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2535980413 : Nat.Prime 2535980413 :=
  lucas_cert 2535980413 2 4 [2, 2, 3, 7, 30190243]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_30190243])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2741051069 : Nat.Prime 2741051069 :=
  lucas_cert 2741051069 2 4 [2, 2, 7, 157, 367, 1699]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_157, pr_367, pr_1699])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6006583043 : Nat.Prime 6006583043 :=
  lucas_cert 6006583043 2 5 [2, 27143, 110647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_27143, pr_110647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6293443049 : Nat.Prime 6293443049 :=
  lucas_cert 6293443049 3 5 [2, 2, 2, 479, 1642339]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_479, pr_1642339])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6870297251 : Nat.Prime 6870297251 :=
  lucas_cert 6870297251 2 5 [2, 5, 5, 5, 53, 67, 71, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_53, pr_67, pr_71, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8239812257 : Nat.Prime 8239812257 :=
  lucas_cert 8239812257 3 5 [2, 2, 2, 2, 2, 13, 439, 45119]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_439, pr_45119])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9128153729 : Nat.Prime 9128153729 :=
  lucas_cert 9128153729 3 5 [2, 2, 2, 2, 2, 2, 2, 983, 72547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_983, pr_72547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9905467643 : Nat.Prime 9905467643 :=
  lucas_cert 9905467643 2 5 [2, 7, 11551, 61253]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11551, pr_61253])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10629557231 : Nat.Prime 10629557231 :=
  lucas_cert 10629557231 13 5 [2, 5, 1973, 538751]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_1973, pr_538751])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14397471461 : Nat.Prime 14397471461 :=
  lucas_cert 14397471461 2 5 [2, 2, 5, 23, 47, 59, 11287]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_23, pr_47, pr_59, pr_11287])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14614478479 : Nat.Prime 14614478479 :=
  lucas_cert 14614478479 3 5 [2, 3, 3, 11987, 67733]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11987, pr_67733])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14633409083 : Nat.Prime 14633409083 :=
  lucas_cert 14633409083 2 5 [2, 44641, 163901]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_44641, pr_163901])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29266818167 : Nat.Prime 29266818167 :=
  lucas_cert 29266818167 5 5 [2, 14633409083]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_14633409083])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45957593887 : Nat.Prime 45957593887 :=
  lucas_cert 45957593887 3 5 [2, 3, 127, 4903, 12301]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_127, pr_4903, pr_12301])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48089516129 : Nat.Prime 48089516129 :=
  lucas_cert 48089516129 3 5 [2, 2, 2, 2, 2, 1502797379]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_1502797379])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48919673417 : Nat.Prime 48919673417 :=
  lucas_cert 48919673417 3 5 [2, 2, 2, 17, 349, 467, 2207]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_349, pr_467, pr_2207])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52087820507 : Nat.Prime 52087820507 :=
  lucas_cert 52087820507 2 5 [2, 313, 83207381]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_313, pr_83207381])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53870029021 : Nat.Prime 53870029021 :=
  lucas_cert 53870029021 10 5 [2, 2, 3, 3, 3, 5, 99759313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_99759313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54208162937 : Nat.Prime 54208162937 :=
  lucas_cert 54208162937 3 5 [2, 2, 2, 43, 157581869]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_43, pr_157581869])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55764739241 : Nat.Prime 55764739241 :=
  lucas_cert 55764739241 3 5 [2, 2, 2, 5, 7, 23, 8659121]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_7, pr_23, pr_8659121])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_104626809569 : Nat.Prime 104626809569 :=
  lucas_cert 104626809569 3 5 [2, 2, 2, 2, 2, 1621, 2017019]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_1621, pr_2017019])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_122288051993 : Nat.Prime 122288051993 :=
  lucas_cert 122288051993 3 5 [2, 2, 2, 83, 101, 659, 2767]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_83, pr_101, pr_659, pr_2767])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_124729093939 : Nat.Prime 124729093939 :=
  lucas_cert 124729093939 2 5 [2, 3, 28547, 728209]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_28547, pr_728209])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_131430507487 : Nat.Prime 131430507487 :=
  lucas_cert 131430507487 5 5 [2, 3, 37, 20323, 29131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_37, pr_20323, pr_29131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_141887164189 : Nat.Prime 141887164189 :=
  lucas_cert 141887164189 6 5 [2, 2, 3, 7, 7, 11, 21936791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_7, pr_11, pr_21936791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_209115364867 : Nat.Prime 209115364867 :=
  lucas_cert 209115364867 2 5 [2, 3, 37, 53, 151, 117701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_37, pr_53, pr_151, pr_117701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_261359700379 : Nat.Prime 261359700379 :=
  lucas_cert 261359700379 2 5 [2, 3, 7, 1877, 3315317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_1877, pr_3315317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_276368488007 : Nat.Prime 276368488007 :=
  lucas_cert 276368488007 5 5 [2, 13, 10629557231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_10629557231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_507004719751 : Nat.Prime 507004719751 :=
  lucas_cert 507004719751 3 5 [2, 3, 3, 5, 5, 5, 367, 613993]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_5, pr_367, pr_613993])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_731864824711 : Nat.Prime 731864824711 :=
  lucas_cert 731864824711 12 5 [2, 3, 5, 23, 109, 9730951]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_23, pr_109, pr_9730951])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1003765306339 : Nat.Prime 1003765306339 :=
  lucas_cert 1003765306339 3 5 [2, 3, 3, 55764739241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_55764739241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1485649679399 : Nat.Prime 1485649679399 :=
  lucas_cert 1485649679399 7 6 [2, 271, 2741051069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_271, pr_2741051069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1721327203279 : Nat.Prime 1721327203279 :=
  lucas_cert 1721327203279 13 6 [2, 3, 3, 23, 823, 5051999]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_23, pr_823, pr_5051999])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3094617845789 : Nat.Prime 3094617845789 :=
  lucas_cert 3094617845789 2 6 [2, 2, 7, 40693, 2715997]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_40693, pr_2715997])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4695048453101 : Nat.Prime 4695048453101 :=
  lucas_cert 4695048453101 2 6 [2, 2, 5, 5, 8623, 5444797]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_8623, pr_5444797])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4695191662783 : Nat.Prime 4695191662783 :=
  lucas_cert 4695191662783 3 6 [2, 3, 79, 9905467643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_79, pr_9905467643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4776428166707 : Nat.Prime 4776428166707 :=
  lucas_cert 4776428166707 5 6 [2, 7, 461, 740072539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_461, pr_740072539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6159269311697 : Nat.Prime 6159269311697 :=
  lucas_cert 6159269311697 3 6 [2, 2, 2, 2, 141871, 2713411]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_141871, pr_2713411])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12773054190647 : Nat.Prime 12773054190647 :=
  lucas_cert 12773054190647 5 6 [2, 19, 23, 14614478479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_23, pr_14614478479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25644337388947 : Nat.Prime 25644337388947 :=
  lucas_cert 25644337388947 2 6 [2, 3, 3, 31, 45957593887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_31, pr_45957593887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42994320196759 : Nat.Prime 42994320196759 :=
  lucas_cert 42994320196759 6 6 [2, 3, 7, 149, 6870297251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_149, pr_6870297251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_76638325143883 : Nat.Prime 76638325143883 :=
  lucas_cert 76638325143883 5 6 [2, 3, 12773054190647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_12773054190647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_100376530633901 : Nat.Prime 100376530633901 :=
  lucas_cert 100376530633901 13 6 [2, 2, 5, 5, 1003765306339]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_1003765306339])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_108902775905377 : Nat.Prime 108902775905377 :=
  lucas_cert 108902775905377 5 6 [2, 2, 2, 2, 2, 3, 461, 2460746021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_461, pr_2460746021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_126699772178839 : Nat.Prime 126699772178839 :=
  lucas_cert 126699772178839 15 6 [2, 3, 23, 1879, 488618569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_1879, pr_488618569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_178411841217839 : Nat.Prime 178411841217839 :=
  lucas_cert 178411841217839 11 6 [2, 19, 4695048453101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_4695048453101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_448747600991881 : Nat.Prime 448747600991881 :=
  lucas_cert 448747600991881 53 7 [2, 2, 2, 3, 5, 463, 7541, 1071053]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_463, pr_7541, pr_1071053])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_989482187915659 : Nat.Prime 989482187915659 :=
  lucas_cert 989482187915659 2 7 [2, 3, 3, 17, 1951, 15271, 108533]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_17, pr_1951, pr_15271, pr_108533])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1200419189679223 : Nat.Prime 1200419189679223 :=
  lucas_cert 1200419189679223 6 7 [2, 3, 3, 19, 840473, 4176217]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_19, pr_840473, pr_4176217])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2356759188941953 : Nat.Prime 2356759188941953 :=
  lucas_cert 2356759188941953 5 7 [2, 2, 2, 2, 2, 2, 2, 3, 61, 463, 2939, 73939]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_61, pr_463, pr_2939, pr_73939])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3011295919017031 : Nat.Prime 3011295919017031 :=
  lucas_cert 3011295919017031 3 7 [2, 3, 5, 100376530633901]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_100376530633901])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3378207686801993 : Nat.Prime 3378207686801993 :=
  lucas_cert 3378207686801993 3 7 [2, 2, 2, 11, 11, 67, 52087820507]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_11, pr_67, pr_52087820507])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7346634519056267 : Nat.Prime 7346634519056267 :=
  lucas_cert 7346634519056267 2 7 [2, 7, 7, 47, 1753, 909876787]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_47, pr_1753, pr_909876787])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9516375589637513 : Nat.Prime 9516375589637513 :=
  lucas_cert 9516375589637513 3 7 [2, 2, 2, 467, 19309, 131918263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_467, pr_19309, pr_131918263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9757966912332139 : Nat.Prime 9757966912332139 :=
  lucas_cert 9757966912332139 2 7 [2, 3, 3, 18523, 29266818167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_18523, pr_29266818167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23747572509975817 : Nat.Prime 23747572509975817 :=
  lucas_cert 23747572509975817 5 7 [2, 2, 2, 3, 989482187915659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_989482187915659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31910877061127941 : Nat.Prime 31910877061127941 :=
  lucas_cert 31910877061127941 2 7 [2, 2, 3, 5, 1049, 507004719751]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_1049, pr_507004719751])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42585726795824059 : Nat.Prime 42585726795824059 :=
  lucas_cert 42585726795824059 2 7 [2, 3, 7, 11, 6632413, 13897943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_6632413, pr_13897943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_102908977684565357 : Nat.Prime 102908977684565357 :=
  lucas_cert 102908977684565357 2 8 [2, 2, 17, 479, 1195189, 2643457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_479, pr_1195189, pr_2643457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_133116327626495251 : Nat.Prime 133116327626495251 :=
  lucas_cert 133116327626495251 3 8 [2, 3, 5, 5, 5, 17, 73, 467, 306253741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_5, pr_17, pr_73, pr_467, pr_306253741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_254817778699427653 : Nat.Prime 254817778699427653 :=
  lucas_cert 254817778699427653 5 8 [2, 2, 3, 3, 41, 18913, 9128153729]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_41, pr_18913, pr_9128153729])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_358228856441770927 : Nat.Prime 358228856441770927 :=
  lucas_cert 358228856441770927 3 8 [2, 3, 67, 461, 3391, 570040613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_67, pr_461, pr_3391, pr_570040613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1027915156324988809 : Nat.Prime 1027915156324988809 :=
  lucas_cert 1027915156324988809 7 8 [2, 2, 2, 3, 37, 43, 103, 261359700379]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_37, pr_43, pr_103, pr_261359700379])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1117782826413342473 : Nat.Prime 1117782826413342473 :=
  lucas_cert 1117782826413342473 3 8 [2, 2, 2, 491, 613, 977, 475150199]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_491, pr_613, pr_977, pr_475150199])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6224050496636423881 : Nat.Prime 6224050496636423881 :=
  lucas_cert 6224050496636423881 19 8 [2, 2, 2, 3, 5, 11, 13, 6733, 53870029021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_11, pr_13, pr_6733, pr_53870029021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7099353734763245383 : Nat.Prime 7099353734763245383 :=
  lucas_cert 7099353734763245383 7 8 [2, 3, 3, 7, 167, 461, 731864824711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_167, pr_461, pr_731864824711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11514834550232898307 : Nat.Prime 11514834550232898307 :=
  lucas_cert 11514834550232898307 2 8 [2, 3, 23, 23, 859, 19777, 213548833]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_23, pr_859, pr_19777, pr_213548833])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14879509507523890511 : Nat.Prime 14879509507523890511 :=
  lucas_cert 14879509507523890511 7 8 [2, 5, 1001549, 1485649679399]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_1001549, pr_1485649679399])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24767360813398956877 : Nat.Prime 24767360813398956877 :=
  lucas_cert 24767360813398956877 5 9 [2, 2, 3, 3, 47, 191, 76638325143883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_47, pr_191, pr_76638325143883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29690251068041462953 : Nat.Prime 29690251068041462953 :=
  lucas_cert 29690251068041462953 7 9 [2, 2, 2, 3, 3, 71, 1237, 4695191662783]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_71, pr_1237, pr_4695191662783])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52844412413227870297 : Nat.Prime 52844412413227870297 :=
  lucas_cert 52844412413227870297 13 9 [2, 2, 2, 3, 3, 23, 31910877061127941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_23, pr_31910877061127941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86851280983268103839 : Nat.Prime 86851280983268103839 :=
  lucas_cert 86851280983268103839 11 9 [2, 1327, 156491, 209115364867]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_1327, pr_156491, pr_209115364867])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_97253970907415891249 : Nat.Prime 97253970907415891249 :=
  lucas_cert 97253970907415891249 3 9 [2, 2, 2, 2, 4091, 27409, 54208162937]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_4091, pr_27409, pr_54208162937])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_116896160751700154057 : Nat.Prime 116896160751700154057 :=
  lucas_cert 116896160751700154057 3 9 [2, 2, 2, 5431, 49418381, 54442987]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5431, pr_49418381, pr_54442987])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_173511581586949834027 : Nat.Prime 173511581586949834027 :=
  lucas_cert 173511581586949834027 2 9 [2, 3, 19, 19, 449, 178411841217839]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_19, pr_449, pr_178411841217839])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_194507941814831782499 : Nat.Prime 194507941814831782499 :=
  lucas_cert 194507941814831782499 2 9 [2, 97253970907415891249]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_97253970907415891249])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1634672388727413217111 : Nat.Prime 1634672388727413217111 :=
  lucas_cert 1634672388727413217111 6 9 [2, 3, 5, 17, 222625201, 14397471461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_222625201, pr_14397471461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1956781699837369401401 : Nat.Prime 1956781699837369401401 :=
  lucas_cert 1956781699837369401401 13 9 [2, 2, 2, 5, 5, 47, 2657, 119827, 653835179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_47, pr_2657, pr_119827, pr_653835179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11310921291356461685467 : Nat.Prime 11310921291356461685467 :=
  lucas_cert 11310921291356461685467 2 10 [2, 3, 3, 47, 563, 23747572509975817]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_47, pr_563, pr_23747572509975817])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14007873301631936054221 : Nat.Prime 14007873301631936054221 :=
  lucas_cert 14007873301631936054221 6 10 [2, 2, 3, 5, 69109, 3378207686801993]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_69109, pr_3378207686801993])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15752021925191808862439 : Nat.Prime 15752021925191808862439 :=
  lucas_cert 15752021925191808862439 7 10 [2, 7, 153151, 7346634519056267]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_153151, pr_7346634519056267])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16495302940585252550201 : Nat.Prime 16495302940585252550201 :=
  lucas_cert 16495302940585252550201 3 10 [2, 2, 2, 5, 5, 7, 48859, 7701247, 31313141]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_7, pr_48859, pr_7701247, pr_31313141])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20228825948742505379897 : Nat.Prime 20228825948742505379897 :=
  lucas_cert 20228825948742505379897 3 10 [2, 2, 2, 13, 194507941814831782499]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_194507941814831782499])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48392871653037659709457 : Nat.Prime 48392871653037659709457 :=
  lucas_cert 48392871653037659709457 5 10 [2, 2, 2, 2, 3, 3, 11, 126127, 4916063, 49272059]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_11, pr_126127, pr_4916063, pr_49272059])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_76834966209858049526107 : Nat.Prime 76834966209858049526107 :=
  lucas_cert 76834966209858049526107 3 10 [2, 3, 463, 643303, 42994320196759]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_463, pr_643303, pr_42994320196759])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86937537337017568769809 : Nat.Prime 86937537337017568769809 :=
  lucas_cert 86937537337017568769809 7 10 [2, 2, 2, 2, 3, 3, 97, 6224050496636423881]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_97, pr_6224050496636423881])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_101677786809952602739823 : Nat.Prime 101677786809952602739823 :=
  lucas_cert 101677786809952602739823 5 10 [2, 293, 173511581586949834027]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_293, pr_173511581586949834027])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_107888377656009272329327 : Nat.Prime 107888377656009272329327 :=
  lucas_cert 107888377656009272329327 3 10 [2, 3, 11, 1634672388727413217111]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_1634672388727413217111])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_401853213581039711698703 : Nat.Prime 401853213581039711698703 :=
  lucas_cert 401853213581039711698703 10 10 [2, 11, 29, 1319, 3769, 126699772178839]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_29, pr_1319, pr_3769, pr_126699772178839])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_759355003952701949854003 : Nat.Prime 759355003952701949854003 :=
  lucas_cert 759355003952701949854003 14 10 [2, 3, 31, 467, 521, 118259, 141887164189]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_467, pr_521, pr_118259, pr_141887164189])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1942679952241168269329647 : Nat.Prime 1942679952241168269329647 :=
  lucas_cert 1942679952241168269329647 3 11 [2, 3, 104626809569, 3094617845789]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_104626809569, pr_3094617845789])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23023204647681175117760813 : Nat.Prime 23023204647681175117760813 :=
  lucas_cert 23023204647681175117760813 2 11 [2, 2, 491, 613, 11923, 632459, 2535980413]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_491, pr_613, pr_11923, pr_632459, pr_2535980413])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29748309671463188254061597 : Nat.Prime 29748309671463188254061597 :=
  lucas_cert 29748309671463188254061597 2 11 [2, 2, 2469726529, 3011295919017031]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2469726529, pr_3011295919017031])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_46046409295362350235521627 : Nat.Prime 46046409295362350235521627 :=
  lucas_cert 46046409295362350235521627 2 11 [2, 23023204647681175117760813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_23023204647681175117760813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_168136062961000623237172409 : Nat.Prime 168136062961000623237172409 :=
  lucas_cert 168136062961000623237172409 3 11 [2, 2, 2, 68737, 4605893, 6501217, 10211083]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_68737, pr_4605893, pr_6501217, pr_10211083])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_203983791019025315970919441 : Nat.Prime 203983791019025315970919441 :=
  lucas_cert 203983791019025315970919441 11 11 [2, 2, 2, 2, 3, 5, 239, 239, 14879509507523890511]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_239, pr_239, pr_14879509507523890511])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_239932071009857681156251129 : Nat.Prime 239932071009857681156251129 :=
  lucas_cert 239932071009857681156251129 11 11 [2, 2, 2, 3, 19, 29, 463, 45691, 104087, 8239812257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_19, pr_29, pr_463, pr_45691, pr_104087, pr_8239812257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_341653673870445877548766421 : Nat.Prime 341653673870445877548766421 :=
  lucas_cert 341653673870445877548766421 2 12 [2, 2, 5, 353, 48392871653037659709457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_353, pr_48392871653037659709457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_385606580062688087218266143 : Nat.Prime 385606580062688087218266143 :=
  lucas_cert 385606580062688087218266143 5 12 [2, 37, 463, 10949, 1027915156324988809]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_37, pr_463, pr_10949, pr_1027915156324988809])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_514805271654797997152345039 : Nat.Prime 514805271654797997152345039 :=
  lucas_cert 514805271654797997152345039 21 12 [2, 7, 3251, 11310921291356461685467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_3251, pr_11310921291356461685467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7241702191810014332930493433 : Nat.Prime 7241702191810014332930493433 :=
  lucas_cert 7241702191810014332930493433 5 12 [2, 2, 2, 3, 479, 7253, 86851280983268103839]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_479, pr_7253, pr_86851280983268103839])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14315333259146608782191709991 : Nat.Prime 14315333259146608782191709991 :=
  lucas_cert 14315333259146608782191709991 3 12 [2, 3, 3, 3, 5, 2621, 20228825948742505379897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_2621, pr_20228825948742505379897])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40770802139450591994708014647 : Nat.Prime 40770802139450591994708014647 :=
  lucas_cert 40770802139450591994708014647 3 12 [2, 3, 62983, 107888377656009272329327]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_62983, pr_107888377656009272329327])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_208708997829424602979538970497 : Nat.Prime 208708997829424602979538970497 :=
  lucas_cert 208708997829424602979538970497 3 13 [2, 2, 2, 2, 2, 2, 2, 17, 6089, 15752021925191808862439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_17, pr_6089, pr_15752021925191808862439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2404975987536630275408207278489 : Nat.Prime 2404975987536630275408207278489 :=
  lucas_cert 2404975987536630275408207278489 11 13 [2, 2, 2, 3, 7, 14315333259146608782191709991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_14315333259146608782191709991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5168112016488823096084662877289 : Nat.Prime 5168112016488823096084662877289 :=
  lucas_cert 5168112016488823096084662877289 3 13 [2, 2, 2, 487, 3301, 401853213581039711698703]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_487, pr_3301, pr_401853213581039711698703])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8159927869564849092796028544559 : Nat.Prime 8159927869564849092796028544559 :=
  lucas_cert 8159927869564849092796028544559 3 13 [2, 3, 13, 1203329, 86937537337017568769809]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_1203329, pr_86937537337017568769809])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27312390961824038384529619828691 : Nat.Prime 27312390961824038384529619828691 :=
  lucas_cert 27312390961824038384529619828691 6 14 [2, 5, 7, 257, 467, 12757981, 254817778699427653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_257, pr_467, pr_12757981, pr_254817778699427653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35803181289019295708973066384491 : Nat.Prime 35803181289019295708973066384491 :=
  lucas_cert 35803181289019295708973066384491 2 14 [2, 5, 29, 337, 26153, 14007873301631936054221]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_29, pr_337, pr_26153, pr_14007873301631936054221])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_83596943464534256719442512503533 : Nat.Prime 83596943464534256719442512503533 :=
  lucas_cert 83596943464534256719442512503533 2 14 [2, 2, 919, 345311, 451921, 1108781, 131430507487]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_919, pr_345311, pr_451921, pr_1108781, pr_131430507487])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1288914526404694645523030389841677 : Nat.Prime 1288914526404694645523030389841677 :=
  lucas_cert 1288914526404694645523030389841677 5 14 [2, 2, 3, 3, 35803181289019295708973066384491]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_35803181289019295708973066384491])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2932473701943181625152024650584953 : Nat.Prime 2932473701943181625152024650584953 :=
  lucas_cert 2932473701943181625152024650584953 13 14 [2, 2, 2, 3, 3, 7, 43, 467, 148073, 1956781699837369401401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_43, pr_467, pr_148073, pr_1956781699837369401401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27234521708650692259015623728804867 : Nat.Prime 27234521708650692259015623728804867 :=
  lucas_cert 27234521708650692259015623728804867 2 15 [2, 71, 139, 1867, 48221, 151429, 366217, 276368488007]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_71, pr_139, pr_1867, pr_48221, pr_151429, pr_366217, pr_276368488007])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50209119961395760582332071855431151 : Nat.Prime 50209119961395760582332071855431151 :=
  lucas_cert 50209119961395760582332071855431151 11 15 [2, 5, 5, 9757966912332139, 102908977684565357]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_9757966912332139, pr_102908977684565357])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_88119307925269041107418404833666787 : Nat.Prime 88119307925269041107418404833666787 :=
  lucas_cert 88119307925269041107418404833666787 5 15 [2, 7, 463, 26407, 514805271654797997152345039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_463, pr_26407, pr_514805271654797997152345039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1017228587161022218598932642491638987 : Nat.Prime 1017228587161022218598932642491638987 :=
  lucas_cert 1017228587161022218598932642491638987 5 15 [2, 461, 6561857, 168136062961000623237172409]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_461, pr_6561857, pr_168136062961000623237172409])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8559789856432493176784943797787059989 : Nat.Prime 8559789856432493176784943797787059989 :=
  lucas_cert 8559789856432493176784943797787059989 2 16 [2, 2, 3, 17, 10139, 12113, 341653673870445877548766421]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_17, pr_10139, pr_12113, pr_341653673870445877548766421])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54657255048286677488033160851148008819 : Nat.Prime 54657255048286677488033160851148008819 :=
  lucas_cert 54657255048286677488033160851148008819 6 16 [2, 13, 479, 719, 3142019, 1942679952241168269329647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_479, pr_719, pr_3142019, pr_1942679952241168269329647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_216411751783195033267229892933406277057 : Nat.Prime 216411751783195033267229892933406277057 :=
  lucas_cert 216411751783195033267229892933406277057 3 16 [2, 2, 2, 2, 2, 2, 13, 599, 14597161, 29748309671463188254061597]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_599, pr_14597161, pr_29748309671463188254061597])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78663760069724164551069035879049430793861 : Nat.Prime 78663760069724164551069035879049430793861 :=
  lucas_cert 78663760069724164551069035879049430793861 2 17 [2, 2, 5, 62003, 1200419189679223, 52844412413227870297]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_62003, pr_1200419189679223, pr_52844412413227870297])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_157327520139448329102138071758098861587723 : Nat.Prime 157327520139448329102138071758098861587723 :=
  lucas_cert 157327520139448329102138071758098861587723 2 18 [2, 78663760069724164551069035879049430793861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_78663760069724164551069035879049430793861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18789323796517519754479715347041043420150267 : Nat.Prime 18789323796517519754479715347041043420150267 :=
  lucas_cert 18789323796517519754479715347041043420150267 2 18 [2, 3, 110290009, 1721327203279, 16495302940585252550201]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_110290009, pr_1721327203279, pr_16495302940585252550201])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20008773905406700006682562784192152154090253 : Nat.Prime 20008773905406700006682562784192152154090253 :=
  lucas_cert 20008773905406700006682562784192152154090253 2 18 [2, 2, 19, 181, 604808053, 2404975987536630275408207278489]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_181, pr_604808053, pr_2404975987536630275408207278489])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_394296626289592796708173051672135867032011011 : Nat.Prime 394296626289592796708173051672135867032011011 :=
  lucas_cert 394296626289592796708173051672135867032011011 3 19 [2, 3, 3, 5, 521, 521, 13551113, 48089516129, 24767360813398956877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_521, pr_521, pr_13551113, pr_48089516129, pr_24767360813398956877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13371013066490655854238571783685800814437192043 : Nat.Prime 13371013066490655854238571783685800814437192043 :=
  lucas_cert 13371013066490655854238571783685800814437192043 2 20 [2, 1998917, 2594869, 1288914526404694645523030389841677]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_1998917, pr_2594869, pr_1288914526404694645523030389841677])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6885357560205319573060633896800918448254904729193 : Nat.Prime 6885357560205319573060633896800918448254904729193 :=
  lucas_cert 6885357560205319573060633896800918448254904729193 5 21 [2, 2, 2, 3, 3, 457, 25644337388947, 8159927869564849092796028544559]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_457, pr_25644337388947, pr_8159927869564849092796028544559])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_683481445118041278287416124073722711169070307627777892361 : Nat.Prime 683481445118041278287416124073722711169070307627777892361 :=
  lucas_cert 683481445118041278287416124073722711169070307627777892361 11 24 [2, 2, 2, 3, 5, 73, 127, 479, 827, 122288051993, 124729093939, 101677786809952602739823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_73, pr_127, pr_479, pr_827, pr_122288051993, pr_124729093939, pr_101677786809952602739823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1148984537885906196977362003686090739460725564747973734847 : Nat.Prime 1148984537885906196977362003686090739460725564747973734847 :=
  lucas_cert 1148984537885906196977362003686090739460725564747973734847 5 24 [2, 467, 899824199, 29690251068041462953, 46046409295362350235521627]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_467, pr_899824199, pr_29690251068041462953, pr_46046409295362350235521627])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15148264043785111348665069495360623752616947973471649653354617 : Nat.Prime 15148264043785111348665069495360623752616947973471649653354617 :=
  lucas_cert 15148264043785111348665069495360623752616947973471649653354617 5 26 [2, 2, 2, 3, 61, 113, 463, 501578941, 394296626289592796708173051672135867032011011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_61, pr_113, pr_463, pr_501578941, pr_394296626289592796708173051672135867032011011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_340463734626779075359487007554818745945247112614613829537926067651 : Nat.Prime 340463734626779075359487007554818745945247112614613829537926067651 :=
  lucas_cert 340463734626779075359487007554818745945247112614613829537926067651 6 28 [2, 5, 5, 31, 149, 461, 1571, 694651, 18625349, 157327520139448329102138071758098861587723]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_31, pr_149, pr_461, pr_1571, pr_694651, pr_18625349, pr_157327520139448329102138071758098861587723])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_497532604551403800659718805165333685595913106186792454026995210139 : Nat.Prime 497532604551403800659718805165333685595913106186792454026995210139 :=
  lucas_cert 497532604551403800659718805165333685595913106186792454026995210139 6 28 [2, 463, 2087, 2089, 6159269311697, 20008773905406700006682562784192152154090253]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_463, pr_2087, pr_2089, pr_6159269311697, pr_20008773905406700006682562784192152154090253])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8949165452964212284287352856184599901847368613984178988013861910189833 : Nat.Prime 8949165452964212284287352856184599901847368613984178988013861910189833 :=
  lucas_cert 8949165452964212284287352856184599901847368613984178988013861910189833 5 30 [2, 2, 2, 3, 3, 479, 5168112016488823096084662877289, 50209119961395760582332071855431151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_479, pr_5168112016488823096084662877289, pr_50209119961395760582332071855431151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10869186607773319558730501484452015470992764113369214593828236615596881 : Nat.Prime 10869186607773319558730501484452015470992764113369214593828236615596881 :=
  lucas_cert 10869186607773319558730501484452015470992764113369214593828236615596881 17 30 [2, 2, 2, 2, 3, 5, 19, 23, 479, 11514834550232898307, 18789323796517519754479715347041043420150267]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_19, pr_23, pr_479, pr_11514834550232898307, pr_18789323796517519754479715347041043420150267])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_654224862203038003643136745362346630514816756641994948537448826408732623359 : Nat.Prime 654224862203038003643136745362346630514816756641994948537448826408732623359 :=
  lucas_cert 654224862203038003643136745362346630514816756641994948537448826408732623359 7 32 [2, 11, 11, 292231, 542499493, 203983791019025315970919441, 83596943464534256719442512503533]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_11, pr_292231, pr_542499493, pr_203983791019025315970919441, pr_83596943464534256719442512503533])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2727318928892040009397199815225412029789790574177544409019502626344207905841 : Nat.Prime 2727318928892040009397199815225412029789790574177544409019502626344207905841 :=
  lucas_cert 2727318928892040009397199815225412029789790574177544409019502626344207905841 11 32 [2, 2, 2, 2, 5, 17, 467, 2212633, 42585726795824059, 1117782826413342473, 40770802139450591994708014647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_17, pr_467, pr_2212633, pr_42585726795824059, pr_1117782826413342473, pr_40770802139450591994708014647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18016078496304630901695171021337431026910172081072177047327272213360916760459792809305587 : Nat.Prime 18016078496304630901695171021337431026910172081072177047327272213360916760459792809305587 :=
  lucas_cert 18016078496304630901695171021337431026910172081072177047327272213360916760459792809305587 3 37 [2, 3, 457, 18043, 27234521708650692259015623728804867, 13371013066490655854238571783685800814437192043]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_457, pr_18043, pr_27234521708650692259015623728804867, pr_13371013066490655854238571783685800814437192043])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_846134609236527432935428641453947808692744612842997575850108349114305165850593069285923876628410633 : Nat.Prime 846134609236527432935428641453947808692744612842997575850108349114305165850593069285923876628410633 :=
  lucas_cert 846134609236527432935428641453947808692744612842997575850108349114305165850593069285923876628410633 7 42 [2, 2, 2, 3, 461, 116896160751700154057, 654224862203038003643136745362346630514816756641994948537448826408732623359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_461, pr_116896160751700154057, pr_654224862203038003643136745362346630514816756641994948537448826408732623359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2475539419689929784935319344449409898291165097323714578650943035813830300993611462717419801770460539016610145009605554380104535919 : Nat.Prime 2475539419689929784935319344449409898291165097323714578650943035813830300993611462717419801770460539016610145009605554380104535919 :=
  lucas_cert 2475539419689929784935319344449409898291165097323714578650943035813830300993611462717419801770460539016610145009605554380104535919 3 54 [2, 3, 7, 457, 1049, 52943941, 6006583043, 208708997829424602979538970497, 8559789856432493176784943797787059989, 216411751783195033267229892933406277057]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_457, pr_1049, pr_52943941, pr_6006583043, pr_208708997829424602979538970497, pr_8559789856432493176784943797787059989, pr_216411751783195033267229892933406277057])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  · exact key [3, 150327409, 6885357560205319573060633896800918448254904729193, 18016078496304630901695171021337431026910172081072177047327272213360916760459792809305587, 2475539419689929784935319344449409898291165097323714578650943035813830300993611462717419801770460539016610145009605554380104535919]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_150327409, pr_6885357560205319573060633896800918448254904729193, pr_18016078496304630901695171021337431026910172081072177047327272213360916760459792809305587, pr_2475539419689929784935319344449409898291165097323714578650943035813830300993611462717419801770460539016610145009605554380104535919])
      (by decide +kernel)
  · exact key [3, 2767, 99577, 110641, 4776428166707, 108902775905377, 358228856441770927, 7099353734763245383, 1017228587161022218598932642491638987, 340463734626779075359487007554818745945247112614613829537926067651, 846134609236527432935428641453947808692744612842997575850108349114305165850593069285923876628410633]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_2767, pr_99577, pr_110641, pr_4776428166707, pr_108902775905377, pr_358228856441770927, pr_7099353734763245383, pr_1017228587161022218598932642491638987, pr_340463734626779075359487007554818745945247112614613829537926067651, pr_846134609236527432935428641453947808692744612842997575850108349114305165850593069285923876628410633])
      (by decide +kernel)
  · exact key [3, 11113, 3407681, 448747600991881, 2356759188941953, 76834966209858049526107, 239932071009857681156251129, 385606580062688087218266143, 88119307925269041107418404833666787, 15148264043785111348665069495360623752616947973471649653354617, 497532604551403800659718805165333685595913106186792454026995210139]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11113, pr_3407681, pr_448747600991881, pr_2356759188941953, pr_76834966209858049526107, pr_239932071009857681156251129, pr_385606580062688087218266143, pr_88119307925269041107418404833666787, pr_15148264043785111348665069495360623752616947973471649653354617, pr_497532604551403800659718805165333685595913106186792454026995210139])
      (by decide +kernel)
  · exact key [3, 33702457, 121606801, 48919673417, 9516375589637513, 133116327626495251, 759355003952701949854003, 27312390961824038384529619828691, 2932473701943181625152024650584953, 1148984537885906196977362003686090739460725564747973734847, 2727318928892040009397199815225412029789790574177544409019502626344207905841]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_33702457, pr_121606801, pr_48919673417, pr_9516375589637513, pr_133116327626495251, pr_759355003952701949854003, pr_27312390961824038384529619828691, pr_2932473701943181625152024650584953, pr_1148984537885906196977362003686090739460725564747973734847, pr_2727318928892040009397199815225412029789790574177544409019502626344207905841])
      (by decide +kernel)
  · exact key [3, 3833, 38321, 33385343, 6293443049, 7241702191810014332930493433, 54657255048286677488033160851148008819, 683481445118041278287416124073722711169070307627777892361, 8949165452964212284287352856184599901847368613984178988013861910189833, 10869186607773319558730501484452015470992764113369214593828236615596881]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3833, pr_38321, pr_33385343, pr_6293443049, pr_7241702191810014332930493433, pr_54657255048286677488033160851148008819, pr_683481445118041278287416124073722711169070307627777892361, pr_8949165452964212284287352856184599901847368613984178988013861910189833, pr_10869186607773319558730501484452015470992764113369214593828236615596881])
      (by decide +kernel)

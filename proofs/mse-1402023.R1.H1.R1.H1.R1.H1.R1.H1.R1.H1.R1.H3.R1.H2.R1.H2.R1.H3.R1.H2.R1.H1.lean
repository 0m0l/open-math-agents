import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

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

theorem pr_191 : Nat.Prime 191 := by norm_num

theorem pr_197 : Nat.Prime 197 := by norm_num

theorem pr_199 : Nat.Prime 199 := by norm_num

theorem pr_211 : Nat.Prime 211 := by norm_num

theorem pr_223 : Nat.Prime 223 := by norm_num

theorem pr_227 : Nat.Prime 227 := by norm_num

theorem pr_229 : Nat.Prime 229 := by norm_num

theorem pr_233 : Nat.Prime 233 := by norm_num

theorem pr_239 : Nat.Prime 239 := by norm_num

theorem pr_241 : Nat.Prime 241 := by norm_num

theorem pr_251 : Nat.Prime 251 := by norm_num

theorem pr_257 : Nat.Prime 257 := by norm_num

theorem pr_263 : Nat.Prime 263 := by norm_num

theorem pr_269 : Nat.Prime 269 := by norm_num

theorem pr_271 : Nat.Prime 271 := by norm_num

theorem pr_277 : Nat.Prime 277 := by norm_num

theorem pr_281 : Nat.Prime 281 := by norm_num

theorem pr_283 : Nat.Prime 283 := by norm_num

theorem pr_293 : Nat.Prime 293 := by norm_num

theorem pr_307 : Nat.Prime 307 := by norm_num

theorem pr_311 : Nat.Prime 311 := by norm_num

theorem pr_313 : Nat.Prime 313 := by norm_num

theorem pr_317 : Nat.Prime 317 := by norm_num

theorem pr_331 : Nat.Prime 331 := by norm_num

theorem pr_337 : Nat.Prime 337 := by norm_num

theorem pr_347 : Nat.Prime 347 := by norm_num

theorem pr_353 : Nat.Prime 353 := by norm_num

theorem pr_367 : Nat.Prime 367 := by norm_num

theorem pr_373 : Nat.Prime 373 := by norm_num

theorem pr_379 : Nat.Prime 379 := by norm_num

theorem pr_383 : Nat.Prime 383 := by norm_num

theorem pr_389 : Nat.Prime 389 := by norm_num

theorem pr_397 : Nat.Prime 397 := by norm_num

theorem pr_401 : Nat.Prime 401 := by norm_num

theorem pr_421 : Nat.Prime 421 := by norm_num

theorem pr_431 : Nat.Prime 431 := by norm_num

theorem pr_433 : Nat.Prime 433 := by norm_num

theorem pr_439 : Nat.Prime 439 := by norm_num

theorem pr_461 : Nat.Prime 461 := by norm_num

theorem pr_463 : Nat.Prime 463 := by norm_num

theorem pr_479 : Nat.Prime 479 := by norm_num

theorem pr_503 : Nat.Prime 503 := by norm_num

theorem pr_509 : Nat.Prime 509 := by norm_num

theorem pr_521 : Nat.Prime 521 := by norm_num

theorem pr_523 : Nat.Prime 523 := by norm_num

theorem pr_547 : Nat.Prime 547 := by norm_num

theorem pr_571 : Nat.Prime 571 := by norm_num

theorem pr_577 : Nat.Prime 577 := by norm_num

theorem pr_599 : Nat.Prime 599 := by norm_num

theorem pr_601 : Nat.Prime 601 := by norm_num

theorem pr_613 : Nat.Prime 613 := by norm_num

theorem pr_617 : Nat.Prime 617 := by norm_num

theorem pr_619 : Nat.Prime 619 := by norm_num

theorem pr_641 : Nat.Prime 641 := by norm_num

theorem pr_647 : Nat.Prime 647 := by norm_num

theorem pr_653 : Nat.Prime 653 := by norm_num

theorem pr_659 : Nat.Prime 659 := by norm_num

theorem pr_661 : Nat.Prime 661 := by norm_num

theorem pr_673 : Nat.Prime 673 := by norm_num

theorem pr_677 : Nat.Prime 677 := by norm_num

theorem pr_683 : Nat.Prime 683 := by norm_num

theorem pr_709 : Nat.Prime 709 := by norm_num

theorem pr_719 : Nat.Prime 719 := by norm_num

theorem pr_739 : Nat.Prime 739 := by norm_num

theorem pr_743 : Nat.Prime 743 := by norm_num

theorem pr_751 : Nat.Prime 751 := by norm_num

theorem pr_757 : Nat.Prime 757 := by norm_num

theorem pr_773 : Nat.Prime 773 := by norm_num

theorem pr_809 : Nat.Prime 809 := by norm_num

theorem pr_829 : Nat.Prime 829 := by norm_num

theorem pr_853 : Nat.Prime 853 := by norm_num

theorem pr_859 : Nat.Prime 859 := by norm_num

theorem pr_863 : Nat.Prime 863 := by norm_num

theorem pr_881 : Nat.Prime 881 := by norm_num

theorem pr_911 : Nat.Prime 911 := by norm_num

theorem pr_947 : Nat.Prime 947 := by norm_num

theorem pr_953 : Nat.Prime 953 := by norm_num

theorem pr_967 : Nat.Prime 967 := by norm_num

theorem pr_971 : Nat.Prime 971 := by norm_num

theorem pr_983 : Nat.Prime 983 := by norm_num

theorem pr_1013 : Nat.Prime 1013 := by norm_num

theorem pr_1021 : Nat.Prime 1021 := by norm_num

theorem pr_1039 : Nat.Prime 1039 := by norm_num

theorem pr_1049 : Nat.Prime 1049 := by norm_num

theorem pr_1051 : Nat.Prime 1051 := by norm_num

theorem pr_1087 : Nat.Prime 1087 := by norm_num

theorem pr_1097 : Nat.Prime 1097 := by norm_num

theorem pr_1103 : Nat.Prime 1103 := by norm_num

theorem pr_1123 : Nat.Prime 1123 := by norm_num

theorem pr_1151 : Nat.Prime 1151 := by norm_num

theorem pr_1153 : Nat.Prime 1153 := by norm_num

theorem pr_1163 : Nat.Prime 1163 := by norm_num

theorem pr_1187 : Nat.Prime 1187 := by norm_num

theorem pr_1201 : Nat.Prime 1201 := by norm_num

theorem pr_1217 : Nat.Prime 1217 := by norm_num

theorem pr_1223 : Nat.Prime 1223 := by norm_num

theorem pr_1229 : Nat.Prime 1229 := by norm_num

theorem pr_1231 : Nat.Prime 1231 := by norm_num

theorem pr_1259 : Nat.Prime 1259 := by norm_num

theorem pr_1277 : Nat.Prime 1277 := by norm_num

theorem pr_1279 : Nat.Prime 1279 := by norm_num

theorem pr_1297 : Nat.Prime 1297 := by norm_num

theorem pr_1301 : Nat.Prime 1301 := by norm_num

theorem pr_1373 : Nat.Prime 1373 := by norm_num

theorem pr_1399 : Nat.Prime 1399 := by norm_num

theorem pr_1429 : Nat.Prime 1429 := by norm_num

theorem pr_1451 : Nat.Prime 1451 := by norm_num

theorem pr_1471 : Nat.Prime 1471 := by norm_num

theorem pr_1531 : Nat.Prime 1531 := by norm_num

theorem pr_1543 : Nat.Prime 1543 := by norm_num

theorem pr_1549 : Nat.Prime 1549 := by norm_num

theorem pr_1553 : Nat.Prime 1553 := by norm_num

theorem pr_1583 : Nat.Prime 1583 := by norm_num

theorem pr_1627 : Nat.Prime 1627 := by norm_num

theorem pr_1657 : Nat.Prime 1657 := by norm_num

theorem pr_1721 : Nat.Prime 1721 := by norm_num

theorem pr_1723 : Nat.Prime 1723 := by norm_num

theorem pr_1733 : Nat.Prime 1733 := by norm_num

theorem pr_1747 : Nat.Prime 1747 := by norm_num

theorem pr_1777 : Nat.Prime 1777 := by norm_num

theorem pr_1801 : Nat.Prime 1801 := by norm_num

theorem pr_1847 : Nat.Prime 1847 := by norm_num

theorem pr_1861 : Nat.Prime 1861 := by norm_num

theorem pr_1867 : Nat.Prime 1867 := by norm_num

theorem pr_1901 : Nat.Prime 1901 := by norm_num

theorem pr_1913 : Nat.Prime 1913 := by norm_num

theorem pr_1933 : Nat.Prime 1933 := by norm_num

theorem pr_2029 : Nat.Prime 2029 := by norm_num

theorem pr_2089 : Nat.Prime 2089 := by norm_num

theorem pr_2099 : Nat.Prime 2099 := by norm_num

theorem pr_2113 : Nat.Prime 2113 := by norm_num

theorem pr_2137 : Nat.Prime 2137 := by norm_num

theorem pr_2143 : Nat.Prime 2143 := by norm_num

theorem pr_2179 : Nat.Prime 2179 := by norm_num

theorem pr_2221 : Nat.Prime 2221 := by norm_num

theorem pr_2273 : Nat.Prime 2273 := by norm_num

theorem pr_2281 : Nat.Prime 2281 := by norm_num

theorem pr_2287 : Nat.Prime 2287 := by norm_num

theorem pr_2293 : Nat.Prime 2293 := by norm_num

theorem pr_2309 : Nat.Prime 2309 := by norm_num

theorem pr_2341 : Nat.Prime 2341 := by norm_num

theorem pr_2377 : Nat.Prime 2377 := by norm_num

theorem pr_2393 : Nat.Prime 2393 := by norm_num

theorem pr_2399 : Nat.Prime 2399 := by norm_num

theorem pr_2417 : Nat.Prime 2417 := by norm_num

theorem pr_2437 : Nat.Prime 2437 := by norm_num

theorem pr_2459 : Nat.Prime 2459 := by norm_num

theorem pr_2531 : Nat.Prime 2531 := by norm_num

theorem pr_2557 : Nat.Prime 2557 := by norm_num

theorem pr_2593 : Nat.Prime 2593 := by norm_num

theorem pr_2621 : Nat.Prime 2621 := by norm_num

theorem pr_2657 : Nat.Prime 2657 := by norm_num

theorem pr_2663 : Nat.Prime 2663 := by norm_num

theorem pr_2731 : Nat.Prime 2731 := by norm_num

theorem pr_2749 : Nat.Prime 2749 := by norm_num

theorem pr_2833 : Nat.Prime 2833 := by norm_num

theorem pr_2843 : Nat.Prime 2843 := by norm_num

theorem pr_2857 : Nat.Prime 2857 := by norm_num

theorem pr_2903 : Nat.Prime 2903 := by norm_num

theorem pr_2909 : Nat.Prime 2909 := by norm_num

theorem pr_2953 : Nat.Prime 2953 := by norm_num

theorem pr_2971 : Nat.Prime 2971 := by norm_num

theorem pr_2999 : Nat.Prime 2999 := by norm_num

theorem pr_3019 : Nat.Prime 3019 := by norm_num

theorem pr_3037 : Nat.Prime 3037 := by norm_num

theorem pr_3137 : Nat.Prime 3137 := by norm_num

theorem pr_3191 : Nat.Prime 3191 := by norm_num

theorem pr_3361 : Nat.Prime 3361 := by norm_num

theorem pr_3389 : Nat.Prime 3389 := by norm_num

theorem pr_3433 : Nat.Prime 3433 := by norm_num

theorem pr_3457 : Nat.Prime 3457 := by norm_num

theorem pr_3491 : Nat.Prime 3491 := by norm_num

theorem pr_3581 : Nat.Prime 3581 := by norm_num

theorem pr_3691 : Nat.Prime 3691 := by norm_num

theorem pr_3739 : Nat.Prime 3739 := by norm_num

theorem pr_3767 : Nat.Prime 3767 := by norm_num

theorem pr_3769 : Nat.Prime 3769 := by norm_num

theorem pr_3823 : Nat.Prime 3823 := by norm_num

theorem pr_4001 : Nat.Prime 4001 := by norm_num

theorem pr_4049 : Nat.Prime 4049 := by norm_num

theorem pr_4051 : Nat.Prime 4051 := by norm_num

theorem pr_4129 : Nat.Prime 4129 := by norm_num

theorem pr_4177 : Nat.Prime 4177 := by norm_num

theorem pr_4217 : Nat.Prime 4217 := by norm_num

theorem pr_4243 : Nat.Prime 4243 := by norm_num

theorem pr_4273 : Nat.Prime 4273 := by norm_num

theorem pr_4447 : Nat.Prime 4447 := by norm_num

theorem pr_4481 : Nat.Prime 4481 := by norm_num

theorem pr_4639 : Nat.Prime 4639 := by norm_num

theorem pr_4721 : Nat.Prime 4721 := by norm_num

theorem pr_4729 : Nat.Prime 4729 := by norm_num

theorem pr_4813 : Nat.Prime 4813 := by norm_num

theorem pr_4871 : Nat.Prime 4871 := by norm_num

theorem pr_4889 : Nat.Prime 4889 := by norm_num

theorem pr_4933 : Nat.Prime 4933 := by norm_num

theorem pr_5003 : Nat.Prime 5003 := by norm_num

theorem pr_5189 : Nat.Prime 5189 := by norm_num

theorem pr_5197 : Nat.Prime 5197 := by norm_num

theorem pr_5347 : Nat.Prime 5347 := by norm_num

theorem pr_5419 : Nat.Prime 5419 := by norm_num

theorem pr_5431 : Nat.Prime 5431 := by norm_num

theorem pr_5639 : Nat.Prime 5639 := by norm_num

theorem pr_5651 : Nat.Prime 5651 := by norm_num

theorem pr_5741 : Nat.Prime 5741 := by norm_num

theorem pr_6091 : Nat.Prime 6091 := by norm_num

theorem pr_6151 : Nat.Prime 6151 := by norm_num

theorem pr_6343 : Nat.Prime 6343 := by norm_num

theorem pr_6361 : Nat.Prime 6361 := by norm_num

theorem pr_6367 : Nat.Prime 6367 := by norm_num

theorem pr_6529 : Nat.Prime 6529 := by norm_num

theorem pr_6563 : Nat.Prime 6563 := by norm_num

theorem pr_6637 : Nat.Prime 6637 := by norm_num

theorem pr_6703 : Nat.Prime 6703 := by norm_num

theorem pr_7331 : Nat.Prime 7331 := by norm_num

theorem pr_7691 : Nat.Prime 7691 := by norm_num

theorem pr_7901 : Nat.Prime 7901 := by norm_num

theorem pr_8087 : Nat.Prime 8087 := by norm_num

theorem pr_8117 : Nat.Prime 8117 := by norm_num

theorem pr_8191 : Nat.Prime 8191 := by norm_num

theorem pr_8501 : Nat.Prime 8501 := by norm_num

theorem pr_8707 : Nat.Prime 8707 := by norm_num

theorem pr_8719 : Nat.Prime 8719 := by norm_num

theorem pr_9283 : Nat.Prime 9283 := by norm_num

theorem pr_9623 : Nat.Prime 9623 := by norm_num

theorem pr_9769 : Nat.Prime 9769 := by norm_num

theorem pr_10093 : Nat.Prime 10093 :=
  lucas_cert 10093 2 2 [2, 2, 3, 29, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_29, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10357 : Nat.Prime 10357 :=
  lucas_cert 10357 2 2 [2, 2, 3, 863]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_863])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10639 : Nat.Prime 10639 :=
  lucas_cert 10639 6 2 [2, 3, 3, 3, 197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10739 : Nat.Prime 10739 :=
  lucas_cert 10739 6 2 [2, 7, 13, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11119 : Nat.Prime 11119 :=
  lucas_cert 11119 3 2 [2, 3, 17, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11131 : Nat.Prime 11131 :=
  lucas_cert 11131 2 2 [2, 3, 5, 7, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11399 : Nat.Prime 11399 :=
  lucas_cert 11399 11 2 [2, 41, 139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11411 : Nat.Prime 11411 :=
  lucas_cert 11411 7 2 [2, 5, 7, 163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11447 : Nat.Prime 11447 :=
  lucas_cert 11447 5 2 [2, 59, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_59, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11483 : Nat.Prime 11483 :=
  lucas_cert 11483 2 2 [2, 5741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_5741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11701 : Nat.Prime 11701 :=
  lucas_cert 11701 6 2 [2, 2, 3, 3, 5, 5, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11813 : Nat.Prime 11813 :=
  lucas_cert 11813 2 2 [2, 2, 2953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12011 : Nat.Prime 12011 :=
  lucas_cert 12011 2 2 [2, 5, 1201]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_1201])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12149 : Nat.Prime 12149 :=
  lucas_cert 12149 2 2 [2, 2, 3037]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3037])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12241 : Nat.Prime 12241 :=
  lucas_cert 12241 7 2 [2, 2, 2, 2, 3, 3, 5, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12479 : Nat.Prime 12479 :=
  lucas_cert 12479 23 2 [2, 17, 367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12613 : Nat.Prime 12613 :=
  lucas_cert 12613 2 2 [2, 2, 3, 1051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12959 : Nat.Prime 12959 :=
  lucas_cert 12959 7 2 [2, 11, 19, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_19, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13183 : Nat.Prime 13183 :=
  lucas_cert 13183 3 2 [2, 3, 13, 13, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_13, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13367 : Nat.Prime 13367 :=
  lucas_cert 13367 5 2 [2, 41, 163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13463 : Nat.Prime 13463 :=
  lucas_cert 13463 5 2 [2, 53, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_53, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14341 : Nat.Prime 14341 :=
  lucas_cert 14341 2 2 [2, 2, 3, 5, 239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14449 : Nat.Prime 14449 :=
  lucas_cert 14449 22 2 [2, 2, 2, 2, 3, 7, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14879 : Nat.Prime 14879 :=
  lucas_cert 14879 7 2 [2, 43, 173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_43, pr_173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15383 : Nat.Prime 15383 :=
  lucas_cert 15383 5 2 [2, 7691]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_7691])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16183 : Nat.Prime 16183 :=
  lucas_cert 16183 3 2 [2, 3, 3, 29, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_29, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16619 : Nat.Prime 16619 :=
  lucas_cert 16619 2 2 [2, 7, 1187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_1187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17321 : Nat.Prime 17321 :=
  lucas_cert 17321 3 2 [2, 2, 2, 5, 433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17863 : Nat.Prime 17863 :=
  lucas_cert 17863 6 2 [2, 3, 13, 229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19333 : Nat.Prime 19333 :=
  lucas_cert 19333 2 2 [2, 2, 3, 3, 3, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19709 : Nat.Prime 19709 :=
  lucas_cert 19709 2 2 [2, 2, 13, 379]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_379])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19919 : Nat.Prime 19919 :=
  lucas_cert 19919 7 2 [2, 23, 433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20011 : Nat.Prime 20011 :=
  lucas_cert 20011 12 2 [2, 3, 5, 23, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_23, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20261 : Nat.Prime 20261 :=
  lucas_cert 20261 2 2 [2, 2, 5, 1013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_1013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20599 : Nat.Prime 20599 :=
  lucas_cert 20599 3 2 [2, 3, 3433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20857 : Nat.Prime 20857 :=
  lucas_cert 20857 10 2 [2, 2, 2, 3, 11, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20897 : Nat.Prime 20897 :=
  lucas_cert 20897 3 2 [2, 2, 2, 2, 2, 653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20947 : Nat.Prime 20947 :=
  lucas_cert 20947 3 2 [2, 3, 3491]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3491])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22079 : Nat.Prime 22079 :=
  lucas_cert 22079 7 2 [2, 7, 19, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_19, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23627 : Nat.Prime 23627 :=
  lucas_cert 23627 2 2 [2, 11813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_11813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23761 : Nat.Prime 23761 :=
  lucas_cert 23761 7 2 [2, 2, 2, 2, 3, 3, 3, 5, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24023 : Nat.Prime 24023 :=
  lucas_cert 24023 5 2 [2, 12011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_12011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24169 : Nat.Prime 24169 :=
  lucas_cert 24169 11 2 [2, 2, 2, 3, 19, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_19, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25357 : Nat.Prime 25357 :=
  lucas_cert 25357 2 2 [2, 2, 3, 2113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_2113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25561 : Nat.Prime 25561 :=
  lucas_cert 25561 11 2 [2, 2, 2, 3, 3, 5, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25609 : Nat.Prime 25609 :=
  lucas_cert 25609 7 2 [2, 2, 2, 3, 11, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26227 : Nat.Prime 26227 :=
  lucas_cert 26227 3 2 [2, 3, 3, 31, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_31, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26357 : Nat.Prime 26357 :=
  lucas_cert 26357 2 2 [2, 2, 11, 599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27893 : Nat.Prime 27893 :=
  lucas_cert 27893 2 2 [2, 2, 19, 367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27953 : Nat.Prime 27953 :=
  lucas_cert 27953 3 2 [2, 2, 2, 2, 1747]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_1747])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29021 : Nat.Prime 29021 :=
  lucas_cert 29021 2 2 [2, 2, 5, 1451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_1451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29251 : Nat.Prime 29251 :=
  lucas_cert 29251 2 2 [2, 3, 3, 5, 5, 5, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_5, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29287 : Nat.Prime 29287 :=
  lucas_cert 29287 5 2 [2, 3, 3, 1627]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1627])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29527 : Nat.Prime 29527 :=
  lucas_cert 29527 3 2 [2, 3, 7, 19, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_19, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29599 : Nat.Prime 29599 :=
  lucas_cert 29599 13 2 [2, 3, 4933]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_4933])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31769 : Nat.Prime 31769 :=
  lucas_cert 31769 6 2 [2, 2, 2, 11, 19, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_19, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31817 : Nat.Prime 31817 :=
  lucas_cert 31817 3 2 [2, 2, 2, 41, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_41, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32009 : Nat.Prime 32009 :=
  lucas_cert 32009 3 2 [2, 2, 2, 4001]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_4001])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32089 : Nat.Prime 32089 :=
  lucas_cert 32089 13 2 [2, 2, 2, 3, 7, 191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32377 : Nat.Prime 32377 :=
  lucas_cert 32377 5 2 [2, 2, 2, 3, 19, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_19, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32587 : Nat.Prime 32587 :=
  lucas_cert 32587 2 2 [2, 3, 5431]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5431])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34039 : Nat.Prime 34039 :=
  lucas_cert 34039 3 2 [2, 3, 3, 31, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_31, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34673 : Nat.Prime 34673 :=
  lucas_cert 34673 3 2 [2, 2, 2, 2, 11, 197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37171 : Nat.Prime 37171 :=
  lucas_cert 37171 3 2 [2, 3, 3, 5, 7, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37783 : Nat.Prime 37783 :=
  lucas_cert 37783 3 2 [2, 3, 3, 2099]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_2099])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39419 : Nat.Prime 39419 :=
  lucas_cert 39419 2 2 [2, 19709]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_19709])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39839 : Nat.Prime 39839 :=
  lucas_cert 39839 7 2 [2, 19919]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_19919])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43691 : Nat.Prime 43691 :=
  lucas_cert 43691 6 2 [2, 5, 17, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43793 : Nat.Prime 43793 :=
  lucas_cert 43793 3 2 [2, 2, 2, 2, 7, 17, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_17, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43987 : Nat.Prime 43987 :=
  lucas_cert 43987 2 2 [2, 3, 7331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44029 : Nat.Prime 44029 :=
  lucas_cert 44029 6 2 [2, 2, 3, 3, 1223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_1223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44983 : Nat.Prime 44983 :=
  lucas_cert 44983 3 2 [2, 3, 3, 3, 7, 7, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_7, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48787 : Nat.Prime 48787 :=
  lucas_cert 48787 2 2 [2, 3, 47, 173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_47, pr_173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51517 : Nat.Prime 51517 :=
  lucas_cert 51517 6 2 [2, 2, 3, 3, 3, 3, 3, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51871 : Nat.Prime 51871 :=
  lucas_cert 51871 7 2 [2, 3, 5, 7, 13, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_13, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52571 : Nat.Prime 52571 :=
  lucas_cert 52571 2 2 [2, 5, 7, 751]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_751])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52733 : Nat.Prime 52733 :=
  lucas_cert 52733 2 2 [2, 2, 13183]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13183])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53773 : Nat.Prime 53773 :=
  lucas_cert 53773 2 2 [2, 2, 3, 4481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_4481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57593 : Nat.Prime 57593 :=
  lucas_cert 57593 3 2 [2, 2, 2, 23, 313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58043 : Nat.Prime 58043 :=
  lucas_cert 58043 2 2 [2, 29021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_29021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_59197 : Nat.Prime 59197 :=
  lucas_cert 59197 2 2 [2, 2, 3, 4933]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_4933])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_59957 : Nat.Prime 59957 :=
  lucas_cert 59957 2 2 [2, 2, 13, 1153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_1153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61261 : Nat.Prime 61261 :=
  lucas_cert 61261 2 2 [2, 2, 3, 5, 1021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_1021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61511 : Nat.Prime 61511 :=
  lucas_cert 61511 7 2 [2, 5, 6151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_6151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61813 : Nat.Prime 61813 :=
  lucas_cert 61813 2 2 [2, 2, 3, 3, 17, 101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_17, pr_101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62131 : Nat.Prime 62131 :=
  lucas_cert 62131 2 2 [2, 3, 5, 19, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_19, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62143 : Nat.Prime 62143 :=
  lucas_cert 62143 3 2 [2, 3, 10357]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_10357])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62501 : Nat.Prime 62501 :=
  lucas_cert 62501 2 2 [2, 2, 5, 5, 5, 5, 5, 5]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_5, pr_5, pr_5, pr_5])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68611 : Nat.Prime 68611 :=
  lucas_cert 68611 2 3 [2, 3, 5, 2287]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_2287])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68821 : Nat.Prime 68821 :=
  lucas_cert 68821 14 3 [2, 2, 3, 5, 31, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_31, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_69431 : Nat.Prime 69431 :=
  lucas_cert 69431 13 3 [2, 5, 53, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_53, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70951 : Nat.Prime 70951 :=
  lucas_cert 70951 6 3 [2, 3, 5, 5, 11, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_11, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71453 : Nat.Prime 71453 :=
  lucas_cert 71453 2 3 [2, 2, 17863]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17863])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_72251 : Nat.Prime 72251 :=
  lucas_cert 72251 7 3 [2, 5, 5, 5, 17, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_17, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_74161 : Nat.Prime 74161 :=
  lucas_cert 74161 7 3 [2, 2, 2, 2, 3, 3, 5, 103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78839 : Nat.Prime 78839 :=
  lucas_cert 78839 13 3 [2, 39419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_39419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79187 : Nat.Prime 79187 :=
  lucas_cert 79187 5 3 [2, 17, 17, 137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_17, pr_137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_81197 : Nat.Prime 81197 :=
  lucas_cert 81197 2 3 [2, 2, 53, 383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_53, pr_383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_85009 : Nat.Prime 85009 :=
  lucas_cert 85009 13 3 [2, 2, 2, 2, 3, 7, 11, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_11, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_87211 : Nat.Prime 87211 :=
  lucas_cert 87211 13 3 [2, 3, 3, 3, 5, 17, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_17, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_87743 : Nat.Prime 87743 :=
  lucas_cert 87743 5 3 [2, 19, 2309]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_2309])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_91127 : Nat.Prime 91127 :=
  lucas_cert 91127 5 3 [2, 7, 23, 283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_23, pr_283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_97547 : Nat.Prime 97547 :=
  lucas_cert 97547 2 3 [2, 17, 19, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_19, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_100981 : Nat.Prime 100981 :=
  lucas_cert 100981 7 3 [2, 2, 3, 3, 3, 5, 11, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_11, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_101503 : Nat.Prime 101503 :=
  lucas_cert 101503 5 3 [2, 3, 3, 5639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_101839 : Nat.Prime 101839 :=
  lucas_cert 101839 15 3 [2, 3, 11, 1543]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_1543])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106591 : Nat.Prime 106591 :=
  lucas_cert 106591 3 3 [2, 3, 5, 11, 17, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_11, pr_17, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_114281 : Nat.Prime 114281 :=
  lucas_cert 114281 6 3 [2, 2, 2, 5, 2857]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_2857])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_116131 : Nat.Prime 116131 :=
  lucas_cert 116131 2 3 [2, 3, 5, 7, 7, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_7, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_119237 : Nat.Prime 119237 :=
  lucas_cert 119237 2 3 [2, 2, 13, 2293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_2293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_121369 : Nat.Prime 121369 :=
  lucas_cert 121369 7 3 [2, 2, 2, 3, 13, 389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_13, pr_389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_123341 : Nat.Prime 123341 :=
  lucas_cert 123341 3 3 [2, 2, 5, 7, 881]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_881])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_123517 : Nat.Prime 123517 :=
  lucas_cert 123517 2 3 [2, 2, 3, 3, 47, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_47, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_125003 : Nat.Prime 125003 :=
  lucas_cert 125003 2 3 [2, 62501]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_62501])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_129401 : Nat.Prime 129401 :=
  lucas_cert 129401 3 3 [2, 2, 2, 5, 5, 647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_130241 : Nat.Prime 130241 :=
  lucas_cert 130241 3 3 [2, 2, 2, 2, 2, 2, 5, 11, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_11, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_131071 : Nat.Prime 131071 :=
  lucas_cert 131071 3 3 [2, 3, 5, 17, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_132751 : Nat.Prime 132751 :=
  lucas_cert 132751 3 3 [2, 3, 3, 5, 5, 5, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_5, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_142907 : Nat.Prime 142907 :=
  lucas_cert 142907 2 3 [2, 71453]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_71453])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_143261 : Nat.Prime 143261 :=
  lucas_cert 143261 7 3 [2, 2, 5, 13, 19, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_13, pr_19, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_151969 : Nat.Prime 151969 :=
  lucas_cert 151969 7 3 [2, 2, 2, 2, 2, 3, 1583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_1583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_153649 : Nat.Prime 153649 :=
  lucas_cert 153649 7 3 [2, 2, 2, 2, 3, 3, 11, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_11, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_163819 : Nat.Prime 163819 :=
  lucas_cert 163819 2 3 [2, 3, 3, 19, 479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_19, pr_479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_168643 : Nat.Prime 168643 :=
  lucas_cert 168643 2 3 [2, 3, 3, 3, 3, 3, 347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_174763 : Nat.Prime 174763 :=
  lucas_cert 174763 17 3 [2, 3, 3, 7, 19, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_19, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_175673 : Nat.Prime 175673 :=
  lucas_cert 175673 5 3 [2, 2, 2, 7, 3137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_3137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_175949 : Nat.Prime 175949 :=
  lucas_cert 175949 2 3 [2, 2, 43987]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_43987])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_178481 : Nat.Prime 178481 :=
  lucas_cert 178481 3 3 [2, 2, 2, 2, 5, 23, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_23, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_179951 : Nat.Prime 179951 :=
  lucas_cert 179951 7 3 [2, 5, 5, 59, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_59, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_180233 : Nat.Prime 180233 :=
  lucas_cert 180233 3 3 [2, 2, 2, 13, 1733]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_1733])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_187123 : Nat.Prime 187123 :=
  lucas_cert 187123 2 3 [2, 3, 13, 2399]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_2399])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_188519 : Nat.Prime 188519 :=
  lucas_cert 188519 7 3 [2, 11, 11, 19, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_11, pr_19, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_201961 : Nat.Prime 201961 :=
  lucas_cert 201961 13 3 [2, 2, 2, 3, 3, 3, 5, 11, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_11, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_217981 : Nat.Prime 217981 :=
  lucas_cert 217981 2 3 [2, 2, 3, 3, 5, 7, 173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_7, pr_173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_220553 : Nat.Prime 220553 :=
  lucas_cert 220553 3 3 [2, 2, 2, 19, 1451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_19, pr_1451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_222967 : Nat.Prime 222967 :=
  lucas_cert 222967 3 3 [2, 3, 3, 3, 4129]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_4129])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_224771 : Nat.Prime 224771 :=
  lucas_cert 224771 6 3 [2, 5, 7, 13, 13, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_13, pr_13, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_258803 : Nat.Prime 258803 :=
  lucas_cert 258803 2 3 [2, 129401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_129401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_260483 : Nat.Prime 260483 :=
  lucas_cert 260483 2 3 [2, 130241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_130241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_262657 : Nat.Prime 262657 :=
  lucas_cert 262657 5 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_272959 : Nat.Prime 272959 :=
  lucas_cert 272959 3 3 [2, 3, 7, 67, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_67, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_281527 : Nat.Prime 281527 :=
  lucas_cert 281527 7 3 [2, 3, 7, 6703]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_6703])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_284041 : Nat.Prime 284041 :=
  lucas_cert 284041 19 3 [2, 2, 2, 3, 3, 3, 5, 263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_296741 : Nat.Prime 296741 :=
  lucas_cert 296741 2 3 [2, 2, 5, 37, 401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_37, pr_401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_336181 : Nat.Prime 336181 :=
  lucas_cert 336181 2 3 [2, 2, 3, 5, 13, 431]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_13, pr_431])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_362233 : Nat.Prime 362233 :=
  lucas_cert 362233 5 3 [2, 2, 2, 3, 3, 3, 3, 13, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_13, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_370451 : Nat.Prime 370451 :=
  lucas_cert 370451 7 3 [2, 5, 5, 31, 239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_31, pr_239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_370879 : Nat.Prime 370879 :=
  lucas_cert 370879 6 3 [2, 3, 61813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_61813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_377831 : Nat.Prime 377831 :=
  lucas_cert 377831 11 3 [2, 5, 37783]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_37783])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_378361 : Nat.Prime 378361 :=
  lucas_cert 378361 23 3 [2, 2, 2, 3, 3, 5, 1051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_1051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_414991 : Nat.Prime 414991 :=
  lucas_cert 414991 6 3 [2, 3, 3, 3, 5, 29, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_29, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_428843 : Nat.Prime 428843 :=
  lucas_cert 428843 2 3 [2, 17, 12613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_12613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_468913 : Nat.Prime 468913 :=
  lucas_cert 468913 10 3 [2, 2, 2, 2, 3, 9769]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_9769])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_473257 : Nat.Prime 473257 :=
  lucas_cert 473257 5 3 [2, 2, 2, 3, 3, 3, 7, 313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_524287 : Nat.Prime 524287 :=
  lucas_cert 524287 3 3 [2, 3, 3, 3, 7, 19, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_19, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_526429 : Nat.Prime 526429 :=
  lucas_cert 526429 2 3 [2, 2, 3, 3, 7, 2089]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_7, pr_2089])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_531623 : Nat.Prime 531623 :=
  lucas_cert 531623 5 3 [2, 7, 13, 23, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13, pr_23, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_536869 : Nat.Prime 536869 :=
  lucas_cert 536869 2 3 [2, 2, 3, 3, 3, 3, 1657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_1657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_576553 : Nat.Prime 576553 :=
  lucas_cert 576553 5 3 [2, 2, 2, 3, 24023]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_24023])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_599479 : Nat.Prime 599479 :=
  lucas_cert 599479 6 3 [2, 3, 11, 31, 293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_31, pr_293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_607127 : Nat.Prime 607127 :=
  lucas_cert 607127 5 3 [2, 13, 19, 1229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_19, pr_1229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_635917 : Nat.Prime 635917 :=
  lucas_cert 635917 5 3 [2, 2, 3, 197, 269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_197, pr_269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_694387 : Nat.Prime 694387 :=
  lucas_cert 694387 7 3 [2, 3, 3, 3, 7, 11, 167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_11, pr_167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_695099 : Nat.Prime 695099 :=
  lucas_cert 695099 2 3 [2, 367, 947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_367, pr_947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_725113 : Nat.Prime 725113 :=
  lucas_cert 725113 5 3 [2, 2, 2, 3, 3, 3, 3, 3, 373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_736871 : Nat.Prime 736871 :=
  lucas_cert 736871 7 3 [2, 5, 31, 2377]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_31, pr_2377])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_750019 : Nat.Prime 750019 :=
  lucas_cert 750019 3 3 [2, 3, 125003]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_125003])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_803921 : Nat.Prime 803921 :=
  lucas_cert 803921 3 3 [2, 2, 2, 2, 5, 13, 773]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_13, pr_773])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_832963 : Nat.Prime 832963 :=
  lucas_cert 832963 12 3 [2, 3, 13, 59, 181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_59, pr_181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_882703 : Nat.Prime 882703 :=
  lucas_cert 882703 3 3 [2, 3, 3, 19, 29, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_19, pr_29, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_949111 : Nat.Prime 949111 :=
  lucas_cert 949111 6 3 [2, 3, 5, 17, 1861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_1861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_976823 : Nat.Prime 976823 :=
  lucas_cert 976823 5 3 [2, 7, 11, 6343]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_6343])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1077971 : Nat.Prime 1077971 :=
  lucas_cert 1077971 6 3 [2, 5, 17, 17, 373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_17, pr_373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1101811 : Nat.Prime 1101811 :=
  lucas_cert 1101811 3 3 [2, 3, 5, 19, 1933]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_19, pr_1933])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1210483 : Nat.Prime 1210483 :=
  lucas_cert 1210483 5 3 [2, 3, 3, 7, 13, 739]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_13, pr_739])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1212847 : Nat.Prime 1212847 :=
  lucas_cert 1212847 5 3 [2, 3, 19, 10639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_10639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1289557 : Nat.Prime 1289557 :=
  lucas_cert 1289557 6 3 [2, 2, 3, 3, 113, 317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_113, pr_317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1390199 : Nat.Prime 1390199 :=
  lucas_cert 1390199 13 3 [2, 695099]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_695099])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1437967 : Nat.Prime 1437967 :=
  lucas_cert 1437967 5 3 [2, 3, 3, 3, 31, 859]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_31, pr_859])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1473743 : Nat.Prime 1473743 :=
  lucas_cert 1473743 5 3 [2, 736871]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_736871])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1493537 : Nat.Prime 1493537 :=
  lucas_cert 1493537 3 3 [2, 2, 2, 2, 2, 11, 4243]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_11, pr_4243])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1523849 : Nat.Prime 1523849 :=
  lucas_cert 1523849 3 3 [2, 2, 2, 67, 2843]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_67, pr_2843])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1606603 : Nat.Prime 1606603 :=
  lucas_cert 1606603 3 3 [2, 3, 17, 19, 829]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_19, pr_829])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1668629 : Nat.Prime 1668629 :=
  lucas_cert 1668629 2 3 [2, 2, 13, 32089]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_32089])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1683397 : Nat.Prime 1683397 :=
  lucas_cert 1683397 2 3 [2, 2, 3, 3, 3, 11, 13, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_11, pr_13, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1823401 : Nat.Prime 1823401 :=
  lucas_cert 1823401 13 3 [2, 2, 2, 3, 3, 5, 5, 1013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_1013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1893029 : Nat.Prime 1893029 :=
  lucas_cert 1893029 2 3 [2, 2, 473257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_473257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2185103 : Nat.Prime 2185103 :=
  lucas_cert 2185103 5 3 [2, 227, 4813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_227, pr_4813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2216897 : Nat.Prime 2216897 :=
  lucas_cert 2216897 3 3 [2, 2, 2, 2, 2, 2, 11, 47, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_11, pr_47, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2369303 : Nat.Prime 2369303 :=
  lucas_cert 2369303 5 3 [2, 13, 91127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_91127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2489947 : Nat.Prime 2489947 :=
  lucas_cert 2489947 3 3 [2, 3, 414991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_414991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2662501 : Nat.Prime 2662501 :=
  lucas_cert 2662501 2 3 [2, 2, 3, 5, 5, 5, 5, 5, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_5, pr_5, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2716159 : Nat.Prime 2716159 :=
  lucas_cert 2716159 3 3 [2, 3, 17, 31, 859]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_31, pr_859])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2796203 : Nat.Prime 2796203 :=
  lucas_cert 2796203 5 3 [2, 23, 89, 683]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_89, pr_683])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2827469 : Nat.Prime 2827469 :=
  lucas_cert 2827469 2 3 [2, 2, 7, 100981]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_100981])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2991673 : Nat.Prime 2991673 :=
  lucas_cert 2991673 7 3 [2, 2, 2, 3, 3, 37, 1123]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_37, pr_1123])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3033169 : Nat.Prime 3033169 :=
  lucas_cert 3033169 7 3 [2, 2, 2, 2, 3, 29, 2179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_29, pr_2179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3415403 : Nat.Prime 3415403 :=
  lucas_cert 3415403 2 3 [2, 17, 17, 19, 311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_17, pr_19, pr_311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3786059 : Nat.Prime 3786059 :=
  lucas_cert 3786059 2 3 [2, 1893029]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_1893029])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3991619 : Nat.Prime 3991619 :=
  lucas_cert 3991619 2 3 [2, 29, 68821]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_68821])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4268507 : Nat.Prime 4268507 :=
  lucas_cert 4268507 2 3 [2, 11, 251, 773]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_251, pr_773])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4282183 : Nat.Prime 4282183 :=
  lucas_cert 4282183 3 3 [2, 3, 3, 19, 19, 659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_19, pr_19, pr_659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4530629 : Nat.Prime 4530629 :=
  lucas_cert 4530629 2 3 [2, 2, 337, 3361]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_337, pr_3361])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4639133 : Nat.Prime 4639133 :=
  lucas_cert 4639133 2 3 [2, 2, 101, 11483]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_101, pr_11483])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5337349 : Nat.Prime 5337349 :=
  lucas_cert 5337349 2 3 [2, 2, 3, 239, 1861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_239, pr_1861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5635151 : Nat.Prime 5635151 :=
  lucas_cert 5635151 7 3 [2, 5, 5, 43, 2621]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_43, pr_2621])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5654939 : Nat.Prime 5654939 :=
  lucas_cert 5654939 2 3 [2, 2827469]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_2827469])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5794391 : Nat.Prime 5794391 :=
  lucas_cert 5794391 7 3 [2, 5, 7, 23, 59, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_23, pr_59, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6488389 : Nat.Prime 6488389 :=
  lucas_cert 6488389 2 3 [2, 2, 3, 3, 180233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_180233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6539497 : Nat.Prime 6539497 :=
  lucas_cert 6539497 5 3 [2, 2, 2, 3, 19, 14341]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_19, pr_14341])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6546961 : Nat.Prime 6546961 :=
  lucas_cert 6546961 13 3 [2, 2, 2, 2, 3, 3, 3, 5, 7, 433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_7, pr_433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7329169 : Nat.Prime 7329169 :=
  lucas_cert 7329169 19 3 [2, 2, 2, 2, 3, 3, 7, 11, 661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_11, pr_661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7872521 : Nat.Prime 7872521 :=
  lucas_cert 7872521 3 3 [2, 2, 2, 5, 97, 2029]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_97, pr_2029])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8060489 : Nat.Prime 8060489 :=
  lucas_cert 8060489 3 3 [2, 2, 2, 23, 71, 617]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_71, pr_617])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8950393 : Nat.Prime 8950393 :=
  lucas_cert 8950393 15 3 [2, 2, 2, 3, 3, 3, 11, 3767]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_11, pr_3767])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8961223 : Nat.Prime 8961223 :=
  lucas_cert 8961223 3 3 [2, 3, 1493537]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1493537])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9341359 : Nat.Prime 9341359 :=
  lucas_cert 9341359 3 3 [2, 3, 13, 23, 41, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_23, pr_41, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9635963 : Nat.Prime 9635963 :=
  lucas_cert 9635963 2 3 [2, 7, 113, 6091]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_113, pr_6091])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9704789 : Nat.Prime 9704789 :=
  lucas_cert 9704789 2 3 [2, 2, 523, 4639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_523, pr_4639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10285291 : Nat.Prime 10285291 :=
  lucas_cert 10285291 2 3 [2, 3, 3, 5, 114281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_114281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10406723 : Nat.Prime 10406723 :=
  lucas_cert 10406723 2 3 [2, 61, 197, 433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_61, pr_197, pr_433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10940407 : Nat.Prime 10940407 :=
  lucas_cert 10940407 3 3 [2, 3, 1823401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1823401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12761663 : Nat.Prime 12761663 :=
  lucas_cert 12761663 5 3 [2, 17, 17, 22079]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_17, pr_22079])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13078861 : Nat.Prime 13078861 :=
  lucas_cert 13078861 2 3 [2, 2, 3, 5, 217981]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_217981])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14216929 : Nat.Prime 14216929 :=
  lucas_cert 14216929 7 3 [2, 2, 2, 2, 2, 3, 11, 13463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_13463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14261393 : Nat.Prime 14261393 :=
  lucas_cert 14261393 3 3 [2, 2, 2, 2, 83, 10739]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_83, pr_10739])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14357579 : Nat.Prime 14357579 :=
  lucas_cert 14357579 2 3 [2, 19, 377831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_377831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14523001 : Nat.Prime 14523001 :=
  lucas_cert 14523001 7 3 [2, 2, 2, 3, 5, 5, 5, 47, 103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_47, pr_103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14526353 : Nat.Prime 14526353 :=
  lucas_cert 14526353 3 3 [2, 2, 2, 2, 31, 29287]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_31, pr_29287])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15975007 : Nat.Prime 15975007 :=
  lucas_cert 15975007 3 3 [2, 3, 2662501]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2662501])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17735177 : Nat.Prime 17735177 :=
  lucas_cert 17735177 3 4 [2, 2, 2, 2216897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2216897])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18074327 : Nat.Prime 18074327 :=
  lucas_cert 18074327 5 4 [2, 2417, 3739]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2417, pr_3739])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18544609 : Nat.Prime 18544609 :=
  lucas_cert 18544609 11 4 [2, 2, 2, 2, 2, 3, 3, 19, 3389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_19, pr_3389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19176169 : Nat.Prime 19176169 :=
  lucas_cert 19176169 14 4 [2, 2, 2, 3, 11, 19, 3823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_19, pr_3823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20394401 : Nat.Prime 20394401 :=
  lucas_cert 20394401 3 4 [2, 2, 2, 2, 2, 5, 5, 13, 37, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_13, pr_37, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20813447 : Nat.Prime 20813447 :=
  lucas_cert 20813447 5 4 [2, 10406723]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_10406723])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22248301 : Nat.Prime 22248301 :=
  lucas_cert 22248301 2 4 [2, 2, 3, 5, 5, 74161]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_74161])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22366891 : Nat.Prime 22366891 :=
  lucas_cert 22366891 3 4 [2, 3, 3, 5, 7, 13, 2731]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_13, pr_2731])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23227013 : Nat.Prime 23227013 :=
  lucas_cert 23227013 2 4 [2, 2, 229, 25357]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_229, pr_25357])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24383477 : Nat.Prime 24383477 :=
  lucas_cert 24383477 2 4 [2, 2, 13, 468913]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_468913])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25781083 : Nat.Prime 25781083 :=
  lucas_cert 25781083 5 4 [2, 3, 37, 116131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_37, pr_116131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28772771 : Nat.Prime 28772771 :=
  lucas_cert 28772771 2 4 [2, 5, 13, 23, 9623]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_23, pr_9623])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29052707 : Nat.Prime 29052707 :=
  lucas_cert 29052707 2 4 [2, 14526353]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_14526353])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30301147 : Nat.Prime 30301147 :=
  lucas_cert 30301147 3 4 [2, 3, 3, 1683397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1683397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30532883 : Nat.Prime 30532883 :=
  lucas_cert 30532883 5 4 [2, 29, 526429]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_526429])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31797547 : Nat.Prime 31797547 :=
  lucas_cert 31797547 3 4 [2, 3, 11, 23, 20947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_23, pr_20947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32117863 : Nat.Prime 32117863 :=
  lucas_cert 32117863 3 4 [2, 3, 7, 17, 44983]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_17, pr_44983])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43501103 : Nat.Prime 43501103 :=
  lucas_cert 43501103 5 4 [2, 29, 750019]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_750019])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45216517 : Nat.Prime 45216517 :=
  lucas_cert 45216517 2 4 [2, 2, 3, 37, 101839]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_37, pr_101839])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48912491 : Nat.Prime 48912491 :=
  lucas_cert 48912491 10 4 [2, 5, 11, 23, 19333]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_23, pr_19333])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55228141 : Nat.Prime 55228141 :=
  lucas_cert 55228141 7 4 [2, 2, 3, 3, 5, 11, 27893]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_11, pr_27893])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62020897 : Nat.Prime 62020897 :=
  lucas_cert 62020897 15 4 [2, 2, 2, 2, 2, 3, 7, 17, 61, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_17, pr_61, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67254877 : Nat.Prime 67254877 :=
  lucas_cert 67254877 2 4 [2, 2, 3, 3, 13, 131, 1097]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_13, pr_131, pr_1097])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_73607021 : Nat.Prime 73607021 :=
  lucas_cert 73607021 2 4 [2, 2, 5, 31, 227, 523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_31, pr_227, pr_523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78563533 : Nat.Prime 78563533 :=
  lucas_cert 78563533 2 4 [2, 2, 3, 6546961]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_6546961])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78903841 : Nat.Prime 78903841 :=
  lucas_cert 78903841 17 4 [2, 2, 2, 2, 2, 3, 5, 89, 1847]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_89, pr_1847])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79455811 : Nat.Prime 79455811 :=
  lucas_cert 79455811 7 4 [2, 3, 5, 7, 378361]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_378361])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79582123 : Nat.Prime 79582123 :=
  lucas_cert 79582123 2 4 [2, 3, 3, 3, 1473743]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_1473743])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86544019 : Nat.Prime 86544019 :=
  lucas_cert 86544019 2 4 [2, 3, 3, 3, 11, 53, 2749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_11, pr_53, pr_2749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_88789163 : Nat.Prime 88789163 :=
  lucas_cert 88789163 2 4 [2, 7, 11, 576553]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_576553])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_104599987 : Nat.Prime 104599987 :=
  lucas_cert 104599987 2 4 [2, 3, 1049, 16619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1049, pr_16619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_108749551 : Nat.Prime 108749551 :=
  lucas_cert 108749551 6 4 [2, 3, 5, 5, 7, 13, 31, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_7, pr_13, pr_31, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_112201049 : Nat.Prime 112201049 :=
  lucas_cert 112201049 3 4 [2, 2, 2, 2137, 6563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2137, pr_6563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_112901153 : Nat.Prime 112901153 :=
  lucas_cert 112901153 3 4 [2, 2, 2, 2, 2, 7, 13, 137, 283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_13, pr_137, pr_283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_128579677 : Nat.Prime 128579677 :=
  lucas_cert 128579677 6 4 [2, 2, 3, 2903, 3691]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_2903, pr_3691])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_128818831 : Nat.Prime 128818831 :=
  lucas_cert 128818831 14 4 [2, 3, 5, 7, 37, 59, 281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_37, pr_59, pr_281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_130375633 : Nat.Prime 130375633 :=
  lucas_cert 130375633 5 4 [2, 2, 2, 2, 3, 2716159]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_2716159])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_131925043 : Nat.Prime 131925043 :=
  lucas_cert 131925043 2 4 [2, 3, 3, 7329169]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7329169])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_143498837 : Nat.Prime 143498837 :=
  lucas_cert 143498837 3 4 [2, 2, 13, 17, 271, 599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_17, pr_271, pr_599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_145230011 : Nat.Prime 145230011 :=
  lucas_cert 145230011 2 4 [2, 5, 14523001]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_14523001])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_148125737 : Nat.Prime 148125737 :=
  lucas_cert 148125737 3 4 [2, 2, 2, 11, 29, 58043]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_29, pr_58043])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_148452257 : Nat.Prime 148452257 :=
  lucas_cert 148452257 3 4 [2, 2, 2, 2, 2, 4639133]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_4639133])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_153590323 : Nat.Prime 153590323 :=
  lucas_cert 153590323 2 4 [2, 3, 29, 882703]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_29, pr_882703])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_160465489 : Nat.Prime 160465489 :=
  lucas_cert 160465489 17 4 [2, 2, 2, 2, 3, 19, 175949]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_19, pr_175949])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_164511353 : Nat.Prime 164511353 :=
  lucas_cert 164511353 3 4 [2, 2, 2, 41, 59, 8501]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_41, pr_59, pr_8501])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_176926093 : Nat.Prime 176926093 :=
  lucas_cert 176926093 2 4 [2, 2, 3, 7, 421, 5003]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_421, pr_5003])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_185446091 : Nat.Prime 185446091 :=
  lucas_cert 185446091 2 4 [2, 5, 18544609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_18544609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_195942793 : Nat.Prime 195942793 :=
  lucas_cert 195942793 10 4 [2, 2, 2, 3, 29, 281527]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_29, pr_281527])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_201006107 : Nat.Prime 201006107 :=
  lucas_cert 201006107 2 4 [2, 7, 14357579]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_14357579])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_222483011 : Nat.Prime 222483011 :=
  lucas_cert 222483011 2 4 [2, 5, 22248301]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_22248301])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_224968241 : Nat.Prime 224968241 :=
  lucas_cert 224968241 6 4 [2, 2, 2, 2, 5, 7, 31, 12959]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_7, pr_31, pr_12959])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_261579881 : Nat.Prime 261579881 :=
  lucas_cert 261579881 3 4 [2, 2, 2, 5, 6539497]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_6539497])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_283330547 : Nat.Prime 283330547 :=
  lucas_cert 283330547 2 4 [2, 19, 103, 191, 379]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_103, pr_191, pr_379])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_314491787 : Nat.Prime 314491787 :=
  lucas_cert 314491787 5 4 [2, 7, 37, 607127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_37, pr_607127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_316010141 : Nat.Prime 316010141 :=
  lucas_cert 316010141 2 4 [2, 2, 5, 47, 336181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_47, pr_336181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_330209111 : Nat.Prime 330209111 :=
  lucas_cert 330209111 7 4 [2, 5, 7, 11, 428843]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_11, pr_428843])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_348317429 : Nat.Prime 348317429 :=
  lucas_cert 348317429 2 4 [2, 2, 23, 3786059]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_3786059])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_363150181 : Nat.Prime 363150181 :=
  lucas_cert 363150181 14 4 [2, 2, 3, 3, 5, 29, 73, 953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_29, pr_73, pr_953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_402296137 : Nat.Prime 402296137 :=
  lucas_cert 402296137 14 4 [2, 2, 2, 3, 11, 1523849]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_1523849])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_420778751 : Nat.Prime 420778751 :=
  lucas_cert 420778751 7 4 [2, 5, 5, 5, 5, 7, 19, 2531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_5, pr_7, pr_19, pr_2531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_522130351 : Nat.Prime 522130351 :=
  lucas_cert 522130351 3 4 [2, 3, 5, 5, 7, 17, 29251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_7, pr_17, pr_29251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_529510939 : Nat.Prime 529510939 :=
  lucas_cert 529510939 3 4 [2, 3, 11, 31, 258803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_31, pr_258803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_616318177 : Nat.Prime 616318177 :=
  lucas_cert 616318177 5 4 [2, 2, 2, 2, 2, 3, 37, 167, 1039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_37, pr_167, pr_1039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_624403411 : Nat.Prime 624403411 :=
  lucas_cert 624403411 3 4 [2, 3, 5, 20813447]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_20813447])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_715827883 : Nat.Prime 715827883 :=
  lucas_cert 715827883 5 4 [2, 3, 7, 11, 31, 151, 331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_31, pr_151, pr_331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_894739007 : Nat.Prime 894739007 :=
  lucas_cert 894739007 5 4 [2, 7, 1039, 61511]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_1039, pr_61511])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_921541939 : Nat.Prime 921541939 :=
  lucas_cert 921541939 2 4 [2, 3, 153590323]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_153590323])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1038528229 : Nat.Prime 1038528229 :=
  lucas_cert 1038528229 6 4 [2, 2, 3, 86544019]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_86544019])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1042649473 : Nat.Prime 1042649473 :=
  lucas_cert 1042649473 5 4 [2, 2, 2, 2, 2, 2, 2, 3, 19, 142907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_19, pr_142907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1432948837 : Nat.Prime 1432948837 :=
  lucas_cert 1432948837 2 4 [2, 2, 3, 11, 17, 31, 20599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_17, pr_31, pr_20599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1606234159 : Nat.Prime 1606234159 :=
  lucas_cert 1606234159 3 4 [2, 3, 3, 3, 37, 803921]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_37, pr_803921])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1625798803 : Nat.Prime 1625798803 :=
  lucas_cert 1625798803 3 4 [2, 3, 19, 14261393]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_14261393])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1759461173 : Nat.Prime 1759461173 :=
  lucas_cert 1759461173 2 4 [2, 2, 7, 17, 31, 119237]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_17, pr_31, pr_119237])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1824726041 : Nat.Prime 1824726041 :=
  lucas_cert 1824726041 3 4 [2, 2, 2, 5, 37, 59, 20897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_37, pr_59, pr_20897])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2026704371 : Nat.Prime 2026704371 :=
  lucas_cert 2026704371 2 4 [2, 5, 3769, 53773]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_3769, pr_53773])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2065304407 : Nat.Prime 2065304407 :=
  lucas_cert 2065304407 5 4 [2, 3, 11, 37, 97, 8719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_37, pr_97, pr_8719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2147483647 : Nat.Prime 2147483647 :=
  lucas_cert 2147483647 7 4 [2, 3, 3, 7, 11, 31, 151, 331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_11, pr_31, pr_151, pr_331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2319581923 : Nat.Prime 2319581923 :=
  lucas_cert 2319581923 2 4 [2, 3, 7, 55228141]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_55228141])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2499285769 : Nat.Prime 2499285769 :=
  lucas_cert 2499285769 13 4 [2, 2, 2, 3, 7, 7, 37, 71, 809]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_37, pr_71, pr_809])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2598660833 : Nat.Prime 2598660833 :=
  lucas_cert 2598660833 3 4 [2, 2, 2, 2, 2, 47, 709, 2437]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_47, pr_709, pr_2437])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2903110321 : Nat.Prime 2903110321 :=
  lucas_cert 2903110321 7 4 [2, 2, 2, 2, 3, 5, 11, 19, 31, 1867]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_11, pr_19, pr_31, pr_1867])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2931542417 : Nat.Prime 2931542417 :=
  lucas_cert 2931542417 3 4 [2, 2, 2, 2, 11, 1913, 8707]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_1913, pr_8707])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3550740709 : Nat.Prime 3550740709 :=
  lucas_cert 3550740709 7 4 [2, 2, 3, 2399, 123341]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_2399, pr_123341])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3793739233 : Nat.Prime 3793739233 :=
  lucas_cert 3793739233 13 4 [2, 2, 2, 2, 2, 3, 23, 47, 139, 263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_23, pr_47, pr_139, pr_263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3812358161 : Nat.Prime 3812358161 :=
  lucas_cert 3812358161 3 4 [2, 2, 2, 2, 5, 13, 59, 62131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_13, pr_59, pr_62131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3970642399 : Nat.Prime 3970642399 :=
  lucas_cert 3970642399 3 4 [2, 3, 23, 28772771]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_28772771])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4103188409 : Nat.Prime 4103188409 :=
  lucas_cert 4103188409 3 4 [2, 2, 2, 11, 11, 17, 23, 37, 293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_11, pr_17, pr_23, pr_37, pr_293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4188258791 : Nat.Prime 4188258791 :=
  lucas_cert 4188258791 17 4 [2, 5, 251, 1668629]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_251, pr_1668629])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4385710451 : Nat.Prime 4385710451 :=
  lucas_cert 4385710451 6 5 [2, 5, 5, 11, 251, 31769]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_11, pr_251, pr_31769])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4840334573 : Nat.Prime 4840334573 :=
  lucas_cert 4840334573 2 5 [2, 2, 83, 1279, 11399]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_83, pr_1279, pr_11399])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5434876633 : Nat.Prime 5434876633 :=
  lucas_cert 5434876633 10 5 [2, 2, 2, 3, 23, 97, 101503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_23, pr_97, pr_101503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6113571371 : Nat.Prime 6113571371 :=
  lucas_cert 6113571371 2 5 [2, 5, 179, 3415403]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_179, pr_3415403])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6481953509 : Nat.Prime 6481953509 :=
  lucas_cert 6481953509 2 5 [2, 2, 127, 2459, 5189]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_127, pr_2459, pr_5189])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6732062941 : Nat.Prime 6732062941 :=
  lucas_cert 6732062941 6 5 [2, 2, 3, 5, 112201049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_112201049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6929826139 : Nat.Prime 6929826139 :=
  lucas_cert 6929826139 10 5 [2, 3, 3, 29, 863, 15383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_29, pr_863, pr_15383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8831418697 : Nat.Prime 8831418697 :=
  lucas_cert 8831418697 15 5 [2, 2, 2, 3, 3, 41, 2991673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_41, pr_2991673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8885908051 : Nat.Prime 8885908051 :=
  lucas_cert 8885908051 10 5 [2, 3, 5, 5, 967, 61261]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_967, pr_61261])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9680669147 : Nat.Prime 9680669147 :=
  lucas_cert 9680669147 2 5 [2, 4840334573]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_4840334573])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14718679249 : Nat.Prime 14718679249 :=
  lucas_cert 14718679249 17 5 [2, 2, 2, 2, 3, 7, 13, 23, 239, 613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_13, pr_23, pr_239, pr_613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16215900691 : Nat.Prime 16215900691 :=
  lucas_cert 16215900691 3 5 [2, 3, 5, 11, 173, 284041]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_11, pr_173, pr_284041])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16257988031 : Nat.Prime 16257988031 :=
  lucas_cert 16257988031 19 5 [2, 5, 1625798803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_1625798803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16313904647 : Nat.Prime 16313904647 :=
  lucas_cert 16313904647 5 5 [2, 13, 23, 439, 62143]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_23, pr_439, pr_62143])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16976719043 : Nat.Prime 16976719043 :=
  lucas_cert 16976719043 2 5 [2, 32587, 260483]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_32587, pr_260483])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17137716527 : Nat.Prime 17137716527 :=
  lucas_cert 17137716527 7 5 [2, 7, 41, 53, 433, 1301]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_41, pr_53, pr_433, pr_1301])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17316907589 : Nat.Prime 17316907589 :=
  lucas_cert 17316907589 2 5 [2, 2, 271, 15975007]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_271, pr_15975007])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23127993541 : Nat.Prime 23127993541 :=
  lucas_cert 23127993541 2 5 [2, 2, 3, 3, 5, 433, 296741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_433, pr_296741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23140471537 : Nat.Prime 23140471537 :=
  lucas_cert 23140471537 43 5 [2, 2, 2, 2, 3, 3, 7, 13, 17, 109, 953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_13, pr_17, pr_109, pr_953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24659679367 : Nat.Prime 24659679367 :=
  lucas_cert 24659679367 5 5 [2, 3, 3, 3, 3, 3, 7, 2417, 2999]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_7, pr_2417, pr_2999])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25829691707 : Nat.Prime 25829691707 :=
  lucas_cert 25829691707 5 5 [2, 7, 13, 2909, 48787]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13, pr_2909, pr_48787])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27050332021 : Nat.Prime 27050332021 :=
  lucas_cert 27050332021 2 5 [2, 2, 3, 5, 1217, 370451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_1217, pr_370451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29324808311 : Nat.Prime 29324808311 :=
  lucas_cert 29324808311 13 5 [2, 5, 7, 53, 53, 293, 509]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_53, pr_53, pr_293, pr_509])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30327152671 : Nat.Prime 30327152671 :=
  lucas_cert 30327152671 3 5 [2, 3, 3, 5, 19, 17735177]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_19, pr_17735177])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31348568611 : Nat.Prime 31348568611 :=
  lucas_cert 31348568611 17 5 [2, 3, 3, 5, 348317429]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_348317429])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33057806959 : Nat.Prime 33057806959 :=
  lucas_cert 33057806959 3 5 [2, 3, 3, 11, 757, 220553]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_757, pr_220553])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38201894747 : Nat.Prime 38201894747 :=
  lucas_cert 38201894747 2 5 [2, 103, 185446091]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_103, pr_185446091])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42957163141 : Nat.Prime 42957163141 :=
  lucas_cert 42957163141 2 5 [2, 2, 3, 5, 31, 1901, 12149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_31, pr_1901, pr_12149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51006520549 : Nat.Prime 51006520549 :=
  lucas_cert 51006520549 6 5 [2, 2, 3, 3, 61, 23227013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_61, pr_23227013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51062388877 : Nat.Prime 51062388877 :=
  lucas_cert 51062388877 2 5 [2, 2, 3, 3, 3, 20011, 23627]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_20011, pr_23627])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67461834679 : Nat.Prime 67461834679 :=
  lucas_cert 67461834679 3 5 [2, 3, 7, 1606234159]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_1606234159])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71925114571 : Nat.Prime 71925114571 :=
  lucas_cert 71925114571 2 5 [2, 3, 5, 29527, 81197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_29527, pr_81197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_81776791273 : Nat.Prime 81776791273 :=
  lucas_cert 81776791273 5 5 [2, 2, 2, 3, 11, 23, 1151, 11701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_23, pr_1151, pr_11701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_87890840017 : Nat.Prime 87890840017 :=
  lucas_cert 87890840017 10 5 [2, 2, 2, 2, 3, 7, 261579881]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_261579881])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_88114244437 : Nat.Prime 88114244437 :=
  lucas_cert 88114244437 2 5 [2, 2, 3, 3, 983, 2489947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_983, pr_2489947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_105310750819 : Nat.Prime 105310750819 :=
  lucas_cert 105310750819 7 5 [2, 3, 7, 13, 41, 1549, 3037]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_13, pr_41, pr_1549, pr_3037])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_119232435043 : Nat.Prime 119232435043 :=
  lucas_cert 119232435043 3 5 [2, 3, 3, 7, 19, 31, 1606603]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_19, pr_31, pr_1606603])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_187810636613 : Nat.Prime 187810636613 :=
  lucas_cert 187810636613 2 5 [2, 2, 19, 463, 5337349]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_463, pr_5337349])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_246596793671 : Nat.Prime 246596793671 :=
  lucas_cert 246596793671 7 5 [2, 5, 24659679367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_24659679367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_391913958481 : Nat.Prime 391913958481 :=
  lucas_cert 391913958481 13 5 [2, 2, 2, 2, 3, 5, 11, 148452257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_11, pr_148452257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_444967741667 : Nat.Prime 444967741667 :=
  lucas_cert 444967741667 2 5 [2, 7, 87743, 362233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_87743, pr_362233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_531047775101 : Nat.Prime 531047775101 :=
  lucas_cert 531047775101 3 5 [2, 2, 5, 5, 19, 23, 211, 57593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_19, pr_23, pr_211, pr_57593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_600539646253 : Nat.Prime 600539646253 :=
  lucas_cert 600539646253 6 5 [2, 2, 3, 7, 7, 13, 78563533]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_7, pr_13, pr_78563533])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_708005603749 : Nat.Prime 708005603749 :=
  lucas_cert 708005603749 7 5 [2, 2, 3, 269, 1531, 143261]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_269, pr_1531, pr_143261])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_773228936539 : Nat.Prime 773228936539 :=
  lucas_cert 773228936539 2 5 [2, 3, 3, 42957163141]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_42957163141])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1315884335291 : Nat.Prime 1315884335291 :=
  lucas_cert 1315884335291 2 6 [2, 5, 7, 131, 143498837]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_131, pr_143498837])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1347252731317 : Nat.Prime 1347252731317 :=
  lucas_cert 1347252731317 2 6 [2, 2, 3, 3, 3, 157, 79455811]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_157, pr_79455811])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1361173159043 : Nat.Prime 1361173159043 :=
  lucas_cert 1361173159043 2 6 [2, 31, 26357, 832963]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_31, pr_26357, pr_832963])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1893084589373 : Nat.Prime 1893084589373 :=
  lucas_cert 1893084589373 2 6 [2, 2, 79, 1399, 4282183]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_79, pr_1399, pr_4282183])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2898666121583 : Nat.Prime 2898666121583 :=
  lucas_cert 2898666121583 5 6 [2, 7, 11, 29599, 635917]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_29599, pr_635917])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3203431780337 : Nat.Prime 3203431780337 :=
  lucas_cert 3203431780337 3 6 [2, 2, 2, 2, 59, 421, 8060489]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_59, pr_421, pr_8060489])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6215074747201 : Nat.Prime 6215074747201 :=
  lucas_cert 6215074747201 13 6 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 11, 13078861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_5, pr_11, pr_13078861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9681796398947 : Nat.Prime 9681796398947 :=
  lucas_cert 9681796398947 2 6 [2, 7, 5651, 9283, 13183]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_5651, pr_9283, pr_13183])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9857737155463 : Nat.Prime 9857737155463 :=
  lucas_cert 9857737155463 5 6 [2, 3, 7, 29, 37, 4217, 51871]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_29, pr_37, pr_4217, pr_51871])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12397246021361 : Nat.Prime 12397246021361 :=
  lucas_cert 12397246021361 3 6 [2, 2, 2, 2, 5, 37, 4188258791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_37, pr_4188258791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18360250452977 : Nat.Prime 18360250452977 :=
  lucas_cert 18360250452977 5 6 [2, 2, 2, 2, 17, 17, 3970642399]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_17, pr_17, pr_3970642399])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20127389182379 : Nat.Prime 20127389182379 :=
  lucas_cert 20127389182379 2 6 [2, 619, 16257988031]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_619, pr_16257988031])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28059810762433 : Nat.Prime 28059810762433 :=
  lucas_cert 28059810762433 5 6 [2, 2, 2, 2, 2, 2, 3, 41, 53, 67254877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_41, pr_53, pr_67254877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28753302853087 : Nat.Prime 28753302853087 :=
  lucas_cert 28753302853087 7 6 [2, 3, 7, 59, 89, 130375633]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_59, pr_89, pr_130375633])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35526992294609 : Nat.Prime 35526992294609 :=
  lucas_cert 35526992294609 3 6 [2, 2, 2, 2, 23, 14879, 6488389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_23, pr_14879, pr_6488389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_76744527750731 : Nat.Prime 76744527750731 :=
  lucas_cert 76744527750731 2 6 [2, 5, 7, 3019, 363150181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_3019, pr_363150181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_77807147292503 : Nat.Prime 77807147292503 :=
  lucas_cert 77807147292503 5 6 [2, 17, 73, 31348568611]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_73, pr_31348568611])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_85384915399027 : Nat.Prime 85384915399027 :=
  lucas_cert 85384915399027 3 6 [2, 3, 3, 3, 31, 51006520549]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_31, pr_51006520549])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_162597166847881 : Nat.Prime 162597166847881 :=
  lucas_cert 162597166847881 7 6 [2, 2, 2, 3, 5, 97, 461, 30301147]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_97, pr_461, pr_30301147])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_184434177311051 : Nat.Prime 184434177311051 :=
  lucas_cert 184434177311051 6 6 [2, 5, 5, 47, 8087, 9704789]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_47, pr_8087, pr_9704789])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_197748738449921 : Nat.Prime 197748738449921 :=
  lucas_cert 197748738449921 3 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 53, 113, 227, 8117]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_7, pr_53, pr_113, pr_227, pr_8117])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_204710635813423 : Nat.Prime 204710635813423 :=
  lucas_cert 204710635813423 3 6 [2, 3, 521, 6367, 10285291]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_521, pr_6367, pr_10285291])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_242099935645987 : Nat.Prime 242099935645987 :=
  lucas_cert 242099935645987 3 6 [2, 3, 3, 11, 17, 71925114571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_17, pr_71925114571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_418562986357561 : Nat.Prime 418562986357561 :=
  lucas_cert 418562986357561 7 7 [2, 2, 2, 3, 5, 11, 11, 11, 11, 17, 1259, 11131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_11, pr_11, pr_11, pr_11, pr_17, pr_1259, pr_11131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_452824604065751 : Nat.Prime 452824604065751 :=
  lucas_cert 452824604065751 7 7 [2, 5, 5, 5, 7, 59, 4385710451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_7, pr_59, pr_4385710451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_463727276040313 : Nat.Prime 463727276040313 :=
  lucas_cert 463727276040313 5 7 [2, 2, 2, 3, 3, 29, 241, 921541939]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_29, pr_241, pr_921541939])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_833732508401263 : Nat.Prime 833732508401263 :=
  lucas_cert 833732508401263 5 7 [2, 3, 3, 17, 31, 87890840017]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_17, pr_31, pr_87890840017])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_834490119087067 : Nat.Prime 834490119087067 :=
  lucas_cert 834490119087067 5 7 [2, 3, 13, 23, 4447, 104599987]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_23, pr_4447, pr_104599987])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1202589626029013 : Nat.Prime 1202589626029013 :=
  lucas_cert 1202589626029013 2 7 [2, 2, 13, 11411, 2026704371]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_11411, pr_2026704371])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1667030709539231 : Nat.Prime 1667030709539231 :=
  lucas_cert 1667030709539231 7 7 [2, 5, 7, 59197, 402296137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_59197, pr_402296137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2220272501210417 : Nat.Prime 2220272501210417 :=
  lucas_cert 2220272501210417 3 7 [2, 2, 2, 2, 103, 1347252731317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_103, pr_1347252731317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2783017936080671 : Nat.Prime 2783017936080671 :=
  lucas_cert 2783017936080671 7 7 [2, 5, 17, 17, 41, 2621, 8961223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_17, pr_41, pr_2621, pr_8961223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4093204977277417 : Nat.Prime 4093204977277417 :=
  lucas_cert 4093204977277417 19 7 [2, 2, 2, 3, 3, 3, 7, 11, 13, 107, 176926093]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_11, pr_13, pr_107, pr_176926093])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5636963037465601 : Nat.Prime 5636963037465601 :=
  lucas_cert 5636963037465601 29 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 31, 97, 149, 163819]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_31, pr_97, pr_149, pr_163819])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5647873292133601 : Nat.Prime 5647873292133601 :=
  lucas_cert 5647873292133601 31 7 [2, 2, 2, 2, 2, 3, 5, 5, 11, 1723, 3581, 34673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_11, pr_1723, pr_3581, pr_34673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18584774046020617 : Nat.Prime 18584774046020617 :=
  lucas_cert 18584774046020617 13 7 [2, 2, 2, 3, 7, 89, 197, 2663, 2369303]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_89, pr_197, pr_2663, pr_2369303])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_84413238703660609 : Nat.Prime 84413238703660609 :=
  lucas_cert 84413238703660609 11 8 [2, 2, 2, 2, 2, 2, 3, 7, 41, 4871, 314491787]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_41, pr_4871, pr_314491787])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86022680855503501 : Nat.Prime 86022680855503501 :=
  lucas_cert 86022680855503501 2 8 [2, 2, 3, 3, 3, 3, 3, 5, 5, 5, 708005603749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_5, pr_5, pr_5, pr_708005603749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_96076791871613611 : Nat.Prime 96076791871613611 :=
  lucas_cert 96076791871613611 13 8 [2, 3, 5, 29, 43, 59, 113, 127, 3033169]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_29, pr_43, pr_59, pr_113, pr_127, pr_3033169])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_102978012635357659 : Nat.Prime 102978012635357659 :=
  lucas_cert 102978012635357659 2 8 [2, 3, 31, 191, 2898666121583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_191, pr_2898666121583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_103219834515055549 : Nat.Prime 103219834515055549 :=
  lucas_cert 103219834515055549 10 8 [2, 2, 3, 137, 269, 51517, 4530629]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_137, pr_269, pr_51517, pr_4530629])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_160234540187544653 : Nat.Prime 160234540187544653 :=
  lucas_cert 160234540187544653 2 8 [2, 2, 229, 2593, 67461834679]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_229, pr_2593, pr_67461834679])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_197766803208315851 : Nat.Prime 197766803208315851 :=
  lucas_cert 197766803208315851 6 8 [2, 5, 5, 17, 17, 19, 107, 6732062941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_17, pr_17, pr_19, pr_107, pr_6732062941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_217548783829838389 : Nat.Prime 217548783829838389 :=
  lucas_cert 217548783829838389 7 8 [2, 2, 3, 233, 77807147292503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_233, pr_77807147292503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_276897377944182547 : Nat.Prime 276897377944182547 :=
  lucas_cert 276897377944182547 2 8 [2, 3, 3, 433, 35526992294609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_433, pr_35526992294609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_581546606903256979 : Nat.Prime 581546606903256979 :=
  lucas_cert 581546606903256979 3 8 [2, 3, 3, 97, 137, 2341, 1038528229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_97, pr_137, pr_2341, pr_1038528229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_658812288653553079 : Nat.Prime 658812288653553079 :=
  lucas_cert 658812288653553079 21 8 [2, 3, 3, 11, 31, 83, 151, 331, 1277, 20261]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_31, pr_83, pr_151, pr_331, pr_1277, pr_20261])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1100876018364883721 : Nat.Prime 1100876018364883721 :=
  lucas_cert 1100876018364883721 3 8 [2, 2, 2, 5, 17, 97, 617, 27050332021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_17, pr_97, pr_617, pr_27050332021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1182083728567424047 : Nat.Prime 1182083728567424047 :=
  lucas_cert 1182083728567424047 6 8 [2, 3, 7, 13, 24383477, 88789163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_13, pr_24383477, pr_88789163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3011347479614249131 : Nat.Prime 3011347479614249131 :=
  lucas_cert 3011347479614249131 11 8 [2, 3, 5, 19, 59957, 88114244437]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_19, pr_59957, pr_88114244437])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3066318786106354837 : Nat.Prime 3066318786106354837 :=
  lucas_cert 3066318786106354837 2 8 [2, 2, 3, 145230011, 1759461173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_145230011, pr_1759461173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3453412901832690553 : Nat.Prime 3453412901832690553 :=
  lucas_cert 3453412901832690553 10 8 [2, 2, 2, 3, 3, 7, 29, 103, 52733, 43501103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_29, pr_103, pr_52733, pr_43501103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4336790831080504259 : Nat.Prime 4336790831080504259 :=
  lucas_cert 4336790831080504259 6 8 [2, 7, 11, 41, 70951, 9680669147]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_41, pr_70951, pr_9680669147])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5608802277842815729 : Nat.Prime 5608802277842815729 :=
  lucas_cert 5608802277842815729 11 8 [2, 2, 2, 2, 3, 3, 3, 3, 187123, 23127993541]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_187123, pr_23127993541])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5868415595896905323 : Nat.Prime 5868415595896905323 :=
  lucas_cert 5868415595896905323 2 8 [2, 330209111, 8885908051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_330209111, pr_8885908051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6429171162192229697 : Nat.Prime 6429171162192229697 :=
  lucas_cert 6429171162192229697 3 8 [2, 2, 2, 2, 2, 2, 7, 23, 31, 20127389182379]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_23, pr_31, pr_20127389182379])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8697724869885745541 : Nat.Prime 8697724869885745541 :=
  lucas_cert 8697724869885745541 2 8 [2, 2, 5, 7, 11, 5647873292133601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_11, pr_5647873292133601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9520972806333758431 : Nat.Prime 9520972806333758431 :=
  lucas_cert 9520972806333758431 15 8 [2, 3, 5, 17, 257, 27953, 2598660833]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_257, pr_27953, pr_2598660833])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13444476836590589479 : Nat.Prime 13444476836590589479 :=
  lucas_cert 13444476836590589479 7 8 [2, 3, 13, 23, 12479, 600539646253]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_23, pr_12479, pr_600539646253])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13753593975618284111 : Nat.Prime 13753593975618284111 :=
  lucas_cert 13753593975618284111 11 8 [2, 5, 224968241, 6113571371]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_224968241, pr_6113571371])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26831423036065352611 : Nat.Prime 26831423036065352611 :=
  lucas_cert 26831423036065352611 3 9 [2, 3, 5, 17, 257, 204710635813423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_257, pr_204710635813423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33563856450515702761 : Nat.Prime 33563856450515702761 :=
  lucas_cert 33563856450515702761 11 9 [2, 2, 2, 3, 3, 5, 19, 29, 281, 673, 894739007]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_19, pr_29, pr_281, pr_673, pr_894739007])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51366149455494753931 : Nat.Prime 51366149455494753931 :=
  lucas_cert 51366149455494753931 3 9 [2, 3, 5, 17, 179, 32009, 78839, 222967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_179, pr_32009, pr_78839, pr_222967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51441563151591093599 : Nat.Prime 51441563151591093599 :=
  lucas_cert 51441563151591093599 17 9 [2, 13, 23, 86022680855503501]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_23, pr_86022680855503501])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62816587707568171991 : Nat.Prime 62816587707568171991 :=
  lucas_cert 62816587707568171991 13 9 [2, 5, 61, 102978012635357659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_61, pr_102978012635357659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86977595801949844993 : Nat.Prime 86977595801949844993 :=
  lucas_cert 86977595801949844993 5 9 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 11, 13, 4889, 68611, 168643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_11, pr_13, pr_4889, pr_68611, pr_168643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_99695503427255026561 : Nat.Prime 99695503427255026561 :=
  lucas_cert 99695503427255026561 11 9 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 59, 97, 52571, 19176169]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_59, pr_97, pr_52571, pr_19176169])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_179281665283977038513 : Nat.Prime 179281665283977038513 :=
  lucas_cert 179281665283977038513 3 9 [2, 2, 2, 2, 17, 233, 743, 2657, 1432948837]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_17, pr_233, pr_743, pr_2657, pr_1432948837])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_260242449712509916159 : Nat.Prime 260242449712509916159 :=
  lucas_cert 260242449712509916159 6 9 [2, 3, 13, 23, 23, 123517, 51062388877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_23, pr_23, pr_123517, pr_51062388877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_382027665134363932751 : Nat.Prime 382027665134363932751 :=
  lucas_cert 382027665134363932751 11 9 [2, 5, 5, 5, 11, 222483011, 624403411]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_11, pr_222483011, pr_624403411])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_605258695596920688853 : Nat.Prime 605258695596920688853 :=
  lucas_cert 605258695596920688853 2 9 [2, 2, 3, 23, 4729, 463727276040313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_23, pr_4729, pr_463727276040313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1491477035689218775711 : Nat.Prime 1491477035689218775711 :=
  lucas_cert 1491477035689218775711 6 9 [2, 3, 5, 19, 367, 577, 2185103, 5654939]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_19, pr_367, pr_577, pr_2185103, pr_5654939])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3849680630908369891889 : Nat.Prime 3849680630908369891889 :=
  lucas_cert 3849680630908369891889 3 9 [2, 2, 2, 2, 41, 5868415595896905323]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_41, pr_5868415595896905323])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4410975230650827973711 : Nat.Prime 4410975230650827973711 :=
  lucas_cert 4410975230650827973711 6 9 [2, 3, 3, 3, 5, 59, 276897377944182547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_59, pr_276897377944182547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8475540333828430416991 : Nat.Prime 8475540333828430416991 :=
  lucas_cert 8475540333828430416991 3 10 [2, 3, 5, 239, 1182083728567424047]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_239, pr_1182083728567424047])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19810844310673733755267 : Nat.Prime 19810844310673733755267 :=
  lucas_cert 19810844310673733755267 5 10 [2, 3, 3, 19, 3550740709, 16313904647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_19, pr_3550740709, pr_16313904647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25349242986637720573561 : Nat.Prime 25349242986637720573561 :=
  lucas_cert 25349242986637720573561 7 10 [2, 2, 2, 3, 5, 19, 47, 531623, 444967741667]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_19, pr_47, pr_531623, pr_444967741667])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57456864706946307876211 : Nat.Prime 57456864706946307876211 :=
  lucas_cert 57456864706946307876211 2 10 [2, 3, 5, 7, 201006107, 1361173159043]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_201006107, pr_1361173159043])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_179058312604392742511009 : Nat.Prime 179058312604392742511009 :=
  lucas_cert 179058312604392742511009 3 10 [2, 2, 2, 2, 2, 17, 17, 89, 217548783829838389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_17, pr_17, pr_89, pr_217548783829838389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_199957736328435366769577 : Nat.Prime 199957736328435366769577 :=
  lucas_cert 199957736328435366769577 3 10 [2, 2, 2, 11, 23, 37, 14216929, 187810636613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_23, pr_37, pr_14216929, pr_187810636613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_203366921720565351454609 : Nat.Prime 203366921720565351454609 :=
  lucas_cert 203366921720565351454609 13 10 [2, 2, 2, 2, 3, 7, 605258695596920688853]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_605258695596920688853])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_208903749939098359960627 : Nat.Prime 208903749939098359960627 :=
  lucas_cert 208903749939098359960627 2 10 [2, 3, 3, 7, 433, 2273, 10093, 17321, 9635963]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_433, pr_2273, pr_10093, pr_17321, pr_9635963])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_593783678966863030035641 : Nat.Prime 593783678966863030035641 :=
  lucas_cert 593783678966863030035641 3 10 [2, 2, 2, 5, 37, 53, 2557, 3457, 151969, 5635151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_37, pr_53, pr_2557, pr_3457, pr_151969, pr_5635151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_702571152848515680108187 : Nat.Prime 702571152848515680108187 :=
  lucas_cert 702571152848515680108187 2 10 [2, 3, 3, 1231, 128579677, 246596793671]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1231, pr_128579677, pr_246596793671])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2034439836951867299888617 : Nat.Prime 2034439836951867299888617 :=
  lucas_cert 2034439836951867299888617 5 11 [2, 2, 2, 3, 3, 31, 641, 853, 1667030709539231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_31, pr_641, pr_853, pr_1667030709539231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2695221826157440872603139 : Nat.Prime 2695221826157440872603139 :=
  lucas_cert 2695221826157440872603139 3 11 [2, 3, 53, 8475540333828430416991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_53, pr_8475540333828430416991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5133722204089087772772877 : Nat.Prime 5133722204089087772772877 :=
  lucas_cert 5133722204089087772772877 2 11 [2, 2, 3, 2319581923, 184434177311051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_2319581923, pr_184434177311051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6444365376140611199022187 : Nat.Prime 6444365376140611199022187 :=
  lucas_cert 6444365376140611199022187 3 11 [2, 3, 3, 3, 31, 3849680630908369891889]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_31, pr_3849680630908369891889])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13842607235828485645766393 : Nat.Prime 13842607235828485645766393 :=
  lucas_cert 13842607235828485645766393 3 11 [2, 2, 2, 97, 1297, 13753593975618284111]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_97, pr_1297, pr_13753593975618284111])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40862051368744071061323811 : Nat.Prime 40862051368744071061323811 :=
  lucas_cert 40862051368744071061323811 3 11 [2, 3, 3, 5, 37, 6481953509, 1893084589373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_37, pr_6481953509, pr_1893084589373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_211946433387895805842577533 : Nat.Prime 211946433387895805842577533 :=
  lucas_cert 211946433387895805842577533 5 11 [2, 2, 3, 11, 25561, 62816587707568171991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_25561, pr_62816587707568171991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_618970019642690137449562111 : Nat.Prime 618970019642690137449562111 :=
  lucas_cert 618970019642690137449562111 3 12 [2, 3, 5, 17, 23, 89, 353, 397, 683, 2113, 2931542417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_23, pr_89, pr_353, pr_397, pr_683, pr_2113, pr_2931542417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5702451577639775545838643151 : Nat.Prime 5702451577639775545838643151 :=
  lucas_cert 5702451577639775545838643151 3 12 [2, 3, 5, 5, 11, 17, 1163, 1471, 5197, 43793, 522130351]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_11, pr_17, pr_1163, pr_1471, pr_5197, pr_43793, pr_522130351])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7206178735188457398647636123 : Nat.Prime 7206178735188457398647636123 :=
  lucas_cert 7206178735188457398647636123 2 12 [2, 17, 211946433387895805842577533]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_211946433387895805842577533])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11245537062927948898279054231 : Nat.Prime 11245537062927948898279054231 :=
  lucas_cert 11245537062927948898279054231 3 12 [2, 3, 5, 13, 6637, 7872521, 18074327, 30532883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_13, pr_6637, pr_7872521, pr_18074327, pr_30532883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14412357470376914797295272247 : Nat.Prime 14412357470376914797295272247 :=
  lucas_cert 14412357470376914797295272247 5 12 [2, 7206178735188457398647636123]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_7206178735188457398647636123])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_292653113147157205779127526827 : Nat.Prime 292653113147157205779127526827 :=
  lucas_cert 292653113147157205779127526827 7 13 [2, 3, 3, 7, 13, 1087, 16976719043, 9681796398947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_13, pr_1087, pr_16976719043, pr_9681796398947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1456235596904319041738812533139 : Nat.Prime 1456235596904319041738812533139 :=
  lucas_cert 1456235596904319041738812533139 3 13 [2, 3, 7, 19, 37, 199, 44029, 97547, 725113, 79582123]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_19, pr_37, pr_199, pr_44029, pr_97547, pr_725113, pr_79582123])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2974602545345365208147258362099 : Nat.Prime 2974602545345365208147258362099 :=
  lucas_cert 2974602545345365208147258362099 2 13 [2, 3, 3, 11, 163, 175673, 188519, 2783017936080671]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_163, pr_175673, pr_188519, pr_2783017936080671])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7263304785318816573642492434599 : Nat.Prime 7263304785318816573642492434599 :=
  lucas_cert 7263304785318816573642492434599 6 13 [2, 3, 101, 4447, 2695221826157440872603139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_101, pr_4447, pr_2695221826157440872603139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14973866897175265228063698945547 : Nat.Prime 14973866897175265228063698945547 :=
  lucas_cert 14973866897175265228063698945547 11 13 [2, 3, 3, 3, 3, 7, 7, 11, 19, 31, 3793739233, 76744527750731]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_7, pr_7, pr_11, pr_19, pr_31, pr_3793739233, pr_76744527750731])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24124332437713924084267316537353 : Nat.Prime 24124332437713924084267316537353 :=
  lucas_cert 24124332437713924084267316537353 5 14 [2, 2, 2, 3, 13, 89, 283330547, 3066318786106354837]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_13, pr_89, pr_283330547, pr_3066318786106354837])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44667711762797798403039426178361 : Nat.Prime 44667711762797798403039426178361 :=
  lucas_cert 44667711762797798403039426178361 21 14 [2, 2, 2, 5, 11, 23, 251, 307, 370879, 148125737, 1042649473]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_11, pr_23, pr_251, pr_307, pr_370879, pr_148125737, pr_1042649473])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1170711644777651877659556633665719 : Nat.Prime 1170711644777651877659556633665719 :=
  lucas_cert 1170711644777651877659556633665719 3 14 [2, 3, 7, 97, 45216517, 16215900691, 391913958481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_97, pr_45216517, pr_16215900691, pr_391913958481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2227695087565244669346594167944817 : Nat.Prime 2227695087565244669346594167944817 :=
  lucas_cert 2227695087565244669346594167944817 3 14 [2, 2, 2, 2, 7, 677, 719, 40862051368744071061323811]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_677, pr_719, pr_40862051368744071061323811])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3432892698661472269137990618430081 : Nat.Prime 3432892698661472269137990618430081 :=
  lucas_cert 3432892698661472269137990618430081 11 14 [2, 2, 2, 2, 2, 2, 2, 3, 5, 10940407, 73607021, 2220272501210417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_10940407, pr_73607021, pr_2220272501210417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4169136946773000713270790657459827 : Nat.Prime 4169136946773000713270790657459827 :=
  lucas_cert 4169136946773000713270790657459827 5 14 [2, 7, 41, 7263304785318816573642492434599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_41, pr_7263304785318816573642492434599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57266798687710025751934018946074073 : Nat.Prime 57266798687710025751934018946074073 :=
  lucas_cert 57266798687710025751934018946074073 3 15 [2, 2, 2, 7901, 1289557, 702571152848515680108187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7901, pr_1289557, pr_702571152848515680108187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_107636344217840413139193500838915409 : Nat.Prime 107636344217840413139193500838915409 :=
  lucas_cert 107636344217840413139193500838915409 53 15 [2, 2, 2, 2, 3, 7, 19, 37, 37, 2399, 5133722204089087772772877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_19, pr_37, pr_37, pr_2399, pr_5133722204089087772772877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_114533597375420051503868037892148147 : Nat.Prime 114533597375420051503868037892148147 :=
  lucas_cert 114533597375420051503868037892148147 2 15 [2, 57266798687710025751934018946074073]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_57266798687710025751934018946074073])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_338858733065598401355195539629373089 : Nat.Prime 338858733065598401355195539629373089 :=
  lucas_cert 338858733065598401355195539629373089 53 15 [2, 2, 2, 2, 2, 3, 7, 17, 17, 17, 59, 277, 976823, 6429171162192229697]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_17, pr_17, pr_17, pr_59, pr_277, pr_976823, pr_6429171162192229697])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15653990705896313547269237220041169361 : Nat.Prime 15653990705896313547269237220041169361 :=
  lucas_cert 15653990705896313547269237220041169361 11 16 [2, 2, 2, 2, 3, 5, 19, 3432892698661472269137990618430081]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_19, pr_3432892698661472269137990618430081])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36614110124735294634435619027766763481 : Nat.Prime 36614110124735294634435619027766763481 :=
  lucas_cert 36614110124735294634435619027766763481 13 16 [2, 2, 2, 3, 5, 53, 503, 1315884335291, 8697724869885745541]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_53, pr_503, pr_1315884335291, pr_8697724869885745541])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_105307626864685948568012499365432914247 : Nat.Prime 105307626864685948568012499365432914247 :=
  lucas_cert 105307626864685948568012499365432914247 5 16 [2, 1373, 536869, 1390199, 316010141, 162597166847881]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_1373, pr_536869, pr_1390199, pr_316010141, pr_162597166847881])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_330643834936247066639951011671532197217 : Nat.Prime 330643834936247066639951011671532197217 :=
  lucas_cert 330643834936247066639951011671532197217 5 16 [2, 2, 2, 2, 2, 3, 3, 47, 613, 195942793, 203366921720565351454609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_47, pr_613, pr_195942793, pr_203366921720565351454609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1007715965875748226745472989687556259131 : Nat.Prime 1007715965875748226745472989687556259131 :=
  lucas_cert 1007715965875748226745472989687556259131 10 17 [2, 5, 53, 131925043, 14412357470376914797295272247]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_53, pr_131925043, pr_14412357470376914797295272247])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2822551529460330847604262086149015242689 : Nat.Prime 2822551529460330847604262086149015242689 :=
  lucas_cert 2822551529460330847604262086149015242689 3 17 [2, 2, 2, 2, 2, 2, 11, 23, 37, 53, 4268507, 17316907589, 1202589626029013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_11, pr_23, pr_37, pr_53, pr_4268507, pr_17316907589, pr_1202589626029013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4074891477354886815033308087379995347151 : Nat.Prime 4074891477354886815033308087379995347151 :=
  lucas_cert 4074891477354886815033308087379995347151 7 17 [2, 5, 5, 11, 19, 79, 39839, 773228936539, 160234540187544653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_11, pr_19, pr_79, pr_39839, pr_773228936539, pr_160234540187544653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7993364465170792998716337691033251350895453313 : Nat.Prime 7993364465170792998716337691033251350895453313 :=
  lucas_cert 7993364465170792998716337691033251350895453313 5 20 [2, 2, 2, 2, 2, 2, 2, 3, 89, 2221, 105307626864685948568012499365432914247]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_89, pr_2221, pr_105307626864685948568012499365432914247])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_83269018463382699095374693365201033272890528771 : Nat.Prime 83269018463382699095374693365201033272890528771 :=
  lucas_cert 83269018463382699095374693365201033272890528771 2 20 [2, 3, 5, 29052707, 32117863, 2974602545345365208147258362099]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_29052707, pr_32117863, pr_2974602545345365208147258362099])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_170886618823141738081830950807292771648313599433 : Nat.Prime 170886618823141738081830950807292771648313599433 :=
  lucas_cert 170886618823141738081830950807292771648313599433 5 20 [2, 2, 2, 3, 3, 3, 3, 3, 11, 24169, 330643834936247066639951011671532197217]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_11, pr_24169, pr_330643834936247066639951011671532197217])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4208294233956797425130919816599881666210245073061 : Nat.Prime 4208294233956797425130919816599881666210245073061 :=
  lucas_cert 4208294233956797425130919816599881666210245073061 3 21 [2, 2, 5, 23, 211, 311, 12397246021361, 11245537062927948898279054231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_23, pr_211, pr_311, pr_12397246021361, pr_11245537062927948898279054231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_328017025014102923449988663752960080886511412965881 : Nat.Prime 328017025014102923449988663752960080886511412965881 :=
  lucas_cert 328017025014102923449988663752960080886511412965881 23 21 [2, 2, 2, 3, 3, 5, 7, 7, 13, 29, 43, 107, 113, 127, 337, 1429, 5419, 14449, 19810844310673733755267]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_7, pr_7, pr_13, pr_29, pr_43, pr_107, pr_113, pr_127, pr_337, pr_1429, pr_5419, pr_14449, pr_19810844310673733755267])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3320934994356628805321733520790947608989420068445023 : Nat.Prime 3320934994356628805321733520790947608989420068445023 :=
  lucas_cert 3320934994356628805321733520790947608989420068445023 3 22 [2, 3, 17, 17, 23, 83269018463382699095374693365201033272890528771]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_17, pr_23, pr_83269018463382699095374693365201033272890528771])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21234370960880098806027750185552713706866970578963970119 : Nat.Prime 21234370960880098806027750185552713706866970578963970119 :=
  lucas_cert 21234370960880098806027750185552713706866970578963970119 15 23 [2, 3, 7, 17, 37, 191, 4208294233956797425130919816599881666210245073061]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_17, pr_37, pr_191, pr_4208294233956797425130919816599881666210245073061])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1657154808755021818820630633083400618861135574408955395309601 : Nat.Prime 1657154808755021818820630633083400618861135574408955395309601 :=
  lucas_cert 1657154808755021818820630633083400618861135574408955395309601 37 26 [2, 2, 2, 2, 2, 3, 5, 5, 11, 31, 41, 233, 601, 1721, 1801, 38201894747, 531047775101, 5608802277842815729]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_11, pr_31, pr_41, pr_233, pr_601, pr_1721, pr_1801, pr_38201894747, pr_531047775101, pr_5608802277842815729])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22263485343435683412693923533443917032613157943146077977190561 : Nat.Prime 22263485343435683412693923533443917032613157943146077977190561 :=
  lucas_cert 22263485343435683412693923533443917032613157943146077977190561 15 26 [2, 2, 2, 2, 2, 5, 13, 23, 208903749939098359960627, 2227695087565244669346594167944817]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_13, pr_23, pr_208903749939098359960627, pr_2227695087565244669346594167944817])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51954390877748655744256192963206220919272895548843817842228913 : Nat.Prime 51954390877748655744256192963206220919272895548843817842228913 :=
  lucas_cert 51954390877748655744256192963206220919272895548843817842228913 3 26 [2, 2, 2, 2, 7, 19, 29, 41, 179281665283977038513, 114533597375420051503868037892148147]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_19, pr_29, pr_41, pr_179281665283977038513, pr_114533597375420051503868037892148147])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10038903777149910946126741017108754570611942191560591325431728188591011 : Nat.Prime 10038903777149910946126741017108754570611942191560591325431728188591011 :=
  lucas_cert 10038903777149910946126741017108754570611942191560591325431728188591011 10 30 [2, 3, 5, 59, 167, 233, 881, 1103, 2089, 3033169, 3991619, 103219834515055549, 57456864706946307876211]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_59, pr_167, pr_233, pr_881, pr_1103, pr_2089, pr_3033169, pr_3991619, pr_103219834515055549, pr_57456864706946307876211])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro t ht hlt hto htp
  have key : ∀ l : List ℕ, l.prod = 2 ^ (2 * t) - 1 → (∀ p ∈ l, p.Prime) →
      (∏ p ∈ l.toFinset, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
        (l.count p * t).descFactorial (j + 1) / (j + 1).factorial * (p ^ 2 - 1) ^ j)) %
          2 ^ min 16 (2 * t + 1) ≠ 1 →
      (let u := t.minFac
      let v := t / u
      let A := 2 ^ v - 1
      let B := (∑ i ∈ Finset.range u, (2 ^ v) ^ i)
      let C := 2 ^ t + 1
      let poly (p e r : ℕ) :=
        1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
      let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
      let r := (2 * t + 2) / 3
      product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
      (product A r * product B r * product C r) % 2 ^ (2 * t + 1) ≠ 1) := by
    intro l h1 h2 h3 _ _ _ _ _ _ _ _ hf
    exact absurd hf (filter_false t l h1 h2 h3)
  interval_cases t <;>
    first
    | (exfalso; revert hto; decide)
    | (exfalso; revert htp; norm_num; done)
    | skip
  · exact key [3, 23, 23, 47, 89, 683, 4049, 85009, 178481, 2796203, 31797547, 4103188409, 81776791273, 199957736328435366769577, 44667711762797798403039426178361, 2822551529460330847604262086149015242689]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_23, pr_23, pr_47, pr_89, pr_683, pr_4049, pr_85009, pr_178481, pr_2796203, pr_31797547, pr_4103188409, pr_81776791273, pr_199957736328435366769577, pr_44667711762797798403039426178361, pr_2822551529460330847604262086149015242689])
      (by decide +kernel)
  · exact key [3, 3, 7, 11, 31, 103, 151, 307, 331, 2143, 2857, 6529, 11119, 12241, 43691, 106591, 131071, 949111, 418562986357561, 9520972806333758431, 26831423036065352611, 51366149455494753931, 5702451577639775545838643151]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_11, pr_31, pr_103, pr_151, pr_307, pr_331, pr_2143, pr_2857, pr_6529, pr_11119, pr_12241, pr_43691, pr_106591, pr_131071, pr_949111, pr_418562986357561, pr_9520972806333758431, pr_26831423036065352611, pr_51366149455494753931, pr_5702451577639775545838643151])
      (by decide +kernel)
  · exact key [3, 43, 127, 223, 1777, 25781083, 616318177, 2499285769, 1456235596904319041738812533139, 107636344217840413139193500838915409, 21234370960880098806027750185552713706866970578963970119]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_43, pr_127, pr_223, pr_1777, pr_25781083, pr_616318177, pr_2499285769, pr_1456235596904319041738812533139, pr_107636344217840413139193500838915409, pr_21234370960880098806027750185552713706866970578963970119])
      (by decide +kernel)
  · exact key [3, 3, 3, 7, 19, 59, 73, 233, 523, 1103, 2089, 4177, 3033169, 6929826139, 9857737155463, 96076791871613611, 3453412901832690553, 33563856450515702761, 328017025014102923449988663752960080886511412965881]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_3, pr_7, pr_19, pr_59, pr_73, pr_233, pr_523, pr_1103, pr_2089, pr_4177, pr_3033169, pr_6929826139, pr_9857737155463, pr_96076791871613611, pr_3453412901832690553, pr_33563856450515702761, pr_328017025014102923449988663752960080886511412965881])
      (by decide +kernel)
  · exact key [3, 11, 31, 107, 6361, 69431, 20394401, 29324808311, 28059810762433, 197748738449921, 593783678966863030035641, 36614110124735294634435619027766763481, 1007715965875748226745472989687556259131]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_31, pr_107, pr_6361, pr_69431, pr_20394401, pr_29324808311, pr_28059810762433, pr_197748738449921, pr_593783678966863030035641, pr_36614110124735294634435619027766763481, pr_1007715965875748226745472989687556259131])
      (by decide +kernel)
  · exact key [3, 3, 7, 179, 3739, 4273, 62020897, 78903841, 28753302853087, 18584774046020617, 618970019642690137449562111, 24124332437713924084267316537353, 7993364465170792998716337691033251350895453313]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_179, pr_3739, pr_4273, pr_62020897, pr_78903841, pr_28753302853087, pr_18584774046020617, pr_618970019642690137449562111, pr_24124332437713924084267316537353, pr_7993364465170792998716337691033251350895453313])
      (by decide +kernel)
  · exact key [3, 3, 7, 7, 43, 79, 127, 337, 547, 911, 2731, 5419, 8191, 121369, 224771, 1210483, 22366891, 108749551, 112901153, 23140471537, 25829691707, 105310750819, 4093204977277417, 86977595801949844993, 292653113147157205779127526827]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_7, pr_43, pr_79, pr_127, pr_337, pr_547, pr_911, pr_2731, pr_5419, pr_8191, pr_121369, pr_224771, pr_1210483, pr_22366891, pr_108749551, pr_112901153, pr_23140471537, pr_25829691707, pr_105310750819, pr_4093204977277417, pr_86977595801949844993, pr_292653113147157205779127526827])
      (by decide +kernel)
  · exact key [3, 11, 11, 23, 31, 89, 251, 601, 683, 881, 1801, 2971, 3191, 4051, 201961, 48912491, 382027665134363932751, 4074891477354886815033308087379995347151, 1657154808755021818820630633083400618861135574408955395309601]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_11, pr_23, pr_31, pr_89, pr_251, pr_601, pr_683, pr_881, pr_1801, pr_2971, pr_3191, pr_4051, pr_201961, pr_48912491, pr_382027665134363932751, pr_4074891477354886815033308087379995347151, pr_1657154808755021818820630633083400618861135574408955395309601])
      (by decide +kernel)
  · exact key [3, 3, 3, 7, 19, 73, 16183, 26227, 34039, 1437967, 529510939, 715827883, 2147483647, 2903110321, 119232435043, 85384915399027, 833732508401263, 658812288653553079, 2034439836951867299888617, 6444365376140611199022187]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_3, pr_7, pr_19, pr_73, pr_16183, pr_26227, pr_34039, pr_1437967, pr_529510939, pr_715827883, pr_2147483647, pr_2903110321, pr_119232435043, pr_85384915399027, pr_833732508401263, pr_658812288653553079, pr_2034439836951867299888617, pr_6444365376140611199022187])
      (by decide +kernel)
  · exact key [3, 3, 7, 11, 31, 151, 191, 331, 571, 2281, 32377, 174763, 524287, 1101811, 1212847, 160465489, 420778751, 30327152671, 3011347479614249131, 1491477035689218775711, 25349242986637720573561, 15653990705896313547269237220041169361]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_11, pr_31, pr_151, pr_191, pr_331, pr_571, pr_2281, pr_32377, pr_174763, pr_524287, pr_1101811, pr_1212847, pr_160465489, pr_420778751, pr_30327152671, pr_3011347479614249131, pr_1491477035689218775711, pr_25349242986637720573561, pr_15653990705896313547269237220041169361])
      (by decide +kernel)
  · exact key [3, 43, 83, 127, 1723, 13367, 164511353, 8831418697, 17137716527, 84413238703660609, 4336790831080504259, 4169136946773000713270790657459827, 51954390877748655744256192963206220919272895548843817842228913]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_43, pr_83, pr_127, pr_1723, pr_13367, pr_164511353, pr_8831418697, pr_17137716527, pr_84413238703660609, pr_4336790831080504259, pr_4169136946773000713270790657459827, pr_51954390877748655744256192963206220919272895548843817842228913])
      (by decide +kernel)
  · exact key [3, 43691, 72251, 79187, 131071, 1077971, 12761663, 18360250452977, 197766803208315851, 179058312604392742511009, 338858733065598401355195539629373089, 3320934994356628805321733520790947608989420068445023]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_43691, pr_72251, pr_79187, pr_131071, pr_1077971, pr_12761663, pr_18360250452977, pr_197766803208315851, pr_179058312604392742511009, pr_338858733065598401355195539629373089, pr_3320934994356628805321733520790947608989420068445023])
      (by decide +kernel)
  · exact key [3, 3, 7, 971, 1553, 11447, 25609, 31817, 272959, 2065304407, 5434876633, 5636963037465601, 581546606903256979, 1100876018364883721, 99695503427255026561, 13842607235828485645766393, 1170711644777651877659556633665719]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_971, pr_1553, pr_11447, pr_25609, pr_31817, pr_272959, pr_2065304407, pr_5434876633, pr_5636963037465601, pr_581546606903256979, pr_1100876018364883721, pr_99695503427255026561, pr_13842607235828485645766393, pr_1170711644777651877659556633665719])
      (by decide +kernel)
  · exact key [3, 11, 31, 2833, 4721, 37171, 132751, 179951, 5794391, 128818831, 1824726041, 3812358161, 3203431780337, 452824604065751, 4410975230650827973711, 10038903777149910946126741017108754570611942191560591325431728188591011]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_31, pr_2833, pr_4721, pr_37171, pr_132751, pr_179951, pr_5794391, pr_128818831, pr_1824726041, pr_3812358161, pr_3203431780337, pr_452824604065751, pr_4410975230650827973711, pr_10038903777149910946126741017108754570611942191560591325431728188591011])
      (by decide +kernel)
  · exact key [3, 3, 3, 3, 7, 19, 23, 67, 73, 89, 199, 683, 5347, 20857, 23761, 87211, 153649, 262657, 599479, 694387, 8950393, 33057806959, 6215074747201, 242099935645987, 14973866897175265228063698945547, 170886618823141738081830950807292771648313599433]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_3, pr_3, pr_7, pr_19, pr_23, pr_67, pr_73, pr_89, pr_199, pr_683, pr_5347, pr_20857, pr_23761, pr_87211, pr_153649, pr_262657, pr_599479, pr_694387, pr_8950393, pr_33057806959, pr_6215074747201, pr_242099935645987, pr_14973866897175265228063698945547, pr_170886618823141738081830950807292771648313599433])
      (by decide +kernel)
  · exact key [3, 47, 599, 2393, 2731, 8191, 178481, 2796203, 9341359, 14718679249, 834490119087067, 13444476836590589479, 51441563151591093599, 260242449712509916159, 22263485343435683412693923533443917032613157943146077977190561]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_47, pr_599, pr_2393, pr_2731, pr_8191, pr_178481, pr_2796203, pr_9341359, pr_14718679249, pr_834490119087067, pr_13444476836590589479, pr_51441563151591093599, pr_260242449712509916159, pr_22263485343435683412693923533443917032613157943146077977190561])
      (by decide +kernel)

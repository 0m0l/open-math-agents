import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1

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

theorem pr_193 : Nat.Prime 193 := by norm_num

theorem pr_197 : Nat.Prime 197 := by norm_num

theorem pr_199 : Nat.Prime 199 := by norm_num

theorem pr_211 : Nat.Prime 211 := by norm_num

theorem pr_223 : Nat.Prime 223 := by norm_num

theorem pr_227 : Nat.Prime 227 := by norm_num

theorem pr_229 : Nat.Prime 229 := by norm_num

theorem pr_233 : Nat.Prime 233 := by norm_num

theorem pr_239 : Nat.Prime 239 := by norm_num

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

theorem pr_359 : Nat.Prime 359 := by norm_num

theorem pr_367 : Nat.Prime 367 := by norm_num

theorem pr_379 : Nat.Prime 379 := by norm_num

theorem pr_383 : Nat.Prime 383 := by norm_num

theorem pr_389 : Nat.Prime 389 := by norm_num

theorem pr_397 : Nat.Prime 397 := by norm_num

theorem pr_401 : Nat.Prime 401 := by norm_num

theorem pr_419 : Nat.Prime 419 := by norm_num

theorem pr_421 : Nat.Prime 421 := by norm_num

theorem pr_431 : Nat.Prime 431 := by norm_num

theorem pr_433 : Nat.Prime 433 := by norm_num

theorem pr_439 : Nat.Prime 439 := by norm_num

theorem pr_443 : Nat.Prime 443 := by norm_num

theorem pr_449 : Nat.Prime 449 := by norm_num

theorem pr_457 : Nat.Prime 457 := by norm_num

theorem pr_463 : Nat.Prime 463 := by norm_num

theorem pr_467 : Nat.Prime 467 := by norm_num

theorem pr_479 : Nat.Prime 479 := by norm_num

theorem pr_487 : Nat.Prime 487 := by norm_num

theorem pr_491 : Nat.Prime 491 := by norm_num

theorem pr_499 : Nat.Prime 499 := by norm_num

theorem pr_503 : Nat.Prime 503 := by norm_num

theorem pr_509 : Nat.Prime 509 := by norm_num

theorem pr_521 : Nat.Prime 521 := by norm_num

theorem pr_523 : Nat.Prime 523 := by norm_num

theorem pr_563 : Nat.Prime 563 := by norm_num

theorem pr_569 : Nat.Prime 569 := by norm_num

theorem pr_571 : Nat.Prime 571 := by norm_num

theorem pr_587 : Nat.Prime 587 := by norm_num

theorem pr_593 : Nat.Prime 593 := by norm_num

theorem pr_601 : Nat.Prime 601 := by norm_num

theorem pr_607 : Nat.Prime 607 := by norm_num

theorem pr_613 : Nat.Prime 613 := by norm_num

theorem pr_617 : Nat.Prime 617 := by norm_num

theorem pr_619 : Nat.Prime 619 := by norm_num

theorem pr_631 : Nat.Prime 631 := by norm_num

theorem pr_641 : Nat.Prime 641 := by norm_num

theorem pr_643 : Nat.Prime 643 := by norm_num

theorem pr_647 : Nat.Prime 647 := by norm_num

theorem pr_661 : Nat.Prime 661 := by norm_num

theorem pr_673 : Nat.Prime 673 := by norm_num

theorem pr_683 : Nat.Prime 683 := by norm_num

theorem pr_709 : Nat.Prime 709 := by norm_num

theorem pr_733 : Nat.Prime 733 := by norm_num

theorem pr_751 : Nat.Prime 751 := by norm_num

theorem pr_757 : Nat.Prime 757 := by norm_num

theorem pr_761 : Nat.Prime 761 := by norm_num

theorem pr_773 : Nat.Prime 773 := by norm_num

theorem pr_787 : Nat.Prime 787 := by norm_num

theorem pr_797 : Nat.Prime 797 := by norm_num

theorem pr_809 : Nat.Prime 809 := by norm_num

theorem pr_811 : Nat.Prime 811 := by norm_num

theorem pr_821 : Nat.Prime 821 := by norm_num

theorem pr_827 : Nat.Prime 827 := by norm_num

theorem pr_839 : Nat.Prime 839 := by norm_num

theorem pr_877 : Nat.Prime 877 := by norm_num

theorem pr_883 : Nat.Prime 883 := by norm_num

theorem pr_887 : Nat.Prime 887 := by norm_num

theorem pr_941 : Nat.Prime 941 := by norm_num

theorem pr_947 : Nat.Prime 947 := by norm_num

theorem pr_971 : Nat.Prime 971 := by norm_num

theorem pr_991 : Nat.Prime 991 := by norm_num

theorem pr_997 : Nat.Prime 997 := by norm_num

theorem pr_1013 : Nat.Prime 1013 := by norm_num

theorem pr_1039 : Nat.Prime 1039 := by norm_num

theorem pr_1049 : Nat.Prime 1049 := by norm_num

theorem pr_1051 : Nat.Prime 1051 := by norm_num

theorem pr_1103 : Nat.Prime 1103 := by norm_num

theorem pr_1109 : Nat.Prime 1109 := by norm_num

theorem pr_1123 : Nat.Prime 1123 := by norm_num

theorem pr_1151 : Nat.Prime 1151 := by norm_num

theorem pr_1163 : Nat.Prime 1163 := by norm_num

theorem pr_1181 : Nat.Prime 1181 := by norm_num

theorem pr_1201 : Nat.Prime 1201 := by norm_num

theorem pr_1213 : Nat.Prime 1213 := by norm_num

theorem pr_1217 : Nat.Prime 1217 := by norm_num

theorem pr_1229 : Nat.Prime 1229 := by norm_num

theorem pr_1231 : Nat.Prime 1231 := by norm_num

theorem pr_1277 : Nat.Prime 1277 := by norm_num

theorem pr_1289 : Nat.Prime 1289 := by norm_num

theorem pr_1297 : Nat.Prime 1297 := by norm_num

theorem pr_1321 : Nat.Prime 1321 := by norm_num

theorem pr_1327 : Nat.Prime 1327 := by norm_num

theorem pr_1381 : Nat.Prime 1381 := by norm_num

theorem pr_1423 : Nat.Prime 1423 := by norm_num

theorem pr_1447 : Nat.Prime 1447 := by norm_num

theorem pr_1459 : Nat.Prime 1459 := by norm_num

theorem pr_1471 : Nat.Prime 1471 := by norm_num

theorem pr_1481 : Nat.Prime 1481 := by norm_num

theorem pr_1483 : Nat.Prime 1483 := by norm_num

theorem pr_1487 : Nat.Prime 1487 := by norm_num

theorem pr_1543 : Nat.Prime 1543 := by norm_num

theorem pr_1553 : Nat.Prime 1553 := by norm_num

theorem pr_1559 : Nat.Prime 1559 := by norm_num

theorem pr_1567 : Nat.Prime 1567 := by norm_num

theorem pr_1583 : Nat.Prime 1583 := by norm_num

theorem pr_1609 : Nat.Prime 1609 := by norm_num

theorem pr_1637 : Nat.Prime 1637 := by norm_num

theorem pr_1709 : Nat.Prime 1709 := by norm_num

theorem pr_1721 : Nat.Prime 1721 := by norm_num

theorem pr_1753 : Nat.Prime 1753 := by norm_num

theorem pr_1777 : Nat.Prime 1777 := by norm_num

theorem pr_1789 : Nat.Prime 1789 := by norm_num

theorem pr_1801 : Nat.Prime 1801 := by norm_num

theorem pr_1823 : Nat.Prime 1823 := by norm_num

theorem pr_1861 : Nat.Prime 1861 := by norm_num

theorem pr_1907 : Nat.Prime 1907 := by norm_num

theorem pr_1913 : Nat.Prime 1913 := by norm_num

theorem pr_1931 : Nat.Prime 1931 := by norm_num

theorem pr_1933 : Nat.Prime 1933 := by norm_num

theorem pr_1951 : Nat.Prime 1951 := by norm_num

theorem pr_2011 : Nat.Prime 2011 := by norm_num

theorem pr_2053 : Nat.Prime 2053 := by norm_num

theorem pr_2081 : Nat.Prime 2081 := by norm_num

theorem pr_2083 : Nat.Prime 2083 := by norm_num

theorem pr_2089 : Nat.Prime 2089 := by norm_num

theorem pr_2099 : Nat.Prime 2099 := by norm_num

theorem pr_2179 : Nat.Prime 2179 := by norm_num

theorem pr_2207 : Nat.Prime 2207 := by norm_num

theorem pr_2239 : Nat.Prime 2239 := by norm_num

theorem pr_2273 : Nat.Prime 2273 := by norm_num

theorem pr_2311 : Nat.Prime 2311 := by norm_num

theorem pr_2351 : Nat.Prime 2351 := by norm_num

theorem pr_2423 : Nat.Prime 2423 := by norm_num

theorem pr_2551 : Nat.Prime 2551 := by norm_num

theorem pr_2593 : Nat.Prime 2593 := by norm_num

theorem pr_2609 : Nat.Prime 2609 := by norm_num

theorem pr_2647 : Nat.Prime 2647 := by norm_num

theorem pr_2657 : Nat.Prime 2657 := by norm_num

theorem pr_2677 : Nat.Prime 2677 := by norm_num

theorem pr_2687 : Nat.Prime 2687 := by norm_num

theorem pr_2707 : Nat.Prime 2707 := by norm_num

theorem pr_2711 : Nat.Prime 2711 := by norm_num

theorem pr_2713 : Nat.Prime 2713 := by norm_num

theorem pr_2731 : Nat.Prime 2731 := by norm_num

theorem pr_2797 : Nat.Prime 2797 := by norm_num

theorem pr_2857 : Nat.Prime 2857 := by norm_num

theorem pr_2861 : Nat.Prime 2861 := by norm_num

theorem pr_2887 : Nat.Prime 2887 := by norm_num

theorem pr_2957 : Nat.Prime 2957 := by norm_num

theorem pr_2969 : Nat.Prime 2969 := by norm_num

theorem pr_2999 : Nat.Prime 2999 := by norm_num

theorem pr_3229 : Nat.Prime 3229 := by norm_num

theorem pr_3259 : Nat.Prime 3259 := by norm_num

theorem pr_3271 : Nat.Prime 3271 := by norm_num

theorem pr_3307 : Nat.Prime 3307 := by norm_num

theorem pr_3323 : Nat.Prime 3323 := by norm_num

theorem pr_3331 : Nat.Prime 3331 := by norm_num

theorem pr_3373 : Nat.Prime 3373 := by norm_num

theorem pr_3449 : Nat.Prime 3449 := by norm_num

theorem pr_3527 : Nat.Prime 3527 := by norm_num

theorem pr_3539 : Nat.Prime 3539 := by norm_num

theorem pr_3769 : Nat.Prime 3769 := by norm_num

theorem pr_3863 : Nat.Prime 3863 := by norm_num

theorem pr_3889 : Nat.Prime 3889 := by norm_num

theorem pr_3943 : Nat.Prime 3943 := by norm_num

theorem pr_4001 : Nat.Prime 4001 := by norm_num

theorem pr_4007 : Nat.Prime 4007 := by norm_num

theorem pr_4027 : Nat.Prime 4027 := by norm_num

theorem pr_4049 : Nat.Prime 4049 := by norm_num

theorem pr_4051 : Nat.Prime 4051 := by norm_num

theorem pr_4127 : Nat.Prime 4127 := by norm_num

theorem pr_4219 : Nat.Prime 4219 := by norm_num

theorem pr_4241 : Nat.Prime 4241 := by norm_num

theorem pr_4273 : Nat.Prime 4273 := by norm_num

theorem pr_4357 : Nat.Prime 4357 := by norm_num

theorem pr_4423 : Nat.Prime 4423 := by norm_num

theorem pr_4513 : Nat.Prime 4513 := by norm_num

theorem pr_4789 : Nat.Prime 4789 := by norm_num

theorem pr_4799 : Nat.Prime 4799 := by norm_num

theorem pr_5003 : Nat.Prime 5003 := by norm_num

theorem pr_5113 : Nat.Prime 5113 := by norm_num

theorem pr_5209 : Nat.Prime 5209 := by norm_num

theorem pr_5233 : Nat.Prime 5233 := by norm_num

theorem pr_5281 : Nat.Prime 5281 := by norm_num

theorem pr_5417 : Nat.Prime 5417 := by norm_num

theorem pr_5419 : Nat.Prime 5419 := by norm_num

theorem pr_5431 : Nat.Prime 5431 := by norm_num

theorem pr_5479 : Nat.Prime 5479 := by norm_num

theorem pr_5623 : Nat.Prime 5623 := by norm_num

theorem pr_5683 : Nat.Prime 5683 := by norm_num

theorem pr_5851 : Nat.Prime 5851 := by norm_num

theorem pr_5927 : Nat.Prime 5927 := by norm_num

theorem pr_6367 : Nat.Prime 6367 := by norm_num

theorem pr_6689 : Nat.Prime 6689 := by norm_num

theorem pr_6737 : Nat.Prime 6737 := by norm_num

theorem pr_6781 : Nat.Prime 6781 := by norm_num

theorem pr_6967 : Nat.Prime 6967 := by norm_num

theorem pr_7127 : Nat.Prime 7127 := by norm_num

theorem pr_7207 : Nat.Prime 7207 := by norm_num

theorem pr_7297 : Nat.Prime 7297 := by norm_num

theorem pr_7349 : Nat.Prime 7349 := by norm_num

theorem pr_7393 : Nat.Prime 7393 := by norm_num

theorem pr_7817 : Nat.Prime 7817 := by norm_num

theorem pr_8191 : Nat.Prime 8191 := by norm_num

theorem pr_8219 : Nat.Prime 8219 := by norm_num

theorem pr_8297 : Nat.Prime 8297 := by norm_num

theorem pr_8387 : Nat.Prime 8387 := by norm_num

theorem pr_8501 : Nat.Prime 8501 := by norm_num

theorem pr_8539 : Nat.Prime 8539 := by norm_num

theorem pr_8563 : Nat.Prime 8563 := by norm_num

theorem pr_8669 : Nat.Prime 8669 := by norm_num

theorem pr_8963 : Nat.Prime 8963 := by norm_num

theorem pr_8969 : Nat.Prime 8969 := by norm_num

theorem pr_9241 : Nat.Prime 9241 := by norm_num

theorem pr_9497 : Nat.Prime 9497 := by norm_num

theorem pr_9649 : Nat.Prime 9649 := by norm_num

theorem pr_9689 : Nat.Prime 9689 := by norm_num

theorem pr_9719 : Nat.Prime 9719 := by norm_num

theorem pr_9901 : Nat.Prime 9901 := by norm_num

theorem pr_10529 : Nat.Prime 10529 :=
  lucas_cert 10529 3 2 [2, 2, 2, 2, 2, 7, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10567 : Nat.Prime 10567 :=
  lucas_cert 10567 6 2 [2, 3, 3, 587]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_587])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10589 : Nat.Prime 10589 :=
  lucas_cert 10589 2 2 [2, 2, 2647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10613 : Nat.Prime 10613 :=
  lucas_cert 10613 2 2 [2, 2, 7, 379]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_379])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11177 : Nat.Prime 11177 :=
  lucas_cert 11177 3 2 [2, 2, 2, 11, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11489 : Nat.Prime 11489 :=
  lucas_cert 11489 3 2 [2, 2, 2, 2, 2, 359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11831 : Nat.Prime 11831 :=
  lucas_cert 11831 7 2 [2, 5, 7, 13, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_13, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12377 : Nat.Prime 12377 :=
  lucas_cert 12377 6 2 [2, 2, 2, 7, 13, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_13, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12781 : Nat.Prime 12781 :=
  lucas_cert 12781 2 2 [2, 2, 3, 3, 5, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13309 : Nat.Prime 13309 :=
  lucas_cert 13309 6 2 [2, 2, 3, 1109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13367 : Nat.Prime 13367 :=
  lucas_cert 13367 5 2 [2, 41, 163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13859 : Nat.Prime 13859 :=
  lucas_cert 13859 2 2 [2, 13, 13, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_13, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14323 : Nat.Prime 14323 :=
  lucas_cert 14323 5 2 [2, 3, 7, 11, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14437 : Nat.Prime 14437 :=
  lucas_cert 14437 5 2 [2, 2, 3, 3, 401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14557 : Nat.Prime 14557 :=
  lucas_cert 14557 2 2 [2, 2, 3, 1213]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1213])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14713 : Nat.Prime 14713 :=
  lucas_cert 14713 5 2 [2, 2, 2, 3, 613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15053 : Nat.Prime 15053 :=
  lucas_cert 15053 2 2 [2, 2, 53, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_53, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15131 : Nat.Prime 15131 :=
  lucas_cert 15131 2 2 [2, 5, 17, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15161 : Nat.Prime 15161 :=
  lucas_cert 15161 3 2 [2, 2, 2, 5, 379]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_379])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15271 : Nat.Prime 15271 :=
  lucas_cert 15271 11 2 [2, 3, 5, 509]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_509])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15733 : Nat.Prime 15733 :=
  lucas_cert 15733 6 2 [2, 2, 3, 3, 19, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_19, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15809 : Nat.Prime 15809 :=
  lucas_cert 15809 3 2 [2, 2, 2, 2, 2, 2, 13, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17093 : Nat.Prime 17093 :=
  lucas_cert 17093 2 2 [2, 2, 4273]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_4273])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17467 : Nat.Prime 17467 :=
  lucas_cert 17467 3 2 [2, 3, 41, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_41, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17657 : Nat.Prime 17657 :=
  lucas_cert 17657 3 2 [2, 2, 2, 2207]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2207])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18131 : Nat.Prime 18131 :=
  lucas_cert 18131 7 2 [2, 5, 7, 7, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_7, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18169 : Nat.Prime 18169 :=
  lucas_cert 18169 11 2 [2, 2, 2, 3, 757]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_757])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18199 : Nat.Prime 18199 :=
  lucas_cert 18199 11 2 [2, 3, 3, 3, 337]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_337])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19379 : Nat.Prime 19379 :=
  lucas_cert 19379 2 2 [2, 9689]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_9689])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19489 : Nat.Prime 19489 :=
  lucas_cert 19489 19 2 [2, 2, 2, 2, 2, 3, 7, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19843 : Nat.Prime 19843 :=
  lucas_cert 19843 19 2 [2, 3, 3307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20113 : Nat.Prime 20113 :=
  lucas_cert 20113 10 2 [2, 2, 2, 2, 3, 419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20857 : Nat.Prime 20857 :=
  lucas_cert 20857 10 2 [2, 2, 2, 3, 11, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20921 : Nat.Prime 20921 :=
  lucas_cert 20921 3 2 [2, 2, 2, 5, 523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22111 : Nat.Prime 22111 :=
  lucas_cert 22111 6 2 [2, 3, 5, 11, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_11, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23311 : Nat.Prime 23311 :=
  lucas_cert 23311 3 2 [2, 3, 3, 5, 7, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25523 : Nat.Prime 25523 :=
  lucas_cert 25523 2 2 [2, 7, 1823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_1823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26539 : Nat.Prime 26539 :=
  lucas_cert 26539 2 2 [2, 3, 4423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_4423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27409 : Nat.Prime 27409 :=
  lucas_cert 27409 13 2 [2, 2, 2, 2, 3, 571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27941 : Nat.Prime 27941 :=
  lucas_cert 27941 2 2 [2, 2, 5, 11, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_11, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29573 : Nat.Prime 29573 :=
  lucas_cert 29573 2 2 [2, 2, 7393]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7393])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31147 : Nat.Prime 31147 :=
  lucas_cert 31147 2 2 [2, 3, 29, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_29, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31231 : Nat.Prime 31231 :=
  lucas_cert 31231 6 2 [2, 3, 3, 5, 347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32057 : Nat.Prime 32057 :=
  lucas_cert 32057 3 2 [2, 2, 2, 4007]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_4007])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32563 : Nat.Prime 32563 :=
  lucas_cert 32563 2 2 [2, 3, 3, 3, 3, 3, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33791 : Nat.Prime 33791 :=
  lucas_cert 33791 7 2 [2, 5, 31, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_31, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34301 : Nat.Prime 34301 :=
  lucas_cert 34301 3 2 [2, 2, 5, 5, 7, 7, 7]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_7, pr_7, pr_7])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34351 : Nat.Prime 34351 :=
  lucas_cert 34351 3 2 [2, 3, 5, 5, 229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36263 : Nat.Prime 36263 :=
  lucas_cert 36263 5 2 [2, 18131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_18131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37273 : Nat.Prime 37273 :=
  lucas_cert 37273 5 2 [2, 2, 2, 3, 1553]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_1553])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37691 : Nat.Prime 37691 :=
  lucas_cert 37691 6 2 [2, 5, 3769]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_3769])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37967 : Nat.Prime 37967 :=
  lucas_cert 37967 5 2 [2, 41, 463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37993 : Nat.Prime 37993 :=
  lucas_cert 37993 10 2 [2, 2, 2, 3, 1583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_1583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39359 : Nat.Prime 39359 :=
  lucas_cert 39359 11 2 [2, 11, 1789]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_1789])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39443 : Nat.Prime 39443 :=
  lucas_cert 39443 2 2 [2, 13, 37, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_37, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40529 : Nat.Prime 40529 :=
  lucas_cert 40529 3 2 [2, 2, 2, 2, 17, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_17, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41051 : Nat.Prime 41051 :=
  lucas_cert 41051 2 2 [2, 5, 5, 821]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_821])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41131 : Nat.Prime 41131 :=
  lucas_cert 41131 10 2 [2, 3, 3, 5, 457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41843 : Nat.Prime 41843 :=
  lucas_cert 41843 2 2 [2, 20921]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_20921])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42923 : Nat.Prime 42923 :=
  lucas_cert 42923 2 2 [2, 11, 1951]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_1951])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43691 : Nat.Prime 43691 :=
  lucas_cert 43691 6 2 [2, 5, 17, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45667 : Nat.Prime 45667 :=
  lucas_cert 45667 2 2 [2, 3, 3, 43, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_43, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_46171 : Nat.Prime 46171 :=
  lucas_cert 46171 3 2 [2, 3, 3, 3, 3, 3, 5, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_5, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_47111 : Nat.Prime 47111 :=
  lucas_cert 47111 7 2 [2, 5, 7, 673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49297 : Nat.Prime 49297 :=
  lucas_cert 49297 5 2 [2, 2, 2, 2, 3, 13, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_13, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49547 : Nat.Prime 49547 :=
  lucas_cert 49547 2 2 [2, 7, 3539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_3539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50857 : Nat.Prime 50857 :=
  lucas_cert 50857 19 2 [2, 2, 2, 3, 13, 163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_13, pr_163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51151 : Nat.Prime 51151 :=
  lucas_cert 51151 3 2 [2, 3, 5, 5, 11, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_11, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52183 : Nat.Prime 52183 :=
  lucas_cert 52183 3 2 [2, 3, 3, 13, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52571 : Nat.Prime 52571 :=
  lucas_cert 52571 2 2 [2, 5, 7, 751]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_751])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52691 : Nat.Prime 52691 :=
  lucas_cert 52691 2 2 [2, 5, 11, 479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52999 : Nat.Prime 52999 :=
  lucas_cert 52999 3 2 [2, 3, 11, 11, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_11, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53549 : Nat.Prime 53549 :=
  lucas_cert 53549 2 2 [2, 2, 11, 1217]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_1217])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55057 : Nat.Prime 55057 :=
  lucas_cert 55057 10 2 [2, 2, 2, 2, 3, 31, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_31, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55633 : Nat.Prime 55633 :=
  lucas_cert 55633 5 2 [2, 2, 2, 2, 3, 19, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_19, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57131 : Nat.Prime 57131 :=
  lucas_cert 57131 2 2 [2, 5, 29, 197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_29, pr_197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58229 : Nat.Prime 58229 :=
  lucas_cert 58229 2 2 [2, 2, 14557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_14557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_60661 : Nat.Prime 60661 :=
  lucas_cert 60661 2 2 [2, 2, 3, 3, 5, 337]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_337])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_60889 : Nat.Prime 60889 :=
  lucas_cert 60889 21 2 [2, 2, 2, 3, 43, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_43, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61681 : Nat.Prime 61681 :=
  lucas_cert 61681 29 2 [2, 2, 2, 2, 3, 5, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62497 : Nat.Prime 62497 :=
  lucas_cert 62497 10 2 [2, 2, 2, 2, 2, 3, 3, 7, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62869 : Nat.Prime 62869 :=
  lucas_cert 62869 2 2 [2, 2, 3, 13, 13, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_13, pr_13, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65101 : Nat.Prime 65101 :=
  lucas_cert 65101 2 2 [2, 2, 3, 5, 5, 7, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_7, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_66457 : Nat.Prime 66457 :=
  lucas_cert 66457 5 3 [2, 2, 2, 3, 3, 13, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_13, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67409 : Nat.Prime 67409 :=
  lucas_cert 67409 3 3 [2, 2, 2, 2, 11, 383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71119 : Nat.Prime 71119 :=
  lucas_cert 71119 3 3 [2, 3, 3, 3, 3, 439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71761 : Nat.Prime 71761 :=
  lucas_cert 71761 44 3 [2, 2, 2, 2, 3, 5, 13, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_13, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_72271 : Nat.Prime 72271 :=
  lucas_cert 72271 3 3 [2, 3, 3, 5, 11, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_11, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78233 : Nat.Prime 78233 :=
  lucas_cert 78233 3 3 [2, 2, 2, 7, 11, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_11, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79087 : Nat.Prime 79087 :=
  lucas_cert 79087 3 3 [2, 3, 7, 7, 269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79903 : Nat.Prime 79903 :=
  lucas_cert 79903 3 3 [2, 3, 3, 23, 193]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_23, pr_193])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_80021 : Nat.Prime 80021 :=
  lucas_cert 80021 2 3 [2, 2, 5, 4001]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_4001])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_82699 : Nat.Prime 82699 :=
  lucas_cert 82699 3 3 [2, 3, 7, 11, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_85091 : Nat.Prime 85091 :=
  lucas_cert 85091 6 3 [2, 5, 67, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_67, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86171 : Nat.Prime 86171 :=
  lucas_cert 86171 7 3 [2, 5, 7, 1231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_1231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86573 : Nat.Prime 86573 :=
  lucas_cert 86573 2 3 [2, 2, 23, 941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_87211 : Nat.Prime 87211 :=
  lucas_cert 87211 13 3 [2, 3, 3, 3, 5, 17, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_17, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_89897 : Nat.Prime 89897 :=
  lucas_cert 89897 3 3 [2, 2, 2, 17, 661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_91291 : Nat.Prime 91291 :=
  lucas_cert 91291 2 3 [2, 3, 5, 17, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_92737 : Nat.Prime 92737 :=
  lucas_cert 92737 5 3 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_94649 : Nat.Prime 94649 :=
  lucas_cert 94649 3 3 [2, 2, 2, 11831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_100801 : Nat.Prime 100801 :=
  lucas_cert 100801 11 3 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_7])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_102241 : Nat.Prime 102241 :=
  lucas_cert 102241 11 3 [2, 2, 2, 2, 2, 3, 3, 5, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_105359 : Nat.Prime 105359 :=
  lucas_cert 105359 7 3 [2, 11, 4789]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_4789])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_105943 : Nat.Prime 105943 :=
  lucas_cert 105943 3 3 [2, 3, 17657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_107251 : Nat.Prime 107251 :=
  lucas_cert 107251 3 3 [2, 3, 5, 5, 5, 11, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_5, pr_11, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_108943 : Nat.Prime 108943 :=
  lucas_cert 108943 3 3 [2, 3, 67, 271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_67, pr_271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_115201 : Nat.Prime 115201 :=
  lucas_cert 115201 23 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_116131 : Nat.Prime 116131 :=
  lucas_cert 116131 2 3 [2, 3, 5, 7, 7, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_7, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_119611 : Nat.Prime 119611 :=
  lucas_cert 119611 2 3 [2, 3, 3, 3, 5, 443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_119827 : Nat.Prime 119827 :=
  lucas_cert 119827 3 3 [2, 3, 3, 3, 7, 317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_121369 : Nat.Prime 121369 :=
  lucas_cert 121369 7 3 [2, 2, 2, 3, 13, 389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_13, pr_389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_122503 : Nat.Prime 122503 :=
  lucas_cert 122503 5 3 [2, 3, 17, 1201]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_1201])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_122921 : Nat.Prime 122921 :=
  lucas_cert 122921 3 3 [2, 2, 2, 5, 7, 439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_7, pr_439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_131071 : Nat.Prime 131071 :=
  lucas_cert 131071 3 3 [2, 3, 5, 17, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_131497 : Nat.Prime 131497 :=
  lucas_cert 131497 5 3 [2, 2, 2, 3, 5479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_135433 : Nat.Prime 135433 :=
  lucas_cert 135433 5 3 [2, 2, 2, 3, 3, 3, 3, 11, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_11, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_136417 : Nat.Prime 136417 :=
  lucas_cert 136417 5 3 [2, 2, 2, 2, 2, 3, 7, 7, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_139033 : Nat.Prime 139033 :=
  lucas_cert 139033 5 3 [2, 2, 2, 3, 3, 1931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_1931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_139483 : Nat.Prime 139483 :=
  lucas_cert 139483 5 3 [2, 3, 3, 3, 3, 3, 7, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_7, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_140761 : Nat.Prime 140761 :=
  lucas_cert 140761 7 3 [2, 2, 2, 3, 3, 5, 17, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_17, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_155377 : Nat.Prime 155377 :=
  lucas_cert 155377 5 3 [2, 2, 2, 2, 3, 3, 13, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_13, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_158747 : Nat.Prime 158747 :=
  lucas_cert 158747 5 3 [2, 7, 17, 23, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_17, pr_23, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_159721 : Nat.Prime 159721 :=
  lucas_cert 159721 17 3 [2, 2, 2, 3, 5, 11, 11, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_11, pr_11, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_161159 : Nat.Prime 161159 :=
  lucas_cert 161159 11 3 [2, 19, 4241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_4241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_170047 : Nat.Prime 170047 :=
  lucas_cert 170047 5 3 [2, 3, 3, 3, 47, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_47, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_174281 : Nat.Prime 174281 :=
  lucas_cert 174281 3 3 [2, 2, 2, 5, 4357]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_4357])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_174763 : Nat.Prime 174763 :=
  lucas_cert 174763 17 3 [2, 3, 3, 7, 19, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_19, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_178481 : Nat.Prime 178481 :=
  lucas_cert 178481 3 3 [2, 2, 2, 2, 5, 23, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_23, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_203429 : Nat.Prime 203429 :=
  lucas_cert 203429 2 3 [2, 2, 50857]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_50857])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_207481 : Nat.Prime 207481 :=
  lucas_cert 207481 31 3 [2, 2, 2, 3, 5, 7, 13, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_13, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_210719 : Nat.Prime 210719 :=
  lucas_cert 210719 11 3 [2, 105359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_105359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_218083 : Nat.Prime 218083 :=
  lucas_cert 218083 2 3 [2, 3, 19, 1913]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_1913])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_226433 : Nat.Prime 226433 :=
  lucas_cert 226433 3 3 [2, 2, 2, 2, 2, 2, 2, 29, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_29, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_228479 : Nat.Prime 228479 :=
  lucas_cert 228479 11 3 [2, 71, 1609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_71, pr_1609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_235099 : Nat.Prime 235099 :=
  lucas_cert 235099 2 3 [2, 3, 3, 37, 353]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_37, pr_353])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_236659 : Nat.Prime 236659 :=
  lucas_cert 236659 10 3 [2, 3, 39443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_39443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_262657 : Nat.Prime 262657 :=
  lucas_cert 262657 5 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_263071 : Nat.Prime 263071 :=
  lucas_cert 263071 3 3 [2, 3, 3, 5, 37, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_37, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_265381 : Nat.Prime 265381 :=
  lucas_cert 265381 14 3 [2, 2, 3, 5, 4423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_4423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_270071 : Nat.Prime 270071 :=
  lucas_cert 270071 7 3 [2, 5, 113, 239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_113, pr_239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_270973 : Nat.Prime 270973 :=
  lucas_cert 270973 2 3 [2, 2, 3, 3, 3, 13, 193]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_13, pr_193])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_287279 : Nat.Prime 287279 :=
  lucas_cert 287279 11 3 [2, 239, 601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_239, pr_601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_292231 : Nat.Prime 292231 :=
  lucas_cert 292231 11 3 [2, 3, 3, 5, 17, 191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_17, pr_191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_372653 : Nat.Prime 372653 :=
  lucas_cert 372653 2 3 [2, 2, 7, 13309]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_13309])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_376153 : Nat.Prime 376153 :=
  lucas_cert 376153 5 3 [2, 2, 2, 3, 7, 2239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_2239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_376889 : Nat.Prime 376889 :=
  lucas_cert 376889 3 3 [2, 2, 2, 47111]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_47111])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_382021 : Nat.Prime 382021 :=
  lucas_cert 382021 6 3 [2, 2, 3, 5, 6367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_6367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_403241 : Nat.Prime 403241 :=
  lucas_cert 403241 7 3 [2, 2, 2, 5, 17, 593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_17, pr_593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_406859 : Nat.Prime 406859 :=
  lucas_cert 406859 2 3 [2, 203429]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_203429])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_409891 : Nat.Prime 409891 :=
  lucas_cert 409891 14 3 [2, 3, 5, 13, 1051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_13, pr_1051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_412213 : Nat.Prime 412213 :=
  lucas_cert 412213 5 3 [2, 2, 3, 34351]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_34351])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_433627 : Nat.Prime 433627 :=
  lucas_cert 433627 2 3 [2, 3, 72271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_72271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_465833 : Nat.Prime 465833 :=
  lucas_cert 465833 3 3 [2, 2, 2, 58229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_58229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_480533 : Nat.Prime 480533 :=
  lucas_cert 480533 2 3 [2, 2, 13, 9241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_9241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_482539 : Nat.Prime 482539 :=
  lucas_cert 482539 2 3 [2, 3, 7, 11489]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11489])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_521009 : Nat.Prime 521009 :=
  lucas_cert 521009 3 3 [2, 2, 2, 2, 32563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_32563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_524287 : Nat.Prime 524287 :=
  lucas_cert 524287 3 3 [2, 3, 3, 3, 7, 19, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_19, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_547747 : Nat.Prime 547747 :=
  lucas_cert 547747 2 3 [2, 3, 91291]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_91291])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_562301 : Nat.Prime 562301 :=
  lucas_cert 562301 2 3 [2, 2, 5, 5, 5623]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_5623])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_567067 : Nat.Prime 567067 :=
  lucas_cert 567067 2 3 [2, 3, 29, 3259]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_29, pr_3259])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_569479 : Nat.Prime 569479 :=
  lucas_cert 569479 3 3 [2, 3, 7, 7, 13, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_13, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_586367 : Nat.Prime 586367 :=
  lucas_cert 586367 5 3 [2, 11, 11, 2423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_11, pr_2423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_587897 : Nat.Prime 587897 :=
  lucas_cert 587897 3 3 [2, 2, 2, 43, 1709]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_43, pr_1709])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_599479 : Nat.Prime 599479 :=
  lucas_cert 599479 6 3 [2, 3, 11, 31, 293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_31, pr_293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_602999 : Nat.Prime 602999 :=
  lucas_cert 602999 11 3 [2, 11, 27409]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_27409])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_613813 : Nat.Prime 613813 :=
  lucas_cert 613813 2 3 [2, 2, 3, 51151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_51151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_617401 : Nat.Prime 617401 :=
  lucas_cert 617401 13 3 [2, 2, 2, 3, 3, 5, 5, 7, 7, 7]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_7, pr_7, pr_7])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_623531 : Nat.Prime 623531 :=
  lucas_cert 623531 2 3 [2, 5, 23, 2711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_23, pr_2711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_647011 : Nat.Prime 647011 :=
  lucas_cert 647011 7 3 [2, 3, 3, 5, 7, 13, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_13, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_649657 : Nat.Prime 649657 :=
  lucas_cert 649657 5 3 [2, 2, 2, 3, 3, 7, 1289]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_1289])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_654931 : Nat.Prime 654931 :=
  lucas_cert 654931 7 3 [2, 3, 3, 5, 19, 383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_19, pr_383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_699053 : Nat.Prime 699053 :=
  lucas_cert 699053 2 3 [2, 2, 174763]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_174763])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_702773 : Nat.Prime 702773 :=
  lucas_cert 702773 2 3 [2, 2, 7, 19, 1321]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_19, pr_1321])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_707983 : Nat.Prime 707983 :=
  lucas_cert 707983 3 3 [2, 3, 11, 17, 631]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_17, pr_631])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_740359 : Nat.Prime 740359 :=
  lucas_cert 740359 3 3 [2, 3, 3, 41131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_41131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_747529 : Nat.Prime 747529 :=
  lucas_cert 747529 14 3 [2, 2, 2, 3, 31147]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_31147])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_806483 : Nat.Prime 806483 :=
  lucas_cert 806483 2 3 [2, 403241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_403241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_859259 : Nat.Prime 859259 :=
  lucas_cert 859259 2 3 [2, 31, 13859]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_31, pr_13859])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_887191 : Nat.Prime 887191 :=
  lucas_cert 887191 3 3 [2, 3, 5, 29573]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_29573])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_940019 : Nat.Prime 940019 :=
  lucas_cert 940019 2 3 [2, 89, 5281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_89, pr_5281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_948749 : Nat.Prime 948749 :=
  lucas_cert 948749 2 3 [2, 2, 113, 2099]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_113, pr_2099])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_987143 : Nat.Prime 987143 :=
  lucas_cert 987143 5 3 [2, 13, 37967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_37967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1058389 : Nat.Prime 1058389 :=
  lucas_cert 1058389 2 3 [2, 2, 3, 89, 991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_89, pr_991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1072919 : Nat.Prime 1072919 :=
  lucas_cert 1072919 7 3 [2, 7, 11, 6967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_6967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1095821 : Nat.Prime 1095821 :=
  lucas_cert 1095821 3 3 [2, 2, 5, 11, 17, 293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_11, pr_17, pr_293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1124603 : Nat.Prime 1124603 :=
  lucas_cert 1124603 2 3 [2, 562301]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_562301])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1148177 : Nat.Prime 1148177 :=
  lucas_cert 1148177 3 3 [2, 2, 2, 2, 71761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_71761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1197187 : Nat.Prime 1197187 :=
  lucas_cert 1197187 2 3 [2, 3, 61, 3271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_61, pr_3271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1203457 : Nat.Prime 1203457 :=
  lucas_cert 1203457 10 3 [2, 2, 2, 2, 2, 2, 2, 2, 3, 1567]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_1567])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1247063 : Nat.Prime 1247063 :=
  lucas_cert 1247063 5 3 [2, 623531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_623531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1287691 : Nat.Prime 1287691 :=
  lucas_cert 1287691 14 3 [2, 3, 5, 42923]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_42923])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1303439 : Nat.Prime 1303439 :=
  lucas_cert 1303439 7 3 [2, 19, 34301]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_34301])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1310329 : Nat.Prime 1310329 :=
  lucas_cert 1310329 7 3 [2, 2, 2, 3, 3, 18199]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_18199])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1346341 : Nat.Prime 1346341 :=
  lucas_cert 1346341 2 3 [2, 2, 3, 5, 19, 1181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_19, pr_1181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1446251 : Nat.Prime 1446251 :=
  lucas_cert 1446251 6 3 [2, 5, 5, 5, 5, 13, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_5, pr_13, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1560007 : Nat.Prime 1560007 :=
  lucas_cert 1560007 6 3 [2, 3, 3, 3, 7, 4127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_4127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1681973 : Nat.Prime 1681973 :=
  lucas_cert 1681973 2 3 [2, 2, 59, 7127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_59, pr_7127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1703683 : Nat.Prime 1703683 :=
  lucas_cert 1703683 3 3 [2, 3, 3, 94649]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_94649])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1806113 : Nat.Prime 1806113 :=
  lucas_cert 1806113 3 3 [2, 2, 2, 2, 2, 7, 11, 733]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_11, pr_733])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1895627 : Nat.Prime 1895627 :=
  lucas_cert 1895627 2 3 [2, 281, 3373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_281, pr_3373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1960397 : Nat.Prime 1960397 :=
  lucas_cert 1960397 2 3 [2, 2, 257, 1907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_257, pr_1907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2012741 : Nat.Prime 2012741 :=
  lucas_cert 2012741 7 3 [2, 2, 5, 157, 641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_157, pr_641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2061247 : Nat.Prime 2061247 :=
  lucas_cert 2061247 6 3 [2, 3, 11, 31231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_31231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2099863 : Nat.Prime 2099863 :=
  lucas_cert 2099863 3 3 [2, 3, 3, 43, 2713]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_43, pr_2713])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2298041 : Nat.Prime 2298041 :=
  lucas_cert 2298041 13 3 [2, 2, 2, 5, 73, 787]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_73, pr_787])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2796203 : Nat.Prime 2796203 :=
  lucas_cert 2796203 5 3 [2, 23, 89, 683]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_89, pr_683])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2872003 : Nat.Prime 2872003 :=
  lucas_cert 2872003 2 3 [2, 3, 7, 19, 59, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_19, pr_59, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2940521 : Nat.Prime 2940521 :=
  lucas_cert 2940521 3 3 [2, 2, 2, 5, 11, 41, 163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_11, pr_41, pr_163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2961437 : Nat.Prime 2961437 :=
  lucas_cert 2961437 2 3 [2, 2, 740359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_740359])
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

theorem pr_3231103 : Nat.Prime 3231103 :=
  lucas_cert 3231103 3 3 [2, 3, 7, 19, 4049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_19, pr_4049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3405637 : Nat.Prime 3405637 :=
  lucas_cert 3405637 2 3 [2, 2, 3, 3, 13, 19, 383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_13, pr_19, pr_383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3612227 : Nat.Prime 3612227 :=
  lucas_cert 3612227 2 3 [2, 1806113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_1806113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3841009 : Nat.Prime 3841009 :=
  lucas_cert 3841009 22 3 [2, 2, 2, 2, 3, 80021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_80021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4468609 : Nat.Prime 4468609 :=
  lucas_cert 4468609 7 3 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 431]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_431])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4478777 : Nat.Prime 4478777 :=
  lucas_cert 4478777 3 3 [2, 2, 2, 37, 15131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_37, pr_15131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5085263 : Nat.Prime 5085263 :=
  lucas_cert 5085263 5 3 [2, 7, 13, 27941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13, pr_27941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5323147 : Nat.Prime 5323147 :=
  lucas_cert 5323147 2 3 [2, 3, 887191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_887191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5355919 : Nat.Prime 5355919 :=
  lucas_cert 5355919 3 3 [2, 3, 3, 17, 23, 761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_17, pr_23, pr_761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5623567 : Nat.Prime 5623567 :=
  lucas_cert 5623567 3 3 [2, 3, 13, 17, 4241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_17, pr_4241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5749957 : Nat.Prime 5749957 :=
  lucas_cert 5749957 2 3 [2, 2, 3, 3, 159721]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_159721])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5921561 : Nat.Prime 5921561 :=
  lucas_cert 5921561 3 3 [2, 2, 2, 5, 317, 467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_317, pr_467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6324667 : Nat.Prime 6324667 :=
  lucas_cert 6324667 12 3 [2, 3, 67, 15733]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_67, pr_15733])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7327657 : Nat.Prime 7327657 :=
  lucas_cert 7327657 19 3 [2, 2, 2, 3, 3, 7, 7, 31, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_7, pr_31, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7370903 : Nat.Prime 7370903 :=
  lucas_cert 7370903 7 3 [2, 7, 11, 23, 2081]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_23, pr_2081])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7623851 : Nat.Prime 7623851 :=
  lucas_cert 7623851 6 3 [2, 5, 5, 13, 37, 317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_13, pr_37, pr_317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7887149 : Nat.Prime 7887149 :=
  lucas_cert 7887149 2 3 [2, 2, 337, 5851]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_337, pr_5851])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8244989 : Nat.Prime 8244989 :=
  lucas_cert 8244989 2 3 [2, 2, 2061247]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2061247])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8583937 : Nat.Prime 8583937 :=
  lucas_cert 8583937 7 3 [2, 2, 2, 2, 2, 2, 2, 2, 3, 11177]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_11177])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8620289 : Nat.Prime 8620289 :=
  lucas_cert 8620289 3 3 [2, 2, 2, 2, 2, 2, 2, 2, 151, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_151, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8847733 : Nat.Prime 8847733 :=
  lucas_cert 8847733 5 3 [2, 2, 3, 23, 32057]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_23, pr_32057])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9071791 : Nat.Prime 9071791 :=
  lucas_cert 9071791 7 3 [2, 3, 5, 7, 13, 3323]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_13, pr_3323])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9084611 : Nat.Prime 9084611 :=
  lucas_cert 9084611 6 3 [2, 5, 37, 43, 571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_37, pr_43, pr_571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10049443 : Nat.Prime 10049443 :=
  lucas_cert 10049443 3 3 [2, 3, 13, 19, 6781]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_19, pr_6781])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10427513 : Nat.Prime 10427513 :=
  lucas_cert 10427513 3 3 [2, 2, 2, 1303439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_1303439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10567201 : Nat.Prime 10567201 :=
  lucas_cert 10567201 11 3 [2, 2, 2, 2, 2, 3, 5, 5, 7, 17, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_7, pr_17, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10991797 : Nat.Prime 10991797 :=
  lucas_cert 10991797 2 3 [2, 2, 3, 47, 19489]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_47, pr_19489])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11331659 : Nat.Prime 11331659 :=
  lucas_cert 11331659 2 3 [2, 13, 59, 83, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_59, pr_83, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11762383 : Nat.Prime 11762383 :=
  lucas_cert 11762383 3 3 [2, 3, 1960397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1960397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11807701 : Nat.Prime 11807701 :=
  lucas_cert 11807701 2 3 [2, 2, 3, 5, 5, 39359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_39359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13264529 : Nat.Prime 13264529 :=
  lucas_cert 13264529 3 3 [2, 2, 2, 2, 31, 47, 569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_31, pr_47, pr_569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13664473 : Nat.Prime 13664473 :=
  lucas_cert 13664473 5 3 [2, 2, 2, 3, 79, 7207]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_79, pr_7207])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15285323 : Nat.Prime 15285323 :=
  lucas_cert 15285323 2 3 [2, 13, 587897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_587897])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16233337 : Nat.Prime 16233337 :=
  lucas_cert 16233337 5 3 [2, 2, 2, 3, 3, 7, 31, 1039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_31, pr_1039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18837001 : Nat.Prime 18837001 :=
  lucas_cert 18837001 19 4 [2, 2, 2, 3, 3, 5, 5, 5, 7, 13, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_5, pr_7, pr_13, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19604999 : Nat.Prime 19604999 :=
  lucas_cert 19604999 13 4 [2, 7, 7, 19, 10529]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_19, pr_10529])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19628971 : Nat.Prime 19628971 :=
  lucas_cert 19628971 2 4 [2, 3, 5, 73, 8963]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_73, pr_8963])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20182387 : Nat.Prime 20182387 :=
  lucas_cert 20182387 2 4 [2, 3, 7, 480533]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_480533])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21292589 : Nat.Prime 21292589 :=
  lucas_cert 21292589 2 4 [2, 2, 5323147]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5323147])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22184593 : Nat.Prime 22184593 :=
  lucas_cert 22184593 5 4 [2, 2, 2, 2, 3, 17, 31, 877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_17, pr_31, pr_877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22366891 : Nat.Prime 22366891 :=
  lucas_cert 22366891 3 4 [2, 3, 3, 5, 7, 13, 2731]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_13, pr_2731])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25781083 : Nat.Prime 25781083 :=
  lucas_cert 25781083 5 4 [2, 3, 37, 116131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_37, pr_116131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26899927 : Nat.Prime 26899927 :=
  lucas_cert 26899927 3 4 [2, 3, 23, 397, 491]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_397, pr_491])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27016201 : Nat.Prime 27016201 :=
  lucas_cert 27016201 17 4 [2, 2, 2, 3, 3, 3, 5, 5, 5003]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_5, pr_5003])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27064603 : Nat.Prime 27064603 :=
  lucas_cert 27064603 2 4 [2, 3, 3, 61, 157, 157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_61, pr_157, pr_157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28136651 : Nat.Prime 28136651 :=
  lucas_cert 28136651 6 4 [2, 5, 5, 37, 67, 227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_37, pr_67, pr_227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30126827 : Nat.Prime 30126827 :=
  lucas_cert 30126827 5 4 [2, 23, 654931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_654931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35178371 : Nat.Prime 35178371 :=
  lucas_cert 35178371 2 4 [2, 5, 71, 49547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_71, pr_49547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38381927 : Nat.Prime 38381927 :=
  lucas_cert 38381927 5 4 [2, 11, 11, 199, 797]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_11, pr_199, pr_797])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48544121 : Nat.Prime 48544121 :=
  lucas_cert 48544121 3 4 [2, 2, 2, 5, 71, 17093]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_71, pr_17093])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49203307 : Nat.Prime 49203307 :=
  lucas_cert 49203307 2 4 [2, 3, 3, 103, 26539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_103, pr_26539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_56409643 : Nat.Prime 56409643 :=
  lucas_cert 56409643 3 4 [2, 3, 3, 3, 71, 14713]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_71, pr_14713])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57391363 : Nat.Prime 57391363 :=
  lucas_cert 57391363 5 4 [2, 3, 3, 3, 7, 19, 61, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_19, pr_61, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68928073 : Nat.Prime 68928073 :=
  lucas_cert 68928073 5 4 [2, 2, 2, 3, 2872003]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_2872003])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_75769717 : Nat.Prime 75769717 :=
  lucas_cert 75769717 2 4 [2, 2, 3, 11, 11, 52183]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_11, pr_52183])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_89683171 : Nat.Prime 89683171 :=
  lucas_cert 89683171 2 4 [2, 3, 5, 79, 79, 479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_79, pr_79, pr_479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_97609007 : Nat.Prime 97609007 :=
  lucas_cert 97609007 5 4 [2, 11, 11, 149, 2707]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_11, pr_149, pr_2707])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_97685839 : Nat.Prime 97685839 :=
  lucas_cert 97685839 6 4 [2, 3, 3, 3, 3, 602999]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_602999])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_102794431 : Nat.Prime 102794431 :=
  lucas_cert 102794431 12 4 [2, 3, 5, 887, 3863]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_887, pr_3863])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_105465631 : Nat.Prime 105465631 :=
  lucas_cert 105465631 3 4 [2, 3, 5, 263, 13367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_263, pr_13367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_109152443 : Nat.Prime 109152443 :=
  lucas_cert 109152443 2 4 [2, 7, 37, 210719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_37, pr_210719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_118263623 : Nat.Prime 118263623 :=
  lucas_cert 118263623 5 4 [2, 1459, 40529]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_1459, pr_40529])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_121793911 : Nat.Prime 121793911 :=
  lucas_cert 121793911 15 4 [2, 3, 5, 7, 7, 29, 2857]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_7, pr_29, pr_2857])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_139577167 : Nat.Prime 139577167 :=
  lucas_cert 139577167 3 4 [2, 3, 3, 1151, 6737]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1151, pr_6737])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_164511353 : Nat.Prime 164511353 :=
  lucas_cert 164511353 3 4 [2, 2, 2, 41, 59, 8501]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_41, pr_59, pr_8501])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_166696247 : Nat.Prime 166696247 :=
  lucas_cert 166696247 5 4 [2, 97, 859259]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_97, pr_859259])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_193707721 : Nat.Prime 193707721 :=
  lucas_cert 193707721 59 4 [2, 2, 2, 3, 3, 3, 5, 67, 2677]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_67, pr_2677])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_202029703 : Nat.Prime 202029703 :=
  lucas_cert 202029703 3 4 [2, 3, 7, 79, 60889]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_79, pr_60889])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_209396989 : Nat.Prime 209396989 :=
  lucas_cert 209396989 2 4 [2, 2, 3, 3, 3, 3, 3, 367, 587]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_367, pr_587])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_212519777 : Nat.Prime 212519777 :=
  lucas_cert 212519777 3 4 [2, 2, 2, 2, 2, 7, 948749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_948749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_212885833 : Nat.Prime 212885833 :=
  lucas_cert 212885833 11 4 [2, 2, 2, 3, 17, 71, 7349]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_17, pr_71, pr_7349])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_272010961 : Nat.Prime 272010961 :=
  lucas_cert 272010961 11 4 [2, 2, 2, 2, 3, 3, 3, 3, 5, 13, 3229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_13, pr_3229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_302284583 : Nat.Prime 302284583 :=
  lucas_cert 302284583 5 4 [2, 17, 43, 199, 1039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_43, pr_199, pr_1039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_307055417 : Nat.Prime 307055417 :=
  lucas_cert 307055417 3 4 [2, 2, 2, 38381927]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_38381927])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_344913929 : Nat.Prime 344913929 :=
  lucas_cert 344913929 3 4 [2, 2, 2, 157, 311, 883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_157, pr_311, pr_883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_355011619 : Nat.Prime 355011619 :=
  lucas_cert 355011619 7 4 [2, 3, 13, 19, 421, 569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_19, pr_421, pr_569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_378440669 : Nat.Prime 378440669 :=
  lucas_cert 378440669 2 4 [2, 2, 2609, 36263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2609, pr_36263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_388667231 : Nat.Prime 388667231 :=
  lucas_cert 388667231 14 4 [2, 5, 7, 19, 292231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_19, pr_292231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_408485041 : Nat.Prime 408485041 :=
  lucas_cert 408485041 14 4 [2, 2, 2, 2, 3, 5, 643, 2647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_643, pr_2647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_440391379 : Nat.Prime 440391379 :=
  lucas_cert 440391379 2 4 [2, 3, 7, 199, 52691]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_199, pr_52691])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_489245819 : Nat.Prime 489245819 :=
  lucas_cert 489245819 2 4 [2, 59, 101, 41051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_59, pr_101, pr_41051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_596834617 : Nat.Prime 596834617 :=
  lucas_cert 596834617 5 4 [2, 2, 2, 3, 7, 29, 122503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_29, pr_122503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_616318177 : Nat.Prime 616318177 :=
  lucas_cert 616318177 5 4 [2, 2, 2, 2, 2, 3, 37, 167, 1039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_37, pr_167, pr_1039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_634569679 : Nat.Prime 634569679 :=
  lucas_cert 634569679 3 4 [2, 3, 3, 23, 179, 8563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_23, pr_179, pr_8563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_715827883 : Nat.Prime 715827883 :=
  lucas_cert 715827883 5 4 [2, 3, 7, 11, 31, 151, 331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_31, pr_151, pr_331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_731516431 : Nat.Prime 731516431 :=
  lucas_cert 731516431 3 4 [2, 3, 5, 43, 567067]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_43, pr_567067])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_751258279 : Nat.Prime 751258279 :=
  lucas_cert 751258279 7 4 [2, 3, 3, 31, 1346341]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_31, pr_1346341])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_952315817 : Nat.Prime 952315817 :=
  lucas_cert 952315817 3 4 [2, 2, 2, 503, 236659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_503, pr_236659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1048415623 : Nat.Prime 1048415623 :=
  lucas_cert 1048415623 13 4 [2, 3, 647, 270071]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_647, pr_270071])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1291196497 : Nat.Prime 1291196497 :=
  lucas_cert 1291196497 5 4 [2, 2, 2, 2, 3, 26899927]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_26899927])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1315914679 : Nat.Prime 1315914679 :=
  lucas_cert 1315914679 3 4 [2, 3, 3, 13, 5623567]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_5623567])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1325514287 : Nat.Prime 1325514287 :=
  lucas_cert 1325514287 5 4 [2, 139, 839, 5683]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_139, pr_839, pr_5683])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1348206751 : Nat.Prime 1348206751 :=
  lucas_cert 1348206751 3 4 [2, 3, 3, 5, 5, 5, 11, 19, 47, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_5, pr_11, pr_19, pr_47, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1438370047 : Nat.Prime 1438370047 :=
  lucas_cert 1438370047 3 4 [2, 3, 3, 47, 233, 7297]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_47, pr_233, pr_7297])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1455623821 : Nat.Prime 1455623821 :=
  lucas_cert 1455623821 10 4 [2, 2, 3, 3, 5, 7, 19, 41, 1483]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_7, pr_19, pr_41, pr_1483])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1528134203 : Nat.Prime 1528134203 :=
  lucas_cert 1528134203 2 4 [2, 7, 109152443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_109152443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1591755239 : Nat.Prime 1591755239 :=
  lucas_cert 1591755239 7 4 [2, 2999, 265381]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2999, pr_265381])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1621324657 : Nat.Prime 1621324657 :=
  lucas_cert 1621324657 5 4 [2, 2, 2, 2, 3, 3, 7, 83, 19379]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_83, pr_19379])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1813707499 : Nat.Prime 1813707499 :=
  lucas_cert 1813707499 3 4 [2, 3, 302284583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_302284583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2012542589 : Nat.Prime 2012542589 :=
  lucas_cert 2012542589 2 4 [2, 2, 7, 43, 563, 2969]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_43, pr_563, pr_2969])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2147483647 : Nat.Prime 2147483647 :=
  lucas_cert 2147483647 7 4 [2, 3, 3, 7, 11, 31, 151, 331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_11, pr_31, pr_151, pr_331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2385608807 : Nat.Prime 2385608807 :=
  lucas_cert 2385608807 5 4 [2, 7, 7, 23, 1058389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_23, pr_1058389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2391314881 : Nat.Prime 2391314881 :=
  lucas_cert 2391314881 13 4 [2, 2, 2, 2, 2, 2, 3, 5, 47, 52999]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_47, pr_52999])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2534364967 : Nat.Prime 2534364967 :=
  lucas_cert 2534364967 3 4 [2, 3, 7, 7, 8620289]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_8620289])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2701620101 : Nat.Prime 2701620101 :=
  lucas_cert 2701620101 7 4 [2, 2, 5, 5, 27016201]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_27016201])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2834022601 : Nat.Prime 2834022601 :=
  lucas_cert 2834022601 17 4 [2, 2, 2, 3, 3, 3, 5, 5, 269, 1951]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_5, pr_269, pr_1951])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2898300473 : Nat.Prime 2898300473 :=
  lucas_cert 2898300473 3 4 [2, 2, 2, 23, 67, 235099]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_67, pr_235099])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3692022713 : Nat.Prime 3692022713 :=
  lucas_cert 3692022713 6 4 [2, 2, 2, 7, 29, 109, 20857]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_29, pr_109, pr_20857])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4424004719 : Nat.Prime 4424004719 :=
  lucas_cert 4424004719 7 5 [2, 7, 157, 2012741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_157, pr_2012741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4606733759 : Nat.Prime 4606733759 :=
  lucas_cert 4606733759 11 5 [2, 11, 209396989]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_209396989])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4714696801 : Nat.Prime 4714696801 :=
  lucas_cert 4714696801 35 5 [2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 11, 19843]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_5, pr_11, pr_19843])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4756416719 : Nat.Prime 4756416719 :=
  lucas_cert 4756416719 13 5 [2, 19, 1471, 85091]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_1471, pr_85091])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5117561597 : Nat.Prime 5117561597 :=
  lucas_cert 5117561597 2 5 [2, 2, 7, 2311, 79087]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_2311, pr_79087])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5773096597 : Nat.Prime 5773096597 :=
  lucas_cert 5773096597 2 5 [2, 2, 3, 997, 482539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_997, pr_482539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7254829997 : Nat.Prime 7254829997 :=
  lucas_cert 7254829997 2 5 [2, 2, 1813707499]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1813707499])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8415376231 : Nat.Prime 8415376231 :=
  lucas_cert 8415376231 13 5 [2, 3, 5, 457, 613813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_457, pr_613813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8831418697 : Nat.Prime 8831418697 :=
  lucas_cert 8831418697 15 5 [2, 2, 2, 3, 3, 41, 2991673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_41, pr_2991673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9213467519 : Nat.Prime 9213467519 :=
  lucas_cert 9213467519 7 5 [2, 4606733759]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_4606733759])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13455809771 : Nat.Prime 13455809771 :=
  lucas_cert 13455809771 6 5 [2, 5, 13, 83, 1247063]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_83, pr_1247063])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16397149913 : Nat.Prime 16397149913 :=
  lucas_cert 16397149913 3 5 [2, 2, 2, 11, 13, 109, 131497]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_13, pr_109, pr_131497])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20828694217 : Nat.Prime 20828694217 :=
  lucas_cert 20828694217 10 5 [2, 2, 2, 3, 11, 19, 479, 8669]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_19, pr_479, pr_8669])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21526816037 : Nat.Prime 21526816037 :=
  lucas_cert 21526816037 2 5 [2, 2, 11, 489245819]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_489245819])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23241536947 : Nat.Prime 23241536947 :=
  lucas_cert 23241536947 13 5 [2, 3, 3, 1291196497]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1291196497])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25576703069 : Nat.Prime 25576703069 :=
  lucas_cert 25576703069 2 5 [2, 2, 7, 7, 109, 1197187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_7, pr_109, pr_1197187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28681761413 : Nat.Prime 28681761413 :=
  lucas_cert 28681761413 2 5 [2, 2, 17, 523, 806483]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_523, pr_806483])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32419441213 : Nat.Prime 32419441213 :=
  lucas_cert 32419441213 2 5 [2, 2, 3, 2701620101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_2701620101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33093238313 : Nat.Prime 33093238313 :=
  lucas_cert 33093238313 3 5 [2, 2, 2, 211, 19604999]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_211, pr_19604999])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34390761701 : Nat.Prime 34390761701 :=
  lucas_cert 34390761701 2 5 [2, 2, 5, 5, 8219, 41843]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_8219, pr_41843])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35532364099 : Nat.Prime 35532364099 :=
  lucas_cert 35532364099 10 5 [2, 3, 7, 11, 229, 263, 1277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_229, pr_263, pr_1277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41940127849 : Nat.Prime 41940127849 :=
  lucas_cert 41940127849 31 5 [2, 2, 2, 3, 17, 102794431]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_17, pr_102794431])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49560973199 : Nat.Prime 49560973199 :=
  lucas_cert 49560973199 11 5 [2, 11, 443, 5085263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_443, pr_5085263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70171342151 : Nat.Prime 70171342151 :=
  lucas_cert 70171342151 7 5 [2, 5, 5, 7, 13, 41, 376153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_13, pr_41, pr_376153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_72296287361 : Nat.Prime 72296287361 :=
  lucas_cert 72296287361 3 5 [2, 2, 2, 2, 2, 2, 2, 5, 11, 47, 151, 1447]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_11, pr_47, pr_151, pr_1447])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_76031689039 : Nat.Prime 76031689039 :=
  lucas_cert 76031689039 11 5 [2, 3, 105943, 119611]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_105943, pr_119611])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_77158673929 : Nat.Prime 77158673929 :=
  lucas_cert 77158673929 11 5 [2, 2, 2, 3, 3, 3, 7, 73, 699053]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_73, pr_699053])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_90150993481 : Nat.Prime 90150993481 :=
  lucas_cert 90150993481 7 5 [2, 2, 2, 3, 5, 751258279]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_751258279])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_127391413339 : Nat.Prime 127391413339 :=
  lucas_cert 127391413339 11 5 [2, 3, 3, 3, 3, 7, 7, 2053, 7817]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_7, pr_7, pr_2053, pr_7817])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_147636559229 : Nat.Prime 147636559229 :=
  lucas_cert 147636559229 2 5 [2, 2, 17, 23, 229, 412213]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_23, pr_229, pr_412213])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_165768537521 : Nat.Prime 165768537521 :=
  lucas_cert 165768537521 3 5 [2, 2, 2, 2, 5, 47, 2887, 15271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_47, pr_2887, pr_15271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_168749965921 : Nat.Prime 168749965921 :=
  lucas_cert 168749965921 17 5 [2, 2, 2, 2, 2, 3, 5, 23, 15285323]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_23, pr_15285323])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_181779907417 : Nat.Prime 181779907417 :=
  lucas_cert 181779907417 5 5 [2, 2, 2, 3, 17467, 433627]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_17467, pr_433627])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_198559429879 : Nat.Prime 198559429879 :=
  lucas_cert 198559429879 3 5 [2, 3, 33093238313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_33093238313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_239457200369 : Nat.Prime 239457200369 :=
  lucas_cert 239457200369 3 5 [2, 2, 2, 2, 15161, 987143]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_15161, pr_987143])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_328006342451 : Nat.Prime 328006342451 :=
  lucas_cert 328006342451 6 5 [2, 5, 5, 47, 139577167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_47, pr_139577167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_352037017021 : Nat.Prime 352037017021 :=
  lucas_cert 352037017021 10 5 [2, 2, 3, 5, 13, 101, 4468609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_13, pr_101, pr_4468609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_514851898711 : Nat.Prime 514851898711 :=
  lucas_cert 514851898711 6 5 [2, 3, 5, 43, 10589, 37691]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_43, pr_10589, pr_37691])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_559969309579 : Nat.Prime 559969309579 :=
  lucas_cert 559969309579 2 5 [2, 3, 7, 379, 35178371]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_379, pr_35178371])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_632278874933 : Nat.Prime 632278874933 :=
  lucas_cert 632278874933 3 5 [2, 2, 17, 521, 1213, 14713]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_521, pr_1213, pr_14713])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_681290689973 : Nat.Prime 681290689973 :=
  lucas_cert 681290689973 2 5 [2, 2, 158747, 1072919]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_158747, pr_1072919])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_761838257287 : Nat.Prime 761838257287 :=
  lucas_cert 761838257287 3 5 [2, 3, 3, 29, 67, 2551, 8539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_29, pr_67, pr_2551, pr_8539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_963305020729 : Nat.Prime 963305020729 :=
  lucas_cert 963305020729 23 5 [2, 2, 2, 3, 3, 41, 5927, 55057]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_41, pr_5927, pr_55057])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1113491139767 : Nat.Prime 1113491139767 :=
  lucas_cert 1113491139767 5 6 [2, 79, 821, 8583937]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_79, pr_821, pr_8583937])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1133836730401 : Nat.Prime 1133836730401 :=
  lucas_cert 1133836730401 13 6 [2, 2, 2, 2, 2, 3, 5, 5, 11, 31, 41, 33791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_11, pr_31, pr_41, pr_33791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1328278108741 : Nat.Prime 1328278108741 :=
  lucas_cert 1328278108741 2 6 [2, 2, 3, 5, 11, 2012542589]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_11, pr_2012542589])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1915657602953 : Nat.Prime 1915657602953 :=
  lucas_cert 1915657602953 3 6 [2, 2, 2, 239457200369]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_239457200369])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2232578641663 : Nat.Prime 2232578641663 :=
  lucas_cert 2232578641663 5 6 [2, 3, 3, 23, 179, 30126827]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_23, pr_179, pr_30126827])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2585077427327 : Nat.Prime 2585077427327 :=
  lucas_cert 2585077427327 5 6 [2, 17, 76031689039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_76031689039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2812085643403 : Nat.Prime 2812085643403 :=
  lucas_cert 2812085643403 3 6 [2, 3, 3, 3, 7, 379, 19628971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_379, pr_19628971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2932031007403 : Nat.Prime 2932031007403 :=
  lucas_cert 2932031007403 3 6 [2, 3, 7, 7, 43, 127, 337, 5419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_43, pr_127, pr_337, pr_5419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3482318398561 : Nat.Prime 3482318398561 :=
  lucas_cert 3482318398561 11 6 [2, 2, 2, 2, 2, 3, 5, 7254829997]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_7254829997])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4291501886467 : Nat.Prime 4291501886467 :=
  lucas_cert 4291501886467 2 6 [2, 3, 23, 4219, 7370903]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_4219, pr_7370903])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4363953127297 : Nat.Prime 4363953127297 :=
  lucas_cert 4363953127297 5 6 [2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 127, 337, 5419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_127, pr_337, pr_5419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4432676798593 : Nat.Prime 4432676798593 :=
  lucas_cert 4432676798593 5 6 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 43, 337, 5419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_7, pr_43, pr_337, pr_5419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4714692062809 : Nat.Prime 4714692062809 :=
  lucas_cert 4714692062809 23 6 [2, 2, 2, 3, 7, 13, 17, 317, 509, 787]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_13, pr_17, pr_317, pr_509, pr_787])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6459570124697 : Nat.Prime 6459570124697 :=
  lucas_cert 6459570124697 3 6 [2, 2, 2, 13, 19, 14437, 226433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_19, pr_14437, pr_226433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6496008606077 : Nat.Prime 6496008606077 :=
  lucas_cert 6496008606077 2 6 [2, 2, 11, 147636559229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_147636559229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6713103182899 : Nat.Prime 6713103182899 :=
  lucas_cert 6713103182899 19 6 [2, 3, 7, 67, 2385608807]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_67, pr_2385608807])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8315430761441 : Nat.Prime 8315430761441 :=
  lucas_cert 8315430761441 3 6 [2, 2, 2, 2, 2, 5, 11, 57131, 82699]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_11, pr_57131, pr_82699])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9202419446683 : Nat.Prime 9202419446683 :=
  lucas_cert 9202419446683 7 6 [2, 3, 7, 11, 23, 43, 83, 431, 563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_23, pr_43, pr_83, pr_431, pr_563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9361973132609 : Nat.Prime 9361973132609 :=
  lucas_cert 9361973132609 3 6 [2, 2, 2, 2, 2, 2, 19, 73, 105465631]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_19, pr_73, pr_105465631])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10052678938039 : Nat.Prime 10052678938039 :=
  lucas_cert 10052678938039 6 6 [2, 3, 11, 23, 89, 683, 108943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_23, pr_89, pr_683, pr_108943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11248342573613 : Nat.Prime 11248342573613 :=
  lucas_cert 11248342573613 2 6 [2, 2, 2812085643403]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2812085643403])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13528921548413 : Nat.Prime 13528921548413 :=
  lucas_cert 13528921548413 2 6 [2, 2, 19, 73, 1861, 1310329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_73, pr_1861, pr_1310329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13805472946519 : Nat.Prime 13805472946519 :=
  lucas_cert 13805472946519 3 6 [2, 3, 3, 3, 11, 23241536947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_11, pr_23241536947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13952598148481 : Nat.Prime 13952598148481 :=
  lucas_cert 13952598148481 3 6 [2, 2, 2, 2, 2, 2, 2, 5, 71, 307055417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_71, pr_307055417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16753783618801 : Nat.Prime 16753783618801 :=
  lucas_cert 16753783618801 7 6 [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 19, 9071791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_5, pr_5, pr_19, pr_9071791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21303220227529 : Nat.Prime 21303220227529 :=
  lucas_cert 21303220227529 13 6 [2, 2, 2, 3, 521009, 1703683]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_521009, pr_1703683])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27389740125317 : Nat.Prime 27389740125317 :=
  lucas_cert 27389740125317 2 6 [2, 2, 1895627, 3612227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1895627, pr_3612227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42166482463639 : Nat.Prime 42166482463639 :=
  lucas_cert 42166482463639 14 6 [2, 3, 3, 13, 23, 47, 166696247]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_23, pr_47, pr_166696247])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_56202143607667 : Nat.Prime 56202143607667 :=
  lucas_cert 56202143607667 3 6 [2, 3, 3, 3, 3, 7, 49560973199]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_7, pr_49560973199])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_60305345859049 : Nat.Prime 60305345859049 :=
  lucas_cert 60305345859049 13 6 [2, 2, 2, 3, 491, 5117561597]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_491, pr_5117561597])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_64666743987343 : Nat.Prime 64666743987343 :=
  lucas_cert 64666743987343 3 6 [2, 3, 7, 313, 5233, 940019]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_313, pr_5233, pr_940019])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_94803416684681 : Nat.Prime 94803416684681 :=
  lucas_cert 94803416684681 3 6 [2, 2, 2, 5, 11, 19, 61, 2957, 62869]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_11, pr_19, pr_61, pr_2957, pr_62869])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_125363462348197 : Nat.Prime 125363462348197 :=
  lucas_cert 125363462348197 2 6 [2, 2, 3, 3, 3482318398561]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3482318398561])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_145295143558111 : Nat.Prime 145295143558111 :=
  lucas_cert 145295143558111 7 6 [2, 3, 3, 5, 7, 7, 13, 2534364967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_7, pr_13, pr_2534364967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_183763322884963 : Nat.Prime 183763322884963 :=
  lucas_cert 183763322884963 2 6 [2, 3, 3, 29, 352037017021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_29, pr_352037017021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_192971705688577 : Nat.Prime 192971705688577 :=
  lucas_cert 192971705688577 10 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 2207, 702773]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_2207, pr_702773])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_320552943358651 : Nat.Prime 320552943358651 :=
  lucas_cert 320552943358651 2 7 [2, 3, 5, 5, 71, 277, 401, 270973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_71, pr_277, pr_401, pr_270973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_402004106269663 : Nat.Prime 402004106269663 :=
  lucas_cert 402004106269663 6 7 [2, 3, 13, 19, 37, 149, 49203307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_19, pr_37, pr_149, pr_49203307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_501453849392789 : Nat.Prime 501453849392789 :=
  lucas_cert 501453849392789 2 7 [2, 2, 125363462348197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_125363462348197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_530070210027973 : Nat.Prime 530070210027973 :=
  lucas_cert 530070210027973 2 7 [2, 2, 3, 3, 3, 3, 3, 3, 181779907417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_3, pr_181779907417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1043923545532993 : Nat.Prime 1043923545532993 :=
  lucas_cert 1043923545532993 5 7 [2, 2, 2, 2, 2, 2, 3, 1229, 4424004719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_1229, pr_4424004719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1420098353099519 : Nat.Prime 1420098353099519 :=
  lucas_cert 1420098353099519 7 7 [2, 1123, 632278874933]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_1123, pr_632278874933])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1512348937147247 : Nat.Prime 1512348937147247 :=
  lucas_cert 1512348937147247 5 7 [2, 11, 19, 2273, 1591755239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_19, pr_2273, pr_1591755239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1587855697992791 : Nat.Prime 1587855697992791 :=
  lucas_cert 1587855697992791 13 7 [2, 5, 37, 4291501886467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_37, pr_4291501886467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4410319749239113 : Nat.Prime 4410319749239113 :=
  lucas_cert 4410319749239113 7 7 [2, 2, 2, 3, 183763322884963]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_183763322884963])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4930153222557061 : Nat.Prime 4930153222557061 :=
  lucas_cert 4930153222557061 2 7 [2, 2, 3, 3, 5, 27389740125317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_27389740125317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6971617904258551 : Nat.Prime 6971617904258551 :=
  lucas_cert 6971617904258551 6 7 [2, 3, 5, 5, 83, 559969309579]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_83, pr_559969309579])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9070197542196643 : Nat.Prime 9070197542196643 :=
  lucas_cert 9070197542196643 3 7 [2, 3, 3, 73, 4799, 1438370047]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_73, pr_4799, pr_1438370047])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13861369826299351 : Nat.Prime 13861369826299351 :=
  lucas_cert 13861369826299351 3 7 [2, 3, 3, 5, 5, 41, 1933, 388667231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_41, pr_1933, pr_388667231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18352749034766639 : Nat.Prime 18352749034766639 :=
  lucas_cert 18352749034766639 11 7 [2, 101, 181, 45667, 10991797]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_101, pr_181, pr_45667, pr_10991797])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19449300417334793 : Nat.Prime 19449300417334793 :=
  lucas_cert 19449300417334793 3 7 [2, 2, 2, 109, 2083, 37273, 287279]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_109, pr_2083, pr_37273, pr_287279])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20345907364240363 : Nat.Prime 20345907364240363 :=
  lucas_cert 20345907364240363 2 7 [2, 3, 619, 1933, 2834022601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_619, pr_1933, pr_2834022601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23444913097462751 : Nat.Prime 23444913097462751 :=
  lucas_cert 23444913097462751 11 7 [2, 5, 5, 5, 179, 406859, 1287691]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_179, pr_406859, pr_1287691])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23505087377168227 : Nat.Prime 23505087377168227 :=
  lucas_cert 23505087377168227 2 7 [2, 3, 3, 60661, 21526816037]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_60661, pr_21526816037])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28695414871783663 : Nat.Prime 28695414871783663 :=
  lucas_cert 28695414871783663 5 7 [2, 3, 971, 1446251, 3405637]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_971, pr_1446251, pr_3405637])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67035835028187281 : Nat.Prime 67035835028187281 :=
  lucas_cert 67035835028187281 3 7 [2, 2, 2, 2, 5, 131, 2207, 2898300473]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_131, pr_2207, pr_2898300473])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_217900075680453541 : Nat.Prime 217900075680453541 :=
  lucas_cert 217900075680453541 13 8 [2, 2, 3, 5, 11, 131, 1543, 18169, 89897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_11, pr_131, pr_1543, pr_18169, pr_89897])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_281104709627422477 : Nat.Prime 281104709627422477 :=
  lucas_cert 281104709627422477 17 8 [2, 2, 3, 3, 3, 3, 137, 53549, 118263623]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_137, pr_53549, pr_118263623])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_461797907949997211 : Nat.Prime 461797907949997211 :=
  lucas_cert 461797907949997211 6 8 [2, 5, 47, 773, 161159, 7887149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_47, pr_773, pr_161159, pr_7887149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_478923200546706907 : Nat.Prime 478923200546706907 :=
  lucas_cert 478923200546706907 2 8 [2, 3, 23, 47, 383, 65101, 2961437]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_47, pr_383, pr_65101, pr_2961437])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_581283643249112959 : Nat.Prime 581283643249112959 :=
  lucas_cert 581283643249112959 6 8 [2, 3, 3, 7, 11, 31, 13528921548413]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_11, pr_31, pr_13528921548413])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_671165898617413417 : Nat.Prime 671165898617413417 :=
  lucas_cert 671165898617413417 5 8 [2, 2, 2, 3, 7, 19, 41, 53, 73, 1325514287]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_19, pr_41, pr_53, pr_73, pr_1325514287])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_768614336404564651 : Nat.Prime 768614336404564651 :=
  lucas_cert 768614336404564651 3 8 [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_7, pr_11, pr_13, pr_31, pr_41, pr_61, pr_151, pr_331, pr_1321])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1795918038741070627 : Nat.Prime 1795918038741070627 :=
  lucas_cert 1795918038741070627 3 8 [2, 3, 73, 811, 12377, 408485041]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_73, pr_811, pr_12377, pr_408485041])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2305843009213693951 : Nat.Prime 2305843009213693951 :=
  lucas_cert 2305843009213693951 37 8 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_7, pr_11, pr_13, pr_31, pr_41, pr_61, pr_151, pr_331, pr_1321])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2849881972114740679 : Nat.Prime 2849881972114740679 :=
  lucas_cert 2849881972114740679 3 8 [2, 3, 43, 71, 1637, 8387, 11331659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_43, pr_71, pr_1637, pr_8387, pr_11331659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3712990163251158343 : Nat.Prime 3712990163251158343 :=
  lucas_cert 3712990163251158343 5 8 [2, 3, 3, 3, 3, 3, 3, 7, 382021, 952315817]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_3, pr_7, pr_382021, pr_952315817])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3981353965482698977 : Nat.Prime 3981353965482698977 :=
  lucas_cert 3981353965482698977 5 8 [2, 2, 2, 2, 2, 3, 71, 941, 52571, 11807701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_71, pr_941, pr_52571, pr_11807701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4205268574191396793 : Nat.Prime 4205268574191396793 :=
  lucas_cert 4205268574191396793 17 8 [2, 2, 2, 3, 3, 3, 71, 4513, 10567, 5749957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_71, pr_4513, pr_10567, pr_5749957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8732134251795343577 : Nat.Prime 8732134251795343577 :=
  lucas_cert 8732134251795343577 3 8 [2, 2, 2, 11, 19, 167, 5417, 5773096597]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_19, pr_167, pr_5417, pr_5773096597])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9557560127332364219 : Nat.Prime 9557560127332364219 :=
  lucas_cert 9557560127332364219 2 8 [2, 17, 281104709627422477]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_281104709627422477])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10429407431911334611 : Nat.Prime 10429407431911334611 :=
  lucas_cert 10429407431911334611 3 8 [2, 3, 3, 3, 3, 3, 5, 465833, 9213467519]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_5, pr_465833, pr_9213467519])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11714054676297299701 : Nat.Prime 11714054676297299701 :=
  lucas_cert 11714054676297299701 2 8 [2, 2, 3, 5, 5, 11, 17, 109, 1915657602953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_11, pr_17, pr_109, pr_1915657602953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15162868758218274451 : Nat.Prime 15162868758218274451 :=
  lucas_cert 15162868758218274451 12 8 [2, 3, 3, 5, 5, 7, 7, 17, 29, 41, 449, 75769717]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_7, pr_7, pr_17, pr_29, pr_41, pr_449, pr_75769717])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23728823512345609279 : Nat.Prime 23728823512345609279 :=
  lucas_cert 23728823512345609279 6 9 [2, 3, 19, 23, 79, 3331, 34390761701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_23, pr_79, pr_3331, pr_34390761701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30517710531268447073 : Nat.Prime 30517710531268447073 :=
  lucas_cert 30517710531268447073 3 9 [2, 2, 2, 2, 2, 23, 2797, 547747, 27064603]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_23, pr_2797, pr_547747, pr_27064603])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31357373417090093431 : Nat.Prime 31357373417090093431 :=
  lucas_cert 31357373417090093431 3 9 [2, 3, 3, 5, 79, 4410319749239113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_79, pr_4410319749239113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71907024974549668531 : Nat.Prime 71907024974549668531 :=
  lucas_cert 71907024974549668531 2 9 [2, 3, 5, 11, 217900075680453541]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_11, pr_217900075680453541])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_183142282412204152943 : Nat.Prime 183142282412204152943 :=
  lucas_cert 183142282412204152943 5 9 [2, 23, 3981353965482698977]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_3981353965482698977])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_231809917527471617699 : Nat.Prime 231809917527471617699 :=
  lucas_cert 231809917527471617699 2 9 [2, 7, 13, 19, 67035835028187281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13, pr_19, pr_67035835028187281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_321342676875461107931 : Nat.Prime 321342676875461107931 :=
  lucas_cert 321342676875461107931 2 9 [2, 5, 7, 7, 67, 709, 13805472946519]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_7, pr_67, pr_709, pr_13805472946519])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_463619835054943235399 : Nat.Prime 463619835054943235399 :=
  lucas_cert 463619835054943235399 11 9 [2, 231809917527471617699]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_231809917527471617699])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_478382627491156742953 : Nat.Prime 478382627491156742953 :=
  lucas_cert 478382627491156742953 5 9 [2, 2, 2, 3, 13, 311, 4930153222557061]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_13, pr_311, pr_4930153222557061])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_918125051602568899753 : Nat.Prime 918125051602568899753 :=
  lucas_cert 918125051602568899753 5 9 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 13, 1013, 1328278108741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_3, pr_3, pr_3, pr_13, pr_1013, pr_1328278108741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1993604996338441587851 : Nat.Prime 1993604996338441587851 :=
  lucas_cert 1993604996338441587851 2 9 [2, 5, 5, 7, 37, 307, 501453849392789]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_37, pr_307, pr_501453849392789])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2941122807484708981283 : Nat.Prime 2941122807484708981283 :=
  lucas_cert 2941122807484708981283 2 9 [2, 372653, 10427513, 378440669]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_372653, pr_10427513, pr_378440669])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2992157106676109246551 : Nat.Prime 2992157106676109246551 :=
  lucas_cert 2992157106676109246551 6 9 [2, 3, 5, 5, 13, 6689, 8969, 25576703069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_13, pr_6689, pr_8969, pr_25576703069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3410623284654639440707 : Nat.Prime 3410623284654639440707 :=
  lucas_cert 3410623284654639440707 5 9 [2, 3, 11, 19, 3331, 9901, 25523, 3231103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_19, pr_3331, pr_9901, pr_25523, pr_3231103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4815314615204347717321 : Nat.Prime 4815314615204347717321 :=
  lucas_cert 4815314615204347717321 14 10 [2, 2, 2, 3, 5, 11, 13, 73, 1487, 2585077427327]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_11, pr_13, pr_73, pr_1487, pr_2585077427327])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5475405952088925594947 : Nat.Prime 5475405952088925594947 :=
  lucas_cert 5475405952088925594947 2 10 [2, 140761, 19449300417334793]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_140761, pr_19449300417334793])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6268703933840364033151 : Nat.Prime 6268703933840364033151 :=
  lucas_cert 6268703933840364033151 15 10 [2, 3, 5, 5, 7, 31, 223, 8847733, 97609007]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_7, pr_31, pr_223, pr_8847733, pr_97609007])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8345157030988978237183 : Nat.Prime 8345157030988978237183 :=
  lucas_cert 8345157030988978237183 3 10 [2, 3, 3, 463619835054943235399]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_463619835054943235399])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10207850734459315133257 : Nat.Prime 10207850734459315133257 :=
  lucas_cert 10207850734459315133257 5 10 [2, 2, 2, 3, 31, 113, 1163, 6367, 16397149913]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_31, pr_113, pr_1163, pr_6367, pr_16397149913])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57912614113275649087721 : Nat.Prime 57912614113275649087721 :=
  lucas_cert 57912614113275649087721 6 10 [2, 2, 2, 5, 83, 383, 4049, 11248342573613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_83, pr_383, pr_4049, pr_11248342573613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61247104406755890799543 : Nat.Prime 61247104406755890799543 :=
  lucas_cert 61247104406755890799543 3 10 [2, 3, 10207850734459315133257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_10207850734459315133257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_201487636602438195784363 : Nat.Prime 201487636602438195784363 :=
  lucas_cert 201487636602438195784363 3 10 [2, 3, 7, 79, 2731, 8191, 121369, 22366891]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_79, pr_2731, pr_8191, pr_121369, pr_22366891])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_224915526615448454928011 : Nat.Prime 224915526615448454928011 :=
  lucas_cert 224915526615448454928011 2 10 [2, 5, 11, 67, 30517710531268447073]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_67, pr_30517710531268447073])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_298155615151735514647163 : Nat.Prime 298155615151735514647163 :=
  lucas_cert 298155615151735514647163 2 10 [2, 13, 19, 86573, 6971617904258551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_19, pr_86573, pr_6971617904258551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_378428804431424484082633 : Nat.Prime 378428804431424484082633 :=
  lucas_cert 378428804431424484082633 13 10 [2, 2, 2, 3, 3, 7, 31, 37, 53, 191, 64666743987343]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_31, pr_37, pr_53, pr_191, pr_64666743987343])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_571403921126076957182161 : Nat.Prime 571403921126076957182161 :=
  lucas_cert 571403921126076957182161 19 10 [2, 2, 2, 2, 3, 5, 13, 183142282412204152943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_13, pr_183142282412204152943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_579760212797759093469793 : Nat.Prime 579760212797759093469793 :=
  lucas_cert 579760212797759093469793 13 10 [2, 2, 2, 2, 2, 3, 67, 170047, 530070210027973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_67, pr_170047, pr_530070210027973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_771976533522436185610159 : Nat.Prime 771976533522436185610159 :=
  lucas_cert 771976533522436185610159 6 10 [2, 3, 43, 2992157106676109246551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_43, pr_2992157106676109246551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2319040851191036373879173 : Nat.Prime 2319040851191036373879173 :=
  lucas_cert 2319040851191036373879173 2 11 [2, 2, 579760212797759093469793]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_579760212797759093469793])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5346950541323960232319657 : Nat.Prime 5346950541323960232319657 :=
  lucas_cert 5346950541323960232319657 5 11 [2, 2, 2, 3, 7, 11, 13, 19, 11714054676297299701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_11, pr_13, pr_19, pr_11714054676297299701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9263718402269234227321909 : Nat.Prime 9263718402269234227321909 :=
  lucas_cert 9263718402269234227321909 2 11 [2, 2, 3, 771976533522436185610159]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_771976533522436185610159])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18969061487985344196150301 : Nat.Prime 18969061487985344196150301 :=
  lucas_cert 18969061487985344196150301 2 11 [2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 13, 607, 1423, 1148177, 20182387]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_3, pr_5, pr_5, pr_13, pr_607, pr_1423, pr_1148177, pr_20182387])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31946475934898908954695947 : Nat.Prime 31946475934898908954695947 :=
  lucas_cert 31946475934898908954695947 2 11 [2, 5431, 2941122807484708981283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5431, pr_2941122807484708981283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_59151549118532676874448563 : Nat.Prime 59151549118532676874448563 :=
  lucas_cert 59151549118532676874448563 3 11 [2, 3, 3, 3, 7, 7, 13, 67, 1381, 2861, 6496008606077]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_7, pr_13, pr_67, pr_1381, pr_2861, pr_6496008606077])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_59479478772913220568370987 : Nat.Prime 59479478772913220568370987 :=
  lucas_cert 59479478772913220568370987 2 11 [2, 3, 53, 8297, 1095821, 3841009, 5355919]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_53, pr_8297, pr_1095821, pr_3841009, pr_5355919])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_100312324870490010897892907 : Nat.Prime 100312324870490010897892907 :=
  lucas_cert 100312324870490010897892907 2 11 [2, 223, 224915526615448454928011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_223, pr_224915526615448454928011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_151486069251772822494446087 : Nat.Prime 151486069251772822494446087 :=
  lucas_cert 151486069251772822494446087 5 11 [2, 37993, 1993604996338441587851]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_37993, pr_1993604996338441587851])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_207617485544258392970753527 : Nat.Prime 207617485544258392970753527 :=
  lucas_cert 207617485544258392970753527 5 11 [2, 3, 3, 3, 7, 43, 109, 3449, 376889, 90150993481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_43, pr_109, pr_3449, pr_376889, pr_90150993481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_235457374510092115086834691 : Nat.Prime 235457374510092115086834691 :=
  lucas_cert 235457374510092115086834691 10 11 [2, 3, 3, 5, 31, 47, 3889, 440391379, 1048415623]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_31, pr_47, pr_3889, pr_440391379, pr_1048415623])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_281941472953710177758647201 : Nat.Prime 281941472953710177758647201 :=
  lucas_cert 281941472953710177758647201 19 11 [2, 2, 2, 2, 2, 3, 3, 5, 5, 11, 131, 947, 28695414871783663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_11, pr_131, pr_947, pr_28695414871783663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_297927289744047764444862191 : Nat.Prime 297927289744047764444862191 :=
  lucas_cert 297927289744047764444862191 7 11 [2, 5, 7, 7, 7, 43, 3527, 9497, 60305345859049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_7, pr_7, pr_43, pr_3527, pr_9497, pr_60305345859049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_394595528836497242346542963 : Nat.Prime 394595528836497242346542963 :=
  lucas_cert 394595528836497242346542963 2 12 [2, 8415376231, 23444913097462751]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_8415376231, pr_23444913097462751])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1187213871820556187258341513 : Nat.Prime 1187213871820556187258341513 :=
  lucas_cert 1187213871820556187258341513 3 12 [2, 2, 2, 2423, 61247104406755890799543]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2423, pr_61247104406755890799543])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3278244690156222434135906137 : Nat.Prime 3278244690156222434135906137 :=
  lucas_cert 3278244690156222434135906137 5 12 [2, 2, 2, 3, 3, 53, 67, 73, 8244989, 21303220227529]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_53, pr_67, pr_73, pr_8244989, pr_21303220227529])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7248808599285760001152755641 : Nat.Prime 7248808599285760001152755641 :=
  lucas_cert 7248808599285760001152755641 6 12 [2, 2, 2, 5, 17, 37, 317, 709, 1049, 21292589, 57391363]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_17, pr_37, pr_317, pr_709, pr_1049, pr_21292589, pr_57391363])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10251340779834444700957776169 : Nat.Prime 10251340779834444700957776169 :=
  lucas_cert 10251340779834444700957776169 7 12 [2, 2, 2, 3, 103, 809, 218083, 23505087377168227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_103, pr_809, pr_218083, pr_23505087377168227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35616416154616685617750245391 : Nat.Prime 35616416154616685617750245391 :=
  lucas_cert 35616416154616685617750245391 33 12 [2, 3, 5, 1187213871820556187258341513]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_1187213871820556187258341513])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37201708625305146303973352041 : Nat.Prime 37201708625305146303973352041 :=
  lucas_cert 37201708625305146303973352041 19 12 [2, 2, 2, 3, 3, 5, 7, 29, 61, 8345157030988978237183]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_7, pr_29, pr_61, pr_8345157030988978237183])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50647282035796125885000330641 : Nat.Prime 50647282035796125885000330641 :=
  lucas_cert 50647282035796125885000330641 6 12 [2, 2, 2, 2, 5, 7, 7, 31, 1297, 321342676875461107931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_7, pr_7, pr_31, pr_1297, pr_321342676875461107931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_134304196845099262572814573351 : Nat.Prime 134304196845099262572814573351 :=
  lucas_cert 134304196845099262572814573351 29 13 [2, 3, 3, 5, 5, 7, 11, 13, 298155615151735514647163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_7, pr_11, pr_13, pr_298155615151735514647163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_138456026701851871409652234299 : Nat.Prime 138456026701851871409652234299 :=
  lucas_cert 138456026701851871409652234299 2 13 [2, 11, 197, 31946475934898908954695947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_197, pr_31946475934898908954695947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_203525545766301306933226271929 : Nat.Prime 203525545766301306933226271929 :=
  lucas_cert 203525545766301306933226271929 13 13 [2, 2, 2, 3, 3, 19, 71, 10613, 139033, 1420098353099519]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_19, pr_71, pr_10613, pr_139033, pr_1420098353099519])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1607792018780394024095514317003 : Nat.Prime 1607792018780394024095514317003 :=
  lucas_cert 1607792018780394024095514317003 7 13 [2, 11, 19, 29, 59, 1203457, 89683171, 20828694217]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_19, pr_29, pr_59, pr_1203457, pr_89683171, pr_20828694217])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3655725065508797181674078959681 : Nat.Prime 3655725065508797181674078959681 :=
  lucas_cert 3655725065508797181674078959681 14 13 [2, 2, 2, 2, 2, 2, 3, 5, 13, 41, 747529, 9557560127332364219]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_13, pr_41, pr_747529, pr_9557560127332364219])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20800486436527353207600220260949 : Nat.Prime 20800486436527353207600220260949 :=
  lucas_cert 20800486436527353207600220260949 6 14 [2, 2, 3, 23, 29, 137, 18969061487985344196150301]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_23, pr_29, pr_137, pr_18969061487985344196150301])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70180796165277040349245703851057 : Nat.Prime 70180796165277040349245703851057 :=
  lucas_cert 70180796165277040349245703851057 5 14 [2, 2, 2, 2, 3, 7, 11, 31, 331, 12781, 212519777, 681290689973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_11, pr_31, pr_331, pr_12781, pr_212519777, pr_681290689973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_87449423397425857942678833145441 : Nat.Prime 87449423397425857942678833145441 :=
  lucas_cert 87449423397425857942678833145441 29 14 [2, 2, 2, 2, 2, 3, 5, 13, 67, 1559, 4027, 15053, 1681973, 1315914679]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_13, pr_67, pr_1559, pr_4027, pr_15053, pr_1681973, pr_1315914679])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_252715814615565962418688965855731 : Nat.Prime 252715814615565962418688965855731 :=
  lucas_cert 252715814615565962418688965855731 6 14 [2, 5, 7, 7, 13, 23, 29, 59479478772913220568370987]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_7, pr_13, pr_23, pr_29, pr_59479478772913220568370987])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_778429365397887608540618330873281 : Nat.Prime 778429365397887608540618330873281 :=
  lucas_cert 778429365397887608540618330873281 57 14 [2, 2, 2, 2, 2, 2, 3, 5, 37, 199, 20113, 5475405952088925594947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_37, pr_199, pr_20113, pr_5475405952088925594947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1282816117617265060453496956212169 : Nat.Prime 1282816117617265060453496956212169 :=
  lucas_cert 1282816117617265060453496956212169 7 14 [2, 2, 2, 3, 13, 19, 101, 4478777, 478382627491156742953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_13, pr_19, pr_101, pr_4478777, pr_478382627491156742953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4982397651178256151338302204762057 : Nat.Prime 4982397651178256151338302204762057 :=
  lucas_cert 4982397651178256151338302204762057 5 14 [2, 2, 2, 3, 7, 11, 263, 10251340779834444700957776169]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_11, pr_263, pr_10251340779834444700957776169])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13775694692898492184744709216599873 : Nat.Prime 13775694692898492184744709216599873 :=
  lucas_cert 13775694692898492184744709216599873 5 15 [2, 2, 2, 2, 2, 2, 3, 79, 181, 46171, 5921561, 18352749034766639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_79, pr_181, pr_46171, pr_5921561, pr_18352749034766639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_73202300395158005845473537146974751 : Nat.Prime 73202300395158005845473537146974751 :=
  lucas_cert 73202300395158005845473537146974751 11 15 [2, 5, 5, 5, 47, 586367, 22184593, 478923200546706907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_47, pr_586367, pr_22184593, pr_478923200546706907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1383024343164703714773338645150499011 : Nat.Prime 1383024343164703714773338645150499011 :=
  lucas_cert 1383024343164703714773338645150499011 6 16 [2, 5, 61, 109, 20800486436527353207600220260949]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_61, pr_109, pr_20800486436527353207600220260949])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1772303994379887829769795077302561451 : Nat.Prime 1772303994379887829769795077302561451 :=
  lucas_cert 1772303994379887829769795077302561451 15 16 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321, 768614336404564651]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_7, pr_11, pr_13, pr_31, pr_41, pr_61, pr_151, pr_331, pr_1321, pr_768614336404564651])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3388098290567587377052016525627948593 : Nat.Prime 3388098290567587377052016525627948593 :=
  lucas_cert 3388098290567587377052016525627948593 5 16 [2, 2, 2, 2, 3, 83, 311, 67409, 263071, 4756416719, 32419441213]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_83, pr_311, pr_67409, pr_263071, pr_4756416719, pr_32419441213])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11348055580883272011090856053175361113 : Nat.Prime 11348055580883272011090856053175361113 :=
  lucas_cert 11348055580883272011090856053175361113 5 16 [2, 2, 2, 3, 3, 3, 3, 7, 29, 569479, 151486069251772822494446087]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_7, pr_29, pr_569479, pr_151486069251772822494446087])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6113142872404227834840443898241613032969 : Nat.Prime 6113142872404227834840443898241613032969 :=
  lucas_cert 6113142872404227834840443898241613032969 11 17 [2, 2, 2, 3, 3, 7, 23, 67, 89, 509, 683, 20857, 599479, 20345907364240363]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_23, pr_67, pr_89, pr_509, pr_683, pr_20857, pr_599479, pr_20345907364240363])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8241594690167137359552274418432855740327 : Nat.Prime 8241594690167137359552274418432855740327 :=
  lucas_cert 8241594690167137359552274418432855740327 3 17 [2, 3, 83, 41940127849, 394595528836497242346542963]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_83, pr_41940127849, pr_394595528836497242346542963])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1032670816743843860998850056278950666491537 : Nat.Prime 1032670816743843860998850056278950666491537 :=
  lucas_cert 1032670816743843860998850056278950666491537 5 18 [2, 2, 2, 2, 3, 11, 17, 433, 28681761413, 9263718402269234227321909]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_17, pr_433, pr_28681761413, pr_9263718402269234227321909])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4507513575406446515845401458366741487526913 : Nat.Prime 4507513575406446515845401458366741487526913 :=
  lucas_cert 4507513575406446515845401458366741487526913 3 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 17, 198559429879, 100312324870490010897892907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_17, pr_198559429879, pr_100312324870490010897892907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6298548479472084368363113913742052319337703 : Nat.Prime 6298548479472084368363113913742052319337703 :=
  lucas_cert 6298548479472084368363113913742052319337703 3 18 [2, 3, 3, 389, 1124603, 344913929, 2319040851191036373879173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_389, pr_1124603, pr_344913929, pr_2319040851191036373879173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_59904608378705661377430182608711698924130721 : Nat.Prime 59904608378705661377430182608711698924130721 :=
  lucas_cert 59904608378705661377430182608711698924130721 3 19 [2, 2, 2, 2, 2, 5, 43, 193, 601, 1043923545532993, 71907024974549668531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_43, pr_193, pr_601, pr_1043923545532993, pr_71907024974549668531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_213379941663827592701819558102368170760508803 : Nat.Prime 213379941663827592701819558102368170760508803 :=
  lucas_cert 213379941663827592701819558102368170760508803 3 19 [2, 3, 13, 19, 11762383, 1528134203, 963305020729, 8315430761441]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_19, pr_11762383, pr_1528134203, pr_963305020729, pr_8315430761441])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_140508608590164280225934233098866842745808905947 : Nat.Prime 140508608590164280225934233098866842745808905947 :=
  lucas_cert 140508608590164280225934233098866842745808905947 3 20 [2, 3, 3, 7, 19, 31, 41, 173, 193, 1383024343164703714773338645150499011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_19, pr_31, pr_41, pr_173, pr_193, pr_1383024343164703714773338645150499011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_252359902034571016856214298851708529738525821631 : Nat.Prime 252359902034571016856214298851708529738525821631 :=
  lucas_cert 252359902034571016856214298851708529738525821631 3 20 [2, 3, 5, 7, 7, 19, 174281, 1455623821, 35616416154616685617750245391]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_7, pr_19, pr_174281, pr_1455623821, pr_35616416154616685617750245391])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2125820563389437533390243893834597846757304863651 : Nat.Prime 2125820563389437533390243893834597846757304863651 :=
  lucas_cert 2125820563389437533390243893834597846757304863651 7 21 [2, 3, 5, 5, 17, 29, 31, 41, 131, 61681, 320552943358651, 8732134251795343577]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_17, pr_29, pr_31, pr_41, pr_131, pr_61681, pr_320552943358651, pr_8732134251795343577])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2191165825376888084750157716424579062015865776131 : Nat.Prime 2191165825376888084750157716424579062015865776131 :=
  lucas_cert 2191165825376888084750157716424579062015865776131 10 21 [2, 3, 5, 11, 11, 17, 31, 257, 467, 68928073, 138456026701851871409652234299]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_11, pr_11, pr_17, pr_31, pr_257, pr_467, pr_68928073, pr_138456026701851871409652234299])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2365454398418399772605086209214363458552839866247069233 : Nat.Prime 2365454398418399772605086209214363458552839866247069233 :=
  lucas_cert 2365454398418399772605086209214363458552839866247069233 23 23 [2, 2, 2, 2, 3, 13, 13, 17, 37, 89, 827, 6298548479472084368363113913742052319337703]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_13, pr_13, pr_17, pr_37, pr_89, pr_827, pr_6298548479472084368363113913742052319337703])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  · exact key [3, 3, 7, 367, 55633, 768614336404564651, 2305843009213693951, 37201708625305146303973352041, 1772303994379887829769795077302561451]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_367, pr_55633, pr_768614336404564651, pr_2305843009213693951, pr_37201708625305146303973352041, pr_1772303994379887829769795077302561451])
      (by decide +kernel)
  · exact key [3, 11, 31, 223, 1481, 1777, 25781083, 28136651, 616318177, 1587855697992791, 7248808599285760001152755641, 778429365397887608540618330873281]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_31, pr_223, pr_1481, pr_1777, pr_25781083, pr_28136651, pr_616318177, pr_1587855697992791, pr_7248808599285760001152755641, pr_778429365397887608540618330873281])
      (by decide +kernel)
  · exact key [3, 23, 89, 683, 43691, 131071, 707983, 1032670816743843860998850056278950666491537, 2191165825376888084750157716424579062015865776131]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_23, pr_89, pr_683, pr_43691, pr_131071, pr_707983, pr_1032670816743843860998850056278950666491537, pr_2191165825376888084750157716424579062015865776131])
      (by decide +kernel)
  · exact key [3, 3, 3, 3, 7, 7, 19, 43, 73, 127, 337, 379, 5419, 87211, 92737, 119827, 262657, 649657, 1560007, 77158673929, 127391413339, 56202143607667, 207617485544258392970753527]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_3, pr_3, pr_7, pr_7, pr_19, pr_43, pr_73, pr_127, pr_337, pr_379, pr_5419, pr_87211, pr_92737, pr_119827, pr_262657, pr_649657, pr_1560007, pr_77158673929, pr_127391413339, pr_56202143607667, pr_207617485544258392970753527])
      (by decide +kernel)
  · exact key [3, 3, 7, 11, 31, 79, 131, 151, 331, 2731, 8191, 107251, 121369, 409891, 7623851, 22366891, 145295143558111, 571403921126076957182161, 134304196845099262572814573351]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_11, pr_31, pr_79, pr_131, pr_151, pr_331, pr_2731, pr_8191, pr_107251, pr_121369, pr_409891, pr_7623851, pr_22366891, pr_145295143558111, pr_571403921126076957182161, pr_134304196845099262572814573351])
      (by decide +kernel)
  · exact key [3, 3, 7, 1609, 2011, 9649, 22111, 6324667, 7327657, 193707721, 761838257287, 6713103182899, 59151549118532676874448563, 87449423397425857942678833145441]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_1609, pr_2011, pr_9649, pr_22111, pr_6324667, pr_7327657, pr_193707721, pr_761838257287, pr_6713103182899, pr_59151549118532676874448563, pr_87449423397425857942678833145441])
      (by decide +kernel)
  · exact key [3, 43, 59, 127, 233, 1103, 2089, 136417, 3033169, 121793911, 596834617, 3692022713, 252715814615565962418688965855731, 11348055580883272011090856053175361113]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_43, pr_59, pr_127, pr_233, pr_1103, pr_2089, pr_136417, pr_3033169, pr_121793911, pr_596834617, pr_3692022713, pr_252715814615565962418688965855731, pr_11348055580883272011090856053175361113])
      (by decide +kernel)
  · exact key [3, 11, 31, 83, 13367, 2940521, 164511353, 8831418697, 70171342151, 3655725065508797181674078959681, 2125820563389437533390243893834597846757304863651]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_31, pr_83, pr_13367, pr_2940521, pr_164511353, pr_8831418697, pr_70171342151, pr_3655725065508797181674078959681, pr_2125820563389437533390243893834597846757304863651])
      (by decide +kernel)
  · exact key [3, 3, 3, 7, 19, 47, 73, 139, 79903, 178481, 2796203, 634569679, 168749965921, 2232578641663, 10052678938039, 42166482463639, 6113142872404227834840443898241613032969]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_3, pr_7, pr_19, pr_47, pr_73, pr_139, pr_79903, pr_178481, pr_2796203, pr_634569679, pr_168749965921, pr_2232578641663, pr_10052678938039, pr_42166482463639, pr_6113142872404227834840443898241613032969])
      (by decide +kernel)
  · exact key [3, 23, 89, 419, 683, 174763, 524287, 94803416684681, 1512348937147247, 3410623284654639440707, 5346950541323960232319657, 1607792018780394024095514317003]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_23, pr_89, pr_419, pr_683, pr_174763, pr_524287, pr_94803416684681, pr_1512348937147247, pr_3410623284654639440707, pr_5346950541323960232319657, pr_1607792018780394024095514317003])
      (by decide +kernel)
  · exact key [3, 3, 7, 5113, 17467, 66457, 102241, 228479, 48544121, 56409643, 212885833, 13952598148481, 2849881972114740679, 4205268574191396793, 203525545766301306933226271929]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_5113, pr_17467, pr_66457, pr_102241, pr_228479, pr_48544121, pr_56409643, pr_212885833, pr_13952598148481, pr_2849881972114740679, pr_4205268574191396793, pr_203525545766301306933226271929])
      (by decide +kernel)
  · exact key [3, 11, 31, 431, 1721, 9719, 2099863, 9084611, 731516431, 514851898711, 2932031007403, 297927289744047764444862191, 59904608378705661377430182608711698924130721]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_31, pr_431, pr_1721, pr_9719, pr_2099863, pr_9084611, pr_731516431, pr_514851898711, pr_2932031007403, pr_297927289744047764444862191, pr_59904608378705661377430182608711698924130721])
      (by decide +kernel)
  · exact key [3, 43, 127, 5209, 62497, 16233337, 715827883, 2147483647, 6268703933840364033151, 378428804431424484082633, 140508608590164280225934233098866842745808905947]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_43, pr_127, pr_5209, pr_62497, pr_16233337, pr_715827883, pr_2147483647, pr_6268703933840364033151, pr_378428804431424484082633, pr_140508608590164280225934233098866842745808905947])
      (by decide +kernel)
  · exact key [3, 3, 7, 439, 1753, 3943, 2298041, 9361973132609, 9070197542196643, 671165898617413417, 1795918038741070627, 4815314615204347717321, 3278244690156222434135906137]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_439, pr_1753, pr_3943, pr_2298041, pr_9361973132609, pr_9070197542196643, pr_671165898617413417, pr_1795918038741070627, pr_4815314615204347717321, pr_3278244690156222434135906137])
      (by decide +kernel)
  · exact key [3, 443, 1327, 2731, 8191, 43691, 131071, 4714692062809, 4507513575406446515845401458366741487526913, 2365454398418399772605086209214363458552839866247069233]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_443, pr_1327, pr_2731, pr_8191, pr_43691, pr_131071, pr_4714692062809, pr_4507513575406446515845401458366741487526913, pr_2365454398418399772605086209214363458552839866247069233])
      (by decide +kernel)
  · exact key [3, 3, 3, 7, 11, 19, 31, 73, 151, 251, 331, 601, 631, 1801, 4051, 23311, 100801, 115201, 617401, 10567201, 18837001, 1348206751, 4714696801, 1133836730401, 13861369826299351, 281941472953710177758647201]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_3, pr_7, pr_11, pr_19, pr_31, pr_73, pr_151, pr_251, pr_331, pr_601, pr_631, pr_1801, pr_4051, pr_23311, pr_100801, pr_115201, pr_617401, pr_10567201, pr_18837001, pr_1348206751, pr_4714696801, pr_1133836730401, pr_13861369826299351, pr_281941472953710177758647201])
      (by decide +kernel)
  · exact key [3, 3, 7, 7, 23, 43, 67, 89, 127, 337, 463, 617, 683, 5419, 14323, 20857, 78233, 599479, 35532364099, 581283643249112959, 70180796165277040349245703851057, 4982397651178256151338302204762057]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_7, pr_23, pr_43, pr_67, pr_89, pr_127, pr_337, pr_463, pr_617, pr_683, pr_5419, pr_14323, pr_20857, pr_78233, pr_599479, pr_35532364099, pr_581283643249112959, pr_70180796165277040349245703851057, pr_4982397651178256151338302204762057])
      (by decide +kernel)
  · exact key [3, 11, 31, 283, 2351, 4513, 13264529, 2391314881, 72296287361, 165768537521, 328006342451, 461797907949997211, 235457374510092115086834691, 73202300395158005845473537146974751]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_31, pr_283, pr_2351, pr_4513, pr_13264529, pr_2391314881, pr_72296287361, pr_165768537521, pr_328006342451, pr_461797907949997211, pr_235457374510092115086834691, pr_73202300395158005845473537146974751])
      (by decide +kernel)
  · exact key [3, 3, 7, 1423, 2687, 49297, 647011, 13664473, 202029703, 1113491139767, 23728823512345609279, 31357373417090093431, 201487636602438195784363, 13775694692898492184744709216599873]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_1423, pr_2687, pr_49297, pr_647011, pr_13664473, pr_202029703, pr_1113491139767, pr_23728823512345609279, pr_31357373417090093431, pr_201487636602438195784363, pr_13775694692898492184744709216599873])
      (by decide +kernel)
  · exact key [3, 3, 3, 3, 3, 3, 7, 19, 73, 163, 487, 1459, 2593, 71119, 87211, 135433, 139483, 262657, 97685839, 272010961, 16753783618801, 192971705688577, 3712990163251158343, 10429407431911334611, 918125051602568899753]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_3, pr_3, pr_3, pr_3, pr_7, pr_19, pr_73, pr_163, pr_487, pr_1459, pr_2593, pr_71119, pr_87211, pr_135433, pr_139483, pr_262657, pr_97685839, pr_272010961, pr_16753783618801, pr_192971705688577, pr_3712990163251158343, pr_10429407431911334611, pr_918125051602568899753])
      (by decide +kernel)
  · exact key [3, 11, 31, 43, 71, 127, 281, 491, 1471, 86171, 122921, 4363953127297, 4432676798593, 15162868758218274451, 50647282035796125885000330641, 252359902034571016856214298851708529738525821631]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_31, pr_43, pr_71, pr_127, pr_281, pr_491, pr_1471, pr_86171, pr_122921, pr_4363953127297, pr_4432676798593, pr_15162868758218274451, pr_50647282035796125885000330641, pr_252359902034571016856214298851708529738525821631])
      (by decide +kernel)
  · exact key [3, 2731, 8191, 15809, 174763, 207481, 524287, 10049443, 355011619, 6459570124697, 402004106269663, 1282816117617265060453496956212169, 213379941663827592701819558102368170760508803]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_2731, pr_8191, pr_15809, pr_174763, pr_207481, pr_524287, pr_10049443, pr_355011619, pr_6459570124697, pr_402004106269663, pr_1282816117617265060453496956212169, pr_213379941663827592701819558102368170760508803])
      (by decide +kernel)
  · exact key [3, 3, 7, 167, 499, 1163, 2657, 155377, 1621324657, 13455809771, 9202419446683, 57912614113275649087721, 3388098290567587377052016525627948593, 8241594690167137359552274418432855740327]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_167, pr_499, pr_1163, pr_2657, pr_155377, pr_1621324657, pr_13455809771, pr_9202419446683, pr_57912614113275649087721, pr_3388098290567587377052016525627948593, pr_8241594690167137359552274418432855740327])
      (by decide +kernel)

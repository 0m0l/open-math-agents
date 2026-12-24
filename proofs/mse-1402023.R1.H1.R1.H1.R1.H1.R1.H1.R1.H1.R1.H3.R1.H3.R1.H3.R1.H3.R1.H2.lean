import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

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

theorem pr_193 : Nat.Prime 193 := by norm_num

theorem pr_197 : Nat.Prime 197 := by norm_num

theorem pr_199 : Nat.Prime 199 := by norm_num

theorem pr_211 : Nat.Prime 211 := by norm_num

theorem pr_227 : Nat.Prime 227 := by norm_num

theorem pr_229 : Nat.Prime 229 := by norm_num

theorem pr_233 : Nat.Prime 233 := by norm_num

theorem pr_241 : Nat.Prime 241 := by norm_num

theorem pr_257 : Nat.Prime 257 := by norm_num

theorem pr_263 : Nat.Prime 263 := by norm_num

theorem pr_269 : Nat.Prime 269 := by norm_num

theorem pr_271 : Nat.Prime 271 := by norm_num

theorem pr_277 : Nat.Prime 277 := by norm_num

theorem pr_283 : Nat.Prime 283 := by norm_num

theorem pr_293 : Nat.Prime 293 := by norm_num

theorem pr_307 : Nat.Prime 307 := by norm_num

theorem pr_311 : Nat.Prime 311 := by norm_num

theorem pr_313 : Nat.Prime 313 := by norm_num

theorem pr_317 : Nat.Prime 317 := by norm_num

theorem pr_331 : Nat.Prime 331 := by norm_num

theorem pr_337 : Nat.Prime 337 := by norm_num

theorem pr_349 : Nat.Prime 349 := by norm_num

theorem pr_359 : Nat.Prime 359 := by norm_num

theorem pr_367 : Nat.Prime 367 := by norm_num

theorem pr_379 : Nat.Prime 379 := by norm_num

theorem pr_383 : Nat.Prime 383 := by norm_num

theorem pr_389 : Nat.Prime 389 := by norm_num

theorem pr_401 : Nat.Prime 401 := by norm_num

theorem pr_409 : Nat.Prime 409 := by norm_num

theorem pr_419 : Nat.Prime 419 := by norm_num

theorem pr_421 : Nat.Prime 421 := by norm_num

theorem pr_431 : Nat.Prime 431 := by norm_num

theorem pr_433 : Nat.Prime 433 := by norm_num

theorem pr_439 : Nat.Prime 439 := by norm_num

theorem pr_443 : Nat.Prime 443 := by norm_num

theorem pr_449 : Nat.Prime 449 := by norm_num

theorem pr_461 : Nat.Prime 461 := by norm_num

theorem pr_463 : Nat.Prime 463 := by norm_num

theorem pr_467 : Nat.Prime 467 := by norm_num

theorem pr_479 : Nat.Prime 479 := by norm_num

theorem pr_491 : Nat.Prime 491 := by norm_num

theorem pr_499 : Nat.Prime 499 := by norm_num

theorem pr_503 : Nat.Prime 503 := by norm_num

theorem pr_509 : Nat.Prime 509 := by norm_num

theorem pr_521 : Nat.Prime 521 := by norm_num

theorem pr_523 : Nat.Prime 523 := by norm_num

theorem pr_557 : Nat.Prime 557 := by norm_num

theorem pr_563 : Nat.Prime 563 := by norm_num

theorem pr_587 : Nat.Prime 587 := by norm_num

theorem pr_599 : Nat.Prime 599 := by norm_num

theorem pr_601 : Nat.Prime 601 := by norm_num

theorem pr_607 : Nat.Prime 607 := by norm_num

theorem pr_613 : Nat.Prime 613 := by norm_num

theorem pr_617 : Nat.Prime 617 := by norm_num

theorem pr_619 : Nat.Prime 619 := by norm_num

theorem pr_631 : Nat.Prime 631 := by norm_num

theorem pr_643 : Nat.Prime 643 := by norm_num

theorem pr_653 : Nat.Prime 653 := by norm_num

theorem pr_659 : Nat.Prime 659 := by norm_num

theorem pr_677 : Nat.Prime 677 := by norm_num

theorem pr_709 : Nat.Prime 709 := by norm_num

theorem pr_743 : Nat.Prime 743 := by norm_num

theorem pr_757 : Nat.Prime 757 := by norm_num

theorem pr_761 : Nat.Prime 761 := by norm_num

theorem pr_787 : Nat.Prime 787 := by norm_num

theorem pr_797 : Nat.Prime 797 := by norm_num

theorem pr_809 : Nat.Prime 809 := by norm_num

theorem pr_829 : Nat.Prime 829 := by norm_num

theorem pr_839 : Nat.Prime 839 := by norm_num

theorem pr_863 : Nat.Prime 863 := by norm_num

theorem pr_877 : Nat.Prime 877 := by norm_num

theorem pr_881 : Nat.Prime 881 := by norm_num

theorem pr_887 : Nat.Prime 887 := by norm_num

theorem pr_907 : Nat.Prime 907 := by norm_num

theorem pr_919 : Nat.Prime 919 := by norm_num

theorem pr_929 : Nat.Prime 929 := by norm_num

theorem pr_983 : Nat.Prime 983 := by norm_num

theorem pr_991 : Nat.Prime 991 := by norm_num

theorem pr_997 : Nat.Prime 997 := by norm_num

theorem pr_1013 : Nat.Prime 1013 := by norm_num

theorem pr_1019 : Nat.Prime 1019 := by norm_num

theorem pr_1031 : Nat.Prime 1031 := by norm_num

theorem pr_1051 : Nat.Prime 1051 := by norm_num

theorem pr_1061 : Nat.Prime 1061 := by norm_num

theorem pr_1069 : Nat.Prime 1069 := by norm_num

theorem pr_1093 : Nat.Prime 1093 := by norm_num

theorem pr_1129 : Nat.Prime 1129 := by norm_num

theorem pr_1151 : Nat.Prime 1151 := by norm_num

theorem pr_1163 : Nat.Prime 1163 := by norm_num

theorem pr_1187 : Nat.Prime 1187 := by norm_num

theorem pr_1201 : Nat.Prime 1201 := by norm_num

theorem pr_1213 : Nat.Prime 1213 := by norm_num

theorem pr_1231 : Nat.Prime 1231 := by norm_num

theorem pr_1249 : Nat.Prime 1249 := by norm_num

theorem pr_1277 : Nat.Prime 1277 := by norm_num

theorem pr_1291 : Nat.Prime 1291 := by norm_num

theorem pr_1303 : Nat.Prime 1303 := by norm_num

theorem pr_1321 : Nat.Prime 1321 := by norm_num

theorem pr_1327 : Nat.Prime 1327 := by norm_num

theorem pr_1373 : Nat.Prime 1373 := by norm_num

theorem pr_1381 : Nat.Prime 1381 := by norm_num

theorem pr_1399 : Nat.Prime 1399 := by norm_num

theorem pr_1423 : Nat.Prime 1423 := by norm_num

theorem pr_1439 : Nat.Prime 1439 := by norm_num

theorem pr_1447 : Nat.Prime 1447 := by norm_num

theorem pr_1489 : Nat.Prime 1489 := by norm_num

theorem pr_1523 : Nat.Prime 1523 := by norm_num

theorem pr_1579 : Nat.Prime 1579 := by norm_num

theorem pr_1601 : Nat.Prime 1601 := by norm_num

theorem pr_1627 : Nat.Prime 1627 := by norm_num

theorem pr_1663 : Nat.Prime 1663 := by norm_num

theorem pr_1693 : Nat.Prime 1693 := by norm_num

theorem pr_1699 : Nat.Prime 1699 := by norm_num

theorem pr_1777 : Nat.Prime 1777 := by norm_num

theorem pr_1847 : Nat.Prime 1847 := by norm_num

theorem pr_1933 : Nat.Prime 1933 := by norm_num

theorem pr_1951 : Nat.Prime 1951 := by norm_num

theorem pr_1987 : Nat.Prime 1987 := by norm_num

theorem pr_1997 : Nat.Prime 1997 := by norm_num

theorem pr_1999 : Nat.Prime 1999 := by norm_num

theorem pr_2003 : Nat.Prime 2003 := by norm_num

theorem pr_2069 : Nat.Prime 2069 := by norm_num

theorem pr_2239 : Nat.Prime 2239 := by norm_num

theorem pr_2243 : Nat.Prime 2243 := by norm_num

theorem pr_2267 : Nat.Prime 2267 := by norm_num

theorem pr_2287 : Nat.Prime 2287 := by norm_num

theorem pr_2293 : Nat.Prime 2293 := by norm_num

theorem pr_2309 : Nat.Prime 2309 := by norm_num

theorem pr_2347 : Nat.Prime 2347 := by norm_num

theorem pr_2351 : Nat.Prime 2351 := by norm_num

theorem pr_2357 : Nat.Prime 2357 := by norm_num

theorem pr_2383 : Nat.Prime 2383 := by norm_num

theorem pr_2437 : Nat.Prime 2437 := by norm_num

theorem pr_2447 : Nat.Prime 2447 := by norm_num

theorem pr_2617 : Nat.Prime 2617 := by norm_num

theorem pr_2621 : Nat.Prime 2621 := by norm_num

theorem pr_2647 : Nat.Prime 2647 := by norm_num

theorem pr_2683 : Nat.Prime 2683 := by norm_num

theorem pr_2689 : Nat.Prime 2689 := by norm_num

theorem pr_2699 : Nat.Prime 2699 := by norm_num

theorem pr_2741 : Nat.Prime 2741 := by norm_num

theorem pr_2767 : Nat.Prime 2767 := by norm_num

theorem pr_2833 : Nat.Prime 2833 := by norm_num

theorem pr_2837 : Nat.Prime 2837 := by norm_num

theorem pr_2851 : Nat.Prime 2851 := by norm_num

theorem pr_2999 : Nat.Prime 2999 := by norm_num

theorem pr_3001 : Nat.Prime 3001 := by norm_num

theorem pr_3061 : Nat.Prime 3061 := by norm_num

theorem pr_3089 : Nat.Prime 3089 := by norm_num

theorem pr_3121 : Nat.Prime 3121 := by norm_num

theorem pr_3137 : Nat.Prime 3137 := by norm_num

theorem pr_3187 : Nat.Prime 3187 := by norm_num

theorem pr_3203 : Nat.Prime 3203 := by norm_num

theorem pr_3221 : Nat.Prime 3221 := by norm_num

theorem pr_3253 : Nat.Prime 3253 := by norm_num

theorem pr_3257 : Nat.Prime 3257 := by norm_num

theorem pr_3319 : Nat.Prime 3319 := by norm_num

theorem pr_3331 : Nat.Prime 3331 := by norm_num

theorem pr_3347 : Nat.Prime 3347 := by norm_num

theorem pr_3391 : Nat.Prime 3391 := by norm_num

theorem pr_3449 : Nat.Prime 3449 := by norm_num

theorem pr_3529 : Nat.Prime 3529 := by norm_num

theorem pr_3581 : Nat.Prime 3581 := by norm_num

theorem pr_3607 : Nat.Prime 3607 := by norm_num

theorem pr_3697 : Nat.Prime 3697 := by norm_num

theorem pr_3719 : Nat.Prime 3719 := by norm_num

theorem pr_3733 : Nat.Prime 3733 := by norm_num

theorem pr_4021 : Nat.Prime 4021 := by norm_num

theorem pr_4211 : Nat.Prime 4211 := by norm_num

theorem pr_4219 : Nat.Prime 4219 := by norm_num

theorem pr_4229 : Nat.Prime 4229 := by norm_num

theorem pr_4259 : Nat.Prime 4259 := by norm_num

theorem pr_4271 : Nat.Prime 4271 := by norm_num

theorem pr_4339 : Nat.Prime 4339 := by norm_num

theorem pr_4349 : Nat.Prime 4349 := by norm_num

theorem pr_4423 : Nat.Prime 4423 := by norm_num

theorem pr_4441 : Nat.Prime 4441 := by norm_num

theorem pr_4481 : Nat.Prime 4481 := by norm_num

theorem pr_4493 : Nat.Prime 4493 := by norm_num

theorem pr_4507 : Nat.Prime 4507 := by norm_num

theorem pr_4549 : Nat.Prime 4549 := by norm_num

theorem pr_4583 : Nat.Prime 4583 := by norm_num

theorem pr_4639 : Nat.Prime 4639 := by norm_num

theorem pr_4663 : Nat.Prime 4663 := by norm_num

theorem pr_4703 : Nat.Prime 4703 := by norm_num

theorem pr_4729 : Nat.Prime 4729 := by norm_num

theorem pr_4909 : Nat.Prime 4909 := by norm_num

theorem pr_4993 : Nat.Prime 4993 := by norm_num

theorem pr_5167 : Nat.Prime 5167 := by norm_num

theorem pr_5273 : Nat.Prime 5273 := by norm_num

theorem pr_5309 : Nat.Prime 5309 := by norm_num

theorem pr_5347 : Nat.Prime 5347 := by norm_num

theorem pr_5393 : Nat.Prime 5393 := by norm_num

theorem pr_5443 : Nat.Prime 5443 := by norm_num

theorem pr_5623 : Nat.Prime 5623 := by norm_num

theorem pr_5651 : Nat.Prime 5651 := by norm_num

theorem pr_5657 : Nat.Prime 5657 := by norm_num

theorem pr_5843 : Nat.Prime 5843 := by norm_num

theorem pr_5849 : Nat.Prime 5849 := by norm_num

theorem pr_5867 : Nat.Prime 5867 := by norm_num

theorem pr_5869 : Nat.Prime 5869 := by norm_num

theorem pr_5927 : Nat.Prime 5927 := by norm_num

theorem pr_6043 : Nat.Prime 6043 := by norm_num

theorem pr_6047 : Nat.Prime 6047 := by norm_num

theorem pr_6089 : Nat.Prime 6089 := by norm_num

theorem pr_6143 : Nat.Prime 6143 := by norm_num

theorem pr_6277 : Nat.Prime 6277 := by norm_num

theorem pr_6367 : Nat.Prime 6367 := by norm_num

theorem pr_6451 : Nat.Prime 6451 := by norm_num

theorem pr_6481 : Nat.Prime 6481 := by norm_num

theorem pr_6827 : Nat.Prime 6827 := by norm_num

theorem pr_6829 : Nat.Prime 6829 := by norm_num

theorem pr_6833 : Nat.Prime 6833 := by norm_num

theorem pr_6947 : Nat.Prime 6947 := by norm_num

theorem pr_7103 : Nat.Prime 7103 := by norm_num

theorem pr_7253 : Nat.Prime 7253 := by norm_num

theorem pr_7603 : Nat.Prime 7603 := by norm_num

theorem pr_7687 : Nat.Prime 7687 := by norm_num

theorem pr_7753 : Nat.Prime 7753 := by norm_num

theorem pr_7823 : Nat.Prime 7823 := by norm_num

theorem pr_8053 : Nat.Prime 8053 := by norm_num

theorem pr_8111 : Nat.Prime 8111 := by norm_num

theorem pr_8191 : Nat.Prime 8191 := by norm_num

theorem pr_8237 : Nat.Prime 8237 := by norm_num

theorem pr_8287 : Nat.Prime 8287 := by norm_num

theorem pr_8369 : Nat.Prime 8369 := by norm_num

theorem pr_8663 : Nat.Prime 8663 := by norm_num

theorem pr_9221 : Nat.Prime 9221 := by norm_num

theorem pr_9311 : Nat.Prime 9311 := by norm_num

theorem pr_9551 : Nat.Prime 9551 := by norm_num

theorem pr_9791 : Nat.Prime 9791 := by norm_num

theorem pr_9929 : Nat.Prime 9929 := by norm_num

theorem pr_10427 : Nat.Prime 10427 :=
  lucas_cert 10427 2 2 [2, 13, 401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10501 : Nat.Prime 10501 :=
  lucas_cert 10501 2 2 [2, 2, 3, 5, 5, 5, 7]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_7])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10771 : Nat.Prime 10771 :=
  lucas_cert 10771 3 2 [2, 3, 5, 359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11159 : Nat.Prime 11159 :=
  lucas_cert 11159 7 2 [2, 7, 797]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_797])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11821 : Nat.Prime 11821 :=
  lucas_cert 11821 2 2 [2, 2, 3, 5, 197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11927 : Nat.Prime 11927 :=
  lucas_cert 11927 5 2 [2, 67, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_67, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11939 : Nat.Prime 11939 :=
  lucas_cert 11939 2 2 [2, 47, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_47, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12007 : Nat.Prime 12007 :=
  lucas_cert 12007 13 2 [2, 3, 3, 23, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_23, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12457 : Nat.Prime 12457 :=
  lucas_cert 12457 10 2 [2, 2, 2, 3, 3, 173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12671 : Nat.Prime 12671 :=
  lucas_cert 12671 14 2 [2, 5, 7, 181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13457 : Nat.Prime 13457 :=
  lucas_cert 13457 3 2 [2, 2, 2, 2, 29, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_29, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13807 : Nat.Prime 13807 :=
  lucas_cert 13807 5 2 [2, 3, 3, 13, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14437 : Nat.Prime 14437 :=
  lucas_cert 14437 5 2 [2, 2, 3, 3, 401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14683 : Nat.Prime 14683 :=
  lucas_cert 14683 3 2 [2, 3, 2447]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2447])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15139 : Nat.Prime 15139 :=
  lucas_cert 15139 2 2 [2, 3, 3, 29, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_29, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15973 : Nat.Prime 15973 :=
  lucas_cert 15973 7 2 [2, 2, 3, 11, 11, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_11, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16183 : Nat.Prime 16183 :=
  lucas_cert 16183 3 2 [2, 3, 3, 29, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_29, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16223 : Nat.Prime 16223 :=
  lucas_cert 16223 5 2 [2, 8111]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_8111])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16381 : Nat.Prime 16381 :=
  lucas_cert 16381 2 2 [2, 2, 3, 3, 5, 7, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_7, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17293 : Nat.Prime 17293 :=
  lucas_cert 17293 7 2 [2, 2, 3, 11, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17327 : Nat.Prime 17327 :=
  lucas_cert 17327 5 2 [2, 8663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_8663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17681 : Nat.Prime 17681 :=
  lucas_cert 17681 3 2 [2, 2, 2, 2, 5, 13, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_13, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18043 : Nat.Prime 18043 :=
  lucas_cert 18043 2 2 [2, 3, 31, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18443 : Nat.Prime 18443 :=
  lucas_cert 18443 2 2 [2, 9221]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_9221])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19973 : Nat.Prime 19973 :=
  lucas_cert 19973 2 2 [2, 2, 4993]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_4993])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20023 : Nat.Prime 20023 :=
  lucas_cert 20023 3 2 [2, 3, 47, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_47, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20441 : Nat.Prime 20441 :=
  lucas_cert 20441 3 2 [2, 2, 2, 5, 7, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_7, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21601 : Nat.Prime 21601 :=
  lucas_cert 21601 7 2 [2, 2, 2, 2, 2, 3, 3, 3, 5, 5]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_5])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21757 : Nat.Prime 21757 :=
  lucas_cert 21757 5 2 [2, 2, 3, 7, 7, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_7, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21961 : Nat.Prime 21961 :=
  lucas_cert 21961 17 2 [2, 2, 2, 3, 3, 5, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22133 : Nat.Prime 22133 :=
  lucas_cert 22133 2 2 [2, 2, 11, 503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22291 : Nat.Prime 22291 :=
  lucas_cert 22291 3 2 [2, 3, 5, 743]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_743])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23887 : Nat.Prime 23887 :=
  lucas_cert 23887 3 2 [2, 3, 3, 1327]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1327])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25469 : Nat.Prime 25469 :=
  lucas_cert 25469 2 2 [2, 2, 6367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_6367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25819 : Nat.Prime 25819 :=
  lucas_cert 25819 3 2 [2, 3, 13, 331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26053 : Nat.Prime 26053 :=
  lucas_cert 26053 2 2 [2, 2, 3, 13, 167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_13, pr_167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26713 : Nat.Prime 26713 :=
  lucas_cert 26713 10 2 [2, 2, 2, 3, 3, 7, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26777 : Nat.Prime 26777 :=
  lucas_cert 26777 3 2 [2, 2, 2, 3347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26833 : Nat.Prime 26833 :=
  lucas_cert 26833 5 2 [2, 2, 2, 2, 3, 13, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_13, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28621 : Nat.Prime 28621 :=
  lucas_cert 28621 13 2 [2, 2, 3, 3, 3, 5, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28909 : Nat.Prime 28909 :=
  lucas_cert 28909 2 2 [2, 2, 3, 3, 11, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_11, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29389 : Nat.Prime 29389 :=
  lucas_cert 29389 2 2 [2, 2, 3, 31, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_31, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29527 : Nat.Prime 29527 :=
  lucas_cert 29527 3 2 [2, 3, 7, 19, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_19, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29633 : Nat.Prime 29633 :=
  lucas_cert 29633 3 2 [2, 2, 2, 2, 2, 2, 463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29753 : Nat.Prime 29753 :=
  lucas_cert 29753 3 2 [2, 2, 2, 3719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31267 : Nat.Prime 31267 :=
  lucas_cert 31267 2 2 [2, 3, 3, 3, 3, 193]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_193])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31793 : Nat.Prime 31793 :=
  lucas_cert 31793 3 2 [2, 2, 2, 2, 1987]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_1987])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33149 : Nat.Prime 33149 :=
  lucas_cert 33149 2 2 [2, 2, 8287]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_8287])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33749 : Nat.Prime 33749 :=
  lucas_cert 33749 2 2 [2, 2, 11, 13, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_13, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37357 : Nat.Prime 37357 :=
  lucas_cert 37357 6 2 [2, 2, 3, 11, 283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38653 : Nat.Prime 38653 :=
  lucas_cert 38653 2 2 [2, 2, 3, 3221]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3221])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40883 : Nat.Prime 40883 :=
  lucas_cert 40883 2 2 [2, 20441]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_20441])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41491 : Nat.Prime 41491 :=
  lucas_cert 41491 13 2 [2, 3, 3, 5, 461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42571 : Nat.Prime 42571 :=
  lucas_cert 42571 2 2 [2, 3, 3, 5, 11, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_11, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42979 : Nat.Prime 42979 :=
  lucas_cert 42979 3 2 [2, 3, 13, 19, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_19, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45329 : Nat.Prime 45329 :=
  lucas_cert 45329 3 2 [2, 2, 2, 2, 2833]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2833])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48023 : Nat.Prime 48023 :=
  lucas_cert 48023 5 2 [2, 13, 1847]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_1847])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48029 : Nat.Prime 48029 :=
  lucas_cert 48029 2 2 [2, 2, 12007]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_12007])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48731 : Nat.Prime 48731 :=
  lucas_cert 48731 6 2 [2, 5, 11, 443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48761 : Nat.Prime 48761 :=
  lucas_cert 48761 3 2 [2, 2, 2, 5, 23, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_23, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48817 : Nat.Prime 48817 :=
  lucas_cert 48817 5 2 [2, 2, 2, 2, 3, 3, 3, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52859 : Nat.Prime 52859 :=
  lucas_cert 52859 6 2 [2, 13, 19, 107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_19, pr_107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54539 : Nat.Prime 54539 :=
  lucas_cert 54539 2 2 [2, 11, 37, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_37, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55229 : Nat.Prime 55229 :=
  lucas_cert 55229 2 2 [2, 2, 13807]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13807])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_56437 : Nat.Prime 56437 :=
  lucas_cert 56437 2 2 [2, 2, 3, 4703]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_4703])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57223 : Nat.Prime 57223 :=
  lucas_cert 57223 3 2 [2, 3, 3, 11, 17, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_17, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58171 : Nat.Prime 58171 :=
  lucas_cert 58171 2 2 [2, 3, 5, 7, 277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_59743 : Nat.Prime 59743 :=
  lucas_cert 59743 3 2 [2, 3, 3, 3319]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3319])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61141 : Nat.Prime 61141 :=
  lucas_cert 61141 6 2 [2, 2, 3, 5, 1019]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_1019])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61781 : Nat.Prime 61781 :=
  lucas_cert 61781 2 2 [2, 2, 5, 3089]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_3089])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65111 : Nat.Prime 65111 :=
  lucas_cert 65111 7 2 [2, 5, 17, 383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65899 : Nat.Prime 65899 :=
  lucas_cert 65899 3 3 [2, 3, 3, 7, 523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67499 : Nat.Prime 67499 :=
  lucas_cert 67499 2 3 [2, 33749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_33749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68729 : Nat.Prime 68729 :=
  lucas_cert 68729 3 3 [2, 2, 2, 11, 11, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_11, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_69427 : Nat.Prime 69427 :=
  lucas_cert 69427 2 3 [2, 3, 3, 7, 19, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_19, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71023 : Nat.Prime 71023 :=
  lucas_cert 71023 6 3 [2, 3, 7, 19, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_19, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_75277 : Nat.Prime 75277 :=
  lucas_cert 75277 2 3 [2, 2, 3, 3, 3, 17, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_17, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_82241 : Nat.Prime 82241 :=
  lucas_cert 82241 3 3 [2, 2, 2, 2, 2, 2, 5, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_83417 : Nat.Prime 83417 :=
  lucas_cert 83417 3 3 [2, 2, 2, 10427]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_10427])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_85081 : Nat.Prime 85081 :=
  lucas_cert 85081 7 3 [2, 2, 2, 3, 5, 709]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_709])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_85853 : Nat.Prime 85853 :=
  lucas_cert 85853 2 3 [2, 2, 13, 13, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_13, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_89137 : Nat.Prime 89137 :=
  lucas_cert 89137 5 3 [2, 2, 2, 2, 3, 3, 619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_89237 : Nat.Prime 89237 :=
  lucas_cert 89237 2 3 [2, 2, 7, 3187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_3187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_93497 : Nat.Prime 93497 :=
  lucas_cert 93497 3 3 [2, 2, 2, 13, 29, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_29, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_94961 : Nat.Prime 94961 :=
  lucas_cert 94961 3 3 [2, 2, 2, 2, 5, 1187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_1187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_95327 : Nat.Prime 95327 :=
  lucas_cert 95327 5 3 [2, 7, 11, 619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_99611 : Nat.Prime 99611 :=
  lucas_cert 99611 2 3 [2, 5, 7, 1423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_1423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_102217 : Nat.Prime 102217 :=
  lucas_cert 102217 5 3 [2, 2, 2, 3, 4259]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_4259])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106853 : Nat.Prime 106853 :=
  lucas_cert 106853 2 3 [2, 2, 26713]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_26713])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_110459 : Nat.Prime 110459 :=
  lucas_cert 110459 2 3 [2, 55229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_55229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_111733 : Nat.Prime 111733 :=
  lucas_cert 111733 2 3 [2, 2, 3, 9311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_9311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_113021 : Nat.Prime 113021 :=
  lucas_cert 113021 2 3 [2, 2, 5, 5651]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5651])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_116981 : Nat.Prime 116981 :=
  lucas_cert 116981 2 3 [2, 2, 5, 5849]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5849])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_117787 : Nat.Prime 117787 :=
  lucas_cert 117787 13 3 [2, 3, 67, 293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_67, pr_293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_118681 : Nat.Prime 118681 :=
  lucas_cert 118681 14 3 [2, 2, 2, 3, 5, 23, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_23, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_118891 : Nat.Prime 118891 :=
  lucas_cert 118891 10 3 [2, 3, 3, 5, 1321]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_1321])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_134999 : Nat.Prime 134999 :=
  lucas_cert 134999 7 3 [2, 67499]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_67499])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_138251 : Nat.Prime 138251 :=
  lucas_cert 138251 2 3 [2, 5, 5, 5, 7, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_7, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_147083 : Nat.Prime 147083 :=
  lucas_cert 147083 2 3 [2, 13, 5657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_5657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_152839 : Nat.Prime 152839 :=
  lucas_cert 152839 3 3 [2, 3, 3, 7, 1213]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_1213])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_153701 : Nat.Prime 153701 :=
  lucas_cert 153701 3 3 [2, 2, 5, 5, 29, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_29, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_156319 : Nat.Prime 156319 :=
  lucas_cert 156319 3 3 [2, 3, 26053]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_26053])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_161947 : Nat.Prime 161947 :=
  lucas_cert 161947 2 3 [2, 3, 3, 3, 2999]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_2999])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_169649 : Nat.Prime 169649 :=
  lucas_cert 169649 3 3 [2, 2, 2, 2, 23, 461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_23, pr_461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_175493 : Nat.Prime 175493 :=
  lucas_cert 175493 2 3 [2, 2, 73, 601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_73, pr_601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_187171 : Nat.Prime 187171 :=
  lucas_cert 187171 22 3 [2, 3, 5, 17, 367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_194867 : Nat.Prime 194867 :=
  lucas_cert 194867 5 3 [2, 7, 31, 449]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_31, pr_449])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_199753 : Nat.Prime 199753 :=
  lucas_cert 199753 13 3 [2, 2, 2, 3, 7, 29, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_29, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_203461 : Nat.Prime 203461 :=
  lucas_cert 203461 7 3 [2, 2, 3, 5, 3391]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_3391])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_206911 : Nat.Prime 206911 :=
  lucas_cert 206911 3 3 [2, 3, 3, 5, 11, 11, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_11, pr_11, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_207061 : Nat.Prime 207061 :=
  lucas_cert 207061 2 3 [2, 2, 3, 5, 7, 17, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_7, pr_17, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_209987 : Nat.Prime 209987 :=
  lucas_cert 209987 2 3 [2, 7, 53, 283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_53, pr_283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_221317 : Nat.Prime 221317 :=
  lucas_cert 221317 5 3 [2, 2, 3, 18443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_18443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_225749 : Nat.Prime 225749 :=
  lucas_cert 225749 2 3 [2, 2, 56437]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_56437])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_227827 : Nat.Prime 227827 :=
  lucas_cert 227827 2 3 [2, 3, 3, 3, 4219]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_4219])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_232013 : Nat.Prime 232013 :=
  lucas_cert 232013 2 3 [2, 2, 11, 5273]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_5273])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_232187 : Nat.Prime 232187 :=
  lucas_cert 232187 2 3 [2, 17, 6829]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_6829])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_232417 : Nat.Prime 232417 :=
  lucas_cert 232417 5 3 [2, 2, 2, 2, 2, 3, 3, 3, 269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_237877 : Nat.Prime 237877 :=
  lucas_cert 237877 2 3 [2, 2, 3, 43, 461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_43, pr_461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_274817 : Nat.Prime 274817 :=
  lucas_cert 274817 3 3 [2, 2, 2, 2, 2, 2, 2, 19, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_19, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_290473 : Nat.Prime 290473 :=
  lucas_cert 290473 5 3 [2, 2, 2, 3, 7, 7, 13, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_13, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_294479 : Nat.Prime 294479 :=
  lucas_cert 294479 11 3 [2, 113, 1303]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_113, pr_1303])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_294887 : Nat.Prime 294887 :=
  lucas_cert 294887 5 3 [2, 283, 521]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_283, pr_521])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_303643 : Nat.Prime 303643 :=
  lucas_cert 303643 2 3 [2, 3, 3, 3, 5623]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5623])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_309131 : Nat.Prime 309131 :=
  lucas_cert 309131 2 3 [2, 5, 19, 1627]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_19, pr_1627])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_340897 : Nat.Prime 340897 :=
  lucas_cert 340897 5 3 [2, 2, 2, 2, 2, 3, 53, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_53, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_346393 : Nat.Prime 346393 :=
  lucas_cert 346393 5 3 [2, 2, 2, 3, 3, 17, 283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_17, pr_283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_421313 : Nat.Prime 421313 :=
  lucas_cert 421313 3 3 [2, 2, 2, 2, 2, 2, 29, 227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_29, pr_227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_438941 : Nat.Prime 438941 :=
  lucas_cert 438941 3 3 [2, 2, 5, 17, 1291]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_17, pr_1291])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_451499 : Nat.Prime 451499 :=
  lucas_cert 451499 2 3 [2, 225749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_225749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_466027 : Nat.Prime 466027 :=
  lucas_cert 466027 2 3 [2, 3, 11, 23, 307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_23, pr_307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_502141 : Nat.Prime 502141 :=
  lucas_cert 502141 6 3 [2, 2, 3, 5, 8369]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_8369])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_515887 : Nat.Prime 515887 :=
  lucas_cert 515887 6 3 [2, 3, 7, 71, 173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_71, pr_173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_516701 : Nat.Prime 516701 :=
  lucas_cert 516701 3 3 [2, 2, 5, 5, 5167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_5167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_548791 : Nat.Prime 548791 :=
  lucas_cert 548791 3 3 [2, 3, 5, 11, 1663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_11, pr_1663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_594023 : Nat.Prime 594023 :=
  lucas_cert 594023 5 3 [2, 11, 13, 31, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_13, pr_31, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_620239 : Nat.Prime 620239 :=
  lucas_cert 620239 7 3 [2, 3, 167, 619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_167, pr_619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_631859 : Nat.Prime 631859 :=
  lucas_cert 631859 2 3 [2, 97, 3257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_97, pr_3257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_636919 : Nat.Prime 636919 :=
  lucas_cert 636919 12 3 [2, 3, 19, 37, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_37, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_658991 : Nat.Prime 658991 :=
  lucas_cert 658991 7 3 [2, 5, 65899]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_65899])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_672779 : Nat.Prime 672779 :=
  lucas_cert 672779 2 3 [2, 43, 7823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_43, pr_7823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_715621 : Nat.Prime 715621 :=
  lucas_cert 715621 10 3 [2, 2, 3, 5, 11927]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_11927])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_718931 : Nat.Prime 718931 :=
  lucas_cert 718931 6 3 [2, 5, 17, 4229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_4229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_747977 : Nat.Prime 747977 :=
  lucas_cert 747977 3 3 [2, 2, 2, 93497]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_93497])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_842627 : Nat.Prime 842627 :=
  lucas_cert 842627 2 3 [2, 421313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_421313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_861589 : Nat.Prime 861589 :=
  lucas_cert 861589 2 3 [2, 2, 3, 3, 7, 13, 263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_7, pr_13, pr_263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_921989 : Nat.Prime 921989 :=
  lucas_cert 921989 2 3 [2, 2, 53, 4349]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_53, pr_4349])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_956383 : Nat.Prime 956383 :=
  lucas_cert 956383 3 3 [2, 3, 7, 7, 3253]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_3253])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_983813 : Nat.Prime 983813 :=
  lucas_cert 983813 2 3 [2, 2, 419, 587]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_419, pr_587])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1017377 : Nat.Prime 1017377 :=
  lucas_cert 1017377 3 3 [2, 2, 2, 2, 2, 31793]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_31793])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1020157 : Nat.Prime 1020157 :=
  lucas_cert 1020157 2 3 [2, 2, 3, 151, 563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_151, pr_563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1095859 : Nat.Prime 1095859 :=
  lucas_cert 1095859 3 3 [2, 3, 3, 23, 2647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_23, pr_2647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1146071 : Nat.Prime 1146071 :=
  lucas_cert 1146071 11 3 [2, 5, 31, 3697]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_31, pr_3697])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1156171 : Nat.Prime 1156171 :=
  lucas_cert 1156171 2 3 [2, 3, 5, 17, 2267]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_2267])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1178189 : Nat.Prime 1178189 :=
  lucas_cert 1178189 2 3 [2, 2, 11, 26777]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_26777])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1256303 : Nat.Prime 1256303 :=
  lucas_cert 1256303 5 3 [2, 449, 1399]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_449, pr_1399])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1485037 : Nat.Prime 1485037 :=
  lucas_cert 1485037 2 3 [2, 2, 3, 3, 7, 71, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_7, pr_71, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1490161 : Nat.Prime 1490161 :=
  lucas_cert 1490161 11 3 [2, 2, 2, 2, 3, 5, 7, 887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1529263 : Nat.Prime 1529263 :=
  lucas_cert 1529263 3 3 [2, 3, 3, 7, 53, 229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_53, pr_229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1642813 : Nat.Prime 1642813 :=
  lucas_cert 1642813 2 3 [2, 2, 3, 17, 8053]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_17, pr_8053])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1738157 : Nat.Prime 1738157 :=
  lucas_cert 1738157 3 3 [2, 2, 7, 23, 2699]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_23, pr_2699])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1768517 : Nat.Prime 1768517 :=
  lucas_cert 1768517 2 3 [2, 2, 23, 47, 409]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_47, pr_409])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1769323 : Nat.Prime 1769323 :=
  lucas_cert 1769323 2 3 [2, 3, 294887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_294887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1798001 : Nat.Prime 1798001 :=
  lucas_cert 1798001 3 3 [2, 2, 2, 2, 5, 5, 5, 29, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_5, pr_29, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1830343 : Nat.Prime 1830343 :=
  lucas_cert 1830343 6 3 [2, 3, 107, 2851]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_107, pr_2851])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1839907 : Nat.Prime 1839907 :=
  lucas_cert 1839907 2 3 [2, 3, 3, 102217]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_102217])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1855187 : Nat.Prime 1855187 :=
  lucas_cert 1855187 2 3 [2, 151, 6143]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_151, pr_6143])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2060473 : Nat.Prime 2060473 :=
  lucas_cert 2060473 5 3 [2, 2, 2, 3, 85853]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_85853])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2070611 : Nat.Prime 2070611 :=
  lucas_cert 2070611 2 3 [2, 5, 207061]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_207061])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2121989 : Nat.Prime 2121989 :=
  lucas_cert 2121989 2 3 [2, 2, 11, 29, 1663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_29, pr_1663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2216611 : Nat.Prime 2216611 :=
  lucas_cert 2216611 2 3 [2, 3, 3, 5, 11, 2239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_11, pr_2239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2246053 : Nat.Prime 2246053 :=
  lucas_cert 2246053 5 3 [2, 2, 3, 187171]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_187171])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2324171 : Nat.Prime 2324171 :=
  lucas_cert 2324171 2 3 [2, 5, 232417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_232417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2348539 : Nat.Prime 2348539 :=
  lucas_cert 2348539 3 3 [2, 3, 37, 71, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_37, pr_71, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2378771 : Nat.Prime 2378771 :=
  lucas_cert 2378771 2 3 [2, 5, 237877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_237877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2382269 : Nat.Prime 2382269 :=
  lucas_cert 2382269 11 3 [2, 2, 7, 85081]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_85081])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2482933 : Nat.Prime 2482933 :=
  lucas_cert 2482933 2 3 [2, 2, 3, 206911]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_206911])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2567923 : Nat.Prime 2567923 :=
  lucas_cert 2567923 3 3 [2, 3, 7, 61141]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_61141])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2608211 : Nat.Prime 2608211 :=
  lucas_cert 2608211 2 3 [2, 5, 11, 131, 181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_131, pr_181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2617873 : Nat.Prime 2617873 :=
  lucas_cert 2617873 7 3 [2, 2, 2, 2, 3, 54539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_54539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2765299 : Nat.Prime 2765299 :=
  lucas_cert 2765299 2 3 [2, 3, 19, 127, 191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_127, pr_191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2837017 : Nat.Prime 2837017 :=
  lucas_cert 2837017 15 3 [2, 2, 2, 3, 3, 7, 13, 433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_13, pr_433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2923651 : Nat.Prime 2923651 :=
  lucas_cert 2923651 2 3 [2, 3, 3, 5, 5, 73, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_73, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3038753 : Nat.Prime 3038753 :=
  lucas_cert 3038753 3 3 [2, 2, 2, 2, 2, 94961]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_94961])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3181951 : Nat.Prime 3181951 :=
  lucas_cert 3181951 3 3 [2, 3, 3, 3, 5, 5, 2357]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_5, pr_2357])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3301663 : Nat.Prime 3301663 :=
  lucas_cert 3301663 3 3 [2, 3, 7, 13, 6047]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_13, pr_6047])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3596003 : Nat.Prime 3596003 :=
  lucas_cert 3596003 2 3 [2, 1798001]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_1798001])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3740281 : Nat.Prime 3740281 :=
  lucas_cert 3740281 21 3 [2, 2, 2, 3, 5, 71, 439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_71, pr_439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3927823 : Nat.Prime 3927823 :=
  lucas_cert 3927823 3 3 [2, 3, 617, 1061]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_617, pr_1061])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4022101 : Nat.Prime 4022101 :=
  lucas_cert 4022101 2 3 [2, 2, 3, 3, 5, 5, 41, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_41, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4077547 : Nat.Prime 4077547 :=
  lucas_cert 4077547 5 3 [2, 3, 11, 61781]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_61781])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4319969 : Nat.Prime 4319969 :=
  lucas_cert 4319969 3 3 [2, 2, 2, 2, 2, 134999]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_134999])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4332851 : Nat.Prime 4332851 :=
  lucas_cert 4332851 6 3 [2, 5, 5, 193, 449]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_193, pr_449])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4480243 : Nat.Prime 4480243 :=
  lucas_cert 4480243 2 3 [2, 3, 13, 71, 809]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_71, pr_809])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4579067 : Nat.Prime 4579067 :=
  lucas_cert 4579067 2 3 [2, 491, 4663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_491, pr_4663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4643593 : Nat.Prime 4643593 :=
  lucas_cert 4643593 5 3 [2, 2, 2, 3, 191, 1013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_191, pr_1013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5022917 : Nat.Prime 5022917 :=
  lucas_cert 5022917 2 3 [2, 2, 19, 29, 43, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_29, pr_43, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5073421 : Nat.Prime 5073421 :=
  lucas_cert 5073421 10 3 [2, 2, 3, 5, 11, 7687]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_11, pr_7687])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5174431 : Nat.Prime 5174431 :=
  lucas_cert 5174431 6 3 [2, 3, 5, 173, 997]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_173, pr_997])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5417989 : Nat.Prime 5417989 :=
  lucas_cert 5417989 2 3 [2, 2, 3, 451499]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_451499])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5427907 : Nat.Prime 5427907 :=
  lucas_cert 5427907 3 3 [2, 3, 11, 82241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_82241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5450041 : Nat.Prime 5450041 :=
  lucas_cert 5450041 17 3 [2, 2, 2, 3, 3, 5, 15139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_15139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6103831 : Nat.Prime 6103831 :=
  lucas_cert 6103831 29 3 [2, 3, 5, 203461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_203461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7185253 : Nat.Prime 7185253 :=
  lucas_cert 7185253 2 3 [2, 2, 3, 37, 16183]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_37, pr_16183])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7359629 : Nat.Prime 7359629 :=
  lucas_cert 7359629 2 3 [2, 2, 1839907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1839907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7498703 : Nat.Prime 7498703 :=
  lucas_cert 7498703 5 3 [2, 131, 28621]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_131, pr_28621])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7702069 : Nat.Prime 7702069 :=
  lucas_cert 7702069 2 3 [2, 2, 3, 11, 19, 37, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_19, pr_37, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7824053 : Nat.Prime 7824053 :=
  lucas_cert 7824053 2 3 [2, 2, 197, 9929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_197, pr_9929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8369311 : Nat.Prime 8369311 :=
  lucas_cert 8369311 3 3 [2, 3, 5, 19, 14683]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_19, pr_14683])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8378407 : Nat.Prime 8378407 :=
  lucas_cert 8378407 5 3 [2, 3, 3, 191, 2437]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_191, pr_2437])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9362113 : Nat.Prime 9362113 :=
  lucas_cert 9362113 5 3 [2, 2, 2, 2, 2, 2, 3, 48761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_48761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13168231 : Nat.Prime 13168231 :=
  lucas_cert 13168231 6 3 [2, 3, 5, 438941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_438941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13466917 : Nat.Prime 13466917 :=
  lucas_cert 13466917 5 3 [2, 2, 3, 3, 83, 4507]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_83, pr_4507])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15648107 : Nat.Prime 15648107 :=
  lucas_cert 15648107 2 3 [2, 7824053]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_7824053])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21040427 : Nat.Prime 21040427 :=
  lucas_cert 21040427 5 4 [2, 11, 956383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_956383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24465283 : Nat.Prime 24465283 :=
  lucas_cert 24465283 3 4 [2, 3, 4077547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_4077547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25972619 : Nat.Prime 25972619 :=
  lucas_cert 25972619 2 4 [2, 7, 1855187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_1855187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27319379 : Nat.Prime 27319379 :=
  lucas_cert 27319379 2 4 [2, 19, 718931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_718931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29390981 : Nat.Prime 29390981 :=
  lucas_cert 29390981 10 4 [2, 2, 5, 47, 31267]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_47, pr_31267])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29594221 : Nat.Prime 29594221 :=
  lucas_cert 29594221 6 4 [2, 2, 3, 5, 71, 6947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_71, pr_6947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29699749 : Nat.Prime 29699749 :=
  lucas_cert 29699749 19 4 [2, 2, 3, 3, 13, 17, 3733]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_13, pr_17, pr_3733])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33756563 : Nat.Prime 33756563 :=
  lucas_cert 33756563 2 4 [2, 7, 311, 7753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_311, pr_7753])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36238481 : Nat.Prime 36238481 :=
  lucas_cert 36238481 3 4 [2, 2, 2, 2, 5, 431, 1051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_431, pr_1051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36933917 : Nat.Prime 36933917 :=
  lucas_cert 36933917 2 4 [2, 2, 47, 71, 2767]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_47, pr_71, pr_2767])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37490581 : Nat.Prime 37490581 :=
  lucas_cert 37490581 2 4 [2, 2, 3, 3, 3, 5, 69427]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_69427])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43031953 : Nat.Prime 43031953 :=
  lucas_cert 43031953 7 4 [2, 2, 2, 2, 3, 3, 3, 99611]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_99611])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50344043 : Nat.Prime 50344043 :=
  lucas_cert 50344043 2 4 [2, 7, 3596003]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_3596003])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52100077 : Nat.Prime 52100077 :=
  lucas_cert 52100077 2 4 [2, 2, 3, 7, 620239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_620239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62093173 : Nat.Prime 62093173 :=
  lucas_cert 62093173 2 4 [2, 2, 3, 5174431]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5174431])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65303531 : Nat.Prime 65303531 :=
  lucas_cert 65303531 2 4 [2, 5, 197, 33149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_197, pr_33149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67710199 : Nat.Prime 67710199 :=
  lucas_cert 67710199 6 4 [2, 3, 101, 111733]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_101, pr_111733])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_74005691 : Nat.Prime 74005691 :=
  lucas_cert 74005691 6 4 [2, 5, 11, 672779]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_672779])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_76097821 : Nat.Prime 76097821 :=
  lucas_cert 76097821 2 4 [2, 2, 3, 5, 613, 2069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_613, pr_2069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_76859369 : Nat.Prime 76859369 :=
  lucas_cert 76859369 3 4 [2, 2, 2, 431, 22291]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_431, pr_22291])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_87920023 : Nat.Prime 87920023 :=
  lucas_cert 87920023 3 4 [2, 3, 17, 599, 1439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_599, pr_1439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_97661297 : Nat.Prime 97661297 :=
  lucas_cert 97661297 3 4 [2, 2, 2, 2, 6103831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_6103831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_99721957 : Nat.Prime 99721957 :=
  lucas_cert 99721957 2 4 [2, 2, 3, 19, 37, 11821]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_19, pr_37, pr_11821])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_103426669 : Nat.Prime 103426669 :=
  lucas_cert 103426669 2 4 [2, 2, 3, 3, 199, 14437]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_199, pr_14437])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_104110607 : Nat.Prime 104110607 :=
  lucas_cert 104110607 5 4 [2, 283, 419, 439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_283, pr_419, pr_439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_116208551 : Nat.Prime 116208551 :=
  lucas_cert 116208551 7 4 [2, 5, 5, 2324171]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_2324171])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_124486553 : Nat.Prime 124486553 :=
  lucas_cert 124486553 3 4 [2, 2, 2, 523, 29753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_523, pr_29753])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_127527793 : Nat.Prime 127527793 :=
  lucas_cert 127527793 10 4 [2, 2, 2, 2, 3, 7, 7, 59, 919]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_59, pr_919])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_147192581 : Nat.Prime 147192581 :=
  lucas_cert 147192581 2 4 [2, 2, 5, 7359629]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7359629])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_214665587 : Nat.Prime 214665587 :=
  lucas_cert 214665587 2 4 [2, 41, 2617873]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_2617873])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_214980959 : Nat.Prime 214980959 :=
  lucas_cert 214980959 7 4 [2, 41, 61, 42979]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_61, pr_42979])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_284998723 : Nat.Prime 284998723 :=
  lucas_cert 284998723 3 4 [2, 3, 631, 75277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_631, pr_75277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_333013777 : Nat.Prime 333013777 :=
  lucas_cert 333013777 10 4 [2, 2, 2, 2, 3, 2621, 2647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_2621, pr_2647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_347300567 : Nat.Prime 347300567 :=
  lucas_cert 347300567 5 4 [2, 73, 2378771]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_73, pr_2378771])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_404440681 : Nat.Prime 404440681 :=
  lucas_cert 404440681 11 4 [2, 2, 2, 3, 5, 7, 467, 1031]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_467, pr_1031])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_405388831 : Nat.Prime 405388831 :=
  lucas_cert 405388831 12 4 [2, 3, 5, 7, 11, 175493]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_11, pr_175493])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_413706677 : Nat.Prime 413706677 :=
  lucas_cert 413706677 2 4 [2, 2, 103426669]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_103426669])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_427879367 : Nat.Prime 427879367 :=
  lucas_cert 427879367 5 4 [2, 3581, 59743]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3581, pr_59743])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_431277887 : Nat.Prime 431277887 :=
  lucas_cert 431277887 5 4 [2, 13, 2287, 7253]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_2287, pr_7253])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_448616627 : Nat.Prime 448616627 :=
  lucas_cert 448616627 2 4 [2, 2689, 83417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2689, pr_83417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_489333371 : Nat.Prime 489333371 :=
  lucas_cert 489333371 6 4 [2, 5, 443, 110459]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_443, pr_110459])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_558062249 : Nat.Prime 558062249 :=
  lucas_cert 558062249 3 4 [2, 2, 2, 23, 31, 227, 431]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_31, pr_227, pr_431])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_612494579 : Nat.Prime 612494579 :=
  lucas_cert 612494579 2 4 [2, 113, 227, 11939]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_113, pr_227, pr_11939])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_664810507 : Nat.Prime 664810507 :=
  lucas_cert 664810507 2 4 [2, 3, 3, 36933917]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_36933917])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_752105659 : Nat.Prime 752105659 :=
  lucas_cert 752105659 2 4 [2, 3, 23, 5450041]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_5450041])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_865188479 : Nat.Prime 865188479 :=
  lucas_cert 865188479 7 4 [2, 7, 11, 11, 41, 12457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_11, pr_41, pr_12457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_874220129 : Nat.Prime 874220129 :=
  lucas_cert 874220129 3 4 [2, 2, 2, 2, 2, 27319379]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_27319379])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_877977673 : Nat.Prime 877977673 :=
  lucas_cert 877977673 14 4 [2, 2, 2, 3, 11, 13, 47, 5443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_13, pr_47, pr_5443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_905056391 : Nat.Prime 905056391 :=
  lucas_cert 905056391 13 4 [2, 5, 7, 61, 79, 2683]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_61, pr_79, pr_2683])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1055053333 : Nat.Prime 1055053333 :=
  lucas_cert 1055053333 5 4 [2, 2, 3, 3, 23, 43, 29633]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_23, pr_43, pr_29633])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1080210017 : Nat.Prime 1080210017 :=
  lucas_cert 1080210017 3 4 [2, 2, 2, 2, 2, 33756563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_33756563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1088276971 : Nat.Prime 1088276971 :=
  lucas_cert 1088276971 3 4 [2, 3, 5, 11, 23, 127, 1129]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_11, pr_23, pr_127, pr_1129])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1495551991 : Nat.Prime 1495551991 :=
  lucas_cert 1495551991 13 4 [2, 3, 5, 3121, 15973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_3121, pr_15973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1555773389 : Nat.Prime 1555773389 :=
  lucas_cert 1555773389 2 4 [2, 2, 13, 103, 290473]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_103, pr_290473])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1790879417 : Nat.Prime 1790879417 :=
  lucas_cert 1790879417 3 4 [2, 2, 2, 17, 13168231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_13168231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2280659653 : Nat.Prime 2280659653 :=
  lucas_cert 2280659653 2 4 [2, 2, 3, 3, 3, 3, 991, 7103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_991, pr_7103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2284424383 : Nat.Prime 2284424383 :=
  lucas_cert 2284424383 3 4 [2, 3, 2351, 161947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2351, pr_161947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2613327581 : Nat.Prime 2613327581 :=
  lucas_cert 2613327581 2 4 [2, 2, 5, 43, 3038753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_43, pr_3038753])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3320480497 : Nat.Prime 3320480497 :=
  lucas_cert 3320480497 7 4 [2, 2, 2, 2, 3, 107, 149, 4339]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_107, pr_149, pr_4339])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3657240217 : Nat.Prime 3657240217 :=
  lucas_cert 3657240217 10 4 [2, 2, 2, 3, 3, 7, 1699, 4271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_1699, pr_4271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3800836967 : Nat.Prime 3800836967 :=
  lucas_cert 3800836967 5 4 [2, 8191, 232013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_8191, pr_232013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4346522111 : Nat.Prime 4346522111 :=
  lucas_cert 4346522111 7 5 [2, 5, 7, 62093173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_62093173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4642152737 : Nat.Prime 4642152737 :=
  lucas_cert 4642152737 3 5 [2, 2, 2, 2, 2, 13, 17, 431, 1523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_17, pr_431, pr_1523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5064016403 : Nat.Prime 5064016403 :=
  lucas_cert 5064016403 2 5 [2, 419, 1231, 4909]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_419, pr_1231, pr_4909])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5232713671 : Nat.Prime 5232713671 :=
  lucas_cert 5232713671 3 5 [2, 3, 3, 3, 5, 23, 842627]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_23, pr_842627])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5612260289 : Nat.Prime 5612260289 :=
  lucas_cert 5612260289 3 5 [2, 2, 2, 2, 2, 2, 439, 199753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_439, pr_199753])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5629669673 : Nat.Prime 5629669673 :=
  lucas_cert 5629669673 3 5 [2, 2, 2, 11, 3203, 19973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_3203, pr_19973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6150226529 : Nat.Prime 6150226529 :=
  lucas_cert 6150226529 3 5 [2, 2, 2, 2, 2, 197, 311, 3137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_197, pr_311, pr_3137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6381295537 : Nat.Prime 6381295537 :=
  lucas_cert 6381295537 5 5 [2, 2, 2, 2, 3, 7, 11, 23, 271, 277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_11, pr_23, pr_271, pr_277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7287083543 : Nat.Prime 7287083543 :=
  lucas_cert 7287083543 5 5 [2, 101, 163, 221317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_101, pr_163, pr_221317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9747631279 : Nat.Prime 9747631279 :=
  lucas_cert 9747631279 3 5 [2, 3, 3, 7, 11, 37, 67, 2837]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_11, pr_37, pr_67, pr_2837])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10757988251 : Nat.Prime 10757988251 :=
  lucas_cert 10757988251 2 5 [2, 5, 5, 5, 43031953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_43031953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12826620293 : Nat.Prime 12826620293 :=
  lucas_cert 12826620293 2 5 [2, 2, 17, 107, 131, 13457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_107, pr_131, pr_13457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13011712673 : Nat.Prime 13011712673 :=
  lucas_cert 13011712673 3 5 [2, 2, 2, 2, 2, 7, 5393, 10771]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_5393, pr_10771])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13608388207 : Nat.Prime 13608388207 :=
  lucas_cert 13608388207 3 5 [2, 3, 3, 3, 7, 131, 274817]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_131, pr_274817])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15055943531 : Nat.Prime 15055943531 :=
  lucas_cert 15055943531 2 5 [2, 5, 83, 317, 57223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_83, pr_317, pr_57223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15317422639 : Nat.Prime 15317422639 :=
  lucas_cert 15317422639 6 5 [2, 3, 7, 7, 52100077]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_52100077])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18885983617 : Nat.Prime 18885983617 :=
  lucas_cert 18885983617 15 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 401, 40883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_401, pr_40883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20725509613 : Nat.Prime 20725509613 :=
  lucas_cert 20725509613 5 5 [2, 2, 3, 1693, 1020157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1693, pr_1020157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28835582539 : Nat.Prime 28835582539 :=
  lucas_cert 28835582539 2 5 [2, 3, 7, 5869, 116981]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_5869, pr_116981])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43979741359 : Nat.Prime 43979741359 :=
  lucas_cert 43979741359 3 5 [2, 3, 7, 7, 227, 658991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_227, pr_658991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44230230379 : Nat.Prime 44230230379 :=
  lucas_cert 44230230379 2 5 [2, 3, 3, 19, 557, 232187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_19, pr_557, pr_232187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_46772359349 : Nat.Prime 46772359349 :=
  lucas_cert 46772359349 2 5 [2, 2, 11, 13, 149, 548791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_13, pr_149, pr_548791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_47192342467 : Nat.Prime 47192342467 :=
  lucas_cert 47192342467 2 5 [2, 3, 29, 379, 715621]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_29, pr_379, pr_715621])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_47529240749 : Nat.Prime 47529240749 :=
  lucas_cert 47529240749 2 5 [2, 2, 11, 1080210017]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_1080210017])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58607582861 : Nat.Prime 58607582861 :=
  lucas_cert 58607582861 2 5 [2, 2, 5, 1601, 1830343]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_1601, pr_1830343])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_60360548669 : Nat.Prime 60360548669 :=
  lucas_cert 60360548669 2 5 [2, 2, 7, 7, 7, 89, 653, 757]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_7, pr_7, pr_89, pr_653, pr_757])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67503324407 : Nat.Prime 67503324407 :=
  lucas_cert 67503324407 5 5 [2, 7, 643, 7498703]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_643, pr_7498703])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68454029117 : Nat.Prime 68454029117 :=
  lucas_cert 68454029117 2 5 [2, 2, 11, 1555773389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_1555773389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_74724338639 : Nat.Prime 74724338639 :=
  lucas_cert 74724338639 11 5 [2, 61, 612494579]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_61, pr_612494579])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78527789689 : Nat.Prime 78527789689 :=
  lucas_cert 78527789689 7 5 [2, 2, 2, 3, 431, 439, 17293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_431, pr_439, pr_17293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_88748467763 : Nat.Prime 88748467763 :=
  lucas_cert 88748467763 2 5 [2, 59, 752105659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_59, pr_752105659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_105226906639 : Nat.Prime 105226906639 :=
  lucas_cert 105226906639 6 5 [2, 3, 7, 29, 41, 47, 107, 419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_29, pr_41, pr_47, pr_107, pr_419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106385530709 : Nat.Prime 106385530709 :=
  lucas_cert 106385530709 2 5 [2, 2, 211, 743, 169649]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_211, pr_743, pr_169649])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_120507667913 : Nat.Prime 120507667913 :=
  lucas_cert 120507667913 3 5 [2, 2, 2, 509, 29594221]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_509, pr_29594221])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_227993805629 : Nat.Prime 227993805629 :=
  lucas_cert 227993805629 2 5 [2, 2, 10501, 5427907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_10501, pr_5427907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_428712361457 : Nat.Prime 428712361457 :=
  lucas_cert 428712361457 3 5 [2, 2, 2, 2, 18043, 1485037]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_18043, pr_1485037])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_479811502979 : Nat.Prime 479811502979 :=
  lucas_cert 479811502979 2 5 [2, 43, 53, 107, 983813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_43, pr_53, pr_107, pr_983813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_529216580017 : Nat.Prime 529216580017 :=
  lucas_cert 529216580017 5 5 [2, 2, 2, 2, 3, 3, 73, 50344043]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_73, pr_50344043])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_670448501003 : Nat.Prime 670448501003 :=
  lucas_cert 670448501003 2 5 [2, 7, 138251, 346393]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_138251, pr_346393])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_729219629819 : Nat.Prime 729219629819 :=
  lucas_cert 729219629819 2 5 [2, 1231, 4549, 65111]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_1231, pr_4549, pr_65111])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_766301643409 : Nat.Prime 766301643409 :=
  lucas_cert 766301643409 51 5 [2, 2, 2, 2, 3, 7, 2280659653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_2280659653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_856971565399 : Nat.Prime 856971565399 :=
  lucas_cert 856971565399 11 5 [2, 3, 3, 13, 157, 401, 58171]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_157, pr_401, pr_58171])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_934834432409 : Nat.Prime 934834432409 :=
  lucas_cert 934834432409 6 5 [2, 2, 2, 19, 6150226529]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_19, pr_6150226529])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1231432758053 : Nat.Prime 1231432758053 :=
  lucas_cert 1231432758053 2 6 [2, 2, 7, 43979741359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_43979741359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1438956518239 : Nat.Prime 1438956518239 :=
  lucas_cert 1438956518239 6 6 [2, 3, 3, 28909, 2765299]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_28909, pr_2765299])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1531250279731 : Nat.Prime 1531250279731 :=
  lucas_cert 1531250279731 2 6 [2, 3, 3, 5, 5347, 3181951]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5347, pr_3181951])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1807447391779 : Nat.Prime 1807447391779 :=
  lucas_cert 1807447391779 15 6 [2, 3, 7, 71, 313, 431, 4493]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_71, pr_313, pr_431, pr_4493])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2558606178467 : Nat.Prime 2558606178467 :=
  lucas_cert 2558606178467 2 6 [2, 13, 139, 677, 881, 1187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_139, pr_677, pr_881, pr_1187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2767931901673 : Nat.Prime 2767931901673 :=
  lucas_cert 2767931901673 10 6 [2, 2, 2, 3, 7, 2293, 7185253]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_2293, pr_7185253])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2981915853923 : Nat.Prime 2981915853923 :=
  lucas_cert 2981915853923 2 6 [2, 29, 163, 4441, 71023]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_163, pr_4441, pr_71023])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3670684622239 : Nat.Prime 3670684622239 :=
  lucas_cert 3670684622239 3 6 [2, 3, 307, 41491, 48029]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_307, pr_41491, pr_48029])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4480666067023 : Nat.Prime 4480666067023 :=
  lucas_cert 4480666067023 3 6 [2, 3, 337, 409, 5417989]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_337, pr_409, pr_5417989])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4701634847387 : Nat.Prime 4701634847387 :=
  lucas_cert 4701634847387 2 6 [2, 197, 523, 3001, 7603]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_197, pr_523, pr_3001, pr_7603])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5280673192079 : Nat.Prime 5280673192079 :=
  lucas_cert 5280673192079 17 6 [2, 2347, 9551, 117787]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2347, pr_9551, pr_117787])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6871197486841 : Nat.Prime 6871197486841 :=
  lucas_cert 6871197486841 59 6 [2, 2, 2, 3, 5, 449, 127527793]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_449, pr_127527793])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7435866757633 : Nat.Prime 7435866757633 :=
  lucas_cert 7435866757633 7 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 163, 29699749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_163, pr_29699749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9516097597199 : Nat.Prime 9516097597199 :=
  lucas_cert 9516097597199 7 6 [2, 17, 421, 664810507]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_421, pr_664810507])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10761543996601 : Nat.Prime 10761543996601 :=
  lucas_cert 10761543996601 13 6 [2, 2, 2, 3, 5, 5, 17, 1055053333]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_17, pr_1055053333])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11960288248829 : Nat.Prime 11960288248829 :=
  lucas_cert 11960288248829 2 6 [2, 2, 71, 479, 87920023]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_71, pr_479, pr_87920023])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12045706870643 : Nat.Prime 12045706870643 :=
  lucas_cert 12045706870643 2 6 [2, 1151, 5232713671]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_1151, pr_5232713671])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14308959888071 : Nat.Prime 14308959888071 :=
  lucas_cert 14308959888071 7 6 [2, 5, 152839, 9362113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_152839, pr_9362113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15258879997607 : Nat.Prime 15258879997607 :=
  lucas_cert 15258879997607 7 6 [2, 7, 83, 113, 116208551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_83, pr_113, pr_116208551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37452571239931 : Nat.Prime 37452571239931 :=
  lucas_cert 37452571239931 3 6 [2, 3, 5, 7, 7, 11, 211, 431, 25469]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_7, pr_11, pr_211, pr_431, pr_25469])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40684307930759 : Nat.Prime 40684307930759 :=
  lucas_cert 40684307930759 11 6 [2, 601, 22133, 1529263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_601, pr_22133, pr_1529263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42349187672899 : Nat.Prime 42349187672899 :=
  lucas_cert 42349187672899 2 6 [2, 3, 31, 45329, 5022917]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_45329, pr_5022917])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71440052131807 : Nat.Prime 71440052131807 :=
  lucas_cert 71440052131807 5 6 [2, 3, 23, 1277, 405388831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_1277, pr_405388831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_76025626689833 : Nat.Prime 76025626689833 :=
  lucas_cert 76025626689833 3 6 [2, 2, 2, 233, 409, 99721957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_233, pr_409, pr_99721957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106529539271161 : Nat.Prime 106529539271161 :=
  lucas_cert 106529539271161 11 6 [2, 2, 2, 3, 5, 303643, 2923651]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_303643, pr_2923651])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_127321491658223 : Nat.Prime 127321491658223 :=
  lucas_cert 127321491658223 5 6 [2, 167, 439, 491, 1768517]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_167, pr_439, pr_491, pr_1768517])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_139293614742043 : Nat.Prime 139293614742043 :=
  lucas_cert 139293614742043 2 6 [2, 3, 26833, 865188479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_26833, pr_865188479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_181966133515667 : Nat.Prime 181966133515667 :=
  lucas_cert 181966133515667 2 6 [2, 6043, 15055943531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_6043, pr_15055943531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_207818990653657 : Nat.Prime 207818990653657 :=
  lucas_cert 207818990653657 5 6 [2, 2, 2, 3, 443, 929, 21040427]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_443, pr_929, pr_21040427])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_291818547562979 : Nat.Prime 291818547562979 :=
  lucas_cert 291818547562979 2 7 [2, 20023, 7287083543]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_20023, pr_7287083543])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_443468578895527 : Nat.Prime 443468578895527 :=
  lucas_cert 443468578895527 3 7 [2, 3, 502141, 147192581]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_502141, pr_147192581])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_474654177455593 : Nat.Prime 474654177455593 :=
  lucas_cert 474654177455593 10 7 [2, 2, 2, 3, 17, 1069, 1088276971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_17, pr_1069, pr_1088276971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_614002928307599 : Nat.Prime 614002928307599 :=
  lucas_cert 614002928307599 17 7 [2, 421, 729219629819]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_421, pr_729219629819])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_903780021613921 : Nat.Prime 903780021613921 :=
  lucas_cert 903780021613921 31 7 [2, 2, 2, 2, 2, 3, 5, 11, 103, 419, 1447, 2741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_11, pr_103, pr_419, pr_1447, pr_2741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_918571486574663 : Nat.Prime 918571486574663 :=
  lucas_cert 918571486574663 5 7 [2, 31, 41, 26833, 13466917]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_31, pr_41, pr_26833, pr_13466917])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1206218323096183 : Nat.Prime 1206218323096183 :=
  lucas_cert 1206218323096183 3 7 [2, 3, 3, 3, 11, 401, 5064016403]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_11, pr_401, pr_5064016403])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1411988381956879 : Nat.Prime 1411988381956879 :=
  lucas_cert 1411988381956879 11 7 [2, 3, 11, 11, 79, 38653, 636919]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_11, pr_79, pr_38653, pr_636919])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1786416303435767 : Nat.Prime 1786416303435767 :=
  lucas_cert 1786416303435767 5 7 [2, 83, 10761543996601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_83, pr_10761543996601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2036829768181123 : Nat.Prime 2036829768181123 :=
  lucas_cert 2036829768181123 3 7 [2, 3, 443, 766301643409]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_443, pr_766301643409])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3909754398506227 : Nat.Prime 3909754398506227 :=
  lucas_cert 3909754398506227 3 7 [2, 3, 109, 48023, 124486553]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_109, pr_48023, pr_124486553])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5530138781222039 : Nat.Prime 5530138781222039 :=
  lucas_cert 5530138781222039 23 7 [2, 157, 42571, 413706677]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_157, pr_42571, pr_413706677])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5695850129467117 : Nat.Prime 5695850129467117 :=
  lucas_cert 5695850129467117 5 7 [2, 2, 3, 474654177455593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_474654177455593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9215154328846157 : Nat.Prime 9215154328846157 :=
  lucas_cert 9215154328846157 2 7 [2, 2, 48817, 47192342467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_48817, pr_47192342467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14472210905955043 : Nat.Prime 14472210905955043 :=
  lucas_cert 14472210905955043 5 7 [2, 3, 71, 3089, 3331, 3301663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_71, pr_3089, pr_3331, pr_3301663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22694111744291413 : Nat.Prime 22694111744291413 :=
  lucas_cert 22694111744291413 2 7 [2, 2, 3, 157, 12045706870643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_157, pr_12045706870643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23984971145651051 : Nat.Prime 23984971145651051 :=
  lucas_cert 23984971145651051 2 7 [2, 5, 5, 209987, 2284424383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_209987, pr_2284424383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32983076027612611 : Nat.Prime 32983076027612611 :=
  lucas_cert 32983076027612611 14 7 [2, 3, 3, 5, 421, 113021, 7702069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_421, pr_113021, pr_7702069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34206874351577509 : Nat.Prime 34206874351577509 :=
  lucas_cert 34206874351577509 2 7 [2, 2, 3, 7, 283, 1438956518239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_283, pr_1438956518239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41812567469822731 : Nat.Prime 41812567469822731 :=
  lucas_cert 41812567469822731 2 7 [2, 3, 5, 7, 7, 37, 515887, 1490161]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_7, pr_37, pr_515887, pr_1490161])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_66520286834329051 : Nat.Prime 66520286834329051 :=
  lucas_cert 66520286834329051 11 7 [2, 3, 5, 5, 443468578895527]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_443468578895527])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_84413192632583953 : Nat.Prime 84413192632583953 :=
  lucas_cert 84413192632583953 10 8 [2, 2, 2, 2, 3, 907, 1095859, 1769323]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_907, pr_1095859, pr_1769323])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_131901983498466509 : Nat.Prime 131901983498466509 :=
  lucas_cert 131901983498466509 2 8 [2, 2, 113, 291818547562979]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_113, pr_291818547562979])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_139580583978363389 : Nat.Prime 139580583978363389 :=
  lucas_cert 139580583978363389 2 8 [2, 2, 7, 7, 73, 11159, 874220129]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_7, pr_73, pr_11159, pr_874220129])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_309929805847178581 : Nat.Prime 309929805847178581 :=
  lucas_cert 309929805847178581 6 8 [2, 2, 3, 5, 7, 877, 1951, 431277887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_7, pr_877, pr_1951, pr_431277887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_398709509062698191 : Nat.Prime 398709509062698191 :=
  lucas_cert 398709509062698191 7 8 [2, 5, 7, 5695850129467117]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_5695850129467117])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_477572942758053959 : Nat.Prime 477572942758053959 :=
  lucas_cert 477572942758053959 11 8 [2, 52859, 153701, 29390981]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_52859, pr_153701, pr_29390981])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3967788048892392139 : Nat.Prime 3967788048892392139 :=
  lucas_cert 3967788048892392139 3 8 [2, 3, 29, 25972619, 877977673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_29, pr_25972619, pr_877977673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4205129754501984083 : Nat.Prime 4205129754501984083 :=
  lucas_cert 4205129754501984083 2 8 [2, 43, 1373, 2617, 13608388207]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_43, pr_1373, pr_2617, pr_13608388207])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7193958215753155909 : Nat.Prime 7193958215753155909 :=
  lucas_cert 7193958215753155909 6 8 [2, 2, 3, 43, 67, 16223, 12826620293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_43, pr_67, pr_16223, pr_12826620293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12860699760851503147 : Nat.Prime 12860699760851503147 :=
  lucas_cert 12860699760851503147 5 8 [2, 3, 1777, 1206218323096183]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1777, pr_1206218323096183])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22086765417396827057 : Nat.Prime 22086765417396827057 :=
  lucas_cert 22086765417396827057 3 9 [2, 2, 2, 2, 7, 13, 13, 13, 61, 433, 1447, 2348539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_13, pr_13, pr_13, pr_61, pr_433, pr_1447, pr_2348539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70991951868027962363 : Nat.Prime 70991951868027962363 :=
  lucas_cert 70991951868027962363 2 9 [2, 23, 1093, 1411988381956879]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_1093, pr_1411988381956879])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_122551752733003055543 : Nat.Prime 122551752733003055543 :=
  lucas_cert 122551752733003055543 5 9 [2, 439, 139580583978363389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_439, pr_139580583978363389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_132652285163983924139 : Nat.Prime 132652285163983924139 :=
  lucas_cert 132652285163983924139 2 9 [2, 4583, 14472210905955043]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_4583, pr_14472210905955043])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_142850312799017452169 : Nat.Prime 142850312799017452169 :=
  lucas_cert 142850312799017452169 3 9 [2, 2, 2, 17, 71, 71, 431, 227827, 2121989]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_71, pr_71, pr_431, pr_227827, pr_2121989])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_282317884554667083313 : Nat.Prime 282317884554667083313 :=
  lucas_cert 282317884554667083313 5 9 [2, 2, 2, 2, 3, 197, 1381, 23887, 905056391]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_197, pr_1381, pr_23887, pr_905056391])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_705633197928014277869 : Nat.Prime 705633197928014277869 :=
  lucas_cert 705633197928014277869 2 9 [2, 2, 2613327581, 67503324407]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2613327581, pr_67503324407])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1535862861911839344083 : Nat.Prime 1535862861911839344083 :=
  lucas_cert 1535862861911839344083 2 9 [2, 2003, 4319969, 88748467763]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2003, pr_4319969, pr_88748467763])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2136958965524920285681 : Nat.Prime 2136958965524920285681 :=
  lucas_cert 2136958965524920285681 41 9 [2, 2, 2, 2, 3, 5, 401, 409, 156319, 347300567]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_401, pr_409, pr_156319, pr_347300567])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2215559895519021440219 : Nat.Prime 2215559895519021440219 :=
  lucas_cert 2215559895519021440219 2 9 [2, 1129, 95327, 2216611, 4643593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_1129, pr_95327, pr_2216611, pr_4643593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2896968971192010600433 : Nat.Prime 2896968971192010600433 :=
  lucas_cert 2896968971192010600433 10 9 [2, 2, 2, 2, 3, 17, 257, 4729, 6827, 427879367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_17, pr_257, pr_4729, pr_6827, pr_427879367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3578620616468306981503 : Nat.Prime 3578620616468306981503 :=
  lucas_cert 3578620616468306981503 5 9 [2, 3, 7, 449, 4481, 42349187672899]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_449, pr_4481, pr_42349187672899])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13592013807473935356571 : Nat.Prime 13592013807473935356571 :=
  lucas_cert 13592013807473935356571 2 10 [2, 3, 5, 4639, 65303531, 1495551991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_4639, pr_65303531, pr_1495551991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13957664922657097492093 : Nat.Prime 13957664922657097492093 :=
  lucas_cert 13957664922657097492093 2 10 [2, 2, 3, 11, 19, 29527, 466027, 404440681]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_19, pr_29527, pr_466027, pr_404440681])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24449509957274920360519 : Nat.Prime 24449509957274920360519 :=
  lucas_cert 24449509957274920360519 6 10 [2, 3, 13, 79, 3967788048892392139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_79, pr_3967788048892392139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38203858127227370152033 : Nat.Prime 38203858127227370152033 :=
  lucas_cert 38203858127227370152033 10 10 [2, 2, 2, 2, 2, 3, 3, 132652285163983924139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_132652285163983924139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_47749450805348735354161 : Nat.Prime 47749450805348735354161 :=
  lucas_cert 47749450805348735354161 7 10 [2, 2, 2, 2, 3, 5, 499, 398709509062698191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_499, pr_398709509062698191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48073324717383917675587 : Nat.Prime 48073324717383917675587 :=
  lucas_cert 48073324717383917675587 13 10 [2, 3, 5849, 214665587, 6381295537]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5849, pr_214665587, pr_6381295537])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86008320267063003268649 : Nat.Prime 86008320267063003268649 :=
  lucas_cert 86008320267063003268649 3 10 [2, 2, 2, 7, 1535862861911839344083]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_1535862861911839344083])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_179293953141823358107657 : Nat.Prime 179293953141823358107657 :=
  lucas_cert 179293953141823358107657 5 10 [2, 2, 2, 3, 3, 3, 47, 449, 2567923, 15317422639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_47, pr_449, pr_2567923, pr_15317422639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_200794945777469739963251 : Nat.Prime 200794945777469739963251 :=
  lucas_cert 200794945777469739963251 2 10 [2, 5, 5, 5, 191, 4205129754501984083]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_191, pr_4205129754501984083])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_737748363812546584876297 : Nat.Prime 737748363812546584876297 :=
  lucas_cert 737748363812546584876297 5 10 [2, 2, 2, 3, 433, 70991951868027962363]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_433, pr_70991951868027962363])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1165891323155520147457387 : Nat.Prime 1165891323155520147457387 :=
  lucas_cert 1165891323155520147457387 3 10 [2, 3, 829, 1933, 67710199, 1790879417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_829, pr_1933, pr_67710199, pr_1790879417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3477606322189660356259001 : Nat.Prime 3477606322189660356259001 :=
  lucas_cert 3477606322189660356259001 3 11 [2, 2, 2, 5, 5, 5, 12671, 2608211, 105226906639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_5, pr_12671, pr_2608211, pr_105226906639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4663565292622080589829549 : Nat.Prime 4663565292622080589829549 :=
  lucas_cert 4663565292622080589829549 2 11 [2, 2, 1165891323155520147457387]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1165891323155520147457387])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5028667832511715101284999 : Nat.Prime 5028667832511715101284999 :=
  lucas_cert 5028667832511715101284999 7 11 [2, 19, 29, 433, 787, 19973, 670448501003]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_29, pr_433, pr_787, pr_19973, pr_670448501003])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5800422716722833271214743 : Nat.Prime 5800422716722833271214743 :=
  lucas_cert 5800422716722833271214743 21 11 [2, 3, 3, 3, 43, 73, 419, 8378407, 9747631279]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_43, pr_73, pr_419, pr_8378407, pr_9747631279])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25122777577269488843011057 : Nat.Prime 25122777577269488843011057 :=
  lucas_cert 25122777577269488843011057 15 11 [2, 2, 2, 2, 3, 3, 97661297, 1786416303435767]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_97661297, pr_1786416303435767])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_214907646760956028467782641 : Nat.Prime 214907646760956028467782641 :=
  lucas_cert 214907646760956028467782641 7 11 [2, 2, 2, 2, 3, 3, 3, 3, 5, 47, 705633197928014277869]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_47, pr_705633197928014277869])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_236683162635676486992302707 : Nat.Prime 236683162635676486992302707 :=
  lucas_cert 236683162635676486992302707 2 11 [2, 3, 3, 23, 47, 13011712673, 934834432409]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_23, pr_47, pr_13011712673, pr_934834432409])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_548560489336890960473978059 : Nat.Prime 548560489336890960473978059 :=
  lucas_cert 548560489336890960473978059 10 12 [2, 3, 3, 3, 211, 419, 29389, 3909754398506227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_211, pr_419, pr_29389, pr_3909754398506227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_613369180192273963683463429 : Nat.Prime 613369180192273963683463429 :=
  lucas_cert 613369180192273963683463429 6 12 [2, 2, 3, 479811502979, 106529539271161]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_479811502979, pr_106529539271161])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1045917216716906605965737149 : Nat.Prime 1045917216716906605965737149 :=
  lucas_cert 1045917216716906605965737149 2 12 [2, 2, 3, 3, 47, 337, 1093, 1249, 309131, 4346522111]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_47, pr_337, pr_1093, pr_1249, pr_309131, pr_4346522111])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1072158378579540271963437397 : Nat.Prime 1072158378579540271963437397 :=
  lucas_cert 1072158378579540271963437397 2 12 [2, 2, 3, 7, 97, 5927, 516701, 1146071, 37490581]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_97, pr_5927, pr_516701, pr_1146071, pr_37490581])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3178641606717935496778334833 : Nat.Prime 3178641606717935496778334833 :=
  lucas_cert 3178641606717935496778334833 11 12 [2, 2, 2, 2, 3, 31, 59, 401, 6451, 294479, 47529240749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_31, pr_59, pr_401, pr_6451, pr_294479, pr_47529240749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15693914088789197333748406063 : Nat.Prime 15693914088789197333748406063 :=
  lucas_cert 15693914088789197333748406063 3 12 [2, 3, 983, 1201, 2215559895519021440219]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_983, pr_1201, pr_2215559895519021440219])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39475526959367899624977340351 : Nat.Prime 39475526959367899624977340351 :=
  lucas_cert 39475526959367899624977340351 11 12 [2, 3, 5, 5, 7, 23, 23, 227, 389, 4423, 181966133515667]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_7, pr_23, pr_23, pr_227, pr_389, pr_4423, pr_181966133515667])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62775656355156789334993624253 : Nat.Prime 62775656355156789334993624253 :=
  lucas_cert 62775656355156789334993624253 2 12 [2, 2, 15693914088789197333748406063]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_15693914088789197333748406063])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_95277227969036446078924143311 : Nat.Prime 95277227969036446078924143311 :=
  lucas_cert 95277227969036446078924143311 13 13 [2, 5, 41, 37357, 89137, 1156171, 60360548669]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_41, pr_37357, pr_89137, pr_1156171, pr_60360548669])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_100200403844960398797181993061 : Nat.Prime 100200403844960398797181993061 :=
  lucas_cert 100200403844960398797181993061 2 13 [2, 2, 5, 607, 2767931901673, 2981915853923]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_607, pr_2767931901673, pr_2981915853923])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_176596029450915408652219208387 : Nat.Prime 176596029450915408652219208387 :=
  lucas_cert 176596029450915408652219208387 5 13 [2, 409, 761, 594023, 477572942758053959]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_409, pr_761, pr_594023, pr_477572942758053959])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_379451178331235920760951449619 : Nat.Prime 379451178331235920760951449619 :=
  lucas_cert 379451178331235920760951449619 2 13 [2, 443, 9791, 3657240217, 11960288248829]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_443, pr_9791, pr_3657240217, pr_11960288248829])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4521595138991963607500950914529 : Nat.Prime 4521595138991963607500950914529 :=
  lucas_cert 4521595138991963607500950914529 11 13 [2, 2, 2, 2, 2, 3, 199, 236683162635676486992302707]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_199, pr_236683162635676486992302707])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9368172024907135291005737765729 : Nat.Prime 9368172024907135291005737765729 :=
  lucas_cert 9368172024907135291005737765729 3 13 [2, 2, 2, 2, 2, 7, 13, 6481, 16381, 17327, 17681, 21601, 4579067]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_13, pr_6481, pr_16381, pr_17327, pr_17681, pr_21601, pr_4579067])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27238113601963850741234364842191 : Nat.Prime 27238113601963850741234364842191 :=
  lucas_cert 27238113601963850741234364842191 3 14 [2, 3, 5, 23, 39475526959367899624977340351]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_23, pr_39475526959367899624977340351])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28951526317389222102786185808877 : Nat.Prime 28951526317389222102786185808877 :=
  lucas_cert 28951526317389222102786185808877 2 14 [2, 2, 3, 101, 3320480497, 7193958215753155909]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_101, pr_3320480497, pr_7193958215753155909])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_242136354915429518003164266691711 : Nat.Prime 242136354915429518003164266691711 :=
  lucas_cert 242136354915429518003164266691711 14 14 [2, 3, 3, 3, 5, 7, 29, 15648107, 282317884554667083313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_7, pr_29, pr_15648107, pr_282317884554667083313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_586175650075780834567869898112371 : Nat.Prime 586175650075780834567869898112371 :=
  lucas_cert 586175650075780834567869898112371 2 14 [2, 3, 5, 23, 59, 67, 214907646760956028467782641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_23, pr_59, pr_67, pr_214907646760956028467782641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_594538100848945223169882301931953 : Nat.Prime 594538100848945223169882301931953 :=
  lucas_cert 594538100848945223169882301931953 5 14 [2, 2, 2, 2, 3, 103, 197, 401, 106385530709, 14308959888071]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_103, pr_197, pr_401, pr_106385530709, pr_14308959888071])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_597256154693365339277737581700307 : Nat.Prime 597256154693365339277737581700307 :=
  lucas_cert 597256154693365339277737581700307 2 14 [2, 787, 379451178331235920760951449619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_787, pr_379451178331235920760951449619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7981682565220879267936888576401109 : Nat.Prime 7981682565220879267936888576401109 :=
  lucas_cert 7981682565220879267936888576401109 2 15 [2, 2, 3, 71, 9368172024907135291005737765729]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_71, pr_9368172024907135291005737765729])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26903491077002183464630657941447551 : Nat.Prime 26903491077002183464630657941447551 :=
  lucas_cert 26903491077002183464630657941447551 14 15 [2, 5, 5, 7, 17, 4521595138991963607500950914529]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_17, pr_4521595138991963607500950914529])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_46490180143762467456607539204808513 : Nat.Prime 46490180143762467456607539204808513 :=
  lucas_cert 46490180143762467456607539204808513 5 15 [2, 2, 2, 2, 2, 2, 3, 242136354915429518003164266691711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_242136354915429518003164266691711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_100293595232747683268916385813954457 : Nat.Prime 100293595232747683268916385813954457 :=
  lucas_cert 100293595232747683268916385813954457 3 15 [2, 2, 2, 241, 2070611, 25122777577269488843011057]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_241, pr_2070611, pr_25122777577269488843011057])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_526385733768051189441947168504909159 : Nat.Prime 526385733768051189441947168504909159 :=
  lucas_cert 526385733768051189441947168504909159 11 15 [2, 449, 586175650075780834567869898112371]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_449, pr_586175650075780834567869898112371])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4430495805002553843731583277426639651 : Nat.Prime 4430495805002553843731583277426639651 :=
  lucas_cert 4430495805002553843731583277426639651 2 16 [2, 3, 5, 5, 29, 37, 2243, 3529, 3477606322189660356259001]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_29, pr_37, pr_2243, pr_3529, pr_3477606322189660356259001])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10016420307020299805419491935771849359 : Nat.Prime 10016420307020299805419491935771849359 :=
  lucas_cert 10016420307020299805419491935771849359 3 16 [2, 3, 23, 79, 71440052131807, 12860699760851503147]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_79, pr_71440052131807, pr_12860699760851503147])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10287968884341772230096159036619433593 : Nat.Prime 10287968884341772230096159036619433593 :=
  lucas_cert 10287968884341772230096159036619433593 7 16 [2, 2, 2, 3, 3, 3, 419, 8237, 68729, 200794945777469739963251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_419, pr_8237, pr_68729, pr_200794945777469739963251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_109680735682647268252432035675153363139 : Nat.Prime 109680735682647268252432035675153363139 :=
  lucas_cert 109680735682647268252432035675153363139 2 16 [2, 3, 23, 631, 1997, 3607, 25819, 747977, 2382269, 3800836967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_631, pr_1997, pr_3607, pr_25819, pr_747977, pr_2382269, pr_3800836967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6563213024281378912864020513717469284499 : Nat.Prime 6563213024281378912864020513717469284499 :=
  lucas_cert 6563213024281378912864020513717469284499 3 17 [2, 3, 3, 149, 439, 227993805629, 24449509957274920360519]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_149, pr_439, pr_227993805629, pr_24449509957274920360519])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24789994689980013078275217373572023257787 : Nat.Prime 24789994689980013078275217373572023257787 :=
  lucas_cert 24789994689980013078275217373572023257787 5 17 [2, 17, 23, 47, 401, 120507667913, 13957664922657097492093]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_23, pr_47, pr_401, pr_120507667913, pr_13957664922657097492093])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_258837444143305963608323110318617605930339 : Nat.Prime 258837444143305963608323110318617605930339 :=
  lucas_cert 258837444143305963608323110318617605930339 6 18 [2, 17, 359, 383, 1489, 1579, 1738157, 333013777, 40684307930759]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_359, pr_383, pr_1489, pr_1579, pr_1738157, pr_333013777, pr_40684307930759])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1156776348417160383928286284678419338772193 : Nat.Prime 1156776348417160383928286284678419338772193 :=
  lucas_cert 1156776348417160383928286284678419338772193 5 18 [2, 2, 2, 2, 2, 3, 3, 401, 10016420307020299805419491935771849359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_401, pr_10016420307020299805419491935771849359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2292610961811286408964142283072943914016987 : Nat.Prime 2292610961811286408964142283072943914016987 :=
  lucas_cert 2292610961811286408964142283072943914016987 5 18 [2, 41, 131, 2383, 861589, 1231432758053, 84413192632583953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_131, pr_2383, pr_861589, pr_1231432758053, pr_84413192632583953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11324741473661338392648119250467190083675393 : Nat.Prime 11324741473661338392648119250467190083675393 :=
  lucas_cert 11324741473661338392648119250467190083675393 3 18 [2, 2, 2, 2, 2, 2, 2, 2, 89237, 1178189, 2246053, 4480243, 41812567469822731]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_89237, pr_1178189, pr_2246053, pr_4480243, pr_41812567469822731])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18791937710720575305760721588966789412396307 : Nat.Prime 18791937710720575305760721588966789412396307 :=
  lucas_cert 18791937710720575305760721588966789412396307 3 18 [2, 3, 7, 229, 409, 76097821, 62775656355156789334993624253]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_229, pr_409, pr_76097821, pr_62775656355156789334993624253])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2055010654591389583739255606184832119519951719 : Nat.Prime 2055010654591389583739255606184832119519951719 :=
  lucas_cert 2055010654591389583739255606184832119519951719 11 19 [2, 5309, 74005691, 68454029117, 38203858127227370152033]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5309, pr_74005691, pr_68454029117, pr_38203858127227370152033])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2597682648670542762876361642086098668266015563 : Nat.Prime 2597682648670542762876361642086098668266015563 :=
  lucas_cert 2597682648670542762876361642086098668266015563 2 19 [2, 659, 2558606178467, 139293614742043, 5530138781222039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_659, pr_2558606178467, pr_139293614742043, pr_5530138781222039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29919490848598531825060153417921002916701815927 : Nat.Prime 29919490848598531825060153417921002916701815927 :=
  lucas_cert 29919490848598531825060153417921002916701815927 5 20 [2, 7, 419, 147083, 7435866757633, 4663565292622080589829549]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_419, pr_147083, pr_7435866757633, pr_4663565292622080589829549])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_203369567047358792597230853956871186267775970073 : Nat.Prime 203369567047358792597230853956871186267775970073 :=
  lucas_cert 203369567047358792597230853956871186267775970073 3 20 [2, 2, 2, 29, 349, 443, 631859, 8369311, 1072158378579540271963437397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_29, pr_349, pr_443, pr_631859, pr_8369311, pr_1072158378579540271963437397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_73451721117519035385267536668857955856940225003737 : Nat.Prime 73451721117519035385267536668857955856940225003737 :=
  lucas_cert 73451721117519035385267536668857955856940225003737 3 21 [2, 2, 2, 20725509613, 9215154328846157, 48073324717383917675587]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_20725509613, pr_9215154328846157, pr_48073324717383917675587])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_132798898521004777680398175782876221227618319985219 : Nat.Prime 132798898521004777680398175782876221227618319985219 :=
  lucas_cert 132798898521004777680398175782876221227618319985219 6 21 [2, 79, 409, 2055010654591389583739255606184832119519951719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_79, pr_409, pr_2055010654591389583739255606184832119519951719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_328918873446388779235589145968256639162795050630801 : Nat.Prime 328918873446388779235589145968256639162795050630801 :=
  lucas_cert 328918873446388779235589145968256639162795050630801 3 21 [2, 2, 2, 2, 5, 5, 7, 181, 13592013807473935356571, 47749450805348735354161]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_7, pr_181, pr_13592013807473935356571, pr_47749450805348735354161])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29180198137135759576995602596471628649445335963942017 : Nat.Prime 29180198137135759576995602596471628649445335963942017 :=
  lucas_cert 29180198137135759576995602596471628649445335963942017 3 22 [2, 2, 2, 2, 2, 2, 2, 5073421, 5629669673, 7981682565220879267936888576401109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5073421, pr_5629669673, pr_7981682565220879267936888576401109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4743358775443804666040010704534780418840545962266329593 : Nat.Prime 4743358775443804666040010704534780418840545962266329593 :=
  lucas_cert 4743358775443804666040010704534780418840545962266329593 13 23 [2, 2, 2, 3, 401, 214980959, 2292610961811286408964142283072943914016987]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_401, pr_214980959, pr_2292610961811286408964142283072943914016987])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_529565306788407969567324765613520617671604961826500964419 : Nat.Prime 529565306788407969567324765613520617671604961826500964419 :=
  lucas_cert 529565306788407969567324765613520617671604961826500964419 2 24 [2, 37, 21757, 328918873446388779235589145968256639162795050630801]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_37, pr_21757, pr_328918873446388779235589145968256639162795050630801])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_766506724027386556749116942627320053266817922278079798057 : Nat.Prime 766506724027386556749116942627320053266817922278079798057 :=
  lucas_cert 766506724027386556749116942627320053266817922278079798057 7 24 [2, 2, 2, 3, 127, 443, 2060473, 9516097597199, 28951526317389222102786185808877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_127, pr_443, pr_2060473, pr_9516097597199, pr_28951526317389222102786185808877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_956836139315018533013064623170886809139516682588396992753 : Nat.Prime 956836139315018533013064623170886809139516682588396992753 :=
  lucas_cert 956836139315018533013064623170886809139516682588396992753 3 24 [2, 2, 2, 2, 5280673192079, 11324741473661338392648119250467190083675393]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5280673192079, pr_11324741473661338392648119250467190083675393])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_89396693392545895668303801721053258296972567022618106513441 : Nat.Prime 89396693392545895668303801721053258296972567022618106513441 :=
  lucas_cert 89396693392545895668303801721053258296972567022618106513441 7 25 [2, 2, 2, 2, 2, 3, 5, 13, 19, 449, 3061, 918571486574663, 597256154693365339277737581700307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_13, pr_19, pr_449, pr_3061, pr_918571486574663, pr_597256154693365339277737581700307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_270704078857734344240200528055897595961633472511075822112527121 : Nat.Prime 270704078857734344240200528055897595961633472511075822112527121 :=
  lucas_cert 270704078857734344240200528055897595961633472511075822112527121 7 26 [2, 2, 2, 2, 3, 5, 109, 151, 433, 10757988251, 23984971145651051, 613369180192273963683463429]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_109, pr_151, pr_433, pr_10757988251, pr_23984971145651051, pr_613369180192273963683463429])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_273596988707383471497715992363846989025113803810223799185324417 : Nat.Prime 273596988707383471497715992363846989025113803810223799185324417 :=
  lucas_cert 273596988707383471497715992363846989025113803810223799185324417 3 26 [2, 2, 2, 2, 2, 2, 2, 2833, 4022101, 24465283, 284998723, 26903491077002183464630657941447551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2833, pr_4022101, pr_24465283, pr_284998723, pr_26903491077002183464630657941447551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43738605422458594461749425887615137142500083312917612669874016537 : Nat.Prime 43738605422458594461749425887615137142500083312917612669874016537 :=
  lucas_cert 43738605422458594461749425887615137142500083312917612669874016537 3 27 [2, 2, 2, 53, 211, 439, 428712361457, 2597682648670542762876361642086098668266015563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_53, pr_211, pr_439, pr_428712361457, pr_2597682648670542762876361642086098668266015563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_268042848066303868071187878300792762625611242836040679686810554841 : Nat.Prime 268042848066303868071187878300792762625611242836040679686810554841 :=
  lucas_cert 268042848066303868071187878300792762625611242836040679686810554841 3 28 [2, 2, 2, 5, 53, 257, 929, 529565306788407969567324765613520617671604961826500964419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_53, pr_257, pr_929, pr_529565306788407969567324765613520617671604961826500964419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1807482391092819529831423005040763105191863029850140579776353298087457 : Nat.Prime 1807482391092819529831423005040763105191863029850140579776353298087457 :=
  lucas_cert 1807482391092819529831423005040763105191863029850140579776353298087457 3 29 [2, 2, 2, 2, 2, 431, 479, 273596988707383471497715992363846989025113803810223799185324417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_431, pr_479, pr_273596988707383471497715992363846989025113803810223799185324417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_498668016734742964801143437515350428448527072685600622288617228391197906193 : Nat.Prime 498668016734742964801143437515350428448527072685600622288617228391197906193 :=
  lucas_cert 498668016734742964801143437515350428448527072685600622288617228391197906193 10 32 [2, 2, 2, 2, 3, 3, 3, 3, 3, 7, 17, 4021, 268042848066303868071187878300792762625611242836040679686810554841]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_7, pr_17, pr_4021, pr_268042848066303868071187878300792762625611242836040679686810554841])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_382739044065900407390032688643596109871100760652765166942123740397332923030131 : Nat.Prime 382739044065900407390032688643596109871100760652765166942123740397332923030131 :=
  lucas_cert 382739044065900407390032688643596109871100760652765166942123740397332923030131 2 33 [2, 5, 7, 109, 179, 21961, 3927823, 44230230379, 73451721117519035385267536668857955856940225003737]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_109, pr_179, pr_21961, pr_3927823, pr_44230230379, pr_73451721117519035385267536668857955856940225003737])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_554653809298499864898115488393266769651492696502063527677477335124353588333507 : Nat.Prime 554653809298499864898115488393266769651492696502063527677477335124353588333507 :=
  lucas_cert 554653809298499864898115488393266769651492696502063527677477335124353588333507 2 33 [2, 3, 41, 106853, 2482933, 28835582539, 66520286834329051, 4430495805002553843731583277426639651]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_41, pr_106853, pr_2482933, pr_28835582539, pr_66520286834329051, pr_4430495805002553843731583277426639651])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2241397600489989743112154969661839651042324599930515333862898892741781719997982997 : Nat.Prime 2241397600489989743112154969661839651042324599930515333862898892741781719997982997 :=
  lucas_cert 2241397600489989743112154969661839651042324599930515333862898892741781719997982997 2 34 [2, 2, 29, 15258879997607, 27238113601963850741234364842191, 46490180143762467456607539204808513]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_29, pr_15258879997607, pr_27238113601963850741234364842191, pr_46490180143762467456607539204808513])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41841797775372364336693153587895213923328477356081593580446851547717229811499981183 : Nat.Prime 41841797775372364336693153587895213923328477356081593580446851547717229811499981183 :=
  lucas_cert 41841797775372364336693153587895213923328477356081593580446851547717229811499981183 5 35 [2, 47, 1163, 382739044065900407390032688643596109871100760652765166942123740397332923030131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_47, pr_1163, pr_382739044065900407390032688643596109871100760652765166942123740397332923030131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45343195484548472371220286062342504938903469285525524125150365670825478359089413327 : Nat.Prime 45343195484548472371220286062342504938903469285525524125150365670825478359089413327 :=
  lucas_cert 45343195484548472371220286062342504938903469285525524125150365670825478359089413327 3 35 [2, 3, 2309, 6089, 340897, 921989, 58607582861, 29180198137135759576995602596471628649445335963942017]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2309, pr_6089, pr_340897, pr_921989, pr_58607582861, pr_29180198137135759576995602596471628649445335963942017])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4943590188227844354901280999269185533277986343802376073030409690335104336764674541722511 : Nat.Prime 4943590188227844354901280999269185533277986343802376073030409690335104336764674541722511 :=
  lucas_cert 4943590188227844354901280999269185533277986343802376073030409690335104336764674541722511 3 37 [2, 3, 5, 118891, 4701634847387, 34206874351577509, 86008320267063003268649, 100200403844960398797181993061]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_118891, pr_4701634847387, pr_34206874351577509, pr_86008320267063003268649, pr_100200403844960398797181993061])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_247383013534426872950568044322039695488065683903375838530519938543871971906425482770014961 : Nat.Prime 247383013534426872950568044322039695488065683903375838530519938543871971906425482770014961 :=
  lucas_cert 247383013534426872950568044322039695488065683903375838530519938543871971906425482770014961 17 38 [2, 2, 2, 2, 3, 5, 31, 1531250279731, 22694111744291413, 956836139315018533013064623170886809139516682588396992753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_31, pr_1531250279731, pr_22694111744291413, pr_956836139315018533013064623170886809139516682588396992753])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_873880146833642190373525520936770796845382029997855219402285283144955696825577908510162169 : Nat.Prime 873880146833642190373525520936770796845382029997855219402285283144955696825577908510162169 :=
  lucas_cert 873880146833642190373525520936770796845382029997855219402285283144955696825577908510162169 3 38 [2, 2, 2, 439, 448616627, 554653809298499864898115488393266769651492696502063527677477335124353588333507]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_439, pr_448616627, pr_554653809298499864898115488393266769651492696502063527677477335124353588333507])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1107146980619603308214759543357947935533443076911202427788954485802097904716847441497198697 : Nat.Prime 1107146980619603308214759543357947935533443076911202427788954485802097904716847441497198697 :=
  lucas_cert 1107146980619603308214759543357947935533443076911202427788954485802097904716847441497198697 5 38 [2, 2, 2, 3, 1017377, 45343195484548472371220286062342504938903469285525524125150365670825478359089413327]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_1017377, pr_45343195484548472371220286062342504938903469285525524125150365670825478359089413327])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_140218822707485169044055428988288042447908215432246815852158858072198555895717462599488300190371 : Nat.Prime 140218822707485169044055428988288042447908215432246815852158858072198555895717462599488300190371 :=
  lucas_cert 140218822707485169044055428988288042447908215432246815852158858072198555895717462599488300190371 14 40 [2, 3, 5, 419, 6833, 1642813, 3670684622239, 1045917216716906605965737149, 258837444143305963608323110318617605930339]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_419, pr_6833, pr_1642813, pr_3670684622239, pr_1045917216716906605965737149, pr_258837444143305963608323110318617605930339])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3881196575913244673719425770871246487895686937951690944453838586764072695131586617955811936945129 : Nat.Prime 3881196575913244673719425770871246487895686937951690944453838586764072695131586617955811936945129 :=
  lucas_cert 3881196575913244673719425770871246487895686937951690944453838586764072695131586617955811936945129 3 41 [2, 2, 2, 409, 529216580017, 2241397600489989743112154969661839651042324599930515333862898892741781719997982997]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_409, pr_529216580017, pr_2241397600489989743112154969661839651042324599930515333862898892741781719997982997])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3200877854760201765189686240178650665787305384308641898388890911033891323416400473331390370691357659 : Nat.Prime 3200877854760201765189686240178650665787305384308641898388890911033891323416400473331390370691357659 :=
  lucas_cert 3200877854760201765189686240178650665787305384308641898388890911033891323416400473331390370691357659 6 42 [2, 19, 29, 449, 5843, 1107146980619603308214759543357947935533443076911202427788954485802097904716847441497198697]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_29, pr_449, pr_5843, pr_1107146980619603308214759543357947935533443076911202427788954485802097904716847441497198697])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27306093454857278136151466787158724903415193508113091644798914026250805107043994199261467851009282903867 : Nat.Prime 27306093454857278136151466787158724903415193508113091644798914026250805107043994199261467851009282903867 :=
  lucas_cert 27306093454857278136151466787158724903415193508113091644798914026250805107043994199261467851009282903867 5 43 [2, 137, 431, 46772359349, 4943590188227844354901280999269185533277986343802376073030409690335104336764674541722511]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_137, pr_431, pr_46772359349, pr_4943590188227844354901280999269185533277986343802376073030409690335104336764674541722511])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12996623037294014057591212988182028173802393910829199191218499846140826287303581583005154159743906016002531 : Nat.Prime 12996623037294014057591212988182028173802393910829199191218499846140826287303581583005154159743906016002531 :=
  lucas_cert 12996623037294014057591212988182028173802393910829199191218499846140826287303581583005154159743906016002531 6 45 [2, 5, 167, 421, 74724338639, 247383013534426872950568044322039695488065683903375838530519938543871971906425482770014961]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_167, pr_421, pr_74724338639, pr_247383013534426872950568044322039695488065683903375838530519938543871971906425482770014961])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8819779591697258388298117725624832271141577326602771028307143781815455970700534027206522451123308835472505327249 : Nat.Prime 8819779591697258388298117725624832271141577326602771028307143781815455970700534027206522451123308835472505327249 :=
  lucas_cert 8819779591697258388298117725624832271141577326602771028307143781815455970700534027206522451123308835472505327249 3 47 [2, 2, 2, 2, 421, 1999, 118681, 131901983498466509, 41841797775372364336693153587895213923328477356081593580446851547717229811499981183]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_421, pr_1999, pr_118681, pr_131901983498466509, pr_41841797775372364336693153587895213923328477356081593580446851547717229811499981183])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_123219439267346362049744425289349676468781136823956005602631224069302162695430546376768705960936201429580820215522273 : Nat.Prime 123219439267346362049744425289349676468781136823956005602631224069302162695430546376768705960936201429580820215522273 :=
  lucas_cert 123219439267346362049744425289349676468781136823956005602631224069302162695430546376768705960936201429580820215522273 3 49 [2, 2, 2, 2, 2, 53, 97, 257, 443, 6277, 95277227969036446078924143311, 100293595232747683268916385813954457, 109680735682647268252432035675153363139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_53, pr_97, pr_257, pr_443, pr_6277, pr_95277227969036446078924143311, pr_100293595232747683268916385813954457, pr_109680735682647268252432035675153363139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2606183132138030764546859544508036625264200226623778027104271451894363041937476932557423900859378779986059264324844085017443 : Nat.Prime 2606183132138030764546859544508036625264200226623778027104271451894363041937476932557423900859378779986059264324844085017443 :=
  lucas_cert 2606183132138030764546859544508036625264200226623778027104271451894363041937476932557423900859378779986059264324844085017443 5 52 [2, 3, 3, 7, 13, 29, 283, 433, 309929805847178581, 2896968971192010600433, 498668016734742964801143437515350428448527072685600622288617228391197906193]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_13, pr_29, pr_283, pr_433, pr_309929805847178581, pr_2896968971192010600433, pr_498668016734742964801143437515350428448527072685600622288617228391197906193])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  · exact key [3, 18885983617, 856971565399, 2136958965524920285681, 3178641606717935496778334833, 594538100848945223169882301931953, 24789994689980013078275217373572023257787, 1156776348417160383928286284678419338772193, 4743358775443804666040010704534780418840545962266329593]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_18885983617, pr_856971565399, pr_2136958965524920285681, pr_3178641606717935496778334833, pr_594538100848945223169882301931953, pr_24789994689980013078275217373572023257787, pr_1156776348417160383928286284678419338772193, pr_4743358775443804666040010704534780418840545962266329593])
      (by decide +kernel)
  · exact key [3, 4480666067023, 76025626689833, 176596029450915408652219208387, 18791937710720575305760721588966789412396307, 132798898521004777680398175782876221227618319985219, 3881196575913244673719425770871246487895686937951690944453838586764072695131586617955811936945129]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_4480666067023, pr_76025626689833, pr_176596029450915408652219208387, pr_18791937710720575305760721588966789412396307, pr_132798898521004777680398175782876221227618319985219, pr_3881196575913244673719425770871246487895686937951690944453838586764072695131586617955811936945129])
      (by decide +kernel)
  · exact key [3, 839, 5867, 903780021613921, 5800422716722833271214743, 548560489336890960473978059, 10287968884341772230096159036619433593, 29919490848598531825060153417921002916701815927, 140218822707485169044055428988288042447908215432246815852158858072198555895717462599488300190371]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_839, pr_5867, pr_903780021613921, pr_5800422716722833271214743, pr_548560489336890960473978059, pr_10287968884341772230096159036619433593, pr_29919490848598531825060153417921002916701815927, pr_140218822707485169044055428988288042447908215432246815852158858072198555895717462599488300190371])
      (by decide +kernel)
  · exact key [3, 4211, 614002928307599, 32983076027612611, 12996623037294014057591212988182028173802393910829199191218499846140826287303581583005154159743906016002531, 8819779591697258388298117725624832271141577326602771028307143781815455970700534027206522451123308835472505327249]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_4211, pr_614002928307599, pr_32983076027612611, pr_12996623037294014057591212988182028173802393910829199191218499846140826287303581583005154159743906016002531, pr_8819779591697258388298117725624832271141577326602771028307143781815455970700534027206522451123308835472505327249])
      (by decide +kernel)
  · exact key [3, 863, 3449, 36238481, 76859369, 558062249, 4642152737, 1807447391779, 37452571239931, 142850312799017452169, 1807482391092819529831423005040763105191863029850140579776353298087457, 27306093454857278136151466787158724903415193508113091644798914026250805107043994199261467851009282903867]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_863, pr_3449, pr_36238481, pr_76859369, pr_558062249, pr_4642152737, pr_1807447391779, pr_37452571239931, pr_142850312799017452169, pr_1807482391092819529831423005040763105191863029850140579776353298087457, pr_27306093454857278136151466787158724903415193508113091644798914026250805107043994199261467851009282903867])
      (by decide +kernel)
  · exact key [3, 2837017, 22086765417396827057, 737748363812546584876297, 5028667832511715101284999, 270704078857734344240200528055897595961633472511075822112527121, 2606183132138030764546859544508036625264200226623778027104271451894363041937476932557423900859378779986059264324844085017443]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_2837017, pr_22086765417396827057, pr_737748363812546584876297, pr_5028667832511715101284999, pr_270704078857734344240200528055897595961633472511075822112527121, pr_2606183132138030764546859544508036625264200226623778027104271451894363041937476932557423900859378779986059264324844085017443])
      (by decide +kernel)
  · exact key [3, 3740281, 104110607, 5612260289, 78527789689, 127321491658223, 122551752733003055543, 6563213024281378912864020513717469284499, 43738605422458594461749425887615137142500083312917612669874016537, 873880146833642190373525520936770796845382029997855219402285283144955696825577908510162169]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3740281, pr_104110607, pr_5612260289, pr_78527789689, pr_127321491658223, pr_122551752733003055543, pr_6563213024281378912864020513717469284499, pr_43738605422458594461749425887615137142500083312917612669874016537, pr_873880146833642190373525520936770796845382029997855219402285283144955696825577908510162169])
      (by decide +kernel)
  · exact key [3, 887, 48731, 489333371, 207818990653657, 2036829768181123, 203369567047358792597230853956871186267775970073, 766506724027386556749116942627320053266817922278079798057, 123219439267346362049744425289349676468781136823956005602631224069302162695430546376768705960936201429580820215522273]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_887, pr_48731, pr_489333371, pr_207818990653657, pr_2036829768181123, pr_203369567047358792597230853956871186267775970073, pr_766506724027386556749116942627320053266817922278079798057, pr_123219439267346362049744425289349676468781136823956005602631224069302162695430546376768705960936201429580820215522273])
      (by decide +kernel)
  · exact key [3, 194867, 1256303, 4332851, 6871197486841, 3578620616468306981503, 179293953141823358107657, 526385733768051189441947168504909159, 89396693392545895668303801721053258296972567022618106513441, 3200877854760201765189686240178650665787305384308641898388890911033891323416400473331390370691357659]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_194867, pr_1256303, pr_4332851, pr_6871197486841, pr_3578620616468306981503, pr_179293953141823358107657, pr_526385733768051189441947168504909159, pr_89396693392545895668303801721053258296972567022618106513441, pr_3200877854760201765189686240178650665787305384308641898388890911033891323416400473331390370691357659])
      (by decide +kernel)

import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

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

theorem pr_419 : Nat.Prime 419 := by norm_num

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

theorem pr_499 : Nat.Prime 499 := by norm_num

theorem pr_503 : Nat.Prime 503 := by norm_num

theorem pr_509 : Nat.Prime 509 := by norm_num

theorem pr_523 : Nat.Prime 523 := by norm_num

theorem pr_563 : Nat.Prime 563 := by norm_num

theorem pr_569 : Nat.Prime 569 := by norm_num

theorem pr_571 : Nat.Prime 571 := by norm_num

theorem pr_577 : Nat.Prime 577 := by norm_num

theorem pr_587 : Nat.Prime 587 := by norm_num

theorem pr_593 : Nat.Prime 593 := by norm_num

theorem pr_599 : Nat.Prime 599 := by norm_num

theorem pr_601 : Nat.Prime 601 := by norm_num

theorem pr_607 : Nat.Prime 607 := by norm_num

theorem pr_613 : Nat.Prime 613 := by norm_num

theorem pr_619 : Nat.Prime 619 := by norm_num

theorem pr_631 : Nat.Prime 631 := by norm_num

theorem pr_643 : Nat.Prime 643 := by norm_num

theorem pr_647 : Nat.Prime 647 := by norm_num

theorem pr_653 : Nat.Prime 653 := by norm_num

theorem pr_659 : Nat.Prime 659 := by norm_num

theorem pr_661 : Nat.Prime 661 := by norm_num

theorem pr_673 : Nat.Prime 673 := by norm_num

theorem pr_683 : Nat.Prime 683 := by norm_num

theorem pr_691 : Nat.Prime 691 := by norm_num

theorem pr_709 : Nat.Prime 709 := by norm_num

theorem pr_727 : Nat.Prime 727 := by norm_num

theorem pr_751 : Nat.Prime 751 := by norm_num

theorem pr_757 : Nat.Prime 757 := by norm_num

theorem pr_769 : Nat.Prime 769 := by norm_num

theorem pr_773 : Nat.Prime 773 := by norm_num

theorem pr_787 : Nat.Prime 787 := by norm_num

theorem pr_809 : Nat.Prime 809 := by norm_num

theorem pr_821 : Nat.Prime 821 := by norm_num

theorem pr_827 : Nat.Prime 827 := by norm_num

theorem pr_853 : Nat.Prime 853 := by norm_num

theorem pr_857 : Nat.Prime 857 := by norm_num

theorem pr_877 : Nat.Prime 877 := by norm_num

theorem pr_881 : Nat.Prime 881 := by norm_num

theorem pr_883 : Nat.Prime 883 := by norm_num

theorem pr_907 : Nat.Prime 907 := by norm_num

theorem pr_919 : Nat.Prime 919 := by norm_num

theorem pr_929 : Nat.Prime 929 := by norm_num

theorem pr_947 : Nat.Prime 947 := by norm_num

theorem pr_971 : Nat.Prime 971 := by norm_num

theorem pr_977 : Nat.Prime 977 := by norm_num

theorem pr_991 : Nat.Prime 991 := by norm_num

theorem pr_1013 : Nat.Prime 1013 := by norm_num

theorem pr_1019 : Nat.Prime 1019 := by norm_num

theorem pr_1039 : Nat.Prime 1039 := by norm_num

theorem pr_1049 : Nat.Prime 1049 := by norm_num

theorem pr_1051 : Nat.Prime 1051 := by norm_num

theorem pr_1063 : Nat.Prime 1063 := by norm_num

theorem pr_1069 : Nat.Prime 1069 := by norm_num

theorem pr_1093 : Nat.Prime 1093 := by norm_num

theorem pr_1097 : Nat.Prime 1097 := by norm_num

theorem pr_1103 : Nat.Prime 1103 := by norm_num

theorem pr_1109 : Nat.Prime 1109 := by norm_num

theorem pr_1117 : Nat.Prime 1117 := by norm_num

theorem pr_1151 : Nat.Prime 1151 := by norm_num

theorem pr_1171 : Nat.Prime 1171 := by norm_num

theorem pr_1201 : Nat.Prime 1201 := by norm_num

theorem pr_1217 : Nat.Prime 1217 := by norm_num

theorem pr_1223 : Nat.Prime 1223 := by norm_num

theorem pr_1229 : Nat.Prime 1229 := by norm_num

theorem pr_1231 : Nat.Prime 1231 := by norm_num

theorem pr_1237 : Nat.Prime 1237 := by norm_num

theorem pr_1289 : Nat.Prime 1289 := by norm_num

theorem pr_1319 : Nat.Prime 1319 := by norm_num

theorem pr_1321 : Nat.Prime 1321 := by norm_num

theorem pr_1361 : Nat.Prime 1361 := by norm_num

theorem pr_1373 : Nat.Prime 1373 := by norm_num

theorem pr_1381 : Nat.Prime 1381 := by norm_num

theorem pr_1423 : Nat.Prime 1423 := by norm_num

theorem pr_1429 : Nat.Prime 1429 := by norm_num

theorem pr_1439 : Nat.Prime 1439 := by norm_num

theorem pr_1451 : Nat.Prime 1451 := by norm_num

theorem pr_1493 : Nat.Prime 1493 := by norm_num

theorem pr_1499 : Nat.Prime 1499 := by norm_num

theorem pr_1549 : Nat.Prime 1549 := by norm_num

theorem pr_1571 : Nat.Prime 1571 := by norm_num

theorem pr_1579 : Nat.Prime 1579 := by norm_num

theorem pr_1597 : Nat.Prime 1597 := by norm_num

theorem pr_1601 : Nat.Prime 1601 := by norm_num

theorem pr_1609 : Nat.Prime 1609 := by norm_num

theorem pr_1621 : Nat.Prime 1621 := by norm_num

theorem pr_1627 : Nat.Prime 1627 := by norm_num

theorem pr_1663 : Nat.Prime 1663 := by norm_num

theorem pr_1667 : Nat.Prime 1667 := by norm_num

theorem pr_1697 : Nat.Prime 1697 := by norm_num

theorem pr_1699 : Nat.Prime 1699 := by norm_num

theorem pr_1709 : Nat.Prime 1709 := by norm_num

theorem pr_1777 : Nat.Prime 1777 := by norm_num

theorem pr_1783 : Nat.Prime 1783 := by norm_num

theorem pr_1787 : Nat.Prime 1787 := by norm_num

theorem pr_1789 : Nat.Prime 1789 := by norm_num

theorem pr_1801 : Nat.Prime 1801 := by norm_num

theorem pr_1831 : Nat.Prime 1831 := by norm_num

theorem pr_1879 : Nat.Prime 1879 := by norm_num

theorem pr_1951 : Nat.Prime 1951 := by norm_num

theorem pr_1999 : Nat.Prime 1999 := by norm_num

theorem pr_2039 : Nat.Prime 2039 := by norm_num

theorem pr_2063 : Nat.Prime 2063 := by norm_num

theorem pr_2089 : Nat.Prime 2089 := by norm_num

theorem pr_2153 : Nat.Prime 2153 := by norm_num

theorem pr_2179 : Nat.Prime 2179 := by norm_num

theorem pr_2251 : Nat.Prime 2251 := by norm_num

theorem pr_2351 : Nat.Prime 2351 := by norm_num

theorem pr_2371 : Nat.Prime 2371 := by norm_num

theorem pr_2377 : Nat.Prime 2377 := by norm_num

theorem pr_2441 : Nat.Prime 2441 := by norm_num

theorem pr_2447 : Nat.Prime 2447 := by norm_num

theorem pr_2473 : Nat.Prime 2473 := by norm_num

theorem pr_2503 : Nat.Prime 2503 := by norm_num

theorem pr_2551 : Nat.Prime 2551 := by norm_num

theorem pr_2647 : Nat.Prime 2647 := by norm_num

theorem pr_2677 : Nat.Prime 2677 := by norm_num

theorem pr_2713 : Nat.Prime 2713 := by norm_num

theorem pr_2719 : Nat.Prime 2719 := by norm_num

theorem pr_2731 : Nat.Prime 2731 := by norm_num

theorem pr_2801 : Nat.Prime 2801 := by norm_num

theorem pr_2803 : Nat.Prime 2803 := by norm_num

theorem pr_2857 : Nat.Prime 2857 := by norm_num

theorem pr_2887 : Nat.Prime 2887 := by norm_num

theorem pr_2957 : Nat.Prime 2957 := by norm_num

theorem pr_2969 : Nat.Prime 2969 := by norm_num

theorem pr_3023 : Nat.Prime 3023 := by norm_num

theorem pr_3191 : Nat.Prime 3191 := by norm_num

theorem pr_3221 : Nat.Prime 3221 := by norm_num

theorem pr_3251 : Nat.Prime 3251 := by norm_num

theorem pr_3299 : Nat.Prime 3299 := by norm_num

theorem pr_3307 : Nat.Prime 3307 := by norm_num

theorem pr_3313 : Nat.Prime 3313 := by norm_num

theorem pr_3331 : Nat.Prime 3331 := by norm_num

theorem pr_3361 : Nat.Prime 3361 := by norm_num

theorem pr_3391 : Nat.Prime 3391 := by norm_num

theorem pr_3467 : Nat.Prime 3467 := by norm_num

theorem pr_3511 : Nat.Prime 3511 := by norm_num

theorem pr_3529 : Nat.Prime 3529 := by norm_num

theorem pr_3547 : Nat.Prime 3547 := by norm_num

theorem pr_3557 : Nat.Prime 3557 := by norm_num

theorem pr_3697 : Nat.Prime 3697 := by norm_num

theorem pr_3797 : Nat.Prime 3797 := by norm_num

theorem pr_3853 : Nat.Prime 3853 := by norm_num

theorem pr_4051 : Nat.Prime 4051 := by norm_num

theorem pr_4271 : Nat.Prime 4271 := by norm_num

theorem pr_4273 : Nat.Prime 4273 := by norm_num

theorem pr_4289 : Nat.Prime 4289 := by norm_num

theorem pr_4373 : Nat.Prime 4373 := by norm_num

theorem pr_4463 : Nat.Prime 4463 := by norm_num

theorem pr_4507 : Nat.Prime 4507 := by norm_num

theorem pr_4513 : Nat.Prime 4513 := by norm_num

theorem pr_4523 : Nat.Prime 4523 := by norm_num

theorem pr_4567 : Nat.Prime 4567 := by norm_num

theorem pr_4643 : Nat.Prime 4643 := by norm_num

theorem pr_4657 : Nat.Prime 4657 := by norm_num

theorem pr_4733 : Nat.Prime 4733 := by norm_num

theorem pr_4793 : Nat.Prime 4793 := by norm_num

theorem pr_4861 : Nat.Prime 4861 := by norm_num

theorem pr_4943 : Nat.Prime 4943 := by norm_num

theorem pr_4969 : Nat.Prime 4969 := by norm_num

theorem pr_5023 : Nat.Prime 5023 := by norm_num

theorem pr_5419 : Nat.Prime 5419 := by norm_num

theorem pr_5531 : Nat.Prime 5531 := by norm_num

theorem pr_5569 : Nat.Prime 5569 := by norm_num

theorem pr_5639 : Nat.Prime 5639 := by norm_num

theorem pr_5807 : Nat.Prime 5807 := by norm_num

theorem pr_5813 : Nat.Prime 5813 := by norm_num

theorem pr_5827 : Nat.Prime 5827 := by norm_num

theorem pr_5849 : Nat.Prime 5849 := by norm_num

theorem pr_5857 : Nat.Prime 5857 := by norm_num

theorem pr_5861 : Nat.Prime 5861 := by norm_num

theorem pr_5981 : Nat.Prime 5981 := by norm_num

theorem pr_6043 : Nat.Prime 6043 := by norm_num

theorem pr_6101 : Nat.Prime 6101 := by norm_num

theorem pr_6133 : Nat.Prime 6133 := by norm_num

theorem pr_6247 : Nat.Prime 6247 := by norm_num

theorem pr_6263 : Nat.Prime 6263 := by norm_num

theorem pr_6269 : Nat.Prime 6269 := by norm_num

theorem pr_6361 : Nat.Prime 6361 := by norm_num

theorem pr_6451 : Nat.Prime 6451 := by norm_num

theorem pr_6599 : Nat.Prime 6599 := by norm_num

theorem pr_6691 : Nat.Prime 6691 := by norm_num

theorem pr_6703 : Nat.Prime 6703 := by norm_num

theorem pr_6827 : Nat.Prime 6827 := by norm_num

theorem pr_6863 : Nat.Prime 6863 := by norm_num

theorem pr_6869 : Nat.Prime 6869 := by norm_num

theorem pr_7027 : Nat.Prime 7027 := by norm_num

theorem pr_7151 : Nat.Prime 7151 := by norm_num

theorem pr_7237 : Nat.Prime 7237 := by norm_num

theorem pr_7417 : Nat.Prime 7417 := by norm_num

theorem pr_7451 : Nat.Prime 7451 := by norm_num

theorem pr_7753 : Nat.Prime 7753 := by norm_num

theorem pr_7789 : Nat.Prime 7789 := by norm_num

theorem pr_7829 : Nat.Prime 7829 := by norm_num

theorem pr_7951 : Nat.Prime 7951 := by norm_num

theorem pr_8011 : Nat.Prime 8011 := by norm_num

theorem pr_8093 : Nat.Prime 8093 := by norm_num

theorem pr_8101 : Nat.Prime 8101 := by norm_num

theorem pr_8191 : Nat.Prime 8191 := by norm_num

theorem pr_8443 : Nat.Prime 8443 := by norm_num

theorem pr_8539 : Nat.Prime 8539 := by norm_num

theorem pr_8681 : Nat.Prime 8681 := by norm_num

theorem pr_8731 : Nat.Prime 8731 := by norm_num

theorem pr_8819 : Nat.Prime 8819 := by norm_num

theorem pr_8893 : Nat.Prime 8893 := by norm_num

theorem pr_8951 : Nat.Prime 8951 := by norm_num

theorem pr_8971 : Nat.Prime 8971 := by norm_num

theorem pr_9137 : Nat.Prime 9137 := by norm_num

theorem pr_9277 : Nat.Prime 9277 := by norm_num

theorem pr_9719 : Nat.Prime 9719 := by norm_num

theorem pr_9833 : Nat.Prime 9833 := by norm_num

theorem pr_9871 : Nat.Prime 9871 := by norm_num

theorem pr_10061 : Nat.Prime 10061 :=
  lucas_cert 10061 3 2 [2, 2, 5, 503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10273 : Nat.Prime 10273 :=
  lucas_cert 10273 10 2 [2, 2, 2, 2, 2, 3, 107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10657 : Nat.Prime 10657 :=
  lucas_cert 10657 7 2 [2, 2, 2, 2, 2, 3, 3, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11279 : Nat.Prime 11279 :=
  lucas_cert 11279 7 2 [2, 5639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_5639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11329 : Nat.Prime 11329 :=
  lucas_cert 11329 7 2 [2, 2, 2, 2, 2, 2, 3, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11717 : Nat.Prime 11717 :=
  lucas_cert 11717 2 2 [2, 2, 29, 101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_29, pr_101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11969 : Nat.Prime 11969 :=
  lucas_cert 11969 3 2 [2, 2, 2, 2, 2, 2, 11, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_11, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12409 : Nat.Prime 12409 :=
  lucas_cert 12409 7 2 [2, 2, 2, 3, 11, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12503 : Nat.Prime 12503 :=
  lucas_cert 12503 5 2 [2, 7, 19, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_19, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12527 : Nat.Prime 12527 :=
  lucas_cert 12527 5 2 [2, 6263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_6263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12583 : Nat.Prime 12583 :=
  lucas_cert 12583 5 2 [2, 3, 3, 3, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12757 : Nat.Prime 12757 :=
  lucas_cert 12757 2 2 [2, 2, 3, 1063]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1063])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13049 : Nat.Prime 13049 :=
  lucas_cert 13049 3 2 [2, 2, 2, 7, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14011 : Nat.Prime 14011 :=
  lucas_cert 14011 2 2 [2, 3, 5, 467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14051 : Nat.Prime 14051 :=
  lucas_cert 14051 2 2 [2, 5, 5, 281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14057 : Nat.Prime 14057 :=
  lucas_cert 14057 3 2 [2, 2, 2, 7, 251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14153 : Nat.Prime 14153 :=
  lucas_cert 14153 3 2 [2, 2, 2, 29, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_29, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14177 : Nat.Prime 14177 :=
  lucas_cert 14177 3 2 [2, 2, 2, 2, 2, 443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14303 : Nat.Prime 14303 :=
  lucas_cert 14303 5 2 [2, 7151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_7151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14321 : Nat.Prime 14321 :=
  lucas_cert 14321 3 2 [2, 2, 2, 2, 5, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14827 : Nat.Prime 14827 :=
  lucas_cert 14827 2 2 [2, 3, 7, 353]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_353])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14951 : Nat.Prime 14951 :=
  lucas_cert 14951 19 2 [2, 5, 5, 13, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_13, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15271 : Nat.Prime 15271 :=
  lucas_cert 15271 11 2 [2, 3, 5, 509]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_509])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15451 : Nat.Prime 15451 :=
  lucas_cert 15451 3 2 [2, 3, 5, 5, 103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15823 : Nat.Prime 15823 :=
  lucas_cert 15823 3 2 [2, 3, 3, 3, 293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16091 : Nat.Prime 16091 :=
  lucas_cert 16091 6 2 [2, 5, 1609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_1609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16921 : Nat.Prime 16921 :=
  lucas_cert 16921 17 2 [2, 2, 2, 3, 3, 5, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17203 : Nat.Prime 17203 :=
  lucas_cert 17203 2 2 [2, 3, 47, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_47, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17539 : Nat.Prime 17539 :=
  lucas_cert 17539 3 2 [2, 3, 37, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_37, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17903 : Nat.Prime 17903 :=
  lucas_cert 17903 5 2 [2, 8951]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_8951])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17921 : Nat.Prime 17921 :=
  lucas_cert 17921 3 2 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_7])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17981 : Nat.Prime 17981 :=
  lucas_cert 17981 2 2 [2, 2, 5, 29, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_29, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18061 : Nat.Prime 18061 :=
  lucas_cert 18061 6 2 [2, 2, 3, 5, 7, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_7, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18149 : Nat.Prime 18149 :=
  lucas_cert 18149 2 2 [2, 2, 13, 349]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_349])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18503 : Nat.Prime 18503 :=
  lucas_cert 18503 5 2 [2, 11, 29, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_29, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18773 : Nat.Prime 18773 :=
  lucas_cert 18773 2 2 [2, 2, 13, 19, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_19, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18803 : Nat.Prime 18803 :=
  lucas_cert 18803 5 2 [2, 7, 17, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_17, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19421 : Nat.Prime 19421 :=
  lucas_cert 19421 3 2 [2, 2, 5, 971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19469 : Nat.Prime 19469 :=
  lucas_cert 19469 2 2 [2, 2, 31, 157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_31, pr_157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19553 : Nat.Prime 19553 :=
  lucas_cert 19553 3 2 [2, 2, 2, 2, 2, 13, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20369 : Nat.Prime 20369 :=
  lucas_cert 20369 3 2 [2, 2, 2, 2, 19, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_19, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20639 : Nat.Prime 20639 :=
  lucas_cert 20639 11 2 [2, 17, 607]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_607])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21139 : Nat.Prime 21139 :=
  lucas_cert 21139 2 2 [2, 3, 13, 271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21283 : Nat.Prime 21283 :=
  lucas_cert 21283 11 2 [2, 3, 3547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21377 : Nat.Prime 21377 :=
  lucas_cert 21377 3 2 [2, 2, 2, 2, 2, 2, 2, 167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21433 : Nat.Prime 21433 :=
  lucas_cert 21433 5 2 [2, 2, 2, 3, 19, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_19, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22409 : Nat.Prime 22409 :=
  lucas_cert 22409 3 2 [2, 2, 2, 2801]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2801])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23279 : Nat.Prime 23279 :=
  lucas_cert 23279 7 2 [2, 103, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_103, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23311 : Nat.Prime 23311 :=
  lucas_cert 23311 3 2 [2, 3, 3, 5, 7, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23753 : Nat.Prime 23753 :=
  lucas_cert 23753 3 2 [2, 2, 2, 2969]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2969])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24517 : Nat.Prime 24517 :=
  lucas_cert 24517 5 2 [2, 2, 3, 3, 3, 227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24631 : Nat.Prime 24631 :=
  lucas_cert 24631 3 2 [2, 3, 5, 821]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_821])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25153 : Nat.Prime 25153 :=
  lucas_cert 25153 10 2 [2, 2, 2, 2, 2, 2, 3, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25849 : Nat.Prime 25849 :=
  lucas_cert 25849 7 2 [2, 2, 2, 3, 3, 359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26099 : Nat.Prime 26099 :=
  lucas_cert 26099 2 2 [2, 13049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_13049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26339 : Nat.Prime 26339 :=
  lucas_cert 26339 2 2 [2, 13, 1013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_1013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26393 : Nat.Prime 26393 :=
  lucas_cert 26393 3 2 [2, 2, 2, 3299]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3299])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26729 : Nat.Prime 26729 :=
  lucas_cert 26729 3 2 [2, 2, 2, 13, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27191 : Nat.Prime 27191 :=
  lucas_cert 27191 26 2 [2, 5, 2719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_2719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27281 : Nat.Prime 27281 :=
  lucas_cert 27281 6 2 [2, 2, 2, 2, 5, 11, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_11, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27791 : Nat.Prime 27791 :=
  lucas_cert 27791 7 2 [2, 5, 7, 397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27943 : Nat.Prime 27943 :=
  lucas_cert 27943 5 2 [2, 3, 4657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_4657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28109 : Nat.Prime 28109 :=
  lucas_cert 28109 2 2 [2, 2, 7027]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7027])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28793 : Nat.Prime 28793 :=
  lucas_cert 28793 3 2 [2, 2, 2, 59, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_59, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29191 : Nat.Prime 29191 :=
  lucas_cert 29191 7 2 [2, 3, 5, 7, 139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29669 : Nat.Prime 29669 :=
  lucas_cert 29669 2 2 [2, 2, 7417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30427 : Nat.Prime 30427 :=
  lucas_cert 30427 5 2 [2, 3, 11, 461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31981 : Nat.Prime 31981 :=
  lucas_cert 31981 6 2 [2, 2, 3, 5, 13, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_13, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33617 : Nat.Prime 33617 :=
  lucas_cert 33617 3 2 [2, 2, 2, 2, 11, 191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33773 : Nat.Prime 33773 :=
  lucas_cert 33773 2 2 [2, 2, 8443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_8443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34157 : Nat.Prime 34157 :=
  lucas_cert 34157 2 2 [2, 2, 8539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_8539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34337 : Nat.Prime 34337 :=
  lucas_cert 34337 3 2 [2, 2, 2, 2, 2, 29, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_29, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34673 : Nat.Prime 34673 :=
  lucas_cert 34673 3 2 [2, 2, 2, 2, 11, 197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35963 : Nat.Prime 35963 :=
  lucas_cert 35963 2 2 [2, 17981]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_17981])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36457 : Nat.Prime 36457 :=
  lucas_cert 36457 5 2 [2, 2, 2, 3, 7, 7, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39107 : Nat.Prime 39107 :=
  lucas_cert 39107 2 2 [2, 19553]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_19553])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39343 : Nat.Prime 39343 :=
  lucas_cert 39343 3 2 [2, 3, 79, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_79, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39703 : Nat.Prime 39703 :=
  lucas_cert 39703 5 2 [2, 3, 13, 509]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_509])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41179 : Nat.Prime 41179 :=
  lucas_cert 41179 3 2 [2, 3, 6863]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_6863])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41399 : Nat.Prime 41399 :=
  lucas_cert 41399 7 2 [2, 7, 2957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_2957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41413 : Nat.Prime 41413 :=
  lucas_cert 41413 6 2 [2, 2, 3, 7, 17, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_17, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43691 : Nat.Prime 43691 :=
  lucas_cert 43691 6 2 [2, 5, 17, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44029 : Nat.Prime 44029 :=
  lucas_cert 44029 6 2 [2, 2, 3, 3, 1223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_1223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44909 : Nat.Prime 44909 :=
  lucas_cert 44909 2 2 [2, 2, 103, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_103, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_46589 : Nat.Prime 46589 :=
  lucas_cert 46589 2 2 [2, 2, 19, 613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_47507 : Nat.Prime 47507 :=
  lucas_cert 47507 2 2 [2, 23753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_23753])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48539 : Nat.Prime 48539 :=
  lucas_cert 48539 2 2 [2, 7, 3467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_3467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48817 : Nat.Prime 48817 :=
  lucas_cert 48817 5 2 [2, 2, 2, 2, 3, 3, 3, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49613 : Nat.Prime 49613 :=
  lucas_cert 49613 2 2 [2, 2, 79, 157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_79, pr_157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49663 : Nat.Prime 49663 :=
  lucas_cert 49663 3 2 [2, 3, 3, 31, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_31, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50033 : Nat.Prime 50033 :=
  lucas_cert 50033 5 2 [2, 2, 2, 2, 53, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_53, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53593 : Nat.Prime 53593 :=
  lucas_cert 53593 5 2 [2, 2, 2, 3, 7, 11, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_11, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53639 : Nat.Prime 53639 :=
  lucas_cert 53639 11 2 [2, 13, 2063]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_2063])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_56659 : Nat.Prime 56659 :=
  lucas_cert 56659 2 2 [2, 3, 7, 19, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_19, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57587 : Nat.Prime 57587 :=
  lucas_cert 57587 2 2 [2, 28793]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_28793])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61141 : Nat.Prime 61141 :=
  lucas_cert 61141 6 2 [2, 2, 3, 5, 1019]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_1019])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_63097 : Nat.Prime 63097 :=
  lucas_cert 63097 5 2 [2, 2, 2, 3, 11, 239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_63317 : Nat.Prime 63317 :=
  lucas_cert 63317 2 2 [2, 2, 11, 1439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_1439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_63467 : Nat.Prime 63467 :=
  lucas_cert 63467 2 2 [2, 13, 2441]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_2441])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_64439 : Nat.Prime 64439 :=
  lucas_cert 64439 7 2 [2, 11, 29, 101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_29, pr_101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65437 : Nat.Prime 65437 :=
  lucas_cert 65437 6 2 [2, 2, 3, 7, 19, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_19, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65899 : Nat.Prime 65899 :=
  lucas_cert 65899 3 3 [2, 3, 3, 7, 523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65993 : Nat.Prime 65993 :=
  lucas_cert 65993 3 3 [2, 2, 2, 73, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_73, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_66373 : Nat.Prime 66373 :=
  lucas_cert 66373 2 3 [2, 2, 3, 5531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_69431 : Nat.Prime 69431 :=
  lucas_cert 69431 13 3 [2, 5, 53, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_53, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70271 : Nat.Prime 70271 :=
  lucas_cert 70271 11 3 [2, 5, 7027]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7027])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71429 : Nat.Prime 71429 :=
  lucas_cert 71429 2 3 [2, 2, 7, 2551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_2551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_74587 : Nat.Prime 74587 :=
  lucas_cert 74587 2 3 [2, 3, 31, 401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79241 : Nat.Prime 79241 :=
  lucas_cert 79241 3 3 [2, 2, 2, 5, 7, 283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_7, pr_283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_81937 : Nat.Prime 81937 :=
  lucas_cert 81937 5 3 [2, 2, 2, 2, 3, 3, 569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_81943 : Nat.Prime 81943 :=
  lucas_cert 81943 5 3 [2, 3, 7, 1951]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_1951])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_84701 : Nat.Prime 84701 :=
  lucas_cert 84701 2 3 [2, 2, 5, 5, 7, 11, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_7, pr_11, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_85733 : Nat.Prime 85733 :=
  lucas_cert 85733 2 3 [2, 2, 21433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_21433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86171 : Nat.Prime 86171 :=
  lucas_cert 86171 7 3 [2, 5, 7, 1231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_1231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_89269 : Nat.Prime 89269 :=
  lucas_cert 89269 2 3 [2, 2, 3, 43, 173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_43, pr_173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_90473 : Nat.Prime 90473 :=
  lucas_cert 90473 3 3 [2, 2, 2, 43, 263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_43, pr_263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_91591 : Nat.Prime 91591 :=
  lucas_cert 91591 3 3 [2, 3, 5, 43, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_43, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_91757 : Nat.Prime 91757 :=
  lucas_cert 91757 2 3 [2, 2, 7, 29, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_29, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_92251 : Nat.Prime 92251 :=
  lucas_cert 92251 2 3 [2, 3, 3, 5, 5, 5, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_5, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_92737 : Nat.Prime 92737 :=
  lucas_cert 92737 5 3 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_93131 : Nat.Prime 93131 :=
  lucas_cert 93131 6 3 [2, 5, 67, 139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_67, pr_139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_94543 : Nat.Prime 94543 :=
  lucas_cert 94543 3 3 [2, 3, 7, 2251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_2251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_94561 : Nat.Prime 94561 :=
  lucas_cert 94561 14 3 [2, 2, 2, 2, 2, 3, 5, 197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_98897 : Nat.Prime 98897 :=
  lucas_cert 98897 3 3 [2, 2, 2, 2, 7, 883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_101527 : Nat.Prime 101527 :=
  lucas_cert 101527 5 3 [2, 3, 16921]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_16921])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106363 : Nat.Prime 106363 :=
  lucas_cert 106363 2 3 [2, 3, 3, 19, 311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_19, pr_311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106681 : Nat.Prime 106681 :=
  lucas_cert 106681 23 3 [2, 2, 2, 3, 5, 7, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_108943 : Nat.Prime 108943 :=
  lucas_cert 108943 3 3 [2, 3, 67, 271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_67, pr_271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_111773 : Nat.Prime 111773 :=
  lucas_cert 111773 2 3 [2, 2, 27943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_27943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_113899 : Nat.Prime 113899 :=
  lucas_cert 113899 2 3 [2, 3, 41, 463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_41, pr_463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_115963 : Nat.Prime 115963 :=
  lucas_cert 115963 2 3 [2, 3, 7, 11, 251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_116131 : Nat.Prime 116131 :=
  lucas_cert 116131 2 3 [2, 3, 5, 7, 7, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_7, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_117241 : Nat.Prime 117241 :=
  lucas_cert 117241 13 3 [2, 2, 2, 3, 5, 977]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_977])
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

theorem pr_125717 : Nat.Prime 125717 :=
  lucas_cert 125717 2 3 [2, 2, 53, 593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_53, pr_593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_131071 : Nat.Prime 131071 :=
  lucas_cert 131071 3 3 [2, 3, 5, 17, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_138241 : Nat.Prime 138241 :=
  lucas_cert 138241 7 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_138763 : Nat.Prime 138763 :=
  lucas_cert 138763 2 3 [2, 3, 3, 13, 593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_140111 : Nat.Prime 140111 :=
  lucas_cert 140111 11 3 [2, 5, 14011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_14011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_140351 : Nat.Prime 140351 :=
  lucas_cert 140351 28 3 [2, 5, 5, 7, 401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_145193 : Nat.Prime 145193 :=
  lucas_cert 145193 3 3 [2, 2, 2, 18149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_18149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_147629 : Nat.Prime 147629 :=
  lucas_cert 147629 2 3 [2, 2, 13, 17, 167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_17, pr_167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_147787 : Nat.Prime 147787 :=
  lucas_cert 147787 3 3 [2, 3, 24631]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_24631])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_152041 : Nat.Prime 152041 :=
  lucas_cert 152041 11 3 [2, 2, 2, 3, 5, 7, 181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_153437 : Nat.Prime 153437 :=
  lucas_cert 153437 2 3 [2, 2, 89, 431]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_89, pr_431])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_154723 : Nat.Prime 154723 :=
  lucas_cert 154723 7 3 [2, 3, 107, 241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_107, pr_241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_156619 : Nat.Prime 156619 :=
  lucas_cert 156619 11 3 [2, 3, 3, 7, 11, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_11, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_163147 : Nat.Prime 163147 :=
  lucas_cert 163147 2 3 [2, 3, 27191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_27191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_169831 : Nat.Prime 169831 :=
  lucas_cert 169831 7 3 [2, 3, 3, 3, 5, 17, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_17, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_169913 : Nat.Prime 169913 :=
  lucas_cert 169913 3 3 [2, 2, 2, 67, 317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_67, pr_317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_170761 : Nat.Prime 170761 :=
  lucas_cert 170761 14 3 [2, 2, 2, 3, 5, 1423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_1423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_171293 : Nat.Prime 171293 :=
  lucas_cert 171293 5 3 [2, 2, 11, 17, 229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_17, pr_229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_171467 : Nat.Prime 171467 :=
  lucas_cert 171467 2 3 [2, 85733]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_85733])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_174763 : Nat.Prime 174763 :=
  lucas_cert 174763 17 3 [2, 3, 3, 7, 19, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_19, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_177679 : Nat.Prime 177679 :=
  lucas_cert 177679 6 3 [2, 3, 3, 9871]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_9871])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_178481 : Nat.Prime 178481 :=
  lucas_cert 178481 3 3 [2, 2, 2, 2, 5, 23, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_23, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_179393 : Nat.Prime 179393 :=
  lucas_cert 179393 3 3 [2, 2, 2, 2, 2, 2, 2803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_190763 : Nat.Prime 190763 :=
  lucas_cert 190763 11 3 [2, 11, 13, 23, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_13, pr_23, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_195241 : Nat.Prime 195241 :=
  lucas_cert 195241 11 3 [2, 2, 2, 3, 5, 1627]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_1627])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_196181 : Nat.Prime 196181 :=
  lucas_cert 196181 3 3 [2, 2, 5, 17, 577]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_17, pr_577])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_200033 : Nat.Prime 200033 :=
  lucas_cert 200033 3 3 [2, 2, 2, 2, 2, 7, 19, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_19, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_200731 : Nat.Prime 200731 :=
  lucas_cert 200731 3 3 [2, 3, 5, 6691]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_6691])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_205529 : Nat.Prime 205529 :=
  lucas_cert 205529 3 3 [2, 2, 2, 23, 1117]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_1117])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_211217 : Nat.Prime 211217 :=
  lucas_cert 211217 3 3 [2, 2, 2, 2, 43, 307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_43, pr_307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_211657 : Nat.Prime 211657 :=
  lucas_cert 211657 5 3 [2, 2, 2, 3, 8819]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_8819])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_215273 : Nat.Prime 215273 :=
  lucas_cert 215273 3 3 [2, 2, 2, 71, 379]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_71, pr_379])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_233113 : Nat.Prime 233113 :=
  lucas_cert 233113 7 3 [2, 2, 2, 3, 11, 883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_244429 : Nat.Prime 244429 :=
  lucas_cert 244429 6 3 [2, 2, 3, 20369]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_20369])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_245171 : Nat.Prime 245171 :=
  lucas_cert 245171 2 3 [2, 5, 24517]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_24517])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_255869 : Nat.Prime 255869 :=
  lucas_cert 255869 2 3 [2, 2, 47, 1361]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_47, pr_1361])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_265273 : Nat.Prime 265273 :=
  lucas_cert 265273 5 3 [2, 2, 2, 3, 7, 1579]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_1579])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_268501 : Nat.Prime 268501 :=
  lucas_cert 268501 6 3 [2, 2, 3, 5, 5, 5, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_268937 : Nat.Prime 268937 :=
  lucas_cert 268937 3 3 [2, 2, 2, 33617]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_33617])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_270841 : Nat.Prime 270841 :=
  lucas_cert 270841 17 3 [2, 2, 2, 3, 5, 37, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_37, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_277751 : Nat.Prime 277751 :=
  lucas_cert 277751 11 3 [2, 5, 5, 5, 11, 101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_11, pr_101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_278557 : Nat.Prime 278557 :=
  lucas_cert 278557 2 3 [2, 2, 3, 139, 167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_139, pr_167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_281317 : Nat.Prime 281317 :=
  lucas_cert 281317 2 3 [2, 2, 3, 7, 17, 197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_17, pr_197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_284083 : Nat.Prime 284083 :=
  lucas_cert 284083 3 3 [2, 3, 113, 419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_113, pr_419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_284521 : Nat.Prime 284521 :=
  lucas_cert 284521 14 3 [2, 2, 2, 3, 5, 2371]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_2371])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_299371 : Nat.Prime 299371 :=
  lucas_cert 299371 7 3 [2, 3, 5, 17, 587]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_587])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_304363 : Nat.Prime 304363 :=
  lucas_cert 304363 3 3 [2, 3, 3, 37, 457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_37, pr_457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_305029 : Nat.Prime 305029 :=
  lucas_cert 305029 10 3 [2, 2, 3, 3, 37, 229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_37, pr_229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_309929 : Nat.Prime 309929 :=
  lucas_cert 309929 3 3 [2, 2, 2, 19, 2039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_19, pr_2039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_321679 : Nat.Prime 321679 :=
  lucas_cert 321679 3 3 [2, 3, 3, 3, 7, 23, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_23, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_331841 : Nat.Prime 331841 :=
  lucas_cert 331841 6 3 [2, 2, 2, 2, 2, 2, 5, 17, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_17, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_339527 : Nat.Prime 339527 :=
  lucas_cert 339527 10 3 [2, 11, 11, 23, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_11, pr_23, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_341953 : Nat.Prime 341953 :=
  lucas_cert 341953 7 3 [2, 2, 2, 2, 2, 2, 3, 13, 137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_13, pr_137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_359291 : Nat.Prime 359291 :=
  lucas_cert 359291 2 3 [2, 5, 19, 31, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_19, pr_31, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_359753 : Nat.Prime 359753 :=
  lucas_cert 359753 5 3 [2, 2, 2, 193, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_193, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_366461 : Nat.Prime 366461 :=
  lucas_cert 366461 2 3 [2, 2, 5, 73, 251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_73, pr_251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_392363 : Nat.Prime 392363 :=
  lucas_cert 392363 2 3 [2, 196181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_196181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_409891 : Nat.Prime 409891 :=
  lucas_cert 409891 14 3 [2, 3, 5, 13, 1051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_13, pr_1051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_414131 : Nat.Prime 414131 :=
  lucas_cert 414131 2 3 [2, 5, 41413]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_41413])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_455597 : Nat.Prime 455597 :=
  lucas_cert 455597 2 3 [2, 2, 113899]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_113899])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_459317 : Nat.Prime 459317 :=
  lucas_cert 459317 2 3 [2, 2, 11, 11, 13, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_11, pr_13, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_462437 : Nat.Prime 462437 :=
  lucas_cert 462437 2 3 [2, 2, 13, 8893]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_8893])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_464311 : Nat.Prime 464311 :=
  lucas_cert 464311 3 3 [2, 3, 3, 5, 7, 11, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_11, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_481123 : Nat.Prime 481123 :=
  lucas_cert 481123 2 3 [2, 3, 3, 26729]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_26729])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_486833 : Nat.Prime 486833 :=
  lucas_cert 486833 3 3 [2, 2, 2, 2, 30427]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_30427])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_490631 : Nat.Prime 490631 :=
  lucas_cert 490631 7 3 [2, 5, 7, 43, 163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_43, pr_163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_491059 : Nat.Prime 491059 :=
  lucas_cert 491059 3 3 [2, 3, 3, 27281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_27281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_521981 : Nat.Prime 521981 :=
  lucas_cert 521981 2 3 [2, 2, 5, 26099]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_26099])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_524287 : Nat.Prime 524287 :=
  lucas_cert 524287 3 3 [2, 3, 3, 3, 7, 19, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_19, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_527921 : Nat.Prime 527921 :=
  lucas_cert 527921 3 3 [2, 2, 2, 2, 5, 6599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_6599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_543509 : Nat.Prime 543509 :=
  lucas_cert 543509 2 3 [2, 2, 7, 7, 47, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_7, pr_47, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_548221 : Nat.Prime 548221 :=
  lucas_cert 548221 2 3 [2, 2, 3, 5, 9137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_9137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_555053 : Nat.Prime 555053 :=
  lucas_cert 555053 2 3 [2, 2, 138763]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_138763])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_568679 : Nat.Prime 568679 :=
  lucas_cert 568679 11 3 [2, 11, 25849]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_25849])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_587123 : Nat.Prime 587123 :=
  lucas_cert 587123 2 3 [2, 43, 6827]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_43, pr_6827])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_587897 : Nat.Prime 587897 :=
  lucas_cert 587897 3 3 [2, 2, 2, 43, 1709]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_43, pr_1709])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_616387 : Nat.Prime 616387 :=
  lucas_cert 616387 2 3 [2, 3, 17, 6043]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_6043])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_647219 : Nat.Prime 647219 :=
  lucas_cert 647219 6 3 [2, 11, 13, 31, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_13, pr_31, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_649657 : Nat.Prime 649657 :=
  lucas_cert 649657 5 3 [2, 2, 2, 3, 3, 7, 1289]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_1289])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_650099 : Nat.Prime 650099 :=
  lucas_cert 650099 2 3 [2, 53, 6133]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_53, pr_6133])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_664441 : Nat.Prime 664441 :=
  lucas_cert 664441 23 3 [2, 2, 2, 3, 5, 7, 7, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_7, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_666427 : Nat.Prime 666427 :=
  lucas_cert 666427 5 3 [2, 3, 109, 1019]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_109, pr_1019])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_672127 : Nat.Prime 672127 :=
  lucas_cert 672127 5 3 [2, 3, 7, 13, 1231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_13, pr_1231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_674273 : Nat.Prime 674273 :=
  lucas_cert 674273 3 3 [2, 2, 2, 2, 2, 19, 1109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_19, pr_1109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_699053 : Nat.Prime 699053 :=
  lucas_cert 699053 2 3 [2, 2, 174763]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_174763])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_711793 : Nat.Prime 711793 :=
  lucas_cert 711793 5 3 [2, 2, 2, 2, 3, 3, 4943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_4943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_732923 : Nat.Prime 732923 :=
  lucas_cert 732923 2 3 [2, 366461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_366461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_735019 : Nat.Prime 735019 :=
  lucas_cert 735019 3 3 [2, 3, 122503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_122503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_747619 : Nat.Prime 747619 :=
  lucas_cert 747619 17 3 [2, 3, 53, 2351]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_53, pr_2351])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_805327 : Nat.Prime 805327 :=
  lucas_cert 805327 3 3 [2, 3, 79, 1699]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_79, pr_1699])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_838631 : Nat.Prime 838631 :=
  lucas_cert 838631 31 3 [2, 5, 13, 6451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_6451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_856549 : Nat.Prime 856549 :=
  lucas_cert 856549 6 3 [2, 2, 3, 3, 3, 7, 11, 103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_11, pr_103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_870031 : Nat.Prime 870031 :=
  lucas_cert 870031 6 3 [2, 3, 3, 5, 7, 1381]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_1381])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_889901 : Nat.Prime 889901 :=
  lucas_cert 889901 2 3 [2, 2, 5, 5, 11, 809]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_11, pr_809])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_961957 : Nat.Prime 961957 :=
  lucas_cert 961957 2 3 [2, 2, 3, 3, 3, 3, 2969]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_2969])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_983431 : Nat.Prime 983431 :=
  lucas_cert 983431 14 3 [2, 3, 3, 5, 7, 7, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_7, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1020797 : Nat.Prime 1020797 :=
  lucas_cert 1020797 2 3 [2, 2, 7, 36457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_36457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1024711 : Nat.Prime 1024711 :=
  lucas_cert 1024711 6 3 [2, 3, 5, 34157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_34157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1058389 : Nat.Prime 1058389 :=
  lucas_cert 1058389 2 3 [2, 2, 3, 89, 991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_89, pr_991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1071229 : Nat.Prime 1071229 :=
  lucas_cert 1071229 10 3 [2, 2, 3, 89269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_89269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1174247 : Nat.Prime 1174247 :=
  lucas_cert 1174247 5 3 [2, 587123]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_587123])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1184173 : Nat.Prime 1184173 :=
  lucas_cert 1184173 2 3 [2, 2, 3, 11, 8971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_8971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1217423 : Nat.Prime 1217423 :=
  lucas_cert 1217423 5 3 [2, 127, 4793]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_127, pr_4793])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1238761 : Nat.Prime 1238761 :=
  lucas_cert 1238761 11 3 [2, 2, 2, 3, 3, 3, 5, 31, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_31, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1267303 : Nat.Prime 1267303 :=
  lucas_cert 1267303 3 3 [2, 3, 211217]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_211217])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1300639 : Nat.Prime 1300639 :=
  lucas_cert 1300639 3 3 [2, 3, 239, 907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_239, pr_907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1348547 : Nat.Prime 1348547 :=
  lucas_cert 1348547 2 3 [2, 674273]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_674273])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1382519 : Nat.Prime 1382519 :=
  lucas_cert 1382519 13 3 [2, 463, 1493]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_463, pr_1493])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1406441 : Nat.Prime 1406441 :=
  lucas_cert 1406441 15 3 [2, 2, 2, 5, 7, 5023]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_7, pr_5023])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1426289 : Nat.Prime 1426289 :=
  lucas_cert 1426289 3 3 [2, 2, 2, 2, 97, 919]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_97, pr_919])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1434929 : Nat.Prime 1434929 :=
  lucas_cert 1434929 3 3 [2, 2, 2, 2, 11, 31, 263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_31, pr_263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1456267 : Nat.Prime 1456267 :=
  lucas_cert 1456267 7 3 [2, 3, 7, 34673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_34673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1465847 : Nat.Prime 1465847 :=
  lucas_cert 1465847 5 3 [2, 732923]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_732923])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1468561 : Nat.Prime 1468561 :=
  lucas_cert 1468561 7 3 [2, 2, 2, 2, 3, 5, 29, 211]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_29, pr_211])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1564921 : Nat.Prime 1564921 :=
  lucas_cert 1564921 13 3 [2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_5, pr_7, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1578727 : Nat.Prime 1578727 :=
  lucas_cert 1578727 3 3 [2, 3, 3, 229, 383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_229, pr_383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1581869 : Nat.Prime 1581869 :=
  lucas_cert 1581869 2 3 [2, 2, 31, 12757]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_31, pr_12757])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1607791 : Nat.Prime 1607791 :=
  lucas_cert 1607791 3 3 [2, 3, 5, 53593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_53593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1654889 : Nat.Prime 1654889 :=
  lucas_cert 1654889 3 3 [2, 2, 2, 269, 769]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_269, pr_769])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1707611 : Nat.Prime 1707611 :=
  lucas_cert 1707611 2 3 [2, 5, 170761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_170761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1765891 : Nat.Prime 1765891 :=
  lucas_cert 1765891 3 3 [2, 3, 3, 5, 7, 2803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_2803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1766399 : Nat.Prime 1766399 :=
  lucas_cert 1766399 13 3 [2, 151, 5849]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_151, pr_5849])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1868569 : Nat.Prime 1868569 :=
  lucas_cert 1868569 11 3 [2, 2, 2, 3, 13, 53, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_13, pr_53, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2099863 : Nat.Prime 2099863 :=
  lucas_cert 2099863 3 3 [2, 3, 3, 43, 2713]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_43, pr_2713])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2473813 : Nat.Prime 2473813 :=
  lucas_cert 2473813 2 3 [2, 2, 3, 3, 11, 6247]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_11, pr_6247])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2741009 : Nat.Prime 2741009 :=
  lucas_cert 2741009 3 3 [2, 2, 2, 2, 163, 1051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_163, pr_1051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2741779 : Nat.Prime 2741779 :=
  lucas_cert 2741779 2 3 [2, 3, 3, 13, 11717]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_11717])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2796203 : Nat.Prime 2796203 :=
  lucas_cert 2796203 5 3 [2, 23, 89, 683]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_89, pr_683])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2812883 : Nat.Prime 2812883 :=
  lucas_cert 2812883 2 3 [2, 1406441]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_1406441])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3033169 : Nat.Prime 3033169 :=
  lucas_cert 3033169 7 3 [2, 2, 2, 2, 3, 29, 2179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_29, pr_2179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3163739 : Nat.Prime 3163739 :=
  lucas_cert 3163739 2 3 [2, 1581869]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_1581869])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3277721 : Nat.Prime 3277721 :=
  lucas_cert 3277721 3 3 [2, 2, 2, 5, 81943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_81943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3289327 : Nat.Prime 3289327 :=
  lucas_cert 3289327 3 3 [2, 3, 548221]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_548221])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3497779 : Nat.Prime 3497779 :=
  lucas_cert 3497779 2 3 [2, 3, 3, 317, 613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_317, pr_613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4036961 : Nat.Prime 4036961 :=
  lucas_cert 4036961 3 3 [2, 2, 2, 2, 2, 5, 23, 1097]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_23, pr_1097])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4061081 : Nat.Prime 4061081 :=
  lucas_cert 4061081 3 3 [2, 2, 2, 5, 101527]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_101527])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4531829 : Nat.Prime 4531829 :=
  lucas_cert 4531829 2 3 [2, 2, 7, 23, 31, 227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_23, pr_31, pr_227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5084171 : Nat.Prime 5084171 :=
  lucas_cert 5084171 2 3 [2, 5, 7, 13, 37, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_13, pr_37, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5265961 : Nat.Prime 5265961 :=
  lucas_cert 5265961 17 3 [2, 2, 2, 3, 5, 7, 6269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_6269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5281057 : Nat.Prime 5281057 :=
  lucas_cert 5281057 7 3 [2, 2, 2, 2, 2, 3, 3, 11, 1667]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_11, pr_1667])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5409427 : Nat.Prime 5409427 :=
  lucas_cert 5409427 3 3 [2, 3, 11, 11, 7451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_11, pr_7451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5419573 : Nat.Prime 5419573 :=
  lucas_cert 5419573 5 3 [2, 2, 3, 71, 6361]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_71, pr_6361])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5722891 : Nat.Prime 5722891 :=
  lucas_cert 5722891 2 3 [2, 3, 5, 190763]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_190763])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5773477 : Nat.Prime 5773477 :=
  lucas_cert 5773477 2 3 [2, 2, 3, 481123]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_481123])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5806487 : Nat.Prime 5806487 :=
  lucas_cert 5806487 5 3 [2, 7, 17, 31, 787]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_17, pr_31, pr_787])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5840251 : Nat.Prime 5840251 :=
  lucas_cert 5840251 3 3 [2, 3, 5, 5, 5, 13, 599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_5, pr_13, pr_599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6073159 : Nat.Prime 6073159 :=
  lucas_cert 6073159 17 3 [2, 3, 7, 7, 7, 13, 227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_7, pr_13, pr_227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6088153 : Nat.Prime 6088153 :=
  lucas_cert 6088153 5 3 [2, 2, 2, 3, 7, 7, 31, 167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_31, pr_167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6113711 : Nat.Prime 6113711 :=
  lucas_cert 6113711 13 3 [2, 5, 17, 35963]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_35963])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6137333 : Nat.Prime 6137333 :=
  lucas_cert 6137333 2 3 [2, 2, 61, 25153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_61, pr_25153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6555443 : Nat.Prime 6555443 :=
  lucas_cert 6555443 2 3 [2, 3277721]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_3277721])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7029023 : Nat.Prime 7029023 :=
  lucas_cert 7029023 5 3 [2, 7, 11, 13, 3511]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_13, pr_3511])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7327657 : Nat.Prime 7327657 :=
  lucas_cert 7327657 19 3 [2, 2, 2, 3, 3, 7, 7, 31, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_7, pr_31, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7543021 : Nat.Prime 7543021 :=
  lucas_cert 7543021 7 3 [2, 2, 3, 5, 125717]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_125717])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7623851 : Nat.Prime 7623851 :=
  lucas_cert 7623851 6 3 [2, 5, 5, 13, 37, 317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_13, pr_37, pr_317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7972141 : Nat.Prime 7972141 :=
  lucas_cert 7972141 2 3 [2, 2, 3, 5, 11, 47, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_11, pr_47, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8620289 : Nat.Prime 8620289 :=
  lucas_cert 8620289 3 3 [2, 2, 2, 2, 2, 2, 2, 2, 151, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_151, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8823593 : Nat.Prime 8823593 :=
  lucas_cert 8823593 3 3 [2, 2, 2, 31, 47, 757]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_31, pr_47, pr_757])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9106063 : Nat.Prime 9106063 :=
  lucas_cert 9106063 5 3 [2, 3, 7, 7, 47, 659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_47, pr_659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9883567 : Nat.Prime 9883567 :=
  lucas_cert 9883567 3 3 [2, 3, 3, 3, 7, 11, 2377]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_11, pr_2377])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9929459 : Nat.Prime 9929459 :=
  lucas_cert 9929459 6 3 [2, 7, 7, 11, 61, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_11, pr_61, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10113049 : Nat.Prime 10113049 :=
  lucas_cert 10113049 13 3 [2, 2, 2, 3, 3, 11, 113, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_11, pr_113, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10497583 : Nat.Prime 10497583 :=
  lucas_cert 10497583 3 3 [2, 3, 3, 233, 2503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_233, pr_2503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10592867 : Nat.Prime 10592867 :=
  lucas_cert 10592867 2 3 [2, 1171, 4523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_1171, pr_4523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11101061 : Nat.Prime 11101061 :=
  lucas_cert 11101061 7 3 [2, 2, 5, 555053]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_555053])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13264529 : Nat.Prime 13264529 :=
  lucas_cert 13264529 3 3 [2, 2, 2, 2, 31, 47, 569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_31, pr_47, pr_569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14600923 : Nat.Prime 14600923 :=
  lucas_cert 14600923 3 3 [2, 3, 7, 7, 49663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_49663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15058159 : Nat.Prime 15058159 :=
  lucas_cert 15058159 7 3 [2, 3, 17, 147629]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_147629])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15285323 : Nat.Prime 15285323 :=
  lucas_cert 15285323 2 3 [2, 13, 587897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_587897])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18837001 : Nat.Prime 18837001 :=
  lucas_cert 18837001 19 4 [2, 2, 2, 3, 3, 5, 5, 5, 7, 13, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_5, pr_7, pr_13, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20394401 : Nat.Prime 20394401 :=
  lucas_cert 20394401 3 4 [2, 2, 2, 2, 2, 5, 5, 13, 37, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_13, pr_37, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20543143 : Nat.Prime 20543143 :=
  lucas_cert 20543143 5 4 [2, 3, 19, 31, 5813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_31, pr_5813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21321481 : Nat.Prime 21321481 :=
  lucas_cert 21321481 7 4 [2, 2, 2, 3, 5, 177679]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_177679])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21427369 : Nat.Prime 21427369 :=
  lucas_cert 21427369 7 4 [2, 2, 2, 3, 251, 3557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_251, pr_3557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22382497 : Nat.Prime 22382497 :=
  lucas_cert 22382497 5 4 [2, 2, 2, 2, 2, 3, 3, 23, 31, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_23, pr_31, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24024271 : Nat.Prime 24024271 :=
  lucas_cert 24024271 3 4 [2, 3, 5, 71, 11279]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_71, pr_11279])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24146761 : Nat.Prime 24146761 :=
  lucas_cert 24146761 13 4 [2, 2, 2, 3, 5, 11, 11, 1663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_11, pr_11, pr_1663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24352613 : Nat.Prime 24352613 :=
  lucas_cert 24352613 2 4 [2, 2, 6088153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_6088153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24366487 : Nat.Prime 24366487 :=
  lucas_cert 24366487 5 4 [2, 3, 4061081]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_4061081])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25683803 : Nat.Prime 25683803 :=
  lucas_cert 25683803 2 4 [2, 223, 57587]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_223, pr_57587])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25713419 : Nat.Prime 25713419 :=
  lucas_cert 25713419 2 4 [2, 17, 47, 16091]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_47, pr_16091])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25781083 : Nat.Prime 25781083 :=
  lucas_cert 25781083 5 4 [2, 3, 37, 116131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_37, pr_116131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26212807 : Nat.Prime 26212807 :=
  lucas_cert 26212807 3 4 [2, 3, 3, 1456267]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1456267])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26295457 : Nat.Prime 26295457 :=
  lucas_cert 26295457 5 4 [2, 2, 2, 2, 2, 3, 11, 37, 673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_37, pr_673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26443799 : Nat.Prime 26443799 :=
  lucas_cert 26443799 7 4 [2, 47, 281317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_47, pr_281317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26970941 : Nat.Prime 26970941 :=
  lucas_cert 26970941 2 4 [2, 2, 5, 1348547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_1348547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28417087 : Nat.Prime 28417087 :=
  lucas_cert 28417087 3 4 [2, 3, 3, 1578727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1578727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28448881 : Nat.Prime 28448881 :=
  lucas_cert 28448881 7 4 [2, 2, 2, 2, 3, 5, 113, 1049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_113, pr_1049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28614059 : Nat.Prime 28614059 :=
  lucas_cert 28614059 2 4 [2, 11, 1300639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_1300639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29891233 : Nat.Prime 29891233 :=
  lucas_cert 29891233 5 4 [2, 2, 2, 2, 2, 3, 3, 7, 14827]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_14827])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30009107 : Nat.Prime 30009107 :=
  lucas_cert 30009107 2 4 [2, 727, 20639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_727, pr_20639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32456563 : Nat.Prime 32456563 :=
  lucas_cert 32456563 3 4 [2, 3, 5409427]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5409427])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33180457 : Nat.Prime 33180457 :=
  lucas_cert 33180457 5 4 [2, 2, 2, 3, 1382519]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_1382519])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33268033 : Nat.Prime 33268033 :=
  lucas_cert 33268033 5 4 [2, 2, 2, 2, 2, 2, 3, 3, 7, 37, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_37, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36085879 : Nat.Prime 36085879 :=
  lucas_cert 36085879 3 4 [2, 3, 3, 3, 37, 18061]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_37, pr_18061])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36358649 : Nat.Prime 36358649 :=
  lucas_cert 36358649 3 4 [2, 2, 2, 17, 83, 3221]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_83, pr_3221])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36900401 : Nat.Prime 36900401 :=
  lucas_cert 36900401 3 4 [2, 2, 2, 2, 5, 5, 92251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_92251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42985993 : Nat.Prime 42985993 :=
  lucas_cert 42985993 10 4 [2, 2, 2, 3, 7, 255869]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_255869])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43892911 : Nat.Prime 43892911 :=
  lucas_cert 43892911 21 4 [2, 3, 3, 5, 71, 6869]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_71, pr_6869])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50326799 : Nat.Prime 50326799 :=
  lucas_cert 50326799 19 4 [2, 127, 347, 571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_127, pr_347, pr_571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50530807 : Nat.Prime 50530807 :=
  lucas_cert 50530807 3 4 [2, 3, 3, 31, 137, 661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_31, pr_137, pr_661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53941883 : Nat.Prime 53941883 :=
  lucas_cert 53941883 2 4 [2, 26970941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_26970941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_59535601 : Nat.Prime 59535601 :=
  lucas_cert 59535601 19 4 [2, 2, 2, 2, 3, 5, 5, 49613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_49613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_63445607 : Nat.Prime 63445607 :=
  lucas_cert 63445607 5 4 [2, 7, 4531829]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_4531829])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65802697 : Nat.Prime 65802697 :=
  lucas_cert 65802697 5 4 [2, 2, 2, 3, 2741779]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_2741779])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67254877 : Nat.Prime 67254877 :=
  lucas_cert 67254877 2 4 [2, 2, 3, 3, 13, 131, 1097]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_13, pr_131, pr_1097])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_69737537 : Nat.Prime 69737537 :=
  lucas_cert 69737537 3 4 [2, 2, 2, 2, 2, 2, 11, 17, 5827]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_11, pr_17, pr_5827])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_73800803 : Nat.Prime 73800803 :=
  lucas_cert 73800803 2 4 [2, 36900401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_36900401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_75829477 : Nat.Prime 75829477 :=
  lucas_cert 75829477 5 4 [2, 2, 3, 1361, 4643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1361, pr_4643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79435673 : Nat.Prime 79435673 :=
  lucas_cert 79435673 3 4 [2, 2, 2, 9929459]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_9929459])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_88611629 : Nat.Prime 88611629 :=
  lucas_cert 88611629 2 4 [2, 2, 7, 59, 53639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_59, pr_53639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_88736771 : Nat.Prime 88736771 :=
  lucas_cert 88736771 2 4 [2, 5, 17, 521981]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_521981])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_89620507 : Nat.Prime 89620507 :=
  lucas_cert 89620507 5 4 [2, 3, 3, 3, 3, 41, 103, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_41, pr_103, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_96204299 : Nat.Prime 96204299 :=
  lucas_cert 96204299 2 4 [2, 991, 48539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_991, pr_48539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_98406323 : Nat.Prime 98406323 :=
  lucas_cert 98406323 5 4 [2, 7, 7029023]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7029023])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_104124649 : Nat.Prime 104124649 :=
  lucas_cert 104124649 7 4 [2, 2, 2, 3, 53, 109, 751]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_53, pr_109, pr_751])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_112102729 : Nat.Prime 112102729 :=
  lucas_cert 112102729 11 4 [2, 2, 2, 3, 101, 103, 449]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_101, pr_103, pr_449])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_113179889 : Nat.Prime 113179889 :=
  lucas_cert 113179889 3 4 [2, 2, 2, 2, 61, 115963]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_61, pr_115963])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_119073079 : Nat.Prime 119073079 :=
  lucas_cert 119073079 11 4 [2, 3, 3, 3, 3, 735019]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_735019])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_122440127 : Nat.Prime 122440127 :=
  lucas_cert 122440127 5 4 [2, 73, 838631]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_73, pr_838631])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_132721829 : Nat.Prime 132721829 :=
  lucas_cert 132721829 2 4 [2, 2, 33180457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_33180457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_133212733 : Nat.Prime 133212733 :=
  lucas_cert 133212733 2 4 [2, 2, 3, 11101061]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11101061])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_143132629 : Nat.Prime 143132629 :=
  lucas_cert 143132629 6 4 [2, 2, 3, 181, 65899]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_181, pr_65899])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_158871347 : Nat.Prime 158871347 :=
  lucas_cert 158871347 2 4 [2, 79435673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_79435673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_162744311 : Nat.Prime 162744311 :=
  lucas_cert 162744311 7 4 [2, 5, 19, 856549]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_19, pr_856549])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_177223259 : Nat.Prime 177223259 :=
  lucas_cert 177223259 2 4 [2, 88611629]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_88611629])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_185381743 : Nat.Prime 185381743 :=
  lucas_cert 185381743 6 4 [2, 3, 7, 13, 339527]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_13, pr_339527])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_186074489 : Nat.Prime 186074489 :=
  lucas_cert 186074489 3 4 [2, 2, 2, 1237, 18803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_1237, pr_18803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_192480737 : Nat.Prime 192480737 :=
  lucas_cert 192480737 3 4 [2, 2, 2, 2, 2, 7, 31, 53, 523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_31, pr_53, pr_523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_193707721 : Nat.Prime 193707721 :=
  lucas_cert 193707721 59 4 [2, 2, 2, 3, 3, 3, 5, 67, 2677]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_67, pr_2677])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_199381087 : Nat.Prime 199381087 :=
  lucas_cert 199381087 3 4 [2, 3, 3, 37, 299371]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_37, pr_299371])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_240863657 : Nat.Prime 240863657 :=
  lucas_cert 240863657 3 4 [2, 2, 2, 11, 467, 5861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_467, pr_5861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_243664871 : Nat.Prime 243664871 :=
  lucas_cert 243664871 13 4 [2, 5, 24366487]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_24366487])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_251906329 : Nat.Prime 251906329 :=
  lucas_cert 251906329 7 4 [2, 2, 2, 3, 3, 3, 83, 14051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_83, pr_14051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_270447871 : Nat.Prime 270447871 :=
  lucas_cert 270447871 13 4 [2, 3, 5, 7, 11, 47, 47, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_11, pr_47, pr_47, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_292803943 : Nat.Prime 292803943 :=
  lucas_cert 292803943 3 4 [2, 3, 43, 43, 26393]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_43, pr_43, pr_26393])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_294634721 : Nat.Prime 294634721 :=
  lucas_cert 294634721 6 4 [2, 2, 2, 2, 2, 5, 131, 14057]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_131, pr_14057])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_295985357 : Nat.Prime 295985357 :=
  lucas_cert 295985357 2 4 [2, 2, 379, 195241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_379, pr_195241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_319020217 : Nat.Prime 319020217 :=
  lucas_cert 319020217 5 4 [2, 2, 2, 3, 37, 101, 3557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_37, pr_101, pr_3557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_365327881 : Nat.Prime 365327881 :=
  lucas_cert 365327881 17 4 [2, 2, 2, 3, 5, 499, 6101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_499, pr_6101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_422984461 : Nat.Prime 422984461 :=
  lucas_cert 422984461 22 4 [2, 2, 3, 5, 19, 31, 11969]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_19, pr_31, pr_11969])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_429859931 : Nat.Prime 429859931 :=
  lucas_cert 429859931 2 4 [2, 5, 42985993]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_42985993])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_442804819 : Nat.Prime 442804819 :=
  lucas_cert 442804819 3 4 [2, 3, 73800803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_73800803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_478259729 : Nat.Prime 478259729 :=
  lucas_cert 478259729 3 4 [2, 2, 2, 2, 29891233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_29891233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_565155233 : Nat.Prime 565155233 :=
  lucas_cert 565155233 3 4 [2, 2, 2, 2, 2, 103, 171467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_103, pr_171467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_565224727 : Nat.Prime 565224727 :=
  lucas_cert 565224727 5 4 [2, 3, 11, 47, 257, 709]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_47, pr_257, pr_709])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_569764109 : Nat.Prime 569764109 :=
  lucas_cert 569764109 2 4 [2, 2, 181, 223, 3529]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_181, pr_223, pr_3529])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_605236169 : Nat.Prime 605236169 :=
  lucas_cert 605236169 3 4 [2, 2, 2, 23, 3289327]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_3289327])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_616318177 : Nat.Prime 616318177 :=
  lucas_cert 616318177 5 4 [2, 2, 2, 2, 2, 3, 37, 167, 1039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_37, pr_167, pr_1039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_636190001 : Nat.Prime 636190001 :=
  lucas_cert 636190001 3 4 [2, 2, 2, 2, 5, 5, 5, 5, 113, 563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_5, pr_5, pr_113, pr_563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_705202961 : Nat.Prime 705202961 :=
  lucas_cert 705202961 3 4 [2, 2, 2, 2, 5, 7, 11, 239, 479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_7, pr_11, pr_239, pr_479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_715827883 : Nat.Prime 715827883 :=
  lucas_cert 715827883 5 4 [2, 3, 7, 11, 31, 151, 331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_31, pr_151, pr_331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_730578391 : Nat.Prime 730578391 :=
  lucas_cert 730578391 3 4 [2, 3, 5, 24352613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_24352613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_745988807 : Nat.Prime 745988807 :=
  lucas_cert 745988807 5 4 [2, 107, 109, 31981]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_107, pr_109, pr_31981])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_799117139 : Nat.Prime 799117139 :=
  lucas_cert 799117139 2 4 [2, 877, 455597]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_877, pr_455597])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_819973411 : Nat.Prime 819973411 :=
  lucas_cert 819973411 2 4 [2, 3, 5, 17, 1607791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_1607791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_831221077 : Nat.Prime 831221077 :=
  lucas_cert 831221077 2 4 [2, 2, 3, 7, 293, 33773]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_293, pr_33773])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_850217189 : Nat.Prime 850217189 :=
  lucas_cert 850217189 2 4 [2, 2, 4733, 44909]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_4733, pr_44909])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1026474431 : Nat.Prime 1026474431 :=
  lucas_cert 1026474431 11 4 [2, 5, 19, 29, 241, 773]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_19, pr_29, pr_241, pr_773])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1098372973 : Nat.Prime 1098372973 :=
  lucas_cert 1098372973 5 4 [2, 2, 3, 37, 2473813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_37, pr_2473813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1214773687 : Nat.Prime 1214773687 :=
  lucas_cert 1214773687 3 4 [2, 3, 3, 3, 3, 7, 1071229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_7, pr_1071229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1252312169 : Nat.Prime 1252312169 :=
  lucas_cert 1252312169 3 4 [2, 2, 2, 5569, 28109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5569, pr_28109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1428389887 : Nat.Prime 1428389887 :=
  lucas_cert 1428389887 5 4 [2, 3, 7, 7, 7, 11, 63097]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_7, pr_11, pr_63097])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1437003767 : Nat.Prime 1437003767 :=
  lucas_cert 1437003767 5 4 [2, 11, 29, 179, 12583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_29, pr_179, pr_12583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1505815901 : Nat.Prime 1505815901 :=
  lucas_cert 1505815901 2 4 [2, 2, 5, 5, 15058159]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_15058159])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1532217641 : Nat.Prime 1532217641 :=
  lucas_cert 1532217641 3 4 [2, 2, 2, 5, 67, 79, 7237]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_67, pr_79, pr_7237])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1614096283 : Nat.Prime 1614096283 :=
  lucas_cert 1614096283 7 4 [2, 3, 31, 41, 211657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_41, pr_211657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1884103651 : Nat.Prime 1884103651 :=
  lucas_cert 1884103651 15 4 [2, 3, 3, 5, 5, 11, 13, 19, 23, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_11, pr_13, pr_19, pr_23, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2015036747 : Nat.Prime 2015036747 :=
  lucas_cert 2015036747 2 4 [2, 1499, 672127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_1499, pr_672127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2124914969 : Nat.Prime 2124914969 :=
  lucas_cert 2124914969 3 4 [2, 2, 2, 11, 24146761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_24146761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2147483647 : Nat.Prime 2147483647 :=
  lucas_cert 2147483647 7 4 [2, 3, 3, 7, 11, 31, 151, 331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_11, pr_31, pr_151, pr_331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2238578561 : Nat.Prime 2238578561 :=
  lucas_cert 2238578561 6 4 [2, 2, 2, 2, 2, 2, 2, 5, 3497779]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_3497779])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2372162701 : Nat.Prime 2372162701 :=
  lucas_cert 2372162701 11 4 [2, 2, 3, 5, 5, 191, 41399]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_191, pr_41399])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2385608807 : Nat.Prime 2385608807 :=
  lucas_cert 2385608807 5 4 [2, 7, 7, 23, 1058389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_23, pr_1058389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2513690593 : Nat.Prime 2513690593 :=
  lucas_cert 2513690593 5 4 [2, 2, 2, 2, 2, 3, 7, 7, 7, 97, 787]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_7, pr_97, pr_787])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2534364967 : Nat.Prime 2534364967 :=
  lucas_cert 2534364967 3 4 [2, 3, 7, 7, 8620289]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_8620289])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2550183799 : Nat.Prime 2550183799 :=
  lucas_cert 2550183799 11 4 [2, 3, 83, 83, 103, 599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_83, pr_83, pr_103, pr_599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3317236229 : Nat.Prime 3317236229 :=
  lucas_cert 3317236229 2 4 [2, 2, 79, 10497583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_79, pr_10497583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3882380921 : Nat.Prime 3882380921 :=
  lucas_cert 3882380921 3 4 [2, 2, 2, 5, 11, 8823593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_11, pr_8823593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4454456267 : Nat.Prime 4454456267 :=
  lucas_cert 4454456267 2 5 [2, 13, 373, 459317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_373, pr_459317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4932274439 : Nat.Prime 4932274439 :=
  lucas_cert 4932274439 7 5 [2, 7, 7, 13, 61, 63467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_13, pr_61, pr_63467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5009665861 : Nat.Prime 5009665861 :=
  lucas_cert 5009665861 11 5 [2, 2, 3, 3, 3, 5, 83, 111773]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_83, pr_111773])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5695956853 : Nat.Prime 5695956853 :=
  lucas_cert 5695956853 2 5 [2, 2, 3, 53, 179, 50033]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_53, pr_179, pr_50033])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5827356881 : Nat.Prime 5827356881 :=
  lucas_cert 5827356881 7 5 [2, 2, 2, 2, 5, 89, 881, 929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_89, pr_881, pr_929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5853664811 : Nat.Prime 5853664811 :=
  lucas_cert 5853664811 6 5 [2, 5, 7, 4861, 17203]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_4861, pr_17203])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6468726221 : Nat.Prime 6468726221 :=
  lucas_cert 6468726221 2 5 [2, 2, 5, 11, 71, 414131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_11, pr_71, pr_414131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6767751377 : Nat.Prime 6767751377 :=
  lucas_cert 6767751377 3 5 [2, 2, 2, 2, 422984461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_422984461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6927735019 : Nat.Prime 6927735019 :=
  lucas_cert 6927735019 3 5 [2, 3, 109, 10592867]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_109, pr_10592867])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7912173263 : Nat.Prime 7912173263 :=
  lucas_cert 7912173263 7 5 [2, 7, 565155233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_565155233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8332696577 : Nat.Prime 8332696577 :=
  lucas_cert 8332696577 3 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 419, 19421]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_419, pr_19421])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8535444661 : Nat.Prime 8535444661 :=
  lucas_cert 8535444661 11 5 [2, 2, 3, 3, 3, 3, 5, 17, 309929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_17, pr_309929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9292840721 : Nat.Prime 9292840721 :=
  lucas_cert 9292840721 3 5 [2, 2, 2, 2, 5, 19, 6113711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_19, pr_6113711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9684577699 : Nat.Prime 9684577699 :=
  lucas_cert 9684577699 2 5 [2, 3, 1614096283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1614096283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10913338369 : Nat.Prime 10913338369 :=
  lucas_cert 10913338369 7 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 1184173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_1184173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11027896703 : Nat.Prime 11027896703 :=
  lucas_cert 11027896703 5 5 [2, 17, 43, 7543021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_43, pr_7543021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11374421551 : Nat.Prime 11374421551 :=
  lucas_cert 11374421551 6 5 [2, 3, 5, 5, 75829477]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_75829477])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13397363209 : Nat.Prime 13397363209 :=
  lucas_cert 13397363209 7 5 [2, 2, 2, 3, 3, 186074489]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_186074489])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13623589351 : Nat.Prime 13623589351 :=
  lucas_cert 13623589351 6 5 [2, 3, 3, 5, 5, 7, 947, 4567]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_7, pr_947, pr_4567])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14794876273 : Nat.Prime 14794876273 :=
  lucas_cert 14794876273 5 5 [2, 2, 2, 2, 3, 11, 239, 117241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_239, pr_117241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15956869657 : Nat.Prime 15956869657 :=
  lucas_cert 15956869657 5 5 [2, 2, 2, 3, 7, 13, 43, 169913]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_13, pr_43, pr_169913])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20267020547 : Nat.Prime 20267020547 :=
  lucas_cert 20267020547 2 5 [2, 3697, 2741009]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3697, pr_2741009])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20636399209 : Nat.Prime 20636399209 :=
  lucas_cert 20636399209 7 5 [2, 2, 2, 3, 107, 1783, 4507]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_107, pr_1783, pr_4507])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23135153183 : Nat.Prime 23135153183 :=
  lucas_cert 23135153183 5 5 [2, 1451, 7972141]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_1451, pr_7972141])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26726737603 : Nat.Prime 26726737603 :=
  lucas_cert 26726737603 2 5 [2, 3, 4454456267]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_4454456267])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32847181793 : Nat.Prime 32847181793 :=
  lucas_cert 32847181793 3 5 [2, 2, 2, 2, 2, 1026474431]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_1026474431])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40606508263 : Nat.Prime 40606508263 :=
  lucas_cert 40606508263 3 5 [2, 3, 6767751377]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_6767751377])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49699482073 : Nat.Prime 49699482073 :=
  lucas_cert 49699482073 7 5 [2, 2, 2, 3, 79, 26212807]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_79, pr_26212807])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49799759167 : Nat.Prime 49799759167 :=
  lucas_cert 49799759167 3 5 [2, 3, 3, 17, 162744311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_17, pr_162744311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51879585551 : Nat.Prime 51879585551 :=
  lucas_cert 51879585551 23 5 [2, 5, 5, 13, 197, 379, 1069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_13, pr_197, pr_379, pr_1069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62228099977 : Nat.Prime 62228099977 :=
  lucas_cert 62228099977 5 5 [2, 2, 2, 3, 7, 7, 7, 7, 41, 26339]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_7, pr_7, pr_41, pr_26339])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_66397480399 : Nat.Prime 66397480399 :=
  lucas_cert 66397480399 3 5 [2, 3, 3, 73, 50530807]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_73, pr_50530807])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67157356831 : Nat.Prime 67157356831 :=
  lucas_cert 67157356831 13 5 [2, 3, 5, 2238578561]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_2238578561])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70243977733 : Nat.Prime 70243977733 :=
  lucas_cert 70243977733 11 5 [2, 2, 3, 5853664811]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5853664811])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_77158673929 : Nat.Prime 77158673929 :=
  lucas_cert 77158673929 11 5 [2, 2, 2, 3, 3, 3, 7, 73, 699053]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_73, pr_699053])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_84819793631 : Nat.Prime 84819793631 :=
  lucas_cert 84819793631 11 5 [2, 5, 11, 11, 13, 13, 29, 14303]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_11, pr_13, pr_13, pr_29, pr_14303])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_92671100507 : Nat.Prime 92671100507 :=
  lucas_cert 92671100507 2 5 [2, 37, 1252312169]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_37, pr_1252312169])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_114962862577 : Nat.Prime 114962862577 :=
  lucas_cert 114962862577 5 5 [2, 2, 2, 2, 3, 17, 2153, 65437]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_17, pr_2153, pr_65437])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_116618273953 : Nat.Prime 116618273953 :=
  lucas_cert 116618273953 5 5 [2, 2, 2, 2, 2, 3, 1214773687]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_1214773687])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_121333341977 : Nat.Prime 121333341977 :=
  lucas_cert 121333341977 3 5 [2, 2, 2, 7, 11, 29, 379, 17921]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_11, pr_29, pr_379, pr_17921])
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

theorem pr_198797928293 : Nat.Prime 198797928293 :=
  lucas_cert 198797928293 2 5 [2, 2, 49699482073]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_49699482073])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_201853730423 : Nat.Prime 201853730423 :=
  lucas_cert 201853730423 5 5 [2, 205529, 491059]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_205529, pr_491059])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_257706459649 : Nat.Prime 257706459649 :=
  lucas_cert 257706459649 13 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 5084171]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_11, pr_5084171])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_259316573843 : Nat.Prime 259316573843 :=
  lucas_cert 259316573843 2 5 [2, 197, 257, 773, 3313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_197, pr_257, pr_773, pr_3313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_415141630193 : Nat.Prime 415141630193 :=
  lucas_cert 415141630193 3 5 [2, 2, 2, 2, 103, 251906329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_103, pr_251906329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_698962539799 : Nat.Prime 698962539799 :=
  lucas_cert 698962539799 15 5 [2, 3, 3, 3, 3, 37, 43, 467, 5807]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_37, pr_43, pr_467, pr_5807])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_745045287997 : Nat.Prime 745045287997 :=
  lucas_cert 745045287997 2 5 [2, 2, 3, 1151, 53941883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1151, pr_53941883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_761838257287 : Nat.Prime 761838257287 :=
  lucas_cert 761838257287 3 5 [2, 3, 3, 29, 67, 2551, 8539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_29, pr_67, pr_2551, pr_8539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1016458878107 : Nat.Prime 1016458878107 :=
  lucas_cert 1016458878107 2 5 [2, 7, 457, 158871347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_457, pr_158871347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1031235332563 : Nat.Prime 1031235332563 :=
  lucas_cert 1031235332563 7 5 [2, 3, 3, 3, 3, 41, 509, 305029]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_41, pr_509, pr_305029])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1149628625771 : Nat.Prime 1149628625771 :=
  lucas_cert 1149628625771 2 6 [2, 5, 114962862577]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_114962862577])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1320879941273 : Nat.Prime 1320879941273 :=
  lucas_cert 1320879941273 3 6 [2, 2, 2, 23, 563, 2857, 4463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_563, pr_2857, pr_4463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1524481218751 : Nat.Prime 1524481218751 :=
  lucas_cert 1524481218751 6 6 [2, 3, 5, 5, 5, 5, 5, 5, 7, 41, 56659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_5, pr_5, pr_5, pr_5, pr_7, pr_41, pr_56659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2350465384051 : Nat.Prime 2350465384051 :=
  lucas_cert 2350465384051 2 6 [2, 3, 3, 5, 5, 7, 17, 43892911]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_7, pr_17, pr_43892911])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2400744384937 : Nat.Prime 2400744384937 :=
  lucas_cert 2400744384937 5 6 [2, 2, 2, 3, 3, 31, 41, 103, 487, 523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_31, pr_41, pr_103, pr_487, pr_523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2932031007403 : Nat.Prime 2932031007403 :=
  lucas_cert 2932031007403 3 6 [2, 3, 7, 7, 43, 127, 337, 5419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_43, pr_127, pr_337, pr_5419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2982201110011 : Nat.Prime 2982201110011 :=
  lucas_cert 2982201110011 7 6 [2, 3, 3, 5, 1019, 3307, 9833]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_1019, pr_3307, pr_9833])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3544997164987 : Nat.Prime 3544997164987 :=
  lucas_cert 3544997164987 2 6 [2, 3, 53, 12527, 889901]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_53, pr_12527, pr_889901])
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

theorem pr_4567986366089 : Nat.Prime 4567986366089 :=
  lucas_cert 4567986366089 3 6 [2, 2, 2, 39107, 14600923]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_39107, pr_14600923])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4897967506027 : Nat.Prime 4897967506027 :=
  lucas_cert 4897967506027 5 6 [2, 3, 7, 116618273953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_116618273953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5112697847507 : Nat.Prime 5112697847507 :=
  lucas_cert 5112697847507 2 6 [2, 43, 1787, 33268033]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_43, pr_1787, pr_33268033])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5326712250641 : Nat.Prime 5326712250641 :=
  lucas_cert 5326712250641 3 6 [2, 2, 2, 2, 5, 11, 31, 67, 653, 4463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_11, pr_31, pr_67, pr_653, pr_4463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5730394239397 : Nat.Prime 5730394239397 :=
  lucas_cert 5730394239397 2 6 [2, 2, 3, 3, 41, 3882380921]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_41, pr_3882380921])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5895671065241 : Nat.Prime 5895671065241 :=
  lucas_cert 5895671065241 6 6 [2, 2, 2, 5, 11, 151, 88736771]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_11, pr_151, pr_88736771])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6713103182899 : Nat.Prime 6713103182899 :=
  lucas_cert 6713103182899 19 6 [2, 3, 7, 67, 2385608807]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_67, pr_2385608807])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7016553637451 : Nat.Prime 7016553637451 :=
  lucas_cert 7016553637451 2 6 [2, 5, 5, 7, 41179, 486833]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_41179, pr_486833])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7432339208719 : Nat.Prime 7432339208719 :=
  lucas_cert 7432339208719 3 6 [2, 3, 101, 44029, 278557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_101, pr_44029, pr_278557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7812610577851 : Nat.Prime 7812610577851 :=
  lucas_cert 7812610577851 3 6 [2, 3, 5, 5, 13, 179, 22382497]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_13, pr_179, pr_22382497])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9853387597819 : Nat.Prime 9853387597819 :=
  lucas_cert 9853387597819 3 6 [2, 3, 3, 37, 14794876273]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_37, pr_14794876273])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9985162657907 : Nat.Prime 9985162657907 :=
  lucas_cert 9985162657907 2 6 [2, 631, 7912173263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_631, pr_7912173263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10052678938039 : Nat.Prime 10052678938039 :=
  lucas_cert 10052678938039 6 6 [2, 3, 11, 23, 89, 683, 108943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_23, pr_89, pr_683, pr_108943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10223753984629 : Nat.Prime 10223753984629 :=
  lucas_cert 10223753984629 2 6 [2, 2, 3, 47, 34337, 527921]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_47, pr_34337, pr_527921])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11617672579687 : Nat.Prime 11617672579687 :=
  lucas_cert 11617672579687 5 6 [2, 3, 3, 3, 1621, 132721829]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_1621, pr_132721829])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11791342130483 : Nat.Prime 11791342130483 :=
  lucas_cert 11791342130483 2 6 [2, 5895671065241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_5895671065241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11808888988847 : Nat.Prime 11808888988847 :=
  lucas_cert 11808888988847 5 6 [2, 31, 43, 7789, 568679]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_31, pr_43, pr_7789, pr_568679])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14699705681651 : Nat.Prime 14699705681651 :=
  lucas_cert 14699705681651 2 6 [2, 5, 5, 11, 26726737603]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_11, pr_26726737603])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17866285599391 : Nat.Prime 17866285599391 :=
  lucas_cert 17866285599391 3 6 [2, 3, 5, 107, 3797, 1465847]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_107, pr_3797, pr_1465847])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19616871237013 : Nat.Prime 19616871237013 :=
  lucas_cert 19616871237013 2 6 [2, 2, 3, 3, 3, 7, 1217, 21321481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_1217, pr_21321481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22726970540539 : Nat.Prime 22726970540539 :=
  lucas_cert 22726970540539 2 6 [2, 3, 11, 1789, 192480737]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_1789, pr_192480737])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28059810762433 : Nat.Prime 28059810762433 :=
  lucas_cert 28059810762433 5 6 [2, 2, 2, 2, 2, 2, 3, 41, 53, 67254877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_41, pr_53, pr_67254877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28835575827599 : Nat.Prime 28835575827599 :=
  lucas_cert 28835575827599 7 6 [2, 419, 140351, 245171]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_419, pr_140351, pr_245171])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32707335150617 : Nat.Prime 32707335150617 :=
  lucas_cert 32707335150617 3 6 [2, 2, 2, 7, 1319, 442804819]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_1319, pr_442804819])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37368615235403 : Nat.Prime 37368615235403 :=
  lucas_cert 37368615235403 6 6 [2, 11, 31, 43, 43, 173, 171293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_31, pr_43, pr_43, pr_173, pr_171293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49452581550719 : Nat.Prime 49452581550719 :=
  lucas_cert 49452581550719 7 6 [2, 491, 17903, 2812883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_491, pr_17903, pr_2812883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53371131543953 : Nat.Prime 53371131543953 :=
  lucas_cert 53371131543953 3 6 [2, 2, 2, 2, 543509, 6137333]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_543509, pr_6137333])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_90907882162157 : Nat.Prime 90907882162157 :=
  lucas_cert 90907882162157 2 6 [2, 2, 22726970540539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_22726970540539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_98277023988499 : Nat.Prime 98277023988499 :=
  lucas_cert 98277023988499 3 6 [2, 3, 103, 199, 799117139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_103, pr_199, pr_799117139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106742263087907 : Nat.Prime 106742263087907 :=
  lucas_cert 106742263087907 2 6 [2, 53371131543953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_53371131543953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_107775231312019 : Nat.Prime 107775231312019 :=
  lucas_cert 107775231312019 3 6 [2, 3, 37, 571, 850217189]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_37, pr_571, pr_850217189])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_145295143558111 : Nat.Prime 145295143558111 :=
  lucas_cert 145295143558111 7 6 [2, 3, 3, 5, 7, 7, 13, 2534364967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_7, pr_13, pr_2534364967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_160010086672439 : Nat.Prime 160010086672439 :=
  lucas_cert 160010086672439 11 6 [2, 23, 61, 200731, 284083]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_61, pr_200731, pr_284083])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_198785588753617 : Nat.Prime 198785588753617 :=
  lucas_cert 198785588753617 5 6 [2, 2, 2, 2, 3, 107, 107, 353, 1024711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_107, pr_107, pr_353, pr_1024711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_221403415961311 : Nat.Prime 221403415961311 :=
  lucas_cert 221403415961311 6 6 [2, 3, 5, 11, 29, 23135153183]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_11, pr_29, pr_23135153183])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_229425624019651 : Nat.Prime 229425624019651 :=
  lucas_cert 229425624019651 2 6 [2, 3, 5, 5, 241, 1093, 5806487]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_241, pr_1093, pr_5806487])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_280137028286873 : Nat.Prime 280137028286873 :=
  lucas_cert 280137028286873 3 6 [2, 2, 2, 47, 745045287997]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_47, pr_745045287997])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_291742077301111 : Nat.Prime 291742077301111 :=
  lucas_cert 291742077301111 3 7 [2, 3, 3, 5, 367, 12409, 711793]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_367, pr_12409, pr_711793])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_345767385170491 : Nat.Prime 345767385170491 :=
  lucas_cert 345767385170491 7 7 [2, 3, 5, 23, 211, 3853, 616387]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_23, pr_211, pr_3853, pr_616387])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_351867014108681 : Nat.Prime 351867014108681 :=
  lucas_cert 351867014108681 6 7 [2, 2, 2, 5, 7, 359, 14321, 244429]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_7, pr_359, pr_14321, pr_244429])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_407124212025029 : Nat.Prime 407124212025029 :=
  lucas_cert 407124212025029 2 7 [2, 2, 107, 167, 5695956853]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_107, pr_167, pr_5695956853])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_484074637694471 : Nat.Prime 484074637694471 :=
  lucas_cert 484074637694471 13 7 [2, 5, 17, 31, 61, 1505815901]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_31, pr_61, pr_1505815901])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_523261401968281 : Nat.Prime 523261401968281 :=
  lucas_cert 523261401968281 29 7 [2, 2, 2, 3, 5, 149, 74587, 392363]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_149, pr_74587, pr_392363])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_762394321774681 : Nat.Prime 762394321774681 :=
  lucas_cert 762394321774681 19 7 [2, 2, 2, 3, 5, 7, 7, 47, 1667, 1654889]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_7, pr_47, pr_1667, pr_1654889])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1055887501555693 : Nat.Prime 1055887501555693 :=
  lucas_cert 1055887501555693 2 7 [2, 2, 3, 3, 13, 17, 19, 29, 240863657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_13, pr_17, pr_19, pr_29, pr_240863657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1066818132868207 : Nat.Prime 1066818132868207 :=
  lucas_cert 1066818132868207 5 7 [2, 3, 71, 113, 181, 122440127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_71, pr_113, pr_181, pr_122440127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1161767257968701 : Nat.Prime 1161767257968701 :=
  lucas_cert 1161767257968701 2 7 [2, 2, 5, 5, 11617672579687]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_11617672579687])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1371542992308791 : Nat.Prime 1371542992308791 :=
  lucas_cert 1371542992308791 19 7 [2, 5, 7, 19, 1031235332563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_19, pr_1031235332563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1466733552386143 : Nat.Prime 1466733552386143 :=
  lucas_cert 1466733552386143 6 7 [2, 3, 29, 853, 10273, 961957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_29, pr_853, pr_10273, pr_961957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2636082941687449 : Nat.Prime 2636082941687449 :=
  lucas_cert 2636082941687449 13 7 [2, 2, 2, 3, 11, 9985162657907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_9985162657907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2646507710984041 : Nat.Prime 2646507710984041 :=
  lucas_cert 2646507710984041 13 7 [2, 2, 2, 3, 3, 3, 5, 23, 97, 1098372973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_23, pr_97, pr_1098372973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4133528706497417 : Nat.Prime 4133528706497417 :=
  lucas_cert 4133528706497417 3 7 [2, 2, 2, 97, 5326712250641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_97, pr_5326712250641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6266607881881861 : Nat.Prime 6266607881881861 :=
  lucas_cert 6266607881881861 6 7 [2, 2, 3, 3, 5, 241, 281, 1429, 359753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_241, pr_281, pr_1429, pr_359753])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8152676676576739 : Nat.Prime 8152676676576739 :=
  lucas_cert 8152676676576739 2 7 [2, 3, 3, 29, 650099, 24024271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_29, pr_650099, pr_24024271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9860942209386451 : Nat.Prime 9860942209386451 :=
  lucas_cert 9860942209386451 3 7 [2, 3, 5, 5, 7, 13, 53, 63317, 215273]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_7, pr_13, pr_53, pr_63317, pr_215273])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13162783545108451 : Nat.Prime 13162783545108451 :=
  lucas_cert 13162783545108451 13 7 [2, 3, 3, 5, 5, 11, 31, 73, 7951, 147787]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_11, pr_31, pr_73, pr_7951, pr_147787])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31031320083857011 : Nat.Prime 31031320083857011 :=
  lucas_cert 31031320083857011 7 7 [2, 3, 3, 5, 31, 37, 787, 1117, 341953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_31, pr_37, pr_787, pr_1117, pr_341953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45233402450490071 : Nat.Prime 45233402450490071 :=
  lucas_cert 45233402450490071 11 7 [2, 5, 22409, 201853730423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_22409, pr_201853730423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49658082031039379 : Nat.Prime 49658082031039379 :=
  lucas_cert 49658082031039379 2 7 [2, 13, 1879, 1016458878107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_1879, pr_1016458878107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68545852036177507 : Nat.Prime 68545852036177507 :=
  lucas_cert 68545852036177507 3 7 [2, 3, 41, 103, 94543, 28614059]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_41, pr_103, pr_94543, pr_28614059])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_84503175330834551 : Nat.Prime 84503175330834551 :=
  lucas_cert 84503175330834551 7 8 [2, 5, 5, 25683803, 65802697]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_25683803, pr_65802697])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_145682221187310389 : Nat.Prime 145682221187310389 :=
  lucas_cert 145682221187310389 2 8 [2, 2, 7, 17, 67, 4567986366089]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_17, pr_67, pr_4567986366089])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_161314755079848809 : Nat.Prime 161314755079848809 :=
  lucas_cert 161314755079848809 3 8 [2, 2, 2, 4373, 8093, 569764109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_4373, pr_8093, pr_569764109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_169523514238420211 : Nat.Prime 169523514238420211 :=
  lucas_cert 169523514238420211 6 8 [2, 5, 11, 29, 509, 61141, 1707611]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_29, pr_509, pr_61141, pr_1707611])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_246699183649097771 : Nat.Prime 246699183649097771 :=
  lucas_cert 246699183649097771 2 8 [2, 5, 19, 127, 10223753984629]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_19, pr_127, pr_10223753984629])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_339763797544609397 : Nat.Prime 339763797544609397 :=
  lucas_cert 339763797544609397 2 8 [2, 2, 7, 7, 53, 32707335150617]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_7, pr_53, pr_32707335150617])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_341117531003194129 : Nat.Prime 341117531003194129 :=
  lucas_cert 341117531003194129 13 8 [2, 2, 2, 2, 3, 3, 101, 79241, 295985357]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_101, pr_79241, pr_295985357])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_491003369344660409 : Nat.Prime 491003369344660409 :=
  lucas_cert 491003369344660409 3 8 [2, 2, 2, 113, 5861, 92671100507]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_113, pr_5861, pr_92671100507])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_768614336404564651 : Nat.Prime 768614336404564651 :=
  lucas_cert 768614336404564651 3 8 [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_7, pr_11, pr_13, pr_31, pr_41, pr_61, pr_151, pr_331, pr_1321])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1860592353650841703 : Nat.Prime 1860592353650841703 :=
  lucas_cert 1860592353650841703 3 8 [2, 3, 17, 91757, 198797928293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_91757, pr_198797928293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2118162155167601489 : Nat.Prime 2118162155167601489 :=
  lucas_cert 2118162155167601489 6 8 [2, 2, 2, 2, 11, 23, 523261401968281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_23, pr_523261401968281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2305843009213693951 : Nat.Prime 2305843009213693951 :=
  lucas_cert 2305843009213693951 37 8 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_7, pr_11, pr_13, pr_31, pr_41, pr_61, pr_151, pr_331, pr_1321])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2883580030222424891 : Nat.Prime 2883580030222424891 :=
  lucas_cert 2883580030222424891 6 8 [2, 5, 7, 7, 7, 17, 49452581550719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_7, pr_7, pr_17, pr_49452581550719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3734751518347897231 : Nat.Prime 3734751518347897231 :=
  lucas_cert 3734751518347897231 3 8 [2, 3, 5, 31, 98897, 40606508263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_31, pr_98897, pr_40606508263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4096460559560875111 : Nat.Prime 4096460559560875111 :=
  lucas_cert 4096460559560875111 11 8 [2, 3, 3, 5, 11, 37, 37, 106363, 28417087]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_11, pr_37, pr_37, pr_106363, pr_28417087])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4322212487016143023 : Nat.Prime 4322212487016143023 :=
  lucas_cert 4322212487016143023 3 8 [2, 3, 3, 17, 19, 46589, 15956869657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_17, pr_19, pr_46589, pr_15956869657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5560125493425335999 : Nat.Prime 5560125493425335999 :=
  lucas_cert 5560125493425335999 11 8 [2, 11, 31, 8152676676576739]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_31, pr_8152676676576739])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7442369414603366813 : Nat.Prime 7442369414603366813 :=
  lucas_cert 7442369414603366813 2 8 [2, 2, 1860592353650841703]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1860592353650841703])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8142767081771726171 : Nat.Prime 8142767081771726171 :=
  lucas_cert 8142767081771726171 6 8 [2, 5, 13, 31, 103, 19616871237013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_31, pr_103, pr_19616871237013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9336828807668702293 : Nat.Prime 9336828807668702293 :=
  lucas_cert 9336828807668702293 2 8 [2, 2, 3, 19, 23, 163147, 10913338369]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_19, pr_23, pr_163147, pr_10913338369])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16910977804748891839 : Nat.Prime 16910977804748891839 :=
  lucas_cert 16910977804748891839 3 8 [2, 3, 3, 3, 3, 3, 13, 227, 11791342130483]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_13, pr_227, pr_11791342130483])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17795830908608814443 : Nat.Prime 17795830908608814443 :=
  lucas_cert 17795830908608814443 5 8 [2, 17, 19, 101, 5419573, 50326799]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_19, pr_101, pr_5419573, pr_50326799])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20597276734348736647 : Nat.Prime 20597276734348736647 :=
  lucas_cert 20597276734348736647 5 9 [2, 3, 3, 7, 109, 127, 11808888988847]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_109, pr_127, pr_11808888988847])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31347559232075126851 : Nat.Prime 31347559232075126851 :=
  lucas_cert 31347559232075126851 3 9 [2, 3, 5, 5, 37, 61, 18773, 4932274439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_37, pr_61, pr_18773, pr_4932274439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39044358788825633753 : Nat.Prime 39044358788825633753 :=
  lucas_cert 39044358788825633753 3 9 [2, 2, 2, 17, 17, 19, 1468561, 605236169]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_17, pr_19, pr_1468561, pr_605236169])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_96203747115020883259 : Nat.Prime 96203747115020883259 :=
  lucas_cert 96203747115020883259 2 9 [2, 3, 3, 3, 431, 4133528706497417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_431, pr_4133528706497417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_137922284516094801839 : Nat.Prime 137922284516094801839 :=
  lucas_cert 137922284516094801839 7 9 [2, 167, 565224727, 730578391]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_167, pr_565224727, pr_730578391])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_319117321313058250547 : Nat.Prime 319117321313058250547 :=
  lucas_cert 319117321313058250547 2 9 [2, 37, 1667, 1217423, 2124914969]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_37, pr_1667, pr_1217423, pr_2124914969])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1009659802380279468403 : Nat.Prime 1009659802380279468403 :=
  lucas_cert 1009659802380279468403 5 9 [2, 3, 17, 31, 277751, 1149628625771]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_31, pr_277751, pr_1149628625771])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1650829244749724346779 : Nat.Prime 1650829244749724346779 :=
  lucas_cert 1650829244749724346779 2 9 [2, 19, 10061, 5265961, 819973411]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_10061, pr_5265961, pr_819973411])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1953272766780718501831 : Nat.Prime 1953272766780718501831 :=
  lucas_cert 1953272766780718501831 3 9 [2, 3, 5, 103, 268937, 2350465384051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_103, pr_268937, pr_2350465384051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2074766146181858960351 : Nat.Prime 2074766146181858960351 :=
  lucas_cert 2074766146181858960351 11 9 [2, 5, 5, 13, 3023, 1055887501555693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_13, pr_3023, pr_1055887501555693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3211586054639813621611 : Nat.Prime 3211586054639813621611 :=
  lucas_cert 3211586054639813621611 19 9 [2, 3, 3, 3, 5, 7, 17, 19, 29, 131, 140111, 9883567]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_7, pr_17, pr_19, pr_29, pr_131, pr_140111, pr_9883567])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3976656429941438590393 : Nat.Prime 3976656429941438590393 :=
  lucas_cert 3976656429941438590393 5 9 [2, 2, 2, 3, 103, 149, 4657, 71429, 32456563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_103, pr_149, pr_4657, pr_71429, pr_32456563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4038639209521117873613 : Nat.Prime 4038639209521117873613 :=
  lucas_cert 4038639209521117873613 2 9 [2, 2, 1009659802380279468403]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1009659802380279468403])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6319957642033539607139 : Nat.Prime 6319957642033539607139 :=
  lucas_cert 6319957642033539607139 7 10 [2, 7, 17, 19, 1019, 1371542992308791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_17, pr_19, pr_1019, pr_1371542992308791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7144674638019232140481 : Nat.Prime 7144674638019232140481 :=
  lucas_cert 7144674638019232140481 13 10 [2, 2, 2, 2, 2, 2, 3, 5, 7442369414603366813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_7442369414603366813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10497091335638474197781 : Nat.Prime 10497091335638474197781 :=
  lucas_cert 10497091335638474197781 2 10 [2, 2, 5, 5773477, 90907882162157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5773477, pr_90907882162157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10873695808746458856101 : Nat.Prime 10873695808746458856101 :=
  lucas_cert 10873695808746458856101 2 10 [2, 2, 5, 5, 14177, 15823, 84701, 5722891]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_14177, pr_15823, pr_84701, pr_5722891])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31978854615085439135257 : Nat.Prime 31978854615085439135257 :=
  lucas_cert 31978854615085439135257 15 10 [2, 2, 2, 3, 3, 7, 13, 13, 113179889, 3317236229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_13, pr_13, pr_113179889, pr_3317236229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33157029794959983067039 : Nat.Prime 33157029794959983067039 :=
  lucas_cert 33157029794959983067039 3 10 [2, 3, 3, 13, 109, 1571, 3191, 259316573843]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_109, pr_1571, pr_3191, pr_259316573843])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_88116165754061081804047 : Nat.Prime 88116165754061081804047 :=
  lucas_cert 88116165754061081804047 3 10 [2, 3, 3, 11, 109, 271, 1229, 2447, 5009665861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_109, pr_271, pr_1229, pr_2447, pr_5009665861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_113525892453255175870387 : Nat.Prime 113525892453255175870387 :=
  lucas_cert 113525892453255175870387 2 10 [2, 3, 17, 1601, 233113, 2982201110011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_1601, pr_233113, pr_2982201110011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_126901141805369975317583 : Nat.Prime 126901141805369975317583 :=
  lucas_cert 126901141805369975317583 5 10 [2, 7, 7, 11, 17, 31, 8681, 145193, 177223259]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_11, pr_17, pr_31, pr_8681, pr_145193, pr_177223259])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_178882900360655588845939 : Nat.Prime 178882900360655588845939 :=
  lucas_cert 178882900360655588845939 7 10 [2, 3, 3, 3, 3, 43, 101, 21283, 27791, 429859931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_43, pr_101, pr_21283, pr_27791, pr_429859931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_282065155759254343417177 : Nat.Prime 282065155759254343417177 :=
  lucas_cert 282065155759254343417177 10 10 [2, 2, 2, 3, 229, 19469, 2636082941687449]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_229, pr_19469, pr_2636082941687449])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_365505823711978039310711 : Nat.Prime 365505823711978039310711 :=
  lucas_cert 365505823711978039310711 7 10 [2, 5, 7, 43, 47, 2647, 1174247, 831221077]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_43, pr_47, pr_2647, pr_1174247, pr_831221077])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_480625710015394052365153 : Nat.Prime 480625710015394052365153 :=
  lucas_cert 480625710015394052365153 5 10 [2, 2, 2, 2, 2, 3, 13, 13, 13, 73, 107, 291742077301111]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_13, pr_13, pr_13, pr_73, pr_107, pr_291742077301111])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_715531601442622355383757 : Nat.Prime 715531601442622355383757 :=
  lucas_cert 715531601442622355383757 2 10 [2, 2, 178882900360655588845939]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_178882900360655588845939])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_870035986098720987332873 : Nat.Prime 870035986098720987332873 :=
  lucas_cert 870035986098720987332873 3 10 [2, 2, 2, 59, 109, 16910977804748891839]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_59, pr_109, pr_16910977804748891839])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1721706875338699386719887 : Nat.Prime 1721706875338699386719887 :=
  lucas_cert 1721706875338699386719887 3 11 [2, 3, 307, 133212733, 7016553637451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_307, pr_133212733, pr_7016553637451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2065255878519475622261353 : Nat.Prime 2065255878519475622261353 :=
  lucas_cert 2065255878519475622261353 11 11 [2, 2, 2, 3, 3, 3, 17, 19, 173, 119073079, 1437003767]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_17, pr_19, pr_173, pr_119073079, pr_1437003767])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2077756847362348863128179 : Nat.Prime 2077756847362348863128179 :=
  lucas_cert 2077756847362348863128179 3 11 [2, 3, 29, 109, 21427369, 5112697847507]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_29, pr_109, pr_21427369, pr_5112697847507])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3024005175772370113560701 : Nat.Prime 3024005175772370113560701 :=
  lucas_cert 3024005175772370113560701 2 11 [2, 2, 5, 5, 31, 1597, 462437, 1320879941273]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_31, pr_1597, pr_462437, pr_1320879941273])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3186840800535335363099137 : Nat.Prime 3186840800535335363099137 :=
  lucas_cert 3186840800535335363099137 7 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2074766146181858960351]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_2074766146181858960351])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3930642404161115957412877 : Nat.Prime 3930642404161115957412877 :=
  lucas_cert 3930642404161115957412877 5 11 [2, 2, 3, 3, 71, 747619, 1020797, 2015036747]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_71, pr_747619, pr_1020797, pr_2015036747])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5718761969788697451457489 : Nat.Prime 5718761969788697451457489 :=
  lucas_cert 5718761969788697451457489 7 11 [2, 2, 2, 2, 3, 17, 47, 107, 284521, 4897967506027]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_17, pr_47, pr_107, pr_284521, pr_4897967506027])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14537531388669545551356601 : Nat.Prime 14537531388669545551356601 :=
  lucas_cert 14537531388669545551356601 17 11 [2, 2, 2, 3, 5, 5, 7, 11, 149, 337, 6266607881881861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_7, pr_11, pr_149, pr_337, pr_6266607881881861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19121044803212012178594823 : Nat.Prime 19121044803212012178594823 :=
  lucas_cert 19121044803212012178594823 3 11 [2, 3, 3186840800535335363099137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3186840800535335363099137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25925516494438382632167017 : Nat.Prime 25925516494438382632167017 :=
  lucas_cert 25925516494438382632167017 5 11 [2, 2, 2, 11, 29, 149, 1373, 49658082031039379]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_29, pr_149, pr_1373, pr_49658082031039379])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_320021624768405574452943847 : Nat.Prime 320021624768405574452943847 :=
  lucas_cert 320021624768405574452943847 6 12 [2, 3, 11, 17, 113, 113, 1697, 13162783545108451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_17, pr_113, pr_113, pr_1697, pr_13162783545108451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7334309359646255843738725819 : Nat.Prime 7334309359646255843738725819 :=
  lucas_cert 7334309359646255843738725819 2 12 [2, 3, 13, 107, 8731, 359291, 280137028286873]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_107, pr_8731, pr_359291, pr_280137028286873])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_84115747449047881488635567801 : Nat.Prime 84115747449047881488635567801 :=
  lucas_cert 84115747449047881488635567801 3 13 [2, 2, 2, 5, 5, 107, 3930642404161115957412877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_107, pr_3930642404161115957412877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_105826333398380081580630135569 : Nat.Prime 105826333398380081580630135569 :=
  lucas_cert 105826333398380081580630135569 3 13 [2, 2, 2, 2, 131, 179, 282065155759254343417177]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_131, pr_179, pr_282065155759254343417177])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_211652666796760163161260271139 : Nat.Prime 211652666796760163161260271139 :=
  lucas_cert 211652666796760163161260271139 2 13 [2, 105826333398380081580630135569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_105826333398380081580630135569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_259739185629476383999398730531 : Nat.Prime 259739185629476383999398730531 :=
  lucas_cert 259739185629476383999398730531 2 13 [2, 3, 3, 5, 37, 571, 9292840721, 14699705681651]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_37, pr_571, pr_9292840721, pr_14699705681651])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_845100400152152934331135470251 : Nat.Prime 845100400152152934331135470251 :=
  lucas_cert 845100400152152934331135470251 6 13 [2, 5, 5, 5, 11, 31, 41, 101, 251, 601, 1801, 4051, 8101, 268501]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_11, pr_31, pr_41, pr_101, pr_251, pr_601, pr_1801, pr_4051, pr_8101, pr_268501])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1270593144646505233013326197403 : Nat.Prime 1270593144646505233013326197403 :=
  lucas_cert 1270593144646505233013326197403 3 13 [2, 3, 3, 37, 292803943, 478259729, 13623589351]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_37, pr_292803943, pr_478259729, pr_13623589351])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1467555919814248209164845694507 : Nat.Prime 1467555919814248209164845694507 :=
  lucas_cert 1467555919814248209164845694507 2 13 [2, 127, 283, 6703, 179393, 1267303, 13397363209]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_127, pr_283, pr_6703, pr_179393, pr_1267303, pr_13397363209])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3410361140346170193272439733793 : Nat.Prime 3410361140346170193272439733793 :=
  lucas_cert 3410361140346170193272439733793 3 13 [2, 2, 2, 2, 2, 293, 857, 365327881, 1161767257968701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_293, pr_857, pr_365327881, pr_1161767257968701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5461859373498087771053790065009 : Nat.Prime 5461859373498087771053790065009 :=
  lucas_cert 5461859373498087771053790065009 3 13 [2, 2, 2, 2, 11, 29, 69737537, 2372162701, 6468726221]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_29, pr_69737537, pr_2372162701, pr_6468726221])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9839479574671459268628326724077 : Nat.Prime 9839479574671459268628326724077 :=
  lucas_cert 9839479574671459268628326724077 2 13 [2, 2, 101, 294634721, 8535444661, 9684577699]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_101, pr_294634721, pr_8535444661, pr_9684577699])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27088340638164683556559755888509 : Nat.Prime 27088340638164683556559755888509 :=
  lucas_cert 27088340638164683556559755888509 3 14 [2, 2, 11, 29, 29669, 715531601442622355383757]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_29, pr_29669, pr_715531601442622355383757])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29728307155963706810228435378401 : Nat.Prime 29728307155963706810228435378401 :=
  lucas_cert 29728307155963706810228435378401 23 14 [2, 2, 2, 2, 2, 3, 3, 5, 5, 7, 19, 3361, 11329, 3163739, 257706459649]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_7, pr_19, pr_3361, pr_11329, pr_3163739, pr_257706459649])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_87924568013237040569003074928423 : Nat.Prime 87924568013237040569003074928423 :=
  lucas_cert 87924568013237040569003074928423 13 14 [2, 7, 41, 8011, 19121044803212012178594823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_41, pr_8011, pr_19121044803212012178594823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_162259276829213363391578010288127 : Nat.Prime 162259276829213363391578010288127 :=
  lucas_cert 162259276829213363391578010288127 3 14 [2, 3, 107, 6361, 69431, 20394401, 28059810762433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_107, pr_6361, pr_69431, pr_20394401, pr_28059810762433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_394648008200183351537110552328867 : Nat.Prime 394648008200183351537110552328867 :=
  lucas_cert 394648008200183351537110552328867 2 14 [2, 7, 107, 137, 181, 66397480399, 160010086672439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_107, pr_137, pr_181, pr_66397480399, pr_160010086672439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_773374058281323482198351276421049 : Nat.Prime 773374058281323482198351276421049 :=
  lucas_cert 773374058281323482198351276421049 7 14 [2, 2, 2, 3, 757, 14153, 805327, 3734751518347897231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_757, pr_14153, pr_805327, pr_3734751518347897231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1245660907214169781926561543788801 : Nat.Prime 1245660907214169781926561543788801 :=
  lucas_cert 1245660907214169781926561543788801 3 14 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 13, 1426289, 10497091335638474197781]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_13, pr_1426289, pr_10497091335638474197781])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4760137992283599860814226997712217 : Nat.Prime 4760137992283599860814226997712217 :=
  lucas_cert 4760137992283599860814226997712217 30 14 [2, 2, 2, 3, 7, 11, 53, 113, 94561, 20543143, 221403415961311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_11, pr_53, pr_113, pr_94561, pr_20543143, pr_221403415961311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23201221748439704465950538292631471 : Nat.Prime 23201221748439704465950538292631471 :=
  lucas_cert 23201221748439704465950538292631471 3 15 [2, 3, 5, 773374058281323482198351276421049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_773374058281323482198351276421049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11247702599676505481447137991664348691 : Nat.Prime 11247702599676505481447137991664348691 :=
  lucas_cert 11247702599676505481447137991664348691 11 16 [2, 3, 3, 5, 7, 67, 8332696577, 31978854615085439135257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_67, pr_8332696577, pr_31978854615085439135257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19303416494701834115670847859469383873 : Nat.Prime 19303416494701834115670847859469383873 :=
  lucas_cert 19303416494701834115670847859469383873 3 16 [2, 2, 2, 2, 2, 2, 13, 23201221748439704465950538292631471]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_23201221748439704465950538292631471])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7521737478732572053581227840017636545169 : Nat.Prime 7521737478732572053581227840017636545169 :=
  lucas_cert 7521737478732572053581227840017636545169 19 17 [2, 2, 2, 2, 3, 17, 103, 138241, 59535601, 10873695808746458856101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_17, pr_103, pr_138241, pr_59535601, pr_10873695808746458856101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41536813528460498440041753380286490873471 : Nat.Prime 41536813528460498440041753380286490873471 :=
  lucas_cert 41536813528460498440041753380286490873471 3 17 [2, 3, 5, 751, 1549, 90473, 153437, 243664871, 351867014108681]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_751, pr_1549, pr_90473, pr_153437, pr_243664871, pr_351867014108681])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_364371848053973128400380293624417256758401 : Nat.Prime 364371848053973128400380293624417256758401 :=
  lucas_cert 364371848053973128400380293624417256758401 3 18 [2, 2, 2, 2, 2, 2, 2, 5, 5, 7, 61, 36358649, 7334309359646255843738725819]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_7, pr_61, pr_36358649, pr_7334309359646255843738725819])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9950836221215529398716090294047637975349771069 : Nat.Prime 9950836221215529398716090294047637975349771069 :=
  lucas_cert 9950836221215529398716090294047637975349771069 2 20 [2, 2, 1766399, 143132629, 9839479574671459268628326724077]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1766399, pr_143132629, pr_9839479574671459268628326724077])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20336952491372732458100553842885784919705927999 : Nat.Prime 20336952491372732458100553842885784919705927999 :=
  lucas_cert 20336952491372732458100553842885784919705927999 3 20 [2, 3, 7, 43, 149, 39703, 70271, 27088340638164683556559755888509]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_43, pr_149, pr_39703, pr_70271, pr_27088340638164683556559755888509])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_247054336699552168887961800292921715571154497761 : Nat.Prime 247054336699552168887961800292921715571154497761 :=
  lucas_cert 247054336699552168887961800292921715571154497761 3 20 [2, 2, 2, 2, 2, 5, 7, 61, 5281057, 30009107, 67157356831, 339763797544609397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_7, pr_61, pr_5281057, pr_30009107, pr_67157356831, pr_339763797544609397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1444211137344578755413561460184550803276100931567 : Nat.Prime 1444211137344578755413561460184550803276100931567 :=
  lucas_cert 1444211137344578755413561460184550803276100931567 5 20 [2, 3, 11, 11, 31, 8681, 705202961, 32847181793, 319117321313058250547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_11, pr_31, pr_8681, pr_705202961, pr_32847181793, pr_319117321313058250547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30414028470765822165976581508161866432602988327347 : Nat.Prime 30414028470765822165976581508161866432602988327347 :=
  lucas_cert 30414028470765822165976581508161866432602988327347 3 21 [2, 3, 17, 109, 389, 7829, 9336828807668702293, 96203747115020883259]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_109, pr_389, pr_7829, pr_9336828807668702293, pr_96203747115020883259])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_210516800089955301807292488792588188869650399862249 : Nat.Prime 210516800089955301807292488792588188869650399862249 :=
  lucas_cert 210516800089955301807292488792588188869650399862249 39 21 [2, 2, 2, 3, 3, 107, 661, 827, 4289, 84503175330834551, 137922284516094801839]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_107, pr_661, pr_827, pr_4289, pr_84503175330834551, pr_137922284516094801839])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1524477726651121335722175037012332319673651777572049 : Nat.Prime 1524477726651121335722175037012332319673651777572049 :=
  lucas_cert 1524477726651121335722175037012332319673651777572049 3 22 [2, 2, 2, 2, 13, 6555443, 63445607, 5827356881, 3024005175772370113560701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_13, pr_6555443, pr_63445607, pr_5827356881, pr_3024005175772370113560701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19112684214957755703306290219340140859813072336321619 : Nat.Prime 19112684214957755703306290219340140859813072336321619 :=
  lucas_cert 19112684214957755703306290219340140859813072336321619 23 22 [2, 3, 3, 101, 113, 21377, 11027896703, 394648008200183351537110552328867]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_101, pr_113, pr_21377, pr_11027896703, pr_394648008200183351537110552328867])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_74078343132499989110265409250618045323263715522281571 : Nat.Prime 74078343132499989110265409250618045323263715522281571 :=
  lucas_cert 74078343132499989110265409250618045323263715522281571 10 22 [2, 3, 5, 17, 23, 79, 89, 683, 28835575827599, 198785588753617, 229425624019651]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_23, pr_79, pr_89, pr_683, pr_28835575827599, pr_198785588753617, pr_229425624019651])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_162383614111595675973306320509614573241829932932497191 : Nat.Prime 162383614111595675973306320509614573241829932932497191 :=
  lucas_cert 162383614111595675973306320509614573241829932932497191 6 23 [2, 3, 5, 11, 17, 23, 89, 251, 683, 4273, 19303416494701834115670847859469383873]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_11, pr_17, pr_23, pr_89, pr_251, pr_683, pr_4273, pr_19303416494701834115670847859469383873])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_585938538228697659132042653540557810857773837273303717 : Nat.Prime 585938538228697659132042653540557810857773837273303717 :=
  lucas_cert 585938538228697659132042653540557810857773837273303717 2 23 [2, 2, 17, 37, 81937, 1650829244749724346779, 1721706875338699386719887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_37, pr_81937, pr_1650829244749724346779, pr_1721706875338699386719887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8067670082858802084066104063317410636310881590473931569 : Nat.Prime 8067670082858802084066104063317410636310881590473931569 :=
  lucas_cert 8067670082858802084066104063317410636310881590473931569 13 23 [2, 2, 2, 2, 3, 3, 29, 113, 4969, 9277, 47507, 25713419, 70243977733, 4322212487016143023]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_29, pr_113, pr_4969, pr_9277, pr_47507, pr_25713419, pr_70243977733, pr_4322212487016143023])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_117778458435251795375960085654195025977584016903194382913 : Nat.Prime 117778458435251795375960085654195025977584016903194382913 :=
  lucas_cert 117778458435251795375960085654195025977584016903194382913 5 24 [2, 2, 2, 2, 2, 2, 3, 11, 109, 98406323, 1524481218751, 3410361140346170193272439733793]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_109, pr_98406323, pr_1524481218751, pr_3410361140346170193272439733793])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1512768222413735255864403005264105839324374778520631853993 : Nat.Prime 1512768222413735255864403005264105839324374778520631853993 :=
  lucas_cert 1512768222413735255864403005264105839324374778520631853993 7 24 [2, 2, 2, 3, 101, 20267020547, 2118162155167601489, 14537531388669545551356601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_101, pr_20267020547, pr_2118162155167601489, pr_14537531388669545551356601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4613679391936953610429590532014122532260339739644049093601 : Nat.Prime 4613679391936953610429590532014122532260339739644049093601 :=
  lucas_cert 4613679391936953610429590532014122532260339739644049093601 7 24 [2, 2, 2, 2, 2, 3, 5, 5, 13, 97, 1524477726651121335722175037012332319673651777572049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_13, pr_97, pr_1524477726651121335722175037012332319673651777572049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9934018379230425610659608142885693781941091888647157503817 : Nat.Prime 9934018379230425610659608142885693781941091888647157503817 :=
  lucas_cert 9934018379230425610659608142885693781941091888647157503817 5 25 [2, 2, 2, 3, 7, 47, 5981, 21139, 9950836221215529398716090294047637975349771069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_47, pr_5981, pr_21139, pr_9950836221215529398716090294047637975349771069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1269639828454588763972435091645259869185718465075550865591017 : Nat.Prime 1269639828454588763972435091645259869185718465075550865591017 :=
  lucas_cert 1269639828454588763972435091645259869185718465075550865591017 13 25 [2, 2, 2, 3, 3, 11, 17, 19, 39343, 66373, 26443799, 49799759167, 3544997164987, 407124212025029]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_11, pr_17, pr_19, pr_39343, pr_66373, pr_26443799, pr_49799759167, pr_3544997164987, pr_407124212025029])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4391115859495019452210297067047180796674861654177048737558611 : Nat.Prime 4391115859495019452210297067047180796674861654177048737558611 :=
  lucas_cert 4391115859495019452210297067047180796674861654177048737558611 6 26 [2, 5, 7, 7, 7, 17, 37, 59, 106742263087907, 45233402450490071, 7144674638019232140481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_7, pr_7, pr_17, pr_37, pr_59, pr_106742263087907, pr_45233402450490071, pr_7144674638019232140481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58961804474844164724814095915114338093146118248375213688557057 : Nat.Prime 58961804474844164724814095915114338093146118248375213688557057 :=
  lucas_cert 58961804474844164724814095915114338093146118248375213688557057 13 26 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 7, 191, 585938538228697659132042653540557810857773837273303717]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_7, pr_191, pr_585938538228697659132042653540557810857773837273303717])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9609322039095554268277107484843200218262250152281700954275029793 : Nat.Prime 9609322039095554268277107484843200218262250152281700954275029793 :=
  lucas_cert 9609322039095554268277107484843200218262250152281700954275029793 3 27 [2, 2, 2, 2, 2, 11, 29, 5857, 161314755079848809, 246699183649097771, 4038639209521117873613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_11, pr_29, pr_5857, pr_161314755079848809, pr_246699183649097771, pr_4038639209521117873613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21505409328405921060057783156144213618485460844911284448661782641 : Nat.Prime 21505409328405921060057783156144213618485460844911284448661782641 :=
  lucas_cert 21505409328405921060057783156144213618485460844911284448661782641 3 27 [2, 2, 2, 2, 5, 23, 31, 67, 91591, 265273, 96204299, 11374421551, 211652666796760163161260271139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_23, pr_31, pr_67, pr_91591, pr_265273, pr_96204299, pr_11374421551, pr_211652666796760163161260271139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_88001338234326700695315986455482272586355782310144188047003818403 : Nat.Prime 88001338234326700695315986455482272586355782310144188047003818403 :=
  lucas_cert 88001338234326700695315986455482272586355782310144188047003818403 5 27 [2, 11, 31, 1467555919814248209164845694507, 87924568013237040569003074928423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_31, pr_1467555919814248209164845694507, pr_87924568013237040569003074928423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_359687424377961714750891763743933975334959200103759485840227631801 : Nat.Prime 359687424377961714750891763743933975334959200103759485840227631801 :=
  lucas_cert 359687424377961714750891763743933975334959200103759485840227631801 11 28 [2, 2, 2, 5, 5, 7, 47, 185381743, 113525892453255175870387, 259739185629476383999398730531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_7, pr_47, pr_185381743, pr_113525892453255175870387, pr_259739185629476383999398730531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_250496677636134194455624482113419891241717626649461375803326671768162580233 : Nat.Prime 250496677636134194455624482113419891241717626649461375803326671768162580233 :=
  lucas_cert 250496677636134194455624482113419891241717626649461375803326671768162580233 19 31 [2, 2, 2, 3, 7, 43, 5730394239397, 145682221187310389, 41536813528460498440041753380286490873471]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_43, pr_5730394239397, pr_145682221187310389, pr_41536813528460498440041753380286490873471])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_462968972850605487726216422914611666280373111850525667327093865346827818121 : Nat.Prime 462968972850605487726216422914611666280373111850525667327093865346827818121 :=
  lucas_cert 462968972850605487726216422914611666280373111850525667327093865346827818121 3 32 [2, 2, 2, 5, 67, 1466733552386143, 117778458435251795375960085654195025977584016903194382913]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_67, pr_1466733552386143, pr_117778458435251795375960085654195025977584016903194382913])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  · exact key [3, 43, 43, 127, 431, 9719, 490631, 2099863, 2932031007403, 365505823711978039310711, 20336952491372732458100553842885784919705927999, 250496677636134194455624482113419891241717626649461375803326671768162580233]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_43, pr_43, pr_127, pr_431, pr_9719, pr_490631, pr_2099863, pr_2932031007403, pr_365505823711978039310711, pr_20336952491372732458100553842885784919705927999, pr_250496677636134194455624482113419891241717626649461375803326671768162580233])
      (by decide +kernel)
  · exact key [3, 3, 7, 607, 112102729, 7432339208719, 341117531003194129, 845100400152152934331135470251, 19112684214957755703306290219340140859813072336321619, 1512768222413735255864403005264105839324374778520631853993]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_607, pr_112102729, pr_7432339208719, pr_341117531003194129, pr_845100400152152934331135470251, pr_19112684214957755703306290219340140859813072336321619, pr_1512768222413735255864403005264105839324374778520631853993])
      (by decide +kernel)
  · exact key [3, 11, 31, 1831, 2441, 4271, 270841, 331841, 484074637694471, 768614336404564651, 2305843009213693951, 31347559232075126851, 364371848053973128400380293624417256758401, 247054336699552168887961800292921715571154497761]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_31, pr_1831, pr_2441, pr_4271, pr_270841, pr_331841, pr_484074637694471, pr_768614336404564651, pr_2305843009213693951, pr_31347559232075126851, pr_364371848053973128400380293624417256758401, pr_247054336699552168887961800292921715571154497761])
      (by decide +kernel)
  · exact key [3, 3, 7, 619, 2473, 15451, 89620507, 2550183799, 415141630193, 2400744384937, 98277023988499, 68545852036177507, 8142767081771726171, 1953272766780718501831, 3976656429941438590393, 7521737478732572053581227840017636545169]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_619, pr_2473, pr_15451, pr_89620507, pr_2550183799, pr_415141630193, pr_2400744384937, pr_98277023988499, pr_68545852036177507, pr_8142767081771726171, pr_1953272766780718501831, pr_3976656429941438590393, pr_7521737478732572053581227840017636545169])
      (by decide +kernel)
  · exact key [3, 3, 3, 7, 7, 11, 19, 31, 43, 71, 73, 127, 151, 211, 281, 331, 337, 631, 5419, 23311, 29191, 86171, 92737, 106681, 122921, 152041, 649657, 664441, 870031, 983431, 1564921, 1765891, 18837001, 77158673929, 29728307155963706810228435378401, 11247702599676505481447137991664348691]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_3, pr_7, pr_7, pr_11, pr_19, pr_31, pr_43, pr_71, pr_73, pr_127, pr_151, pr_211, pr_281, pr_331, pr_337, pr_631, pr_5419, pr_23311, pr_29191, pr_86171, pr_92737, pr_106681, pr_122921, pr_152041, pr_649657, pr_664441, pr_870031, pr_983431, pr_1564921, pr_1765891, pr_18837001, pr_77158673929, pr_29728307155963706810228435378401, pr_11247702599676505481447137991664348691])
      (by decide +kernel)
  · exact key [3, 23, 59, 89, 233, 683, 1103, 2089, 18503, 64439, 3033169, 84819793631, 121333341977, 169523514238420211, 25925516494438382632167017, 5461859373498087771053790065009, 9609322039095554268277107484843200218262250152281700954275029793]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_23, pr_59, pr_89, pr_233, pr_683, pr_1103, pr_2089, pr_18503, pr_64439, pr_3033169, pr_84819793631, pr_121333341977, pr_169523514238420211, pr_25925516494438382632167017, pr_5461859373498087771053790065009, pr_9609322039095554268277107484843200218262250152281700954275029793])
      (by decide +kernel)
  · exact key [3, 3, 7, 643, 154723, 20636399209, 17866285599391, 480625710015394052365153, 5718761969788697451457489, 84115747449047881488635567801, 162259276829213363391578010288127, 210516800089955301807292488792588188869650399862249]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_643, pr_154723, pr_20636399209, pr_17866285599391, pr_480625710015394052365153, pr_5718761969788697451457489, pr_84115747449047881488635567801, pr_162259276829213363391578010288127, pr_210516800089955301807292488792588188869650399862249])
      (by decide +kernel)
  · exact key [3, 647, 7753, 43691, 131071, 174763, 524287, 17795830908608814443, 39044358788825633753, 3211586054639813621611, 6319957642033539607139, 2065255878519475622261353, 1269639828454588763972435091645259869185718465075550865591017]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_647, pr_7753, pr_43691, pr_131071, pr_174763, pr_524287, pr_17795830908608814443, pr_39044358788825633753, pr_3211586054639813621611, pr_6319957642033539607139, pr_2065255878519475622261353, pr_1269639828454588763972435091645259869185718465075550865591017])
      (by decide +kernel)
  · exact key [3, 11, 31, 131, 251, 601, 1801, 2731, 3251, 4051, 7151, 8191, 409891, 5840251, 7623851, 51879585551, 7812610577851, 145295143558111, 9860942209386451, 1245660907214169781926561543788801, 4613679391936953610429590532014122532260339739644049093601]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_31, pr_131, pr_251, pr_601, pr_1801, pr_2731, pr_3251, pr_4051, pr_7151, pr_8191, pr_409891, pr_5840251, pr_7623851, pr_51879585551, pr_7812610577851, pr_145295143558111, pr_9860942209386451, pr_1245660907214169781926561543788801, pr_4613679391936953610429590532014122532260339739644049093601])
      (by decide +kernel)
  · exact key [3, 3, 7, 666427, 104124649, 745988807, 6927735019, 20597276734348736647, 33157029794959983067039, 88116165754061081804047, 870035986098720987332873, 2077756847362348863128179, 30414028470765822165976581508161866432602988327347]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_666427, pr_104124649, pr_745988807, pr_6927735019, pr_20597276734348736647, pr_33157029794959983067039, pr_88116165754061081804047, pr_870035986098720987332873, pr_2077756847362348863128179, pr_30414028470765822165976581508161866432602988327347])
      (by decide +kernel)
  · exact key [3, 43, 127, 283, 659, 2351, 4513, 12503, 200033, 9106063, 13264529, 270447871, 165768537521, 762394321774681, 9934018379230425610659608142885693781941091888647157503817, 359687424377961714750891763743933975334959200103759485840227631801]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_43, pr_127, pr_283, pr_659, pr_2351, pr_4513, pr_12503, pr_200033, pr_9106063, pr_13264529, pr_270447871, pr_165768537521, pr_762394321774681, pr_9934018379230425610659608142885693781941091888647157503817, pr_359687424377961714750891763743933975334959200103759485840227631801])
      (by decide +kernel)
  · exact key [3, 3, 3, 7, 19, 73, 223, 1777, 1999, 3331, 10657, 17539, 169831, 304363, 321679, 1238761, 25781083, 26295457, 36085879, 199381087, 319020217, 616318177, 698962539799, 9853387597819, 107775231312019, 31031320083857011, 4096460559560875111, 1270593144646505233013326197403]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_3, pr_7, pr_19, pr_73, pr_223, pr_1777, pr_1999, pr_3331, pr_10657, pr_17539, pr_169831, pr_304363, pr_321679, pr_1238761, pr_25781083, pr_26295457, pr_36085879, pr_199381087, pr_319020217, pr_616318177, pr_698962539799, pr_9853387597819, pr_107775231312019, pr_31031320083857011, pr_4096460559560875111, pr_1270593144646505233013326197403])
      (by decide +kernel)
  · exact key [3, 11, 31, 93131, 464311, 7327657, 193707721, 1532217641, 761838257287, 6713103182899, 21505409328405921060057783156144213618485460844911284448661782641, 462968972850605487726216422914611666280373111850525667327093865346827818121]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_31, pr_93131, pr_464311, pr_7327657, pr_193707721, pr_1532217641, pr_761838257287, pr_6713103182899, pr_21505409328405921060057783156144213618485460844911284448661782641, pr_462968972850605487726216422914611666280373111850525667327093865346827818121])
      (by decide +kernel)
  · exact key [3, 3, 7, 227, 3391, 23279, 48817, 65993, 156619, 1868569, 10113049, 28448881, 636190001, 1066818132868207, 491003369344660409, 320021624768405574452943847, 4760137992283599860814226997712217, 8067670082858802084066104063317410636310881590473931569]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_227, pr_3391, pr_23279, pr_48817, pr_65993, pr_156619, pr_1868569, pr_10113049, pr_28448881, pr_636190001, pr_1066818132868207, pr_491003369344660409, pr_320021624768405574452943847, pr_4760137992283599860814226997712217, pr_8067670082858802084066104063317410636310881590473931569])
      (by decide +kernel)
  · exact key [3, 23, 89, 683, 647219, 1434929, 715827883, 2147483647, 37368615235403, 5560125493425335999, 126901141805369975317583, 1444211137344578755413561460184550803276100931567, 88001338234326700695315986455482272586355782310144188047003818403]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_23, pr_89, pr_683, pr_647219, pr_1434929, pr_715827883, pr_2147483647, pr_37368615235403, pr_5560125493425335999, pr_126901141805369975317583, pr_1444211137344578755413561460184550803276100931567, pr_88001338234326700695315986455482272586355782310144188047003818403])
      (by decide +kernel)
  · exact key [3, 43, 127, 6073159, 1428389887, 2513690593, 62228099977, 4363953127297, 4432676798593, 2883580030222424891, 4391115859495019452210297067047180796674861654177048737558611, 58961804474844164724814095915114338093146118248375213688557057]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_43, pr_127, pr_6073159, pr_1428389887, pr_2513690593, pr_62228099977, pr_4363953127297, pr_4432676798593, pr_2883580030222424891, pr_4391115859495019452210297067047180796674861654177048737558611, pr_58961804474844164724814095915114338093146118248375213688557057])
      (by decide +kernel)
  · exact key [3, 3, 7, 11, 31, 47, 139, 151, 331, 691, 14951, 178481, 2796203, 4036961, 1884103651, 168749965921, 10052678938039, 345767385170491, 2646507710984041, 74078343132499989110265409250618045323263715522281571, 162383614111595675973306320509614573241829932932497191]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_11, pr_31, pr_47, pr_139, pr_151, pr_331, pr_691, pr_14951, pr_178481, pr_2796203, pr_4036961, pr_1884103651, pr_168749965921, pr_10052678938039, pr_345767385170491, pr_2646507710984041, pr_74078343132499989110265409250618045323263715522281571, pr_162383614111595675973306320509614573241829932932497191])
      (by decide +kernel)

import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3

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

theorem pr_331 : Nat.Prime 331 := by norm_num

theorem pr_337 : Nat.Prime 337 := by norm_num

theorem pr_353 : Nat.Prime 353 := by norm_num

theorem pr_359 : Nat.Prime 359 := by norm_num

theorem pr_367 : Nat.Prime 367 := by norm_num

theorem pr_373 : Nat.Prime 373 := by norm_num

theorem pr_379 : Nat.Prime 379 := by norm_num

theorem pr_383 : Nat.Prime 383 := by norm_num

theorem pr_389 : Nat.Prime 389 := by norm_num

theorem pr_401 : Nat.Prime 401 := by norm_num

theorem pr_409 : Nat.Prime 409 := by norm_num

theorem pr_419 : Nat.Prime 419 := by norm_num

theorem pr_421 : Nat.Prime 421 := by norm_num

theorem pr_439 : Nat.Prime 439 := by norm_num

theorem pr_443 : Nat.Prime 443 := by norm_num

theorem pr_457 : Nat.Prime 457 := by norm_num

theorem pr_467 : Nat.Prime 467 := by norm_num

theorem pr_479 : Nat.Prime 479 := by norm_num

theorem pr_487 : Nat.Prime 487 := by norm_num

theorem pr_491 : Nat.Prime 491 := by norm_num

theorem pr_509 : Nat.Prime 509 := by norm_num

theorem pr_523 : Nat.Prime 523 := by norm_num

theorem pr_541 : Nat.Prime 541 := by norm_num

theorem pr_557 : Nat.Prime 557 := by norm_num

theorem pr_563 : Nat.Prime 563 := by norm_num

theorem pr_569 : Nat.Prime 569 := by norm_num

theorem pr_571 : Nat.Prime 571 := by norm_num

theorem pr_577 : Nat.Prime 577 := by norm_num

theorem pr_587 : Nat.Prime 587 := by norm_num

theorem pr_593 : Nat.Prime 593 := by norm_num

theorem pr_599 : Nat.Prime 599 := by norm_num

theorem pr_601 : Nat.Prime 601 := by norm_num

theorem pr_619 : Nat.Prime 619 := by norm_num

theorem pr_631 : Nat.Prime 631 := by norm_num

theorem pr_641 : Nat.Prime 641 := by norm_num

theorem pr_643 : Nat.Prime 643 := by norm_num

theorem pr_647 : Nat.Prime 647 := by norm_num

theorem pr_659 : Nat.Prime 659 := by norm_num

theorem pr_661 : Nat.Prime 661 := by norm_num

theorem pr_677 : Nat.Prime 677 := by norm_num

theorem pr_683 : Nat.Prime 683 := by norm_num

theorem pr_709 : Nat.Prime 709 := by norm_num

theorem pr_727 : Nat.Prime 727 := by norm_num

theorem pr_751 : Nat.Prime 751 := by norm_num

theorem pr_797 : Nat.Prime 797 := by norm_num

theorem pr_809 : Nat.Prime 809 := by norm_num

theorem pr_811 : Nat.Prime 811 := by norm_num

theorem pr_823 : Nat.Prime 823 := by norm_num

theorem pr_827 : Nat.Prime 827 := by norm_num

theorem pr_829 : Nat.Prime 829 := by norm_num

theorem pr_839 : Nat.Prime 839 := by norm_num

theorem pr_853 : Nat.Prime 853 := by norm_num

theorem pr_863 : Nat.Prime 863 := by norm_num

theorem pr_887 : Nat.Prime 887 := by norm_num

theorem pr_911 : Nat.Prime 911 := by norm_num

theorem pr_919 : Nat.Prime 919 := by norm_num

theorem pr_941 : Nat.Prime 941 := by norm_num

theorem pr_967 : Nat.Prime 967 := by norm_num

theorem pr_971 : Nat.Prime 971 := by norm_num

theorem pr_983 : Nat.Prime 983 := by norm_num

theorem pr_991 : Nat.Prime 991 := by norm_num

theorem pr_1009 : Nat.Prime 1009 := by norm_num

theorem pr_1051 : Nat.Prime 1051 := by norm_num

theorem pr_1063 : Nat.Prime 1063 := by norm_num

theorem pr_1091 : Nat.Prime 1091 := by norm_num

theorem pr_1093 : Nat.Prime 1093 := by norm_num

theorem pr_1103 : Nat.Prime 1103 := by norm_num

theorem pr_1129 : Nat.Prime 1129 := by norm_num

theorem pr_1151 : Nat.Prime 1151 := by norm_num

theorem pr_1163 : Nat.Prime 1163 := by norm_num

theorem pr_1171 : Nat.Prime 1171 := by norm_num

theorem pr_1187 : Nat.Prime 1187 := by norm_num

theorem pr_1229 : Nat.Prime 1229 := by norm_num

theorem pr_1237 : Nat.Prime 1237 := by norm_num

theorem pr_1277 : Nat.Prime 1277 := by norm_num

theorem pr_1283 : Nat.Prime 1283 := by norm_num

theorem pr_1289 : Nat.Prime 1289 := by norm_num

theorem pr_1307 : Nat.Prime 1307 := by norm_num

theorem pr_1319 : Nat.Prime 1319 := by norm_num

theorem pr_1367 : Nat.Prime 1367 := by norm_num

theorem pr_1409 : Nat.Prime 1409 := by norm_num

theorem pr_1423 : Nat.Prime 1423 := by norm_num

theorem pr_1447 : Nat.Prime 1447 := by norm_num

theorem pr_1481 : Nat.Prime 1481 := by norm_num

theorem pr_1511 : Nat.Prime 1511 := by norm_num

theorem pr_1553 : Nat.Prime 1553 := by norm_num

theorem pr_1559 : Nat.Prime 1559 := by norm_num

theorem pr_1571 : Nat.Prime 1571 := by norm_num

theorem pr_1607 : Nat.Prime 1607 := by norm_num

theorem pr_1621 : Nat.Prime 1621 := by norm_num

theorem pr_1699 : Nat.Prime 1699 := by norm_num

theorem pr_1723 : Nat.Prime 1723 := by norm_num

theorem pr_1787 : Nat.Prime 1787 := by norm_num

theorem pr_1811 : Nat.Prime 1811 := by norm_num

theorem pr_1889 : Nat.Prime 1889 := by norm_num

theorem pr_1907 : Nat.Prime 1907 := by norm_num

theorem pr_1951 : Nat.Prime 1951 := by norm_num

theorem pr_1979 : Nat.Prime 1979 := by norm_num

theorem pr_2003 : Nat.Prime 2003 := by norm_num

theorem pr_2027 : Nat.Prime 2027 := by norm_num

theorem pr_2039 : Nat.Prime 2039 := by norm_num

theorem pr_2087 : Nat.Prime 2087 := by norm_num

theorem pr_2099 : Nat.Prime 2099 := by norm_num

theorem pr_2161 : Nat.Prime 2161 := by norm_num

theorem pr_2203 : Nat.Prime 2203 := by norm_num

theorem pr_2207 : Nat.Prime 2207 := by norm_num

theorem pr_2243 : Nat.Prime 2243 := by norm_num

theorem pr_2351 : Nat.Prime 2351 := by norm_num

theorem pr_2381 : Nat.Prime 2381 := by norm_num

theorem pr_2441 : Nat.Prime 2441 := by norm_num

theorem pr_2503 : Nat.Prime 2503 := by norm_num

theorem pr_2531 : Nat.Prime 2531 := by norm_num

theorem pr_2551 : Nat.Prime 2551 := by norm_num

theorem pr_2593 : Nat.Prime 2593 := by norm_num

theorem pr_2609 : Nat.Prime 2609 := by norm_num

theorem pr_2689 : Nat.Prime 2689 := by norm_num

theorem pr_2707 : Nat.Prime 2707 := by norm_num

theorem pr_2711 : Nat.Prime 2711 := by norm_num

theorem pr_2713 : Nat.Prime 2713 := by norm_num

theorem pr_2903 : Nat.Prime 2903 := by norm_num

theorem pr_2957 : Nat.Prime 2957 := by norm_num

theorem pr_2971 : Nat.Prime 2971 := by norm_num

theorem pr_3041 : Nat.Prime 3041 := by norm_num

theorem pr_3049 : Nat.Prime 3049 := by norm_num

theorem pr_3203 : Nat.Prime 3203 := by norm_num

theorem pr_3301 : Nat.Prime 3301 := by norm_num

theorem pr_3343 : Nat.Prime 3343 := by norm_num

theorem pr_3463 : Nat.Prime 3463 := by norm_num

theorem pr_3469 : Nat.Prime 3469 := by norm_num

theorem pr_3491 : Nat.Prime 3491 := by norm_num

theorem pr_3547 : Nat.Prime 3547 := by norm_num

theorem pr_3571 : Nat.Prime 3571 := by norm_num

theorem pr_3739 : Nat.Prime 3739 := by norm_num

theorem pr_3833 : Nat.Prime 3833 := by norm_num

theorem pr_3853 : Nat.Prime 3853 := by norm_num

theorem pr_3989 : Nat.Prime 3989 := by norm_num

theorem pr_4007 : Nat.Prime 4007 := by norm_num

theorem pr_4073 : Nat.Prime 4073 := by norm_num

theorem pr_4229 : Nat.Prime 4229 := by norm_num

theorem pr_4337 : Nat.Prime 4337 := by norm_num

theorem pr_4493 : Nat.Prime 4493 := by norm_num

theorem pr_4621 : Nat.Prime 4621 := by norm_num

theorem pr_4937 : Nat.Prime 4937 := by norm_num

theorem pr_4973 : Nat.Prime 4973 := by norm_num

theorem pr_5171 : Nat.Prime 5171 := by norm_num

theorem pr_5279 : Nat.Prime 5279 := by norm_num

theorem pr_5387 : Nat.Prime 5387 := by norm_num

theorem pr_5413 : Nat.Prime 5413 := by norm_num

theorem pr_5573 : Nat.Prime 5573 := by norm_num

theorem pr_5711 : Nat.Prime 5711 := by norm_num

theorem pr_5741 : Nat.Prime 5741 := by norm_num

theorem pr_5743 : Nat.Prime 5743 := by norm_num

theorem pr_6173 : Nat.Prime 6173 := by norm_num

theorem pr_6247 : Nat.Prime 6247 := by norm_num

theorem pr_6323 : Nat.Prime 6323 := by norm_num

theorem pr_6329 : Nat.Prime 6329 := by norm_num

theorem pr_6379 : Nat.Prime 6379 := by norm_num

theorem pr_6449 : Nat.Prime 6449 := by norm_num

theorem pr_6469 : Nat.Prime 6469 := by norm_num

theorem pr_6491 : Nat.Prime 6491 := by norm_num

theorem pr_6577 : Nat.Prime 6577 := by norm_num

theorem pr_6679 : Nat.Prime 6679 := by norm_num

theorem pr_6781 : Nat.Prime 6781 := by norm_num

theorem pr_6791 : Nat.Prime 6791 := by norm_num

theorem pr_6961 : Nat.Prime 6961 := by norm_num

theorem pr_7393 : Nat.Prime 7393 := by norm_num

theorem pr_7433 : Nat.Prime 7433 := by norm_num

theorem pr_7451 : Nat.Prime 7451 := by norm_num

theorem pr_7459 : Nat.Prime 7459 := by norm_num

theorem pr_7577 : Nat.Prime 7577 := by norm_num

theorem pr_7621 : Nat.Prime 7621 := by norm_num

theorem pr_7829 : Nat.Prime 7829 := by norm_num

theorem pr_8231 : Nat.Prime 8231 := by norm_num

theorem pr_8353 : Nat.Prime 8353 := by norm_num

theorem pr_8389 : Nat.Prime 8389 := by norm_num

theorem pr_8429 : Nat.Prime 8429 := by norm_num

theorem pr_8443 : Nat.Prime 8443 := by norm_num

theorem pr_8467 : Nat.Prime 8467 := by norm_num

theorem pr_8623 : Nat.Prime 8623 := by norm_num

theorem pr_9029 : Nat.Prime 9029 := by norm_num

theorem pr_9137 : Nat.Prime 9137 := by norm_num

theorem pr_9157 : Nat.Prime 9157 := by norm_num

theorem pr_9283 : Nat.Prime 9283 := by norm_num

theorem pr_9613 : Nat.Prime 9613 := by norm_num

theorem pr_9733 : Nat.Prime 9733 := by norm_num

theorem pr_10069 : Nat.Prime 10069 :=
  lucas_cert 10069 2 2 [2, 2, 3, 839]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_839])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10243 : Nat.Prime 10243 :=
  lucas_cert 10243 7 2 [2, 3, 3, 569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10487 : Nat.Prime 10487 :=
  lucas_cert 10487 5 2 [2, 7, 7, 107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10861 : Nat.Prime 10861 :=
  lucas_cert 10861 2 2 [2, 2, 3, 5, 181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10891 : Nat.Prime 10891 :=
  lucas_cert 10891 2 2 [2, 3, 3, 5, 11, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_11, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10903 : Nat.Prime 10903 :=
  lucas_cert 10903 3 2 [2, 3, 23, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11161 : Nat.Prime 11161 :=
  lucas_cert 11161 7 2 [2, 2, 2, 3, 3, 5, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11383 : Nat.Prime 11383 :=
  lucas_cert 11383 5 2 [2, 3, 7, 271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11471 : Nat.Prime 11471 :=
  lucas_cert 11471 11 2 [2, 5, 31, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_31, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11483 : Nat.Prime 11483 :=
  lucas_cert 11483 2 2 [2, 5741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_5741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11779 : Nat.Prime 11779 :=
  lucas_cert 11779 2 2 [2, 3, 13, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12037 : Nat.Prime 12037 :=
  lucas_cert 12037 5 2 [2, 2, 3, 17, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_17, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12041 : Nat.Prime 12041 :=
  lucas_cert 12041 3 2 [2, 2, 2, 5, 7, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_7, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12143 : Nat.Prime 12143 :=
  lucas_cert 12143 10 2 [2, 13, 467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12347 : Nat.Prime 12347 :=
  lucas_cert 12347 2 2 [2, 6173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_6173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12659 : Nat.Prime 12659 :=
  lucas_cert 12659 2 2 [2, 6329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_6329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12841 : Nat.Prime 12841 :=
  lucas_cert 12841 21 2 [2, 2, 2, 3, 5, 107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12899 : Nat.Prime 12899 :=
  lucas_cert 12899 2 2 [2, 6449]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_6449])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12967 : Nat.Prime 12967 :=
  lucas_cert 12967 3 2 [2, 3, 2161]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2161])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12983 : Nat.Prime 12983 :=
  lucas_cert 12983 5 2 [2, 6491]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_6491])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13267 : Nat.Prime 13267 :=
  lucas_cert 13267 3 2 [2, 3, 3, 11, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13649 : Nat.Prime 13649 :=
  lucas_cert 13649 3 2 [2, 2, 2, 2, 853]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_853])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13807 : Nat.Prime 13807 :=
  lucas_cert 13807 5 2 [2, 3, 3, 13, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14419 : Nat.Prime 14419 :=
  lucas_cert 14419 2 2 [2, 3, 3, 3, 3, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14533 : Nat.Prime 14533 :=
  lucas_cert 14533 2 2 [2, 2, 3, 7, 173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14867 : Nat.Prime 14867 :=
  lucas_cert 14867 2 2 [2, 7433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_7433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14887 : Nat.Prime 14887 :=
  lucas_cert 14887 3 2 [2, 3, 3, 827]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_827])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15233 : Nat.Prime 15233 :=
  lucas_cert 15233 3 2 [2, 2, 2, 2, 2, 2, 2, 7, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15413 : Nat.Prime 15413 :=
  lucas_cert 15413 2 2 [2, 2, 3853]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3853])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15973 : Nat.Prime 15973 :=
  lucas_cert 15973 7 2 [2, 2, 3, 11, 11, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_11, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16267 : Nat.Prime 16267 :=
  lucas_cert 16267 3 2 [2, 3, 2711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16433 : Nat.Prime 16433 :=
  lucas_cert 16433 3 2 [2, 2, 2, 2, 13, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_13, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16493 : Nat.Prime 16493 :=
  lucas_cert 16493 2 2 [2, 2, 7, 19, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_19, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16699 : Nat.Prime 16699 :=
  lucas_cert 16699 3 2 [2, 3, 11, 11, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_11, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16937 : Nat.Prime 16937 :=
  lucas_cert 16937 3 2 [2, 2, 2, 29, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_29, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17293 : Nat.Prime 17293 :=
  lucas_cert 17293 7 2 [2, 2, 3, 11, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17467 : Nat.Prime 17467 :=
  lucas_cert 17467 3 2 [2, 3, 41, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_41, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18133 : Nat.Prime 18133 :=
  lucas_cert 18133 5 2 [2, 2, 3, 1511]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1511])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18919 : Nat.Prime 18919 :=
  lucas_cert 18919 3 2 [2, 3, 3, 1051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19013 : Nat.Prime 19013 :=
  lucas_cert 19013 2 2 [2, 2, 7, 7, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_7, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19207 : Nat.Prime 19207 :=
  lucas_cert 19207 5 2 [2, 3, 3, 11, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19237 : Nat.Prime 19237 :=
  lucas_cert 19237 2 2 [2, 2, 3, 7, 229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19403 : Nat.Prime 19403 :=
  lucas_cert 19403 2 2 [2, 89, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_89, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19421 : Nat.Prime 19421 :=
  lucas_cert 19421 3 2 [2, 2, 5, 971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20071 : Nat.Prime 20071 :=
  lucas_cert 20071 3 2 [2, 3, 3, 5, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20249 : Nat.Prime 20249 :=
  lucas_cert 20249 3 2 [2, 2, 2, 2531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20857 : Nat.Prime 20857 :=
  lucas_cert 20857 10 2 [2, 2, 2, 3, 11, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22123 : Nat.Prime 22123 :=
  lucas_cert 22123 2 2 [2, 3, 3, 1229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22367 : Nat.Prime 22367 :=
  lucas_cert 22367 5 2 [2, 53, 211]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_53, pr_211])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22777 : Nat.Prime 22777 :=
  lucas_cert 22777 7 2 [2, 2, 2, 3, 13, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_13, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22861 : Nat.Prime 22861 :=
  lucas_cert 22861 2 2 [2, 2, 3, 3, 5, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23269 : Nat.Prime 23269 :=
  lucas_cert 23269 6 2 [2, 2, 3, 7, 277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23671 : Nat.Prime 23671 :=
  lucas_cert 23671 3 2 [2, 3, 3, 5, 263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23743 : Nat.Prime 23743 :=
  lucas_cert 23743 3 2 [2, 3, 3, 1319]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1319])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23761 : Nat.Prime 23761 :=
  lucas_cert 23761 7 2 [2, 2, 2, 2, 3, 3, 3, 5, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24083 : Nat.Prime 24083 :=
  lucas_cert 24083 2 2 [2, 12041]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_12041])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24551 : Nat.Prime 24551 :=
  lucas_cert 24551 7 2 [2, 5, 5, 491]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_491])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25057 : Nat.Prime 25057 :=
  lucas_cert 25057 5 2 [2, 2, 2, 2, 2, 3, 3, 3, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25243 : Nat.Prime 25243 :=
  lucas_cert 25243 2 2 [2, 3, 7, 601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26113 : Nat.Prime 26113 :=
  lucas_cert 26113 7 2 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27409 : Nat.Prime 27409 :=
  lucas_cert 27409 13 2 [2, 2, 2, 2, 3, 571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27617 : Nat.Prime 27617 :=
  lucas_cert 27617 3 2 [2, 2, 2, 2, 2, 863]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_863])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27691 : Nat.Prime 27691 :=
  lucas_cert 27691 3 2 [2, 3, 5, 13, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_13, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28087 : Nat.Prime 28087 :=
  lucas_cert 28087 3 2 [2, 3, 31, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29573 : Nat.Prime 29573 :=
  lucas_cert 29573 2 2 [2, 2, 7393]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7393])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30911 : Nat.Prime 30911 :=
  lucas_cert 30911 17 2 [2, 5, 11, 281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32143 : Nat.Prime 32143 :=
  lucas_cert 32143 6 2 [2, 3, 11, 487]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_487])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32479 : Nat.Prime 32479 :=
  lucas_cert 32479 6 2 [2, 3, 5413]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5413])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32987 : Nat.Prime 32987 :=
  lucas_cert 32987 2 2 [2, 16493]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_16493])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33773 : Nat.Prime 33773 :=
  lucas_cert 33773 2 2 [2, 2, 8443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_8443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34607 : Nat.Prime 34607 :=
  lucas_cert 34607 10 2 [2, 11, 11, 11, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_11, pr_11, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34913 : Nat.Prime 34913 :=
  lucas_cert 34913 3 2 [2, 2, 2, 2, 2, 1091]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_1091])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36479 : Nat.Prime 36479 :=
  lucas_cert 36479 7 2 [2, 13, 23, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_23, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36629 : Nat.Prime 36629 :=
  lucas_cert 36629 2 2 [2, 2, 9157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_9157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37501 : Nat.Prime 37501 :=
  lucas_cert 37501 2 2 [2, 2, 3, 5, 5, 5, 5, 5]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_5, pr_5])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38287 : Nat.Prime 38287 :=
  lucas_cert 38287 7 2 [2, 3, 3, 3, 709]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_709])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40973 : Nat.Prime 40973 :=
  lucas_cert 40973 2 2 [2, 2, 10243]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_10243])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41203 : Nat.Prime 41203 :=
  lucas_cert 41203 3 2 [2, 3, 3, 3, 7, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42017 : Nat.Prime 42017 :=
  lucas_cert 42017 3 2 [2, 2, 2, 2, 2, 13, 101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42697 : Nat.Prime 42697 :=
  lucas_cert 42697 5 2 [2, 2, 2, 3, 3, 593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43451 : Nat.Prime 43451 :=
  lucas_cert 43451 2 2 [2, 5, 5, 11, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_11, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43961 : Nat.Prime 43961 :=
  lucas_cert 43961 6 2 [2, 2, 2, 5, 7, 157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_7, pr_157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44383 : Nat.Prime 44383 :=
  lucas_cert 44383 3 2 [2, 3, 13, 569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44843 : Nat.Prime 44843 :=
  lucas_cert 44843 5 2 [2, 7, 3203]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_3203])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45533 : Nat.Prime 45533 :=
  lucas_cert 45533 2 2 [2, 2, 11383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_46153 : Nat.Prime 46153 :=
  lucas_cert 46153 5 2 [2, 2, 2, 3, 3, 641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48533 : Nat.Prime 48533 :=
  lucas_cert 48533 2 2 [2, 2, 11, 1103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_1103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50119 : Nat.Prime 50119 :=
  lucas_cert 50119 3 2 [2, 3, 8353]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_8353])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51869 : Nat.Prime 51869 :=
  lucas_cert 51869 2 2 [2, 2, 12967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_12967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53089 : Nat.Prime 53089 :=
  lucas_cert 53089 31 2 [2, 2, 2, 2, 2, 3, 7, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55009 : Nat.Prime 55009 :=
  lucas_cert 55009 7 2 [2, 2, 2, 2, 2, 3, 3, 191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61297 : Nat.Prime 61297 :=
  lucas_cert 61297 7 2 [2, 2, 2, 2, 3, 1277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_1277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65419 : Nat.Prime 65419 :=
  lucas_cert 65419 3 2 [2, 3, 10903]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_10903])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70379 : Nat.Prime 70379 :=
  lucas_cert 70379 6 3 [2, 7, 11, 457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70729 : Nat.Prime 70729 :=
  lucas_cert 70729 22 3 [2, 2, 2, 3, 7, 421]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_421])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71347 : Nat.Prime 71347 :=
  lucas_cert 71347 2 3 [2, 3, 11, 23, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_23, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_72859 : Nat.Prime 72859 :=
  lucas_cert 72859 2 3 [2, 3, 12143]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_12143])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_72959 : Nat.Prime 72959 :=
  lucas_cert 72959 17 3 [2, 36479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_36479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_73259 : Nat.Prime 73259 :=
  lucas_cert 73259 2 3 [2, 36629]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_36629])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_74177 : Nat.Prime 74177 :=
  lucas_cert 74177 3 3 [2, 2, 2, 2, 2, 2, 19, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_19, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_74903 : Nat.Prime 74903 :=
  lucas_cert 74903 5 3 [2, 17, 2203]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_2203])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_75011 : Nat.Prime 75011 :=
  lucas_cert 75011 6 3 [2, 5, 13, 577]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_577])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_76283 : Nat.Prime 76283 :=
  lucas_cert 76283 2 3 [2, 43, 887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_43, pr_887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_82963 : Nat.Prime 82963 :=
  lucas_cert 82963 3 3 [2, 3, 3, 11, 419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_84211 : Nat.Prime 84211 :=
  lucas_cert 84211 3 3 [2, 3, 5, 7, 401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_88997 : Nat.Prime 88997 :=
  lucas_cert 88997 2 3 [2, 2, 19, 1171]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_1171])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_91513 : Nat.Prime 91513 :=
  lucas_cert 91513 10 3 [2, 2, 2, 3, 3, 31, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_31, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_95531 : Nat.Prime 95531 :=
  lucas_cert 95531 2 3 [2, 5, 41, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_41, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_95737 : Nat.Prime 95737 :=
  lucas_cert 95737 5 3 [2, 2, 2, 3, 3989]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3989])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_104369 : Nat.Prime 104369 :=
  lucas_cert 104369 3 3 [2, 2, 2, 2, 11, 593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_114001 : Nat.Prime 114001 :=
  lucas_cert 114001 7 3 [2, 2, 2, 2, 3, 5, 5, 5, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_114601 : Nat.Prime 114601 :=
  lucas_cert 114601 19 3 [2, 2, 2, 3, 5, 5, 191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_116797 : Nat.Prime 116797 :=
  lucas_cert 116797 5 3 [2, 2, 3, 9733]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_9733])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_117119 : Nat.Prime 117119 :=
  lucas_cert 117119 7 3 [2, 31, 1889]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_31, pr_1889])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_123677 : Nat.Prime 123677 :=
  lucas_cert 123677 2 3 [2, 2, 7, 7, 631]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_7, pr_631])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_129937 : Nat.Prime 129937 :=
  lucas_cert 129937 7 3 [2, 2, 2, 2, 3, 2707]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_2707])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_138071 : Nat.Prime 138071 :=
  lucas_cert 138071 13 3 [2, 5, 13807]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13807])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_140407 : Nat.Prime 140407 :=
  lucas_cert 140407 5 3 [2, 3, 7, 3343]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_3343])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_142097 : Nat.Prime 142097 :=
  lucas_cert 142097 3 3 [2, 2, 2, 2, 83, 107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_83, pr_107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_142567 : Nat.Prime 142567 :=
  lucas_cert 142567 6 3 [2, 3, 23761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_144569 : Nat.Prime 144569 :=
  lucas_cert 144569 3 3 [2, 2, 2, 17, 1063]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_1063])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_145417 : Nat.Prime 145417 :=
  lucas_cert 145417 5 3 [2, 2, 2, 3, 73, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_73, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_146519 : Nat.Prime 146519 :=
  lucas_cert 146519 7 3 [2, 73259]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_73259])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_152093 : Nat.Prime 152093 :=
  lucas_cert 152093 2 3 [2, 2, 47, 809]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_47, pr_809])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_152231 : Nat.Prime 152231 :=
  lucas_cert 152231 14 3 [2, 5, 13, 1171]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_1171])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_165983 : Nat.Prime 165983 :=
  lucas_cert 165983 5 3 [2, 37, 2243]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_37, pr_2243])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_166363 : Nat.Prime 166363 :=
  lucas_cert 166363 3 3 [2, 3, 7, 17, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_17, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_166841 : Nat.Prime 166841 :=
  lucas_cert 166841 3 3 [2, 2, 2, 5, 43, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_43, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_174931 : Nat.Prime 174931 :=
  lucas_cert 174931 2 3 [2, 3, 5, 7, 7, 7, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_7, pr_7, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_191677 : Nat.Prime 191677 :=
  lucas_cert 191677 2 3 [2, 2, 3, 15973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_15973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_196039 : Nat.Prime 196039 :=
  lucas_cert 196039 3 3 [2, 3, 3, 10891]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_10891])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_201337 : Nat.Prime 201337 :=
  lucas_cert 201337 5 3 [2, 2, 2, 3, 8389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_8389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_208721 : Nat.Prime 208721 :=
  lucas_cert 208721 3 3 [2, 2, 2, 2, 5, 2609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_2609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_225157 : Nat.Prime 225157 :=
  lucas_cert 225157 2 3 [2, 2, 3, 29, 647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_29, pr_647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_234239 : Nat.Prime 234239 :=
  lucas_cert 234239 11 3 [2, 117119]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_117119])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_243623 : Nat.Prime 243623 :=
  lucas_cert 243623 7 3 [2, 41, 2971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_2971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_248167 : Nat.Prime 248167 :=
  lucas_cert 248167 5 3 [2, 3, 3, 17, 811]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_17, pr_811])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_276919 : Nat.Prime 276919 :=
  lucas_cert 276919 11 3 [2, 3, 46153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_46153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_286001 : Nat.Prime 286001 :=
  lucas_cert 286001 3 3 [2, 2, 2, 2, 5, 5, 5, 11, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_5, pr_11, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_309577 : Nat.Prime 309577 :=
  lucas_cert 309577 5 3 [2, 2, 2, 3, 12899]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_12899])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_337339 : Nat.Prime 337339 :=
  lucas_cert 337339 2 3 [2, 3, 3, 3, 6247]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_6247])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_340409 : Nat.Prime 340409 :=
  lucas_cert 340409 3 3 [2, 2, 2, 17, 2503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_2503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_341749 : Nat.Prime 341749 :=
  lucas_cert 341749 2 3 [2, 2, 3, 3, 11, 863]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_11, pr_863])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_359549 : Nat.Prime 359549 :=
  lucas_cert 359549 2 3 [2, 2, 7, 12841]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_12841])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_364291 : Nat.Prime 364291 :=
  lucas_cert 364291 2 3 [2, 3, 5, 12143]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_12143])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_379889 : Nat.Prime 379889 :=
  lucas_cert 379889 3 3 [2, 2, 2, 2, 23743]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_23743])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_382507 : Nat.Prime 382507 :=
  lucas_cert 382507 2 3 [2, 3, 37, 1723]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_37, pr_1723])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_390343 : Nat.Prime 390343 :=
  lucas_cert 390343 3 3 [2, 3, 67, 971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_67, pr_971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_400339 : Nat.Prime 400339 :=
  lucas_cert 400339 3 3 [2, 3, 3, 23, 967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_23, pr_967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_406123 : Nat.Prime 406123 :=
  lucas_cert 406123 3 3 [2, 3, 113, 599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_113, pr_599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_430921 : Nat.Prime 430921 :=
  lucas_cert 430921 11 3 [2, 2, 2, 3, 3, 3, 3, 5, 7, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_7, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_459961 : Nat.Prime 459961 :=
  lucas_cert 459961 11 3 [2, 2, 2, 3, 5, 3833]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_3833])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_467681 : Nat.Prime 467681 :=
  lucas_cert 467681 6 3 [2, 2, 2, 2, 2, 5, 37, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_37, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_485657 : Nat.Prime 485657 :=
  lucas_cert 485657 3 3 [2, 2, 2, 17, 3571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_3571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_487247 : Nat.Prime 487247 :=
  lucas_cert 487247 5 3 [2, 243623]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_243623])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_494719 : Nat.Prime 494719 :=
  lucas_cert 494719 6 3 [2, 3, 7, 11779]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11779])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_501191 : Nat.Prime 501191 :=
  lucas_cert 501191 11 3 [2, 5, 50119]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_50119])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_510889 : Nat.Prime 510889 :=
  lucas_cert 510889 26 3 [2, 2, 2, 3, 7, 3041]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_3041])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_554129 : Nat.Prime 554129 :=
  lucas_cert 554129 3 3 [2, 2, 2, 2, 59, 587]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_59, pr_587])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_575623 : Nat.Prime 575623 :=
  lucas_cert 575623 3 3 [2, 3, 3, 113, 283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_113, pr_283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_585619 : Nat.Prime 585619 :=
  lucas_cert 585619 2 3 [2, 3, 11, 19, 467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_19, pr_467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_595481 : Nat.Prime 595481 :=
  lucas_cert 595481 3 3 [2, 2, 2, 5, 14887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_14887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_659741 : Nat.Prime 659741 :=
  lucas_cert 659741 2 3 [2, 2, 5, 32987]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_32987])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_661343 : Nat.Prime 661343 :=
  lucas_cert 661343 5 3 [2, 11, 23, 1307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_23, pr_1307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_684007 : Nat.Prime 684007 :=
  lucas_cert 684007 5 3 [2, 3, 114001]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_114001])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_713177 : Nat.Prime 713177 :=
  lucas_cert 713177 3 3 [2, 2, 2, 239, 373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_239, pr_373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_743591 : Nat.Prime 743591 :=
  lucas_cert 743591 14 3 [2, 5, 23, 53, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_23, pr_53, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_770309 : Nat.Prime 770309 :=
  lucas_cert 770309 2 3 [2, 2, 7, 11, 41, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_11, pr_41, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_803989 : Nat.Prime 803989 :=
  lucas_cert 803989 11 3 [2, 2, 3, 3, 23, 971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_23, pr_971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_840341 : Nat.Prime 840341 :=
  lucas_cert 840341 2 3 [2, 2, 5, 42017]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_42017])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_869273 : Nat.Prime 869273 :=
  lucas_cert 869273 3 3 [2, 2, 2, 193, 563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_193, pr_563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_895901 : Nat.Prime 895901 :=
  lucas_cert 895901 2 3 [2, 2, 5, 5, 17, 17, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_17, pr_17, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_962963 : Nat.Prime 962963 :=
  lucas_cert 962963 2 3 [2, 7, 11, 13, 13, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_13, pr_13, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_981289 : Nat.Prime 981289 :=
  lucas_cert 981289 19 3 [2, 2, 2, 3, 3, 3, 7, 11, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_11, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_985981 : Nat.Prime 985981 :=
  lucas_cert 985981 2 3 [2, 2, 3, 5, 16433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_16433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1063963 : Nat.Prime 1063963 :=
  lucas_cert 1063963 5 3 [2, 3, 3, 3, 17, 19, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_17, pr_19, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1117889 : Nat.Prime 1117889 :=
  lucas_cert 1117889 3 3 [2, 2, 2, 2, 2, 2, 17467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_17467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1139771 : Nat.Prime 1139771 :=
  lucas_cert 1139771 6 3 [2, 5, 293, 389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_293, pr_389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1140137 : Nat.Prime 1140137 :=
  lucas_cert 1140137 3 3 [2, 2, 2, 53, 2689]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_53, pr_2689])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1150063 : Nat.Prime 1150063 :=
  lucas_cert 1150063 3 3 [2, 3, 191677]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_191677])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1200233 : Nat.Prime 1200233 :=
  lucas_cert 1200233 5 3 [2, 2, 2, 11, 23, 593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_23, pr_593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1201307 : Nat.Prime 1201307 :=
  lucas_cert 1201307 2 3 [2, 197, 3049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_197, pr_3049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1208023 : Nat.Prime 1208023 :=
  lucas_cert 1208023 6 3 [2, 3, 201337]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_201337])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1410803 : Nat.Prime 1410803 :=
  lucas_cert 1410803 2 3 [2, 157, 4493]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_157, pr_4493])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1426699 : Nat.Prime 1426699 :=
  lucas_cert 1426699 2 3 [2, 3, 3, 7, 13, 13, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_13, pr_13, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1527689 : Nat.Prime 1527689 :=
  lucas_cert 1527689 3 3 [2, 2, 2, 17, 47, 239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_47, pr_239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1951249 : Nat.Prime 1951249 :=
  lucas_cert 1951249 17 3 [2, 2, 2, 2, 3, 13, 53, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_13, pr_53, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1960397 : Nat.Prime 1960397 :=
  lucas_cert 1960397 2 3 [2, 2, 257, 1907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_257, pr_1907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2013287 : Nat.Prime 2013287 :=
  lucas_cert 2013287 10 3 [2, 11, 91513]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_91513])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2135929 : Nat.Prime 2135929 :=
  lucas_cert 2135929 7 3 [2, 2, 2, 3, 88997]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_88997])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2185873 : Nat.Prime 2185873 :=
  lucas_cert 2185873 10 3 [2, 2, 2, 2, 3, 13, 31, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_13, pr_31, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2197157 : Nat.Prime 2197157 :=
  lucas_cert 2197157 2 3 [2, 2, 13, 29, 31, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_29, pr_31, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2204269 : Nat.Prime 2204269 :=
  lucas_cert 2204269 10 3 [2, 2, 3, 11, 16699]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_16699])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2240663 : Nat.Prime 2240663 :=
  lucas_cert 2240663 5 3 [2, 73, 103, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_73, pr_103, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2494103 : Nat.Prime 2494103 :=
  lucas_cert 2494103 5 3 [2, 13, 13, 47, 157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_13, pr_47, pr_157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2769467 : Nat.Prime 2769467 :=
  lucas_cert 2769467 5 3 [2, 7, 337, 587]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_337, pr_587])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2879801 : Nat.Prime 2879801 :=
  lucas_cert 2879801 3 3 [2, 2, 2, 5, 5, 7, 11, 11, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_7, pr_11, pr_11, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2915093 : Nat.Prime 2915093 :=
  lucas_cert 2915093 2 3 [2, 2, 17, 163, 263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_163, pr_263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2926783 : Nat.Prime 2926783 :=
  lucas_cert 2926783 5 3 [2, 3, 3, 277, 587]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_277, pr_587])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3466471 : Nat.Prime 3466471 :=
  lucas_cert 3466471 3 3 [2, 3, 5, 7, 17, 971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_17, pr_971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3543791 : Nat.Prime 3543791 :=
  lucas_cert 3543791 11 3 [2, 5, 389, 911]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_389, pr_911])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3638237 : Nat.Prime 3638237 :=
  lucas_cert 3638237 2 3 [2, 2, 7, 129937]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_129937])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3818209 : Nat.Prime 3818209 :=
  lucas_cert 3818209 7 3 [2, 2, 2, 2, 2, 3, 31, 1283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_31, pr_1283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4084909 : Nat.Prime 4084909 :=
  lucas_cert 4084909 2 3 [2, 2, 3, 340409]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_340409])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4254983 : Nat.Prime 4254983 :=
  lucas_cert 4254983 5 3 [2, 569, 3739]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_569, pr_3739])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4351979 : Nat.Prime 4351979 :=
  lucas_cert 4351979 2 3 [2, 241, 9029]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_241, pr_9029])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4448009 : Nat.Prime 4448009 :=
  lucas_cert 4448009 3 3 [2, 2, 2, 41, 71, 191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_41, pr_71, pr_191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4481327 : Nat.Prime 4481327 :=
  lucas_cert 4481327 5 3 [2, 2240663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_2240663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4644061 : Nat.Prime 4644061 :=
  lucas_cert 4644061 6 3 [2, 2, 3, 5, 17, 29, 157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_17, pr_29, pr_157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5042797 : Nat.Prime 5042797 :=
  lucas_cert 5042797 2 3 [2, 2, 3, 11, 11, 23, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_11, pr_23, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5165729 : Nat.Prime 5165729 :=
  lucas_cert 5165729 3 3 [2, 2, 2, 2, 2, 109, 1481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_109, pr_1481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5277929 : Nat.Prime 5277929 :=
  lucas_cert 5277929 3 3 [2, 2, 2, 659741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_659741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5408999 : Nat.Prime 5408999 :=
  lucas_cert 5408999 7 3 [2, 7, 149, 2593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_149, pr_2593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5457821 : Nat.Prime 5457821 :=
  lucas_cert 5457821 2 3 [2, 2, 5, 67, 4073]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_67, pr_4073])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5731861 : Nat.Prime 5731861 :=
  lucas_cert 5731861 13 3 [2, 2, 3, 5, 95531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_95531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5910533 : Nat.Prime 5910533 :=
  lucas_cert 5910533 2 3 [2, 2, 47, 149, 211]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_47, pr_149, pr_211])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5913067 : Nat.Prime 5913067 :=
  lucas_cert 5913067 2 3 [2, 3, 19, 51869]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_51869])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5932127 : Nat.Prime 5932127 :=
  lucas_cert 5932127 5 3 [2, 41, 73, 991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_73, pr_991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6657451 : Nat.Prime 6657451 :=
  lucas_cert 6657451 2 3 [2, 3, 5, 5, 44383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_44383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6677401 : Nat.Prime 6677401 :=
  lucas_cert 6677401 7 3 [2, 2, 2, 3, 5, 5, 31, 359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_31, pr_359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8101831 : Nat.Prime 8101831 :=
  lucas_cert 8101831 3 3 [2, 3, 5, 11, 24551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_11, pr_24551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8436751 : Nat.Prime 8436751 :=
  lucas_cert 8436751 6 3 [2, 3, 5, 5, 5, 7, 1607]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_5, pr_7, pr_1607])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8573519 : Nat.Prime 8573519 :=
  lucas_cert 8573519 11 3 [2, 829, 5171]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_829, pr_5171])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8817077 : Nat.Prime 8817077 :=
  lucas_cert 8817077 2 3 [2, 2, 2204269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2204269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9074207 : Nat.Prime 9074207 :=
  lucas_cert 9074207 5 3 [2, 919, 4937]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_919, pr_4937])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10278017 : Nat.Prime 10278017 :=
  lucas_cert 10278017 3 3 [2, 2, 2, 2, 2, 2, 2, 7, 11471]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_11471])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10708829 : Nat.Prime 10708829 :=
  lucas_cert 10708829 2 3 [2, 2, 13, 101, 2039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_101, pr_2039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10915643 : Nat.Prime 10915643 :=
  lucas_cert 10915643 2 3 [2, 5457821]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_5457821])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11762383 : Nat.Prime 11762383 :=
  lucas_cert 11762383 3 3 [2, 3, 1960397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1960397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12662731 : Nat.Prime 12662731 :=
  lucas_cert 12662731 7 3 [2, 3, 3, 3, 3, 3, 3, 3, 3, 5, 193]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_3, pr_3, pr_3, pr_5, pr_193])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13425809 : Nat.Prime 13425809 :=
  lucas_cert 13425809 3 3 [2, 2, 2, 2, 11, 76283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_76283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15854617 : Nat.Prime 15854617 :=
  lucas_cert 15854617 5 3 [2, 2, 2, 3, 3, 3, 3, 43, 569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_43, pr_569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16025741 : Nat.Prime 16025741 :=
  lucas_cert 16025741 2 3 [2, 2, 5, 19, 181, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_19, pr_181, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17114519 : Nat.Prime 17114519 :=
  lucas_cert 17114519 7 4 [2, 1621, 5279]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_1621, pr_5279])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17967359 : Nat.Prime 17967359 :=
  lucas_cert 17967359 7 4 [2, 467, 19237]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_467, pr_19237])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19507231 : Nat.Prime 19507231 :=
  lucas_cert 19507231 3 4 [2, 3, 3, 3, 3, 5, 24083]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_24083])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19987637 : Nat.Prime 19987637 :=
  lucas_cert 19987637 2 4 [2, 2, 71, 70379]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_71, pr_70379])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21417659 : Nat.Prime 21417659 :=
  lucas_cert 21417659 2 4 [2, 10708829]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_10708829])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22432171 : Nat.Prime 22432171 :=
  lucas_cert 22432171 2 4 [2, 3, 5, 73, 10243]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_73, pr_10243])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22646051 : Nat.Prime 22646051 :=
  lucas_cert 22646051 2 4 [2, 5, 5, 7, 89, 727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_89, pr_727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22947227 : Nat.Prime 22947227 :=
  lucas_cert 22947227 2 4 [2, 89, 137, 941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_89, pr_137, pr_941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26207849 : Nat.Prime 26207849 :=
  lucas_cert 26207849 3 4 [2, 2, 2, 97, 33773]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_97, pr_33773])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27298571 : Nat.Prime 27298571 :=
  lucas_cert 27298571 6 4 [2, 5, 13, 13, 29, 557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_13, pr_29, pr_557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27588007 : Nat.Prime 27588007 :=
  lucas_cert 27588007 3 4 [2, 3, 3, 3, 510889]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_510889])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27601513 : Nat.Prime 27601513 :=
  lucas_cert 27601513 5 4 [2, 2, 2, 3, 1150063]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_1150063])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27874051 : Nat.Prime 27874051 :=
  lucas_cert 27874051 2 4 [2, 3, 5, 5, 17, 17, 643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_17, pr_17, pr_643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28191773 : Nat.Prime 28191773 :=
  lucas_cert 28191773 2 4 [2, 2, 7, 31, 32479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_31, pr_32479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28928479 : Nat.Prime 28928479 :=
  lucas_cert 28928479 3 4 [2, 3, 191, 25243]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_191, pr_25243])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29034851 : Nat.Prime 29034851 :=
  lucas_cert 29034851 2 4 [2, 5, 5, 13, 19, 2351]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_13, pr_19, pr_2351])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29044753 : Nat.Prime 29044753 :=
  lucas_cert 29044753 10 4 [2, 2, 2, 2, 3, 11, 55009]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_55009])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29083669 : Nat.Prime 29083669 :=
  lucas_cert 29083669 2 4 [2, 2, 3, 17, 142567]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_17, pr_142567])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29411381 : Nat.Prime 29411381 :=
  lucas_cert 29411381 2 4 [2, 2, 5, 367, 4007]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_367, pr_4007])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34058819 : Nat.Prime 34058819 :=
  lucas_cert 34058819 2 4 [2, 29, 29, 20249]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_29, pr_20249])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35709931 : Nat.Prime 35709931 :=
  lucas_cert 35709931 3 4 [2, 3, 3, 3, 5, 19, 6961]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_19, pr_6961])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36680879 : Nat.Prime 36680879 :=
  lucas_cert 36680879 7 4 [2, 13, 1410803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_1410803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40560349 : Nat.Prime 40560349 :=
  lucas_cert 40560349 6 4 [2, 2, 3, 401, 8429]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_401, pr_8429])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41925011 : Nat.Prime 41925011 :=
  lucas_cert 41925011 6 4 [2, 5, 29, 144569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_29, pr_144569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45292103 : Nat.Prime 45292103 :=
  lucas_cert 45292103 5 4 [2, 22646051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_22646051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48047921 : Nat.Prime 48047921 :=
  lucas_cert 48047921 3 4 [2, 2, 2, 2, 5, 23, 26113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_23, pr_26113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55470673 : Nat.Prime 55470673 :=
  lucas_cert 55470673 5 4 [2, 2, 2, 2, 3, 3, 569, 677]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_569, pr_677])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58822763 : Nat.Prime 58822763 :=
  lucas_cert 58822763 2 4 [2, 29411381]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_29411381])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62194681 : Nat.Prime 62194681 :=
  lucas_cert 62194681 7 4 [2, 2, 2, 3, 3, 5, 31, 5573]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_31, pr_5573])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62658053 : Nat.Prime 62658053 :=
  lucas_cert 62658053 2 4 [2, 2, 43, 364291]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_43, pr_364291])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65291099 : Nat.Prime 65291099 :=
  lucas_cert 65291099 2 4 [2, 67, 487247]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_67, pr_487247])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_73361759 : Nat.Prime 73361759 :=
  lucas_cert 73361759 7 4 [2, 36680879]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_36680879])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_75725987 : Nat.Prime 75725987 :=
  lucas_cert 75725987 2 4 [2, 7, 5408999]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_5408999])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_89972191 : Nat.Prime 89972191 :=
  lucas_cert 89972191 6 4 [2, 3, 3, 5, 7, 11, 12983]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_11, pr_12983])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_99707393 : Nat.Prime 99707393 :=
  lucas_cert 99707393 3 4 [2, 2, 2, 2, 2, 2, 2, 2, 2, 23, 8467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_23, pr_8467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_132410533 : Nat.Prime 132410533 :=
  lucas_cert 132410533 2 4 [2, 2, 3, 251, 43961]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_251, pr_43961])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_140355359 : Nat.Prime 140355359 :=
  lucas_cert 140355359 7 4 [2, 11, 13, 359, 1367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_13, pr_359, pr_1367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_150867209 : Nat.Prime 150867209 :=
  lucas_cert 150867209 3 4 [2, 2, 2, 41, 459961]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_41, pr_459961])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_167244307 : Nat.Prime 167244307 :=
  lucas_cert 167244307 2 4 [2, 3, 27874051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_27874051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_173989163 : Nat.Prime 173989163 :=
  lucas_cert 173989163 2 4 [2, 229, 379889]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_229, pr_379889])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_186316777 : Nat.Prime 186316777 :=
  lucas_cert 186316777 5 4 [2, 2, 2, 3, 3, 257, 10069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_257, pr_10069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_192575107 : Nat.Prime 192575107 :=
  lucas_cert 192575107 2 4 [2, 3, 3, 83, 83, 1553]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_83, pr_83, pr_1553])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_207659117 : Nat.Prime 207659117 :=
  lucas_cert 207659117 2 4 [2, 2, 7, 409, 18133]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_409, pr_18133])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_223439473 : Nat.Prime 223439473 :=
  lucas_cert 223439473 15 4 [2, 2, 2, 2, 3, 3, 3, 3, 3, 101, 569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_101, pr_569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_226195469 : Nat.Prime 226195469 :=
  lucas_cert 226195469 2 4 [2, 2, 31, 233, 7829]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_31, pr_233, pr_7829])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_226263131 : Nat.Prime 226263131 :=
  lucas_cert 226263131 2 4 [2, 5, 3547, 6379]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_3547, pr_6379])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_245954909 : Nat.Prime 245954909 :=
  lucas_cert 245954909 2 4 [2, 2, 107, 509, 1129]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_107, pr_509, pr_1129])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_248377991 : Nat.Prime 248377991 :=
  lucas_cert 248377991 7 4 [2, 5, 7, 17, 208721]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_17, pr_208721])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_251787511 : Nat.Prime 251787511 :=
  lucas_cert 251787511 23 4 [2, 3, 3, 5, 13, 17, 12659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_13, pr_17, pr_12659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_259448381 : Nat.Prime 259448381 :=
  lucas_cert 259448381 2 4 [2, 2, 5, 1237, 10487]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_1237, pr_10487])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_278744927 : Nat.Prime 278744927 :=
  lucas_cert 278744927 5 4 [2, 29, 211, 22777]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_211, pr_22777])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_297101213 : Nat.Prime 297101213 :=
  lucas_cert 297101213 2 4 [2, 2, 23, 23, 140407]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_23, pr_140407])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_332781217 : Nat.Prime 332781217 :=
  lucas_cert 332781217 5 4 [2, 2, 2, 2, 2, 3, 3466471]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3466471])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_342969043 : Nat.Prime 342969043 :=
  lucas_cert 342969043 2 4 [2, 3, 13, 53, 82963]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_53, pr_82963])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_366994123 : Nat.Prime 366994123 :=
  lucas_cert 366994123 3 4 [2, 3, 11, 599, 9283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_599, pr_9283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_560356283 : Nat.Prime 560356283 :=
  lucas_cert 560356283 2 4 [2, 71, 89, 101, 439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_71, pr_89, pr_101, pr_439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_560542889 : Nat.Prime 560542889 :=
  lucas_cert 560542889 3 4 [2, 2, 2, 3491, 20071]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3491, pr_20071])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_572240831 : Nat.Prime 572240831 :=
  lucas_cert 572240831 13 4 [2, 5, 7, 71, 97, 1187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_71, pr_97, pr_1187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_672680231 : Nat.Prime 672680231 :=
  lucas_cert 672680231 11 4 [2, 5, 29, 269, 8623]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_29, pr_269, pr_8623])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_698008057 : Nat.Prime 698008057 :=
  lucas_cert 698008057 5 4 [2, 2, 2, 3, 29083669]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_29083669])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1049169431 : Nat.Prime 1049169431 :=
  lucas_cert 1049169431 7 4 [2, 5, 307, 341749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_307, pr_341749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1077320093 : Nat.Prime 1077320093 :=
  lucas_cert 1077320093 2 4 [2, 2, 23, 179, 65419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_179, pr_65419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1298296091 : Nat.Prime 1298296091 :=
  lucas_cert 1298296091 6 4 [2, 5, 7, 13, 1426699]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_13, pr_1426699])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1345360463 : Nat.Prime 1345360463 :=
  lucas_cert 1345360463 5 4 [2, 672680231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_672680231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1412480933 : Nat.Prime 1412480933 :=
  lucas_cert 1412480933 2 4 [2, 2, 593, 595481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_593, pr_595481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1492032331 : Nat.Prime 1492032331 :=
  lucas_cert 1492032331 2 4 [2, 3, 3, 5, 109, 152093]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_109, pr_152093])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1542746351 : Nat.Prime 1542746351 :=
  lucas_cert 1542746351 19 4 [2, 5, 5, 29, 1063963]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_29, pr_1063963])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1587214807 : Nat.Prime 1587214807 :=
  lucas_cert 1587214807 3 4 [2, 3, 7577, 34913]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7577, pr_34913])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1632177353 : Nat.Prime 1632177353 :=
  lucas_cert 1632177353 3 4 [2, 2, 2, 13, 67, 234239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_67, pr_234239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1661272937 : Nat.Prime 1661272937 :=
  lucas_cert 1661272937 3 4 [2, 2, 2, 207659117]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_207659117])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1814294497 : Nat.Prime 1814294497 :=
  lucas_cert 1814294497 10 4 [2, 2, 2, 2, 2, 3, 7, 19, 142097]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_19, pr_142097])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2033792557 : Nat.Prime 2033792557 :=
  lucas_cert 2033792557 2 4 [2, 2, 3, 73, 353, 6577]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_73, pr_353, pr_6577])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2318527093 : Nat.Prime 2318527093 :=
  lucas_cert 2318527093 5 4 [2, 2, 3, 7, 27601513]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_27601513])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2573544511 : Nat.Prime 2573544511 :=
  lucas_cert 2573544511 13 4 [2, 3, 3, 5, 127, 225157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_127, pr_225157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2716893761 : Nat.Prime 2716893761 :=
  lucas_cert 2716893761 6 4 [2, 2, 2, 2, 2, 2, 5, 7, 17, 71347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_7, pr_17, pr_71347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2796392419 : Nat.Prime 2796392419 :=
  lucas_cert 2796392419 3 4 [2, 3, 191, 577, 4229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_191, pr_577, pr_4229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2855781613 : Nat.Prime 2855781613 :=
  lucas_cert 2855781613 2 4 [2, 2, 3, 3, 29, 61, 44843]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_29, pr_61, pr_44843])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2867546267 : Nat.Prime 2867546267 :=
  lucas_cert 2867546267 2 4 [2, 13, 67, 67, 79, 311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_67, pr_67, pr_79, pr_311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2881065277 : Nat.Prime 2881065277 :=
  lucas_cert 2881065277 2 4 [2, 2, 3, 3, 17, 17, 276919]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_17, pr_17, pr_276919])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3081193879 : Nat.Prime 3081193879 :=
  lucas_cert 3081193879 6 4 [2, 3, 7, 73361759]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_73361759])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3392009641 : Nat.Prime 3392009641 :=
  lucas_cert 3392009641 7 4 [2, 2, 2, 3, 3, 5, 23, 151, 2713]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_23, pr_151, pr_2713])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4000352311 : Nat.Prime 4000352311 :=
  lucas_cert 4000352311 3 4 [2, 3, 3, 5, 37, 1201307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_37, pr_1201307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4476516929 : Nat.Prime 4476516929 :=
  lucas_cert 4476516929 3 5 [2, 2, 2, 2, 2, 2, 13, 37, 145417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_37, pr_145417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5076092107 : Nat.Prime 5076092107 :=
  lucas_cert 5076092107 2 5 [2, 3, 3, 1699, 165983]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1699, pr_165983])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5945551207 : Nat.Prime 5945551207 :=
  lucas_cert 5945551207 3 5 [2, 3, 7, 6329, 22367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_6329, pr_22367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6351633037 : Nat.Prime 6351633037 :=
  lucas_cert 6351633037 2 5 [2, 2, 3, 3, 3, 7, 7, 1200233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_7, pr_1200233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6729651301 : Nat.Prime 6729651301 :=
  lucas_cert 6729651301 2 5 [2, 2, 3, 5, 5, 22432171]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_22432171])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7713345097 : Nat.Prime 7713345097 :=
  lucas_cert 7713345097 7 5 [2, 2, 2, 3, 3, 3, 35709931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_35709931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8135170229 : Nat.Prime 8135170229 :=
  lucas_cert 8135170229 2 5 [2, 2, 2033792557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2033792557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8407864303 : Nat.Prime 8407864303 :=
  lucas_cert 8407864303 6 5 [2, 3, 22861, 61297]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_22861, pr_61297])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8517154153 : Nat.Prime 8517154153 :=
  lucas_cert 8517154153 5 5 [2, 2, 2, 3, 13, 27298571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_13, pr_27298571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8677025257 : Nat.Prime 8677025257 :=
  lucas_cert 8677025257 10 5 [2, 2, 2, 3, 839, 430921]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_839, pr_430921])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9140997391 : Nat.Prime 9140997391 :=
  lucas_cert 9140997391 3 5 [2, 3, 5, 7, 2087, 20857]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_2087, pr_20857])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9213646657 : Nat.Prime 9213646657 :=
  lucas_cert 9213646657 10 5 [2, 2, 2, 2, 2, 2, 3, 97, 494719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_97, pr_494719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15195108739 : Nat.Prime 15195108739 :=
  lucas_cert 15195108739 2 5 [2, 3, 31, 163, 501191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_163, pr_501191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16146822823 : Nat.Prime 16146822823 :=
  lucas_cert 16146822823 5 5 [2, 3, 13, 83, 2494103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_83, pr_2494103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16712642699 : Nat.Prime 16712642699 :=
  lucas_cert 16712642699 2 5 [2, 9613, 869273]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_9613, pr_869273])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18326341723 : Nat.Prime 18326341723 :=
  lucas_cert 18326341723 7 5 [2, 3, 13, 29, 8101831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_29, pr_8101831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20066314141 : Nat.Prime 20066314141 :=
  lucas_cert 20066314141 18 5 [2, 2, 3, 3, 3, 5, 17, 2185873]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_17, pr_2185873])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34109730251 : Nat.Prime 34109730251 :=
  lucas_cert 34109730251 2 5 [2, 5, 5, 5, 23, 5932127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_23, pr_5932127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35812135433 : Nat.Prime 35812135433 :=
  lucas_cert 35812135433 3 5 [2, 2, 2, 4476516929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_4476516929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36536088661 : Nat.Prime 36536088661 :=
  lucas_cert 36536088661 2 5 [2, 2, 3, 5, 59, 59, 174931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_59, pr_59, pr_174931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42191209451 : Nat.Prime 42191209451 :=
  lucas_cert 42191209451 2 5 [2, 5, 5, 13, 17, 3818209]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_13, pr_17, pr_3818209])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_46280070583 : Nat.Prime 46280070583 :=
  lucas_cert 46280070583 6 5 [2, 3, 7713345097]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7713345097])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55065828773 : Nat.Prime 55065828773 :=
  lucas_cert 55065828773 2 5 [2, 2, 137, 251, 400339]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_137, pr_251, pr_400339])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55138831819 : Nat.Prime 55138831819 :=
  lucas_cert 55138831819 3 5 [2, 3, 7, 7, 6791, 27617]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_6791, pr_27617])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_73205584889 : Nat.Prime 73205584889 :=
  lucas_cert 73205584889 3 5 [2, 2, 2, 571, 16025741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_571, pr_16025741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_83143352239 : Nat.Prime 83143352239 :=
  lucas_cert 83143352239 3 5 [2, 3, 647, 21417659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_647, pr_21417659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_103305192437 : Nat.Prime 103305192437 :=
  lucas_cert 103305192437 2 5 [2, 2, 37, 698008057]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_37, pr_698008057])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_108088869463 : Nat.Prime 108088869463 :=
  lucas_cert 108088869463 3 5 [2, 3, 7, 2573544511]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_2573544511])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_118549806797 : Nat.Prime 118549806797 :=
  lucas_cert 118549806797 2 5 [2, 2, 31, 331, 379, 7621]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_31, pr_331, pr_379, pr_7621])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_130012170749 : Nat.Prime 130012170749 :=
  lucas_cert 130012170749 2 5 [2, 2, 23, 823, 1093, 1571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_823, pr_1093, pr_1571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_135742331719 : Nat.Prime 135742331719 :=
  lucas_cert 135742331719 3 5 [2, 3, 3, 7, 1077320093]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_1077320093])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_161372457241 : Nat.Prime 161372457241 :=
  lucas_cert 161372457241 13 5 [2, 2, 2, 3, 5, 19013, 70729]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_19013, pr_70729])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_214172165927 : Nat.Prime 214172165927 :=
  lucas_cert 214172165927 5 5 [2, 31, 113, 419, 72959]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_31, pr_113, pr_419, pr_72959])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_255427256389 : Nat.Prime 255427256389 :=
  lucas_cert 255427256389 2 5 [2, 2, 3, 53, 59, 827, 8231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_53, pr_59, pr_827, pr_8231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_270606247601 : Nat.Prime 270606247601 :=
  lucas_cert 270606247601 3 5 [2, 2, 2, 2, 5, 5, 13, 13, 13, 71, 4337]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_13, pr_13, pr_13, pr_71, pr_4337])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_308203986653 : Nat.Prime 308203986653 :=
  lucas_cert 308203986653 2 5 [2, 2, 83, 139, 163, 40973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_83, pr_139, pr_163, pr_40973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_388959933907 : Nat.Prime 388959933907 :=
  lucas_cert 388959933907 2 5 [2, 3, 3, 3, 29, 248377991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_29, pr_248377991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_669366523739 : Nat.Prime 669366523739 :=
  lucas_cert 669366523739 2 5 [2, 11, 109, 14533, 19207]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_109, pr_14533, pr_19207])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_680948234243 : Nat.Prime 680948234243 :=
  lucas_cert 680948234243 2 5 [2, 116797, 2915093]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_116797, pr_2915093])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_931303175273 : Nat.Prime 931303175273 :=
  lucas_cert 931303175273 3 5 [2, 2, 2, 31, 41, 47, 53, 83, 443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_31, pr_41, pr_47, pr_53, pr_83, pr_443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_942713945321 : Nat.Prime 942713945321 :=
  lucas_cert 942713945321 6 5 [2, 2, 2, 5, 7, 23, 313, 467681]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_7, pr_23, pr_313, pr_467681])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1450934962927 : Nat.Prime 1450934962927 :=
  lucas_cert 1450934962927 5 6 [2, 3, 47, 5743, 895901]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_47, pr_5743, pr_895901])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1540192741019 : Nat.Prime 1540192741019 :=
  lucas_cert 1540192741019 2 6 [2, 382507, 2013287]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_382507, pr_2013287])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1555839735629 : Nat.Prime 1555839735629 :=
  lucas_cert 1555839735629 2 6 [2, 2, 388959933907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_388959933907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1729421911409 : Nat.Prime 1729421911409 :=
  lucas_cert 1729421911409 3 6 [2, 2, 2, 2, 108088869463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_108088869463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2428504579021 : Nat.Prime 2428504579021 :=
  lucas_cert 2428504579021 2 6 [2, 2, 3, 5, 13, 13, 7451, 32143]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_13, pr_13, pr_7451, pr_32143])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2554272563891 : Nat.Prime 2554272563891 :=
  lucas_cert 2554272563891 2 6 [2, 5, 255427256389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_255427256389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3184104864107 : Nat.Prime 3184104864107 :=
  lucas_cert 3184104864107 2 6 [2, 6323, 251787511]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_6323, pr_251787511])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6323090348849 : Nat.Prime 6323090348849 :=
  lucas_cert 6323090348849 3 6 [2, 2, 2, 2, 7, 13, 13, 293, 1140137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_13, pr_13, pr_293, pr_1140137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7760188008317 : Nat.Prime 7760188008317 :=
  lucas_cert 7760188008317 2 6 [2, 2, 17, 166841, 684007]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_166841, pr_684007])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9317339180861 : Nat.Prime 9317339180861 :=
  lucas_cert 9317339180861 2 6 [2, 2, 5, 61, 1447, 5277929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_61, pr_1447, pr_5277929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9640632099001 : Nat.Prime 9640632099001 :=
  lucas_cert 9640632099001 17 6 [2, 2, 2, 3, 5, 5, 5, 7, 571, 803989]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_7, pr_571, pr_803989])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14005095968029 : Nat.Prime 14005095968029 :=
  lucas_cert 14005095968029 2 6 [2, 2, 3, 11, 37, 2867546267]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_37, pr_2867546267])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19471987521893 : Nat.Prime 19471987521893 :=
  lucas_cert 19471987521893 2 6 [2, 2, 167, 13267, 2197157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_167, pr_13267, pr_2197157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28132589910781 : Nat.Prime 28132589910781 :=
  lucas_cert 28132589910781 6 6 [2, 2, 3, 3, 5, 367, 1091, 390343]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_367, pr_1091, pr_390343])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34598597569057 : Nat.Prime 34598597569057 :=
  lucas_cert 34598597569057 5 6 [2, 2, 2, 2, 2, 3, 3, 19, 19, 332781217]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_19, pr_19, pr_332781217])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38245582289459 : Nat.Prime 38245582289459 :=
  lucas_cert 38245582289459 2 6 [2, 17, 4973, 226195469]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_4973, pr_226195469])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39483330766889 : Nat.Prime 39483330766889 :=
  lucas_cert 39483330766889 3 6 [2, 2, 2, 587, 8407864303]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_587, pr_8407864303])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41361779795783 : Nat.Prime 41361779795783 :=
  lucas_cert 41361779795783 5 6 [2, 79, 1009, 259448381]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_79, pr_1009, pr_259448381])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43231929175861 : Nat.Prime 43231929175861 :=
  lucas_cert 43231929175861 2 6 [2, 2, 3, 5, 337339, 2135929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_337339, pr_2135929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43899689982193 : Nat.Prime 43899689982193 :=
  lucas_cert 43899689982193 7 6 [2, 2, 2, 2, 3, 11, 83143352239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_83143352239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45760225423643 : Nat.Prime 45760225423643 :=
  lucas_cert 45760225423643 2 6 [2, 193, 118549806797]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_193, pr_118549806797])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50060329258943 : Nat.Prime 50060329258943 :=
  lucas_cert 50060329258943 10 6 [2, 17, 41, 73, 2957, 166363]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_41, pr_73, pr_2957, pr_166363])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50949648595751 : Nat.Prime 50949648595751 :=
  lucas_cert 50949648595751 11 6 [2, 5, 5, 5, 89, 157, 751, 19421]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_89, pr_157, pr_751, pr_19421])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55447725581827 : Nat.Prime 55447725581827 :=
  lucas_cert 55447725581827 14 6 [2, 3, 17, 59, 9213646657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_59, pr_9213646657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62438341552073 : Nat.Prime 62438341552073 :=
  lucas_cert 62438341552073 3 6 [2, 2, 2, 23, 593, 572240831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_593, pr_572240831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62701651618189 : Nat.Prime 62701651618189 :=
  lucas_cert 62701651618189 7 6 [2, 2, 3, 11, 37, 47, 12347, 22123]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_37, pr_47, pr_12347, pr_22123])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_80452640163971 : Nat.Prime 80452640163971 :=
  lucas_cert 80452640163971 2 6 [2, 5, 439, 18326341723]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_439, pr_18326341723])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_85689962111749 : Nat.Prime 85689962111749 :=
  lucas_cert 85689962111749 6 6 [2, 2, 3, 42697, 167244307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_42697, pr_167244307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_112914032449633 : Nat.Prime 112914032449633 :=
  lucas_cert 112914032449633 5 6 [2, 2, 2, 2, 2, 3, 2099, 560356283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_2099, pr_560356283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_129420504975689 : Nat.Prime 129420504975689 :=
  lucas_cert 129420504975689 3 6 [2, 2, 2, 53, 309577, 985981]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_53, pr_309577, pr_985981])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_132305774316967 : Nat.Prime 132305774316967 :=
  lucas_cert 132305774316967 3 6 [2, 3, 3, 577, 709, 17967359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_577, pr_709, pr_17967359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_294574894955617 : Nat.Prime 294574894955617 :=
  lucas_cert 294574894955617 5 7 [2, 2, 2, 2, 2, 3, 11, 11, 277, 467, 196039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_11, pr_277, pr_467, pr_196039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_356424966994903 : Nat.Prime 356424966994903 :=
  lucas_cert 356424966994903 3 7 [2, 3, 13, 283, 16146822823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_283, pr_16146822823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_434570528465753 : Nat.Prime 434570528465753 :=
  lucas_cert 434570528465753 3 7 [2, 2, 2, 7, 7760188008317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_7760188008317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_464448223716353 : Nat.Prime 464448223716353 :=
  lucas_cert 464448223716353 3 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 53, 14867, 575623]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_53, pr_14867, pr_575623])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_471426538132603 : Nat.Prime 471426538132603 :=
  lucas_cert 471426538132603 2 7 [2, 3, 3, 13, 6781, 297101213]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_6781, pr_297101213])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_621644033292749 : Nat.Prime 621644033292749 :=
  lucas_cert 621644033292749 2 7 [2, 2, 17, 15413, 23671, 25057]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_15413, pr_23671, pr_25057])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_641263307187557 : Nat.Prime 641263307187557 :=
  lucas_cert 641263307187557 2 7 [2, 2, 286001, 560542889]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_286001, pr_560542889])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1303415642744069 : Nat.Prime 1303415642744069 :=
  lucas_cert 1303415642744069 2 7 [2, 2, 7, 263, 146519, 1208023]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_263, pr_146519, pr_1208023])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1469254575269953 : Nat.Prime 1469254575269953 :=
  lucas_cert 1469254575269953 5 7 [2, 2, 2, 2, 2, 2, 3, 3, 439, 659, 8817077]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_439, pr_659, pr_8817077])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1698706145947429 : Nat.Prime 1698706145947429 :=
  lucas_cert 1698706145947429 6 7 [2, 2, 3, 3, 17, 19, 23, 6351633037]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_17, pr_19, pr_23, pr_6351633037])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1716335428648271 : Nat.Prime 1716335428648271 :=
  lucas_cert 1716335428648271 7 7 [2, 5, 479, 84211, 4254983]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_479, pr_84211, pr_4254983])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1750105470571823 : Nat.Prime 1750105470571823 :=
  lucas_cert 1750105470571823 5 7 [2, 7, 13, 1139771, 8436751]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13, pr_1139771, pr_8436751])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2058017388830521 : Nat.Prime 2058017388830521 :=
  lucas_cert 2058017388830521 7 7 [2, 2, 2, 3, 5, 13, 569, 2318527093]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_13, pr_569, pr_2318527093])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2150193550183673 : Nat.Prime 2150193550183673 :=
  lucas_cert 2150193550183673 6 7 [2, 2, 2, 7, 17, 1423, 1587214807]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_17, pr_1423, pr_1587214807])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3500210941143647 : Nat.Prime 3500210941143647 :=
  lucas_cert 3500210941143647 5 7 [2, 1750105470571823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_1750105470571823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4169117500061191 : Nat.Prime 4169117500061191 :=
  lucas_cert 4169117500061191 3 7 [2, 3, 5, 23, 661, 9140997391]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_23, pr_661, pr_9140997391])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4494562609317793 : Nat.Prime 4494562609317793 :=
  lucas_cert 4494562609317793 7 7 [2, 2, 2, 2, 2, 3, 11, 11, 74903, 5165729]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_11, pr_74903, pr_5165729])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5214846341589037 : Nat.Prime 5214846341589037 :=
  lucas_cert 5214846341589037 2 7 [2, 2, 3, 434570528465753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_434570528465753])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5318173736071367 : Nat.Prime 5318173736071367 :=
  lucas_cert 5318173736071367 5 7 [2, 41, 1811, 35812135433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_1811, pr_35812135433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8045920714483367 : Nat.Prime 8045920714483367 :=
  lucas_cert 8045920714483367 5 7 [2, 11, 13, 28132589910781]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_13, pr_28132589910781])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11773170072416521 : Nat.Prime 11773170072416521 :=
  lucas_cert 11773170072416521 7 7 [2, 2, 2, 3, 3, 5, 12037, 2716893761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_12037, pr_2716893761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19636562388737689 : Nat.Prime 19636562388737689 :=
  lucas_cert 19636562388737689 11 7 [2, 2, 2, 3, 17, 17, 83, 34109730251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_17, pr_17, pr_83, pr_34109730251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23883781684792453 : Nat.Prime 23883781684792453 :=
  lucas_cert 23883781684792453 2 7 [2, 2, 3, 17, 281, 95737, 4351979]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_17, pr_281, pr_95737, pr_4351979])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26967375655906759 : Nat.Prime 26967375655906759 :=
  lucas_cert 26967375655906759 13 7 [2, 3, 4494562609317793]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_4494562609317793])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40673409904829753 : Nat.Prime 40673409904829753 :=
  lucas_cert 40673409904829753 3 7 [2, 2, 2, 3301, 1540192741019]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3301, pr_1540192741019])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86124003836379527 : Nat.Prime 86124003836379527 :=
  lucas_cert 86124003836379527 5 8 [2, 4493, 1117889, 8573519]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_4493, pr_1117889, pr_8573519])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_113609808217617821 : Nat.Prime 113609808217617821 :=
  lucas_cert 113609808217617821 10 8 [2, 2, 5, 41, 16267, 8517154153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_41, pr_16267, pr_8517154153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_127636169665712809 : Nat.Prime 127636169665712809 :=
  lucas_cert 127636169665712809 7 8 [2, 2, 2, 3, 5318173736071367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5318173736071367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_231013922115480703 : Nat.Prime 231013922115480703 :=
  lucas_cert 231013922115480703 3 8 [2, 3, 11, 3500210941143647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_3500210941143647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_248326138976828117 : Nat.Prime 248326138976828117 :=
  lucas_cert 248326138976828117 2 8 [2, 2, 43, 983, 359549, 4084909]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_43, pr_983, pr_359549, pr_4084909])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_283714273727942789 : Nat.Prime 283714273727942789 :=
  lucas_cert 283714273727942789 2 8 [2, 2, 199, 356424966994903]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_199, pr_356424966994903])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_373015553227984393 : Nat.Prime 373015553227984393 :=
  lucas_cert 373015553227984393 7 8 [2, 2, 2, 3, 11, 19, 43, 1729421911409]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_19, pr_43, pr_1729421911409])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_428274030477361883 : Nat.Prime 428274030477361883 :=
  lucas_cert 428274030477361883 2 8 [2, 11, 509, 38245582289459]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_509, pr_38245582289459])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_522114085011580241 : Nat.Prime 522114085011580241 :=
  lucas_cert 522114085011580241 7 8 [2, 2, 2, 2, 5, 29, 283, 563, 1412480933]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_29, pr_283, pr_563, pr_1412480933])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1223095488431428037 : Nat.Prime 1223095488431428037 :=
  lucas_cert 1223095488431428037 2 8 [2, 2, 19, 31, 37, 72859, 192575107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_31, pr_37, pr_72859, pr_192575107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2188065286894485407 : Nat.Prime 2188065286894485407 :=
  lucas_cert 2188065286894485407 5 8 [2, 467, 585619, 4000352311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_467, pr_585619, pr_4000352311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2411507291670349307 : Nat.Prime 2411507291670349307 :=
  lucas_cert 2411507291670349307 7 8 [2, 7, 47, 1151, 3184104864107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_47, pr_1151, pr_3184104864107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4124900469163798619 : Nat.Prime 4124900469163798619 :=
  lucas_cert 4124900469163798619 2 8 [2, 7, 191, 34058819, 45292103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_191, pr_34058819, pr_45292103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6910989568899332641 : Nat.Prime 6910989568899332641 :=
  lucas_cert 6910989568899332641 22 8 [2, 2, 2, 2, 2, 3, 5, 31, 464448223716353]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_31, pr_464448223716353])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13119770765051463547 : Nat.Prime 13119770765051463547 :=
  lucas_cert 13119770765051463547 11 8 [2, 3, 3, 3, 3, 3, 3, 11, 73, 587, 5387, 3543791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_3, pr_11, pr_73, pr_587, pr_5387, pr_3543791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19564699409833266851 : Nat.Prime 19564699409833266851 :=
  lucas_cert 19564699409833266851 7 9 [2, 5, 5, 7, 7, 251, 577, 55138831819]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_7, pr_251, pr_577, pr_55138831819])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28950693691907077261 : Nat.Prime 28950693691907077261 :=
  lucas_cert 28950693691907077261 7 9 [2, 2, 3, 5, 11161, 43231929175861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_11161, pr_43231929175861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39385175164100737327 : Nat.Prime 39385175164100737327 :=
  lucas_cert 39385175164100737327 3 9 [2, 3, 3, 2188065286894485407]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_2188065286894485407])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42570681339436400177 : Nat.Prime 42570681339436400177 :=
  lucas_cert 42570681339436400177 3 9 [2, 2, 2, 2, 13, 48533, 713177, 5913067]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_13, pr_48533, pr_713177, pr_5913067])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48308086576864429121 : Nat.Prime 48308086576864429121 :=
  lucas_cert 48308086576864429121 3 9 [2, 2, 2, 2, 2, 2, 5, 13, 13, 23, 1063, 36536088661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_13, pr_13, pr_23, pr_1063, pr_36536088661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70552429994718450409 : Nat.Prime 70552429994718450409 :=
  lucas_cert 70552429994718450409 13 9 [2, 2, 2, 3, 7, 9074207, 46280070583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_9074207, pr_46280070583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_73208283304744901303 : Nat.Prime 73208283304744901303 :=
  lucas_cert 73208283304744901303 7 9 [2, 11, 11, 101, 587, 1979, 16937, 152231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_11, pr_101, pr_587, pr_1979, pr_16937, pr_152231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_189418273849988523401 : Nat.Prime 189418273849988523401 :=
  lucas_cert 189418273849988523401 3 9 [2, 2, 2, 5, 5, 18919, 50060329258943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_18919, pr_50060329258943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_314773100205834730721 : Nat.Prime 314773100205834730721 :=
  lucas_cert 314773100205834730721 3 9 [2, 2, 2, 2, 2, 5, 13, 103, 1469254575269953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_13, pr_103, pr_1469254575269953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1637360170648750817449 : Nat.Prime 1637360170648750817449 :=
  lucas_cert 1637360170648750817449 13 9 [2, 2, 2, 3, 43, 89, 523, 619, 55065828773]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_43, pr_89, pr_523, pr_619, pr_55065828773])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1765512854178635445691 : Nat.Prime 1765512854178635445691 :=
  lucas_cert 1765512854178635445691 2 9 [2, 3, 5, 40560349, 1450934962927]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_40560349, pr_1450934962927])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2156799839812747039049 : Nat.Prime 2156799839812747039049 :=
  lucas_cert 2156799839812747039049 3 9 [2, 2, 2, 29, 281, 293, 112914032449633]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_29, pr_281, pr_293, pr_112914032449633])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3061144307110551703729 : Nat.Prime 3061144307110551703729 :=
  lucas_cert 3061144307110551703729 11 9 [2, 2, 2, 2, 3, 173, 593, 621644033292749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_173, pr_593, pr_621644033292749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3307127454950604036727 : Nat.Prime 3307127454950604036727 :=
  lucas_cert 3307127454950604036727 3 9 [2, 3, 13, 541, 485657, 161372457241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_541, pr_485657, pr_161372457241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8877420434563566622697 : Nat.Prime 8877420434563566622697 :=
  lucas_cert 8877420434563566622697 3 10 [2, 2, 2, 113, 114601, 85689962111749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_113, pr_114601, pr_85689962111749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16659379034607403556537 : Nat.Prime 16659379034607403556537 :=
  lucas_cert 16659379034607403556537 3 10 [2, 2, 2, 599, 2441, 4621, 308203986653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_599, pr_2441, pr_4621, pr_308203986653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58641672335893755818197 : Nat.Prime 58641672335893755818197 :=
  lucas_cert 58641672335893755818197 7 10 [2, 2, 3, 38287, 127636169665712809]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_38287, pr_127636169665712809])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_74906924194076922022321 : Nat.Prime 74906924194076922022321 :=
  lucas_cert 74906924194076922022321 19 10 [2, 2, 2, 2, 3, 3, 5, 7, 7, 109, 563, 34598597569057]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_7, pr_7, pr_109, pr_563, pr_34598597569057])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_124049262759202710666851 : Nat.Prime 124049262759202710666851 :=
  lucas_cert 124049262759202710666851 2 10 [2, 5, 5, 770309, 22947227, 140355359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_770309, pr_22947227, pr_140355359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_377106769303785071607883 : Nat.Prime 377106769303785071607883 :=
  lucas_cert 377106769303785071607883 2 10 [2, 3, 7, 751, 1787, 19507231, 342969043]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_751, pr_1787, pr_19507231, pr_342969043])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_736505087950875086378767 : Nat.Prime 736505087950875086378767 :=
  lucas_cert 736505087950875086378767 5 10 [2, 3, 3, 7, 11, 11, 48308086576864429121]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_11, pr_11, pr_48308086576864429121])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1341262711204188050603371 : Nat.Prime 1341262711204188050603371 :=
  lucas_cert 1341262711204188050603371 10 11 [2, 3, 5, 17114519, 29034851, 89972191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17114519, pr_29034851, pr_89972191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2815747080256641401887817 : Nat.Prime 2815747080256641401887817 :=
  lucas_cert 2815747080256641401887817 3 11 [2, 2, 2, 29, 563, 797, 2903, 9317339180861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_29, pr_563, pr_797, pr_2903, pr_9317339180861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3728298863422039632638351 : Nat.Prime 3728298863422039632638351 :=
  lucas_cert 3728298863422039632638351 17 11 [2, 5, 5, 587, 6469, 19636562388737689]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_587, pr_6469, pr_19636562388737689])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4805876980154001850613659 : Nat.Prime 4805876980154001850613659 :=
  lucas_cert 4805876980154001850613659 3 11 [2, 3, 3, 3, 11, 13, 13, 11483, 4169117500061191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_11, pr_13, pr_13, pr_11483, pr_4169117500061191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22629225807961880719283603 : Nat.Prime 22629225807961880719283603 :=
  lucas_cert 22629225807961880719283603 2 11 [2, 7, 853, 6679, 283714273727942789]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_853, pr_6679, pr_283714273727942789])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_128301907047243459475939507 : Nat.Prime 128301907047243459475939507 :=
  lucas_cert 128301907047243459475939507 2 11 [2, 3, 3, 337, 17293, 1223095488431428037]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_337, pr_17293, pr_1223095488431428037])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_129417049741229629032952423 : Nat.Prime 129417049741229629032952423 :=
  lucas_cert 129417049741229629032952423 6 11 [2, 3, 3, 131, 186316777, 294574894955617]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_131, pr_186316777, pr_294574894955617])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_371748137055962776279287779 : Nat.Prime 371748137055962776279287779 :=
  lucas_cert 371748137055962776279287779 2 12 [2, 981289, 189418273849988523401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_981289, pr_189418273849988523401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_517668198964918516131809693 : Nat.Prime 517668198964918516131809693 :=
  lucas_cert 517668198964918516131809693 2 12 [2, 2, 129417049741229629032952423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_129417049741229629032952423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3399144504383449058871088379 : Nat.Prime 3399144504383449058871088379 :=
  lucas_cert 3399144504383449058871088379 2 12 [2, 7, 11, 17, 31, 41, 151, 151, 6657451, 6729651301]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_17, pr_31, pr_41, pr_151, pr_151, pr_6657451, pr_6729651301])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6483056660109200436881595769 : Nat.Prime 6483056660109200436881595769 :=
  lucas_cert 6483056660109200436881595769 7 12 [2, 2, 2, 3, 3, 599, 827, 1559, 123677, 942713945321]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_599, pr_827, pr_1559, pr_123677, pr_942713945321])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6975729612775483517844546731 : Nat.Prime 6975729612775483517844546731 :=
  lucas_cert 6975729612775483517844546731 6 12 [2, 5, 7, 593, 1951249, 86124003836379527]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_593, pr_1951249, pr_86124003836379527])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8710553045665923520629452233 : Nat.Prime 8710553045665923520629452233 :=
  lucas_cert 8710553045665923520629452233 5 12 [2, 2, 2, 3, 11, 11, 214172165927, 14005095968029]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_11, pr_214172165927, pr_14005095968029])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21597541449784031852270793649 : Nat.Prime 21597541449784031852270793649 :=
  lucas_cert 21597541449784031852270793649 14 12 [2, 2, 2, 2, 3, 3, 62194681, 2411507291670349307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_62194681, pr_2411507291670349307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27277204594160685173583561233 : Nat.Prime 27277204594160685173583561233 :=
  lucas_cert 27277204594160685173583561233 3 12 [2, 2, 2, 2, 7, 2551, 840341, 113609808217617821]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_2551, pr_840341, pr_113609808217617821])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_69558441824431245359530827671 : Nat.Prime 69558441824431245359530827671 :=
  lucas_cert 69558441824431245359530827671 14 12 [2, 5, 7, 23, 101, 10861, 39385175164100737327]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_23, pr_101, pr_10861, pr_39385175164100737327])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86642440054014389976999654901 : Nat.Prime 86642440054014389976999654901 :=
  lucas_cert 86642440054014389976999654901 26 13 [2, 2, 3, 5, 5, 11, 17, 467, 3307127454950604036727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_11, pr_17, pr_467, pr_3307127454950604036727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_98172167240919573101946735413 : Nat.Prime 98172167240919573101946735413 :=
  lucas_cert 98172167240919573101946735413 2 13 [2, 2, 4481327, 132410533, 41361779795783]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_4481327, pr_132410533, pr_41361779795783])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_182602768015690099110572536951 : Nat.Prime 182602768015690099110572536951 :=
  lucas_cert 182602768015690099110572536951 3 13 [2, 3, 5, 5, 241, 569, 8877420434563566622697]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_241, pr_569, pr_8877420434563566622697])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_652379452016889138066219818177 : Nat.Prime 652379452016889138066219818177 :=
  lucas_cert 652379452016889138066219818177 3 13 [2, 2, 2, 2, 2, 2, 103, 26207849, 29044753, 130012170749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_103, pr_26207849, pr_29044753, pr_130012170749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_872870547013141925554673959457 : Nat.Prime 872870547013141925554673959457 :=
  lucas_cert 872870547013141925554673959457 3 13 [2, 2, 2, 2, 2, 27277204594160685173583561233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_27277204594160685173583561233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2376877478277004419409603817629 : Nat.Prime 2376877478277004419409603817629 :=
  lucas_cert 2376877478277004419409603817629 2 13 [2, 2, 3, 2971, 30911, 2156799839812747039049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_2971, pr_30911, pr_2156799839812747039049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3704969010105895886532304908317 : Nat.Prime 3704969010105895886532304908317 :=
  lucas_cert 3704969010105895886532304908317 2 13 [2, 2, 59, 107, 127, 19403, 27691, 2150193550183673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_59, pr_107, pr_127, pr_19403, pr_27691, pr_2150193550183673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71236033449786529800360326601499 : Nat.Prime 71236033449786529800360326601499 :=
  lucas_cert 71236033449786529800360326601499 3 14 [2, 3, 3, 47, 61, 61, 22629225807961880719283603]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_47, pr_61, pr_61, pr_22629225807961880719283603])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_90794862316027093768853899468313 : Nat.Prime 90794862316027093768853899468313 :=
  lucas_cert 90794862316027093768853899468313 3 14 [2, 2, 2, 7, 17, 307, 571, 8677025257, 62701651618189]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_17, pr_307, pr_571, pr_8677025257, pr_62701651618189])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_318436833625156364295492025847827 : Nat.Prime 318436833625156364295492025847827 :=
  lucas_cert 318436833625156364295492025847827 2 14 [2, 3, 37, 10915643, 278744927, 471426538132603]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_37, pr_10915643, pr_278744927, pr_471426538132603])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_605828925589309030773919515076243 : Nat.Prime 605828925589309030773919515076243 :=
  lucas_cert 605828925589309030773919515076243 2 14 [2, 3, 83, 23269, 11762383, 1542746351, 2881065277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_83, pr_23269, pr_11762383, pr_1542746351, pr_2881065277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2365527893013240014628113060709803 : Nat.Prime 2365527893013240014628113060709803 :=
  lucas_cert 2365527893013240014628113060709803 5 14 [2, 7, 7, 37, 652379452016889138066219818177]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_37, pr_652379452016889138066219818177])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9799633492965533938413752645691991 : Nat.Prime 9799633492965533938413752645691991 :=
  lucas_cert 9799633492965533938413752645691991 3 15 [2, 3, 5, 37501, 8710553045665923520629452233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_37501, pr_8710553045665923520629452233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13299213974872825932452460424235657 : Nat.Prime 13299213974872825932452460424235657 :=
  lucas_cert 13299213974872825932452460424235657 3 15 [2, 2, 2, 23, 457, 563, 14419, 3081193879, 6323090348849]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_457, pr_563, pr_14419, pr_3081193879, pr_6323090348849])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_262667372126472073866568216189693867 : Nat.Prime 262667372126472073866568216189693867 :=
  lucas_cert 262667372126472073866568216189693867 2 15 [2, 3, 7, 683, 27588007, 28191773, 11773170072416521]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_683, pr_27588007, pr_28191773, pr_11773170072416521])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1054603416721354219804184129805680651 : Nat.Prime 1054603416721354219804184129805680651 :=
  lucas_cert 1054603416721354219804184129805680651 2 15 [2, 5, 5, 2381, 1698706145947429, 5214846341589037]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_2381, pr_1698706145947429, pr_5214846341589037])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1863712518585614101991558448212205191 : Nat.Prime 1863712518585614101991558448212205191 :=
  lucas_cert 1863712518585614101991558448212205191 7 16 [2, 5, 26967375655906759, 6910989568899332641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_26967375655906759, pr_6910989568899332641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2753074592504258725395336573822608941 : Nat.Prime 2753074592504258725395336573822608941 :=
  lucas_cert 2753074592504258725395336573822608941 2 16 [2, 2, 3, 5, 7, 3638237, 65291099, 3392009641, 8135170229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_7, pr_3638237, pr_65291099, pr_3392009641, pr_8135170229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24762650035055371217453332178068638329 : Nat.Prime 24762650035055371217453332178068638329 :=
  lucas_cert 24762650035055371217453332178068638329 3 16 [2, 2, 2, 7, 839, 7577, 69558441824431245359530827671]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_839, pr_7577, pr_69558441824431245359530827671])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27432901599046358317303265719769571473 : Nat.Prime 27432901599046358317303265719769571473 :=
  lucas_cert 27432901599046358317303265719769571473 3 16 [2, 2, 2, 2, 79, 41925011, 517668198964918516131809693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_79, pr_41925011, pr_517668198964918516131809693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_533696947171452478377676553967065583109 : Nat.Prime 533696947171452478377676553967065583109 :=
  lucas_cert 533696947171452478377676553967065583109 2 17 [2, 2, 3, 3, 270606247601, 680948234243, 80452640163971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_270606247601, pr_680948234243, pr_80452640163971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4027016481761119763553952463965455549881 : Nat.Prime 4027016481761119763553952463965455549881 :=
  lucas_cert 4027016481761119763553952463965455549881 3 17 [2, 2, 2, 5, 17, 139, 593, 7459, 226263131, 42570681339436400177]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_17, pr_139, pr_593, pr_7459, pr_226263131, pr_42570681339436400177])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_110582329556343704552404016904356632250881 : Nat.Prime 110582329556343704552404016904356632250881 :=
  lucas_cert 110582329556343704552404016904356632250881 19 18 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 23, 239, 569, 2027, 5076092107, 40673409904829753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_11, pr_23, pr_239, pr_569, pr_2027, pr_5076092107, pr_40673409904829753])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_347403658292969344111846687643593201140953 : Nat.Prime 347403658292969344111846687643593201140953 :=
  lucas_cert 347403658292969344111846687643593201140953 3 18 [2, 2, 2, 11, 11, 2879801, 4644061, 62658053, 428274030477361883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_11, pr_2879801, pr_4644061, pr_62658053, pr_428274030477361883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_797914603751607726431290006966753994705579 : Nat.Prime 797914603751607726431290006966753994705579 :=
  lucas_cert 797914603751607726431290006966753994705579 2 18 [2, 41203, 53089, 103305192437, 1765512854178635445691]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_41203, pr_53089, pr_103305192437, pr_1765512854178635445691])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1096594141024078349165677383100316967569621 : Nat.Prime 1096594141024078349165677383100316967569621 :=
  lucas_cert 1096594141024078349165677383100316967569621 2 18 [2, 2, 5, 11, 1345360463, 3704969010105895886532304908317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_11, pr_1345360463, pr_3704969010105895886532304908317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4453347513982789623797742943884513154640929 : Nat.Prime 4453347513982789623797742943884513154640929 :=
  lucas_cert 4453347513982789623797742943884513154640929 7 18 [2, 2, 2, 2, 2, 3, 19, 89, 27432901599046358317303265719769571473]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_19, pr_89, pr_27432901599046358317303265719769571473])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30296408963689265134160063226565993073658289 : Nat.Prime 30296408963689265134160063226565993073658289 :=
  lucas_cert 30296408963689265134160063226565993073658289 7 19 [2, 2, 2, 2, 3, 71, 359, 24762650035055371217453332178068638329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_71, pr_359, pr_24762650035055371217453332178068638329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_148296291984475077955727317447564721950969097 : Nat.Prime 148296291984475077955727317447564721950969097 :=
  lucas_cert 148296291984475077955727317447564721950969097 3 19 [2, 2, 2, 241, 599, 5945551207, 21597541449784031852270793649]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_241, pr_599, pr_5945551207, pr_21597541449784031852270793649])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_440448861270887464990072083845648205077479609 : Nat.Prime 440448861270887464990072083845648205077479609 :=
  lucas_cert 440448861270887464990072083845648205077479609 7 19 [2, 2, 2, 3, 23, 797914603751607726431290006966753994705579]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_23, pr_797914603751607726431290006966753994705579])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1423796647379981637881013032807149732205550367 : Nat.Prime 1423796647379981637881013032807149732205550367 :=
  lucas_cert 1423796647379981637881013032807149732205550367 14 19 [2, 3, 7, 11, 677, 45533, 135742331719, 736505087950875086378767]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_677, pr_45533, pr_135742331719, pr_736505087950875086378767])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2422865106525171597492505133193492985629725593 : Nat.Prime 2422865106525171597492505133193492985629725593 :=
  lucas_cert 2422865106525171597492505133193492985629725593 5 19 [2, 2, 2, 3, 3, 13425809, 28928479, 86642440054014389976999654901]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_13425809, pr_28928479, pr_86642440054014389976999654901])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3387314879997314124527827587452523944237598521 : Nat.Prime 3387314879997314124527827587452523944237598521 :=
  lucas_cert 3387314879997314124527827587452523944237598521 3 19 [2, 2, 2, 5, 401, 2855781613, 2554272563891, 28950693691907077261]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_401, pr_2855781613, pr_2554272563891, pr_28950693691907077261])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9691460426100686389970020532773971942518902373 : Nat.Prime 9691460426100686389970020532773971942518902373 :=
  lucas_cert 9691460426100686389970020532773971942518902373 2 20 [2, 2, 2422865106525171597492505133193492985629725593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2422865106525171597492505133193492985629725593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45361840626877851972726344101959704463997342369 : Nat.Prime 45361840626877851972726344101959704463997342369 :=
  lucas_cert 45361840626877851972726344101959704463997342369 21 20 [2, 2, 2, 2, 2, 3, 3, 19, 4448009, 1863712518585614101991558448212205191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_19, pr_4448009, pr_1863712518585614101991558448212205191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_820793700834095033598534000634605722059739038841 : Nat.Prime 820793700834095033598534000634605722059739038841 :=
  lucas_cert 820793700834095033598534000634605722059739038841 7 20 [2, 2, 2, 5, 173, 569, 74177, 1716335428648271, 1637360170648750817449]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_173, pr_569, pr_74177, pr_1716335428648271, pr_1637360170648750817449])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1441605183514357709871127962766353344661857447944253 : Nat.Prime 1441605183514357709871127962766353344661857447944253 :=
  lucas_cert 1441605183514357709871127962766353344661857447944253 2 22 [2, 2, 19, 271, 19471987521893, 50949648595751, 70552429994718450409]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_271, pr_19471987521893, pr_50949648595751, pr_70552429994718450409])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29756795441097665859473402170757133416665446502799471 : Nat.Prime 29756795441097665859473402170757133416665446502799471 :=
  lucas_cert 29756795441097665859473402170757133416665446502799471 17 22 [2, 5, 13, 1171, 1527689, 5731861, 173989163, 128301907047243459475939507]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_1171, pr_1527689, pr_5731861, pr_173989163, pr_128301907047243459475939507])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_66975390131465153884616298578374246044587870593374769 : Nat.Prime 66975390131465153884616298578374246044587870593374769 :=
  lucas_cert 66975390131465153884616298578374246044587870593374769 31 22 [2, 2, 2, 2, 3, 7, 58641672335893755818197, 3399144504383449058871088379]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_58641672335893755818197, pr_3399144504383449058871088379])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_232205342653684210225016364274202734867943412597464786347 : Nat.Prime 232205342653684210225016364274202734867943412597464786347 :=
  lucas_cert 232205342653684210225016364274202734867943412597464786347 5 24 [2, 3, 7, 1632177353, 3387314879997314124527827587452523944237598521]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_1632177353, pr_3387314879997314124527827587452523944237598521])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_733982824647192138253739981128617777474719820585020172949 : Nat.Prime 733982824647192138253739981128617777474719820585020172949 :=
  lucas_cert 733982824647192138253739981128617777474719820585020172949 6 24 [2, 2, 3, 13, 109, 127, 661343, 962963, 533696947171452478377676553967065583109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_13, pr_109, pr_127, pr_661343, pr_962963, pr_533696947171452478377676553967065583109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54579908305282239124744773063653108868975019208880836633118095531058413 : Nat.Prime 54579908305282239124744773063653108868975019208880836633118095531058413 :=
  lucas_cert 54579908305282239124744773063653108868975019208880836633118095531058413 2 30 [2, 2, 43, 73, 101, 383, 248167, 1303415642744069, 347403658292969344111846687643593201140953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_43, pr_73, pr_101, pr_383, pr_248167, pr_1303415642744069, pr_347403658292969344111846687643593201140953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58304599029582814346174509784805811323612591021863318902938306546239131 : Nat.Prime 58304599029582814346174509784805811323612591021863318902938306546239131 :=
  lucas_cert 58304599029582814346174509784805811323612591021863318902938306546239131 14 30 [2, 3, 5, 31, 103, 151, 587, 29573, 232205342653684210225016364274202734867943412597464786347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_31, pr_103, pr_151, pr_587, pr_29573, pr_232205342653684210225016364274202734867943412597464786347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_72463926087896703768421686417524152471957145898760575012534101946238277 : Nat.Prime 72463926087896703768421686417524152471957145898760575012534101946238277 :=
  lucas_cert 72463926087896703768421686417524152471957145898760575012534101946238277 2 30 [2, 2, 1307, 6677401, 45760225423643, 45361840626877851972726344101959704463997342369]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1307, pr_6677401, pr_45760225423643, pr_45361840626877851972726344101959704463997342369])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2208692862081369073690336865011073181479467849934176394806524574140834029 : Nat.Prime 2208692862081369073690336865011073181479467849934176394806524574140834029 :=
  lucas_cert 2208692862081369073690336865011073181479467849934176394806524574140834029 2 31 [2, 2, 19, 2207, 15195108739, 314773100205834730721, 2753074592504258725395336573822608941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_2207, pr_15195108739, pr_314773100205834730721, pr_2753074592504258725395336573822608941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6969336604531667168509871230100794095801832527002849548226132675916172927 : Nat.Prime 6969336604531667168509871230100794095801832527002849548226132675916172927 :=
  lucas_cert 6969336604531667168509871230100794095801832527002849548226132675916172927 3 31 [2, 3, 13, 197, 571, 1289, 15233, 406123, 10278017, 9691460426100686389970020532773971942518902373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_197, pr_571, pr_1289, pr_15233, pr_406123, pr_10278017, pr_9691460426100686389970020532773971942518902373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6716103931501627170351500947885718644000069802366260015171097448368791604689 : Nat.Prime 6716103931501627170351500947885718644000069802366260015171097448368791604689 :=
  lucas_cert 6716103931501627170351500947885718644000069802366260015171097448368791604689 11 32 [2, 2, 2, 2, 3, 7, 7, 19, 71, 4805876980154001850613659, 440448861270887464990072083845648205077479609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_19, pr_71, pr_4805876980154001850613659, pr_440448861270887464990072083845648205077479609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7051041969922548050117626894253585711199282669129158780322831458241180572230163 : Nat.Prime 7051041969922548050117626894253585711199282669129158780322831458241180572230163 :=
  lucas_cert 7051041969922548050117626894253585711199282669129158780322831458241180572230163 2 33 [2, 2428504579021, 641263307187557, 231013922115480703, 9799633492965533938413752645691991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2428504579021, pr_641263307187557, pr_231013922115480703, pr_9799633492965533938413752645691991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79700481573792089991933884278502015980406487362166583968208410611454698961420697 : Nat.Prime 79700481573792089991933884278502015980406487362166583968208410611454698961420697 :=
  lucas_cert 79700481573792089991933884278502015980406487362166583968208410611454698961420697 5 34 [2, 2, 2, 3, 7, 19, 587, 587, 72463926087896703768421686417524152471957145898760575012534101946238277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_19, pr_587, pr_587, pr_72463926087896703768421686417524152471957145898760575012534101946238277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5944071217196619250171619683137483234014128359275308472596325786031937617327122539 : Nat.Prime 5944071217196619250171619683137483234014128359275308472596325786031937617327122539 :=
  lucas_cert 5944071217196619250171619683137483234014128359275308472596325786031937617327122539 2 34 [2, 3, 7, 98172167240919573101946735413, 1441605183514357709871127962766353344661857447944253]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_98172167240919573101946735413, pr_1441605183514357709871127962766353344661857447944253])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_257660301445066985654664574942298529145313180197512136844426538575708966299322424293 : Nat.Prime 257660301445066985654664574942298529145313180197512136844426538575708966299322424293 :=
  lucas_cert 257660301445066985654664574942298529145313180197512136844426538575708966299322424293 2 35 [2, 2, 7, 113, 1492032331, 54579908305282239124744773063653108868975019208880836633118095531058413]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_113, pr_1492032331, pr_54579908305282239124744773063653108868975019208880836633118095531058413])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_712031740216210898041398951808380981423872366734177761433983843710565759270667359367 : Nat.Prime 712031740216210898041398951808380981423872366734177761433983843710565759270667359367 :=
  lucas_cert 712031740216210898041398951808380981423872366734177761433983843710565759270667359367 3 35 [2, 3, 138071, 1555839735629, 124049262759202710666851, 4453347513982789623797742943884513154640929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_138071, pr_1555839735629, pr_124049262759202710666851, pr_4453347513982789623797742943884513154640929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_108806602929626417274819133540757472113515266666479405303620102624927964940643869698641 : Nat.Prime 108806602929626417274819133540757472113515266666479405303620102624927964940643869698641 :=
  lucas_cert 108806602929626417274819133540757472113515266666479405303620102624927964940643869698641 7 36 [2, 2, 2, 2, 3, 5, 113, 569, 7051041969922548050117626894253585711199282669129158780322831458241180572230163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_113, pr_569, pr_7051041969922548050117626894253585711199282669129158780322831458241180572230163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7084851186360580941633572744569751943590093912197024061201633650193388126309578906138706239 : Nat.Prime 7084851186360580941633572744569751943590093912197024061201633650193388126309578906138706239 :=
  lucas_cert 7084851186360580941633572744569751943590093912197024061201633650193388126309578906138706239 11 38 [2, 571, 248326138976828117, 373015553227984393, 66975390131465153884616298578374246044587870593374769]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_571, pr_248326138976828117, pr_373015553227984393, pr_66975390131465153884616298578374246044587870593374769])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31557752503949492165146035665402716527920291358939706386223497114828892523021517098367270479 : Nat.Prime 31557752503949492165146035665402716527920291358939706386223497114828892523021517098367270479 :=
  lucas_cert 31557752503949492165146035665402716527920291358939706386223497114828892523021517098367270479 13 38 [2, 42191209451, 262667372126472073866568216189693867, 1423796647379981637881013032807149732205550367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_42191209451, pr_262667372126472073866568216189693867, pr_1423796647379981637881013032807149732205550367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_81229654945165992833085895802746592342866829957910804238139281573569569354257385011197354212947 : Nat.Prime 81229654945165992833085895802746592342866829957910804238139281573569569354257385011197354212947 :=
  lucas_cert 81229654945165992833085895802746592342866829957910804238139281573569569354257385011197354212947 3 40 [2, 3, 3, 11, 13, 31557752503949492165146035665402716527920291358939706386223497114828892523021517098367270479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_13, pr_31557752503949492165146035665402716527920291358939706386223497114828892523021517098367270479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_100787308061156457516528652414812687727473578825012763821576071024578342376098656179619219269403 : Nat.Prime 100787308061156457516528652414812687727473578825012763821576071024578342376098656179619219269403 :=
  lucas_cert 100787308061156457516528652414812687727473578825012763821576071024578342376098656179619219269403 2 40 [2, 13, 29, 31, 34607, 43451, 1298296091, 2208692862081369073690336865011073181479467849934176394806524574140834029]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_29, pr_31, pr_34607, pr_43451, pr_1298296091, pr_2208692862081369073690336865011073181479467849934176394806524574140834029])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_166600443145782167422869582205773627533809608354200608495919325006516227014769666125340269708249 : Nat.Prime 166600443145782167422869582205773627533809608354200608495919325006516227014769666125340269708249 :=
  lucas_cert 166600443145782167422869582205773627533809608354200608495919325006516227014769666125340269708249 7 40 [2, 2, 2, 3, 569, 3469, 13649, 257660301445066985654664574942298529145313180197512136844426538575708966299322424293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_569, pr_3469, pr_13649, pr_257660301445066985654664574942298529145313180197512136844426538575708966299322424293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_201574616122312915033057304829625375454947157650025527643152142049156684752197312359238438538807 : Nat.Prime 201574616122312915033057304829625375454947157650025527643152142049156684752197312359238438538807 :=
  lucas_cert 201574616122312915033057304829625375454947157650025527643152142049156684752197312359238438538807 5 40 [2, 100787308061156457516528652414812687727473578825012763821576071024578342376098656179619219269403]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_100787308061156457516528652414812687727473578825012763821576071024578342376098656179619219269403])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1352513543648976182026961728553056537700517759851247021610708501093705243074406373642618263961272031 : Nat.Prime 1352513543648976182026961728553056537700517759851247021610708501093705243074406373642618263961272031 :=
  lucas_cert 1352513543648976182026961728553056537700517759851247021610708501093705243074406373642618263961272031 7 42 [2, 5, 743591, 5042797, 16712642699, 71236033449786529800360326601499, 30296408963689265134160063226565993073658289]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_743591, pr_5042797, pr_16712642699, pr_71236033449786529800360326601499, pr_30296408963689265134160063226565993073658289])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38051399063740189327748142505657721636499372070345152199485076524578493521651504634901810576455627526153 : Nat.Prime 38051399063740189327748142505657721636499372070345152199485076524578493521651504634901810576455627526153 :=
  lucas_cert 38051399063740189327748142505657721636499372070345152199485076524578493521651504634901810576455627526153 7 44 [2, 2, 2, 3, 71, 245954909, 931303175273, 129420504975689, 318436833625156364295492025847827, 2365527893013240014628113060709803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_71, pr_245954909, pr_931303175273, pr_129420504975689, pr_318436833625156364295492025847827, pr_2365527893013240014628113060709803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28981531265700436474908668605764037292283479533071482196860868875487797459833848867410473799526014756969233 : Nat.Prime 28981531265700436474908668605764037292283479533071482196860868875487797459833848867410473799526014756969233 :=
  lucas_cert 28981531265700436474908668605764037292283479533071482196860868875487797459833848867410473799526014756969233 5 45 [2, 2, 2, 2, 3, 587, 12662731, 81229654945165992833085895802746592342866829957910804238139281573569569354257385011197354212947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_587, pr_12662731, pr_81229654945165992833085895802746592342866829957910804238139281573569569354257385011197354212947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_806246686530274231554002548822879844631710799886320977786718630531739958469131883287342678637275814925394111503 : Nat.Prime 806246686530274231554002548822879844631710799886320977786718630531739958469131883287342678637275814925394111503 :=
  lucas_cert 806246686530274231554002548822879844631710799886320977786718630531739958469131883287342678637275814925394111503 3 47 [2, 3, 3, 563, 58822763, 1352513543648976182026961728553056537700517759851247021610708501093705243074406373642618263961272031]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_563, pr_58822763, pr_1352513543648976182026961728553056537700517759851247021610708501093705243074406373642618263961272031])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4400394826437109072660230154828562786899807215815105326143790288753956409884398830235540110306174036457083385987 : Nat.Prime 4400394826437109072660230154828562786899807215815105326143790288753956409884398830235540110306174036457083385987 :=
  lucas_cert 4400394826437109072660230154828562786899807215815105326143790288753956409884398830235540110306174036457083385987 5 47 [2, 11, 13, 571, 75725987, 371748137055962776279287779, 872870547013141925554673959457, 1096594141024078349165677383100316967569621]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_13, pr_571, pr_75725987, pr_371748137055962776279287779, pr_872870547013141925554673959457, pr_1096594141024078349165677383100316967569621])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25196991873376840666877753354820854690700634889106188923103670773691217227808851569395431001182974969907991345111 : Nat.Prime 25196991873376840666877753354820854690700634889106188923103670773691217227808851569395431001182974969907991345111 :=
  lucas_cert 25196991873376840666877753354820854690700634889106188923103670773691217227808851569395431001182974969907991345111 3 47 [2, 3, 3, 5, 11, 593, 55447725581827, 1054603416721354219804184129805680651, 733982824647192138253739981128617777474719820585020172949]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_11, pr_593, pr_55447725581827, pr_1054603416721354219804184129805680651, pr_733982824647192138253739981128617777474719820585020172949])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_839804700900123195473468092497901750422530587828620063507554515144683510250490874819119570309824866293030799718783 : Nat.Prime 839804700900123195473468092497901750422530587828620063507554515144683510250490874819119570309824866293030799718783 :=
  lucas_cert 839804700900123195473468092497901750422530587828620063507554515144683510250490874819119570309824866293030799718783 3 48 [2, 3, 3, 17, 599, 1163, 1423, 1951, 19987637, 99707393, 712031740216210898041398951808380981423872366734177761433983843710565759270667359367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_17, pr_599, pr_1163, pr_1423, pr_1951, pr_19987637, pr_99707393, pr_712031740216210898041398951808380981423872366734177761433983843710565759270667359367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_257323192135759555839256711094215328226631894731631722581616062225895353265033689946560613273119450096627691636333654303452465323 : Nat.Prime 257323192135759555839256711094215328226631894731631722581616062225895353265033689946560613273119450096627691636333654303452465323 :=
  lucas_cert 257323192135759555839256711094215328226631894731631722581616062225895353265033689946560613273119450096627691636333654303452465323 3 54 [2, 3, 37, 563, 48047921, 2376877478277004419409603817629, 605828925589309030773919515076243, 29756795441097665859473402170757133416665446502799471]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_37, pr_563, pr_48047921, pr_2376877478277004419409603817629, pr_605828925589309030773919515076243, pr_29756795441097665859473402170757133416665446502799471])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20901355763620228190482364670053255597707542325021185142164434185907573757256676239000397576168708282559117022843568997850263730432051 : Nat.Prime 20901355763620228190482364670053255597707542325021185142164434185907573757256676239000397576168708282559117022843568997850263730432051 :=
  lucas_cert 20901355763620228190482364670053255597707542325021185142164434185907573757256676239000397576168708282559117022843568997850263730432051 3 56 [2, 3, 5, 5, 523, 593, 5910533, 377106769303785071607883, 201574616122312915033057304829625375454947157650025527643152142049156684752197312359238438538807]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_523, pr_593, pr_5910533, pr_377106769303785071607883, pr_201574616122312915033057304829625375454947157650025527643152142049156684752197312359238438538807])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40178155219546467805860689115373148252663044401541473320606938794406170369832084325416809768171792935628567346566096749280321487002073689649 : Nat.Prime 40178155219546467805860689115373148252663044401541473320606938794406170369832084325416809768171792935628567346566096749280321487002073689649 :=
  lucas_cert 40178155219546467805860689115373148252663044401541473320606938794406170369832084325416809768171792935628567346566096749280321487002073689649 7 58 [2, 2, 2, 2, 3, 17, 157, 577, 1409, 28087, 150867209, 1049169431, 1814294497, 8045920714483367, 5944071217196619250171619683137483234014128359275308472596325786031937617327122539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_17, pr_157, pr_577, pr_1409, pr_28087, pr_150867209, pr_1049169431, pr_1814294497, pr_8045920714483367, pr_5944071217196619250171619683137483234014128359275308472596325786031937617327122539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1079633141772892852450713464662329764119217100464362618290526362027911012565069142996396993157133020422681868025602819574600599624729277860300320636162145551 : Nat.Prime 1079633141772892852450713464662329764119217100464362618290526362027911012565069142996396993157133020422681868025602819574600599624729277860300320636162145551 :=
  lucas_cert 1079633141772892852450713464662329764119217100464362618290526362027911012565069142996396993157133020422681868025602819574600599624729277860300320636162145551 3 65 [2, 3, 5, 5, 577, 2003, 1661272937, 23883781684792453, 4124900469163798619, 38051399063740189327748142505657721636499372070345152199485076524578493521651504634901810576455627526153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_577, pr_2003, pr_1661272937, pr_23883781684792453, pr_4124900469163798619, pr_38051399063740189327748142505657721636499372070345152199485076524578493521651504634901810576455627526153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1884460498967805432001612672369307101507474835976431925948333387748670120353629453261347843140212808570505767386771290423087216156597588216186445958479269565424431335013281 : Nat.Prime 1884460498967805432001612672369307101507474835976431925948333387748670120353629453261347843140212808570505767386771290423087216156597588216186445958479269565424431335013281 :=
  lucas_cert 1884460498967805432001612672369307101507474835976431925948333387748670120353629453261347843140212808570505767386771290423087216156597588216186445958479269565424431335013281 3 72 [2, 2, 2, 2, 2, 5, 571, 599, 20066314141, 669366523739, 43899689982193, 1341262711204188050603371, 6483056660109200436881595769, 6716103931501627170351500947885718644000069802366260015171097448368791604689]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_571, pr_599, pr_20066314141, pr_669366523739, pr_43899689982193, pr_1341262711204188050603371, pr_6483056660109200436881595769, pr_6716103931501627170351500947885718644000069802366260015171097448368791604689])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  · exact key [3, 522114085011580241, 74906924194076922022321, 2815747080256641401887817, 13299213974872825932452460424235657, 806246686530274231554002548822879844631710799886320977786718630531739958469131883287342678637275814925394111503, 257323192135759555839256711094215328226631894731631722581616062225895353265033689946560613273119450096627691636333654303452465323]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_522114085011580241, pr_74906924194076922022321, pr_2815747080256641401887817, pr_13299213974872825932452460424235657, pr_806246686530274231554002548822879844631710799886320977786718630531739958469131883287342678637275814925394111503, pr_257323192135759555839256711094215328226631894731631722581616062225895353265033689946560613273119450096627691636333654303452465323])
      (by decide +kernel)
  · exact key [3, 10243, 15854617, 55470673, 223439473, 2058017388830521, 182602768015690099110572536951, 110582329556343704552404016904356632250881, 820793700834095033598534000634605722059739038841, 108806602929626417274819133540757472113515266666479405303620102624927964940643869698641, 166600443145782167422869582205773627533809608354200608495919325006516227014769666125340269708249]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_10243, pr_15854617, pr_55470673, pr_223439473, pr_2058017388830521, pr_182602768015690099110572536951, pr_110582329556343704552404016904356632250881, pr_820793700834095033598534000634605722059739038841, pr_108806602929626417274819133540757472113515266666479405303620102624927964940643869698641, pr_166600443145782167422869582205773627533809608354200608495919325006516227014769666125340269708249])
      (by decide +kernel)
  · exact key [3, 5711, 9137, 27409, 73205584889, 9640632099001, 90794862316027093768853899468313, 6969336604531667168509871230100794095801832527002849548226132675916172927, 7084851186360580941633572744569751943590093912197024061201633650193388126309578906138706239, 4400394826437109072660230154828562786899807215815105326143790288753956409884398830235540110306174036457083385987]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_5711, pr_9137, pr_27409, pr_73205584889, pr_9640632099001, pr_90794862316027093768853899468313, pr_6969336604531667168509871230100794095801832527002849548226132675916172927, pr_7084851186360580941633572744569751943590093912197024061201633650193388126309578906138706239, pr_4400394826437109072660230154828562786899807215815105326143790288753956409884398830235540110306174036457083385987])
      (by decide +kernel)
  · exact key [3, 3463, 75011, 2796392419, 132305774316967, 19564699409833266851, 40178155219546467805860689115373148252663044401541473320606938794406170369832084325416809768171792935628567346566096749280321487002073689649, 1079633141772892852450713464662329764119217100464362618290526362027911012565069142996396993157133020422681868025602819574600599624729277860300320636162145551]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3463, pr_75011, pr_2796392419, pr_132305774316967, pr_19564699409833266851, pr_40178155219546467805860689115373148252663044401541473320606938794406170369832084325416809768171792935628567346566096749280321487002073689649, pr_1079633141772892852450713464662329764119217100464362618290526362027911012565069142996396993157133020422681868025602819574600599624729277860300320636162145551])
      (by decide +kernel)
  · exact key [3, 554129, 2769467, 2926783, 39483330766889, 13119770765051463547, 73208283304744901303, 3728298863422039632638351, 58304599029582814346174509784805811323612591021863318902938306546239131, 79700481573792089991933884278502015980406487362166583968208410611454698961420697, 28981531265700436474908668605764037292283479533071482196860868875487797459833848867410473799526014756969233]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_554129, pr_2769467, pr_2926783, pr_39483330766889, pr_13119770765051463547, pr_73208283304744901303, pr_3728298863422039632638351, pr_58304599029582814346174509784805811323612591021863318902938306546239131, pr_79700481573792089991933884278502015980406487362166583968208410611454698961420697, pr_28981531265700436474908668605764037292283479533071482196860868875487797459833848867410473799526014756969233])
      (by decide +kernel)
  · exact key [3, 1187, 104369, 62438341552073, 3061144307110551703729, 6975729612775483517844546731, 4027016481761119763553952463965455549881, 25196991873376840666877753354820854690700634889106188923103670773691217227808851569395431001182974969907991345111, 20901355763620228190482364670053255597707542325021185142164434185907573757256676239000397576168708282559117022843568997850263730432051]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_1187, pr_104369, pr_62438341552073, pr_3061144307110551703729, pr_6975729612775483517844546731, pr_4027016481761119763553952463965455549881, pr_25196991873376840666877753354820854690700634889106188923103670773691217227808851569395431001182974969907991345111, pr_20901355763620228190482364670053255597707542325021185142164434185907573757256676239000397576168708282559117022843568997850263730432051])
      (by decide +kernel)
  · exact key [3, 366994123, 16659379034607403556537, 148296291984475077955727317447564721950969097, 839804700900123195473468092497901750422530587828620063507554515144683510250490874819119570309824866293030799718783, 1884460498967805432001612672369307101507474835976431925948333387748670120353629453261347843140212808570505767386771290423087216156597588216186445958479269565424431335013281]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_366994123, pr_16659379034607403556537, pr_148296291984475077955727317447564721950969097, pr_839804700900123195473468092497901750422530587828620063507554515144683510250490874819119570309824866293030799718783, pr_1884460498967805432001612672369307101507474835976431925948333387748670120353629453261347843140212808570505767386771290423087216156597588216186445958479269565424431335013281])
      (by decide +kernel)

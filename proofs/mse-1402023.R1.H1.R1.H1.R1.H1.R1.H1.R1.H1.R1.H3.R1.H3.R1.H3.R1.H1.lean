import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1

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

theorem pr_167 : Nat.Prime 167 := by norm_num

theorem pr_173 : Nat.Prime 173 := by norm_num

theorem pr_179 : Nat.Prime 179 := by norm_num

theorem pr_181 : Nat.Prime 181 := by norm_num

theorem pr_197 : Nat.Prime 197 := by norm_num

theorem pr_199 : Nat.Prime 199 := by norm_num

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

theorem pr_313 : Nat.Prime 313 := by norm_num

theorem pr_317 : Nat.Prime 317 := by norm_num

theorem pr_337 : Nat.Prime 337 := by norm_num

theorem pr_353 : Nat.Prime 353 := by norm_num

theorem pr_389 : Nat.Prime 389 := by norm_num

theorem pr_401 : Nat.Prime 401 := by norm_num

theorem pr_409 : Nat.Prime 409 := by norm_num

theorem pr_421 : Nat.Prime 421 := by norm_num

theorem pr_431 : Nat.Prime 431 := by norm_num

theorem pr_439 : Nat.Prime 439 := by norm_num

theorem pr_443 : Nat.Prime 443 := by norm_num

theorem pr_457 : Nat.Prime 457 := by norm_num

theorem pr_461 : Nat.Prime 461 := by norm_num

theorem pr_463 : Nat.Prime 463 := by norm_num

theorem pr_487 : Nat.Prime 487 := by norm_num

theorem pr_491 : Nat.Prime 491 := by norm_num

theorem pr_503 : Nat.Prime 503 := by norm_num

theorem pr_509 : Nat.Prime 509 := by norm_num

theorem pr_521 : Nat.Prime 521 := by norm_num

theorem pr_523 : Nat.Prime 523 := by norm_num

theorem pr_541 : Nat.Prime 541 := by norm_num

theorem pr_563 : Nat.Prime 563 := by norm_num

theorem pr_569 : Nat.Prime 569 := by norm_num

theorem pr_577 : Nat.Prime 577 := by norm_num

theorem pr_587 : Nat.Prime 587 := by norm_num

theorem pr_601 : Nat.Prime 601 := by norm_num

theorem pr_643 : Nat.Prime 643 := by norm_num

theorem pr_653 : Nat.Prime 653 := by norm_num

theorem pr_677 : Nat.Prime 677 := by norm_num

theorem pr_691 : Nat.Prime 691 := by norm_num

theorem pr_751 : Nat.Prime 751 := by norm_num

theorem pr_761 : Nat.Prime 761 := by norm_num

theorem pr_773 : Nat.Prime 773 := by norm_num

theorem pr_797 : Nat.Prime 797 := by norm_num

theorem pr_839 : Nat.Prime 839 := by norm_num

theorem pr_907 : Nat.Prime 907 := by norm_num

theorem pr_929 : Nat.Prime 929 := by norm_num

theorem pr_947 : Nat.Prime 947 := by norm_num

theorem pr_967 : Nat.Prime 967 := by norm_num

theorem pr_1009 : Nat.Prime 1009 := by norm_num

theorem pr_1021 : Nat.Prime 1021 := by norm_num

theorem pr_1051 : Nat.Prime 1051 := by norm_num

theorem pr_1069 : Nat.Prime 1069 := by norm_num

theorem pr_1087 : Nat.Prime 1087 := by norm_num

theorem pr_1091 : Nat.Prime 1091 := by norm_num

theorem pr_1103 : Nat.Prime 1103 := by norm_num

theorem pr_1123 : Nat.Prime 1123 := by norm_num

theorem pr_1163 : Nat.Prime 1163 := by norm_num

theorem pr_1193 : Nat.Prime 1193 := by norm_num

theorem pr_1223 : Nat.Prime 1223 := by norm_num

theorem pr_1297 : Nat.Prime 1297 := by norm_num

theorem pr_1307 : Nat.Prime 1307 := by norm_num

theorem pr_1319 : Nat.Prime 1319 := by norm_num

theorem pr_1373 : Nat.Prime 1373 := by norm_num

theorem pr_1423 : Nat.Prime 1423 := by norm_num

theorem pr_1459 : Nat.Prime 1459 := by norm_num

theorem pr_1553 : Nat.Prime 1553 := by norm_num

theorem pr_1571 : Nat.Prime 1571 := by norm_num

theorem pr_1579 : Nat.Prime 1579 := by norm_num

theorem pr_1607 : Nat.Prime 1607 := by norm_num

theorem pr_1619 : Nat.Prime 1619 := by norm_num

theorem pr_1627 : Nat.Prime 1627 := by norm_num

theorem pr_1699 : Nat.Prime 1699 := by norm_num

theorem pr_1901 : Nat.Prime 1901 := by norm_num

theorem pr_1913 : Nat.Prime 1913 := by norm_num

theorem pr_1931 : Nat.Prime 1931 := by norm_num

theorem pr_1933 : Nat.Prime 1933 := by norm_num

theorem pr_2003 : Nat.Prime 2003 := by norm_num

theorem pr_2011 : Nat.Prime 2011 := by norm_num

theorem pr_2029 : Nat.Prime 2029 := by norm_num

theorem pr_2081 : Nat.Prime 2081 := by norm_num

theorem pr_2111 : Nat.Prime 2111 := by norm_num

theorem pr_2129 : Nat.Prime 2129 := by norm_num

theorem pr_2141 : Nat.Prime 2141 := by norm_num

theorem pr_2243 : Nat.Prime 2243 := by norm_num

theorem pr_2311 : Nat.Prime 2311 := by norm_num

theorem pr_2347 : Nat.Prime 2347 := by norm_num

theorem pr_2411 : Nat.Prime 2411 := by norm_num

theorem pr_2437 : Nat.Prime 2437 := by norm_num

theorem pr_2531 : Nat.Prime 2531 := by norm_num

theorem pr_2551 : Nat.Prime 2551 := by norm_num

theorem pr_2617 : Nat.Prime 2617 := by norm_num

theorem pr_2711 : Nat.Prime 2711 := by norm_num

theorem pr_2749 : Nat.Prime 2749 := by norm_num

theorem pr_2753 : Nat.Prime 2753 := by norm_num

theorem pr_2971 : Nat.Prime 2971 := by norm_num

theorem pr_3079 : Nat.Prime 3079 := by norm_num

theorem pr_3163 : Nat.Prime 3163 := by norm_num

theorem pr_3301 : Nat.Prime 3301 := by norm_num

theorem pr_3307 : Nat.Prime 3307 := by norm_num

theorem pr_3407 : Nat.Prime 3407 := by norm_num

theorem pr_3433 : Nat.Prime 3433 := by norm_num

theorem pr_3511 : Nat.Prime 3511 := by norm_num

theorem pr_3527 : Nat.Prime 3527 := by norm_num

theorem pr_3677 : Nat.Prime 3677 := by norm_num

theorem pr_3719 : Nat.Prime 3719 := by norm_num

theorem pr_3923 : Nat.Prime 3923 := by norm_num

theorem pr_4127 : Nat.Prime 4127 := by norm_num

theorem pr_4259 : Nat.Prime 4259 := by norm_num

theorem pr_4261 : Nat.Prime 4261 := by norm_num

theorem pr_4643 : Nat.Prime 4643 := by norm_num

theorem pr_4663 : Nat.Prime 4663 := by norm_num

theorem pr_4703 : Nat.Prime 4703 := by norm_num

theorem pr_5081 : Nat.Prime 5081 := by norm_num

theorem pr_5347 : Nat.Prime 5347 := by norm_num

theorem pr_5449 : Nat.Prime 5449 := by norm_num

theorem pr_5527 : Nat.Prime 5527 := by norm_num

theorem pr_5531 : Nat.Prime 5531 := by norm_num

theorem pr_5653 : Nat.Prime 5653 := by norm_num

theorem pr_5689 : Nat.Prime 5689 := by norm_num

theorem pr_5743 : Nat.Prime 5743 := by norm_num

theorem pr_5807 : Nat.Prime 5807 := by norm_num

theorem pr_5879 : Nat.Prime 5879 := by norm_num

theorem pr_5881 : Nat.Prime 5881 := by norm_num

theorem pr_6247 : Nat.Prime 6247 := by norm_num

theorem pr_6691 : Nat.Prime 6691 := by norm_num

theorem pr_6803 : Nat.Prime 6803 := by norm_num

theorem pr_6883 : Nat.Prime 6883 := by norm_num

theorem pr_6899 : Nat.Prime 6899 := by norm_num

theorem pr_7001 : Nat.Prime 7001 := by norm_num

theorem pr_7369 : Nat.Prime 7369 := by norm_num

theorem pr_7433 : Nat.Prime 7433 := by norm_num

theorem pr_7901 : Nat.Prime 7901 := by norm_num

theorem pr_8291 : Nat.Prime 8291 := by norm_num

theorem pr_8443 : Nat.Prime 8443 := by norm_num

theorem pr_8597 : Nat.Prime 8597 := by norm_num

theorem pr_9601 : Nat.Prime 9601 := by norm_num

theorem pr_9623 : Nat.Prime 9623 := by norm_num

theorem pr_9931 : Nat.Prime 9931 := by norm_num

theorem pr_10163 : Nat.Prime 10163 :=
  lucas_cert 10163 2 2 [2, 5081]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_5081])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10457 : Nat.Prime 10457 :=
  lucas_cert 10457 3 2 [2, 2, 2, 1307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_1307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11777 : Nat.Prime 11777 :=
  lucas_cert 11777 3 2 [2, 2, 2, 2, 2, 2, 2, 2, 2, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11903 : Nat.Prime 11903 :=
  lucas_cert 11903 5 2 [2, 11, 541]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_541])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12953 : Nat.Prime 12953 :=
  lucas_cert 12953 3 2 [2, 2, 2, 1619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_1619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13229 : Nat.Prime 13229 :=
  lucas_cert 13229 2 2 [2, 2, 3307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13267 : Nat.Prime 13267 :=
  lucas_cert 13267 3 2 [2, 3, 3, 11, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13469 : Nat.Prime 13469 :=
  lucas_cert 13469 2 2 [2, 2, 7, 13, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_13, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13921 : Nat.Prime 13921 :=
  lucas_cert 13921 7 2 [2, 2, 2, 2, 2, 3, 5, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14009 : Nat.Prime 14009 :=
  lucas_cert 14009 3 2 [2, 2, 2, 17, 103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14867 : Nat.Prime 14867 :=
  lucas_cert 14867 2 2 [2, 7433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_7433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15217 : Nat.Prime 15217 :=
  lucas_cert 15217 10 2 [2, 2, 2, 2, 3, 317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15803 : Nat.Prime 15803 :=
  lucas_cert 15803 2 2 [2, 7901]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_7901])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15973 : Nat.Prime 15973 :=
  lucas_cert 15973 7 2 [2, 2, 3, 11, 11, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_11, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15991 : Nat.Prime 15991 :=
  lucas_cert 15991 12 2 [2, 3, 5, 13, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_13, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16417 : Nat.Prime 16417 :=
  lucas_cert 16417 10 2 [2, 2, 2, 2, 2, 3, 3, 3, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16477 : Nat.Prime 16477 :=
  lucas_cert 16477 2 2 [2, 2, 3, 1373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17467 : Nat.Prime 17467 :=
  lucas_cert 17467 3 2 [2, 3, 41, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_41, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18041 : Nat.Prime 18041 :=
  lucas_cert 18041 3 2 [2, 2, 2, 5, 11, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_11, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19141 : Nat.Prime 19141 :=
  lucas_cert 19141 2 2 [2, 2, 3, 5, 11, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_11, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20249 : Nat.Prime 20249 :=
  lucas_cert 20249 3 2 [2, 2, 2, 2531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20327 : Nat.Prime 20327 :=
  lucas_cert 20327 5 2 [2, 10163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_10163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20707 : Nat.Prime 20707 :=
  lucas_cert 20707 5 2 [2, 3, 7, 17, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_17, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21121 : Nat.Prime 21121 :=
  lucas_cert 21121 19 2 [2, 2, 2, 2, 2, 2, 2, 3, 5, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21647 : Nat.Prime 21647 :=
  lucas_cert 21647 5 2 [2, 79, 137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_79, pr_137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21821 : Nat.Prime 21821 :=
  lucas_cert 21821 2 2 [2, 2, 5, 1091]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_1091])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22109 : Nat.Prime 22109 :=
  lucas_cert 22109 2 2 [2, 2, 5527]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5527])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22769 : Nat.Prime 22769 :=
  lucas_cert 22769 3 2 [2, 2, 2, 2, 1423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_1423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23029 : Nat.Prime 23029 :=
  lucas_cert 23029 2 2 [2, 2, 3, 19, 101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_19, pr_101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23173 : Nat.Prime 23173 :=
  lucas_cert 23173 5 2 [2, 2, 3, 1931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23197 : Nat.Prime 23197 :=
  lucas_cert 23197 2 2 [2, 2, 3, 1933]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1933])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23327 : Nat.Prime 23327 :=
  lucas_cert 23327 5 2 [2, 107, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_107, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23539 : Nat.Prime 23539 :=
  lucas_cert 23539 2 2 [2, 3, 3923]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3923])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23671 : Nat.Prime 23671 :=
  lucas_cert 23671 3 2 [2, 3, 3, 5, 263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26371 : Nat.Prime 26371 :=
  lucas_cert 26371 3 2 [2, 3, 3, 5, 293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26861 : Nat.Prime 26861 :=
  lucas_cert 26861 2 2 [2, 2, 5, 17, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_17, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27397 : Nat.Prime 27397 :=
  lucas_cert 27397 2 2 [2, 2, 3, 3, 761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29401 : Nat.Prime 29401 :=
  lucas_cert 29401 13 2 [2, 2, 2, 3, 5, 5, 7, 7]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_7, pr_7])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30941 : Nat.Prime 30941 :=
  lucas_cert 30941 2 2 [2, 2, 5, 7, 13, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_13, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31607 : Nat.Prime 31607 :=
  lucas_cert 31607 5 2 [2, 15803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_15803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32497 : Nat.Prime 32497 :=
  lucas_cert 32497 7 2 [2, 2, 2, 2, 3, 677]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_677])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33403 : Nat.Prime 33403 :=
  lucas_cert 33403 3 2 [2, 3, 19, 293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33773 : Nat.Prime 33773 :=
  lucas_cert 33773 2 2 [2, 2, 8443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_8443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34843 : Nat.Prime 34843 :=
  lucas_cert 34843 2 2 [2, 3, 5807]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5807])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35317 : Nat.Prime 35317 :=
  lucas_cert 35317 5 2 [2, 2, 3, 3, 3, 3, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39181 : Nat.Prime 39181 :=
  lucas_cert 39181 6 2 [2, 2, 3, 5, 653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40429 : Nat.Prime 40429 :=
  lucas_cert 40429 14 2 [2, 2, 3, 3, 1123]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_1123])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40499 : Nat.Prime 40499 :=
  lucas_cert 40499 2 2 [2, 20249]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_20249])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45569 : Nat.Prime 45569 :=
  lucas_cert 45569 3 2 [2, 2, 2, 2, 2, 2, 2, 2, 2, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_46591 : Nat.Prime 46591 :=
  lucas_cert 46591 6 2 [2, 3, 5, 1553]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_1553])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48221 : Nat.Prime 48221 :=
  lucas_cert 48221 2 2 [2, 2, 5, 2411]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_2411])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50909 : Nat.Prime 50909 :=
  lucas_cert 50909 2 2 [2, 2, 11, 13, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_13, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53299 : Nat.Prime 53299 :=
  lucas_cert 53299 2 2 [2, 3, 3, 3, 3, 7, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_7, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54217 : Nat.Prime 54217 :=
  lucas_cert 54217 5 2 [2, 2, 2, 3, 3, 3, 251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55717 : Nat.Prime 55717 :=
  lucas_cert 55717 2 2 [2, 2, 3, 4643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_4643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_56377 : Nat.Prime 56377 :=
  lucas_cert 56377 5 2 [2, 2, 2, 3, 3, 3, 3, 3, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62827 : Nat.Prime 62827 :=
  lucas_cert 62827 3 2 [2, 3, 37, 283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_37, pr_283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_63199 : Nat.Prime 63199 :=
  lucas_cert 63199 3 2 [2, 3, 3, 3511]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3511])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67547 : Nat.Prime 67547 :=
  lucas_cert 67547 2 3 [2, 33773]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_33773])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68777 : Nat.Prime 68777 :=
  lucas_cert 68777 3 3 [2, 2, 2, 8597]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_8597])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68821 : Nat.Prime 68821 :=
  lucas_cert 68821 14 3 [2, 2, 3, 5, 31, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_31, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68917 : Nat.Prime 68917 :=
  lucas_cert 68917 5 3 [2, 2, 3, 5743]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5743])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70373 : Nat.Prime 70373 :=
  lucas_cert 70373 2 3 [2, 2, 73, 241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_73, pr_241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70663 : Nat.Prime 70663 :=
  lucas_cert 70663 3 3 [2, 3, 11777]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11777])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71419 : Nat.Prime 71419 :=
  lucas_cert 71419 2 3 [2, 3, 11903]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11903])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_75913 : Nat.Prime 75913 :=
  lucas_cert 75913 5 3 [2, 2, 2, 3, 3163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78511 : Nat.Prime 78511 :=
  lucas_cert 78511 3 3 [2, 3, 5, 2617]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_2617])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_80929 : Nat.Prime 80929 :=
  lucas_cert 80929 19 3 [2, 2, 2, 2, 2, 3, 3, 281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_92051 : Nat.Prime 92051 :=
  lucas_cert 92051 6 3 [2, 5, 5, 7, 263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_104147 : Nat.Prime 104147 :=
  lucas_cert 104147 2 3 [2, 7, 43, 173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_43, pr_173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_109589 : Nat.Prime 109589 :=
  lucas_cert 109589 2 3 [2, 2, 27397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_27397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_119173 : Nat.Prime 119173 :=
  lucas_cert 119173 2 3 [2, 2, 3, 9931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_9931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_124123 : Nat.Prime 124123 :=
  lucas_cert 124123 2 3 [2, 3, 137, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_137, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_126481 : Nat.Prime 126481 :=
  lucas_cert 126481 14 3 [2, 2, 2, 2, 3, 5, 17, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_17, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_127973 : Nat.Prime 127973 :=
  lucas_cert 127973 2 3 [2, 2, 13, 23, 107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_23, pr_107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_137737 : Nat.Prime 137737 :=
  lucas_cert 137737 5 3 [2, 2, 2, 3, 3, 1913]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_1913])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_146423 : Nat.Prime 146423 :=
  lucas_cert 146423 5 3 [2, 179, 409]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_179, pr_409])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_153511 : Nat.Prime 153511 :=
  lucas_cert 153511 7 3 [2, 3, 5, 7, 17, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_17, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_172213 : Nat.Prime 172213 :=
  lucas_cert 172213 6 3 [2, 2, 3, 113, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_113, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_191459 : Nat.Prime 191459 :=
  lucas_cert 191459 2 3 [2, 29, 3301]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_3301])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_195869 : Nat.Prime 195869 :=
  lucas_cert 195869 2 3 [2, 2, 23, 2129]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_2129])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_214499 : Nat.Prime 214499 :=
  lucas_cert 214499 2 3 [2, 23, 4663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_4663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_216493 : Nat.Prime 216493 :=
  lucas_cert 216493 2 3 [2, 2, 3, 18041]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_18041])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_217697 : Nat.Prime 217697 :=
  lucas_cert 217697 3 3 [2, 2, 2, 2, 2, 6803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_6803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_219647 : Nat.Prime 219647 :=
  lucas_cert 219647 15 3 [2, 7, 29, 541]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_29, pr_541])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_219881 : Nat.Prime 219881 :=
  lucas_cert 219881 3 3 [2, 2, 2, 5, 23, 239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_23, pr_239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_229693 : Nat.Prime 229693 :=
  lucas_cert 229693 2 3 [2, 2, 3, 19141]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_19141])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_232513 : Nat.Prime 232513 :=
  lucas_cert 232513 10 3 [2, 2, 2, 2, 2, 2, 3, 7, 173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_235241 : Nat.Prime 235241 :=
  lucas_cert 235241 3 3 [2, 2, 2, 5, 5881]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5881])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_238451 : Nat.Prime 238451 :=
  lucas_cert 238451 6 3 [2, 5, 5, 19, 251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_19, pr_251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_241321 : Nat.Prime 241321 :=
  lucas_cert 241321 13 3 [2, 2, 2, 3, 5, 2011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_2011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_243473 : Nat.Prime 243473 :=
  lucas_cert 243473 3 3 [2, 2, 2, 2, 15217]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_15217])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_251257 : Nat.Prime 251257 :=
  lucas_cert 251257 7 3 [2, 2, 2, 3, 19, 19, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_19, pr_19, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_307451 : Nat.Prime 307451 :=
  lucas_cert 307451 7 3 [2, 5, 5, 11, 13, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_11, pr_13, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_315059 : Nat.Prime 315059 :=
  lucas_cert 315059 2 3 [2, 19, 8291]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_8291])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_318919 : Nat.Prime 318919 :=
  lucas_cert 318919 6 3 [2, 3, 23, 2311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_2311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_436097 : Nat.Prime 436097 :=
  lucas_cert 436097 3 3 [2, 2, 2, 2, 2, 2, 2, 3407]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3407])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_447001 : Nat.Prime 447001 :=
  lucas_cert 447001 17 3 [2, 2, 2, 3, 5, 5, 5, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_559093 : Nat.Prime 559093 :=
  lucas_cert 559093 2 3 [2, 2, 3, 46591]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_46591])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_582689 : Nat.Prime 582689 :=
  lucas_cert 582689 3 3 [2, 2, 2, 2, 2, 131, 139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_131, pr_139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_606503 : Nat.Prime 606503 :=
  lucas_cert 606503 5 3 [2, 13, 23327]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_23327])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_617189 : Nat.Prime 617189 :=
  lucas_cert 617189 2 3 [2, 2, 11, 13, 13, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_13, pr_13, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_727183 : Nat.Prime 727183 :=
  lucas_cert 727183 3 3 [2, 3, 3, 71, 569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_71, pr_569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_804259 : Nat.Prime 804259 :=
  lucas_cert 804259 2 3 [2, 3, 3, 7, 13, 491]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_13, pr_491])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_857029 : Nat.Prime 857029 :=
  lucas_cert 857029 6 3 [2, 2, 3, 71419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_71419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_878539 : Nat.Prime 878539 :=
  lucas_cert 878539 2 3 [2, 3, 146423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_146423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_984407 : Nat.Prime 984407 :=
  lucas_cert 984407 5 3 [2, 509, 967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_509, pr_967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1050151 : Nat.Prime 1050151 :=
  lucas_cert 1050151 7 3 [2, 3, 5, 5, 7001]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_7001])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1121297 : Nat.Prime 1121297 :=
  lucas_cert 1121297 3 3 [2, 2, 2, 2, 11, 23, 277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_23, pr_277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1372043 : Nat.Prime 1372043 :=
  lucas_cert 1372043 2 3 [2, 7, 23, 4261]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_23, pr_4261])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1406443 : Nat.Prime 1406443 :=
  lucas_cert 1406443 19 3 [2, 3, 29, 59, 137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_29, pr_59, pr_137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1514063 : Nat.Prime 1514063 :=
  lucas_cert 1514063 10 3 [2, 11, 68821]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_68821])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1566953 : Nat.Prime 1566953 :=
  lucas_cert 1566953 3 3 [2, 2, 2, 195869]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_195869])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1652831 : Nat.Prime 1652831 :=
  lucas_cert 1652831 11 3 [2, 5, 197, 839]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_197, pr_839])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1671511 : Nat.Prime 1671511 :=
  lucas_cert 1671511 3 3 [2, 3, 5, 55717]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_55717])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1759049 : Nat.Prime 1759049 :=
  lucas_cert 1759049 3 3 [2, 2, 2, 219881]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_219881])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1805701 : Nat.Prime 1805701 :=
  lucas_cert 1805701 2 3 [2, 2, 3, 5, 5, 13, 463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_13, pr_463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1899901 : Nat.Prime 1899901 :=
  lucas_cert 1899901 10 3 [2, 2, 3, 3, 5, 5, 2111]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_2111])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1973971 : Nat.Prime 1973971 :=
  lucas_cert 1973971 2 3 [2, 3, 3, 3, 3, 5, 2437]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_2437])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2678551 : Nat.Prime 2678551 :=
  lucas_cert 2678551 3 3 [2, 3, 5, 5, 7, 2551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_7, pr_2551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2749447 : Nat.Prime 2749447 :=
  lucas_cert 2749447 3 3 [2, 3, 3, 7, 21821]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_21821])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2934583 : Nat.Prime 2934583 :=
  lucas_cert 2934583 5 3 [2, 3, 7, 107, 653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_107, pr_653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3785651 : Nat.Prime 3785651 :=
  lucas_cert 3785651 7 3 [2, 5, 5, 11, 6883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_11, pr_6883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4220269 : Nat.Prime 4220269 :=
  lucas_cert 4220269 14 3 [2, 2, 3, 13, 13, 2081]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_13, pr_13, pr_2081])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4605409 : Nat.Prime 4605409 :=
  lucas_cert 4605409 17 3 [2, 2, 2, 2, 2, 3, 3, 15991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_15991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4835539 : Nat.Prime 4835539 :=
  lucas_cert 4835539 2 3 [2, 3, 3, 3, 3, 19, 1571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_19, pr_1571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5625773 : Nat.Prime 5625773 :=
  lucas_cert 5625773 2 3 [2, 2, 1406443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1406443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6349531 : Nat.Prime 6349531 :=
  lucas_cert 6349531 3 3 [2, 3, 5, 11, 71, 271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_11, pr_71, pr_271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6876131 : Nat.Prime 6876131 :=
  lucas_cert 6876131 2 3 [2, 5, 43, 15991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_43, pr_15991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7571303 : Nat.Prime 7571303 :=
  lucas_cert 7571303 5 3 [2, 3785651]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_3785651])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9258961 : Nat.Prime 9258961 :=
  lucas_cert 9258961 14 3 [2, 2, 2, 2, 3, 5, 173, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_173, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9520631 : Nat.Prime 9520631 :=
  lucas_cert 9520631 7 3 [2, 5, 7, 43, 3163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_43, pr_3163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10280113 : Nat.Prime 10280113 :=
  lucas_cert 10280113 10 3 [2, 2, 2, 2, 3, 79, 2711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_79, pr_2711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12117571 : Nat.Prime 12117571 :=
  lucas_cert 12117571 2 3 [2, 3, 5, 71, 5689]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_71, pr_5689])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13822297 : Nat.Prime 13822297 :=
  lucas_cert 13822297 5 3 [2, 2, 2, 3, 269, 2141]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_269, pr_2141])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14089529 : Nat.Prime 14089529 :=
  lucas_cert 14089529 3 3 [2, 2, 2, 239, 7369]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_239, pr_7369])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16124599 : Nat.Prime 16124599 :=
  lucas_cert 16124599 3 3 [2, 3, 3, 7, 127973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_127973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16384237 : Nat.Prime 16384237 :=
  lucas_cert 16384237 2 3 [2, 2, 3, 11, 124123]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_124123])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19259281 : Nat.Prime 19259281 :=
  lucas_cert 19259281 13 4 [2, 2, 2, 2, 3, 3, 5, 23, 1163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_23, pr_1163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19833973 : Nat.Prime 19833973 :=
  lucas_cert 19833973 2 4 [2, 2, 3, 1652831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1652831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19959223 : Nat.Prime 19959223 :=
  lucas_cert 19959223 3 4 [2, 3, 73, 45569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_73, pr_45569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20877497 : Nat.Prime 20877497 :=
  lucas_cert 20877497 3 4 [2, 2, 2, 17, 153511]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_153511])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22234379 : Nat.Prime 22234379 :=
  lucas_cert 22234379 2 4 [2, 31, 61, 5879]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_31, pr_61, pr_5879])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22271393 : Nat.Prime 22271393 :=
  lucas_cert 22271393 3 4 [2, 2, 2, 2, 2, 11, 13, 31, 157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_11, pr_13, pr_31, pr_157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24656971 : Nat.Prime 24656971 :=
  lucas_cert 24656971 10 4 [2, 3, 5, 13, 17, 3719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_13, pr_17, pr_3719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30252863 : Nat.Prime 30252863 :=
  lucas_cert 30252863 5 4 [2, 947, 15973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_947, pr_15973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32873221 : Nat.Prime 32873221 :=
  lucas_cert 32873221 6 4 [2, 2, 3, 3, 5, 181, 1009]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_181, pr_1009])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40534849 : Nat.Prime 40534849 :=
  lucas_cert 40534849 7 4 [2, 2, 2, 2, 2, 2, 3, 3, 70373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_70373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_47837851 : Nat.Prime 47837851 :=
  lucas_cert 47837851 2 4 [2, 3, 5, 5, 318919]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_318919])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51397399 : Nat.Prime 51397399 :=
  lucas_cert 51397399 3 4 [2, 3, 3, 13, 219647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_219647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_56498317 : Nat.Prime 56498317 :=
  lucas_cert 56498317 5 4 [2, 2, 3, 7, 461, 1459]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_461, pr_1459])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_64095791 : Nat.Prime 64095791 :=
  lucas_cert 64095791 7 4 [2, 5, 11, 582689]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_582689])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70431197 : Nat.Prime 70431197 :=
  lucas_cert 70431197 2 4 [2, 2, 11, 11, 11, 13229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_11, pr_11, pr_13229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78610603 : Nat.Prime 78610603 :=
  lucas_cert 78610603 2 4 [2, 3, 7, 7, 47, 5689]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_47, pr_5689])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78642433 : Nat.Prime 78642433 :=
  lucas_cert 78642433 15 4 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 29, 107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_11, pr_29, pr_107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_98305423 : Nat.Prime 98305423 :=
  lucas_cert 98305423 6 4 [2, 3, 16384237]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_16384237])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_101592497 : Nat.Prime 101592497 :=
  lucas_cert 101592497 3 4 [2, 2, 2, 2, 6349531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_6349531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_103418899 : Nat.Prime 103418899 :=
  lucas_cert 103418899 2 4 [2, 3, 11, 1566953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_1566953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106675511 : Nat.Prime 106675511 :=
  lucas_cert 106675511 13 4 [2, 5, 17, 587, 1069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_587, pr_1069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_114823243 : Nat.Prime 114823243 :=
  lucas_cert 114823243 3 4 [2, 3, 3, 271, 23539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_271, pr_23539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_133628359 : Nat.Prime 133628359 :=
  lucas_cert 133628359 3 4 [2, 3, 22271393]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_22271393])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_137114819 : Nat.Prime 137114819 :=
  lucas_cert 137114819 2 4 [2, 131, 577, 907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_131, pr_577, pr_907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_171895777 : Nat.Prime 171895777 :=
  lucas_cert 171895777 5 4 [2, 2, 2, 2, 2, 3, 13, 137737]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_13, pr_137737])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_196853879 : Nat.Prime 196853879 :=
  lucas_cert 196853879 19 4 [2, 13, 7571303]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_7571303])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_247446349 : Nat.Prime 247446349 :=
  lucas_cert 247446349 2 4 [2, 2, 3, 19, 73, 14867]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_19, pr_73, pr_14867])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_261936473 : Nat.Prime 261936473 :=
  lucas_cert 261936473 3 4 [2, 2, 2, 7, 97, 48221]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_97, pr_48221])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_299008537 : Nat.Prime 299008537 :=
  lucas_cert 299008537 10 4 [2, 2, 2, 3, 541, 23029]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_541, pr_23029])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_326562679 : Nat.Prime 326562679 :=
  lucas_cert 326562679 3 4 [2, 3, 3, 3, 3, 13, 29, 5347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_13, pr_29, pr_5347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_386990377 : Nat.Prime 386990377 :=
  lucas_cert 386990377 5 4 [2, 2, 2, 3, 16124599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_16124599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_446424961 : Nat.Prime 446424961 :=
  lucas_cert 446424961 7 4 [2, 2, 2, 2, 2, 2, 2, 3, 5, 232513]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_232513])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_628152647 : Nat.Prime 628152647 :=
  lucas_cert 628152647 5 4 [2, 11, 1319, 21647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_1319, pr_21647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_631568963 : Nat.Prime 631568963 :=
  lucas_cert 631568963 2 4 [2, 1297, 243473]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_1297, pr_243473])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_880352857 : Nat.Prime 880352857 :=
  lucas_cert 880352857 5 4 [2, 2, 2, 3, 3, 71, 172213]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_71, pr_172213])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1308697669 : Nat.Prime 1308697669 :=
  lucas_cert 1308697669 2 4 [2, 2, 3, 3, 3, 12117571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_12117571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1326357793 : Nat.Prime 1326357793 :=
  lucas_cert 1326357793 5 4 [2, 2, 2, 2, 2, 3, 3, 4605409]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_4605409])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1440990623 : Nat.Prime 1440990623 :=
  lucas_cert 1440990623 5 4 [2, 149, 4835539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_149, pr_4835539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1864393463 : Nat.Prime 1864393463 :=
  lucas_cert 1864393463 5 4 [2, 47, 19833973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_47, pr_19833973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2328563701 : Nat.Prime 2328563701 :=
  lucas_cert 2328563701 2 4 [2, 2, 3, 3, 3, 3, 5, 5, 23, 29, 431]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_5, pr_23, pr_29, pr_431])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2486265371 : Nat.Prime 2486265371 :=
  lucas_cert 2486265371 6 4 [2, 5, 283, 878539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_283, pr_878539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2630564623 : Nat.Prime 2630564623 :=
  lucas_cert 2630564623 11 4 [2, 3, 3, 7, 20877497]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_20877497])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5076240679 : Nat.Prime 5076240679 :=
  lucas_cert 5076240679 3 5 [2, 3, 3, 3, 3, 19, 29, 29, 37, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_19, pr_29, pr_29, pr_37, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5203536083 : Nat.Prime 5203536083 :=
  lucas_cert 5203536083 5 5 [2, 281, 9258961]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_281, pr_9258961])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5325712219 : Nat.Prime 5325712219 :=
  lucas_cert 5325712219 2 5 [2, 3, 3, 317, 601, 1553]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_317, pr_601, pr_1553])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5682733879 : Nat.Prime 5682733879 :=
  lucas_cert 5682733879 3 5 [2, 3, 23, 1051, 39181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_1051, pr_39181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8813737453 : Nat.Prime 8813737453 :=
  lucas_cert 8813737453 6 5 [2, 2, 3, 13, 56498317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_13, pr_56498317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10061955341 : Nat.Prime 10061955341 :=
  lucas_cert 10061955341 2 5 [2, 2, 5, 2311, 217697]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_2311, pr_217697])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13248149407 : Nat.Prime 13248149407 :=
  lucas_cert 13248149407 3 5 [2, 3, 2243, 984407]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2243, pr_984407])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15242475217 : Nat.Prime 15242475217 :=
  lucas_cert 15242475217 11 5 [2, 2, 2, 2, 3, 53, 271, 22109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_53, pr_271, pr_22109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15762348731 : Nat.Prime 15762348731 :=
  lucas_cert 15762348731 2 5 [2, 5, 23, 41, 1671511]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_23, pr_41, pr_1671511])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17628825439 : Nat.Prime 17628825439 :=
  lucas_cert 17628825439 6 5 [2, 3, 3, 7, 313, 447001]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_313, pr_447001])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18023719939 : Nat.Prime 18023719939 :=
  lucas_cert 18023719939 2 5 [2, 3, 7, 5653, 75913]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_5653, pr_75913])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24322678531 : Nat.Prime 24322678531 :=
  lucas_cert 24322678531 13 5 [2, 3, 5, 37, 103, 229, 929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_37, pr_103, pr_229, pr_929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24680667421 : Nat.Prime 24680667421 :=
  lucas_cert 24680667421 2 5 [2, 2, 3, 3, 5, 137114819]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_137114819])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26441864899 : Nat.Prime 26441864899 :=
  lucas_cert 26441864899 2 5 [2, 3, 34843, 126481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_34843, pr_126481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39399873229 : Nat.Prime 39399873229 :=
  lucas_cert 39399873229 6 5 [2, 2, 3, 3, 3, 3, 3, 40534849]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_40534849])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_56688613327 : Nat.Prime 56688613327 :=
  lucas_cert 56688613327 3 5 [2, 3, 3, 31, 101592497]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_31, pr_101592497])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65911365493 : Nat.Prime 65911365493 :=
  lucas_cert 65911365493 2 5 [2, 2, 3, 7, 7, 59, 1899901]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_7, pr_59, pr_1899901])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68492481833 : Nat.Prime 68492481833 :=
  lucas_cert 68492481833 3 5 [2, 2, 2, 283, 30252863]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_283, pr_30252863])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68648863061 : Nat.Prime 68648863061 :=
  lucas_cert 68648863061 2 5 [2, 2, 5, 89, 2753, 14009]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_89, pr_2753, pr_14009])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106451721241 : Nat.Prime 106451721241 :=
  lucas_cert 106451721241 7 5 [2, 2, 2, 3, 5, 1103, 804259]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_1103, pr_804259])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_145936071187 : Nat.Prime 145936071187 :=
  lucas_cert 145936071187 2 5 [2, 3, 24322678531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_24322678531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_146953205551 : Nat.Prime 146953205551 :=
  lucas_cert 146953205551 3 5 [2, 3, 3, 5, 5, 326562679]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_326562679])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_154803733589 : Nat.Prime 154803733589 :=
  lucas_cert 154803733589 2 5 [2, 2, 7, 277, 19959223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_277, pr_19959223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_170464833767 : Nat.Prime 170464833767 :=
  lucas_cert 170464833767 5 5 [2, 8291, 10280113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_8291, pr_10280113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_183113394257 : Nat.Prime 183113394257 :=
  lucas_cert 183113394257 3 5 [2, 2, 2, 2, 13, 880352857]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_13, pr_880352857])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_283722277159 : Nat.Prime 283722277159 :=
  lucas_cert 283722277159 6 5 [2, 3, 3, 15762348731]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_15762348731])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_301852494061 : Nat.Prime 301852494061 :=
  lucas_cert 301852494061 2 5 [2, 2, 3, 5, 13, 386990377]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_13, pr_386990377])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_351856975891 : Nat.Prime 351856975891 :=
  lucas_cert 351856975891 10 5 [2, 3, 5, 7, 7, 17, 1087, 12953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_7, pr_17, pr_1087, pr_12953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_369054083513 : Nat.Prime 369054083513 :=
  lucas_cert 369054083513 3 5 [2, 2, 2, 17, 643, 4220269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_643, pr_4220269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_484600117901 : Nat.Prime 484600117901 :=
  lucas_cert 484600117901 2 5 [2, 2, 5, 5, 509, 9520631]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_509, pr_9520631])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_493649414941 : Nat.Prime 493649414941 :=
  lucas_cert 493649414941 6 5 [2, 2, 3, 5, 11, 13267, 56377]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_11, pr_13267, pr_56377])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_514358511967 : Nat.Prime 514358511967 :=
  lucas_cert 514358511967 3 5 [2, 3, 3, 3, 3, 13, 1931, 126481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_13, pr_1931, pr_126481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_592096352443 : Nat.Prime 592096352443 :=
  lucas_cert 592096352443 2 5 [2, 3, 7, 19, 13921, 53299]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_19, pr_13921, pr_53299])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_609216967367 : Nat.Prime 609216967367 :=
  lucas_cert 609216967367 5 5 [2, 7, 7, 7, 17, 19, 2749447]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_7, pr_17, pr_19, pr_2749447])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_764248624543 : Nat.Prime 764248624543 :=
  lucas_cert 764248624543 3 5 [2, 3, 3, 13, 19, 171895777]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_19, pr_171895777])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5191723315841 : Nat.Prime 5191723315841 :=
  lucas_cert 5191723315841 3 6 [2, 2, 2, 2, 2, 2, 2, 5, 35317, 229693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_35317, pr_229693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11308640419211 : Nat.Prime 11308640419211 :=
  lucas_cert 11308640419211 2 6 [2, 5, 199, 5682733879]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_199, pr_5682733879])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13572264529177 : Nat.Prime 13572264529177 :=
  lucas_cert 13572264529177 5 6 [2, 2, 2, 3, 37, 263, 3527, 16477]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_37, pr_263, pr_3527, pr_16477])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25792643401363 : Nat.Prime 25792643401363 :=
  lucas_cert 25792643401363 3 6 [2, 3, 3, 67, 277, 4703, 16417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_67, pr_277, pr_4703, pr_16417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33532316861411 : Nat.Prime 33532316861411 :=
  lucas_cert 33532316861411 6 6 [2, 5, 3079, 10457, 104147]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_3079, pr_10457, pr_104147])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37239639534523 : Nat.Prime 37239639534523 :=
  lucas_cert 37239639534523 3 6 [2, 3, 3, 3, 31, 101, 257, 857029]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_31, pr_101, pr_257, pr_857029])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38174238830803 : Nat.Prime 38174238830803 :=
  lucas_cert 38174238830803 3 6 [2, 3, 353, 18023719939]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_353, pr_18023719939])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39525665051893 : Nat.Prime 39525665051893 :=
  lucas_cert 39525665051893 2 6 [2, 2, 3, 157, 157, 133628359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_157, pr_157, pr_133628359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43410591982613 : Nat.Prime 43410591982613 :=
  lucas_cert 43410591982613 2 6 [2, 2, 59, 101, 23197, 78511]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_59, pr_101, pr_23197, pr_78511])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_56411628646189 : Nat.Prime 56411628646189 :=
  lucas_cert 56411628646189 2 6 [2, 2, 3, 23, 47, 773, 5625773]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_23, pr_47, pr_773, pr_5625773])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67535788803713 : Nat.Prime 67535788803713 :=
  lucas_cert 67535788803713 3 6 [2, 2, 2, 2, 2, 2, 2, 283, 1864393463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_283, pr_1864393463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_436199348634773 : Nat.Prime 436199348634773 :=
  lucas_cert 436199348634773 2 7 [2, 2, 179, 609216967367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_179, pr_609216967367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_535006138814359 : Nat.Prime 535006138814359 :=
  lucas_cert 535006138814359 3 7 [2, 3, 149, 257, 2328563701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_149, pr_257, pr_2328563701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_564116286461891 : Nat.Prime 564116286461891 :=
  lucas_cert 564116286461891 2 7 [2, 5, 56411628646189]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_56411628646189])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_690425252357051 : Nat.Prime 690425252357051 :=
  lucas_cert 690425252357051 2 7 [2, 5, 5, 7, 17, 443, 261936473]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_17, pr_443, pr_261936473])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1826023859810107 : Nat.Prime 1826023859810107 :=
  lucas_cert 1826023859810107 2 7 [2, 3, 11, 19, 59, 24680667421]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_19, pr_59, pr_24680667421])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7181151156516637 : Nat.Prime 7181151156516637 :=
  lucas_cert 7181151156516637 2 7 [2, 2, 3, 3, 3, 13, 199, 401, 64095791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_13, pr_199, pr_401, pr_64095791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8047756046738641 : Nat.Prime 8047756046738641 :=
  lucas_cert 8047756046738641 22 7 [2, 2, 2, 2, 3, 5, 33532316861411]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_33532316861411])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29261114397558193 : Nat.Prime 29261114397558193 :=
  lucas_cert 29261114397558193 5 7 [2, 2, 2, 2, 3, 17, 79, 251, 263, 6876131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_17, pr_79, pr_251, pr_263, pr_6876131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29457403856038493 : Nat.Prime 29457403856038493 :=
  lucas_cert 29457403856038493 2 7 [2, 2, 29, 191459, 1326357793]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_29, pr_191459, pr_1326357793])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58852973828398843 : Nat.Prime 58852973828398843 :=
  lucas_cert 58852973828398843 3 7 [2, 3, 3, 21121, 154803733589]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_21121, pr_154803733589])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_115417966565804897 : Nat.Prime 115417966565804897 :=
  lucas_cert 115417966565804897 3 8 [2, 2, 2, 2, 2, 7, 271, 4259, 446424961]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_271, pr_4259, pr_446424961])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_125543432013716797 : Nat.Prime 125543432013716797 :=
  lucas_cert 125543432013716797 2 8 [2, 2, 3, 241, 43410591982613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_241, pr_43410591982613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_285054211381848373 : Nat.Prime 285054211381848373 :=
  lucas_cert 285054211381848373 2 8 [2, 2, 3, 3, 41, 307451, 628152647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_41, pr_307451, pr_628152647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_425737246857625907 : Nat.Prime 425737246857625907 :=
  lucas_cert 425737246857625907 2 8 [2, 7, 751, 30941, 1308697669]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_751, pr_30941, pr_1308697669])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_571745977638173413 : Nat.Prime 571745977638173413 :=
  lucas_cert 571745977638173413 2 8 [2, 2, 3, 43, 14089529, 78642433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_43, pr_14089529, pr_78642433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1048137695531001419 : Nat.Prime 1048137695531001419 :=
  lucas_cert 1048137695531001419 2 8 [2, 7, 41, 1826023859810107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_41, pr_1826023859810107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13996313605757945771 : Nat.Prime 13996313605757945771 :=
  lucas_cert 13996313605757945771 2 8 [2, 5, 7, 11, 1372043, 13248149407]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_11, pr_1372043, pr_13248149407])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15493068035006290427 : Nat.Prime 15493068035006290427 :=
  lucas_cert 15493068035006290427 2 8 [2, 223, 6691, 5191723315841]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_223, pr_6691, pr_5191723315841])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25777337511949012037 : Nat.Prime 25777337511949012037 :=
  lucas_cert 25777337511949012037 2 9 [2, 2, 389, 241321, 68648863061]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_389, pr_241321, pr_68648863061])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33518801182398596443 : Nat.Prime 33518801182398596443 :=
  lucas_cert 33518801182398596443 3 9 [2, 3, 3, 3, 3, 7, 7, 68917, 109589, 559093]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_7, pr_7, pr_68917, pr_109589, pr_559093])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_69241276070098781959 : Nat.Prime 69241276070098781959 :=
  lucas_cert 69241276070098781959 3 9 [2, 3, 3, 23, 29, 20327, 283722277159]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_23, pr_29, pr_20327, pr_283722277159])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_178230287214063289511 : Nat.Prime 178230287214063289511 :=
  lucas_cert 178230287214063289511 11 9 [2, 5, 251, 235241, 301852494061]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_251, pr_235241, pr_301852494061])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_200371782507468343957 : Nat.Prime 200371782507468343957 :=
  lucas_cert 200371782507468343957 2 9 [2, 2, 3, 3, 40429, 2678551, 51397399]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_40429, pr_2678551, pr_51397399])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_278228137477819472309 : Nat.Prime 278228137477819472309 :=
  lucas_cert 278228137477819472309 2 9 [2, 2, 2630564623, 26441864899]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2630564623, pr_26441864899])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_518144156602508243009 : Nat.Prime 518144156602508243009 :=
  lucas_cert 518144156602508243009 3 9 [2, 2, 2, 2, 2, 2, 257, 797, 39525665051893]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_257, pr_797, pr_39525665051893])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1198437602002940544163 : Nat.Prime 1198437602002940544163 :=
  lucas_cert 1198437602002940544163 2 9 [2, 3, 37, 43, 125543432013716797]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_37, pr_43, pr_125543432013716797])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1425581775963810620189 : Nat.Prime 1425581775963810620189 :=
  lucas_cert 1425581775963810620189 2 9 [2, 2, 11, 167, 281, 690425252357051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_167, pr_281, pr_690425252357051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2010436864079881533551 : Nat.Prime 2010436864079881533551 :=
  lucas_cert 2010436864079881533551 13 9 [2, 5, 5, 23, 521, 50909, 65911365493]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_23, pr_521, pr_50909, pr_65911365493])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2851163551927621240379 : Nat.Prime 2851163551927621240379 :=
  lucas_cert 2851163551927621240379 2 9 [2, 1425581775963810620189]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_1425581775963810620189])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4384198955124524473801 : Nat.Prime 4384198955124524473801 :=
  lucas_cert 4384198955124524473801 13 9 [2, 2, 2, 3, 5, 5, 12953, 564116286461891]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_12953, pr_564116286461891])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4635260015873357770993 : Nat.Prime 4635260015873357770993 :=
  lucas_cert 4635260015873357770993 5 9 [2, 2, 2, 2, 3, 3, 101, 271, 6899, 170464833767]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_101, pr_271, pr_6899, pr_170464833767])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14780386905396001067359 : Nat.Prime 14780386905396001067359 :=
  lucas_cert 14780386905396001067359 6 10 [2, 3, 3, 53, 15493068035006290427]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_53, pr_15493068035006290427])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15972603400715763525533 : Nat.Prime 15972603400715763525533 :=
  lucas_cert 15972603400715763525533 2 10 [2, 2, 1805701, 19259281, 114823243]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1805701, pr_19259281, pr_114823243])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23436039308327890533011 : Nat.Prime 23436039308327890533011 :=
  lucas_cert 23436039308327890533011 6 10 [2, 5, 89, 233, 617189, 183113394257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_89, pr_233, pr_617189, pr_183113394257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43841989551245244738011 : Nat.Prime 43841989551245244738011 :=
  lucas_cert 43841989551245244738011 2 10 [2, 5, 4384198955124524473801]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_4384198955124524473801])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61676882198695257501367 : Nat.Prime 61676882198695257501367 :=
  lucas_cert 61676882198695257501367 5 10 [2, 3, 3, 251, 1901, 7181151156516637]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_251, pr_1901, pr_7181151156516637])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_85808131026940406894081 : Nat.Prime 85808131026940406894081 :=
  lucas_cert 85808131026940406894081 3 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 33518801182398596443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_33518801182398596443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_154349221633730687224033 : Nat.Prime 154349221633730687224033 :=
  lucas_cert 154349221633730687224033 5 10 [2, 2, 2, 2, 2, 3, 17, 1607, 58852973828398843]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_17, pr_1607, pr_58852973828398843])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_424255915796187428893811 : Nat.Prime 424255915796187428893811 :=
  lucas_cert 424255915796187428893811 7 10 [2, 5, 13, 269, 32873221, 369054083513]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_269, pr_32873221, pr_369054083513])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1155685395246619182673033 : Nat.Prime 1155685395246619182673033 :=
  lucas_cert 1155685395246619182673033 5 10 [2, 2, 2, 3, 3, 19, 19, 47, 67, 257, 439, 119173, 1050151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_19, pr_19, pr_47, pr_67, pr_257, pr_439, pr_119173, pr_1050151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1511103107581937986112879 : Nat.Prime 1511103107581937986112879 :=
  lucas_cert 1511103107581937986112879 11 11 [2, 7, 247446349, 436199348634773]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_247446349, pr_436199348634773])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12070396178249893039969681 : Nat.Prime 12070396178249893039969681 :=
  lucas_cert 12070396178249893039969681 13 11 [2, 2, 2, 2, 3, 5, 251, 200371782507468343957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_251, pr_200371782507468343957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40122362455616221971122353 : Nat.Prime 40122362455616221971122353 :=
  lucas_cert 40122362455616221971122353 13 11 [2, 2, 2, 2, 3, 7, 127, 293, 1193, 5449, 493649414941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_127, pr_293, pr_1193, pr_5449, pr_493649414941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_120226360536848498024035943 : Nat.Prime 120226360536848498024035943 :=
  lucas_cert 120226360536848498024035943 5 11 [2, 37, 53, 263, 196853879, 592096352443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_37, pr_53, pr_263, pr_196853879, pr_592096352443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_202251981553113810728084071 : Nat.Prime 202251981553113810728084071 :=
  lucas_cert 202251981553113810728084071 3 11 [2, 3, 5, 11, 31, 149, 691, 251257, 764248624543]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_11, pr_31, pr_149, pr_691, pr_251257, pr_764248624543])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5143794978208916904728240117 : Nat.Prime 5143794978208916904728240117 :=
  lucas_cert 5143794978208916904728240117 3 12 [2, 2, 23, 37, 1511103107581937986112879]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_37, pr_1511103107581937986112879])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_85413737032617366782660493961 : Nat.Prime 85413737032617366782660493961 :=
  lucas_cert 85413737032617366782660493961 7 13 [2, 2, 2, 3, 5, 263, 271, 17467, 571745977638173413]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_263, pr_271, pr_17467, pr_571745977638173413])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_180442244586967378942555625699 : Nat.Prime 180442244586967378942555625699 :=
  lucas_cert 180442244586967378942555625699 2 13 [2, 13, 13, 19, 1901, 14780386905396001067359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_13, pr_19, pr_1901, pr_14780386905396001067359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_258642397682386324202806329643 : Nat.Prime 258642397682386324202806329643 :=
  lucas_cert 258642397682386324202806329643 2 13 [2, 3, 73, 13469, 43841989551245244738011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_73, pr_13469, pr_43841989551245244738011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1561512307516024940642967698779 : Nat.Prime 1561512307516024940642967698779 :=
  lucas_cert 1561512307516024940642967698779 2 13 [2, 3, 13, 13, 216493, 2934583, 24656971, 98305423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_13, pr_216493, pr_2934583, pr_24656971, pr_98305423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_770331882906061372919508154795663 : Nat.Prime 770331882906061372919508154795663 :=
  lucas_cert 770331882906061372919508154795663 12 14 [2, 3, 23, 3677, 5325712219, 285054211381848373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_3677, pr_5325712219, pr_285054211381848373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_790213628135575388966168143142483 : Nat.Prime 790213628135575388966168143142483 :=
  lucas_cert 790213628135575388966168143142483 2 14 [2, 70431197, 146953205551, 38174238830803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_70431197, pr_146953205551, pr_38174238830803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13453890779540632945331892129844577 : Nat.Prime 13453890779540632945331892129844577 :=
  lucas_cert 13453890779540632945331892129844577 3 15 [2, 2, 2, 2, 2, 17, 293, 26861, 106675511, 29457403856038493]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_17, pr_293, pr_26861, pr_106675511, pr_29457403856038493])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41814936232388402504405968610054137 : Nat.Prime 41814936232388402504405968610054137 :=
  lucas_cert 41814936232388402504405968610054137 5 15 [2, 2, 2, 3, 3, 484600117901, 1198437602002940544163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_484600117901, pr_1198437602002940544163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_167553393621084508180871720014384259 : Nat.Prime 167553393621084508180871720014384259 :=
  lucas_cert 167553393621084508180871720014384259 2 15 [2, 13, 4127, 1561512307516024940642967698779]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_4127, pr_1561512307516024940642967698779])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_383725126655170964501315730676446647 : Nat.Prime 383725126655170964501315730676446647 :=
  lucas_cert 383725126655170964501315730676446647 5 15 [2, 13, 103, 263, 1021, 22769, 23436039308327890533011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_103, pr_263, pr_1021, pr_22769, pr_23436039308327890533011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_553257939931590624501532668312914957 : Nat.Prime 553257939931590624501532668312914957 :=
  lucas_cert 553257939931590624501532668312914957 2 15 [2, 2, 7, 47, 47, 78610603, 10061955341, 11308640419211]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_47, pr_47, pr_78610603, pr_10061955341, pr_11308640419211])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31133636305610209482201109050392404721 : Nat.Prime 31133636305610209482201109050392404721 :=
  lucas_cert 31133636305610209482201109050392404721 3 16 [2, 2, 2, 2, 5, 167, 277, 2971, 351856975891, 8047756046738641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_167, pr_277, pr_2971, pr_351856975891, pr_8047756046738641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_374550598501810936581776630096313181393 : Nat.Prime 374550598501810936581776630096313181393 :=
  lucas_cert 374550598501810936581776630096313181393 5 17 [2, 2, 2, 2, 3, 7, 257, 3433, 6247, 202251981553113810728084071]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_257, pr_3433, pr_6247, pr_202251981553113810728084071])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1453023029482044854944519555964740294049 : Nat.Prime 1453023029482044854944519555964740294049 :=
  lucas_cert 1453023029482044854944519555964740294049 3 17 [2, 2, 2, 2, 2, 271, 167553393621084508180871720014384259]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_271, pr_167553393621084508180871720014384259])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6955979459776540052280934851589652278783 : Nat.Prime 6955979459776540052280934851589652278783 :=
  lucas_cert 6955979459776540052280934851589652278783 5 17 [2, 3, 229, 277, 70663, 258642397682386324202806329643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_229, pr_277, pr_70663, pr_258642397682386324202806329643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_762551893101410166019390283047520363896913 : Nat.Prime 762551893101410166019390283047520363896913 :=
  lucas_cert 762551893101410166019390283047520363896913 3 18 [2, 2, 2, 2, 7, 293, 1223, 31607, 299008537, 2010436864079881533551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_293, pr_1223, pr_31607, pr_299008537, pr_2010436864079881533551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4000659204579114753312310878847043394855313 : Nat.Prime 4000659204579114753312310878847043394855313 :=
  lucas_cert 4000659204579114753312310878847043394855313 5 18 [2, 2, 2, 2, 3, 3, 3, 11, 257, 947, 40499, 85413737032617366782660493961]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_11, pr_257, pr_947, pr_40499, pr_85413737032617366782660493961])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_88933936781827038585290501052663704749595737 : Nat.Prime 88933936781827038585290501052663704749595737 :=
  lucas_cert 88933936781827038585290501052663704749595737 5 19 [2, 2, 2, 3, 3, 3, 25777337511949012037, 15972603400715763525533]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_25777337511949012037, pr_15972603400715763525533])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_146015998229939627978883160681418486308944251 : Nat.Prime 146015998229939627978883160681418486308944251 :=
  lucas_cert 146015998229939627978883160681418486308944251 2 19 [2, 5, 5, 5, 2003, 56688613327, 5143794978208916904728240117]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_2003, pr_56688613327, pr_5143794978208916904728240117])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1013209822322661888476231007317416164331391679229 : Nat.Prime 1013209822322661888476231007317416164331391679229 :=
  lucas_cert 1013209822322661888476231007317416164331391679229 6 20 [2, 2, 3, 3, 3, 1579, 69241276070098781959, 85808131026940406894081]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_1579, pr_69241276070098781959, pr_85808131026940406894081])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_450122470065779747569067591270642666322821996987747 : Nat.Prime 450122470065779747569067591270642666322821996987747 :=
  lucas_cert 450122470065779747569067591270642666322821996987747 2 22 [2, 7, 13, 29401, 106451721241, 790213628135575388966168143142483]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13, pr_29401, pr_106451721241, pr_790213628135575388966168143142483])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_192885174091227010763880464843388499197750316600779431 : Nat.Prime 192885174091227010763880464843388499197750316600779431 :=
  lucas_cert 192885174091227010763880464843388499197750316600779431 13 23 [2, 5, 9601, 631568963, 17628825439, 180442244586967378942555625699]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_9601, pr_631568963, pr_17628825439, pr_180442244586967378942555625699])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_289032286755051820954283562071395404701830115983581457 : Nat.Prime 289032286755051820954283562071395404701830115983581457 :=
  lucas_cert 289032286755051820954283562071395404701830115983581457 5 23 [2, 2, 2, 2, 3, 3, 7, 283, 1013209822322661888476231007317416164331391679229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_283, pr_1013209822322661888476231007317416164331391679229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1161625406204540347970098063703363946902736086742697099 : Nat.Prime 1161625406204540347970098063703363946902736086742697099 :=
  lucas_cert 1161625406204540347970098063703363946902736086742697099 3 23 [2, 3, 13, 43, 263, 421, 39399873229, 514358511967, 154349221633730687224033]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_43, pr_263, pr_421, pr_39399873229, pr_514358511967, pr_154349221633730687224033])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15240167076536751024694444599422873325979053977669207503 : Nat.Prime 15240167076536751024694444599422873325979053977669207503 :=
  lucas_cert 15240167076536751024694444599422873325979053977669207503 3 23 [2, 3, 43, 523, 1973971, 103418899, 553257939931590624501532668312914957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_43, pr_523, pr_1973971, pr_103418899, pr_553257939931590624501532668312914957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_568465986304507338847700923557190733158632425880034517209 : Nat.Prime 568465986304507338847700923557190733158632425880034517209 :=
  lucas_cert 568465986304507338847700923557190733158632425880034517209 13 24 [2, 2, 2, 3, 3, 7, 137, 457, 63199, 47837851, 425737246857625907, 13996313605757945771]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_137, pr_457, pr_63199, pr_47837851, pr_425737246857625907, pr_13996313605757945771])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_745280352191786358209397071708329198285057832384965565161 : Nat.Prime 745280352191786358209397071708329198285057832384965565161 :=
  lucas_cert 745280352191786358209397071708329198285057832384965565161 11 24 [2, 2, 2, 3, 5, 7, 251, 269, 1297, 2029, 5531, 22234379, 145936071187, 278228137477819472309]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_251, pr_269, pr_1297, pr_2029, pr_5531, pr_22234379, pr_145936071187, pr_278228137477819472309])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1498334534147365637034212866579536294255395465722849561378133 : Nat.Prime 1498334534147365637034212866579536294255395465722849561378133 :=
  lucas_cert 1498334534147365637034212866579536294255395465722849561378133 2 25 [2, 2, 263, 32497, 1048137695531001419, 41814936232388402504405968610054137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_263, pr_32497, pr_1048137695531001419, pr_41814936232388402504405968610054137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_396645227028138890415611220710757921643910743103031701971222447 : Nat.Prime 396645227028138890415611220710757921643910743103031701971222447 :=
  lucas_cert 396645227028138890415611220710757921643910743103031701971222447 3 26 [2, 3, 3, 13, 89, 293, 337, 192885174091227010763880464843388499197750316600779431]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_89, pr_293, pr_337, pr_192885174091227010763880464843388499197750316600779431])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3138280009399679017344631051542622769205877134953845128202334345822857 : Nat.Prime 3138280009399679017344631051542622769205877134953845128202334345822857 :=
  lucas_cert 3138280009399679017344631051542622769205877134953845128202334345822857 11 29 [2, 2, 2, 3, 277, 315059, 1498334534147365637034212866579536294255395465722849561378133]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_277, pr_315059, pr_1498334534147365637034212866579536294255395465722849561378133])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5058345723951854688505665428846313806490903121677364358901199128608233 : Nat.Prime 5058345723951854688505665428846313806490903121677364358901199128608233 :=
  lucas_cert 5058345723951854688505665428846313806490903121677364358901199128608233 15 29 [2, 2, 2, 3, 3, 23, 47, 251, 2029, 606503, 1440990623, 146015998229939627978883160681418486308944251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_23, pr_47, pr_251, pr_2029, pr_606503, pr_1440990623, pr_146015998229939627978883160681418486308944251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23579543011798993222850893929565870383844167873851502677311057483194673 : Nat.Prime 23579543011798993222850893929565870383844167873851502677311057483194673 :=
  lucas_cert 23579543011798993222850893929565870383844167873851502677311057483194673 5 30 [2, 2, 2, 2, 3, 283, 2749, 20707, 67547, 5076240679, 88933936781827038585290501052663704749595737]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_283, pr_2749, pr_20707, pr_67547, pr_5076240679, pr_88933936781827038585290501052663704749595737])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_87284905765345803271973974704721461974939706536426506321457765011277461 : Nat.Prime 87284905765345803271973974704721461974939706536426506321457765011277461 :=
  lucas_cert 87284905765345803271973974704721461974939706536426506321457765011277461 2 30 [2, 2, 3, 3, 5, 263, 68777, 1759049, 15240167076536751024694444599422873325979053977669207503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_263, pr_68777, pr_1759049, pr_15240167076536751024694444599422873325979053977669207503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_248927757868131890277330541567820045256364273970773286542188386932989391 : Nat.Prime 248927757868131890277330541567820045256364273970773286542188386932989391 :=
  lucas_cert 248927757868131890277330541567820045256364273970773286542188386932989391 7 30 [2, 3, 5, 271, 214499, 436097, 727183, 450122470065779747569067591270642666322821996987747]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_271, pr_214499, pr_436097, pr_727183, pr_450122470065779747569067591270642666322821996987747])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_442079688503172860176607217752424068059658864615965341384647107224486419 : Nat.Prime 442079688503172860176607217752424068059658864615965341384647107224486419 :=
  lucas_cert 442079688503172860176607217752424068059658864615965341384647107224486419 6 30 [2, 157, 281, 8813737453, 568465986304507338847700923557190733158632425880034517209]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_157, pr_281, pr_8813737453, pr_568465986304507338847700923557190733158632425880034517209])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68625988504811774259364670661552948915363901845035416371912463477873783063 : Nat.Prime 68625988504811774259364670661552948915363901845035416371912463477873783063 :=
  lucas_cert 68625988504811774259364670661552948915363901845035416371912463477873783063 3 31 [2, 3, 11, 103, 269, 487, 23173, 1514063, 2851163551927621240379, 770331882906061372919508154795663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_103, pr_269, pr_487, pr_23173, pr_1514063, pr_2851163551927621240379, pr_770331882906061372919508154795663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48009215293052652841860443273079338843737271906291675944391068955229998769420319 : Nat.Prime 48009215293052652841860443273079338843737271906291675944391068955229998769420319 :=
  lucas_cert 48009215293052652841860443273079338843737271906291675944391068955229998769420319 13 34 [2, 3, 139, 281, 2347, 87284905765345803271973974704721461974939706536426506321457765011277461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_139, pr_281, pr_2347, pr_87284905765345803271973974704721461974939706536426506321457765011277461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  · exact key [3, 503, 54217, 238451, 178230287214063289511, 61676882198695257501367, 12070396178249893039969681, 5058345723951854688505665428846313806490903121677364358901199128608233]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_503, pr_54217, pr_238451, pr_178230287214063289511, pr_61676882198695257501367, pr_12070396178249893039969681, pr_5058345723951854688505665428846313806490903121677364358901199128608233])
      (by decide +kernel)
  · exact key [3, 37239639534523, 535006138814359, 518144156602508243009, 1155685395246619182673033, 374550598501810936581776630096313181393, 4000659204579114753312310878847043394855313]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_37239639534523, pr_535006138814359, pr_518144156602508243009, pr_1155685395246619182673033, pr_374550598501810936581776630096313181393, pr_4000659204579114753312310878847043394855313])
      (by decide +kernel)
  · exact key [3, 1579, 23671, 92051, 13572264529177, 29261114397558193, 120226360536848498024035943, 383725126655170964501315730676446647, 1161625406204540347970098063703363946902736086742697099]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_1579, pr_23671, pr_92051, pr_13572264529177, pr_29261114397558193, pr_120226360536848498024035943, pr_383725126655170964501315730676446647, pr_1161625406204540347970098063703363946902736086742697099])
      (by decide +kernel)
  · exact key [3, 13822297, 424255915796187428893811, 745280352191786358209397071708329198285057832384965565161, 68625988504811774259364670661552948915363901845035416371912463477873783063]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_13822297, pr_424255915796187428893811, pr_745280352191786358209397071708329198285057832384965565161, pr_68625988504811774259364670661552948915363901845035416371912463477873783063])
      (by decide +kernel)
  · exact key [3, 1627, 15242475217, 115417966565804897, 4635260015873357770993, 1453023029482044854944519555964740294049, 248927757868131890277330541567820045256364273970773286542188386932989391]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_1627, pr_15242475217, pr_115417966565804897, pr_4635260015873357770993, pr_1453023029482044854944519555964740294049, pr_248927757868131890277330541567820045256364273970773286542188386932989391])
      (by decide +kernel)
  · exact key [3, 1121297, 25792643401363, 31133636305610209482201109050392404721, 6955979459776540052280934851589652278783, 3138280009399679017344631051542622769205877134953845128202334345822857]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_1121297, pr_25792643401363, pr_31133636305610209482201109050392404721, pr_6955979459776540052280934851589652278783, pr_3138280009399679017344631051542622769205877134953845128202334345822857])
      (by decide +kernel)
  · exact key [3, 563, 80929, 5203536083, 442079688503172860176607217752424068059658864615965341384647107224486419, 48009215293052652841860443273079338843737271906291675944391068955229998769420319]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_563, pr_80929, pr_5203536083, pr_442079688503172860176607217752424068059658864615965341384647107224486419, pr_48009215293052652841860443273079338843737271906291675944391068955229998769420319])
      (by decide +kernel)
  · exact key [3, 1699, 9623, 62827, 2486265371, 68492481833, 67535788803713, 289032286755051820954283562071395404701830115983581457, 23579543011798993222850893929565870383844167873851502677311057483194673]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_1699, pr_9623, pr_62827, pr_2486265371, pr_68492481833, pr_67535788803713, pr_289032286755051820954283562071395404701830115983581457, pr_23579543011798993222850893929565870383844167873851502677311057483194673])
      (by decide +kernel)
  · exact key [3, 587, 26371, 33403, 40122362455616221971122353, 13453890779540632945331892129844577, 762551893101410166019390283047520363896913, 396645227028138890415611220710757921643910743103031701971222447]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_587, pr_26371, pr_33403, pr_40122362455616221971122353, pr_13453890779540632945331892129844577, pr_762551893101410166019390283047520363896913, pr_396645227028138890415611220710757921643910743103031701971222447])
      (by decide +kernel)

import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2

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

theorem pr_173 : Nat.Prime 173 := by norm_num

theorem pr_179 : Nat.Prime 179 := by norm_num

theorem pr_191 : Nat.Prime 191 := by norm_num

theorem pr_193 : Nat.Prime 193 := by norm_num

theorem pr_197 : Nat.Prime 197 := by norm_num

theorem pr_199 : Nat.Prime 199 := by norm_num

theorem pr_227 : Nat.Prime 227 := by norm_num

theorem pr_229 : Nat.Prime 229 := by norm_num

theorem pr_233 : Nat.Prime 233 := by norm_num

theorem pr_239 : Nat.Prime 239 := by norm_num

theorem pr_241 : Nat.Prime 241 := by norm_num

theorem pr_251 : Nat.Prime 251 := by norm_num

theorem pr_257 : Nat.Prime 257 := by norm_num

theorem pr_263 : Nat.Prime 263 := by norm_num

theorem pr_269 : Nat.Prime 269 := by norm_num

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

theorem pr_349 : Nat.Prime 349 := by norm_num

theorem pr_359 : Nat.Prime 359 := by norm_num

theorem pr_367 : Nat.Prime 367 := by norm_num

theorem pr_379 : Nat.Prime 379 := by norm_num

theorem pr_383 : Nat.Prime 383 := by norm_num

theorem pr_389 : Nat.Prime 389 := by norm_num

theorem pr_397 : Nat.Prime 397 := by norm_num

theorem pr_421 : Nat.Prime 421 := by norm_num

theorem pr_433 : Nat.Prime 433 := by norm_num

theorem pr_449 : Nat.Prime 449 := by norm_num

theorem pr_457 : Nat.Prime 457 := by norm_num

theorem pr_463 : Nat.Prime 463 := by norm_num

theorem pr_467 : Nat.Prime 467 := by norm_num

theorem pr_487 : Nat.Prime 487 := by norm_num

theorem pr_503 : Nat.Prime 503 := by norm_num

theorem pr_557 : Nat.Prime 557 := by norm_num

theorem pr_599 : Nat.Prime 599 := by norm_num

theorem pr_617 : Nat.Prime 617 := by norm_num

theorem pr_619 : Nat.Prime 619 := by norm_num

theorem pr_631 : Nat.Prime 631 := by norm_num

theorem pr_643 : Nat.Prime 643 := by norm_num

theorem pr_653 : Nat.Prime 653 := by norm_num

theorem pr_659 : Nat.Prime 659 := by norm_num

theorem pr_661 : Nat.Prime 661 := by norm_num

theorem pr_673 : Nat.Prime 673 := by norm_num

theorem pr_709 : Nat.Prime 709 := by norm_num

theorem pr_733 : Nat.Prime 733 := by norm_num

theorem pr_739 : Nat.Prime 739 := by norm_num

theorem pr_743 : Nat.Prime 743 := by norm_num

theorem pr_751 : Nat.Prime 751 := by norm_num

theorem pr_757 : Nat.Prime 757 := by norm_num

theorem pr_787 : Nat.Prime 787 := by norm_num

theorem pr_829 : Nat.Prime 829 := by norm_num

theorem pr_839 : Nat.Prime 839 := by norm_num

theorem pr_859 : Nat.Prime 859 := by norm_num

theorem pr_887 : Nat.Prime 887 := by norm_num

theorem pr_937 : Nat.Prime 937 := by norm_num

theorem pr_977 : Nat.Prime 977 := by norm_num

theorem pr_1013 : Nat.Prime 1013 := by norm_num

theorem pr_1049 : Nat.Prime 1049 := by norm_num

theorem pr_1091 : Nat.Prime 1091 := by norm_num

theorem pr_1151 : Nat.Prime 1151 := by norm_num

theorem pr_1153 : Nat.Prime 1153 := by norm_num

theorem pr_1163 : Nat.Prime 1163 := by norm_num

theorem pr_1187 : Nat.Prime 1187 := by norm_num

theorem pr_1213 : Nat.Prime 1213 := by norm_num

theorem pr_1237 : Nat.Prime 1237 := by norm_num

theorem pr_1249 : Nat.Prime 1249 := by norm_num

theorem pr_1259 : Nat.Prime 1259 := by norm_num

theorem pr_1277 : Nat.Prime 1277 := by norm_num

theorem pr_1279 : Nat.Prime 1279 := by norm_num

theorem pr_1367 : Nat.Prime 1367 := by norm_num

theorem pr_1409 : Nat.Prime 1409 := by norm_num

theorem pr_1439 : Nat.Prime 1439 := by norm_num

theorem pr_1459 : Nat.Prime 1459 := by norm_num

theorem pr_1499 : Nat.Prime 1499 := by norm_num

theorem pr_1531 : Nat.Prime 1531 := by norm_num

theorem pr_1559 : Nat.Prime 1559 := by norm_num

theorem pr_1597 : Nat.Prime 1597 := by norm_num

theorem pr_1613 : Nat.Prime 1613 := by norm_num

theorem pr_1663 : Nat.Prime 1663 := by norm_num

theorem pr_1667 : Nat.Prime 1667 := by norm_num

theorem pr_1747 : Nat.Prime 1747 := by norm_num

theorem pr_1753 : Nat.Prime 1753 := by norm_num

theorem pr_1907 : Nat.Prime 1907 := by norm_num

theorem pr_2063 : Nat.Prime 2063 := by norm_num

theorem pr_2081 : Nat.Prime 2081 := by norm_num

theorem pr_2089 : Nat.Prime 2089 := by norm_num

theorem pr_2111 : Nat.Prime 2111 := by norm_num

theorem pr_2207 : Nat.Prime 2207 := by norm_num

theorem pr_2389 : Nat.Prime 2389 := by norm_num

theorem pr_2437 : Nat.Prime 2437 := by norm_num

theorem pr_2539 : Nat.Prime 2539 := by norm_num

theorem pr_2551 : Nat.Prime 2551 := by norm_num

theorem pr_2579 : Nat.Prime 2579 := by norm_num

theorem pr_2591 : Nat.Prime 2591 := by norm_num

theorem pr_2647 : Nat.Prime 2647 := by norm_num

theorem pr_2657 : Nat.Prime 2657 := by norm_num

theorem pr_2671 : Nat.Prime 2671 := by norm_num

theorem pr_2711 : Nat.Prime 2711 := by norm_num

theorem pr_2731 : Nat.Prime 2731 := by norm_num

theorem pr_2887 : Nat.Prime 2887 := by norm_num

theorem pr_2971 : Nat.Prime 2971 := by norm_num

theorem pr_3121 : Nat.Prime 3121 := by norm_num

theorem pr_3181 : Nat.Prime 3181 := by norm_num

theorem pr_3187 : Nat.Prime 3187 := by norm_num

theorem pr_3271 : Nat.Prime 3271 := by norm_num

theorem pr_3301 : Nat.Prime 3301 := by norm_num

theorem pr_3307 : Nat.Prime 3307 := by norm_num

theorem pr_3313 : Nat.Prime 3313 := by norm_num

theorem pr_3547 : Nat.Prime 3547 := by norm_num

theorem pr_3581 : Nat.Prime 3581 := by norm_num

theorem pr_3583 : Nat.Prime 3583 := by norm_num

theorem pr_3617 : Nat.Prime 3617 := by norm_num

theorem pr_3643 : Nat.Prime 3643 := by norm_num

theorem pr_3659 : Nat.Prime 3659 := by norm_num

theorem pr_3701 : Nat.Prime 3701 := by norm_num

theorem pr_3863 : Nat.Prime 3863 := by norm_num

theorem pr_4003 : Nat.Prime 4003 := by norm_num

theorem pr_4057 : Nat.Prime 4057 := by norm_num

theorem pr_4079 : Nat.Prime 4079 := by norm_num

theorem pr_4153 : Nat.Prime 4153 := by norm_num

theorem pr_4157 : Nat.Prime 4157 := by norm_num

theorem pr_4441 : Nat.Prime 4441 := by norm_num

theorem pr_4517 : Nat.Prime 4517 := by norm_num

theorem pr_4547 : Nat.Prime 4547 := by norm_num

theorem pr_4639 : Nat.Prime 4639 := by norm_num

theorem pr_4871 : Nat.Prime 4871 := by norm_num

theorem pr_4973 : Nat.Prime 4973 := by norm_num

theorem pr_4993 : Nat.Prime 4993 := by norm_num

theorem pr_5051 : Nat.Prime 5051 := by norm_num

theorem pr_5147 : Nat.Prime 5147 := by norm_num

theorem pr_5209 : Nat.Prime 5209 := by norm_num

theorem pr_5279 : Nat.Prime 5279 := by norm_num

theorem pr_5297 : Nat.Prime 5297 := by norm_num

theorem pr_5503 : Nat.Prime 5503 := by norm_num

theorem pr_5711 : Nat.Prime 5711 := by norm_num

theorem pr_5779 : Nat.Prime 5779 := by norm_num

theorem pr_6011 : Nat.Prime 6011 := by norm_num

theorem pr_6043 : Nat.Prime 6043 := by norm_num

theorem pr_6203 : Nat.Prime 6203 := by norm_num

theorem pr_6263 : Nat.Prime 6263 := by norm_num

theorem pr_6277 : Nat.Prime 6277 := by norm_num

theorem pr_6581 : Nat.Prime 6581 := by norm_num

theorem pr_7027 : Nat.Prime 7027 := by norm_num

theorem pr_7159 : Nat.Prime 7159 := by norm_num

theorem pr_7349 : Nat.Prime 7349 := by norm_num

theorem pr_7541 : Nat.Prime 7541 := by norm_num

theorem pr_7717 : Nat.Prime 7717 := by norm_num

theorem pr_7723 : Nat.Prime 7723 := by norm_num

theorem pr_8081 : Nat.Prime 8081 := by norm_num

theorem pr_8191 : Nat.Prime 8191 := by norm_num

theorem pr_8221 : Nat.Prime 8221 := by norm_num

theorem pr_8389 : Nat.Prime 8389 := by norm_num

theorem pr_8699 : Nat.Prime 8699 := by norm_num

theorem pr_9377 : Nat.Prime 9377 := by norm_num

theorem pr_9439 : Nat.Prime 9439 := by norm_num

theorem pr_9511 : Nat.Prime 9511 := by norm_num

theorem pr_10103 : Nat.Prime 10103 :=
  lucas_cert 10103 5 2 [2, 5051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_5051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10559 : Nat.Prime 10559 :=
  lucas_cert 10559 23 2 [2, 5279]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_5279])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10937 : Nat.Prime 10937 :=
  lucas_cert 10937 3 2 [2, 2, 2, 1367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_1367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11113 : Nat.Prime 11113 :=
  lucas_cert 11113 13 2 [2, 2, 2, 3, 463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12289 : Nat.Prime 12289 :=
  lucas_cert 12289 11 2 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13229 : Nat.Prime 13229 :=
  lucas_cert 13229 2 2 [2, 2, 3307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14411 : Nat.Prime 14411 :=
  lucas_cert 14411 2 2 [2, 5, 11, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14897 : Nat.Prime 14897 :=
  lucas_cert 14897 3 2 [2, 2, 2, 2, 7, 7, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_7, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16631 : Nat.Prime 16631 :=
  lucas_cert 16631 19 2 [2, 5, 1663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_1663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16649 : Nat.Prime 16649 :=
  lucas_cert 16649 3 2 [2, 2, 2, 2081]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2081])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16889 : Nat.Prime 16889 :=
  lucas_cert 16889 3 2 [2, 2, 2, 2111]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2111])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17959 : Nat.Prime 17959 :=
  lucas_cert 17959 6 2 [2, 3, 41, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_41, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18199 : Nat.Prime 18199 :=
  lucas_cert 18199 11 2 [2, 3, 3, 3, 337]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_337])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18251 : Nat.Prime 18251 :=
  lucas_cert 18251 2 2 [2, 5, 5, 5, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18911 : Nat.Prime 18911 :=
  lucas_cert 18911 14 2 [2, 5, 31, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_31, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20287 : Nat.Prime 20287 :=
  lucas_cert 20287 5 2 [2, 3, 3, 7, 7, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_7, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20887 : Nat.Prime 20887 :=
  lucas_cert 20887 3 2 [2, 3, 59, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_59, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21061 : Nat.Prime 21061 :=
  lucas_cert 21061 7 2 [2, 2, 3, 3, 3, 3, 5, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21283 : Nat.Prime 21283 :=
  lucas_cert 21283 11 2 [2, 3, 3547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21569 : Nat.Prime 21569 :=
  lucas_cert 21569 3 2 [2, 2, 2, 2, 2, 2, 337]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_337])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21841 : Nat.Prime 21841 :=
  lucas_cert 21841 11 2 [2, 2, 2, 2, 3, 5, 7, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22013 : Nat.Prime 22013 :=
  lucas_cert 22013 2 2 [2, 2, 5503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22541 : Nat.Prime 22541 :=
  lucas_cert 22541 3 2 [2, 2, 5, 7, 7, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_7, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23117 : Nat.Prime 23117 :=
  lucas_cert 23117 2 2 [2, 2, 5779]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5779])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23977 : Nat.Prime 23977 :=
  lucas_cert 23977 5 2 [2, 2, 2, 3, 3, 3, 3, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25873 : Nat.Prime 25873 :=
  lucas_cert 25873 10 2 [2, 2, 2, 2, 3, 7, 7, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26339 : Nat.Prime 26339 :=
  lucas_cert 26339 2 2 [2, 13, 1013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_1013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26573 : Nat.Prime 26573 :=
  lucas_cert 26573 2 2 [2, 2, 7, 13, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_13, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27031 : Nat.Prime 27031 :=
  lucas_cert 27031 6 2 [2, 3, 5, 17, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27953 : Nat.Prime 27953 :=
  lucas_cert 27953 3 2 [2, 2, 2, 2, 1747]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_1747])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28859 : Nat.Prime 28859 :=
  lucas_cert 28859 2 2 [2, 47, 307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_47, pr_307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29959 : Nat.Prime 29959 :=
  lucas_cert 29959 6 2 [2, 3, 4993]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_4993])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30893 : Nat.Prime 30893 :=
  lucas_cert 30893 2 2 [2, 2, 7723]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7723])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31751 : Nat.Prime 31751 :=
  lucas_cert 31751 11 2 [2, 5, 5, 5, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32027 : Nat.Prime 32027 :=
  lucas_cert 32027 2 2 [2, 67, 239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_67, pr_239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32633 : Nat.Prime 32633 :=
  lucas_cert 32633 3 2 [2, 2, 2, 4079]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_4079])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32971 : Nat.Prime 32971 :=
  lucas_cert 32971 11 2 [2, 3, 5, 7, 157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35509 : Nat.Prime 35509 :=
  lucas_cert 35509 2 2 [2, 2, 3, 11, 269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37987 : Nat.Prime 37987 :=
  lucas_cert 37987 5 2 [2, 3, 13, 487]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_487])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38317 : Nat.Prime 38317 :=
  lucas_cert 38317 2 2 [2, 2, 3, 31, 103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_31, pr_103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39041 : Nat.Prime 39041 :=
  lucas_cert 39041 3 2 [2, 2, 2, 2, 2, 2, 2, 5, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39439 : Nat.Prime 39439 :=
  lucas_cert 39439 3 2 [2, 3, 3, 7, 313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40009 : Nat.Prime 40009 :=
  lucas_cert 40009 11 2 [2, 2, 2, 3, 1667]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_1667])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44909 : Nat.Prime 44909 :=
  lucas_cert 44909 2 2 [2, 2, 103, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_103, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45263 : Nat.Prime 45263 :=
  lucas_cert 45263 5 2 [2, 7, 53, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_53, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49391 : Nat.Prime 49391 :=
  lucas_cert 49391 11 2 [2, 5, 11, 449]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_449])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49481 : Nat.Prime 49481 :=
  lucas_cert 49481 3 2 [2, 2, 2, 5, 1237]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_1237])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50993 : Nat.Prime 50993 :=
  lucas_cert 50993 3 2 [2, 2, 2, 2, 3187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52249 : Nat.Prime 52249 :=
  lucas_cert 52249 13 2 [2, 2, 2, 3, 7, 311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52727 : Nat.Prime 52727 :=
  lucas_cert 52727 5 2 [2, 41, 643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_63647 : Nat.Prime 63647 :=
  lucas_cert 63647 5 2 [2, 11, 11, 263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_11, pr_263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_64067 : Nat.Prime 64067 :=
  lucas_cert 64067 5 2 [2, 103, 311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_103, pr_311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_66683 : Nat.Prime 66683 :=
  lucas_cert 66683 5 3 [2, 7, 11, 433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70183 : Nat.Prime 70183 :=
  lucas_cert 70183 3 3 [2, 3, 3, 7, 557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_77171 : Nat.Prime 77171 :=
  lucas_cert 77171 2 3 [2, 5, 7717]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7717])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_81331 : Nat.Prime 81331 :=
  lucas_cert 81331 12 3 [2, 3, 5, 2711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_2711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86861 : Nat.Prime 86861 :=
  lucas_cert 86861 2 3 [2, 2, 5, 43, 101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_43, pr_101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_88079 : Nat.Prime 88079 :=
  lucas_cert 88079 31 3 [2, 47, 937]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_47, pr_937])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_89653 : Nat.Prime 89653 :=
  lucas_cert 89653 17 3 [2, 2, 3, 31, 241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_31, pr_241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_89819 : Nat.Prime 89819 :=
  lucas_cert 89819 2 3 [2, 44909]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_44909])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_90527 : Nat.Prime 90527 :=
  lucas_cert 90527 5 3 [2, 45263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_45263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_90841 : Nat.Prime 90841 :=
  lucas_cert 90841 17 3 [2, 2, 2, 3, 5, 757]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_757])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_104179 : Nat.Prime 104179 :=
  lucas_cert 104179 2 3 [2, 3, 97, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_97, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106219 : Nat.Prime 106219 :=
  lucas_cert 106219 7 3 [2, 3, 3, 3, 7, 281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_108439 : Nat.Prime 108439 :=
  lucas_cert 108439 3 3 [2, 3, 11, 31, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_31, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_110491 : Nat.Prime 110491 :=
  lucas_cert 110491 2 3 [2, 3, 5, 29, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_29, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_114973 : Nat.Prime 114973 :=
  lucas_cert 114973 6 3 [2, 2, 3, 11, 13, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_13, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_116329 : Nat.Prime 116329 :=
  lucas_cert 116329 13 3 [2, 2, 2, 3, 37, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_37, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_121369 : Nat.Prime 121369 :=
  lucas_cert 121369 7 3 [2, 2, 2, 3, 13, 389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_13, pr_389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_126311 : Nat.Prime 126311 :=
  lucas_cert 126311 23 3 [2, 5, 17, 743]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_743])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_127163 : Nat.Prime 127163 :=
  lucas_cert 127163 2 3 [2, 7, 31, 293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_31, pr_293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_137089 : Nat.Prime 137089 :=
  lucas_cert 137089 11 3 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_141443 : Nat.Prime 141443 :=
  lucas_cert 141443 2 3 [2, 7, 10103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_10103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_146719 : Nat.Prime 146719 :=
  lucas_cert 146719 6 3 [2, 3, 3, 3, 11, 13, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_11, pr_13, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_148873 : Nat.Prime 148873 :=
  lucas_cert 148873 11 3 [2, 2, 2, 3, 6203]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_6203])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_158749 : Nat.Prime 158749 :=
  lucas_cert 158749 2 3 [2, 2, 3, 13229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_13229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_166363 : Nat.Prime 166363 :=
  lucas_cert 166363 3 3 [2, 3, 7, 17, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_17, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_173981 : Nat.Prime 173981 :=
  lucas_cert 173981 2 3 [2, 2, 5, 8699]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_8699])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_217933 : Nat.Prime 217933 :=
  lucas_cert 217933 5 3 [2, 2, 3, 11, 13, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_13, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_220783 : Nat.Prime 220783 :=
  lucas_cert 220783 5 3 [2, 3, 31, 1187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_1187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_221603 : Nat.Prime 221603 :=
  lucas_cert 221603 2 3 [2, 179, 619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_179, pr_619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_239597 : Nat.Prime 239597 :=
  lucas_cert 239597 3 3 [2, 2, 7, 43, 199]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_43, pr_199])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_273653 : Nat.Prime 273653 :=
  lucas_cert 273653 2 3 [2, 2, 37, 43, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_37, pr_43, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_308551 : Nat.Prime 308551 :=
  lucas_cert 308551 6 3 [2, 3, 5, 5, 11, 11, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_11, pr_11, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_314747 : Nat.Prime 314747 :=
  lucas_cert 314747 2 3 [2, 241, 653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_241, pr_653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_316363 : Nat.Prime 316363 :=
  lucas_cert 316363 2 3 [2, 3, 52727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_52727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_319589 : Nat.Prime 319589 :=
  lucas_cert 319589 2 3 [2, 2, 109, 733]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_109, pr_733])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_337837 : Nat.Prime 337837 :=
  lucas_cert 337837 5 3 [2, 2, 3, 47, 599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_47, pr_599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_354251 : Nat.Prime 354251 :=
  lucas_cert 354251 7 3 [2, 5, 5, 5, 13, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_13, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_361843 : Nat.Prime 361843 :=
  lucas_cert 361843 2 3 [2, 3, 13, 4639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_4639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_363257 : Nat.Prime 363257 :=
  lucas_cert 363257 3 3 [2, 2, 2, 17, 2671]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_2671])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_378167 : Nat.Prime 378167 :=
  lucas_cert 378167 5 3 [2, 23, 8221]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_8221])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_398143 : Nat.Prime 398143 :=
  lucas_cert 398143 3 3 [2, 3, 3, 3, 73, 101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_73, pr_101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_400069 : Nat.Prime 400069 :=
  lucas_cert 400069 7 3 [2, 2, 3, 3, 11113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_11113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_465317 : Nat.Prime 465317 :=
  lucas_cert 465317 2 3 [2, 2, 116329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_116329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_489977 : Nat.Prime 489977 :=
  lucas_cert 489977 3 3 [2, 2, 2, 73, 839]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_73, pr_839])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_499801 : Nat.Prime 499801 :=
  lucas_cert 499801 23 3 [2, 2, 2, 3, 5, 5, 7, 7, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_7, pr_7, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_537919 : Nat.Prime 537919 :=
  lucas_cert 537919 3 3 [2, 3, 89653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_89653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_609593 : Nat.Prime 609593 :=
  lucas_cert 609593 3 3 [2, 2, 2, 23, 3313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_3313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_635021 : Nat.Prime 635021 :=
  lucas_cert 635021 2 3 [2, 2, 5, 31751]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_31751])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_660391 : Nat.Prime 660391 :=
  lucas_cert 660391 3 3 [2, 3, 5, 22013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_22013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_730753 : Nat.Prime 730753 :=
  lucas_cert 730753 5 3 [2, 2, 2, 2, 2, 2, 2, 3, 11, 173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_749423 : Nat.Prime 749423 :=
  lucas_cert 749423 5 3 [2, 97, 3863]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_97, pr_3863])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_769259 : Nat.Prime 769259 :=
  lucas_cert 769259 2 3 [2, 7, 23, 2389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_23, pr_2389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_779899 : Nat.Prime 779899 :=
  lucas_cert 779899 3 3 [2, 3, 7, 31, 599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_31, pr_599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_858001 : Nat.Prime 858001 :=
  lucas_cert 858001 17 3 [2, 2, 2, 2, 3, 5, 5, 5, 11, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_11, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_880199 : Nat.Prime 880199 :=
  lucas_cert 880199 13 3 [2, 11, 40009]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_40009])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_889039 : Nat.Prime 889039 :=
  lucas_cert 889039 3 3 [2, 3, 3, 49391]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_49391])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1042333 : Nat.Prime 1042333 :=
  lucas_cert 1042333 5 3 [2, 2, 3, 86861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_86861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1063999 : Nat.Prime 1063999 :=
  lucas_cert 1063999 3 3 [2, 3, 3, 13, 4547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_4547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1239551 : Nat.Prime 1239551 :=
  lucas_cert 1239551 11 3 [2, 5, 5, 13, 1907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_13, pr_1907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1242221 : Nat.Prime 1242221 :=
  lucas_cert 1242221 2 3 [2, 2, 5, 7, 19, 467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_19, pr_467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1301297 : Nat.Prime 1301297 :=
  lucas_cert 1301297 3 3 [2, 2, 2, 2, 81331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_81331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1329619 : Nat.Prime 1329619 :=
  lucas_cert 1329619 2 3 [2, 3, 221603]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_221603])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1418077 : Nat.Prime 1418077 :=
  lucas_cert 1418077 7 3 [2, 2, 3, 3, 11, 3581]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_11, pr_3581])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1427297 : Nat.Prime 1427297 :=
  lucas_cert 1427297 3 3 [2, 2, 2, 2, 2, 13, 47, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_47, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1464901 : Nat.Prime 1464901 :=
  lucas_cert 1464901 6 3 [2, 2, 3, 5, 5, 19, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_19, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1505447 : Nat.Prime 1505447 :=
  lucas_cert 1505447 5 3 [2, 19, 173, 229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_173, pr_229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1525957 : Nat.Prime 1525957 :=
  lucas_cert 1525957 5 3 [2, 2, 3, 127163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_127163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1538519 : Nat.Prime 1538519 :=
  lucas_cert 1538519 11 3 [2, 769259]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_769259])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1639241 : Nat.Prime 1639241 :=
  lucas_cert 1639241 6 3 [2, 2, 2, 5, 107, 383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_107, pr_383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1676281 : Nat.Prime 1676281 :=
  lucas_cert 1676281 7 3 [2, 2, 2, 3, 5, 61, 229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_61, pr_229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1746139 : Nat.Prime 1746139 :=
  lucas_cert 1746139 3 3 [2, 3, 17, 17, 19, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_17, pr_19, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1789649 : Nat.Prime 1789649 :=
  lucas_cert 1789649 3 3 [2, 2, 2, 2, 7, 19, 29, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_19, pr_29, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1803127 : Nat.Prime 1803127 :=
  lucas_cert 1803127 3 3 [2, 3, 13, 23117]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_23117])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1959883 : Nat.Prime 1959883 :=
  lucas_cert 1959883 3 3 [2, 3, 31, 41, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_41, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2120227 : Nat.Prime 2120227 :=
  lucas_cert 2120227 2 3 [2, 3, 97, 3643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_97, pr_3643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2775067 : Nat.Prime 2775067 :=
  lucas_cert 2775067 2 3 [2, 3, 7, 7, 9439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_9439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2806537 : Nat.Prime 2806537 :=
  lucas_cert 2806537 5 3 [2, 2, 2, 3, 337, 347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_337, pr_347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3163631 : Nat.Prime 3163631 :=
  lucas_cert 3163631 7 3 [2, 5, 316363]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_316363])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3393367 : Nat.Prime 3393367 :=
  lucas_cert 3393367 3 3 [2, 3, 79, 7159]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_79, pr_7159])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5344847 : Nat.Prime 5344847 :=
  lucas_cert 5344847 5 3 [2, 13, 311, 661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_311, pr_661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5545439 : Nat.Prime 5545439 :=
  lucas_cert 5545439 7 3 [2, 23, 29, 4157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_29, pr_4157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6667457 : Nat.Prime 6667457 :=
  lucas_cert 6667457 3 3 [2, 2, 2, 2, 2, 2, 104179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_104179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7871443 : Nat.Prime 7871443 :=
  lucas_cert 7871443 2 3 [2, 3, 17, 77171]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_77171])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9208853 : Nat.Prime 9208853 :=
  lucas_cert 9208853 2 3 [2, 2, 383, 6011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_383, pr_6011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10410377 : Nat.Prime 10410377 :=
  lucas_cert 10410377 3 3 [2, 2, 2, 1301297]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_1301297])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10960009 : Nat.Prime 10960009 :=
  lucas_cert 10960009 13 3 [2, 2, 2, 3, 313, 1459]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_313, pr_1459])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11339567 : Nat.Prime 11339567 :=
  lucas_cert 11339567 5 3 [2, 7, 367, 2207]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_367, pr_2207])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13017419 : Nat.Prime 13017419 :=
  lucas_cert 13017419 2 3 [2, 41, 158749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_158749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14038183 : Nat.Prime 14038183 :=
  lucas_cert 14038183 3 3 [2, 3, 3, 779899]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_779899])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14608903 : Nat.Prime 14608903 :=
  lucas_cert 14608903 3 3 [2, 3, 7, 11, 103, 307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_103, pr_307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16583201 : Nat.Prime 16583201 :=
  lucas_cert 16583201 3 3 [2, 2, 2, 2, 2, 5, 5, 19, 1091]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_19, pr_1091])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19539523 : Nat.Prime 19539523 :=
  lucas_cert 19539523 2 4 [2, 3, 3, 3, 361843]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_361843])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19633781 : Nat.Prime 19633781 :=
  lucas_cert 19633781 3 4 [2, 2, 5, 47, 20887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_47, pr_20887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20852369 : Nat.Prime 20852369 :=
  lucas_cert 20852369 3 4 [2, 2, 2, 2, 503, 2591]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_503, pr_2591])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21976309 : Nat.Prime 21976309 :=
  lucas_cert 21976309 6 4 [2, 2, 3, 3, 17, 149, 241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_17, pr_149, pr_241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22366891 : Nat.Prime 22366891 :=
  lucas_cert 22366891 3 4 [2, 3, 3, 5, 7, 13, 2731]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_13, pr_2731])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26304689 : Nat.Prime 26304689 :=
  lucas_cert 26304689 3 4 [2, 2, 2, 2, 787, 2089]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_787, pr_2089])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27315599 : Nat.Prime 27315599 :=
  lucas_cert 27315599 11 4 [2, 151, 151, 599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_151, pr_151, pr_599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32591093 : Nat.Prime 32591093 :=
  lucas_cert 32591093 2 4 [2, 2, 23, 354251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_354251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32717621 : Nat.Prime 32717621 :=
  lucas_cert 32717621 3 4 [2, 2, 5, 13, 19, 37, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_13, pr_19, pr_37, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33923633 : Nat.Prime 33923633 :=
  lucas_cert 33923633 3 4 [2, 2, 2, 2, 2120227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2120227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41704739 : Nat.Prime 41704739 :=
  lucas_cert 41704739 2 4 [2, 20852369]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_20852369])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55843999 : Nat.Prime 55843999 :=
  lucas_cert 55843999 3 4 [2, 3, 7, 1329619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_1329619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57140821 : Nat.Prime 57140821 :=
  lucas_cert 57140821 6 4 [2, 2, 3, 3, 5, 11, 28859]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_11, pr_28859])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_60152023 : Nat.Prime 60152023 :=
  lucas_cert 60152023 6 4 [2, 3, 3, 7, 79, 6043]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_79, pr_6043])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65435243 : Nat.Prime 65435243 :=
  lucas_cert 65435243 2 4 [2, 32717621]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_32717621])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78226831 : Nat.Prime 78226831 :=
  lucas_cert 78226831 6 4 [2, 3, 3, 3, 5, 11, 26339]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_11, pr_26339])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_82015873 : Nat.Prime 82015873 :=
  lucas_cert 82015873 5 4 [2, 2, 2, 2, 2, 2, 2, 3, 137, 1559]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_137, pr_1559])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_83409479 : Nat.Prime 83409479 :=
  lucas_cert 83409479 19 4 [2, 41704739]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_41704739])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_85798519 : Nat.Prime 85798519 :=
  lucas_cert 85798519 7 4 [2, 3, 13, 307, 3583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_307, pr_3583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_115972733 : Nat.Prime 115972733 :=
  lucas_cert 115972733 2 4 [2, 2, 19, 1525957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_1525957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_118842391 : Nat.Prime 118842391 :=
  lucas_cert 118842391 3 4 [2, 3, 3, 3, 3, 5, 146719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_146719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_131282633 : Nat.Prime 131282633 :=
  lucas_cert 131282633 3 4 [2, 2, 2, 13, 349, 3617]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_349, pr_3617])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_166818959 : Nat.Prime 166818959 :=
  lucas_cert 166818959 13 4 [2, 83409479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_83409479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_253791887 : Nat.Prime 253791887 :=
  lucas_cert 253791887 5 4 [2, 41, 383, 8081]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_383, pr_8081])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_269504783 : Nat.Prime 269504783 :=
  lucas_cert 269504783 5 4 [2, 71, 457, 4153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_71, pr_457, pr_4153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_308761441 : Nat.Prime 308761441 :=
  lucas_cert 308761441 17 4 [2, 2, 2, 2, 2, 3, 5, 13, 49481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_13, pr_49481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_326330579 : Nat.Prime 326330579 :=
  lucas_cert 326330579 7 4 [2, 7, 23, 23, 139, 317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_23, pr_23, pr_139, pr_317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_347713021 : Nat.Prime 347713021 :=
  lucas_cert 347713021 2 4 [2, 2, 3, 3, 3, 5, 457, 1409]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_457, pr_1409])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_383039641 : Nat.Prime 383039641 :=
  lucas_cert 383039641 11 4 [2, 2, 2, 3, 3, 5, 1063999]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_1063999])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_430085009 : Nat.Prime 430085009 :=
  lucas_cert 430085009 3 4 [2, 2, 2, 2, 757, 35509]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_757, pr_35509])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_441710011 : Nat.Prime 441710011 :=
  lucas_cert 441710011 2 4 [2, 3, 3, 3, 3, 5, 7, 7, 31, 359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_7, pr_7, pr_31, pr_359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_516319099 : Nat.Prime 516319099 :=
  lucas_cert 516319099 2 4 [2, 3, 977, 88079]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_977, pr_88079])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_602296781 : Nat.Prime 602296781 :=
  lucas_cert 602296781 2 4 [2, 2, 5, 59, 113, 4517]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_59, pr_113, pr_4517])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_847368419 : Nat.Prime 847368419 :=
  lucas_cert 847368419 2 4 [2, 13, 32591093]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_32591093])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_911321357 : Nat.Prime 911321357 :=
  lucas_cert 911321357 2 4 [2, 2, 11, 191, 108439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_191, pr_108439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1138183703 : Nat.Prime 1138183703 :=
  lucas_cert 1138183703 5 4 [2, 3271, 173981]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3271, pr_173981])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1185604711 : Nat.Prime 1185604711 :=
  lucas_cert 1185604711 3 4 [2, 3, 5, 179, 220783]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_179, pr_220783])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1249678499 : Nat.Prime 1249678499 :=
  lucas_cert 1249678499 6 4 [2, 29, 307, 70183]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_307, pr_70183])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1393915463 : Nat.Prime 1393915463 :=
  lucas_cert 1393915463 5 4 [2, 2063, 337837]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2063, pr_337837])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1431916091 : Nat.Prime 1431916091 :=
  lucas_cert 1431916091 2 4 [2, 5, 11, 13017419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_13017419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1587539381 : Nat.Prime 1587539381 :=
  lucas_cert 1587539381 3 4 [2, 2, 5, 7, 11339567]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_11339567])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1652354929 : Nat.Prime 1652354929 :=
  lucas_cert 1652354929 23 4 [2, 2, 2, 2, 3, 3, 7, 1639241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_1639241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1661864161 : Nat.Prime 1661864161 :=
  lucas_cert 1661864161 14 4 [2, 2, 2, 2, 2, 3, 5, 11, 314747]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_11, pr_314747])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2038470263 : Nat.Prime 2038470263 :=
  lucas_cert 2038470263 5 4 [2, 29, 2111, 16649]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_2111, pr_16649])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2861645341 : Nat.Prime 2861645341 :=
  lucas_cert 2861645341 2 4 [2, 2, 3, 5, 31, 1538519]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_31, pr_1538519])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2983001129 : Nat.Prime 2983001129 :=
  lucas_cert 2983001129 3 4 [2, 2, 2, 103, 331, 10937]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_103, pr_331, pr_10937])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3336379181 : Nat.Prime 3336379181 :=
  lucas_cert 3336379181 2 4 [2, 2, 5, 166818959]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_166818959])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4568253967 : Nat.Prime 4568253967 :=
  lucas_cert 4568253967 3 5 [2, 3, 3, 253791887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_253791887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5246830009 : Nat.Prime 5246830009 :=
  lucas_cert 5246830009 13 5 [2, 2, 2, 3, 3, 7, 10410377]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_10410377])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5333388961 : Nat.Prime 5333388961 :=
  lucas_cert 5333388961 7 5 [2, 2, 2, 2, 2, 3, 5, 337, 32971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_337, pr_32971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5473694741 : Nat.Prime 5473694741 :=
  lucas_cert 5473694741 2 5 [2, 2, 5, 887, 308551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_887, pr_308551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5475878171 : Nat.Prime 5475878171 :=
  lucas_cert 5475878171 2 5 [2, 5, 7, 78226831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_78226831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7520796641 : Nat.Prime 7520796641 :=
  lucas_cert 7520796641 3 5 [2, 2, 2, 2, 2, 5, 7, 331, 20287]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_7, pr_331, pr_20287])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9501347887 : Nat.Prime 9501347887 :=
  lucas_cert 9501347887 5 5 [2, 3, 23, 47, 1464901]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_47, pr_1464901])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12172881349 : Nat.Prime 12172881349 :=
  lucas_cert 12172881349 2 5 [2, 2, 3, 3, 17, 173, 114973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_17, pr_173, pr_114973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12700315049 : Nat.Prime 12700315049 :=
  lucas_cert 12700315049 3 5 [2, 2, 2, 1587539381]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_1587539381])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14061144619 : Nat.Prime 14061144619 :=
  lucas_cert 14061144619 2 5 [2, 3, 3, 3, 3, 17, 307, 16631]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_17, pr_307, pr_16631])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23487583303 : Nat.Prime 23487583303 :=
  lucas_cert 23487583303 3 5 [2, 3, 3, 23, 283, 307, 653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_23, pr_283, pr_307, pr_653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28046273581 : Nat.Prime 28046273581 :=
  lucas_cert 28046273581 2 5 [2, 2, 3, 3, 5, 13, 307, 39041]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_13, pr_307, pr_39041])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29019527729 : Nat.Prime 29019527729 :=
  lucas_cert 29019527729 3 5 [2, 2, 2, 2, 1279, 1418077]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_1279, pr_1418077])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33779631871 : Nat.Prime 33779631871 :=
  lucas_cert 33779631871 15 5 [2, 3, 3, 5, 67, 1531, 3659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_67, pr_1531, pr_3659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35374479827 : Nat.Prime 35374479827 :=
  lucas_cert 35374479827 7 5 [2, 7, 23, 173, 635021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_23, pr_173, pr_635021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41036248601 : Nat.Prime 41036248601 :=
  lucas_cert 41036248601 6 5 [2, 2, 2, 5, 5, 37, 5545439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_37, pr_5545439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_46532196509 : Nat.Prime 46532196509 :=
  lucas_cert 46532196509 2 5 [2, 2, 7, 1661864161]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_1661864161])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_47635010587 : Nat.Prime 47635010587 :=
  lucas_cert 47635010587 3 5 [2, 3, 3, 173, 2437, 6277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_173, pr_2437, pr_6277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53821804537 : Nat.Prime 53821804537 :=
  lucas_cert 53821804537 5 5 [2, 2, 2, 3, 3, 3, 9377, 26573]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_9377, pr_26573])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78952752017 : Nat.Prime 78952752017 :=
  lucas_cert 78952752017 3 5 [2, 2, 2, 2, 43, 101, 307, 3701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_43, pr_101, pr_307, pr_3701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_82072497203 : Nat.Prime 82072497203 :=
  lucas_cert 82072497203 2 5 [2, 41036248601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_41036248601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_95763203297 : Nat.Prime 95763203297 :=
  lucas_cert 95763203297 3 5 [2, 2, 2, 2, 2, 29, 29, 337, 10559]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_29, pr_29, pr_337, pr_10559])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_101578534877 : Nat.Prime 101578534877 :=
  lucas_cert 101578534877 2 5 [2, 2, 7, 7, 7, 13, 109, 52249]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_7, pr_7, pr_13, pr_109, pr_52249])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_118976482747 : Nat.Prime 118976482747 :=
  lucas_cert 118976482747 2 5 [2, 3, 3, 3, 3, 11, 1049, 63647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_11, pr_1049, pr_63647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_125153964743 : Nat.Prime 125153964743 :=
  lucas_cert 125153964743 5 5 [2, 17, 2579, 1427297]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_2579, pr_1427297])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_179299534877 : Nat.Prime 179299534877 :=
  lucas_cert 179299534877 2 5 [2, 2, 7, 11, 53, 73, 379, 397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_11, pr_53, pr_73, pr_379, pr_397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_234019827617 : Nat.Prime 234019827617 :=
  lucas_cert 234019827617 3 5 [2, 2, 2, 2, 2, 67, 127, 739, 1163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_67, pr_127, pr_739, pr_1163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_395871474293 : Nat.Prime 395871474293 :=
  lucas_cert 395871474293 2 5 [2, 2, 7, 41, 109, 3163631]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_41, pr_109, pr_3163631])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_406072181461 : Nat.Prime 406072181461 :=
  lucas_cert 406072181461 2 5 [2, 2, 3, 5, 11, 4871, 126311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_11, pr_4871, pr_126311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_682087901171 : Nat.Prime 682087901171 :=
  lucas_cert 682087901171 2 5 [2, 5, 13, 5246830009]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_5246830009])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_726584894969 : Nat.Prime 726584894969 :=
  lucas_cert 726584894969 3 5 [2, 2, 2, 337, 269504783]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_337, pr_269504783])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_791742948587 : Nat.Prime 791742948587 :=
  lucas_cert 791742948587 2 5 [2, 395871474293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_395871474293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1262887409479 : Nat.Prime 1262887409479 :=
  lucas_cert 1262887409479 6 6 [2, 3, 151, 1393915463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_151, pr_1393915463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1779973928671 : Nat.Prime 1779973928671 :=
  lucas_cert 1779973928671 3 6 [2, 3, 5, 7, 61, 349, 398143]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_61, pr_349, pr_398143])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2047497066917 : Nat.Prime 2047497066917 :=
  lucas_cert 2047497066917 2 6 [2, 2, 7, 5209, 14038183]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_5209, pr_14038183])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4315199443523 : Nat.Prime 4315199443523 :=
  lucas_cert 4315199443523 5 6 [2, 11, 307, 1597, 400069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_307, pr_1597, pr_400069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5682172949911 : Nat.Prime 5682172949911 :=
  lucas_cert 5682172949911 12 6 [2, 3, 3, 5, 31, 433, 751, 6263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_31, pr_433, pr_751, pr_6263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16937389168607 : Nat.Prime 16937389168607 :=
  lucas_cert 16937389168607 5 6 [2, 17, 23, 331, 65435243]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_23, pr_331, pr_65435243])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17461729203227 : Nat.Prime 17461729203227 :=
  lucas_cert 17461729203227 2 6 [2, 7, 7, 11, 829, 19539523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_11, pr_829, pr_19539523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26204717472347 : Nat.Prime 26204717472347 :=
  lucas_cert 26204717472347 5 6 [2, 7, 197, 9501347887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_197, pr_9501347887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35036617873937 : Nat.Prime 35036617873937 :=
  lucas_cert 35036617873937 3 6 [2, 2, 2, 2, 7, 83, 7541, 499801]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_83, pr_7541, pr_499801])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_47694301068643 : Nat.Prime 47694301068643 :=
  lucas_cert 47694301068643 2 6 [2, 3, 23, 23, 43, 1277, 273653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_23, pr_43, pr_1277, pr_273653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65143301569421 : Nat.Prime 65143301569421 :=
  lucas_cert 65143301569421 2 6 [2, 2, 5, 23, 31, 4568253967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_23, pr_31, pr_4568253967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_76463538759241 : Nat.Prime 76463538759241 :=
  lucas_cert 76463538759241 11 6 [2, 2, 2, 3, 5, 59, 14411, 749423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_59, pr_14411, pr_749423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_214426069275409 : Nat.Prime 214426069275409 :=
  lucas_cert 214426069275409 7 6 [2, 2, 2, 2, 3, 83, 53821804537]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_83, pr_53821804537])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_353473416091363 : Nat.Prime 353473416091363 :=
  lucas_cert 353473416091363 2 7 [2, 3, 7, 7, 5711, 7027, 29959]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_5711, pr_7027, pr_29959])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_810861401403659 : Nat.Prime 810861401403659 :=
  lucas_cert 810861401403659 2 7 [2, 11, 11, 31, 67, 4441, 363257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_11, pr_31, pr_67, pr_4441, pr_363257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_865118802936559 : Nat.Prime 865118802936559 :=
  lucas_cert 865118802936559 3 7 [2, 3, 331, 489977, 889039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_331, pr_489977, pr_889039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_964094242760707 : Nat.Prime 964094242760707 :=
  lucas_cert 964094242760707 3 7 [2, 3, 29, 337, 8389, 1959883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_29, pr_337, pr_8389, pr_1959883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_989488373332309 : Nat.Prime 989488373332309 :=
  lucas_cert 989488373332309 2 7 [2, 2, 3, 43, 103, 227, 82015873]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_43, pr_103, pr_227, pr_82015873])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1192364880572023 : Nat.Prime 1192364880572023 :=
  lucas_cert 1192364880572023 5 7 [2, 3, 251, 791742948587]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_251, pr_791742948587])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3182019260940647 : Nat.Prime 3182019260940647 :=
  lucas_cert 3182019260940647 5 7 [2, 7, 27953, 89819, 90527]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_27953, pr_89819, pr_90527])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4769459522288093 : Nat.Prime 4769459522288093 :=
  lucas_cert 4769459522288093 2 7 [2, 2, 1192364880572023]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1192364880572023])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5015435258374417 : Nat.Prime 5015435258374417 :=
  lucas_cert 5015435258374417 5 7 [2, 2, 2, 2, 3, 3, 79, 1151, 383039641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_79, pr_1151, pr_383039641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8135333576333333 : Nat.Prime 8135333576333333 :=
  lucas_cert 8135333576333333 2 7 [2, 2, 609593, 3336379181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_609593, pr_3336379181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14787970697180273 : Nat.Prime 14787970697180273 :=
  lucas_cert 14787970697180273 3 7 [2, 2, 2, 2, 73, 313, 32633, 1239551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_73, pr_313, pr_32633, pr_1239551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17670495028872163 : Nat.Prime 17670495028872163 :=
  lucas_cert 17670495028872163 2 7 [2, 3, 6667457, 441710011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_6667457, pr_441710011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70084436712553223 : Nat.Prime 70084436712553223 :=
  lucas_cert 70084436712553223 5 7 [2, 173, 3181, 37987, 1676281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_173, pr_3181, pr_37987, pr_1676281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_139741120293871777 : Nat.Prime 139741120293871777 :=
  lucas_cert 139741120293871777 5 8 [2, 2, 2, 2, 2, 3, 101, 239597, 60152023]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_101, pr_239597, pr_60152023])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_481481784803944033 : Nat.Prime 481481784803944033 :=
  lucas_cert 481481784803944033 5 8 [2, 2, 2, 2, 2, 3, 5015435258374417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5015435258374417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_491981122308467411 : Nat.Prime 491981122308467411 :=
  lucas_cert 491981122308467411 6 8 [2, 5, 31, 61, 317, 82072497203]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_31, pr_61, pr_317, pr_82072497203])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_587492521482839879 : Nat.Prime 587492521482839879 :=
  lucas_cert 587492521482839879 7 8 [2, 317, 27315599, 33923633]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_317, pr_27315599, pr_33923633])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_636993913286923151 : Nat.Prime 636993913286923151 :=
  lucas_cert 636993913286923151 11 8 [2, 5, 5, 7, 19, 23, 41, 101578534877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_19, pr_23, pr_41, pr_101578534877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2879908086021999883 : Nat.Prime 2879908086021999883 :=
  lucas_cert 2879908086021999883 2 8 [2, 3, 59, 8135333576333333]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_59, pr_8135333576333333])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3308655528385906079 : Nat.Prime 3308655528385906079 :=
  lucas_cert 3308655528385906079 29 8 [2, 709, 19633781, 118842391]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_709, pr_19633781, pr_118842391])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6578101192177164913 : Nat.Prime 6578101192177164913 :=
  lucas_cert 6578101192177164913 5 8 [2, 2, 2, 2, 3, 17, 397, 12289, 1652354929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_17, pr_397, pr_12289, pr_1652354929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17279448516131999299 : Nat.Prime 17279448516131999299 :=
  lucas_cert 17279448516131999299 2 8 [2, 3, 2879908086021999883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2879908086021999883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42007034230754173811 : Nat.Prime 42007034230754173811 :=
  lucas_cert 42007034230754173811 2 9 [2, 5, 17, 19, 32027, 406072181461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_19, pr_32027, pr_406072181461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_69117794064527997197 : Nat.Prime 69117794064527997197 :=
  lucas_cert 69117794064527997197 2 9 [2, 2, 17279448516131999299]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17279448516131999299])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_176565391515105202861 : Nat.Prime 176565391515105202861 :=
  lucas_cert 176565391515105202861 6 9 [2, 2, 3, 5, 617, 4769459522288093]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_617, pr_4769459522288093])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_210708825063558235331 : Nat.Prime 210708825063558235331 :=
  lucas_cert 210708825063558235331 6 9 [2, 5, 7, 7, 61, 193, 307, 118976482747]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_7, pr_61, pr_193, pr_307, pr_118976482747])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_296295255425199065887 : Nat.Prime 296295255425199065887 :=
  lucas_cert 296295255425199065887 3 9 [2, 3, 3, 106219, 2775067, 55843999]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_106219, pr_2775067, pr_55843999])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_383921346318777448073 : Nat.Prime 383921346318777448073 :=
  lucas_cert 383921346318777448073 3 9 [2, 2, 2, 47, 16889, 50993, 1185604711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_47, pr_16889, pr_50993, pr_1185604711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2918881575392712130939 : Nat.Prime 2918881575392712130939 :=
  lucas_cert 2918881575392712130939 2 9 [2, 3, 11, 59, 61, 139, 30893, 2861645341]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_59, pr_61, pr_139, pr_30893, pr_2861645341])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8273396493948627979081 : Nat.Prime 8273396493948627979081 :=
  lucas_cert 8273396493948627979081 23 10 [2, 2, 2, 3, 5, 11, 13, 383, 4973, 141443, 1789649]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_11, pr_13, pr_383, pr_4973, pr_141443, pr_1789649])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14143189112952632419639 : Nat.Prime 14143189112952632419639 :=
  lucas_cert 14143189112952632419639 3 10 [2, 3, 7, 347, 14897, 65143301569421]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_347, pr_14897, pr_65143301569421])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20889391852128636696389 : Nat.Prime 20889391852128636696389 :=
  lucas_cert 20889391852128636696389 2 10 [2, 2, 59, 17959, 21061, 234019827617]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_59, pr_17959, pr_21061, pr_234019827617])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_155285743288572277679887 : Nat.Prime 155285743288572277679887 :=
  lucas_cert 155285743288572277679887 7 10 [2, 3, 7, 37, 37, 83, 173, 1049, 179299534877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_37, pr_37, pr_83, pr_173, pr_1049, pr_179299534877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_441621578762815304595529 : Nat.Prime 441621578762815304595529 :=
  lucas_cert 441621578762815304595529 11 10 [2, 2, 2, 3, 3, 3, 19, 127, 1242221, 682087901171]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_19, pr_127, pr_1242221, pr_682087901171])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_477267217793570253856693 : Nat.Prime 477267217793570253856693 :=
  lucas_cert 477267217793570253856693 2 10 [2, 2, 3, 41, 7349, 115972733, 1138183703]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_41, pr_7349, pr_115972733, pr_1138183703])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1545284209196381562324047 : Nat.Prime 1545284209196381562324047 :=
  lucas_cert 1545284209196381562324047 5 11 [2, 31, 12172881349, 2047497066917]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_31, pr_12172881349, pr_2047497066917])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1643464247728189221623609 : Nat.Prime 1643464247728189221623609 :=
  lucas_cert 1643464247728189221623609 3 11 [2, 2, 2, 17, 173, 22541, 110491, 28046273581]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_173, pr_22541, pr_110491, pr_28046273581])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2912235565869917048636513 : Nat.Prime 2912235565869917048636513 :=
  lucas_cert 2912235565869917048636513 3 11 [2, 2, 2, 2, 2, 11, 8273396493948627979081]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_11, pr_8273396493948627979081])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3857194764289141165278097 : Nat.Prime 3857194764289141165278097 :=
  lucas_cert 3857194764289141165278097 5 11 [2, 2, 2, 2, 3, 23, 313, 2038470263, 5475878171]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_23, pr_313, pr_2038470263, pr_5475878171])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4868122671322098041565641 : Nat.Prime 4868122671322098041565641 :=
  lucas_cert 4868122671322098041565641 7 11 [2, 2, 2, 5, 317, 383921346318777448073]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_317, pr_383921346318777448073])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7641670808360088680058401 : Nat.Prime 7641670808360088680058401 :=
  lucas_cert 7641670808360088680058401 3 11 [2, 2, 2, 2, 2, 5, 5, 2887, 3308655528385906079]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_2887, pr_3308655528385906079])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_84777200971880470221268517 : Nat.Prime 84777200971880470221268517 :=
  lucas_cert 84777200971880470221268517 2 11 [2, 2, 13, 46532196509, 35036617873937]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_46532196509, pr_35036617873937])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_801341613186204178414427239 : Nat.Prime 801341613186204178414427239 :=
  lucas_cert 801341613186204178414427239 6 12 [2, 3, 3, 3, 3, 59, 1213, 69117794064527997197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_59, pr_1213, pr_69117794064527997197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8530674250842274717434530683 : Nat.Prime 8530674250842274717434530683 :=
  lucas_cert 8530674250842274717434530683 3 12 [2, 3, 3, 3, 331, 477267217793570253856693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_331, pr_477267217793570253856693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71901982815703174474240696979 : Nat.Prime 71901982815703174474240696979 :=
  lucas_cert 71901982815703174474240696979 6 12 [2, 7, 13, 3301, 6581, 1431916091, 12700315049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13, pr_3301, pr_6581, pr_1431916091, pr_12700315049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_84159375948762099254554456081 : Nat.Prime 84159375948762099254554456081 :=
  lucas_cert 84159375948762099254554456081 83 13 [2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 257, 421, 673, 859, 90841, 137089]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_7, pr_13, pr_17, pr_97, pr_257, pr_421, pr_673, pr_859, pr_90841, pr_137089])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_654131494089042678861627683071 : Nat.Prime 654131494089042678861627683071 :=
  lucas_cert 654131494089042678861627683071 13 13 [2, 3, 3, 5, 37, 43, 25873, 176565391515105202861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_37, pr_43, pr_25873, pr_176565391515105202861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1292321638187455252994177180183 : Nat.Prime 1292321638187455252994177180183 :=
  lucas_cert 1292321638187455252994177180183 5 13 [2, 631, 1262887409479, 810861401403659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_631, pr_1262887409479, pr_810861401403659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2265292692136971499959713898373 : Nat.Prime 2265292692136971499959713898373 :=
  lucas_cert 2265292692136971499959713898373 5 13 [2, 2, 3, 7, 11, 2647, 21283, 347713021, 125153964743]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_11, pr_2647, pr_21283, pr_347713021, pr_125153964743])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2647649373910205158468946067671 : Nat.Prime 2647649373910205158468946067671 :=
  lucas_cert 2647649373910205158468946067671 7 13 [2, 5, 7, 7, 137, 311, 2551, 1042333, 47694301068643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_7, pr_137, pr_311, pr_2551, pr_1042333, pr_47694301068643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3084455274061182239187540070069 : Nat.Prime 3084455274061182239187540070069 :=
  lucas_cert 3084455274061182239187540070069 2 13 [2, 2, 3, 41, 4057, 1545284209196381562324047]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_41, pr_4057, pr_1545284209196381562324047])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10873484624742299892727046671997 : Nat.Prime 10873484624742299892727046671997 :=
  lucas_cert 10873484624742299892727046671997 2 13 [2, 2, 37, 166363, 441621578762815304595529]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_37, pr_166363, pr_441621578762815304595529])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34720396273212657799920861294559 : Nat.Prime 34720396273212657799920861294559 :=
  lucas_cert 34720396273212657799920861294559 3 14 [2, 3, 3, 3, 41, 67, 79, 349, 2971, 38317, 3393367, 21976309]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_41, pr_67, pr_79, pr_349, pr_2971, pr_38317, pr_3393367, pr_21976309])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_246256895743988861950613659603447 : Nat.Prime 246256895743988861950613659603447 :=
  lucas_cert 246256895743988861950613659603447 3 14 [2, 3, 14061144619, 2918881575392712130939]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_14061144619, pr_2918881575392712130939])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_94966844667290070188436576237317579 : Nat.Prime 94966844667290070188436576237317579 :=
  lucas_cert 94966844667290070188436576237317579 2 15 [2, 660391, 71901982815703174474240696979]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_660391, pr_71901982815703174474240696979])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1689644420112891949976381541704883451271 : Nat.Prime 1689644420112891949976381541704883451271 :=
  lucas_cert 1689644420112891949976381541704883451271 14 17 [2, 5, 7, 43, 4003, 319589, 911321357, 481481784803944033]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_43, pr_4003, pr_319589, pr_911321357, pr_481481784803944033])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3803773132494907451218768884972990426761 : Nat.Prime 3803773132494907451218768884972990426761 :=
  lucas_cert 3803773132494907451218768884972990426761 3 17 [2, 2, 2, 5, 17, 378167, 537919, 16583201, 57140821, 29019527729]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_17, pr_378167, pr_537919, pr_16583201, pr_57140821, pr_29019527729])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1000132143146260122639761163749759667906629 : Nat.Prime 1000132143146260122639761163749759667906629 :=
  lucas_cert 1000132143146260122639761163749759667906629 2 18 [2, 2, 7, 1153, 2657, 5147, 2265292692136971499959713898373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_1153, pr_2657, pr_5147, pr_2265292692136971499959713898373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13331522248254961474085623235205659621078969 : Nat.Prime 13331522248254961474085623235205659621078969 :=
  lucas_cert 13331522248254961474085623235205659621078969 3 18 [2, 2, 2, 2539, 465317, 214426069275409, 6578101192177164913]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2539, pr_465317, pr_214426069275409, pr_6578101192177164913])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15572099129355798896268811889943375465524290399 : Nat.Prime 15572099129355798896268811889943375465524290399 :=
  lucas_cert 15572099129355798896268811889943375465524290399 3 20 [2, 3, 3547, 27031, 33779631871, 801341613186204178414427239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3547, pr_27031, pr_33779631871, pr_801341613186204178414427239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26693012026551688286164949958620483258358551879 : Nat.Prime 26693012026551688286164949958620483258358551879 :=
  lucas_cert 26693012026551688286164949958620483258358551879 7 20 [2, 179, 313, 1746139, 1803127, 76463538759241, 989488373332309]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_179, pr_313, pr_1746139, pr_1803127, pr_76463538759241, pr_989488373332309])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1438390199144030563364806863704510189429516419097 : Nat.Prime 1438390199144030563364806863704510189429516419097 :=
  lucas_cert 1438390199144030563364806863704510189429516419097 3 20 [2, 2, 2, 17, 331, 18911, 1689644420112891949976381541704883451271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_331, pr_18911, pr_1689644420112891949976381541704883451271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1609466651886691687398526211808955744617414344767 : Nat.Prime 1609466651886691687398526211808955744617414344767 :=
  lucas_cert 1609466651886691687398526211808955744617414344767 3 21 [2, 3, 3, 3, 17, 1753, 1000132143146260122639761163749759667906629]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_17, pr_1753, pr_1000132143146260122639761163749759667906629])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8578664669438047022041353464862076886559517385353 : Nat.Prime 8578664669438047022041353464862076886559517385353 :=
  lucas_cert 8578664669438047022041353464862076886559517385353 7 21 [2, 2, 2, 3, 3, 31, 353473416091363, 10873484624742299892727046671997]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_31, pr_353473416091363, pr_10873484624742299892727046671997])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9815639231755686605031317440031161584572466128599 : Nat.Prime 9815639231755686605031317440031161584572466128599 :=
  lucas_cert 9815639231755686605031317440031161584572466128599 3 21 [2, 3, 317, 5473694741, 3182019260940647, 296295255425199065887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_317, pr_5473694741, pr_3182019260940647, pr_296295255425199065887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_76490150923395684178472404003401860286655314439889 : Nat.Prime 76490150923395684178472404003401860286655314439889 :=
  lucas_cert 76490150923395684178472404003401860286655314439889 3 21 [2, 2, 2, 2, 307, 15572099129355798896268811889943375465524290399]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_307, pr_15572099129355798896268811889943375465524290399])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31597393499352550533461325194495505057616241965630051 : Nat.Prime 31597393499352550533461325194495505057616241965630051 :=
  lucas_cert 31597393499352550533461325194495505057616241965630051 2 22 [2, 3, 5, 5, 659, 23977, 13331522248254961474085623235205659621078969]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_659, pr_23977, pr_13331522248254961474085623235205659621078969])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_112177476474470525577861298937835338545723093134076373561 : Nat.Prime 112177476474470525577861298937835338545723093134076373561 :=
  lucas_cert 112177476474470525577861298937835338545723093134076373561 3 24 [2, 2, 2, 5, 37, 307, 2912235565869917048636513, 84777200971880470221268517]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_37, pr_307, pr_2912235565869917048636513, pr_84777200971880470221268517])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_294803681348959296477194164064643062187559537539328375831 : Nat.Prime 294803681348959296477194164064643062187559537539328375831 :=
  lucas_cert 294803681348959296477194164064643062187559537539328375831 3 24 [2, 3, 5, 311, 31597393499352550533461325194495505057616241965630051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_311, pr_31597393499352550533461325194495505057616241965630051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_849701021262424090496412781661061793109675112377291372417 : Nat.Prime 849701021262424090496412781661061793109675112377291372417 :=
  lucas_cert 849701021262424090496412781661061793109675112377291372417 3 24 [2, 2, 2, 2, 2, 2, 2, 1439, 1459, 66683, 7871443, 9208853, 654131494089042678861627683071]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_1439, pr_1459, pr_66683, pr_7871443, pr_9208853, pr_654131494089042678861627683071])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3280370358760955500521654595532371456934118475965377990371369 : Nat.Prime 3280370358760955500521654595532371456934118475965377990371369 :=
  lucas_cert 3280370358760955500521654595532371456934118475965377990371369 11 26 [2, 2, 2, 3, 3, 47, 602296781, 1609466651886691687398526211808955744617414344767]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_47, pr_602296781, pr_1609466651886691687398526211808955744617414344767])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18555393648630683868229284313709360336855095474246691696225599 : Nat.Prime 18555393648630683868229284313709360336855095474246691696225599 :=
  lucas_cert 18555393648630683868229284313709360336855095474246691696225599 3 26 [2, 3, 89, 349, 1499, 17461729203227, 3803773132494907451218768884972990426761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_89, pr_349, pr_1499, pr_17461729203227, pr_3803773132494907451218768884972990426761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51150302077955405399703056630432597821616222414888186036758567 : Nat.Prime 51150302077955405399703056630432597821616222414888186036758567 :=
  lucas_cert 51150302077955405399703056630432597821616222414888186036758567 7 26 [2, 3, 79, 127, 849701021262424090496412781661061793109675112377291372417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_79, pr_127, pr_849701021262424090496412781661061793109675112377291372417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_918503700453067540146063286749064007941553173270305837303983321 : Nat.Prime 918503700453067540146063286749064007941553173270305837303983321 :=
  lucas_cert 918503700453067540146063286749064007941553173270305837303983321 3 27 [2, 2, 2, 5, 7, 3280370358760955500521654595532371456934118475965377990371369]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_7, pr_3280370358760955500521654595532371456934118475965377990371369])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3375919937145056756380401737608551456226670679382620278426065423 : Nat.Prime 3375919937145056756380401737608551456226670679382620278426065423 :=
  lucas_cert 3375919937145056756380401737608551456226670679382620278426065423 3 27 [2, 3, 11, 51150302077955405399703056630432597821616222414888186036758567]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_51150302077955405399703056630432597821616222414888186036758567])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78778047326466742993612420842416198311394008068822475527239136925369 : Nat.Prime 78778047326466742993612420842416198311394008068822475527239136925369 :=
  lucas_cert 78778047326466742993612420842416198311394008068822475527239136925369 17 29 [2, 2, 2, 3, 67, 233, 337, 18251, 217933, 636993913286923151, 246256895743988861950613659603447]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_67, pr_233, pr_337, pr_18251, pr_217933, pr_636993913286923151, pr_246256895743988861950613659603447])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_554346309198841189738200247725749800421156685578702545439230498849139 : Nat.Prime 554346309198841189738200247725749800421156685578702545439230498849139 :=
  lucas_cert 554346309198841189738200247725749800421156685578702545439230498849139 6 29 [2, 7, 37, 317, 3375919937145056756380401737608551456226670679382620278426065423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_37, pr_317, pr_3375919937145056756380401737608551456226670679382620278426065423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_298542624980197463613767215333569428005686468835821253721796682625551919 : Nat.Prime 298542624980197463613767215333569428005686468835821253721796682625551919 :=
  lucas_cert 298542624980197463613767215333569428005686468835821253721796682625551919 7 30 [2, 7, 331, 26304689, 5682172949911, 139741120293871777, 3084455274061182239187540070069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_331, pr_26304689, pr_5682172949911, pr_139741120293871777, pr_3084455274061182239187540070069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_841462035388400254709200130801140475354660321983340709246797058685767257 : Nat.Prime 841462035388400254709200130801140475354660321983340709246797058685767257 :=
  lucas_cert 841462035388400254709200130801140475354660321983340709246797058685767257 3 30 [2, 2, 2, 337, 430085009, 7641670808360088680058401, 94966844667290070188436576237317579]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_337, pr_430085009, pr_7641670808360088680058401, pr_94966844667290070188436576237317579])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20270345302545987116040069442814496729341666112096057885992643120463337596490211193 : Nat.Prime 20270345302545987116040069442814496729341666112096057885992643120463337596490211193 :=
  lucas_cert 20270345302545987116040069442814496729341666112096057885992643120463337596490211193 7 35 [2, 2, 2, 3, 3, 17, 199, 347, 1259, 847368419, 26204717472347, 8578664669438047022041353464862076886559517385353]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_17, pr_199, pr_347, pr_1259, pr_847368419, pr_26204717472347, pr_8578664669438047022041353464862076886559517385353])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 : Nat.Prime 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 :=
  lucas_cert 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 7 37 [2, 2, 2, 3, 311, 39439, 148873, 516319099, 17670495028872163, 42007034230754173811, 1292321638187455252994177180183]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_311, pr_39439, pr_148873, pr_516319099, pr_17670495028872163, pr_42007034230754173811, pr_1292321638187455252994177180183])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 : Nat.Prime 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 :=
  lucas_cert 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 7 39 [2, 3, 5, 7, 13, 13, 17, 53, 79, 157, 241, 313, 1249, 1613, 2731, 3121, 8191, 21841, 121369, 858001, 22366891, 308761441, 84159375948762099254554456081]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_13, pr_13, pr_17, pr_53, pr_79, pr_157, pr_241, pr_313, pr_1249, pr_1613, pr_2731, pr_3121, pr_8191, pr_21841, pr_121369, pr_858001, pr_22366891, pr_308761441, pr_84159375948762099254554456081])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2911655263127443408820648419025953647142046819917504655442619029163492980939432163976096966699987 : Nat.Prime 2911655263127443408820648419025953647142046819917504655442619029163492980939432163976096966699987 :=
  lucas_cert 2911655263127443408820648419025953647142046819917504655442619029163492980939432163976096966699987 5 41 [2, 13, 19, 349, 880199, 20889391852128636696389, 918503700453067540146063286749064007941553173270305837303983321]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_19, pr_349, pr_880199, pr_20889391852128636696389, pr_918503700453067540146063286749064007941553173270305837303983321])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 : Nat.Prime 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 :=
  lucas_cert 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 5 44 [2, 347, 4153, 730753, 1505447, 35374479827, 47635010587, 70084436712553223, 155285743288572277679887, 1643464247728189221623609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_347, pr_4153, pr_730753, pr_1505447, pr_35374479827, pr_47635010587, pr_70084436712553223, pr_155285743288572277679887, pr_1643464247728189221623609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  · exact key [3, 14608903, 85798519, 1249678499, 23487583303, 78952752017, 4315199443523, 210708825063558235331, 76490150923395684178472404003401860286655314439889, 112177476474470525577861298937835338545723093134076373561]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_14608903, pr_85798519, pr_1249678499, pr_23487583303, pr_78952752017, pr_4315199443523, pr_210708825063558235331, pr_76490150923395684178472404003401860286655314439889, pr_112177476474470525577861298937835338545723093134076373561])
      (by decide +kernel)
  · exact key [3, 64067, 5344847, 2647649373910205158468946067671, 294803681348959296477194164064643062187559537539328375831, 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_64067, pr_5344847, pr_2647649373910205158468946067671, pr_294803681348959296477194164064643062187559537539328375831, pr_21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249])
      (by decide +kernel)
  · exact key [3, 10960009, 14787970697180273, 3857194764289141165278097, 26693012026551688286164949958620483258358551879, 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_10960009, pr_14787970697180273, pr_3857194764289141165278097, pr_26693012026551688286164949958620483258358551879, pr_5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731])
      (by decide +kernel)
  · exact key [3, 9511, 326330579, 491981122308467411, 587492521482839879, 4868122671322098041565641, 9815639231755686605031317440031161584572466128599, 554346309198841189738200247725749800421156685578702545439230498849139]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_9511, pr_326330579, pr_491981122308467411, pr_587492521482839879, pr_4868122671322098041565641, pr_9815639231755686605031317440031161584572466128599, pr_554346309198841189738200247725749800421156685578702545439230498849139])
      (by decide +kernel)
  · exact key [3, 5297, 2983001129, 7520796641, 16937389168607, 865118802936559, 8530674250842274717434530683, 1438390199144030563364806863704510189429516419097, 298542624980197463613767215333569428005686468835821253721796682625551919]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_5297, pr_2983001129, pr_7520796641, pr_16937389168607, pr_865118802936559, pr_8530674250842274717434530683, pr_1438390199144030563364806863704510189429516419097, pr_298542624980197463613767215333569428005686468835821253721796682625551919])
      (by decide +kernel)
  · exact key [3, 18199, 21569, 2806537, 5333388961, 95763203297, 726584894969, 964094242760707, 78778047326466742993612420842416198311394008068822475527239136925369, 841462035388400254709200130801140475354660321983340709246797058685767257]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_18199, pr_21569, pr_2806537, pr_5333388961, pr_95763203297, pr_726584894969, pr_964094242760707, pr_78778047326466742993612420842416198311394008068822475527239136925369, pr_841462035388400254709200130801140475354660321983340709246797058685767257])
      (by decide +kernel)
  · exact key [3, 14143189112952632419639, 20270345302545987116040069442814496729341666112096057885992643120463337596490211193, 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_3, pr_14143189112952632419639, pr_20270345302545987116040069442814496729341666112096057885992643120463337596490211193, pr_95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443])
      (by decide +kernel)
  · exact key [3, 131282633, 1779973928671, 34720396273212657799920861294559, 18555393648630683868229284313709360336855095474246691696225599, 2911655263127443408820648419025953647142046819917504655442619029163492980939432163976096966699987]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_131282633, pr_1779973928671, pr_34720396273212657799920861294559, pr_18555393648630683868229284313709360336855095474246691696225599, pr_2911655263127443408820648419025953647142046819917504655442619029163492980939432163976096966699987])
      (by decide +kernel)

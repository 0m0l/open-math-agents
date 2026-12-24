import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3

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

theorem pr_127 : Nat.Prime 127 := by norm_num

theorem pr_137 : Nat.Prime 137 := by norm_num

theorem pr_139 : Nat.Prime 139 := by norm_num

theorem pr_149 : Nat.Prime 149 := by norm_num

theorem pr_151 : Nat.Prime 151 := by norm_num

theorem pr_167 : Nat.Prime 167 := by norm_num

theorem pr_179 : Nat.Prime 179 := by norm_num

theorem pr_191 : Nat.Prime 191 := by norm_num

theorem pr_199 : Nat.Prime 199 := by norm_num

theorem pr_229 : Nat.Prime 229 := by norm_num

theorem pr_257 : Nat.Prime 257 := by norm_num

theorem pr_269 : Nat.Prime 269 := by norm_num

theorem pr_353 : Nat.Prime 353 := by norm_num

theorem pr_359 : Nat.Prime 359 := by norm_num

theorem pr_389 : Nat.Prime 389 := by norm_num

theorem pr_397 : Nat.Prime 397 := by norm_num

theorem pr_419 : Nat.Prime 419 := by norm_num

theorem pr_421 : Nat.Prime 421 := by norm_num

theorem pr_433 : Nat.Prime 433 := by norm_num

theorem pr_461 : Nat.Prime 461 := by norm_num

theorem pr_467 : Nat.Prime 467 := by norm_num

theorem pr_491 : Nat.Prime 491 := by norm_num

theorem pr_499 : Nat.Prime 499 := by norm_num

theorem pr_503 : Nat.Prime 503 := by norm_num

theorem pr_661 : Nat.Prime 661 := by norm_num

theorem pr_683 : Nat.Prime 683 := by norm_num

theorem pr_739 : Nat.Prime 739 := by norm_num

theorem pr_787 : Nat.Prime 787 := by norm_num

theorem pr_827 : Nat.Prime 827 := by norm_num

theorem pr_839 : Nat.Prime 839 := by norm_num

theorem pr_859 : Nat.Prime 859 := by norm_num

theorem pr_941 : Nat.Prime 941 := by norm_num

theorem pr_983 : Nat.Prime 983 := by norm_num

theorem pr_1021 : Nat.Prime 1021 := by norm_num

theorem pr_1069 : Nat.Prime 1069 := by norm_num

theorem pr_1163 : Nat.Prime 1163 := by norm_num

theorem pr_1373 : Nat.Prime 1373 := by norm_num

theorem pr_1493 : Nat.Prime 1493 := by norm_num

theorem pr_1601 : Nat.Prime 1601 := by norm_num

theorem pr_1693 : Nat.Prime 1693 := by norm_num

theorem pr_1741 : Nat.Prime 1741 := by norm_num

theorem pr_1789 : Nat.Prime 1789 := by norm_num

theorem pr_1907 : Nat.Prime 1907 := by norm_num

theorem pr_1979 : Nat.Prime 1979 := by norm_num

theorem pr_2099 : Nat.Prime 2099 := by norm_num

theorem pr_2131 : Nat.Prime 2131 := by norm_num

theorem pr_2141 : Nat.Prime 2141 := by norm_num

theorem pr_2161 : Nat.Prime 2161 := by norm_num

theorem pr_2203 : Nat.Prime 2203 := by norm_num

theorem pr_2207 : Nat.Prime 2207 := by norm_num

theorem pr_2411 : Nat.Prime 2411 := by norm_num

theorem pr_2689 : Nat.Prime 2689 := by norm_num

theorem pr_2693 : Nat.Prime 2693 := by norm_num

theorem pr_2731 : Nat.Prime 2731 := by norm_num

theorem pr_2777 : Nat.Prime 2777 := by norm_num

theorem pr_2879 : Nat.Prime 2879 := by norm_num

theorem pr_3181 : Nat.Prime 3181 := by norm_num

theorem pr_3581 : Nat.Prime 3581 := by norm_num

theorem pr_3727 : Nat.Prime 3727 := by norm_num

theorem pr_3769 : Nat.Prime 3769 := by norm_num

theorem pr_3797 : Nat.Prime 3797 := by norm_num

theorem pr_4657 : Nat.Prime 4657 := by norm_num

theorem pr_4673 : Nat.Prime 4673 := by norm_num

theorem pr_4799 : Nat.Prime 4799 := by norm_num

theorem pr_7583 : Nat.Prime 7583 := by norm_num

theorem pr_7699 : Nat.Prime 7699 := by norm_num

theorem pr_7919 : Nat.Prime 7919 := by norm_num

theorem pr_8609 : Nat.Prime 8609 := by norm_num

theorem pr_10529 : Nat.Prime 10529 :=
  lucas_cert 10529 3 2 [2, 2, 2, 2, 2, 7, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10691 : Nat.Prime 10691 :=
  lucas_cert 10691 2 2 [2, 5, 1069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_1069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12097 : Nat.Prime 12097 :=
  lucas_cert 12097 5 2 [2, 2, 2, 2, 2, 2, 3, 3, 3, 7]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_7])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12143 : Nat.Prime 12143 :=
  lucas_cert 12143 10 2 [2, 13, 467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12799 : Nat.Prime 12799 :=
  lucas_cert 12799 13 2 [2, 3, 3, 3, 3, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14249 : Nat.Prime 14249 :=
  lucas_cert 14249 3 2 [2, 2, 2, 13, 137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15091 : Nat.Prime 15091 :=
  lucas_cert 15091 2 2 [2, 3, 5, 503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16987 : Nat.Prime 16987 :=
  lucas_cert 16987 3 2 [2, 3, 19, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17519 : Nat.Prime 17519 :=
  lucas_cert 17519 13 2 [2, 19, 461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17657 : Nat.Prime 17657 :=
  lucas_cert 17657 3 2 [2, 2, 2, 2207]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2207])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17737 : Nat.Prime 17737 :=
  lucas_cert 17737 7 2 [2, 2, 2, 3, 739]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_739])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20011 : Nat.Prime 20011 :=
  lucas_cert 20011 12 2 [2, 3, 5, 23, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_23, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20959 : Nat.Prime 20959 :=
  lucas_cert 20959 7 2 [2, 3, 7, 499]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_499])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24749 : Nat.Prime 24749 :=
  lucas_cert 24749 2 2 [2, 2, 23, 269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25693 : Nat.Prime 25693 :=
  lucas_cert 25693 2 2 [2, 2, 3, 2141]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_2141])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28393 : Nat.Prime 28393 :=
  lucas_cert 28393 15 2 [2, 2, 2, 3, 7, 13, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_13, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28409 : Nat.Prime 28409 :=
  lucas_cert 28409 3 2 [2, 2, 2, 53, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_53, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28499 : Nat.Prime 28499 :=
  lucas_cert 28499 2 2 [2, 14249]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_14249])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32203 : Nat.Prime 32203 :=
  lucas_cert 32203 2 2 [2, 3, 3, 1789]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1789])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34549 : Nat.Prime 34549 :=
  lucas_cert 34549 2 2 [2, 2, 3, 2879]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_2879])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40849 : Nat.Prime 40849 :=
  lucas_cert 40849 11 2 [2, 2, 2, 2, 3, 23, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_23, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41627 : Nat.Prime 41627 :=
  lucas_cert 41627 2 2 [2, 13, 1601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_1601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41981 : Nat.Prime 41981 :=
  lucas_cert 41981 2 2 [2, 2, 5, 2099]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_2099])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51197 : Nat.Prime 51197 :=
  lucas_cert 51197 2 2 [2, 2, 12799]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_12799])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_82241 : Nat.Prime 82241 :=
  lucas_cert 82241 3 3 [2, 2, 2, 2, 2, 2, 5, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_87473 : Nat.Prime 87473 :=
  lucas_cert 87473 5 3 [2, 2, 2, 2, 7, 11, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_11, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_93463 : Nat.Prime 93463 :=
  lucas_cert 93463 3 3 [2, 3, 37, 421]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_37, pr_421])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_95261 : Nat.Prime 95261 :=
  lucas_cert 95261 2 3 [2, 2, 5, 11, 433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_11, pr_433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_112939 : Nat.Prime 112939 :=
  lucas_cert 112939 10 3 [2, 3, 7, 2689]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_2689])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_128813 : Nat.Prime 128813 :=
  lucas_cert 128813 2 3 [2, 2, 32203]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_32203])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_141257 : Nat.Prime 141257 :=
  lucas_cert 141257 3 3 [2, 2, 2, 17657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_154159 : Nat.Prime 154159 :=
  lucas_cert 154159 3 3 [2, 3, 25693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_25693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_156691 : Nat.Prime 156691 :=
  lucas_cert 156691 2 3 [2, 3, 3, 5, 1741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_1741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_163673 : Nat.Prime 163673 :=
  lucas_cert 163673 3 3 [2, 2, 2, 41, 499]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_41, pr_499])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_175393 : Nat.Prime 175393 :=
  lucas_cert 175393 15 3 [2, 2, 2, 2, 2, 3, 3, 3, 7, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_175687 : Nat.Prime 175687 :=
  lucas_cert 175687 6 3 [2, 3, 7, 47, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_47, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_190523 : Nat.Prime 190523 :=
  lucas_cert 190523 2 3 [2, 95261]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_95261])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_217121 : Nat.Prime 217121 :=
  lucas_cert 217121 3 3 [2, 2, 2, 2, 2, 5, 23, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_23, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_222161 : Nat.Prime 222161 :=
  lucas_cert 222161 3 3 [2, 2, 2, 2, 5, 2777]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_2777])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_381047 : Nat.Prime 381047 :=
  lucas_cert 381047 5 3 [2, 190523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_190523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_434243 : Nat.Prime 434243 :=
  lucas_cert 434243 2 3 [2, 217121]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_217121])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_621883 : Nat.Prime 621883 :=
  lucas_cert 621883 3 3 [2, 3, 3, 34549]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_34549])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_720397 : Nat.Prime 720397 :=
  lucas_cert 720397 2 3 [2, 2, 3, 3, 20011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_20011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_726989 : Nat.Prime 726989 :=
  lucas_cert 726989 2 3 [2, 2, 17, 10691]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_10691])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_774811 : Nat.Prime 774811 :=
  lucas_cert 774811 2 3 [2, 3, 3, 5, 8609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_8609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_825347 : Nat.Prime 825347 :=
  lucas_cert 825347 5 3 [2, 499, 827]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_499, pr_827])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1020013 : Nat.Prime 1020013 :=
  lucas_cert 1020013 13 3 [2, 2, 3, 7, 12143]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_12143])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1056371 : Nat.Prime 1056371 :=
  lucas_cert 1056371 2 3 [2, 5, 7, 15091]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_15091])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1339627 : Nat.Prime 1339627 :=
  lucas_cert 1339627 3 3 [2, 3, 29, 7699]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_29, pr_7699])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1464461 : Nat.Prime 1464461 :=
  lucas_cert 1464461 2 3 [2, 2, 5, 37, 1979]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_37, pr_1979])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1698701 : Nat.Prime 1698701 :=
  lucas_cert 1698701 2 3 [2, 2, 5, 5, 16987]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_16987])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1803383 : Nat.Prime 1803383 :=
  lucas_cert 1803383 5 3 [2, 7, 128813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_128813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1846811 : Nat.Prime 1846811 :=
  lucas_cert 1846811 6 3 [2, 5, 7, 7, 3769]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_7, pr_3769])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2104717 : Nat.Prime 2104717 :=
  lucas_cert 2104717 5 3 [2, 2, 3, 175393]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_175393])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2185723 : Nat.Prime 2185723 :=
  lucas_cert 2185723 7 3 [2, 3, 3, 7, 11, 19, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_11, pr_19, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3217243 : Nat.Prime 3217243 :=
  lucas_cert 3217243 3 3 [2, 3, 7, 7, 31, 353]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_31, pr_353])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3240119 : Nat.Prime 3240119 :=
  lucas_cert 3240119 7 3 [2, 7, 199, 1163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_199, pr_1163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3320521 : Nat.Prime 3320521 :=
  lucas_cert 3320521 22 3 [2, 2, 2, 3, 5, 7, 59, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_59, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4820183 : Nat.Prime 4820183 :=
  lucas_cert 4820183 5 3 [2, 59, 40849]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_59, pr_40849])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6381343 : Nat.Prime 6381343 :=
  lucas_cert 6381343 5 3 [2, 3, 3, 3, 3, 11, 3581]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_11, pr_3581])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7707719 : Nat.Prime 7707719 :=
  lucas_cert 7707719 13 3 [2, 47, 167, 491]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_47, pr_167, pr_491])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7922723 : Nat.Prime 7922723 :=
  lucas_cert 7922723 2 3 [2, 139, 28499]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_139, pr_28499])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12552941 : Nat.Prime 12552941 :=
  lucas_cert 12552941 2 3 [2, 2, 5, 23, 29, 941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_23, pr_29, pr_941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18499081 : Nat.Prime 18499081 :=
  lucas_cert 18499081 11 4 [2, 2, 2, 3, 5, 154159]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_154159])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27097831 : Nat.Prime 27097831 :=
  lucas_cert 27097831 6 4 [2, 3, 3, 5, 17, 89, 199]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_17, pr_89, pr_199])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28815881 : Nat.Prime 28815881 :=
  lucas_cert 28815881 3 4 [2, 2, 2, 5, 720397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_720397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36349871 : Nat.Prime 36349871 :=
  lucas_cert 36349871 17 4 [2, 5, 71, 51197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_71, pr_51197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42346067 : Nat.Prime 42346067 :=
  lucas_cert 42346067 2 4 [2, 7, 1373, 2203]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_1373, pr_2203])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_47536339 : Nat.Prime 47536339 :=
  lucas_cert 47536339 2 4 [2, 3, 7922723]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7922723])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48386537 : Nat.Prime 48386537 :=
  lucas_cert 48386537 3 4 [2, 2, 2, 11, 31, 17737]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_31, pr_17737])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53147021 : Nat.Prime 53147021 :=
  lucas_cert 53147021 2 4 [2, 2, 5, 23, 31, 3727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_23, pr_31, pr_3727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61176403 : Nat.Prime 61176403 :=
  lucas_cert 61176403 3 4 [2, 3, 3, 7, 7, 139, 499]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_7, pr_139, pr_499])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65759657 : Nat.Prime 65759657 :=
  lucas_cert 65759657 3 4 [2, 2, 2, 37, 222161]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_37, pr_222161])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_74950373 : Nat.Prime 74950373 :=
  lucas_cert 74950373 2 4 [2, 2, 7, 353, 7583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_353, pr_7583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_97104061 : Nat.Prime 97104061 :=
  lucas_cert 97104061 2 4 [2, 2, 3, 3, 5, 19, 28393]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_19, pr_28393])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_100423529 : Nat.Prime 100423529 :=
  lucas_cert 100423529 3 4 [2, 2, 2, 12552941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_12552941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_189424531 : Nat.Prime 189424531 :=
  lucas_cert 189424531 3 4 [2, 3, 3, 5, 2104717]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_2104717])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_765765673 : Nat.Prime 765765673 :=
  lucas_cert 765765673 5 4 [2, 2, 2, 3, 7, 43, 71, 1493]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_43, pr_71, pr_1493])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2930950951 : Nat.Prime 2930950951 :=
  lucas_cert 2930950951 3 4 [2, 3, 5, 5, 23, 23, 43, 859]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_23, pr_23, pr_43, pr_859])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9701023499 : Nat.Prime 9701023499 :=
  lucas_cert 9701023499 2 5 [2, 179, 27097831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_179, pr_27097831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17585705707 : Nat.Prime 17585705707 :=
  lucas_cert 17585705707 3 5 [2, 3, 2930950951]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2930950951])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40732698563 : Nat.Prime 40732698563 :=
  lucas_cert 40732698563 2 5 [2, 23, 661, 1339627]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_661, pr_1339627])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44164403893 : Nat.Prime 44164403893 :=
  lucas_cert 44164403893 6 5 [2, 2, 3, 3, 7, 2131, 82241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_7, pr_2131, pr_82241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52135572311 : Nat.Prime 52135572311 :=
  lucas_cert 52135572311 7 5 [2, 5, 19, 43, 6381343]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_19, pr_43, pr_6381343])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_81095836013 : Nat.Prime 81095836013 :=
  lucas_cert 81095836013 2 5 [2, 2, 419, 48386537]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_419, pr_48386537])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_118380893431 : Nat.Prime 118380893431 :=
  lucas_cert 118380893431 3 5 [2, 3, 5, 107, 4657, 7919]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_107, pr_4657, pr_7919])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_135759435241 : Nat.Prime 135759435241 :=
  lucas_cert 135759435241 7 5 [2, 2, 2, 3, 5, 11, 13, 1693, 4673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_11, pr_13, pr_1693, pr_4673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_169211469811 : Nat.Prime 169211469811 :=
  lucas_cert 169211469811 12 5 [2, 3, 5, 31, 419, 434243]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_31, pr_419, pr_434243])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_180951818521 : Nat.Prime 180951818521 :=
  lucas_cert 180951818521 7 5 [2, 2, 2, 3, 5, 11, 29, 191, 24749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_11, pr_29, pr_191, pr_24749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_601463456939 : Nat.Prime 601463456939 :=
  lucas_cert 601463456939 2 5 [2, 31, 9701023499]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_31, pr_9701023499])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1459256265781 : Nat.Prime 1459256265781 :=
  lucas_cert 1459256265781 11 6 [2, 2, 3, 5, 73, 151, 1021, 2161]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_73, pr_151, pr_1021, pr_2161])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6207820729933 : Nat.Prime 6207820729933 :=
  lucas_cert 6207820729933 2 6 [2, 2, 3, 2731, 189424531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_2731, pr_189424531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7304499479957 : Nat.Prime 7304499479957 :=
  lucas_cert 7304499479957 3 6 [2, 2, 7, 141257, 1846811]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_141257, pr_1846811])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7883269999117 : Nat.Prime 7883269999117 :=
  lucas_cert 7883269999117 2 6 [2, 2, 3, 621883, 1056371]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_621883, pr_1056371])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25526656836511 : Nat.Prime 25526656836511 :=
  lucas_cert 25526656836511 31 6 [2, 3, 5, 37, 229, 100423529]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_37, pr_229, pr_100423529])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_110097436327057 : Nat.Prime 110097436327057 :=
  lucas_cert 110097436327057 15 6 [2, 2, 2, 2, 3, 3, 3, 3, 109, 491, 499, 3181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_109, pr_491, pr_499, pr_3181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_118405415012317 : Nat.Prime 118405415012317 :=
  lucas_cert 118405415012317 2 6 [2, 2, 3, 43, 156691, 1464461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_43, pr_156691, pr_1464461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_146619870696137 : Nat.Prime 146619870696137 :=
  lucas_cert 146619870696137 3 6 [2, 2, 2, 257, 41981, 1698701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_257, pr_41981, pr_1698701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_157651399217231 : Nat.Prime 157651399217231 :=
  lucas_cert 157651399217231 17 6 [2, 5, 499, 17519, 1803383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_499, pr_17519, pr_1803383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_238064155414733 : Nat.Prime 238064155414733 :=
  lucas_cert 238064155414733 2 6 [2, 2, 3217243, 18499081]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3217243, pr_18499081])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_575657420297023 : Nat.Prime 575657420297023 :=
  lucas_cert 575657420297023 3 7 [2, 3, 3, 3, 3, 3, 7, 169211469811]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_7, pr_169211469811])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_768291998367191 : Nat.Prime 768291998367191 :=
  lucas_cert 768291998367191 7 7 [2, 5, 11, 59, 118380893431]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_59, pr_118380893431])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1536583996734383 : Nat.Prime 1536583996734383 :=
  lucas_cert 1536583996734383 5 7 [2, 768291998367191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_768291998367191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2136515753304781 : Nat.Prime 2136515753304781 :=
  lucas_cert 2136515753304781 2 7 [2, 2, 3, 5, 683, 52135572311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_683, pr_52135572311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7104324900739021 : Nat.Prime 7104324900739021 :=
  lucas_cert 7104324900739021 2 7 [2, 2, 3, 5, 118405415012317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_118405415012317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9853691328662263 : Nat.Prime 9853691328662263 :=
  lucas_cert 9853691328662263 5 7 [2, 3, 12097, 135759435241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_12097, pr_135759435241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_81049307450005249 : Nat.Prime 81049307450005249 :=
  lucas_cert 81049307450005249 14 8 [2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 6207820729933]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_17, pr_6207820729933])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1999934063708168999 : Nat.Prime 1999934063708168999 :=
  lucas_cert 1999934063708168999 11 8 [2, 19, 4799, 112939, 97104061]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_4799, pr_112939, pr_97104061])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2206534619310573989 : Nat.Prime 2206534619310573989 :=
  lucas_cert 2206534619310573989 2 8 [2, 2, 359, 1536583996734383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_359, pr_1536583996734383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3457167664932752627 : Nat.Prime 3457167664932752627 :=
  lucas_cert 3457167664932752627 2 8 [2, 53, 137, 238064155414733]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_53, pr_137, pr_238064155414733])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6976447052525718623 : Nat.Prime 6976447052525718623 :=
  lucas_cert 6976447052525718623 5 8 [2, 491, 7104324900739021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_491, pr_7104324900739021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_110009295588284235569 : Nat.Prime 110009295588284235569 :=
  lucas_cert 110009295588284235569 3 9 [2, 2, 2, 2, 59, 839, 4820183, 28815881]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_59, pr_839, pr_4820183, pr_28815881])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_160801825980810414017 : Nat.Prime 160801825980810414017 :=
  lucas_cert 160801825980810414017 3 9 [2, 2, 2, 2, 2, 2, 31, 81049307450005249]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_31, pr_81049307450005249])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_270553567864374782861 : Nat.Prime 270553567864374782861 :=
  lucas_cert 270553567864374782861 2 9 [2, 2, 5, 1907, 87473, 81095836013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_1907, pr_87473, pr_81095836013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11788941737420686458071 : Nat.Prime 11788941737420686458071 :=
  lucas_cert 11788941737420686458071 7 10 [2, 5, 11, 31, 3457167664932752627]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_31, pr_3457167664932752627])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31384213872267474811877 : Nat.Prime 31384213872267474811877 :=
  lucas_cert 31384213872267474811877 2 10 [2, 2, 29, 270553567864374782861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_29, pr_270553567864374782861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15395951896033322050978817 : Nat.Prime 15395951896033322050978817 :=
  lucas_cert 15395951896033322050978817 3 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 389, 491, 175687, 40732698563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_11, pr_389, pr_491, pr_175687, pr_40732698563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_274840568792399917885308571 : Nat.Prime 274840568792399917885308571 :=
  lucas_cert 274840568792399917885308571 11 11 [2, 3, 3, 5, 7, 17, 17585705707, 1459256265781]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_17, pr_17585705707, pr_1459256265781])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1066728014139167418863405897 : Nat.Prime 1066728014139167418863405897 :=
  lucas_cert 1066728014139167418863405897 3 12 [2, 2, 2, 7, 101, 397, 3240119, 146619870696137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_101, pr_397, pr_3240119, pr_146619870696137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1192425792950157874662150001 : Nat.Prime 1192425792950157874662150001 :=
  lucas_cert 1192425792950157874662150001 7 12 [2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 5, 499, 726989, 7304499479957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_5, pr_5, pr_5, pr_499, pr_726989, pr_7304499479957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2816450302437536468728580623 : Nat.Prime 2816450302437536468728580623 :=
  lucas_cert 2816450302437536468728580623 3 12 [2, 3, 3, 3, 11, 601463456939, 7883269999117]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_11, pr_601463456939, pr_7883269999117])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19970905118623195851890562673 : Nat.Prime 19970905118623195851890562673 :=
  lucas_cert 19970905118623195851890562673 5 12 [2, 2, 2, 2, 3, 3, 3, 3, 491, 31384213872267474811877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_491, pr_31384213872267474811877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39538135224474258544947174667 : Nat.Prime 39538135224474258544947174667 :=
  lucas_cert 39538135224474258544947174667 2 12 [2, 3, 7, 61, 2693, 36349871, 157651399217231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_61, pr_2693, pr_36349871, pr_157651399217231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1998447222711143545931606352264121 : Nat.Prime 1998447222711143545931606352264121 :=
  lucas_cert 1998447222711143545931606352264121 11 14 [2, 2, 2, 3, 5, 499, 1020013, 3320521, 9853691328662263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_499, pr_1020013, pr_3320521, pr_9853691328662263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3785685006557820238072175808467809 : Nat.Prime 3785685006557820238072175808467809 :=
  lucas_cert 3785685006557820238072175808467809 7 14 [2, 2, 2, 2, 2, 3, 3797, 74950373, 765765673, 180951818521]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3797, pr_74950373, pr_765765673, pr_180951818521])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_146914251593935526170526548334355481 : Nat.Prime 146914251593935526170526548334355481 :=
  lucas_cert 146914251593935526170526548334355481 7 15 [2, 2, 2, 3, 3, 3, 3, 5, 11, 28409, 65759657, 2206534619310573989]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_11, pr_28409, pr_65759657, pr_2206534619310573989])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3717542676439779473786876643915388439 : Nat.Prime 3717542676439779473786876643915388439 :=
  lucas_cert 3717542676439779473786876643915388439 37 16 [2, 491, 3785685006557820238072175808467809]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_491, pr_3785685006557820238072175808467809])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3563269486977651154759062020950904488457 : Nat.Prime 3563269486977651154759062020950904488457 :=
  lucas_cert 3563269486977651154759062020950904488457 3 17 [2, 2, 2, 13, 17, 491, 25526656836511, 160801825980810414017]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_17, pr_491, pr_25526656836511, pr_160801825980810414017])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14797326616665978116353515926860025681383 : Nat.Prime 14797326616665978116353515926860025681383 :=
  lucas_cert 14797326616665978116353515926860025681383 21 17 [2, 3, 3, 491, 42346067, 39538135224474258544947174667]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_491, pr_42346067, pr_39538135224474258544947174667])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2919910030117928358972345737525600418328685524151 : Nat.Prime 2919910030117928358972345737525600418328685524151 :=
  lucas_cert 2919910030117928358972345737525600418328685524151 13 21 [2, 5, 5, 31, 127, 2185723, 575657420297023, 11788941737420686458071]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_31, pr_127, pr_2185723, pr_575657420297023, pr_11788941737420686458071])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1575585587524885013687391114684244158499565933913187 : Nat.Prime 1575585587524885013687391114684244158499565933913187 :=
  lucas_cert 1575585587524885013687391114684244158499565933913187 3 22 [2, 3, 89, 499, 47536339, 44164403893, 2816450302437536468728580623]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_89, pr_499, pr_47536339, pr_44164403893, pr_2816450302437536468728580623])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35137888682991172687207804802805853896809097192922393 : Nat.Prime 35137888682991172687207804802805853896809097192922393 :=
  lucas_cert 35137888682991172687207804802805853896809097192922393 7 22 [2, 2, 2, 3, 499, 787, 41627, 381047, 2136515753304781, 110009295588284235569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_499, pr_787, pr_41627, pr_381047, pr_2136515753304781, pr_110009295588284235569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2033542846261636089949930155217813424139888757673455745662227579715484816311 : Nat.Prime 2033542846261636089949930155217813424139888757673455745662227579715484816311 :=
  lucas_cert 2033542846261636089949930155217813424139888757673455745662227579715484816311 11 32 [2, 3, 3, 5, 10529, 53147021, 274840568792399917885308571, 146914251593935526170526548334355481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_10529, pr_53147021, pr_274840568792399917885308571, pr_146914251593935526170526548334355481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38846455826537709934355663465881986298076977394967343397200701472257630261327321107 : Nat.Prime 38846455826537709934355663465881986298076977394967343397200701472257630261327321107 :=
  lucas_cert 38846455826537709934355663465881986298076977394967343397200701472257630261327321107 5 35 [2, 7, 7, 397, 491, 2033542846261636089949930155217813424139888757673455745662227579715484816311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_397, pr_491, pr_2033542846261636089949930155217813424139888757673455745662227579715484816311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39075504626391841678304934944805852280404731716385642050296152320994438836806257083337312828162589099799400566633 : Nat.Prime 39075504626391841678304934944805852280404731716385642050296152320994438836806257083337312828162589099799400566633 :=
  lucas_cert 39075504626391841678304934944805852280404731716385642050296152320994438836806257083337312828162589099799400566633 5 47 [2, 2, 2, 3, 3, 499, 2411, 93463, 774811, 1999934063708168999, 1066728014139167418863405897, 2919910030117928358972345737525600418328685524151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_499, pr_2411, pr_93463, pr_774811, pr_1999934063708168999, pr_1066728014139167418863405897, pr_2919910030117928358972345737525600418328685524151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  · exact key [3, 983, 7707719, 110097436327057, 6976447052525718623, 15395951896033322050978817, 19970905118623195851890562673, 3717542676439779473786876643915388439, 3563269486977651154759062020950904488457, 14797326616665978116353515926860025681383, 38846455826537709934355663465881986298076977394967343397200701472257630261327321107]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_983, pr_7707719, pr_110097436327057, pr_6976447052525718623, pr_15395951896033322050978817, pr_19970905118623195851890562673, pr_3717542676439779473786876643915388439, pr_3563269486977651154759062020950904488457, pr_14797326616665978116353515926860025681383, pr_38846455826537709934355663465881986298076977394967343397200701472257630261327321107])
      (by decide +kernel)
  · exact key [3, 20959, 163673, 825347, 61176403, 1192425792950157874662150001, 1998447222711143545931606352264121, 1575585587524885013687391114684244158499565933913187, 35137888682991172687207804802805853896809097192922393, 39075504626391841678304934944805852280404731716385642050296152320994438836806257083337312828162589099799400566633]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_20959, pr_163673, pr_825347, pr_61176403, pr_1192425792950157874662150001, pr_1998447222711143545931606352264121, pr_1575585587524885013687391114684244158499565933913187, pr_35137888682991172687207804802805853896809097192922393, pr_39075504626391841678304934944805852280404731716385642050296152320994438836806257083337312828162589099799400566633])
      (by decide +kernel)

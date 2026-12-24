import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1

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

theorem pr_67 : Nat.Prime 67 := by norm_num

theorem pr_71 : Nat.Prime 71 := by norm_num

theorem pr_73 : Nat.Prime 73 := by norm_num

theorem pr_79 : Nat.Prime 79 := by norm_num

theorem pr_83 : Nat.Prime 83 := by norm_num

theorem pr_89 : Nat.Prime 89 := by norm_num

theorem pr_97 : Nat.Prime 97 := by norm_num

theorem pr_103 : Nat.Prime 103 := by norm_num

theorem pr_109 : Nat.Prime 109 := by norm_num

theorem pr_113 : Nat.Prime 113 := by norm_num

theorem pr_127 : Nat.Prime 127 := by norm_num

theorem pr_131 : Nat.Prime 131 := by norm_num

theorem pr_137 : Nat.Prime 137 := by norm_num

theorem pr_139 : Nat.Prime 139 := by norm_num

theorem pr_151 : Nat.Prime 151 := by norm_num

theorem pr_163 : Nat.Prime 163 := by norm_num

theorem pr_173 : Nat.Prime 173 := by norm_num

theorem pr_179 : Nat.Prime 179 := by norm_num

theorem pr_191 : Nat.Prime 191 := by norm_num

theorem pr_197 : Nat.Prime 197 := by norm_num

theorem pr_199 : Nat.Prime 199 := by norm_num

theorem pr_223 : Nat.Prime 223 := by norm_num

theorem pr_229 : Nat.Prime 229 := by norm_num

theorem pr_233 : Nat.Prime 233 := by norm_num

theorem pr_251 : Nat.Prime 251 := by norm_num

theorem pr_257 : Nat.Prime 257 := by norm_num

theorem pr_263 : Nat.Prime 263 := by norm_num

theorem pr_271 : Nat.Prime 271 := by norm_num

theorem pr_283 : Nat.Prime 283 := by norm_num

theorem pr_293 : Nat.Prime 293 := by norm_num

theorem pr_307 : Nat.Prime 307 := by norm_num

theorem pr_317 : Nat.Prime 317 := by norm_num

theorem pr_331 : Nat.Prime 331 := by norm_num

theorem pr_337 : Nat.Prime 337 := by norm_num

theorem pr_383 : Nat.Prime 383 := by norm_num

theorem pr_439 : Nat.Prime 439 := by norm_num

theorem pr_521 : Nat.Prime 521 := by norm_num

theorem pr_571 : Nat.Prime 571 := by norm_num

theorem pr_601 : Nat.Prime 601 := by norm_num

theorem pr_617 : Nat.Prime 617 := by norm_num

theorem pr_647 : Nat.Prime 647 := by norm_num

theorem pr_683 : Nat.Prime 683 := by norm_num

theorem pr_709 : Nat.Prime 709 := by norm_num

theorem pr_739 : Nat.Prime 739 := by norm_num

theorem pr_757 : Nat.Prime 757 := by norm_num

theorem pr_881 : Nat.Prime 881 := by norm_num

theorem pr_911 : Nat.Prime 911 := by norm_num

theorem pr_953 : Nat.Prime 953 := by norm_num

theorem pr_983 : Nat.Prime 983 := by norm_num

theorem pr_1013 : Nat.Prime 1013 := by norm_num

theorem pr_1051 : Nat.Prime 1051 := by norm_num

theorem pr_1103 : Nat.Prime 1103 := by norm_num

theorem pr_1153 : Nat.Prime 1153 := by norm_num

theorem pr_1277 : Nat.Prime 1277 := by norm_num

theorem pr_1289 : Nat.Prime 1289 := by norm_num

theorem pr_1451 : Nat.Prime 1451 := by norm_num

theorem pr_1709 : Nat.Prime 1709 := by norm_num

theorem pr_1747 : Nat.Prime 1747 := by norm_num

theorem pr_1801 : Nat.Prime 1801 := by norm_num

theorem pr_1861 : Nat.Prime 1861 := by norm_num

theorem pr_1867 : Nat.Prime 1867 := by norm_num

theorem pr_2089 : Nat.Prime 2089 := by norm_num

theorem pr_2143 : Nat.Prime 2143 := by norm_num

theorem pr_2179 : Nat.Prime 2179 := by norm_num

theorem pr_2281 : Nat.Prime 2281 := by norm_num

theorem pr_2437 : Nat.Prime 2437 := by norm_num

theorem pr_2531 : Nat.Prime 2531 := by norm_num

theorem pr_2593 : Nat.Prime 2593 := by norm_num

theorem pr_2731 : Nat.Prime 2731 := by norm_num

theorem pr_2857 : Nat.Prime 2857 := by norm_num

theorem pr_2909 : Nat.Prime 2909 := by norm_num

theorem pr_2971 : Nat.Prime 2971 := by norm_num

theorem pr_3191 : Nat.Prime 3191 := by norm_num

theorem pr_3229 : Nat.Prime 3229 := by norm_num

theorem pr_4051 : Nat.Prime 4051 := by norm_num

theorem pr_4177 : Nat.Prime 4177 := by norm_num

theorem pr_4217 : Nat.Prime 4217 := by norm_num

theorem pr_5347 : Nat.Prime 5347 := by norm_num

theorem pr_5419 : Nat.Prime 5419 := by norm_num

theorem pr_6367 : Nat.Prime 6367 := by norm_num

theorem pr_6529 : Nat.Prime 6529 := by norm_num

theorem pr_7331 : Nat.Prime 7331 := by norm_num

theorem pr_8191 : Nat.Prime 8191 := by norm_num

theorem pr_10639 : Nat.Prime 10639 :=
  lucas_cert 10639 6 2 [2, 3, 3, 3, 197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11119 : Nat.Prime 11119 :=
  lucas_cert 11119 3 2 [2, 3, 17, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18199 : Nat.Prime 18199 :=
  lucas_cert 18199 11 2 [2, 3, 3, 3, 337]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_337])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19333 : Nat.Prime 19333 :=
  lucas_cert 19333 2 2 [2, 2, 3, 3, 3, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20261 : Nat.Prime 20261 :=
  lucas_cert 20261 2 2 [2, 2, 5, 1013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_1013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20857 : Nat.Prime 20857 :=
  lucas_cert 20857 10 2 [2, 2, 2, 3, 11, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27409 : Nat.Prime 27409 :=
  lucas_cert 27409 13 2 [2, 2, 2, 2, 3, 571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27953 : Nat.Prime 27953 :=
  lucas_cert 27953 3 2 [2, 2, 2, 2, 1747]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_1747])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29527 : Nat.Prime 29527 :=
  lucas_cert 29527 3 2 [2, 3, 7, 19, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_19, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32377 : Nat.Prime 32377 :=
  lucas_cert 32377 5 2 [2, 2, 2, 3, 19, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_19, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33791 : Nat.Prime 33791 :=
  lucas_cert 33791 7 2 [2, 5, 31, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_31, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43691 : Nat.Prime 43691 :=
  lucas_cert 43691 6 2 [2, 5, 17, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43987 : Nat.Prime 43987 :=
  lucas_cert 43987 2 2 [2, 3, 7331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48787 : Nat.Prime 48787 :=
  lucas_cert 48787 2 2 [2, 3, 47, 173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_47, pr_173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51871 : Nat.Prime 51871 :=
  lucas_cert 51871 7 2 [2, 3, 5, 7, 13, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_13, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_59957 : Nat.Prime 59957 :=
  lucas_cert 59957 2 2 [2, 2, 13, 1153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_1153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71119 : Nat.Prime 71119 :=
  lucas_cert 71119 3 3 [2, 3, 3, 3, 3, 439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78233 : Nat.Prime 78233 :=
  lucas_cert 78233 3 3 [2, 2, 2, 7, 11, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_11, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_81197 : Nat.Prime 81197 :=
  lucas_cert 81197 2 3 [2, 2, 53, 383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_53, pr_383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_87211 : Nat.Prime 87211 :=
  lucas_cert 87211 13 3 [2, 3, 3, 3, 5, 17, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_17, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_92737 : Nat.Prime 92737 :=
  lucas_cert 92737 5 3 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_100801 : Nat.Prime 100801 :=
  lucas_cert 100801 11 3 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_7])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_108943 : Nat.Prime 108943 :=
  lucas_cert 108943 3 3 [2, 3, 67, 271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_67, pr_271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_114281 : Nat.Prime 114281 :=
  lucas_cert 114281 6 3 [2, 2, 2, 5, 2857]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_2857])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_129401 : Nat.Prime 129401 :=
  lucas_cert 129401 3 3 [2, 2, 2, 5, 5, 647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_131071 : Nat.Prime 131071 :=
  lucas_cert 131071 3 3 [2, 3, 5, 17, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_135433 : Nat.Prime 135433 :=
  lucas_cert 135433 5 3 [2, 2, 2, 3, 3, 3, 3, 11, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_11, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_153649 : Nat.Prime 153649 :=
  lucas_cert 153649 7 3 [2, 2, 2, 2, 3, 3, 11, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_11, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_174763 : Nat.Prime 174763 :=
  lucas_cert 174763 17 3 [2, 3, 3, 7, 19, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_19, pr_73])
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

theorem pr_201961 : Nat.Prime 201961 :=
  lucas_cert 201961 13 3 [2, 2, 2, 3, 3, 3, 5, 11, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_11, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_220553 : Nat.Prime 220553 :=
  lucas_cert 220553 3 3 [2, 2, 2, 19, 1451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_19, pr_1451])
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

theorem pr_262657 : Nat.Prime 262657 :=
  lucas_cert 262657 5 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_409891 : Nat.Prime 409891 :=
  lucas_cert 409891 14 3 [2, 3, 5, 13, 1051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_13, pr_1051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_414991 : Nat.Prime 414991 :=
  lucas_cert 414991 6 3 [2, 3, 3, 3, 5, 29, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_29, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_524287 : Nat.Prime 524287 :=
  lucas_cert 524287 3 3 [2, 3, 3, 3, 7, 19, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_19, pr_73])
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

theorem pr_649657 : Nat.Prime 649657 :=
  lucas_cert 649657 5 3 [2, 2, 2, 3, 3, 7, 1289]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_1289])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_699053 : Nat.Prime 699053 :=
  lucas_cert 699053 2 3 [2, 2, 174763]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_174763])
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

theorem pr_1310329 : Nat.Prime 1310329 :=
  lucas_cert 1310329 7 3 [2, 2, 2, 3, 3, 18199]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_18199])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2216897 : Nat.Prime 2216897 :=
  lucas_cert 2216897 3 3 [2, 2, 2, 2, 2, 2, 11, 47, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_11, pr_47, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2489947 : Nat.Prime 2489947 :=
  lucas_cert 2489947 3 3 [2, 3, 414991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_414991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2796203 : Nat.Prime 2796203 :=
  lucas_cert 2796203 5 3 [2, 23, 89, 683]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_89, pr_683])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3033169 : Nat.Prime 3033169 :=
  lucas_cert 3033169 7 3 [2, 2, 2, 2, 3, 29, 2179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_29, pr_2179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7623851 : Nat.Prime 7623851 :=
  lucas_cert 7623851 6 3 [2, 5, 5, 13, 37, 317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_13, pr_37, pr_317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8620289 : Nat.Prime 8620289 :=
  lucas_cert 8620289 3 3 [2, 2, 2, 2, 2, 2, 2, 2, 151, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_151, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10285291 : Nat.Prime 10285291 :=
  lucas_cert 10285291 2 3 [2, 3, 3, 5, 114281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_114281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10567201 : Nat.Prime 10567201 :=
  lucas_cert 10567201 11 3 [2, 2, 2, 2, 2, 3, 5, 5, 7, 17, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_7, pr_17, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15285323 : Nat.Prime 15285323 :=
  lucas_cert 15285323 2 3 [2, 13, 587897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_587897])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17735177 : Nat.Prime 17735177 :=
  lucas_cert 17735177 3 4 [2, 2, 2, 2216897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2216897])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48912491 : Nat.Prime 48912491 :=
  lucas_cert 48912491 10 4 [2, 5, 11, 23, 19333]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_23, pr_19333])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_97685839 : Nat.Prime 97685839 :=
  lucas_cert 97685839 6 4 [2, 3, 3, 3, 3, 602999]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_602999])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_112901153 : Nat.Prime 112901153 :=
  lucas_cert 112901153 3 4 [2, 2, 2, 2, 2, 7, 13, 137, 283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_13, pr_137, pr_283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_160465489 : Nat.Prime 160465489 :=
  lucas_cert 160465489 17 4 [2, 2, 2, 2, 3, 19, 175949]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_19, pr_175949])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_272010961 : Nat.Prime 272010961 :=
  lucas_cert 272010961 11 4 [2, 2, 2, 2, 3, 3, 3, 3, 5, 13, 3229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_13, pr_3229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_420778751 : Nat.Prime 420778751 :=
  lucas_cert 420778751 7 4 [2, 5, 5, 5, 5, 7, 19, 2531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_5, pr_7, pr_19, pr_2531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_529510939 : Nat.Prime 529510939 :=
  lucas_cert 529510939 3 4 [2, 3, 11, 31, 258803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_31, pr_258803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_715827883 : Nat.Prime 715827883 :=
  lucas_cert 715827883 5 4 [2, 3, 7, 11, 31, 151, 331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_31, pr_151, pr_331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2147483647 : Nat.Prime 2147483647 :=
  lucas_cert 2147483647 7 4 [2, 3, 3, 7, 11, 31, 151, 331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_11, pr_31, pr_151, pr_331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2534364967 : Nat.Prime 2534364967 :=
  lucas_cert 2534364967 3 4 [2, 3, 7, 7, 8620289]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_8620289])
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

theorem pr_23140471537 : Nat.Prime 23140471537 :=
  lucas_cert 23140471537 43 5 [2, 2, 2, 2, 3, 3, 7, 13, 17, 109, 953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_13, pr_17, pr_109, pr_953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25829691707 : Nat.Prime 25829691707 :=
  lucas_cert 25829691707 5 5 [2, 7, 13, 2909, 48787]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13, pr_2909, pr_48787])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30327152671 : Nat.Prime 30327152671 :=
  lucas_cert 30327152671 3 5 [2, 3, 3, 5, 19, 17735177]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_19, pr_17735177])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33057806959 : Nat.Prime 33057806959 :=
  lucas_cert 33057806959 3 5 [2, 3, 3, 11, 757, 220553]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_757, pr_220553])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35532364099 : Nat.Prime 35532364099 :=
  lucas_cert 35532364099 10 5 [2, 3, 7, 11, 229, 263, 1277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_229, pr_263, pr_1277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71925114571 : Nat.Prime 71925114571 :=
  lucas_cert 71925114571 2 5 [2, 3, 5, 29527, 81197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_29527, pr_81197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_77158673929 : Nat.Prime 77158673929 :=
  lucas_cert 77158673929 11 5 [2, 2, 2, 3, 3, 3, 7, 73, 699053]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_73, pr_699053])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_88114244437 : Nat.Prime 88114244437 :=
  lucas_cert 88114244437 2 5 [2, 2, 3, 3, 983, 2489947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_983, pr_2489947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_168749965921 : Nat.Prime 168749965921 :=
  lucas_cert 168749965921 17 5 [2, 2, 2, 2, 2, 3, 5, 23, 15285323]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_23, pr_15285323])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1133836730401 : Nat.Prime 1133836730401 :=
  lucas_cert 1133836730401 13 6 [2, 2, 2, 2, 2, 3, 5, 5, 11, 31, 41, 33791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_11, pr_31, pr_41, pr_33791])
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

theorem pr_9857737155463 : Nat.Prime 9857737155463 :=
  lucas_cert 9857737155463 5 6 [2, 3, 7, 29, 37, 4217, 51871]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_29, pr_37, pr_4217, pr_51871])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10052678938039 : Nat.Prime 10052678938039 :=
  lucas_cert 10052678938039 6 6 [2, 3, 11, 23, 89, 683, 108943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_23, pr_89, pr_683, pr_108943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13528921548413 : Nat.Prime 13528921548413 :=
  lucas_cert 13528921548413 2 6 [2, 2, 19, 73, 1861, 1310329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_73, pr_1861, pr_1310329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_145295143558111 : Nat.Prime 145295143558111 :=
  lucas_cert 145295143558111 7 6 [2, 3, 3, 5, 7, 7, 13, 2534364967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_7, pr_13, pr_2534364967])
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

theorem pr_96076791871613611 : Nat.Prime 96076791871613611 :=
  lucas_cert 96076791871613611 13 8 [2, 3, 5, 29, 43, 59, 113, 127, 3033169]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_29, pr_43, pr_59, pr_113, pr_127, pr_3033169])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_581283643249112959 : Nat.Prime 581283643249112959 :=
  lucas_cert 581283643249112959 6 8 [2, 3, 3, 7, 11, 31, 13528921548413]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_11, pr_31, pr_13528921548413])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_658812288653553079 : Nat.Prime 658812288653553079 :=
  lucas_cert 658812288653553079 21 8 [2, 3, 3, 11, 31, 83, 151, 331, 1277, 20261]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_31, pr_83, pr_151, pr_331, pr_1277, pr_20261])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3011347479614249131 : Nat.Prime 3011347479614249131 :=
  lucas_cert 3011347479614249131 11 8 [2, 3, 5, 19, 59957, 88114244437]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_19, pr_59957, pr_88114244437])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9520972806333758431 : Nat.Prime 9520972806333758431 :=
  lucas_cert 9520972806333758431 15 8 [2, 3, 5, 17, 257, 27953, 2598660833]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_257, pr_27953, pr_2598660833])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26831423036065352611 : Nat.Prime 26831423036065352611 :=
  lucas_cert 26831423036065352611 3 9 [2, 3, 5, 17, 257, 204710635813423]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_257, pr_204710635813423])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  · exact key [3, 43, 127, 4363953127297, 4432676798593]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_43, pr_127, pr_4363953127297, pr_4432676798593])
      (by decide +kernel)
  · exact key [3, 3, 7, 103, 307, 2143, 2857, 6529, 11119, 43691, 131071]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_103, pr_307, pr_2143, pr_2857, pr_6529, pr_11119, pr_43691, pr_131071])
      (by decide +kernel)
  · exact key [3, 11, 11, 23, 31, 89, 683, 881, 2971, 3191, 201961, 48912491]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_11, pr_23, pr_31, pr_89, pr_683, pr_881, pr_2971, pr_3191, pr_201961, pr_48912491])
      (by decide +kernel)
  · exact key [3, 3, 7, 571, 32377, 174763, 524287, 1212847, 160465489]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_571, pr_32377, pr_174763, pr_524287, pr_1212847, pr_160465489])
      (by decide +kernel)
  · exact key [3, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_3, pr_7, pr_7, pr_19, pr_43, pr_73, pr_127, pr_337, pr_5419, pr_92737, pr_649657, pr_77158673929])
      (by decide +kernel)
  · exact key [3, 11, 31, 131, 2731, 8191, 409891, 7623851, 145295143558111]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_31, pr_131, pr_2731, pr_8191, pr_409891, pr_7623851, pr_145295143558111])
      (by decide +kernel)
  · exact key [3, 3, 7, 47, 139, 178481, 2796203, 168749965921, 10052678938039]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_47, pr_139, pr_178481, pr_2796203, pr_168749965921, pr_10052678938039])
      (by decide +kernel)
  · exact key [3, 3, 7, 11, 31, 151, 251, 331, 601, 1801, 4051, 100801, 10567201, 1133836730401]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_11, pr_31, pr_151, pr_251, pr_331, pr_601, pr_1801, pr_4051, pr_100801, pr_10567201, pr_1133836730401])
      (by decide +kernel)
  · exact key [3, 23, 43, 89, 127, 617, 683, 78233, 35532364099, 581283643249112959]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_23, pr_43, pr_89, pr_127, pr_617, pr_683, pr_78233, pr_35532364099, pr_581283643249112959])
      (by decide +kernel)
  · exact key [3, 3, 3, 3, 3, 7, 19, 73, 163, 2593, 71119, 87211, 135433, 262657, 97685839, 272010961]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_3, pr_3, pr_3, pr_7, pr_19, pr_73, pr_163, pr_2593, pr_71119, pr_87211, pr_135433, pr_262657, pr_97685839, pr_272010961])
      (by decide +kernel)
  · exact key [3, 11, 31, 43691, 131071, 9520972806333758431, 26831423036065352611]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_31, pr_43691, pr_131071, pr_9520972806333758431, pr_26831423036065352611])
      (by decide +kernel)
  · exact key [3, 3, 7, 59, 233, 1103, 2089, 4177, 3033169, 9857737155463, 96076791871613611]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_59, pr_233, pr_1103, pr_2089, pr_4177, pr_3033169, pr_9857737155463, pr_96076791871613611])
      (by decide +kernel)
  · exact key [3, 43, 127, 911, 2731, 8191, 224771, 1210483, 112901153, 23140471537, 25829691707]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_43, pr_127, pr_911, pr_2731, pr_8191, pr_224771, pr_1210483, pr_112901153, pr_23140471537, pr_25829691707])
      (by decide +kernel)
  · exact key [3, 3, 7, 529510939, 715827883, 2147483647, 2903110321, 658812288653553079]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_529510939, pr_715827883, pr_2147483647, pr_2903110321, pr_658812288653553079])
      (by decide +kernel)
  · exact key [3, 11, 31, 191, 2281, 174763, 524287, 420778751, 30327152671, 3011347479614249131]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_31, pr_191, pr_2281, pr_174763, pr_524287, pr_420778751, pr_30327152671, pr_3011347479614249131])
      (by decide +kernel)
  · exact key [3, 3, 3, 7, 19, 23, 67, 73, 89, 199, 683, 5347, 20857, 153649, 599479, 33057806959, 242099935645987]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_3, pr_7, pr_19, pr_23, pr_67, pr_73, pr_89, pr_199, pr_683, pr_5347, pr_20857, pr_153649, pr_599479, pr_33057806959, pr_242099935645987])
      (by decide +kernel)

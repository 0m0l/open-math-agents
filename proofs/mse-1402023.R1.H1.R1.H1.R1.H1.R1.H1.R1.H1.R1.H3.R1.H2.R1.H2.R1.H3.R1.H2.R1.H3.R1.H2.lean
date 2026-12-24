import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2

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

theorem pr_241 : Nat.Prime 241 := by norm_num

theorem pr_251 : Nat.Prime 251 := by norm_num

theorem pr_257 : Nat.Prime 257 := by norm_num

theorem pr_263 : Nat.Prime 263 := by norm_num

theorem pr_269 : Nat.Prime 269 := by norm_num

theorem pr_277 : Nat.Prime 277 := by norm_num

theorem pr_281 : Nat.Prime 281 := by norm_num

theorem pr_293 : Nat.Prime 293 := by norm_num

theorem pr_317 : Nat.Prime 317 := by norm_num

theorem pr_331 : Nat.Prime 331 := by norm_num

theorem pr_337 : Nat.Prime 337 := by norm_num

theorem pr_347 : Nat.Prime 347 := by norm_num

theorem pr_349 : Nat.Prime 349 := by norm_num

theorem pr_353 : Nat.Prime 353 := by norm_num

theorem pr_359 : Nat.Prime 359 := by norm_num

theorem pr_373 : Nat.Prime 373 := by norm_num

theorem pr_389 : Nat.Prime 389 := by norm_num

theorem pr_421 : Nat.Prime 421 := by norm_num

theorem pr_431 : Nat.Prime 431 := by norm_num

theorem pr_433 : Nat.Prime 433 := by norm_num

theorem pr_439 : Nat.Prime 439 := by norm_num

theorem pr_449 : Nat.Prime 449 := by norm_num

theorem pr_457 : Nat.Prime 457 := by norm_num

theorem pr_463 : Nat.Prime 463 := by norm_num

theorem pr_467 : Nat.Prime 467 := by norm_num

theorem pr_479 : Nat.Prime 479 := by norm_num

theorem pr_487 : Nat.Prime 487 := by norm_num

theorem pr_491 : Nat.Prime 491 := by norm_num

theorem pr_503 : Nat.Prime 503 := by norm_num

theorem pr_509 : Nat.Prime 509 := by norm_num

theorem pr_521 : Nat.Prime 521 := by norm_num

theorem pr_523 : Nat.Prime 523 := by norm_num

theorem pr_569 : Nat.Prime 569 := by norm_num

theorem pr_571 : Nat.Prime 571 := by norm_num

theorem pr_577 : Nat.Prime 577 := by norm_num

theorem pr_599 : Nat.Prime 599 := by norm_num

theorem pr_601 : Nat.Prime 601 := by norm_num

theorem pr_617 : Nat.Prime 617 := by norm_num

theorem pr_643 : Nat.Prime 643 := by norm_num

theorem pr_647 : Nat.Prime 647 := by norm_num

theorem pr_653 : Nat.Prime 653 := by norm_num

theorem pr_659 : Nat.Prime 659 := by norm_num

theorem pr_673 : Nat.Prime 673 := by norm_num

theorem pr_677 : Nat.Prime 677 := by norm_num

theorem pr_683 : Nat.Prime 683 := by norm_num

theorem pr_701 : Nat.Prime 701 := by norm_num

theorem pr_751 : Nat.Prime 751 := by norm_num

theorem pr_773 : Nat.Prime 773 := by norm_num

theorem pr_787 : Nat.Prime 787 := by norm_num

theorem pr_797 : Nat.Prime 797 := by norm_num

theorem pr_809 : Nat.Prime 809 := by norm_num

theorem pr_811 : Nat.Prime 811 := by norm_num

theorem pr_821 : Nat.Prime 821 := by norm_num

theorem pr_823 : Nat.Prime 823 := by norm_num

theorem pr_829 : Nat.Prime 829 := by norm_num

theorem pr_877 : Nat.Prime 877 := by norm_num

theorem pr_881 : Nat.Prime 881 := by norm_num

theorem pr_887 : Nat.Prime 887 := by norm_num

theorem pr_919 : Nat.Prime 919 := by norm_num

theorem pr_947 : Nat.Prime 947 := by norm_num

theorem pr_977 : Nat.Prime 977 := by norm_num

theorem pr_983 : Nat.Prime 983 := by norm_num

theorem pr_1009 : Nat.Prime 1009 := by norm_num

theorem pr_1033 : Nat.Prime 1033 := by norm_num

theorem pr_1049 : Nat.Prime 1049 := by norm_num

theorem pr_1061 : Nat.Prime 1061 := by norm_num

theorem pr_1069 : Nat.Prime 1069 := by norm_num

theorem pr_1091 : Nat.Prime 1091 := by norm_num

theorem pr_1103 : Nat.Prime 1103 := by norm_num

theorem pr_1123 : Nat.Prime 1123 := by norm_num

theorem pr_1129 : Nat.Prime 1129 := by norm_num

theorem pr_1153 : Nat.Prime 1153 := by norm_num

theorem pr_1193 : Nat.Prime 1193 := by norm_num

theorem pr_1213 : Nat.Prime 1213 := by norm_num

theorem pr_1231 : Nat.Prime 1231 := by norm_num

theorem pr_1277 : Nat.Prime 1277 := by norm_num

theorem pr_1289 : Nat.Prime 1289 := by norm_num

theorem pr_1303 : Nat.Prime 1303 := by norm_num

theorem pr_1361 : Nat.Prime 1361 := by norm_num

theorem pr_1429 : Nat.Prime 1429 := by norm_num

theorem pr_1471 : Nat.Prime 1471 := by norm_num

theorem pr_1487 : Nat.Prime 1487 := by norm_num

theorem pr_1601 : Nat.Prime 1601 := by norm_num

theorem pr_1619 : Nat.Prime 1619 := by norm_num

theorem pr_1723 : Nat.Prime 1723 := by norm_num

theorem pr_1801 : Nat.Prime 1801 := by norm_num

theorem pr_1823 : Nat.Prime 1823 := by norm_num

theorem pr_1831 : Nat.Prime 1831 := by norm_num

theorem pr_1847 : Nat.Prime 1847 := by norm_num

theorem pr_1861 : Nat.Prime 1861 := by norm_num

theorem pr_1867 : Nat.Prime 1867 := by norm_num

theorem pr_1873 : Nat.Prime 1873 := by norm_num

theorem pr_1879 : Nat.Prime 1879 := by norm_num

theorem pr_1901 : Nat.Prime 1901 := by norm_num

theorem pr_1973 : Nat.Prime 1973 := by norm_num

theorem pr_1979 : Nat.Prime 1979 := by norm_num

theorem pr_1997 : Nat.Prime 1997 := by norm_num

theorem pr_2083 : Nat.Prime 2083 := by norm_num

theorem pr_2087 : Nat.Prime 2087 := by norm_num

theorem pr_2089 : Nat.Prime 2089 := by norm_num

theorem pr_2111 : Nat.Prime 2111 := by norm_num

theorem pr_2131 : Nat.Prime 2131 := by norm_num

theorem pr_2161 : Nat.Prime 2161 := by norm_num

theorem pr_2179 : Nat.Prime 2179 := by norm_num

theorem pr_2207 : Nat.Prime 2207 := by norm_num

theorem pr_2251 : Nat.Prime 2251 := by norm_num

theorem pr_2287 : Nat.Prime 2287 := by norm_num

theorem pr_2309 : Nat.Prime 2309 := by norm_num

theorem pr_2339 : Nat.Prime 2339 := by norm_num

theorem pr_2347 : Nat.Prime 2347 := by norm_num

theorem pr_2389 : Nat.Prime 2389 := by norm_num

theorem pr_2423 : Nat.Prime 2423 := by norm_num

theorem pr_2531 : Nat.Prime 2531 := by norm_num

theorem pr_2621 : Nat.Prime 2621 := by norm_num

theorem pr_2687 : Nat.Prime 2687 := by norm_num

theorem pr_2707 : Nat.Prime 2707 := by norm_num

theorem pr_2713 : Nat.Prime 2713 := by norm_num

theorem pr_2731 : Nat.Prime 2731 := by norm_num

theorem pr_2791 : Nat.Prime 2791 := by norm_num

theorem pr_2797 : Nat.Prime 2797 := by norm_num

theorem pr_2837 : Nat.Prime 2837 := by norm_num

theorem pr_2857 : Nat.Prime 2857 := by norm_num

theorem pr_2957 : Nat.Prime 2957 := by norm_num

theorem pr_2971 : Nat.Prime 2971 := by norm_num

theorem pr_3037 : Nat.Prime 3037 := by norm_num

theorem pr_3049 : Nat.Prime 3049 := by norm_num

theorem pr_3089 : Nat.Prime 3089 := by norm_num

theorem pr_3187 : Nat.Prime 3187 := by norm_num

theorem pr_3191 : Nat.Prime 3191 := by norm_num

theorem pr_3319 : Nat.Prime 3319 := by norm_num

theorem pr_3347 : Nat.Prime 3347 := by norm_num

theorem pr_3517 : Nat.Prime 3517 := by norm_num

theorem pr_3533 : Nat.Prime 3533 := by norm_num

theorem pr_3541 : Nat.Prime 3541 := by norm_num

theorem pr_3547 : Nat.Prime 3547 := by norm_num

theorem pr_3761 : Nat.Prime 3761 := by norm_num

theorem pr_3833 : Nat.Prime 3833 := by norm_num

theorem pr_4021 : Nat.Prime 4021 := by norm_num

theorem pr_4051 : Nat.Prime 4051 := by norm_num

theorem pr_4463 : Nat.Prime 4463 := by norm_num

theorem pr_4517 : Nat.Prime 4517 := by norm_num

theorem pr_4523 : Nat.Prime 4523 := by norm_num

theorem pr_4639 : Nat.Prime 4639 := by norm_num

theorem pr_4793 : Nat.Prime 4793 := by norm_num

theorem pr_4799 : Nat.Prime 4799 := by norm_num

theorem pr_4801 : Nat.Prime 4801 := by norm_num

theorem pr_4813 : Nat.Prime 4813 := by norm_num

theorem pr_4909 : Nat.Prime 4909 := by norm_num

theorem pr_5051 : Nat.Prime 5051 := by norm_num

theorem pr_5077 : Nat.Prime 5077 := by norm_num

theorem pr_5279 : Nat.Prime 5279 := by norm_num

theorem pr_5297 : Nat.Prime 5297 := by norm_num

theorem pr_5303 : Nat.Prime 5303 := by norm_num

theorem pr_5419 : Nat.Prime 5419 := by norm_num

theorem pr_5483 : Nat.Prime 5483 := by norm_num

theorem pr_5531 : Nat.Prime 5531 := by norm_num

theorem pr_5693 : Nat.Prime 5693 := by norm_num

theorem pr_6067 : Nat.Prime 6067 := by norm_num

theorem pr_6197 : Nat.Prime 6197 := by norm_num

theorem pr_6329 : Nat.Prime 6329 := by norm_num

theorem pr_6829 : Nat.Prime 6829 := by norm_num

theorem pr_7039 : Nat.Prime 7039 := by norm_num

theorem pr_7109 : Nat.Prime 7109 := by norm_num

theorem pr_7247 : Nat.Prime 7247 := by norm_num

theorem pr_7331 : Nat.Prime 7331 := by norm_num

theorem pr_7481 : Nat.Prime 7481 := by norm_num

theorem pr_7541 : Nat.Prime 7541 := by norm_num

theorem pr_7591 : Nat.Prime 7591 := by norm_num

theorem pr_7699 : Nat.Prime 7699 := by norm_num

theorem pr_7877 : Nat.Prime 7877 := by norm_num

theorem pr_8191 : Nat.Prime 8191 := by norm_num

theorem pr_8273 : Nat.Prime 8273 := by norm_num

theorem pr_8447 : Nat.Prime 8447 := by norm_num

theorem pr_8707 : Nat.Prime 8707 := by norm_num

theorem pr_8737 : Nat.Prime 8737 := by norm_num

theorem pr_8893 : Nat.Prime 8893 := by norm_num

theorem pr_9203 : Nat.Prime 9203 := by norm_num

theorem pr_9719 : Nat.Prime 9719 := by norm_num

theorem pr_9811 : Nat.Prime 9811 := by norm_num

theorem pr_10103 : Nat.Prime 10103 :=
  lucas_cert 10103 5 2 [2, 5051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_5051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10223 : Nat.Prime 10223 :=
  lucas_cert 10223 5 2 [2, 19, 269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10513 : Nat.Prime 10513 :=
  lucas_cert 10513 7 2 [2, 2, 2, 2, 3, 3, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10607 : Nat.Prime 10607 :=
  lucas_cert 10607 5 2 [2, 5303]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_5303])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10639 : Nat.Prime 10639 :=
  lucas_cert 10639 6 2 [2, 3, 3, 3, 197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10753 : Nat.Prime 10753 :=
  lucas_cert 10753 11 2 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11177 : Nat.Prime 11177 :=
  lucas_cert 11177 3 2 [2, 2, 2, 11, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12329 : Nat.Prime 12329 :=
  lucas_cert 12329 3 2 [2, 2, 2, 23, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12583 : Nat.Prime 12583 :=
  lucas_cert 12583 5 2 [2, 3, 3, 3, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12641 : Nat.Prime 12641 :=
  lucas_cert 12641 3 2 [2, 2, 2, 2, 2, 5, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12659 : Nat.Prime 12659 :=
  lucas_cert 12659 2 2 [2, 6329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_6329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12829 : Nat.Prime 12829 :=
  lucas_cert 12829 2 2 [2, 2, 3, 1069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12953 : Nat.Prime 12953 :=
  lucas_cert 12953 3 2 [2, 2, 2, 1619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_1619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12973 : Nat.Prime 12973 :=
  lucas_cert 12973 14 2 [2, 2, 3, 23, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_23, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13709 : Nat.Prime 13709 :=
  lucas_cert 13709 2 2 [2, 2, 23, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13763 : Nat.Prime 13763 :=
  lucas_cert 13763 2 2 [2, 7, 983]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_983])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14011 : Nat.Prime 14011 :=
  lucas_cert 14011 2 2 [2, 3, 5, 467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14369 : Nat.Prime 14369 :=
  lucas_cert 14369 3 2 [2, 2, 2, 2, 2, 449]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_449])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15241 : Nat.Prime 15241 :=
  lucas_cert 15241 11 2 [2, 2, 2, 3, 5, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15601 : Nat.Prime 15601 :=
  lucas_cert 15601 23 2 [2, 2, 2, 2, 3, 5, 5, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15661 : Nat.Prime 15661 :=
  lucas_cert 15661 2 2 [2, 2, 3, 3, 3, 5, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16547 : Nat.Prime 16547 :=
  lucas_cert 16547 2 2 [2, 8273]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_8273])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16829 : Nat.Prime 16829 :=
  lucas_cert 16829 2 2 [2, 2, 7, 601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16831 : Nat.Prime 16831 :=
  lucas_cert 16831 6 2 [2, 3, 3, 5, 11, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_11, pr_17])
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

theorem pr_20333 : Nat.Prime 20333 :=
  lucas_cert 20333 3 2 [2, 2, 13, 17, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_17, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21247 : Nat.Prime 21247 :=
  lucas_cert 21247 3 2 [2, 3, 3541]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3541])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21839 : Nat.Prime 21839 :=
  lucas_cert 21839 11 2 [2, 61, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_61, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22567 : Nat.Prime 22567 :=
  lucas_cert 22567 3 2 [2, 3, 3761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23761 : Nat.Prime 23761 :=
  lucas_cert 23761 7 2 [2, 2, 2, 2, 3, 3, 3, 5, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26183 : Nat.Prime 26183 :=
  lucas_cert 26183 5 2 [2, 13, 19, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_19, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27653 : Nat.Prime 27653 :=
  lucas_cert 27653 2 2 [2, 2, 31, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_31, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32377 : Nat.Prime 32377 :=
  lucas_cert 32377 5 2 [2, 2, 2, 3, 19, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_19, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32381 : Nat.Prime 32381 :=
  lucas_cert 32381 2 2 [2, 2, 5, 1619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_1619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33791 : Nat.Prime 33791 :=
  lucas_cert 33791 7 2 [2, 5, 31, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_31, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33857 : Nat.Prime 33857 :=
  lucas_cert 33857 3 2 [2, 2, 2, 2, 2, 2, 23, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_23, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34591 : Nat.Prime 34591 :=
  lucas_cert 34591 3 2 [2, 3, 5, 1153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_1153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34949 : Nat.Prime 34949 :=
  lucas_cert 34949 2 2 [2, 2, 8737]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_8737])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37537 : Nat.Prime 37537 :=
  lucas_cert 37537 13 2 [2, 2, 2, 2, 2, 3, 17, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_17, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39241 : Nat.Prime 39241 :=
  lucas_cert 39241 7 2 [2, 2, 2, 3, 3, 5, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39761 : Nat.Prime 39761 :=
  lucas_cert 39761 3 2 [2, 2, 2, 2, 5, 7, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_7, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42379 : Nat.Prime 42379 :=
  lucas_cert 42379 2 2 [2, 3, 7, 1009]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_1009])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43013 : Nat.Prime 43013 :=
  lucas_cert 43013 2 2 [2, 2, 10753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_10753])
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

theorem pr_44753 : Nat.Prime 44753 :=
  lucas_cert 44753 3 2 [2, 2, 2, 2, 2797]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2797])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44887 : Nat.Prime 44887 :=
  lucas_cert 44887 5 2 [2, 3, 7481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45077 : Nat.Prime 45077 :=
  lucas_cert 45077 2 2 [2, 2, 59, 191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_59, pr_191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45569 : Nat.Prime 45569 :=
  lucas_cert 45569 3 2 [2, 2, 2, 2, 2, 2, 2, 2, 2, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50777 : Nat.Prime 50777 :=
  lucas_cert 50777 3 2 [2, 2, 2, 11, 577]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_577])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51893 : Nat.Prime 51893 :=
  lucas_cert 51893 2 2 [2, 2, 12973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_12973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54713 : Nat.Prime 54713 :=
  lucas_cert 54713 5 2 [2, 2, 2, 7, 977]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_977])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55441 : Nat.Prime 55441 :=
  lucas_cert 55441 38 2 [2, 2, 2, 2, 3, 3, 5, 7, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_7, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57751 : Nat.Prime 57751 :=
  lucas_cert 57751 6 2 [2, 3, 5, 5, 5, 7, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_5, pr_7, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_60889 : Nat.Prime 60889 :=
  lucas_cert 60889 21 2 [2, 2, 2, 3, 43, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_43, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61441 : Nat.Prime 61441 :=
  lucas_cert 61441 17 2 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_63841 : Nat.Prime 63841 :=
  lucas_cert 63841 17 2 [2, 2, 2, 2, 2, 3, 5, 7, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_66467 : Nat.Prime 66467 :=
  lucas_cert 66467 2 3 [2, 167, 199]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_167, pr_199])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67429 : Nat.Prime 67429 :=
  lucas_cert 67429 2 3 [2, 2, 3, 3, 1873]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_1873])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_69463 : Nat.Prime 69463 :=
  lucas_cert 69463 6 3 [2, 3, 3, 17, 227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_17, pr_227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70373 : Nat.Prime 70373 :=
  lucas_cert 70373 2 3 [2, 2, 73, 241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_73, pr_241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_73417 : Nat.Prime 73417 :=
  lucas_cert 73417 10 3 [2, 2, 2, 3, 7, 19, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_19, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_74959 : Nat.Prime 74959 :=
  lucas_cert 74959 3 3 [2, 3, 13, 31, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_31, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_76249 : Nat.Prime 76249 :=
  lucas_cert 76249 7 3 [2, 2, 2, 3, 3, 3, 353]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_353])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78233 : Nat.Prime 78233 :=
  lucas_cert 78233 3 3 [2, 2, 2, 7, 11, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_11, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79843 : Nat.Prime 79843 :=
  lucas_cert 79843 2 3 [2, 3, 7, 1901]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_1901])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_83791 : Nat.Prime 83791 :=
  lucas_cert 83791 3 3 [2, 3, 3, 5, 7, 7, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_7, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_84857 : Nat.Prime 84857 :=
  lucas_cert 84857 3 3 [2, 2, 2, 10607]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_10607])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86171 : Nat.Prime 86171 :=
  lucas_cert 86171 7 3 [2, 5, 7, 1231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_1231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_91493 : Nat.Prime 91493 :=
  lucas_cert 91493 2 3 [2, 2, 89, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_89, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_92737 : Nat.Prime 92737 :=
  lucas_cert 92737 5 3 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_95801 : Nat.Prime 95801 :=
  lucas_cert 95801 3 3 [2, 2, 2, 5, 5, 479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_100801 : Nat.Prime 100801 :=
  lucas_cert 100801 11 3 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_7])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_100987 : Nat.Prime 100987 :=
  lucas_cert 100987 2 3 [2, 3, 16831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_16831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106261 : Nat.Prime 106261 :=
  lucas_cert 106261 2 3 [2, 2, 3, 5, 7, 11, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_7, pr_11, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_108869 : Nat.Prime 108869 :=
  lucas_cert 108869 2 3 [2, 2, 17, 1601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_1601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_109673 : Nat.Prime 109673 :=
  lucas_cert 109673 3 3 [2, 2, 2, 13709]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13709])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_111029 : Nat.Prime 111029 :=
  lucas_cert 111029 2 3 [2, 2, 41, 677]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_41, pr_677])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_117223 : Nat.Prime 117223 :=
  lucas_cert 117223 3 3 [2, 3, 7, 2791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_2791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_121369 : Nat.Prime 121369 :=
  lucas_cert 121369 7 3 [2, 2, 2, 3, 13, 389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_13, pr_389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_122921 : Nat.Prime 122921 :=
  lucas_cert 122921 3 3 [2, 2, 2, 5, 7, 439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_7, pr_439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_125597 : Nat.Prime 125597 :=
  lucas_cert 125597 3 3 [2, 2, 17, 1847]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_1847])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_128291 : Nat.Prime 128291 :=
  lucas_cert 128291 2 3 [2, 5, 12829]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_12829])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_131071 : Nat.Prime 131071 :=
  lucas_cert 131071 3 3 [2, 3, 5, 17, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_143971 : Nat.Prime 143971 :=
  lucas_cert 143971 7 3 [2, 3, 5, 4799]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_4799])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_152897 : Nat.Prime 152897 :=
  lucas_cert 152897 3 3 [2, 2, 2, 2, 2, 2, 2389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2389])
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

theorem pr_176201 : Nat.Prime 176201 :=
  lucas_cert 176201 6 3 [2, 2, 2, 5, 5, 881]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_881])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_178481 : Nat.Prime 178481 :=
  lucas_cert 178481 3 3 [2, 2, 2, 2, 5, 23, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_23, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_184711 : Nat.Prime 184711 :=
  lucas_cert 184711 3 3 [2, 3, 5, 47, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_47, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_185027 : Nat.Prime 185027 :=
  lucas_cert 185027 2 3 [2, 71, 1303]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_71, pr_1303])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_189593 : Nat.Prime 189593 :=
  lucas_cert 189593 5 3 [2, 2, 2, 13, 1823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_1823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_201961 : Nat.Prime 201961 :=
  lucas_cert 201961 13 3 [2, 2, 2, 3, 3, 3, 5, 11, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_11, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_207547 : Nat.Prime 207547 :=
  lucas_cert 207547 2 3 [2, 3, 34591]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_34591])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_218363 : Nat.Prime 218363 :=
  lucas_cert 218363 2 3 [2, 23, 47, 101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_47, pr_101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_225671 : Nat.Prime 225671 :=
  lucas_cert 225671 23 3 [2, 5, 22567]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_22567])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_227489 : Nat.Prime 227489 :=
  lucas_cert 227489 3 3 [2, 2, 2, 2, 2, 7109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_235447 : Nat.Prime 235447 :=
  lucas_cert 235447 3 3 [2, 3, 39241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_39241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_252313 : Nat.Prime 252313 :=
  lucas_cert 252313 5 3 [2, 2, 2, 3, 10513]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_10513])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_262513 : Nat.Prime 262513 :=
  lucas_cert 262513 5 3 [2, 2, 2, 2, 3, 3, 1823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_1823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_269377 : Nat.Prime 269377 :=
  lucas_cert 269377 5 3 [2, 2, 2, 2, 2, 2, 3, 23, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_23, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_295049 : Nat.Prime 295049 :=
  lucas_cert 295049 3 3 [2, 2, 2, 13, 2837]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_2837])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_299993 : Nat.Prime 299993 :=
  lucas_cert 299993 5 3 [2, 2, 2, 7, 11, 487]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_11, pr_487])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_303367 : Nat.Prime 303367 :=
  lucas_cert 303367 5 3 [2, 3, 7, 31, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_31, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_318823 : Nat.Prime 318823 :=
  lucas_cert 318823 5 3 [2, 3, 7, 7591]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7591])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_321323 : Nat.Prime 321323 :=
  lucas_cert 321323 2 3 [2, 347, 463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_347, pr_463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_335669 : Nat.Prime 335669 :=
  lucas_cert 335669 2 3 [2, 2, 31, 2707]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_31, pr_2707])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_349759 : Nat.Prime 349759 :=
  lucas_cert 349759 7 3 [2, 3, 3, 3, 3, 17, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_17, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_361241 : Nat.Prime 361241 :=
  lucas_cert 361241 3 3 [2, 2, 2, 5, 11, 821]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_11, pr_821])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_406661 : Nat.Prime 406661 :=
  lucas_cert 406661 2 3 [2, 2, 5, 20333]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_20333])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_419527 : Nat.Prime 419527 :=
  lucas_cert 419527 5 3 [2, 3, 3, 3, 17, 457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_17, pr_457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_436727 : Nat.Prime 436727 :=
  lucas_cert 436727 5 3 [2, 218363]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_218363])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_493621 : Nat.Prime 493621 :=
  lucas_cert 493621 2 3 [2, 2, 3, 5, 19, 433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_19, pr_433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_499151 : Nat.Prime 499151 :=
  lucas_cert 499151 11 3 [2, 5, 5, 67, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_67, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_510931 : Nat.Prime 510931 :=
  lucas_cert 510931 2 3 [2, 3, 3, 5, 7, 811]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_811])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_524287 : Nat.Prime 524287 :=
  lucas_cert 524287 3 3 [2, 3, 3, 3, 7, 19, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_19, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_528487 : Nat.Prime 528487 :=
  lucas_cert 528487 3 3 [2, 3, 7, 12583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_12583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_550163 : Nat.Prime 550163 :=
  lucas_cert 550163 2 3 [2, 139, 1979]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_139, pr_1979])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_635317 : Nat.Prime 635317 :=
  lucas_cert 635317 5 3 [2, 2, 3, 11, 4813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_4813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_649657 : Nat.Prime 649657 :=
  lucas_cert 649657 5 3 [2, 2, 2, 3, 3, 7, 1289]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_1289])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_661267 : Nat.Prime 661267 :=
  lucas_cert 661267 2 3 [2, 3, 3, 17, 2161]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_17, pr_2161])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_671339 : Nat.Prime 671339 :=
  lucas_cert 671339 2 3 [2, 335669]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_335669])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_689041 : Nat.Prime 689041 :=
  lucas_cert 689041 7 3 [2, 2, 2, 2, 3, 3, 3, 5, 11, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_11, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_699053 : Nat.Prime 699053 :=
  lucas_cert 699053 2 3 [2, 2, 174763]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_174763])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_715699 : Nat.Prime 715699 :=
  lucas_cert 715699 3 3 [2, 3, 3, 39761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_39761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_739601 : Nat.Prime 739601 :=
  lucas_cert 739601 3 3 [2, 2, 2, 2, 5, 5, 43, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_43, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_747499 : Nat.Prime 747499 :=
  lucas_cert 747499 2 3 [2, 3, 19, 79, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_79, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_762491 : Nat.Prime 762491 :=
  lucas_cert 762491 2 3 [2, 5, 76249]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_76249])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_797021 : Nat.Prime 797021 :=
  lucas_cert 797021 2 3 [2, 2, 5, 7, 5693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_5693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_810361 : Nat.Prime 810361 :=
  lucas_cert 810361 7 3 [2, 2, 2, 3, 3, 5, 2251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_2251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_812639 : Nat.Prime 812639 :=
  lucas_cert 812639 11 3 [2, 29, 14011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_14011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_842887 : Nat.Prime 842887 :=
  lucas_cert 842887 3 3 [2, 3, 3, 3, 3, 11, 11, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_11, pr_11, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_882241 : Nat.Prime 882241 :=
  lucas_cert 882241 11 3 [2, 2, 2, 2, 2, 2, 3, 5, 919]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_919])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_920687 : Nat.Prime 920687 :=
  lucas_cert 920687 5 3 [2, 13, 17, 2083]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_17, pr_2083])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1083463 : Nat.Prime 1083463 :=
  lucas_cert 1083463 3 3 [2, 3, 359, 503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_359, pr_503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1174669 : Nat.Prime 1174669 :=
  lucas_cert 1174669 2 3 [2, 2, 3, 11, 11, 809]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_11, pr_809])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1212847 : Nat.Prime 1212847 :=
  lucas_cert 1212847 5 3 [2, 3, 19, 10639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_10639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1226083 : Nat.Prime 1226083 :=
  lucas_cert 1226083 3 3 [2, 3, 11, 13, 1429]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_13, pr_1429])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1238789 : Nat.Prime 1238789 :=
  lucas_cert 1238789 2 3 [2, 2, 61, 5077]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_61, pr_5077])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1275293 : Nat.Prime 1275293 :=
  lucas_cert 1275293 2 3 [2, 2, 318823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_318823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1310329 : Nat.Prime 1310329 :=
  lucas_cert 1310329 7 3 [2, 2, 2, 3, 3, 18199]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_18199])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1415681 : Nat.Prime 1415681 :=
  lucas_cert 1415681 3 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_7, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1578859 : Nat.Prime 1578859 :=
  lucas_cert 1578859 3 3 [2, 3, 17, 23, 673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_23, pr_673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1707791 : Nat.Prime 1707791 :=
  lucas_cert 1707791 7 3 [2, 5, 7, 31, 787]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_31, pr_787])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1929527 : Nat.Prime 1929527 :=
  lucas_cert 1929527 5 3 [2, 19, 50777]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_50777])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2050721 : Nat.Prime 2050721 :=
  lucas_cert 2050721 3 3 [2, 2, 2, 2, 2, 5, 7, 1831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_7, pr_1831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2099863 : Nat.Prime 2099863 :=
  lucas_cert 2099863 3 3 [2, 3, 3, 43, 2713]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_43, pr_2713])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2281057 : Nat.Prime 2281057 :=
  lucas_cert 2281057 5 3 [2, 2, 2, 2, 2, 3, 23761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_23761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2351599 : Nat.Prime 2351599 :=
  lucas_cert 2351599 6 3 [2, 3, 31, 47, 269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_47, pr_269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2356307 : Nat.Prime 2356307 :=
  lucas_cert 2356307 2 3 [2, 293, 4021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_293, pr_4021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2395739 : Nat.Prime 2395739 :=
  lucas_cert 2395739 2 3 [2, 1061, 1129]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_1061, pr_1129])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2478793 : Nat.Prime 2478793 :=
  lucas_cert 2478793 10 3 [2, 2, 2, 3, 179, 577]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_179, pr_577])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2511941 : Nat.Prime 2511941 :=
  lucas_cert 2511941 2 3 [2, 2, 5, 125597]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_125597])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2548141 : Nat.Prime 2548141 :=
  lucas_cert 2548141 23 3 [2, 2, 3, 5, 7, 6067]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_7, pr_6067])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2578907 : Nat.Prime 2578907 :=
  lucas_cert 2578907 2 3 [2, 11, 117223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_117223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2638873 : Nat.Prime 2638873 :=
  lucas_cert 2638873 5 3 [2, 2, 2, 3, 3, 3, 19, 643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_19, pr_643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2654303 : Nat.Prime 2654303 :=
  lucas_cert 2654303 7 3 [2, 7, 189593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_189593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2708053 : Nat.Prime 2708053 :=
  lucas_cert 2708053 2 3 [2, 2, 3, 225671]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_225671])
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

theorem pr_3216671 : Nat.Prime 3216671 :=
  lucas_cert 3216671 23 3 [2, 5, 67, 4801]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_67, pr_4801])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3245467 : Nat.Prime 3245467 :=
  lucas_cert 3245467 5 3 [2, 3, 7, 7, 7, 19, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_7, pr_19, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3320753 : Nat.Prime 3320753 :=
  lucas_cert 3320753 3 3 [2, 2, 2, 2, 207547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_207547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3988021 : Nat.Prime 3988021 :=
  lucas_cert 3988021 6 3 [2, 2, 3, 5, 66467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_66467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4333853 : Nat.Prime 4333853 :=
  lucas_cert 4333853 2 3 [2, 2, 1083463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1083463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4334893 : Nat.Prime 4334893 :=
  lucas_cert 4334893 2 3 [2, 2, 3, 361241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_361241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4744297 : Nat.Prime 4744297 :=
  lucas_cert 4744297 5 3 [2, 2, 2, 3, 3, 131, 503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_131, pr_503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5755691 : Nat.Prime 5755691 :=
  lucas_cert 5755691 7 3 [2, 5, 17, 33857]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_33857])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6272017 : Nat.Prime 6272017 :=
  lucas_cert 6272017 7 3 [2, 2, 2, 2, 3, 41, 3187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_41, pr_3187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6488819 : Nat.Prime 6488819 :=
  lucas_cert 6488819 2 3 [2, 7, 269, 1723]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_269, pr_1723])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6769591 : Nat.Prime 6769591 :=
  lucas_cert 6769591 12 3 [2, 3, 5, 23, 9811]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_23, pr_9811])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8583937 : Nat.Prime 8583937 :=
  lucas_cert 8583937 7 3 [2, 2, 2, 2, 2, 2, 2, 2, 3, 11177]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_11177])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8752339 : Nat.Prime 8752339 :=
  lucas_cert 8752339 3 3 [2, 3, 3, 7, 69463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_69463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8949937 : Nat.Prime 8949937 :=
  lucas_cert 8949937 7 3 [2, 2, 2, 2, 3, 137, 1361]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_137, pr_1361])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9997711 : Nat.Prime 9997711 :=
  lucas_cert 9997711 15 3 [2, 3, 5, 151, 2207]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_151, pr_2207])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10089917 : Nat.Prime 10089917 :=
  lucas_cert 10089917 2 3 [2, 2, 23, 109673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_109673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10567201 : Nat.Prime 10567201 :=
  lucas_cert 10567201 11 3 [2, 2, 2, 2, 2, 3, 5, 5, 7, 17, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_7, pr_17, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11492353 : Nat.Prime 11492353 :=
  lucas_cert 11492353 7 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 29, 43]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_29, pr_43])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12391343 : Nat.Prime 12391343 :=
  lucas_cert 12391343 5 3 [2, 23, 269377]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_269377])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13454377 : Nat.Prime 13454377 :=
  lucas_cert 13454377 19 3 [2, 2, 2, 3, 13, 29, 1487]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_13, pr_29, pr_1487])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13724839 : Nat.Prime 13724839 :=
  lucas_cert 13724839 6 3 [2, 3, 3, 762491]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_762491])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13760251 : Nat.Prime 13760251 :=
  lucas_cert 13760251 2 3 [2, 3, 5, 5, 5, 7, 2621]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_5, pr_7, pr_2621])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14025233 : Nat.Prime 14025233 :=
  lucas_cert 14025233 3 3 [2, 2, 2, 2, 13, 67429]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_13, pr_67429])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14432107 : Nat.Prime 14432107 :=
  lucas_cert 14432107 2 3 [2, 3, 13, 185027]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_185027])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14639797 : Nat.Prime 14639797 :=
  lucas_cert 14639797 2 3 [2, 2, 3, 3, 406661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_406661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17089183 : Nat.Prime 17089183 :=
  lucas_cert 17089183 3 4 [2, 3, 3, 11, 17, 5077]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_17, pr_5077])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17339573 : Nat.Prime 17339573 :=
  lucas_cert 17339573 2 4 [2, 2, 4334893]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_4334893])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17788877 : Nat.Prime 17788877 :=
  lucas_cert 17788877 2 4 [2, 2, 7, 635317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_635317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18413741 : Nat.Prime 18413741 :=
  lucas_cert 18413741 2 4 [2, 2, 5, 920687]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_920687])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22366891 : Nat.Prime 22366891 :=
  lucas_cert 22366891 3 4 [2, 3, 3, 5, 7, 13, 2731]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_13, pr_2731])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30282947 : Nat.Prime 30282947 :=
  lucas_cert 30282947 2 4 [2, 37, 47, 8707]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_37, pr_47, pr_8707])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36093121 : Nat.Prime 36093121 :=
  lucas_cert 36093121 29 4 [2, 2, 2, 2, 2, 2, 3, 5, 7, 41, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_41, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39444557 : Nat.Prime 39444557 :=
  lucas_cert 39444557 2 4 [2, 2, 17, 191, 3037]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_191, pr_3037])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48841097 : Nat.Prime 48841097 :=
  lucas_cert 48841097 3 4 [2, 2, 2, 19, 321323]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_19, pr_321323])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48912491 : Nat.Prime 48912491 :=
  lucas_cert 48912491 10 4 [2, 5, 11, 23, 19333]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_23, pr_19333])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49336099 : Nat.Prime 49336099 :=
  lucas_cert 49336099 2 4 [2, 3, 7, 1174669]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_1174669])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51118297 : Nat.Prime 51118297 :=
  lucas_cert 51118297 7 4 [2, 2, 2, 3, 71, 131, 229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_71, pr_131, pr_229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53970481 : Nat.Prime 53970481 :=
  lucas_cert 53970481 7 4 [2, 2, 2, 2, 3, 3, 5, 74959]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_74959])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58352641 : Nat.Prime 58352641 :=
  lucas_cert 58352641 11 4 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 29, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_29, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_64875199 : Nat.Prime 64875199 :=
  lucas_cert 64875199 3 4 [2, 3, 877, 12329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_877, pr_12329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_77555939 : Nat.Prime 77555939 :=
  lucas_cert 77555939 2 4 [2, 17, 2281057]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_2281057])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_85880051 : Nat.Prime 85880051 :=
  lucas_cert 85880051 2 4 [2, 5, 5, 823, 2087]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_823, pr_2087])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_95356433 : Nat.Prime 95356433 :=
  lucas_cert 95356433 3 4 [2, 2, 2, 2, 97, 61441]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_97, pr_61441])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106006507 : Nat.Prime 106006507 :=
  lucas_cert 106006507 2 4 [2, 3, 809, 21839]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_809, pr_21839])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_113471909 : Nat.Prime 113471909 :=
  lucas_cert 113471909 2 4 [2, 2, 11, 2578907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_2578907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_144362593 : Nat.Prime 144362593 :=
  lucas_cert 144362593 10 4 [2, 2, 2, 2, 2, 3, 3, 11, 45569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_11, pr_45569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_148055441 : Nat.Prime 148055441 :=
  lucas_cert 148055441 3 4 [2, 2, 2, 2, 5, 13, 29, 4909]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_13, pr_29, pr_4909])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_155542661 : Nat.Prime 155542661 :=
  lucas_cert 155542661 2 4 [2, 2, 5, 7, 7, 13, 29, 421]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_7, pr_13, pr_29, pr_421])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_160465489 : Nat.Prime 160465489 :=
  lucas_cert 160465489 17 4 [2, 2, 2, 2, 3, 19, 175949]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_19, pr_175949])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_171071713 : Nat.Prime 171071713 :=
  lucas_cert 171071713 10 4 [2, 2, 2, 2, 2, 3, 3, 7, 84857]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_84857])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_173716541 : Nat.Prime 173716541 :=
  lucas_cert 173716541 2 4 [2, 2, 5, 17, 510931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_17, pr_510931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_186885343 : Nat.Prime 186885343 :=
  lucas_cert 186885343 3 4 [2, 3, 3, 7, 797, 1861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_797, pr_1861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_190712867 : Nat.Prime 190712867 :=
  lucas_cert 190712867 2 4 [2, 95356433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_95356433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_194902553 : Nat.Prime 194902553 :=
  lucas_cert 194902553 3 4 [2, 2, 2, 13, 17, 23, 4793]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_17, pr_23, pr_4793])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_202029703 : Nat.Prime 202029703 :=
  lucas_cert 202029703 3 4 [2, 3, 7, 79, 60889]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_79, pr_60889])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_209831249 : Nat.Prime 209831249 :=
  lucas_cert 209831249 3 4 [2, 2, 2, 2, 11, 257, 4639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_257, pr_4639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_219980531 : Nat.Prime 219980531 :=
  lucas_cert 219980531 6 4 [2, 5, 7, 11, 109, 2621]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_11, pr_109, pr_2621])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_229668251 : Nat.Prime 229668251 :=
  lucas_cert 229668251 7 4 [2, 5, 5, 5, 7, 37, 3547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_7, pr_37, pr_3547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_230913713 : Nat.Prime 230913713 :=
  lucas_cert 230913713 3 4 [2, 2, 2, 2, 14432107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_14432107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_304198337 : Nat.Prime 304198337 :=
  lucas_cert 304198337 3 4 [2, 2, 2, 2, 2, 2, 13, 59, 6197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_59, pr_6197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_347433083 : Nat.Prime 347433083 :=
  lucas_cert 347433083 2 4 [2, 173716541]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_173716541])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_359661017 : Nat.Prime 359661017 :=
  lucas_cert 359661017 5 4 [2, 2, 2, 11, 13, 29, 37, 293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_13, pr_29, pr_37, pr_293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_419917657 : Nat.Prime 419917657 :=
  lucas_cert 419917657 7 4 [2, 2, 2, 3, 61, 97, 2957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_61, pr_97, pr_2957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_557011561 : Nat.Prime 557011561 :=
  lucas_cert 557011561 13 4 [2, 2, 2, 3, 5, 7, 173, 3833]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_173, pr_3833])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_747541373 : Nat.Prime 747541373 :=
  lucas_cert 747541373 2 4 [2, 2, 186885343]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_186885343])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_865045189 : Nat.Prime 865045189 :=
  lucas_cert 865045189 2 4 [2, 2, 3, 3, 7, 373, 9203]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_7, pr_373, pr_9203])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1315366841 : Nat.Prime 1315366841 :=
  lucas_cert 1315366841 3 4 [2, 2, 2, 5, 17, 229, 8447]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_17, pr_229, pr_8447])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1392285677 : Nat.Prime 1392285677 :=
  lucas_cert 1392285677 2 4 [2, 2, 797, 436727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_797, pr_436727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1436271799 : Nat.Prime 1436271799 :=
  lucas_cert 1436271799 19 4 [2, 3, 13, 18413741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_18413741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1591582393 : Nat.Prime 1591582393 :=
  lucas_cert 1591582393 5 4 [2, 2, 2, 3, 3, 3, 43, 349, 491]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_43, pr_349, pr_491])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1715089697 : Nat.Prime 1715089697 :=
  lucas_cert 1715089697 3 4 [2, 2, 2, 2, 2, 29, 41, 45077]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_29, pr_41, pr_45077])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1755750671 : Nat.Prime 1755750671 :=
  lucas_cert 1755750671 11 4 [2, 5, 19, 101, 91493]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_19, pr_101, pr_91493])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2293661479 : Nat.Prime 2293661479 :=
  lucas_cert 2293661479 3 4 [2, 3, 389, 523, 1879]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_389, pr_523, pr_1879])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2433586697 : Nat.Prime 2433586697 :=
  lucas_cert 2433586697 3 4 [2, 2, 2, 304198337]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_304198337])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2578282969 : Nat.Prime 2578282969 :=
  lucas_cert 2578282969 13 4 [2, 2, 2, 3, 17, 1193, 5297]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_17, pr_1193, pr_5297])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3114011861 : Nat.Prime 3114011861 :=
  lucas_cert 3114011861 2 4 [2, 2, 5, 23, 6769591]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_23, pr_6769591])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4981129501 : Nat.Prime 4981129501 :=
  lucas_cert 4981129501 6 5 [2, 2, 3, 5, 5, 5, 3320753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_3320753])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5435488351 : Nat.Prime 5435488351 :=
  lucas_cert 5435488351 3 5 [2, 3, 3, 5, 5, 79, 152897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_79, pr_152897])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5928567167 : Nat.Prime 5928567167 :=
  lucas_cert 5928567167 5 5 [2, 71, 79, 528487]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_71, pr_79, pr_528487])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12711230893 : Nat.Prime 12711230893 :=
  lucas_cert 12711230893 2 5 [2, 2, 3, 3, 10103, 34949]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_10103, pr_34949])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13046808839 : Nat.Prime 13046808839 :=
  lucas_cert 13046808839 7 5 [2, 7, 1867, 499151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_1867, pr_499151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14362717991 : Nat.Prime 14362717991 :=
  lucas_cert 14362717991 13 5 [2, 5, 1436271799]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_1436271799])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15922067401 : Nat.Prime 15922067401 :=
  lucas_cert 15922067401 13 5 [2, 2, 2, 3, 3, 3, 5, 5, 17, 23, 7541]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_5, pr_17, pr_23, pr_7541])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16203007441 : Nat.Prime 16203007441 :=
  lucas_cert 16203007441 7 5 [2, 2, 2, 2, 3, 3, 5, 37, 79, 7699]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_37, pr_79, pr_7699])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17181688193 : Nat.Prime 17181688193 :=
  lucas_cert 17181688193 3 5 [2, 2, 2, 2, 2, 2, 2, 43, 241, 12953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_43, pr_241, pr_12953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25061142187 : Nat.Prime 25061142187 :=
  lucas_cert 25061142187 2 5 [2, 3, 3, 1392285677]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1392285677])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26619031913 : Nat.Prime 26619031913 :=
  lucas_cert 26619031913 3 5 [2, 2, 2, 11, 439, 689041]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_439, pr_689041])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30696068831 : Nat.Prime 30696068831 :=
  lucas_cert 30696068831 7 5 [2, 5, 7, 19, 53, 359, 1213]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_19, pr_53, pr_359, pr_1213])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35532364099 : Nat.Prime 35532364099 :=
  lucas_cert 35532364099 10 5 [2, 3, 7, 11, 229, 263, 1277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_229, pr_263, pr_1277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48960685717 : Nat.Prime 48960685717 :=
  lucas_cert 48960685717 2 5 [2, 2, 3, 137, 373, 79843]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_137, pr_373, pr_79843])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62280237221 : Nat.Prime 62280237221 :=
  lucas_cert 62280237221 2 5 [2, 2, 5, 3114011861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_3114011861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_64222521413 : Nat.Prime 64222521413 :=
  lucas_cert 64222521413 2 5 [2, 2, 7, 2293661479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_2293661479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_77158673929 : Nat.Prime 77158673929 :=
  lucas_cert 77158673929 11 5 [2, 2, 2, 3, 3, 3, 7, 73, 699053]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_73, pr_699053])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_92476294487 : Nat.Prime 92476294487 :=
  lucas_cert 92476294487 5 5 [2, 19, 2433586697]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_2433586697])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_123739379329 : Nat.Prime 123739379329 :=
  lucas_cert 123739379329 7 5 [2, 2, 2, 2, 2, 2, 2, 3, 19, 241, 70373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_19, pr_241, pr_70373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_167937877721 : Nat.Prime 167937877721 :=
  lucas_cert 167937877721 3 5 [2, 2, 2, 5, 37, 43, 2638873]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_37, pr_43, pr_2638873])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_231017337191 : Nat.Prime 231017337191 :=
  lucas_cert 231017337191 7 5 [2, 5, 269, 85880051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_269, pr_85880051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_233071301087 : Nat.Prime 233071301087 :=
  lucas_cert 233071301087 5 5 [2, 13, 79, 113471909]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_79, pr_113471909])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_269089806001 : Nat.Prime 269089806001 :=
  lucas_cert 269089806001 37 5 [2, 2, 2, 2, 3, 5, 5, 5, 41, 107, 10223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_41, pr_107, pr_10223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_310163988713 : Nat.Prime 310163988713 :=
  lucas_cert 310163988713 3 5 [2, 2, 2, 57751, 671339]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_57751, pr_671339])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_545783283659 : Nat.Prime 545783283659 :=
  lucas_cert 545783283659 2 5 [2, 19, 14362717991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_14362717991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_701711981237 : Nat.Prime 701711981237 :=
  lucas_cert 701711981237 2 5 [2, 2, 7, 25061142187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_25061142187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_958083112801 : Nat.Prime 958083112801 :=
  lucas_cert 958083112801 7 5 [2, 2, 2, 2, 2, 3, 3, 5, 5, 11, 41, 295049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_11, pr_41, pr_295049])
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

theorem pr_1294668122819 : Nat.Prime 1294668122819 :=
  lucas_cert 1294668122819 6 6 [2, 7, 92476294487]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_92476294487])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1677882477877 : Nat.Prime 1677882477877 :=
  lucas_cert 1677882477877 2 6 [2, 2, 3, 11, 12711230893]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_12711230893])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1707427344097 : Nat.Prime 1707427344097 :=
  lucas_cert 1707427344097 5 6 [2, 2, 2, 2, 2, 3, 3, 5928567167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5928567167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1864388056649 : Nat.Prime 1864388056649 :=
  lucas_cert 1864388056649 3 6 [2, 2, 2, 13, 13, 19, 173, 419527]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_13, pr_19, pr_173, pr_419527])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1971764055031 : Nat.Prime 1971764055031 :=
  lucas_cert 1971764055031 7 6 [2, 3, 5, 7, 11, 15601, 54713]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_11, pr_15601, pr_54713])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2932031007403 : Nat.Prime 2932031007403 :=
  lucas_cert 2932031007403 3 6 [2, 3, 7, 7, 43, 127, 337, 5419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_43, pr_127, pr_337, pr_5419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3723184606693 : Nat.Prime 3723184606693 :=
  lucas_cert 3723184606693 2 6 [2, 2, 3, 53, 347, 521, 32381]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_53, pr_347, pr_521, pr_32381])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3743659166369 : Nat.Prime 3743659166369 :=
  lucas_cert 3743659166369 6 6 [2, 2, 2, 2, 2, 11, 29, 113, 3245467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_11, pr_29, pr_113, pr_3245467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4367017912121 : Nat.Prime 4367017912121 :=
  lucas_cert 4367017912121 11 6 [2, 2, 2, 5, 83, 1315366841]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_83, pr_1315366841])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7344102857551 : Nat.Prime 7344102857551 :=
  lucas_cert 7344102857551 3 6 [2, 3, 5, 5, 48960685717]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_48960685717])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8550317731777 : Nat.Prime 8550317731777 :=
  lucas_cert 8550317731777 10 6 [2, 2, 2, 2, 2, 2, 3, 1129, 39444557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_1129, pr_39444557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8734035824243 : Nat.Prime 8734035824243 :=
  lucas_cert 8734035824243 2 6 [2, 4367017912121]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_4367017912121])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11116732765493 : Nat.Prime 11116732765493 :=
  lucas_cert 11116732765493 2 6 [2, 2, 599, 1973, 2351599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_599, pr_1973, pr_2351599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13528921548413 : Nat.Prime 13528921548413 :=
  lucas_cert 13528921548413 2 6 [2, 2, 19, 73, 1861, 1310329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_73, pr_1861, pr_1310329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15686603697451 : Nat.Prime 15686603697451 :=
  lucas_cert 15686603697451 3 6 [2, 3, 5, 5, 7, 43, 347433083]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_7, pr_43, pr_347433083])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22666659452117 : Nat.Prime 22666659452117 :=
  lucas_cert 22666659452117 2 6 [2, 2, 17, 2309, 144362593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_17, pr_2309, pr_144362593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22763003975641 : Nat.Prime 22763003975641 :=
  lucas_cert 22763003975641 7 6 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 5, 43, 653, 3089]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_3, pr_3, pr_3, pr_5, pr_43, pr_653, pr_3089])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28990062557387 : Nat.Prime 28990062557387 :=
  lucas_cert 28990062557387 2 6 [2, 7, 812639, 2548141]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_812639, pr_2548141])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_112690204710403 : Nat.Prime 112690204710403 :=
  lucas_cert 112690204710403 3 6 [2, 3, 11, 1707427344097]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_1707427344097])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_114282372716711 : Nat.Prime 114282372716711 :=
  lucas_cert 114282372716711 11 6 [2, 5, 11, 23, 29, 41, 167, 227489]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_23, pr_29, pr_41, pr_167, pr_227489])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_150316266390949 : Nat.Prime 150316266390949 :=
  lucas_cert 150316266390949 11 6 [2, 2, 3, 3, 7, 67, 647, 13760251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_7, pr_67, pr_647, pr_13760251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_206397284720773 : Nat.Prime 206397284720773 :=
  lucas_cert 206397284720773 2 6 [2, 2, 3, 139, 123739379329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_139, pr_123739379329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_558151817173877 : Nat.Prime 558151817173877 :=
  lucas_cert 558151817173877 2 7 [2, 2, 19, 7344102857551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_7344102857551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_677576445968761 : Nat.Prime 677576445968761 :=
  lucas_cert 677576445968761 17 7 [2, 2, 2, 3, 5, 13, 8893, 48841097]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_13, pr_8893, pr_48841097])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_692053203679613 : Nat.Prime 692053203679613 :=
  lucas_cert 692053203679613 2 7 [2, 2, 317, 545783283659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_317, pr_545783283659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_929354179927357 : Nat.Prime 929354179927357 :=
  lucas_cert 929354179927357 5 7 [2, 2, 3, 3, 29, 29, 30696068831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_29, pr_29, pr_30696068831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1353275408310521 : Nat.Prime 1353275408310521 :=
  lucas_cert 1353275408310521 3 7 [2, 2, 2, 5, 491, 6829, 10089917]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_491, pr_6829, pr_10089917])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1492823246490493 : Nat.Prime 1492823246490493 :=
  lucas_cert 1492823246490493 5 7 [2, 2, 3, 7, 193, 21247, 4333853]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_193, pr_21247, pr_4333853])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1578630273237833 : Nat.Prime 1578630273237833 :=
  lucas_cert 1578630273237833 5 7 [2, 2, 2, 53, 3723184606693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_53, pr_3723184606693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1889844570133811 : Nat.Prime 1889844570133811 :=
  lucas_cert 1889844570133811 2 7 [2, 5, 17, 11116732765493]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_11116732765493])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3481972202440609 : Nat.Prime 3481972202440609 :=
  lucas_cert 3481972202440609 7 7 [2, 2, 2, 2, 2, 3, 2111, 17181688193]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_2111, pr_17181688193])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5030293249174871 : Nat.Prime 5030293249174871 :=
  lucas_cert 5030293249174871 13 7 [2, 5, 100987, 4981129501]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_100987, pr_4981129501])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6839891773243241 : Nat.Prime 6839891773243241 :=
  lucas_cert 6839891773243241 3 7 [2, 2, 2, 5, 103, 15661, 106006507]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_103, pr_15661, pr_106006507])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7265144438717153 : Nat.Prime 7265144438717153 :=
  lucas_cert 7265144438717153 3 7 [2, 2, 2, 2, 2, 13, 683, 2857, 8949937]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_683, pr_2857, pr_8949937])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8594291251055113 : Nat.Prime 8594291251055113 :=
  lucas_cert 8594291251055113 5 7 [2, 2, 2, 3, 41, 8734035824243]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_41, pr_8734035824243])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8701762963394723 : Nat.Prime 8701762963394723 :=
  lucas_cert 8701762963394723 2 7 [2, 13, 797021, 419917657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_797021, pr_419917657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11306475992526623 : Nat.Prime 11306475992526623 :=
  lucas_cert 11306475992526623 5 7 [2, 29, 111029, 1755750671]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_111029, pr_1755750671])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13381362208334801 : Nat.Prime 13381362208334801 :=
  lucas_cert 13381362208334801 3 7 [2, 2, 2, 2, 5, 5, 2251, 7247, 2050721]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_2251, pr_7247, pr_2050721])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13579413799013453 : Nat.Prime 13579413799013453 :=
  lucas_cert 13579413799013453 2 7 [2, 2, 13, 13, 211, 143971, 661267]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_13, pr_211, pr_143971, pr_661267])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17901725548950143 : Nat.Prime 17901725548950143 :=
  lucas_cert 17901725548950143 5 7 [2, 43, 1091, 235447, 810361]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_43, pr_1091, pr_235447, pr_810361])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24256748249895719 : Nat.Prime 24256748249895719 :=
  lucas_cert 24256748249895719 19 7 [2, 12659, 958083112801]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_12659, pr_958083112801])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38257184231365987 : Nat.Prime 38257184231365987 :=
  lucas_cert 38257184231365987 3 7 [2, 3, 3, 17, 127, 137, 821, 8752339]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_17, pr_127, pr_137, pr_821, pr_8752339])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41113485425223749 : Nat.Prime 41113485425223749 :=
  lucas_cert 41113485425223749 2 7 [2, 2, 37, 149, 1864388056649]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_37, pr_149, pr_1864388056649])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_118798688620191439 : Nat.Prime 118798688620191439 :=
  lucas_cert 118798688620191439 6 8 [2, 3, 3, 59, 73, 509, 27653, 108869]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_59, pr_73, pr_509, pr_27653, pr_108869])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_291438334156037699 : Nat.Prime 291438334156037699 :=
  lucas_cert 291438334156037699 6 8 [2, 7, 17, 23, 829, 64222521413]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_17, pr_23, pr_829, pr_64222521413])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_412401493767209041 : Nat.Prime 412401493767209041 :=
  lucas_cert 412401493767209041 11 8 [2, 2, 2, 2, 3, 3, 3, 3, 5, 17, 3743659166369]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_17, pr_3743659166369])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_581283643249112959 : Nat.Prime 581283643249112959 :=
  lucas_cert 581283643249112959 6 8 [2, 3, 3, 7, 11, 31, 13528921548413]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_11, pr_31, pr_13528921548413])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_582161957997497257 : Nat.Prime 582161957997497257 :=
  lucas_cert 582161957997497257 10 8 [2, 2, 2, 3, 24256748249895719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_24256748249895719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1066141888420548529 : Nat.Prime 1066141888420548529 :=
  lucas_cert 1066141888420548529 11 8 [2, 2, 2, 2, 3, 3, 3, 3517, 701711981237]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3517, pr_701711981237])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2077593848748700609 : Nat.Prime 2077593848748700609 :=
  lucas_cert 2077593848748700609 11 8 [2, 2, 2, 2, 2, 2, 3, 17, 2731, 233071301087]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_17, pr_2731, pr_233071301087])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3957266597384318051 : Nat.Prime 3957266597384318051 :=
  lucas_cert 3957266597384318051 2 8 [2, 5, 5, 7, 11306475992526623]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_11306475992526623])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4484260780698749381 : Nat.Prime 4484260780698749381 :=
  lucas_cert 4484260780698749381 2 8 [2, 2, 5, 11, 11, 2478793, 747541373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_11, pr_11, pr_2478793, pr_747541373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4710883168879506001 : Nat.Prime 4710883168879506001 :=
  lucas_cert 4710883168879506001 19 8 [2, 2, 2, 2, 3, 3, 5, 5, 5, 41, 41, 184711, 842887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_5, pr_41, pr_41, pr_184711, pr_842887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6415442854040277877 : Nat.Prime 6415442854040277877 :=
  lucas_cert 6415442854040277877 2 8 [2, 2, 3, 7, 13, 23, 23, 1929527, 5755691]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_13, pr_23, pr_23, pr_1929527, pr_5755691])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6604460483466920341 : Nat.Prime 6604460483466920341 :=
  lucas_cert 6604460483466920341 14 8 [2, 2, 3, 5, 7, 23, 23, 163, 503, 659, 550163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_7, pr_23, pr_23, pr_163, pr_503, pr_659, pr_550163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29111948248642861801 : Nat.Prime 29111948248642861801 :=
  lucas_cert 29111948248642861801 19 9 [2, 2, 2, 3, 5, 5, 11, 17, 23, 1123, 7877, 1275293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_11, pr_17, pr_23, pr_1123, pr_7877, pr_1275293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_53269077130018360909 : Nat.Prime 53269077130018360909 :=
  lucas_cert 53269077130018360909 6 9 [2, 2, 3, 11, 59, 6839891773243241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_59, pr_6839891773243241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_141939854226247237841 : Nat.Prime 141939854226247237841 :=
  lucas_cert 141939854226247237841 3 9 [2, 2, 2, 2, 5, 44753, 2708053, 14639797]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_44753, pr_2708053, pr_14639797])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_145029391828892482069 : Nat.Prime 145029391828892482069 :=
  lucas_cert 145029391828892482069 6 9 [2, 2, 3, 3, 3, 3, 3, 2395739, 62280237221]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_2395739, pr_62280237221])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_320201480357035392719 : Nat.Prime 320201480357035392719 :=
  lucas_cert 320201480357035392719 7 9 [2, 421, 1226083, 310163988713]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_421, pr_1226083, pr_310163988713])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_334889122486332892403 : Nat.Prime 334889122486332892403 :=
  lucas_cert 334889122486332892403 2 9 [2, 19, 2531, 3481972202440609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_2531, pr_3481972202440609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_347092633439915995883 : Nat.Prime 347092633439915995883 :=
  lucas_cert 347092633439915995883 2 9 [2, 131, 701, 1889844570133811]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_131, pr_701, pr_1889844570133811])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_917521849296168969407 : Nat.Prime 917521849296168969407 :=
  lucas_cert 917521849296168969407 5 9 [2, 773, 26183, 22666659452117]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_773, pr_26183, pr_22666659452117])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5519485418336288303251 : Nat.Prime 5519485418336288303251 :=
  lucas_cert 5519485418336288303251 3 10 [2, 3, 5, 5, 5, 179, 41113485425223749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_5, pr_179, pr_41113485425223749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10619972457414807908329 : Nat.Prime 10619972457414807908329 :=
  lucas_cert 10619972457414807908329 14 10 [2, 2, 2, 3, 67, 6604460483466920341]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_67, pr_6604460483466920341])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10811685698019435824767 : Nat.Prime 10811685698019435824767 :=
  lucas_cert 10811685698019435824767 3 10 [2, 3, 3, 44887, 13381362208334801]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_44887, pr_13381362208334801])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13754192665763002837193 : Nat.Prime 13754192665763002837193 :=
  lucas_cert 13754192665763002837193 3 10 [2, 2, 2, 347, 3319, 1492823246490493]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_347, pr_3319, pr_1492823246490493])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19963778429046466946251 : Nat.Prime 19963778429046466946251 :=
  lucas_cert 19963778429046466946251 11 10 [2, 3, 3, 5, 5, 5, 5, 11, 43, 7039, 43013, 12391343]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_5, pr_5, pr_11, pr_43, pr_7039, pr_43013, pr_12391343])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33483907090571462768693 : Nat.Prime 33483907090571462768693 :=
  lucas_cert 33483907090571462768693 2 10 [2, 2, 47, 67, 89, 277, 653, 3347, 49336099]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_47, pr_67, pr_89, pr_277, pr_653, pr_3347, pr_49336099])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_201487636602438195784363 : Nat.Prime 201487636602438195784363 :=
  lucas_cert 201487636602438195784363 3 10 [2, 3, 7, 79, 2731, 8191, 121369, 22366891]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_79, pr_2731, pr_8191, pr_121369, pr_22366891])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_576056744344360938778069 : Nat.Prime 576056744344360938778069 :=
  lucas_cert 576056744344360938778069 2 10 [2, 2, 3, 331, 145029391828892482069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_331, pr_145029391828892482069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1045152523324273849461167 : Nat.Prime 1045152523324273849461167 :=
  lucas_cert 1045152523324273849461167 5 10 [2, 1471, 262513, 1353275408310521]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_1471, pr_262513, pr_1353275408310521])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3322074492114439339302799 : Nat.Prime 3322074492114439339302799 :=
  lucas_cert 3322074492114439339302799 3 11 [2, 3, 47, 47, 421, 230913713, 2578282969]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_47, pr_47, pr_421, pr_230913713, pr_2578282969])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4114641232003272535381657 : Nat.Prime 4114641232003272535381657 :=
  lucas_cert 4114641232003272535381657 10 11 [2, 2, 2, 3, 7, 173, 1238789, 114282372716711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_173, pr_1238789, pr_114282372716711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5282364980404051013275727 : Nat.Prime 5282364980404051013275727 :=
  lucas_cert 5282364980404051013275727 5 11 [2, 31, 53970481, 1578630273237833]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_31, pr_53970481, pr_1578630273237833])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6834040335349578249140287 : Nat.Prime 6834040335349578249140287 :=
  lucas_cert 6834040335349578249140287 6 11 [2, 3, 3, 11, 43, 179, 4484260780698749381]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_43, pr_179, pr_4484260780698749381])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11053036065049294753459639 : Nat.Prime 11053036065049294753459639 :=
  lucas_cert 11053036065049294753459639 13 11 [2, 3, 3, 7, 11, 43, 53, 97, 127, 337, 5419, 155542661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_11, pr_43, pr_53, pr_97, pr_127, pr_337, pr_5419, pr_155542661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57933475874647227555630907 : Nat.Prime 57933475874647227555630907 :=
  lucas_cert 57933475874647227555630907 3 11 [2, 3, 127, 715699, 190712867, 557011561]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_127, pr_715699, pr_190712867, pr_557011561])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_165134098685235268214864387 : Nat.Prime 165134098685235268214864387 :=
  lucas_cert 165134098685235268214864387 2 11 [2, 79, 1045152523324273849461167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_79, pr_1045152523324273849461167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_386998514733253384718422903 : Nat.Prime 386998514733253384718422903 :=
  lucas_cert 386998514733253384718422903 3 12 [2, 3, 3, 211, 14025233, 7265144438717153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_211, pr_14025233, pr_7265144438717153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2074330018022008957339796621 : Nat.Prime 2074330018022008957339796621 :=
  lucas_cert 2074330018022008957339796621 3 12 [2, 2, 5, 53, 181, 10811685698019435824767]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_53, pr_181, pr_10811685698019435824767])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6252486063629747388705510251 : Nat.Prime 6252486063629747388705510251 :=
  lucas_cert 6252486063629747388705510251 2 12 [2, 5, 5, 5, 176201, 141939854226247237841]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_176201, pr_141939854226247237841])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11355690325205671380495907537 : Nat.Prime 11355690325205671380495907537 :=
  lucas_cert 11355690325205671380495907537 5 12 [2, 2, 2, 2, 3, 7, 19, 67, 739601, 171071713, 209831249]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_19, pr_67, pr_739601, pr_171071713, pr_209831249])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_94894532780871583601342347501 : Nat.Prime 94894532780871583601342347501 :=
  lucas_cert 94894532780871583601342347501 6 13 [2, 2, 3, 3, 5, 5, 5, 5, 2511941, 9997711, 167937877721]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_5, pr_5, pr_2511941, pr_9997711, pr_167937877721])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106788290443848295284382097033 : Nat.Prime 106788290443848295284382097033 :=
  lucas_cert 106788290443848295284382097033 5 13 [2, 2, 2, 7, 19, 19, 5282364980404051013275727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_19, pr_19, pr_5282364980404051013275727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_109053678968940302364939183451 : Nat.Prime 109053678968940302364939183451 :=
  lucas_cert 109053678968940302364939183451 12 13 [2, 3, 3, 5, 5, 43, 16829, 334889122486332892403]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_43, pr_16829, pr_334889122486332892403])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_147805791577364818393554500159 : Nat.Prime 147805791577364818393554500159 :=
  lucas_cert 147805791577364818393554500159 7 13 [2, 128291, 576056744344360938778069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_128291, pr_576056744344360938778069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_182331128681207781784391813611 : Nat.Prime 182331128681207781784391813611 :=
  lucas_cert 182331128681207781784391813611 13 13 [2, 3, 5, 127, 131, 809, 51893, 8701762963394723]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_127, pr_131, pr_809, pr_51893, pr_8701762963394723])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3548950581098263559084652467359 : Nat.Prime 3548950581098263559084652467359 :=
  lucas_cert 3548950581098263559084652467359 3 13 [2, 3, 3, 3, 31, 43, 797, 106261, 582161957997497257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_31, pr_43, pr_797, pr_106261, pr_582161957997497257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4362989211422861340320935785851 : Nat.Prime 4362989211422861340320935785851 :=
  lucas_cert 4362989211422861340320935785851 6 13 [2, 5, 5, 7, 11, 13, 61, 4463, 320201480357035392719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_11, pr_13, pr_61, pr_4463, pr_320201480357035392719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22422033089729387206543804473353 : Nat.Prime 22422033089729387206543804473353 :=
  lucas_cert 22422033089729387206543804473353 3 14 [2, 2, 2, 206397284720773, 13579413799013453]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_206397284720773, pr_13579413799013453])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44844066179458774413087608946707 : Nat.Prime 44844066179458774413087608946707 :=
  lucas_cert 44844066179458774413087608946707 2 14 [2, 22422033089729387206543804473353]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_22422033089729387206543804473353])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_109801296198740392094858844294643 : Nat.Prime 109801296198740392094858844294643 :=
  lucas_cert 109801296198740392094858844294643 3 14 [2, 3, 7, 7, 13, 19, 47, 2339, 13754192665763002837193]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_13, pr_19, pr_47, pr_2339, pr_13754192665763002837193])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_163537220852725398851434325720959 : Nat.Prime 163537220852725398851434325720959 :=
  lucas_cert 163537220852725398851434325720959 3 14 [2, 3, 3, 3, 3, 7, 19, 23, 73, 252313, 77555939, 231017337191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_7, pr_19, pr_23, pr_73, pr_252313, pr_77555939, pr_231017337191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1276130308645500829341614664372811 : Nat.Prime 1276130308645500829341614664372811 :=
  lucas_cert 1276130308645500829341614664372811 3 14 [2, 3, 3, 5, 7, 11, 17339573, 10619972457414807908329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_11, pr_17339573, pr_10619972457414807908329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4103099462305089818203365940179923 : Nat.Prime 4103099462305089818203365940179923 :=
  lucas_cert 4103099462305089818203365940179923 5 14 [2, 13, 19, 1294668122819, 6415442854040277877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_19, pr_1294668122819, pr_6415442854040277877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7237497065445543055003057643920459 : Nat.Prime 7237497065445543055003057643920459 :=
  lucas_cert 7237497065445543055003057643920459 3 15 [2, 3, 131, 277, 281, 3533, 33483907090571462768693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_131, pr_277, pr_281, pr_3533, pr_33483907090571462768693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35758633131596900685051378954141001 : Nat.Prime 35758633131596900685051378954141001 :=
  lucas_cert 35758633131596900685051378954141001 11 15 [2, 2, 2, 3, 5, 5, 5, 19, 29, 131, 165134098685235268214864387]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_19, pr_29, pr_131, pr_165134098685235268214864387])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_64869389628010390354876471031934697 : Nat.Prime 64869389628010390354876471031934697 :=
  lucas_cert 64869389628010390354876471031934697 5 15 [2, 2, 2, 3, 299993, 747499, 17788877, 677576445968761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_299993, pr_747499, pr_17788877, pr_677576445968761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10350794431055162386718619237468234569 : Nat.Prime 10350794431055162386718619237468234569 :=
  lucas_cert 10350794431055162386718619237468234569 3 16 [2, 2, 2, 37, 131, 64875199, 4114641232003272535381657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_37, pr_131, pr_64875199, pr_4114641232003272535381657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11370117345354356965674898784672673433 : Nat.Prime 11370117345354356965674898784672673433 :=
  lucas_cert 11370117345354356965674898784672673433 5 16 [2, 2, 2, 3, 3, 13, 13, 199, 751, 6252486063629747388705510251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_13, pr_13, pr_199, pr_751, pr_6252486063629747388705510251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52773224898104594164331566333167688859 : Nat.Prime 52773224898104594164331566333167688859 :=
  lucas_cert 52773224898104594164331566333167688859 2 16 [2, 13, 41, 929354179927357, 53269077130018360909]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_41, pr_929354179927357, pr_53269077130018360909])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 :=
  lucas_cert 56713727820156410577229101238628035243 3 16 [2, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_7, pr_19, pr_43, pr_73, pr_127, pr_337, pr_5419, pr_92737, pr_649657, pr_77158673929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86323498072411892609099264946874934191 : Nat.Prime 86323498072411892609099264946874934191 :=
  lucas_cert 86323498072411892609099264946874934191 6 16 [2, 3, 5, 2654303, 3216671, 6488819, 30282947, 1715089697]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_2654303, pr_3216671, pr_6488819, pr_30282947, pr_1715089697])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_170141183460469231731687303715884105727 : Nat.Prime 170141183460469231731687303715884105727 :=
  lucas_cert 170141183460469231731687303715884105727 43 16 [2, 3, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_7, pr_19, pr_43, pr_73, pr_127, pr_337, pr_5419, pr_92737, pr_649657, pr_77158673929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_178391203341999710617930111627892436073 : Nat.Prime 178391203341999710617930111627892436073 :=
  lucas_cert 178391203341999710617930111627892436073 5 16 [2, 2, 2, 3, 3, 3, 11, 67, 14369, 112690204710403, 692053203679613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_11, pr_67, pr_14369, pr_112690204710403, pr_692053203679613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_433685074806886298028919267117655888254843 : Nat.Prime 433685074806886298028919267117655888254843 :=
  lucas_cert 433685074806886298028919267117655888254843 11 18 [2, 3, 11, 47, 131, 199, 5030293249174871, 1066141888420548529]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_47, pr_131, pr_199, pr_5030293249174871, pr_1066141888420548529])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19277953508827812039041992518373490404814983 : Nat.Prime 19277953508827812039041992518373490404814983 :=
  lucas_cert 19277953508827812039041992518373490404814983 3 18 [2, 3, 107, 569, 52773224898104594164331566333167688859]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_107, pr_569, pr_52773224898104594164331566333167688859])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_85416131985738447831284455896433339635010009 : Nat.Prime 85416131985738447831284455896433339635010009 :=
  lucas_cert 85416131985738447831284455896433339635010009 7 19 [2, 2, 2, 3, 31, 303367, 3988021, 94894532780871583601342347501]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_31, pr_303367, pr_3988021, pr_94894532780871583601342347501])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4264736459241843474205839940615946100153727709 : Nat.Prime 4264736459241843474205839940615946100153727709 :=
  lucas_cert 4264736459241843474205839940615946100153727709 2 19 [2, 2, 19, 865045189, 64869389628010390354876471031934697]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_865045189, pr_64869389628010390354876471031934697])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21956212251441109811515336841212614874208533417 : Nat.Prime 21956212251441109811515336841212614874208533417 :=
  lucas_cert 21956212251441109811515336841212614874208533417 17 20 [2, 2, 2, 3, 163, 493621, 11370117345354356965674898784672673433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_163, pr_493621, pr_11370117345354356965674898784672673433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25806248225716242845491832244899635927231330561 : Nat.Prime 25806248225716242845491832244899635927231330561 :=
  lucas_cert 25806248225716242845491832244899635927231330561 11 20 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 23, 521, 887, 17901725548950143, 2077593848748700609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_17, pr_23, pr_521, pr_887, pr_17901725548950143, pr_2077593848748700609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_74511568294243628863306502825698825239868474219 : Nat.Prime 74511568294243628863306502825698825239868474219 :=
  lucas_cert 74511568294243628863306502825698825239868474219 10 20 [2, 3, 3, 11, 43, 17089183, 558151817173877, 917521849296168969407]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_43, pr_17089183, pr_558151817173877, pr_917521849296168969407])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_181302408105749372353889984109467946688550681222933 : Nat.Prime 181302408105749372353889984109467946688550681222933 :=
  lucas_cert 181302408105749372353889984109467946688550681222933 2 21 [2, 2, 13763, 1707791, 13046808839, 147805791577364818393554500159]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13763, pr_1707791, pr_13046808839, pr_147805791577364818393554500159])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2245714052771430777876143006786838979329549117936841 : Nat.Prime 2245714052771430777876143006786838979329549117936841 :=
  lucas_cert 2245714052771430777876143006786838979329549117936841 29 22 [2, 2, 2, 3, 5, 13, 17, 23, 487, 42379, 178391203341999710617930111627892436073]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_13, pr_17, pr_23, pr_487, pr_42379, pr_178391203341999710617930111627892436073])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10152934853921964851817839110130205014558838148484249 : Nat.Prime 10152934853921964851817839110130205014558838148484249 :=
  lucas_cert 10152934853921964851817839110130205014558838148484249 3 22 [2, 2, 2, 7, 181302408105749372353889984109467946688550681222933]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_181302408105749372353889984109467946688550681222933])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16126529331635193025967729146068402642487205184936167 : Nat.Prime 16126529331635193025967729146068402642487205184936167 :=
  lucas_cert 16126529331635193025967729146068402642487205184936167 5 22 [2, 107, 882241, 85416131985738447831284455896433339635010009]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_107, pr_882241, pr_85416131985738447831284455896433339635010009])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4735299062751047834629348947476766642710028552319600543 : Nat.Prime 4735299062751047834629348947476766642710028552319600543 :=
  lucas_cert 4735299062751047834629348947476766642710028552319600543 7 23 [2, 3, 7, 17, 23, 23, 571, 21956212251441109811515336841212614874208533417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_17, pr_23, pr_23, pr_571, pr_21956212251441109811515336841212614874208533417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9833304614455302578430964280893955512223415028355534287 : Nat.Prime 9833304614455302578430964280893955512223415028355534287 :=
  lucas_cert 9833304614455302578430964280893955512223415028355534287 3 23 [2, 3, 11, 13, 131, 227, 8594291251055113, 44844066179458774413087608946707]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_13, pr_131, pr_227, pr_8594291251055113, pr_44844066179458774413087608946707])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29724614739876344125010817433703775877960388838436140673 : Nat.Prime 29724614739876344125010817433703775877960388838436140673 :=
  lucas_cert 29724614739876344125010817433703775877960388838436140673 23 24 [2, 2, 2, 2, 2, 2, 2, 3, 7, 19, 43, 4517, 5483, 16547, 15922067401, 2074330018022008957339796621]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_19, pr_43, pr_4517, pr_5483, pr_16547, pr_15922067401, pr_2074330018022008957339796621])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31055341681190444478126719755965134571151473925765532041 : Nat.Prime 31055341681190444478126719755965134571151473925765532041 :=
  lucas_cert 31055341681190444478126719755965134571151473925765532041 17 24 [2, 2, 2, 3, 5, 7, 11, 95801, 8550317731777, 4103099462305089818203365940179923]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_11, pr_95801, pr_8550317731777, pr_4103099462305089818203365940179923])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_82723179283707558079607521798312521771184766697594996913 : Nat.Prime 82723179283707558079607521798312521771184766697594996913 :=
  lucas_cert 82723179283707558079607521798312521771184766697594996913 10 24 [2, 2, 2, 2, 3, 61, 127, 1997, 2423, 118798688620191439, 386998514733253384718422903]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_61, pr_127, pr_1997, pr_2423, pr_118798688620191439, pr_386998514733253384718422903])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_454092623636373020899344182840903576466719888367133509269 : Nat.Prime 454092623636373020899344182840903576466719888367133509269 :=
  lucas_cert 454092623636373020899344182840903576466719888367133509269 2 24 [2, 2, 26619031913, 4264736459241843474205839940615946100153727709]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_26619031913, pr_4264736459241843474205839940615946100153727709])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2139731020464054092520609592459940706818275139793055476751 : Nat.Prime 2139731020464054092520609592459940706818275139793055476751 :=
  lucas_cert 2139731020464054092520609592459940706818275139793055476751 3 24 [2, 3, 5, 5, 5, 281, 10152934853921964851817839110130205014558838148484249]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_5, pr_281, pr_10152934853921964851817839110130205014558838148484249])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_339212878596211796110770323541353281494127285320354524672773903 : Nat.Prime 339212878596211796110770323541353281494127285320354524672773903 :=
  lucas_cert 339212878596211796110770323541353281494127285320354524672773903 3 26 [2, 3, 17, 127, 947, 2131, 150316266390949, 86323498072411892609099264946874934191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_127, pr_947, pr_2131, pr_150316266390949, pr_86323498072411892609099264946874934191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3868132159624916546905272573063237265865977199403213448652782202624081 : Nat.Prime 3868132159624916546905272573063237265865977199403213448652782202624081 :=
  lucas_cert 3868132159624916546905272573063237265865977199403213448652782202624081 3 29 [2, 2, 2, 2, 5, 79, 79, 1429, 412401493767209041, 3957266597384318051, 3322074492114439339302799]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_79, pr_79, pr_1429, pr_412401493767209041, pr_3957266597384318051, pr_3322074492114439339302799])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_249018815918315199700031851161772880156221637084521986234342836024160025575777017 : Nat.Prime 249018815918315199700031851161772880156221637084521986234342836024160025575777017 :=
  lucas_cert 249018815918315199700031851161772880156221637084521986234342836024160025575777017 3 34 [2, 2, 2, 13, 29, 6272017, 28990062557387, 454092623636373020899344182840903576466719888367133509269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_29, pr_6272017, pr_28990062557387, pr_454092623636373020899344182840903576466719888367133509269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1549947124742313956602636352657736025245229660818980496353711669466396289933045071001 : Nat.Prime 1549947124742313956602636352657736025245229660818980496353711669466396289933045071001 :=
  lucas_cert 1549947124742313956602636352657736025245229660818980496353711669466396289933045071001 19 35 [2, 2, 2, 3, 5, 5, 5, 7, 79, 57933475874647227555630907, 16126529331635193025967729146068402642487205184936167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_7, pr_79, pr_57933475874647227555630907, pr_16126529331635193025967729146068402642487205184936167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15604620003748987137563684369946433749429548952479111489128424163566077973414124705335003435083 : Nat.Prime 15604620003748987137563684369946433749429548952479111489128424163566077973414124705335003435083 :=
  lucas_cert 15604620003748987137563684369946433749429548952479111489128424163566077973414124705335003435083 3 40 [2, 3, 13, 19, 29, 2356307, 13724839, 1677882477877, 347092633439915995883, 19277953508827812039041992518373490404814983]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_19, pr_29, pr_2356307, pr_13724839, pr_1677882477877, pr_347092633439915995883, pr_19277953508827812039041992518373490404814983])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  · exact key [3, 3, 7, 11, 31, 151, 251, 331, 601, 751, 1801, 2251, 4051, 100801, 10567201, 229668251, 269089806001, 1133836730401, 4710883168879506001, 5519485418336288303251, 19963778429046466946251, 35758633131596900685051378954141001, 2139731020464054092520609592459940706818275139793055476751]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_11, pr_31, pr_151, pr_251, pr_331, pr_601, pr_751, pr_1801, pr_2251, pr_4051, pr_100801, pr_10567201, pr_229668251, pr_269089806001, pr_1133836730401, pr_4710883168879506001, pr_5519485418336288303251, pr_19963778429046466946251, pr_35758633131596900685051378954141001, pr_2139731020464054092520609592459940706818275139793055476751])
      (by decide +kernel)
  · exact key [3, 59, 233, 1103, 2089, 2731, 5279, 8191, 3033169, 13454377, 148055441, 359661017, 249018815918315199700031851161772880156221637084521986234342836024160025575777017, 15604620003748987137563684369946433749429548952479111489128424163566077973414124705335003435083]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_59, pr_233, pr_1103, pr_2089, pr_2731, pr_5279, pr_8191, pr_3033169, pr_13454377, pr_148055441, pr_359661017, pr_249018815918315199700031851161772880156221637084521986234342836024160025575777017, pr_15604620003748987137563684369946433749429548952479111489128424163566077973414124705335003435083])
      (by decide +kernel)
  · exact key [3, 3, 7, 2287, 3049, 15241, 349759, 38257184231365987, 56713727820156410577229101238628035243, 170141183460469231731687303715884105727, 82723179283707558079607521798312521771184766697594996913, 339212878596211796110770323541353281494127285320354524672773903]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_2287, pr_3049, pr_15241, pr_349759, pr_38257184231365987, pr_56713727820156410577229101238628035243, pr_170141183460469231731687303715884105727, pr_82723179283707558079607521798312521771184766697594996913, pr_339212878596211796110770323541353281494127285320354524672773903])
      (by decide +kernel)
  · exact key [3, 11, 11, 23, 31, 43, 71, 89, 127, 281, 617, 683, 881, 2971, 3191, 55441, 78233, 86171, 122921, 201961, 48912491, 219980531, 35532364099, 1971764055031, 581283643249112959, 4362989211422861340320935785851, 1276130308645500829341614664372811, 31055341681190444478126719755965134571151473925765532041]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_11, pr_23, pr_31, pr_43, pr_71, pr_89, pr_127, pr_281, pr_617, pr_683, pr_881, pr_2971, pr_3191, pr_55441, pr_78233, pr_86171, pr_122921, pr_201961, pr_48912491, pr_219980531, pr_35532364099, pr_1971764055031, pr_581283643249112959, pr_4362989211422861340320935785851, pr_1276130308645500829341614664372811, pr_31055341681190444478126719755965134571151473925765532041])
      (by decide +kernel)
  · exact key [3, 3, 3, 7, 19, 73, 431, 1033, 9719, 2099863, 11492353, 1591582393, 2932031007403, 15686603697451, 22763003975641, 6834040335349578249140287, 11053036065049294753459639, 109053678968940302364939183451, 3548950581098263559084652467359, 74511568294243628863306502825698825239868474219]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_3, pr_7, pr_19, pr_73, pr_431, pr_1033, pr_9719, pr_2099863, pr_11492353, pr_1591582393, pr_2932031007403, pr_15686603697451, pr_22763003975641, pr_6834040335349578249140287, pr_11053036065049294753459639, pr_109053678968940302364939183451, pr_3548950581098263559084652467359, pr_74511568294243628863306502825698825239868474219])
      (by decide +kernel)
  · exact key [3, 47, 2347, 37537, 43691, 131071, 178481, 1578859, 2796203, 194902553, 291438334156037699, 29111948248642861801, 25806248225716242845491832244899635927231330561, 2245714052771430777876143006786838979329549117936841, 4735299062751047834629348947476766642710028552319600543]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_47, pr_2347, pr_37537, pr_43691, pr_131071, pr_178481, pr_1578859, pr_2796203, pr_194902553, pr_291438334156037699, pr_29111948248642861801, pr_25806248225716242845491832244899635927231330561, pr_2245714052771430777876143006786838979329549117936841, pr_4735299062751047834629348947476766642710028552319600543])
      (by decide +kernel)
  · exact key [3, 3, 7, 263, 787, 1049, 4744297, 36093121, 51118297, 58352641, 182331128681207781784391813611, 7237497065445543055003057643920459, 10350794431055162386718619237468234569, 433685074806886298028919267117655888254843, 9833304614455302578430964280893955512223415028355534287]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_263, pr_787, pr_1049, pr_4744297, pr_36093121, pr_51118297, pr_58352641, pr_182331128681207781784391813611, pr_7237497065445543055003057643920459, pr_10350794431055162386718619237468234569, pr_433685074806886298028919267117655888254843, pr_9833304614455302578430964280893955512223415028355534287])
      (by decide +kernel)
  · exact key [3, 11, 31, 2687, 5531, 12641, 1415681, 202029703, 5435488351, 16203007441, 1113491139767, 201487636602438195784363, 3868132159624916546905272573063237265865977199403213448652782202624081, 1549947124742313956602636352657736025245229660818980496353711669466396289933045071001]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_11, pr_31, pr_2687, pr_5531, pr_12641, pr_1415681, pr_202029703, pr_5435488351, pr_16203007441, pr_1113491139767, pr_201487636602438195784363, pr_3868132159624916546905272573063237265865977199403213448652782202624081, pr_1549947124742313956602636352657736025245229660818980496353711669466396289933045071001])
      (by decide +kernel)
  · exact key [3, 3, 7, 7, 43, 127, 337, 571, 4523, 5419, 32377, 63841, 73417, 83791, 174763, 524287, 1212847, 160465489, 11355690325205671380495907537, 106788290443848295284382097033, 109801296198740392094858844294643, 163537220852725398851434325720959, 29724614739876344125010817433703775877960388838436140673]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3, pr_7, pr_7, pr_43, pr_127, pr_337, pr_571, pr_4523, pr_5419, pr_32377, pr_63841, pr_73417, pr_83791, pr_174763, pr_524287, pr_1212847, pr_160465489, pr_11355690325205671380495907537, pr_106788290443848295284382097033, pr_109801296198740392094858844294643, pr_163537220852725398851434325720959, pr_29724614739876344125010817433703775877960388838436140673])
      (by decide +kernel)

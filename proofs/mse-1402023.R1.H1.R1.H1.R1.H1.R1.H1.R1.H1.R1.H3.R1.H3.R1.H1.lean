import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1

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

theorem pr_193 : Nat.Prime 193 := by norm_num

theorem pr_199 : Nat.Prime 199 := by norm_num

theorem pr_223 : Nat.Prime 223 := by norm_num

theorem pr_227 : Nat.Prime 227 := by norm_num

theorem pr_229 : Nat.Prime 229 := by norm_num

theorem pr_233 : Nat.Prime 233 := by norm_num

theorem pr_239 : Nat.Prime 239 := by norm_num

theorem pr_251 : Nat.Prime 251 := by norm_num

theorem pr_257 : Nat.Prime 257 := by norm_num

theorem pr_263 : Nat.Prime 263 := by norm_num

theorem pr_281 : Nat.Prime 281 := by norm_num

theorem pr_283 : Nat.Prime 283 := by norm_num

theorem pr_307 : Nat.Prime 307 := by norm_num

theorem pr_311 : Nat.Prime 311 := by norm_num

theorem pr_317 : Nat.Prime 317 := by norm_num

theorem pr_331 : Nat.Prime 331 := by norm_num

theorem pr_337 : Nat.Prime 337 := by norm_num

theorem pr_347 : Nat.Prime 347 := by norm_num

theorem pr_353 : Nat.Prime 353 := by norm_num

theorem pr_379 : Nat.Prime 379 := by norm_num

theorem pr_383 : Nat.Prime 383 := by norm_num

theorem pr_389 : Nat.Prime 389 := by norm_num

theorem pr_397 : Nat.Prime 397 := by norm_num

theorem pr_421 : Nat.Prime 421 := by norm_num

theorem pr_431 : Nat.Prime 431 := by norm_num

theorem pr_439 : Nat.Prime 439 := by norm_num

theorem pr_457 : Nat.Prime 457 := by norm_num

theorem pr_499 : Nat.Prime 499 := by norm_num

theorem pr_503 : Nat.Prime 503 := by norm_num

theorem pr_509 : Nat.Prime 509 := by norm_num

theorem pr_563 : Nat.Prime 563 := by norm_num

theorem pr_569 : Nat.Prime 569 := by norm_num

theorem pr_599 : Nat.Prime 599 := by norm_num

theorem pr_601 : Nat.Prime 601 := by norm_num

theorem pr_613 : Nat.Prime 613 := by norm_num

theorem pr_617 : Nat.Prime 617 := by norm_num

theorem pr_643 : Nat.Prime 643 := by norm_num

theorem pr_653 : Nat.Prime 653 := by norm_num

theorem pr_659 : Nat.Prime 659 := by norm_num

theorem pr_683 : Nat.Prime 683 := by norm_num

theorem pr_751 : Nat.Prime 751 := by norm_num

theorem pr_787 : Nat.Prime 787 := by norm_num

theorem pr_797 : Nat.Prime 797 := by norm_num

theorem pr_809 : Nat.Prime 809 := by norm_num

theorem pr_811 : Nat.Prime 811 := by norm_num

theorem pr_821 : Nat.Prime 821 := by norm_num

theorem pr_877 : Nat.Prime 877 := by norm_num

theorem pr_971 : Nat.Prime 971 := by norm_num

theorem pr_991 : Nat.Prime 991 := by norm_num

theorem pr_1039 : Nat.Prime 1039 := by norm_num

theorem pr_1049 : Nat.Prime 1049 := by norm_num

theorem pr_1097 : Nat.Prime 1097 := by norm_num

theorem pr_1103 : Nat.Prime 1103 := by norm_num

theorem pr_1123 : Nat.Prime 1123 := by norm_num

theorem pr_1163 : Nat.Prime 1163 := by norm_num

theorem pr_1193 : Nat.Prime 1193 := by norm_num

theorem pr_1217 : Nat.Prime 1217 := by norm_num

theorem pr_1223 : Nat.Prime 1223 := by norm_num

theorem pr_1289 : Nat.Prime 1289 := by norm_num

theorem pr_1297 : Nat.Prime 1297 := by norm_num

theorem pr_1321 : Nat.Prime 1321 := by norm_num

theorem pr_1523 : Nat.Prime 1523 := by norm_num

theorem pr_1553 : Nat.Prime 1553 := by norm_num

theorem pr_1571 : Nat.Prime 1571 := by norm_num

theorem pr_1609 : Nat.Prime 1609 := by norm_num

theorem pr_1619 : Nat.Prime 1619 := by norm_num

theorem pr_1627 : Nat.Prime 1627 := by norm_num

theorem pr_1753 : Nat.Prime 1753 := by norm_num

theorem pr_1777 : Nat.Prime 1777 := by norm_num

theorem pr_1787 : Nat.Prime 1787 := by norm_num

theorem pr_1801 : Nat.Prime 1801 := by norm_num

theorem pr_1913 : Nat.Prime 1913 := by norm_num

theorem pr_1973 : Nat.Prime 1973 := by norm_num

theorem pr_2063 : Nat.Prime 2063 := by norm_num

theorem pr_2089 : Nat.Prime 2089 := by norm_num

theorem pr_2113 : Nat.Prime 2113 := by norm_num

theorem pr_2179 : Nat.Prime 2179 := by norm_num

theorem pr_2351 : Nat.Prime 2351 := by norm_num

theorem pr_2551 : Nat.Prime 2551 := by norm_num

theorem pr_2647 : Nat.Prime 2647 := by norm_num

theorem pr_2657 : Nat.Prime 2657 := by norm_num

theorem pr_2677 : Nat.Prime 2677 := by norm_num

theorem pr_2687 : Nat.Prime 2687 := by norm_num

theorem pr_2711 : Nat.Prime 2711 := by norm_num

theorem pr_2713 : Nat.Prime 2713 := by norm_num

theorem pr_2731 : Nat.Prime 2731 := by norm_num

theorem pr_2833 : Nat.Prime 2833 := by norm_num

theorem pr_2857 : Nat.Prime 2857 := by norm_num

theorem pr_2887 : Nat.Prime 2887 := by norm_num

theorem pr_2897 : Nat.Prime 2897 := by norm_num

theorem pr_2957 : Nat.Prime 2957 := by norm_num

theorem pr_3301 : Nat.Prime 3301 := by norm_num

theorem pr_3391 : Nat.Prime 3391 := by norm_num

theorem pr_3557 : Nat.Prime 3557 := by norm_num

theorem pr_3581 : Nat.Prime 3581 := by norm_num

theorem pr_4049 : Nat.Prime 4049 := by norm_num

theorem pr_4051 : Nat.Prime 4051 := by norm_num

theorem pr_4273 : Nat.Prime 4273 := by norm_num

theorem pr_4513 : Nat.Prime 4513 := by norm_num

theorem pr_4567 : Nat.Prime 4567 := by norm_num

theorem pr_4657 : Nat.Prime 4657 := by norm_num

theorem pr_5077 : Nat.Prime 5077 := by norm_num

theorem pr_5419 : Nat.Prime 5419 := by norm_num

theorem pr_5569 : Nat.Prime 5569 := by norm_num

theorem pr_5653 : Nat.Prime 5653 := by norm_num

theorem pr_5693 : Nat.Prime 5693 := by norm_num

theorem pr_5861 : Nat.Prime 5861 := by norm_num

theorem pr_6361 : Nat.Prime 6361 := by norm_num

theorem pr_6451 : Nat.Prime 6451 := by norm_num

theorem pr_7027 : Nat.Prime 7027 := by norm_num

theorem pr_7103 : Nat.Prime 7103 := by norm_num

theorem pr_7109 : Nat.Prime 7109 := by norm_num

theorem pr_7349 : Nat.Prime 7349 := by norm_num

theorem pr_7451 : Nat.Prime 7451 := by norm_num

theorem pr_7673 : Nat.Prime 7673 := by norm_num

theorem pr_8101 : Nat.Prime 8101 := by norm_num

theorem pr_8191 : Nat.Prime 8191 := by norm_num

theorem pr_8501 : Nat.Prime 8501 := by norm_num

theorem pr_8539 : Nat.Prime 8539 := by norm_num

theorem pr_8707 : Nat.Prime 8707 := by norm_num

theorem pr_8779 : Nat.Prime 8779 := by norm_num

theorem pr_8963 : Nat.Prime 8963 := by norm_num

theorem pr_9719 : Nat.Prime 9719 := by norm_num

theorem pr_9871 : Nat.Prime 9871 := by norm_num

theorem pr_11177 : Nat.Prime 11177 :=
  lucas_cert 11177 3 2 [2, 2, 2, 11, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11447 : Nat.Prime 11447 :=
  lucas_cert 11447 5 2 [2, 59, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_59, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12329 : Nat.Prime 12329 :=
  lucas_cert 12329 3 2 [2, 2, 2, 23, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12377 : Nat.Prime 12377 :=
  lucas_cert 12377 6 2 [2, 2, 2, 7, 13, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_13, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12959 : Nat.Prime 12959 :=
  lucas_cert 12959 7 2 [2, 11, 19, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_19, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12973 : Nat.Prime 12973 :=
  lucas_cert 12973 14 2 [2, 2, 3, 23, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_23, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13049 : Nat.Prime 13049 :=
  lucas_cert 13049 3 2 [2, 2, 2, 7, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13367 : Nat.Prime 13367 :=
  lucas_cert 13367 5 2 [2, 41, 163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14051 : Nat.Prime 14051 :=
  lucas_cert 14051 2 2 [2, 5, 5, 281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14207 : Nat.Prime 14207 :=
  lucas_cert 14207 5 2 [2, 7103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_7103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14713 : Nat.Prime 14713 :=
  lucas_cert 14713 5 2 [2, 2, 2, 3, 613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15271 : Nat.Prime 15271 :=
  lucas_cert 15271 11 2 [2, 3, 5, 509]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_509])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15619 : Nat.Prime 15619 :=
  lucas_cert 15619 7 2 [2, 3, 19, 137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17093 : Nat.Prime 17093 :=
  lucas_cert 17093 2 2 [2, 2, 4273]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_4273])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20897 : Nat.Prime 20897 :=
  lucas_cert 20897 3 2 [2, 2, 2, 2, 2, 653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21487 : Nat.Prime 21487 :=
  lucas_cert 21487 3 2 [2, 3, 3581]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3581])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22247 : Nat.Prime 22247 :=
  lucas_cert 22247 5 2 [2, 7, 7, 227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23279 : Nat.Prime 23279 :=
  lucas_cert 23279 7 2 [2, 103, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_103, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26099 : Nat.Prime 26099 :=
  lucas_cert 26099 2 2 [2, 13049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_13049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27067 : Nat.Prime 27067 :=
  lucas_cert 27067 2 2 [2, 3, 13, 347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28109 : Nat.Prime 28109 :=
  lucas_cert 28109 2 2 [2, 2, 7027]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7027])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28571 : Nat.Prime 28571 :=
  lucas_cert 28571 2 2 [2, 5, 2857]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_2857])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31817 : Nat.Prime 31817 :=
  lucas_cert 31817 3 2 [2, 2, 2, 41, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_41, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31981 : Nat.Prime 31981 :=
  lucas_cert 31981 6 2 [2, 2, 3, 5, 13, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_13, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37171 : Nat.Prime 37171 :=
  lucas_cert 37171 3 2 [2, 3, 3, 5, 7, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44029 : Nat.Prime 44029 :=
  lucas_cert 44029 6 2 [2, 2, 3, 3, 1223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_1223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48817 : Nat.Prime 48817 :=
  lucas_cert 48817 5 2 [2, 2, 2, 2, 3, 3, 3, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51893 : Nat.Prime 51893 :=
  lucas_cert 51893 2 2 [2, 2, 12973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_12973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_59497 : Nat.Prime 59497 :=
  lucas_cert 59497 15 2 [2, 2, 2, 3, 37, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_37, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_60889 : Nat.Prime 60889 :=
  lucas_cert 60889 21 2 [2, 2, 2, 3, 43, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_43, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65993 : Nat.Prime 65993 :=
  lucas_cert 65993 3 3 [2, 2, 2, 73, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_73, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_69431 : Nat.Prime 69431 :=
  lucas_cert 69431 13 3 [2, 5, 53, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_53, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71429 : Nat.Prime 71429 :=
  lucas_cert 71429 2 3 [2, 2, 7, 2551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_2551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79241 : Nat.Prime 79241 :=
  lucas_cert 79241 3 3 [2, 2, 2, 5, 7, 283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_7, pr_283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_92737 : Nat.Prime 92737 :=
  lucas_cert 92737 5 3 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_116131 : Nat.Prime 116131 :=
  lucas_cert 116131 2 3 [2, 3, 5, 7, 7, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_7, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_121369 : Nat.Prime 121369 :=
  lucas_cert 121369 7 3 [2, 2, 2, 3, 13, 389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_13, pr_389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_131071 : Nat.Prime 131071 :=
  lucas_cert 131071 3 3 [2, 3, 5, 17, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_155377 : Nat.Prime 155377 :=
  lucas_cert 155377 5 3 [2, 2, 2, 2, 3, 3, 13, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_13, pr_83])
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

theorem pr_179951 : Nat.Prime 179951 :=
  lucas_cert 179951 7 3 [2, 5, 5, 59, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_59, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_195241 : Nat.Prime 195241 :=
  lucas_cert 195241 11 3 [2, 2, 2, 3, 5, 1627]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_1627])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_195677 : Nat.Prime 195677 :=
  lucas_cert 195677 2 3 [2, 2, 13, 53, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_53, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_227489 : Nat.Prime 227489 :=
  lucas_cert 227489 3 3 [2, 2, 2, 2, 2, 7109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_228479 : Nat.Prime 228479 :=
  lucas_cert 228479 11 3 [2, 71, 1609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_71, pr_1609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_268501 : Nat.Prime 268501 :=
  lucas_cert 268501 6 3 [2, 2, 3, 5, 5, 5, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_5, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_278557 : Nat.Prime 278557 :=
  lucas_cert 278557 2 3 [2, 2, 3, 139, 167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_139, pr_167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_284561 : Nat.Prime 284561 :=
  lucas_cert 284561 3 3 [2, 2, 2, 2, 5, 3557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_3557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_344263 : Nat.Prime 344263 :=
  lucas_cert 344263 6 3 [2, 3, 181, 317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_181, pr_317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_370451 : Nat.Prime 370451 :=
  lucas_cert 370451 7 3 [2, 5, 5, 31, 239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_31, pr_239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_397073 : Nat.Prime 397073 :=
  lucas_cert 397073 3 3 [2, 2, 2, 2, 13, 23, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_13, pr_23, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_426211 : Nat.Prime 426211 :=
  lucas_cert 426211 3 3 [2, 3, 5, 14207]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_14207])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_483869 : Nat.Prime 483869 :=
  lucas_cert 483869 2 3 [2, 2, 7, 11, 1571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_11, pr_1571])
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

theorem pr_623531 : Nat.Prime 623531 :=
  lucas_cert 623531 2 3 [2, 5, 23, 2711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_23, pr_2711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_649657 : Nat.Prime 649657 :=
  lucas_cert 649657 5 3 [2, 2, 2, 3, 3, 7, 1289]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_1289])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_650833 : Nat.Prime 650833 :=
  lucas_cert 650833 5 3 [2, 2, 2, 2, 3, 7, 13, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_13, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_699053 : Nat.Prime 699053 :=
  lucas_cert 699053 2 3 [2, 2, 174763]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_174763])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_797021 : Nat.Prime 797021 :=
  lucas_cert 797021 2 3 [2, 2, 5, 7, 5693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_5693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_799573 : Nat.Prime 799573 :=
  lucas_cert 799573 5 3 [2, 2, 3, 23, 2897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_23, pr_2897])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_838631 : Nat.Prime 838631 :=
  lucas_cert 838631 31 3 [2, 5, 13, 6451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_6451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1058389 : Nat.Prime 1058389 :=
  lucas_cert 1058389 2 3 [2, 2, 3, 89, 991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_89, pr_991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1238789 : Nat.Prime 1238789 :=
  lucas_cert 1238789 2 3 [2, 2, 61, 5077]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_61, pr_5077])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1247063 : Nat.Prime 1247063 :=
  lucas_cert 1247063 5 3 [2, 623531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_623531])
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

theorem pr_4285651 : Nat.Prime 4285651 :=
  lucas_cert 4285651 2 3 [2, 3, 5, 5, 28571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_28571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4506937 : Nat.Prime 4506937 :=
  lucas_cert 4506937 11 3 [2, 2, 2, 3, 7, 139, 193]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_139, pr_193])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4744297 : Nat.Prime 4744297 :=
  lucas_cert 4744297 5 3 [2, 2, 2, 3, 3, 131, 503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_131, pr_503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5409427 : Nat.Prime 5409427 :=
  lucas_cert 5409427 3 3 [2, 3, 11, 11, 7451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_11, pr_7451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6994333 : Nat.Prime 6994333 :=
  lucas_cert 6994333 6 3 [2, 2, 3, 3, 37, 59, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_37, pr_59, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7327657 : Nat.Prime 7327657 :=
  lucas_cert 7327657 19 3 [2, 2, 2, 3, 3, 7, 7, 31, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_7, pr_31, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8060489 : Nat.Prime 8060489 :=
  lucas_cert 8060489 3 3 [2, 2, 2, 23, 71, 617]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_71, pr_617])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8583937 : Nat.Prime 8583937 :=
  lucas_cert 8583937 7 3 [2, 2, 2, 2, 2, 2, 2, 2, 3, 11177]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_11177])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9376643 : Nat.Prime 9376643 :=
  lucas_cert 9376643 2 3 [2, 11, 426211]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_426211])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13264529 : Nat.Prime 13264529 :=
  lucas_cert 13264529 3 3 [2, 2, 2, 2, 31, 47, 569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_31, pr_47, pr_569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18142297 : Nat.Prime 18142297 :=
  lucas_cert 18142297 5 4 [2, 2, 2, 3, 229, 3301]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_229, pr_3301])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19628971 : Nat.Prime 19628971 :=
  lucas_cert 19628971 2 4 [2, 3, 5, 73, 8963]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_73, pr_8963])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20394401 : Nat.Prime 20394401 :=
  lucas_cert 20394401 3 4 [2, 2, 2, 2, 2, 5, 5, 13, 37, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_13, pr_37, pr_53])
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

theorem pr_27977333 : Nat.Prime 27977333 :=
  lucas_cert 27977333 2 4 [2, 2, 6994333]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_6994333])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32456563 : Nat.Prime 32456563 :=
  lucas_cert 32456563 3 4 [2, 3, 5409427]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5409427])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33268033 : Nat.Prime 33268033 :=
  lucas_cert 33268033 5 4 [2, 2, 2, 2, 2, 2, 3, 3, 7, 37, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_37, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34270993 : Nat.Prime 34270993 :=
  lucas_cert 34270993 5 4 [2, 2, 2, 2, 3, 3, 3, 7, 7, 1619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_7, pr_1619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38369587 : Nat.Prime 38369587 :=
  lucas_cert 38369587 3 4 [2, 3, 149, 167, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_149, pr_167, pr_257])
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

theorem pr_56409643 : Nat.Prime 56409643 :=
  lucas_cert 56409643 3 4 [2, 3, 3, 3, 71, 14713]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_71, pr_14713])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_60193061 : Nat.Prime 60193061 :=
  lucas_cert 60193061 2 4 [2, 2, 5, 659, 4567]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_659, pr_4567])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_64875199 : Nat.Prime 64875199 :=
  lucas_cert 64875199 3 4 [2, 3, 877, 12329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_877, pr_12329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67254877 : Nat.Prime 67254877 :=
  lucas_cert 67254877 2 4 [2, 2, 3, 3, 13, 131, 1097]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_13, pr_131, pr_1097])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_88736771 : Nat.Prime 88736771 :=
  lucas_cert 88736771 2 4 [2, 5, 17, 521981]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_521981])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_104124649 : Nat.Prime 104124649 :=
  lucas_cert 104124649 7 4 [2, 2, 2, 3, 53, 109, 751]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_53, pr_109, pr_751])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_104827273 : Nat.Prime 104827273 :=
  lucas_cert 104827273 5 4 [2, 2, 2, 3, 11, 397073]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_397073])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_105465631 : Nat.Prime 105465631 :=
  lucas_cert 105465631 3 4 [2, 3, 5, 263, 13367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_263, pr_13367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_105856693 : Nat.Prime 105856693 :=
  lucas_cert 105856693 2 4 [2, 2, 3, 31, 284561]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_31, pr_284561])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_122440127 : Nat.Prime 122440127 :=
  lucas_cert 122440127 5 4 [2, 73, 838631]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_73, pr_838631])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_164511353 : Nat.Prime 164511353 :=
  lucas_cert 164511353 3 4 [2, 2, 2, 41, 59, 8501]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_41, pr_59, pr_8501])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_168513931 : Nat.Prime 168513931 :=
  lucas_cert 168513931 2 4 [2, 3, 3, 5, 13, 73, 1973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_13, pr_73, pr_1973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_174775259 : Nat.Prime 174775259 :=
  lucas_cert 174775259 2 4 [2, 7, 7, 83, 21487]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_83, pr_21487])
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

theorem pr_212885833 : Nat.Prime 212885833 :=
  lucas_cert 212885833 11 4 [2, 2, 2, 3, 17, 71, 7349]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_17, pr_71, pr_7349])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_224968241 : Nat.Prime 224968241 :=
  lucas_cert 224968241 6 4 [2, 2, 2, 2, 5, 7, 31, 12959]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_7, pr_31, pr_12959])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_251906329 : Nat.Prime 251906329 :=
  lucas_cert 251906329 7 4 [2, 2, 2, 3, 3, 3, 83, 14051]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_83, pr_14051])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_295985357 : Nat.Prime 295985357 :=
  lucas_cert 295985357 2 4 [2, 2, 379, 195241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_379, pr_195241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_307055417 : Nat.Prime 307055417 :=
  lucas_cert 307055417 3 4 [2, 2, 2, 38381927]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_38381927])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_408485041 : Nat.Prime 408485041 :=
  lucas_cert 408485041 14 4 [2, 2, 2, 2, 3, 5, 643, 2647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_643, pr_2647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_419917657 : Nat.Prime 419917657 :=
  lucas_cert 419917657 7 4 [2, 2, 2, 3, 61, 97, 2957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_61, pr_97, pr_2957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_557272741 : Nat.Prime 557272741 :=
  lucas_cert 557272741 6 4 [2, 2, 3, 5, 31, 53, 5653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_31, pr_53, pr_5653])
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

theorem pr_745988807 : Nat.Prime 745988807 :=
  lucas_cert 745988807 5 4 [2, 107, 109, 31981]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_107, pr_109, pr_31981])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1252312169 : Nat.Prime 1252312169 :=
  lucas_cert 1252312169 3 4 [2, 2, 2, 5569, 28109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5569, pr_28109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1824726041 : Nat.Prime 1824726041 :=
  lucas_cert 1824726041 3 4 [2, 2, 2, 5, 37, 59, 20897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_37, pr_59, pr_20897])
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

theorem pr_2550183799 : Nat.Prime 2550183799 :=
  lucas_cert 2550183799 11 4 [2, 3, 83, 83, 103, 599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_83, pr_83, pr_103, pr_599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2931542417 : Nat.Prime 2931542417 :=
  lucas_cert 2931542417 3 4 [2, 2, 2, 2, 11, 1913, 8707]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_1913, pr_8707])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3145954663 : Nat.Prime 3145954663 :=
  lucas_cert 3145954663 3 4 [2, 3, 3, 174775259]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_174775259])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6113571371 : Nat.Prime 6113571371 :=
  lucas_cert 6113571371 2 5 [2, 5, 179, 3415403]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_179, pr_3415403])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7175817973 : Nat.Prime 7175817973 :=
  lucas_cert 7175817973 2 5 [2, 2, 3, 3, 3, 193, 344263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_193, pr_344263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8831418697 : Nat.Prime 8831418697 :=
  lucas_cert 8831418697 15 5 [2, 2, 2, 3, 3, 41, 2991673]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_41, pr_2991673])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13455809771 : Nat.Prime 13455809771 :=
  lucas_cert 13455809771 6 5 [2, 5, 13, 83, 1247063]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_83, pr_1247063])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27050332021 : Nat.Prime 27050332021 :=
  lucas_cert 27050332021 2 5 [2, 2, 3, 5, 1217, 370451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_1217, pr_370451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_77158673929 : Nat.Prime 77158673929 :=
  lucas_cert 77158673929 11 5 [2, 2, 2, 3, 3, 3, 7, 73, 699053]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_73, pr_699053])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_92671100507 : Nat.Prime 92671100507 :=
  lucas_cert 92671100507 2 5 [2, 37, 1252312169]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_37, pr_1252312169])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_165768537521 : Nat.Prime 165768537521 :=
  lucas_cert 165768537521 3 5 [2, 2, 2, 2, 5, 47, 2887, 15271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_47, pr_2887, pr_15271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_415141630193 : Nat.Prime 415141630193 :=
  lucas_cert 415141630193 3 5 [2, 2, 2, 2, 103, 251906329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_103, pr_251906329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_761838257287 : Nat.Prime 761838257287 :=
  lucas_cert 761838257287 3 5 [2, 3, 3, 29, 67, 2551, 8539]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_29, pr_67, pr_2551, pr_8539])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1113491139767 : Nat.Prime 1113491139767 :=
  lucas_cert 1113491139767 5 6 [2, 79, 821, 8583937]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_79, pr_821, pr_8583937])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1465691771279 : Nat.Prime 1465691771279 :=
  lucas_cert 1465691771279 7 6 [2, 7, 23, 43, 105856693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_23, pr_43, pr_105856693])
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

theorem pr_3203431780337 : Nat.Prime 3203431780337 :=
  lucas_cert 3203431780337 3 6 [2, 2, 2, 2, 59, 421, 8060489]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_59, pr_421, pr_8060489])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5112697847507 : Nat.Prime 5112697847507 :=
  lucas_cert 5112697847507 2 6 [2, 43, 1787, 33268033]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_43, pr_1787, pr_33268033])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5625767248687 : Nat.Prime 5625767248687 :=
  lucas_cert 5625767248687 3 6 [2, 3, 3, 13, 37, 53, 139, 193, 457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_37, pr_53, pr_139, pr_193, pr_457])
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

theorem pr_7432339208719 : Nat.Prime 7432339208719 :=
  lucas_cert 7432339208719 3 6 [2, 3, 101, 44029, 278557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_101, pr_44029, pr_278557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9361973132609 : Nat.Prime 9361973132609 :=
  lucas_cert 9361973132609 3 6 [2, 2, 2, 2, 2, 2, 19, 73, 105465631]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_19, pr_73, pr_105465631])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11248342573613 : Nat.Prime 11248342573613 :=
  lucas_cert 11248342573613 2 6 [2, 2, 2812085643403]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2812085643403])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11791342130483 : Nat.Prime 11791342130483 :=
  lucas_cert 11791342130483 2 6 [2, 5895671065241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_5895671065241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13952598148481 : Nat.Prime 13952598148481 :=
  lucas_cert 13952598148481 3 6 [2, 2, 2, 2, 2, 2, 2, 5, 71, 307055417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_71, pr_307055417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19616871237013 : Nat.Prime 19616871237013 :=
  lucas_cert 19616871237013 2 6 [2, 2, 3, 3, 3, 7, 1217, 21321481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_1217, pr_21321481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28059810762433 : Nat.Prime 28059810762433 :=
  lucas_cert 28059810762433 5 6 [2, 2, 2, 2, 2, 2, 3, 41, 53, 67254877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_41, pr_53, pr_67254877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37888318897441 : Nat.Prime 37888318897441 :=
  lucas_cert 37888318897441 14 6 [2, 2, 2, 2, 2, 3, 5, 11, 7175817973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_11, pr_7175817973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41024572597643 : Nat.Prime 41024572597643 :=
  lucas_cert 41024572597643 2 6 [2, 195677, 104827273]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_195677, pr_104827273])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_105086316320387 : Nat.Prime 105086316320387 :=
  lucas_cert 105086316320387 2 6 [2, 107, 27067, 18142297]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_107, pr_27067, pr_18142297])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_114282372716711 : Nat.Prime 114282372716711 :=
  lucas_cert 114282372716711 11 6 [2, 5, 11, 23, 29, 41, 167, 227489]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_23, pr_29, pr_41, pr_167, pr_227489])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1066818132868207 : Nat.Prime 1066818132868207 :=
  lucas_cert 1066818132868207 5 7 [2, 3, 71, 113, 181, 122440127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_71, pr_113, pr_181, pr_122440127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8701762963394723 : Nat.Prime 8701762963394723 :=
  lucas_cert 8701762963394723 2 7 [2, 13, 797021, 419917657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_797021, pr_419917657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19254501516307153 : Nat.Prime 19254501516307153 :=
  lucas_cert 19254501516307153 5 7 [2, 2, 2, 2, 3, 107, 22247, 168513931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_107, pr_22247, pr_168513931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32127963626435681 : Nat.Prime 32127963626435681 :=
  lucas_cert 32127963626435681 3 7 [2, 2, 2, 2, 2, 5, 137, 1465691771279]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_137, pr_1465691771279])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_105498212027592977 : Nat.Prime 105498212027592977 :=
  lucas_cert 105498212027592977 3 8 [2, 2, 2, 2, 137, 799573, 60193061]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_137, pr_799573, pr_60193061])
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

theorem pr_572381836983566689 : Nat.Prime 572381836983566689 :=
  lucas_cert 572381836983566689 11 8 [2, 2, 2, 2, 2, 3, 13, 19, 7673, 3145954663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_13, pr_19, pr_7673, pr_3145954663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1100876018364883721 : Nat.Prime 1100876018364883721 :=
  lucas_cert 1100876018364883721 3 8 [2, 2, 2, 5, 17, 97, 617, 27050332021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_17, pr_97, pr_617, pr_27050332021])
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

theorem pr_8142767081771726171 : Nat.Prime 8142767081771726171 :=
  lucas_cert 8142767081771726171 6 8 [2, 5, 13, 31, 103, 19616871237013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_31, pr_103, pr_19616871237013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13753593975618284111 : Nat.Prime 13753593975618284111 :=
  lucas_cert 13753593975618284111 11 8 [2, 5, 224968241, 6113571371]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_224968241, pr_6113571371])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16910977804748891839 : Nat.Prime 16910977804748891839 :=
  lucas_cert 16910977804748891839 3 8 [2, 3, 3, 3, 3, 3, 13, 227, 11791342130483]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_13, pr_227, pr_11791342130483])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32032215596496435569 : Nat.Prime 32032215596496435569 :=
  lucas_cert 32032215596496435569 3 9 [2, 2, 2, 2, 137, 8779, 59497, 27977333]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_137, pr_8779, pr_59497, pr_27977333])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34033153146917030767 : Nat.Prime 34033153146917030767 :=
  lucas_cert 34033153146917030767 3 9 [2, 3, 3, 3, 3, 11, 34270993, 557272741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_11, pr_34270993, pr_557272741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86656268566282183151 : Nat.Prime 86656268566282183151 :=
  lucas_cert 86656268566282183151 11 9 [2, 5, 5, 149, 307, 37888318897441]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_149, pr_307, pr_37888318897441])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3976656429941438590393 : Nat.Prime 3976656429941438590393 :=
  lucas_cert 3976656429941438590393 5 9 [2, 2, 2, 3, 103, 149, 4657, 71429, 32456563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_103, pr_149, pr_4657, pr_71429, pr_32456563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5439042183600204290159 : Nat.Prime 5439042183600204290159 :=
  lucas_cert 5439042183600204290159 11 10 [2, 137, 483869, 41024572597643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_137, pr_483869, pr_41024572597643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57912614113275649087721 : Nat.Prime 57912614113275649087721 :=
  lucas_cert 57912614113275649087721 6 10 [2, 2, 2, 5, 83, 383, 4049, 11248342573613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_83, pr_383, pr_4049, pr_11248342573613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_201487636602438195784363 : Nat.Prime 201487636602438195784363 :=
  lucas_cert 201487636602438195784363 3 10 [2, 3, 7, 79, 2731, 8191, 121369, 22366891]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_79, pr_2731, pr_8191, pr_121369, pr_22366891])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_870035986098720987332873 : Nat.Prime 870035986098720987332873 :=
  lucas_cert 870035986098720987332873 3 10 [2, 2, 2, 59, 109, 16910977804748891839]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_59, pr_109, pr_16910977804748891839])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2077756847362348863128179 : Nat.Prime 2077756847362348863128179 :=
  lucas_cert 2077756847362348863128179 3 11 [2, 3, 29, 109, 21427369, 5112697847507]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_29, pr_109, pr_21427369, pr_5112697847507])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4114641232003272535381657 : Nat.Prime 4114641232003272535381657 :=
  lucas_cert 4114641232003272535381657 10 11 [2, 2, 2, 3, 7, 173, 1238789, 114282372716711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_173, pr_1238789, pr_114282372716711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8235109336690846723986161 : Nat.Prime 8235109336690846723986161 :=
  lucas_cert 8235109336690846723986161 15 11 [2, 2, 2, 2, 5, 17, 71, 149, 572381836983566689]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_17, pr_71, pr_149, pr_572381836983566689])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13842607235828485645766393 : Nat.Prime 13842607235828485645766393 :=
  lucas_cert 13842607235828485645766393 3 11 [2, 2, 2, 97, 1297, 13753593975618284111]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_97, pr_1297, pr_13753593975618284111])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_389054686774116311763206347 : Nat.Prime 389054686774116311763206347 :=
  lucas_cert 389054686774116311763206347 2 12 [2, 3, 3, 3, 139, 1523, 34033153146917030767]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_139, pr_1523, pr_34033153146917030767])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_618970019642690137449562111 : Nat.Prime 618970019642690137449562111 :=
  lucas_cert 618970019642690137449562111 3 12 [2, 3, 5, 17, 23, 89, 353, 397, 683, 2113, 2931542417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_23, pr_89, pr_353, pr_397, pr_683, pr_2113, pr_2931542417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7984559573504259856359124657 : Nat.Prime 7984559573504259856359124657 :=
  lucas_cert 7984559573504259856359124657 5 12 [2, 2, 2, 2, 3, 11, 103, 149, 9376643, 105086316320387]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_103, pr_149, pr_9376643, pr_105086316320387])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_123876132205208335762278423601 : Nat.Prime 123876132205208335762278423601 :=
  lucas_cert 123876132205208335762278423601 7 13 [2, 2, 2, 2, 3, 3, 3, 5, 5, 139, 4285651, 19254501516307153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_5, pr_139, pr_4285651, pr_19254501516307153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_182331128681207781784391813611 : Nat.Prime 182331128681207781784391813611 :=
  lucas_cert 182331128681207781784391813611 13 13 [2, 3, 5, 127, 131, 809, 51893, 8701762963394723]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_127, pr_131, pr_809, pr_51893, pr_8701762963394723])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_845100400152152934331135470251 : Nat.Prime 845100400152152934331135470251 :=
  lucas_cert 845100400152152934331135470251 6 13 [2, 5, 5, 5, 11, 31, 41, 101, 251, 601, 1801, 4051, 8101, 268501]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_11, pr_31, pr_41, pr_101, pr_251, pr_601, pr_1801, pr_4051, pr_8101, pr_268501])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_162259276829213363391578010288127 : Nat.Prime 162259276829213363391578010288127 :=
  lucas_cert 162259276829213363391578010288127 3 14 [2, 3, 107, 6361, 69431, 20394401, 28059810762433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_107, pr_6361, pr_69431, pr_20394401, pr_28059810762433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51542639524661795300074174250365699 : Nat.Prime 51542639524661795300074174250365699 :=
  lucas_cert 51542639524661795300074174250365699 3 15 [2, 3, 7, 11, 139, 2063, 389054686774116311763206347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_139, pr_2063, pr_389054686774116311763206347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10350794431055162386718619237468234569 : Nat.Prime 10350794431055162386718619237468234569 :=
  lucas_cert 10350794431055162386718619237468234569 3 16 [2, 2, 2, 37, 131, 64875199, 4114641232003272535381657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_37, pr_131, pr_64875199, pr_4114641232003272535381657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_170141183460469231731687303715884105727 : Nat.Prime 170141183460469231731687303715884105727 :=
  lucas_cert 170141183460469231731687303715884105727 43 16 [2, 3, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_7, pr_19, pr_43, pr_73, pr_127, pr_337, pr_5419, pr_92737, pr_649657, pr_77158673929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  · exfalso
    apply hmc
    first
    | exact pr_31
    | exact (by norm_num : (2 : ℕ) ^ 5 - 1 = 31) ▸ pr_31
  · exfalso
    apply hmc
    first
    | exact pr_127
    | exact (by norm_num : (2 : ℕ) ^ 7 - 1 = 127) ▸ pr_127
  · exact key [3, 23, 89, 683]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_3, pr_23, pr_89, pr_683])
      (by decide +kernel)
  · exfalso
    apply hmc
    first
    | exact pr_8191
    | exact (by norm_num : (2 : ℕ) ^ 13 - 1 = 8191) ▸ pr_8191
  · exfalso
    apply hmc
    first
    | exact pr_131071
    | exact (by norm_num : (2 : ℕ) ^ 17 - 1 = 131071) ▸ pr_131071
  · exfalso
    apply hmc
    first
    | exact pr_524287
    | exact (by norm_num : (2 : ℕ) ^ 19 - 1 = 524287) ▸ pr_524287
  · exact key [3, 47, 178481, 2796203]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_3, pr_47, pr_178481, pr_2796203])
      (by decide +kernel)
  · exact key [3, 59, 233, 1103, 2089, 3033169]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_59, pr_233, pr_1103, pr_2089, pr_3033169])
      (by decide +kernel)
  · exfalso
    apply hmc
    first
    | exact pr_2147483647
    | exact (by norm_num : (2 : ℕ) ^ 31 - 1 = 2147483647) ▸ pr_2147483647
  · exact key [3, 223, 1777, 25781083, 616318177]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_223, pr_1777, pr_25781083, pr_616318177])
      (by decide +kernel)
  · exact key [3, 83, 13367, 164511353, 8831418697]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_83, pr_13367, pr_164511353, pr_8831418697])
      (by decide +kernel)
  · exact key [3, 431, 9719, 2099863, 2932031007403]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_431, pr_9719, pr_2099863, pr_2932031007403])
      (by decide +kernel)
  · exact key [3, 283, 2351, 4513, 13264529, 165768537521]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_283, pr_2351, pr_4513, pr_13264529, pr_165768537521])
      (by decide +kernel)
  · exact key [3, 107, 6361, 69431, 20394401, 28059810762433]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_107, pr_6361, pr_69431, pr_20394401, pr_28059810762433])
      (by decide +kernel)
  · exact key [3, 2833, 37171, 179951, 1824726041, 3203431780337]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_2833, pr_37171, pr_179951, pr_1824726041, pr_3203431780337])
      (by decide +kernel)
  · exfalso
    apply hmc
    first
    | exact pr_2305843009213693951
    | exact (by norm_num : (2 : ℕ) ^ 61 - 1 = 2305843009213693951) ▸ pr_2305843009213693951
  · exact key [3, 7327657, 193707721, 761838257287, 6713103182899]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_7327657, pr_193707721, pr_761838257287, pr_6713103182899])
      (by decide +kernel)
  · exact key [3, 228479, 48544121, 56409643, 212885833, 13952598148481]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_228479, pr_48544121, pr_56409643, pr_212885833, pr_13952598148481])
      (by decide +kernel)
  · exact key [3, 439, 1753, 2298041, 9361973132609, 1795918038741070627]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_439, pr_1753, pr_2298041, pr_9361973132609, pr_1795918038741070627])
      (by decide +kernel)
  · exact key [3, 2687, 202029703, 1113491139767, 201487636602438195784363]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_2687, pr_202029703, pr_1113491139767, pr_201487636602438195784363])
      (by decide +kernel)
  · exact key [3, 167, 499, 1163, 2657, 155377, 13455809771, 57912614113275649087721]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_167, pr_499, pr_1163, pr_2657, pr_155377, pr_13455809771, pr_57912614113275649087721])
      (by decide +kernel)
  · exfalso
    apply hmc
    first
    | exact pr_618970019642690137449562111
    | exact (by norm_num : (2 : ℕ) ^ 89 - 1 = 618970019642690137449562111) ▸ pr_618970019642690137449562111
  · exact key [3, 971, 1553, 11447, 31817, 1100876018364883721, 13842607235828485645766393]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_971, pr_1553, pr_11447, pr_31817, pr_1100876018364883721, pr_13842607235828485645766393])
      (by decide +kernel)
  · exact key [3, 7432339208719, 341117531003194129, 845100400152152934331135470251]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_3, pr_7432339208719, pr_341117531003194129, pr_845100400152152934331135470251])
      (by decide +kernel)
  · exact key [3, 2550183799, 415141630193, 8142767081771726171, 3976656429941438590393]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_2550183799, pr_415141630193, pr_8142767081771726171, pr_3976656429941438590393])
      (by decide +kernel)
  · exfalso
    apply hmc
    first
    | exact pr_162259276829213363391578010288127
    | exact (by norm_num : (2 : ℕ) ^ 107 - 1 = 162259276829213363391578010288127) ▸ pr_162259276829213363391578010288127
  · exact key [3, 104124649, 745988807, 870035986098720987332873, 2077756847362348863128179]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_104124649, pr_745988807, pr_870035986098720987332873, pr_2077756847362348863128179])
      (by decide +kernel)
  · exact key [3, 227, 3391, 23279, 48817, 65993, 1868569, 636190001, 1066818132868207, 491003369344660409]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_227, pr_3391, pr_23279, pr_48817, pr_65993, pr_1868569, pr_636190001, pr_1066818132868207, pr_491003369344660409])
      (by decide +kernel)
  · exfalso
    apply hmc
    first
    | exact pr_170141183460469231731687303715884105727
    | exact (by norm_num : (2 : ℕ) ^ 127 - 1 = 170141183460469231731687303715884105727) ▸ pr_170141183460469231731687303715884105727
  · exact key [3, 263, 1049, 4744297, 182331128681207781784391813611, 10350794431055162386718619237468234569]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_263, pr_1049, pr_4744297, pr_182331128681207781784391813611, pr_10350794431055162386718619237468234569])
      (by decide +kernel)
  · exact key [3, 1097, 15619, 32127963626435681, 105498212027592977, 32032215596496435569, 5439042183600204290159]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_1097, pr_15619, pr_32127963626435681, pr_105498212027592977, pr_32032215596496435569, pr_5439042183600204290159])
      (by decide +kernel)
  · exact key [3, 4506937, 5625767248687, 123876132205208335762278423601, 51542639524661795300074174250365699]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_4506937, pr_5625767248687, pr_123876132205208335762278423601, pr_51542639524661795300074174250365699])
      (by decide +kernel)
  · exact key [3, 1193, 650833, 38369587, 86656268566282183151, 8235109336690846723986161, 7984559573504259856359124657]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_1193, pr_650833, pr_38369587, pr_86656268566282183151, pr_8235109336690846723986161, pr_7984559573504259856359124657])
      (by decide +kernel)

import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2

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

theorem pr_257 : Nat.Prime 257 := by norm_num

theorem pr_269 : Nat.Prime 269 := by norm_num

theorem pr_271 : Nat.Prime 271 := by norm_num

theorem pr_277 : Nat.Prime 277 := by norm_num

theorem pr_293 : Nat.Prime 293 := by norm_num

theorem pr_307 : Nat.Prime 307 := by norm_num

theorem pr_311 : Nat.Prime 311 := by norm_num

theorem pr_313 : Nat.Prime 313 := by norm_num

theorem pr_317 : Nat.Prime 317 := by norm_num

theorem pr_331 : Nat.Prime 331 := by norm_num

theorem pr_337 : Nat.Prime 337 := by norm_num

theorem pr_347 : Nat.Prime 347 := by norm_num

theorem pr_349 : Nat.Prime 349 := by norm_num

theorem pr_353 : Nat.Prime 353 := by norm_num

theorem pr_359 : Nat.Prime 359 := by norm_num

theorem pr_367 : Nat.Prime 367 := by norm_num

theorem pr_379 : Nat.Prime 379 := by norm_num

theorem pr_383 : Nat.Prime 383 := by norm_num

theorem pr_389 : Nat.Prime 389 := by norm_num

theorem pr_397 : Nat.Prime 397 := by norm_num

theorem pr_401 : Nat.Prime 401 := by norm_num

theorem pr_409 : Nat.Prime 409 := by norm_num

theorem pr_419 : Nat.Prime 419 := by norm_num

theorem pr_433 : Nat.Prime 433 := by norm_num

theorem pr_443 : Nat.Prime 443 := by norm_num

theorem pr_457 : Nat.Prime 457 := by norm_num

theorem pr_461 : Nat.Prime 461 := by norm_num

theorem pr_463 : Nat.Prime 463 := by norm_num

theorem pr_467 : Nat.Prime 467 := by norm_num

theorem pr_479 : Nat.Prime 479 := by norm_num

theorem pr_487 : Nat.Prime 487 := by norm_num

theorem pr_499 : Nat.Prime 499 := by norm_num

theorem pr_503 : Nat.Prime 503 := by norm_num

theorem pr_523 : Nat.Prime 523 := by norm_num

theorem pr_541 : Nat.Prime 541 := by norm_num

theorem pr_547 : Nat.Prime 547 := by norm_num

theorem pr_563 : Nat.Prime 563 := by norm_num

theorem pr_569 : Nat.Prime 569 := by norm_num

theorem pr_577 : Nat.Prime 577 := by norm_num

theorem pr_587 : Nat.Prime 587 := by norm_num

theorem pr_593 : Nat.Prime 593 := by norm_num

theorem pr_599 : Nat.Prime 599 := by norm_num

theorem pr_601 : Nat.Prime 601 := by norm_num

theorem pr_607 : Nat.Prime 607 := by norm_num

theorem pr_613 : Nat.Prime 613 := by norm_num

theorem pr_617 : Nat.Prime 617 := by norm_num

theorem pr_643 : Nat.Prime 643 := by norm_num

theorem pr_661 : Nat.Prime 661 := by norm_num

theorem pr_683 : Nat.Prime 683 := by norm_num

theorem pr_701 : Nat.Prime 701 := by norm_num

theorem pr_709 : Nat.Prime 709 := by norm_num

theorem pr_719 : Nat.Prime 719 := by norm_num

theorem pr_743 : Nat.Prime 743 := by norm_num

theorem pr_757 : Nat.Prime 757 := by norm_num

theorem pr_761 : Nat.Prime 761 := by norm_num

theorem pr_773 : Nat.Prime 773 := by norm_num

theorem pr_821 : Nat.Prime 821 := by norm_num

theorem pr_857 : Nat.Prime 857 := by norm_num

theorem pr_877 : Nat.Prime 877 := by norm_num

theorem pr_883 : Nat.Prime 883 := by norm_num

theorem pr_887 : Nat.Prime 887 := by norm_num

theorem pr_911 : Nat.Prime 911 := by norm_num

theorem pr_919 : Nat.Prime 919 := by norm_num

theorem pr_953 : Nat.Prime 953 := by norm_num

theorem pr_977 : Nat.Prime 977 := by norm_num

theorem pr_983 : Nat.Prime 983 := by norm_num

theorem pr_991 : Nat.Prime 991 := by norm_num

theorem pr_1021 : Nat.Prime 1021 := by norm_num

theorem pr_1033 : Nat.Prime 1033 := by norm_num

theorem pr_1049 : Nat.Prime 1049 := by norm_num

theorem pr_1061 : Nat.Prime 1061 := by norm_num

theorem pr_1063 : Nat.Prime 1063 := by norm_num

theorem pr_1087 : Nat.Prime 1087 := by norm_num

theorem pr_1097 : Nat.Prime 1097 := by norm_num

theorem pr_1123 : Nat.Prime 1123 := by norm_num

theorem pr_1153 : Nat.Prime 1153 := by norm_num

theorem pr_1163 : Nat.Prime 1163 := by norm_num

theorem pr_1171 : Nat.Prime 1171 := by norm_num

theorem pr_1193 : Nat.Prime 1193 := by norm_num

theorem pr_1201 : Nat.Prime 1201 := by norm_num

theorem pr_1289 : Nat.Prime 1289 := by norm_num

theorem pr_1367 : Nat.Prime 1367 := by norm_num

theorem pr_1399 : Nat.Prime 1399 := by norm_num

theorem pr_1409 : Nat.Prime 1409 := by norm_num

theorem pr_1429 : Nat.Prime 1429 := by norm_num

theorem pr_1433 : Nat.Prime 1433 := by norm_num

theorem pr_1451 : Nat.Prime 1451 := by norm_num

theorem pr_1453 : Nat.Prime 1453 := by norm_num

theorem pr_1493 : Nat.Prime 1493 := by norm_num

theorem pr_1523 : Nat.Prime 1523 := by norm_num

theorem pr_1543 : Nat.Prime 1543 := by norm_num

theorem pr_1571 : Nat.Prime 1571 := by norm_num

theorem pr_1579 : Nat.Prime 1579 := by norm_num

theorem pr_1667 : Nat.Prime 1667 := by norm_num

theorem pr_1669 : Nat.Prime 1669 := by norm_num

theorem pr_1733 : Nat.Prime 1733 := by norm_num

theorem pr_1811 : Nat.Prime 1811 := by norm_num

theorem pr_1867 : Nat.Prime 1867 := by norm_num

theorem pr_1871 : Nat.Prime 1871 := by norm_num

theorem pr_1913 : Nat.Prime 1913 := by norm_num

theorem pr_1979 : Nat.Prime 1979 := by norm_num

theorem pr_2003 : Nat.Prime 2003 := by norm_num

theorem pr_2039 : Nat.Prime 2039 := by norm_num

theorem pr_2179 : Nat.Prime 2179 := by norm_num

theorem pr_2281 : Nat.Prime 2281 := by norm_num

theorem pr_2351 : Nat.Prime 2351 := by norm_num

theorem pr_2393 : Nat.Prime 2393 := by norm_num

theorem pr_2411 : Nat.Prime 2411 := by norm_num

theorem pr_2417 : Nat.Prime 2417 := by norm_num

theorem pr_2437 : Nat.Prime 2437 := by norm_num

theorem pr_2503 : Nat.Prime 2503 := by norm_num

theorem pr_2531 : Nat.Prime 2531 := by norm_num

theorem pr_2633 : Nat.Prime 2633 := by norm_num

theorem pr_2657 : Nat.Prime 2657 := by norm_num

theorem pr_2711 : Nat.Prime 2711 := by norm_num

theorem pr_2729 : Nat.Prime 2729 := by norm_num

theorem pr_2801 : Nat.Prime 2801 := by norm_num

theorem pr_2861 : Nat.Prime 2861 := by norm_num

theorem pr_2917 : Nat.Prime 2917 := by norm_num

theorem pr_2963 : Nat.Prime 2963 := by norm_num

theorem pr_3061 : Nat.Prime 3061 := by norm_num

theorem pr_3181 : Nat.Prime 3181 := by norm_num

theorem pr_3343 : Nat.Prime 3343 := by norm_num

theorem pr_3361 : Nat.Prime 3361 := by norm_num

theorem pr_3469 : Nat.Prime 3469 := by norm_num

theorem pr_3541 : Nat.Prime 3541 := by norm_num

theorem pr_3673 : Nat.Prime 3673 := by norm_num

theorem pr_3727 : Nat.Prime 3727 := by norm_num

theorem pr_3739 : Nat.Prime 3739 := by norm_num

theorem pr_3911 : Nat.Prime 3911 := by norm_num

theorem pr_4013 : Nat.Prime 4013 := by norm_num

theorem pr_4049 : Nat.Prime 4049 := by norm_num

theorem pr_4099 : Nat.Prime 4099 := by norm_num

theorem pr_4133 : Nat.Prime 4133 := by norm_num

theorem pr_4153 : Nat.Prime 4153 := by norm_num

theorem pr_4157 : Nat.Prime 4157 := by norm_num

theorem pr_4327 : Nat.Prime 4327 := by norm_num

theorem pr_4523 : Nat.Prime 4523 := by norm_num

theorem pr_4549 : Nat.Prime 4549 := by norm_num

theorem pr_4643 : Nat.Prime 4643 := by norm_num

theorem pr_4703 : Nat.Prime 4703 := by norm_num

theorem pr_4799 : Nat.Prime 4799 := by norm_num

theorem pr_4861 : Nat.Prime 4861 := by norm_num

theorem pr_5011 : Nat.Prime 5011 := by norm_num

theorem pr_5333 : Nat.Prime 5333 := by norm_num

theorem pr_5347 : Nat.Prime 5347 := by norm_num

theorem pr_5417 : Nat.Prime 5417 := by norm_num

theorem pr_5431 : Nat.Prime 5431 := by norm_num

theorem pr_5641 : Nat.Prime 5641 := by norm_num

theorem pr_5737 : Nat.Prime 5737 := by norm_num

theorem pr_5743 : Nat.Prime 5743 := by norm_num

theorem pr_6037 : Nat.Prime 6037 := by norm_num

theorem pr_6277 : Nat.Prime 6277 := by norm_num

theorem pr_6451 : Nat.Prime 6451 := by norm_num

theorem pr_6473 : Nat.Prime 6473 := by norm_num

theorem pr_6563 : Nat.Prime 6563 := by norm_num

theorem pr_6737 : Nat.Prime 6737 := by norm_num

theorem pr_6793 : Nat.Prime 6793 := by norm_num

theorem pr_6899 : Nat.Prime 6899 := by norm_num

theorem pr_6949 : Nat.Prime 6949 := by norm_num

theorem pr_7013 : Nat.Prime 7013 := by norm_num

theorem pr_7043 : Nat.Prime 7043 := by norm_num

theorem pr_7297 : Nat.Prime 7297 := by norm_num

theorem pr_7307 : Nat.Prime 7307 := by norm_num

theorem pr_7349 : Nat.Prime 7349 := by norm_num

theorem pr_7433 : Nat.Prime 7433 := by norm_num

theorem pr_7487 : Nat.Prime 7487 := by norm_num

theorem pr_7541 : Nat.Prime 7541 := by norm_num

theorem pr_7559 : Nat.Prime 7559 := by norm_num

theorem pr_7649 : Nat.Prime 7649 := by norm_num

theorem pr_7883 : Nat.Prime 7883 := by norm_num

theorem pr_8963 : Nat.Prime 8963 := by norm_num

theorem pr_9311 : Nat.Prime 9311 := by norm_num

theorem pr_9547 : Nat.Prime 9547 := by norm_num

theorem pr_9833 : Nat.Prime 9833 := by norm_num

theorem pr_9901 : Nat.Prime 9901 := by norm_num

theorem pr_10061 : Nat.Prime 10061 :=
  lucas_cert 10061 3 2 [2, 2, 5, 503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10529 : Nat.Prime 10529 :=
  lucas_cert 10529 3 2 [2, 2, 2, 2, 2, 7, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11173 : Nat.Prime 11173 :=
  lucas_cert 11173 5 2 [2, 2, 3, 7, 7, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_7, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11411 : Nat.Prime 11411 :=
  lucas_cert 11411 7 2 [2, 5, 7, 163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11467 : Nat.Prime 11467 :=
  lucas_cert 11467 5 2 [2, 3, 3, 7, 7, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_7, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11491 : Nat.Prime 11491 :=
  lucas_cert 11491 3 2 [2, 3, 5, 383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11621 : Nat.Prime 11621 :=
  lucas_cert 11621 2 2 [2, 2, 5, 7, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11657 : Nat.Prime 11657 :=
  lucas_cert 11657 3 2 [2, 2, 2, 31, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_31, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11719 : Nat.Prime 11719 :=
  lucas_cert 11719 6 2 [2, 3, 3, 3, 7, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11779 : Nat.Prime 11779 :=
  lucas_cert 11779 2 2 [2, 3, 13, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11783 : Nat.Prime 11783 :=
  lucas_cert 11783 5 2 [2, 43, 137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_43, pr_137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11953 : Nat.Prime 11953 :=
  lucas_cert 11953 5 2 [2, 2, 2, 2, 3, 3, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12011 : Nat.Prime 12011 :=
  lucas_cert 12011 2 2 [2, 5, 1201]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_1201])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12583 : Nat.Prime 12583 :=
  lucas_cert 12583 5 2 [2, 3, 3, 3, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13267 : Nat.Prime 13267 :=
  lucas_cert 13267 3 2 [2, 3, 3, 11, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13291 : Nat.Prime 13291 :=
  lucas_cert 13291 2 2 [2, 3, 5, 443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13691 : Nat.Prime 13691 :=
  lucas_cert 13691 2 2 [2, 5, 37, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_37, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13799 : Nat.Prime 13799 :=
  lucas_cert 13799 7 2 [2, 6899]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_6899])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13901 : Nat.Prime 13901 :=
  lucas_cert 13901 2 2 [2, 2, 5, 5, 139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14087 : Nat.Prime 14087 :=
  lucas_cert 14087 5 2 [2, 7043]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_7043])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14107 : Nat.Prime 14107 :=
  lucas_cert 14107 2 2 [2, 3, 2351]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2351])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14149 : Nat.Prime 14149 :=
  lucas_cert 14149 6 2 [2, 2, 3, 3, 3, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14713 : Nat.Prime 14713 :=
  lucas_cert 14713 5 2 [2, 2, 2, 3, 613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14867 : Nat.Prime 14867 :=
  lucas_cert 14867 2 2 [2, 7433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_7433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15073 : Nat.Prime 15073 :=
  lucas_cert 15073 5 2 [2, 2, 2, 2, 2, 3, 157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15193 : Nat.Prime 15193 :=
  lucas_cert 15193 5 2 [2, 2, 2, 3, 3, 211]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_211])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15299 : Nat.Prime 15299 :=
  lucas_cert 15299 2 2 [2, 7649]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_7649])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15401 : Nat.Prime 15401 :=
  lucas_cert 15401 6 2 [2, 2, 2, 5, 5, 7, 11]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_7, pr_11])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15427 : Nat.Prime 15427 :=
  lucas_cert 15427 2 2 [2, 3, 3, 857]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_857])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15739 : Nat.Prime 15739 :=
  lucas_cert 15739 2 2 [2, 3, 43, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_43, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15767 : Nat.Prime 15767 :=
  lucas_cert 15767 5 2 [2, 7883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_7883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16481 : Nat.Prime 16481 :=
  lucas_cert 16481 6 2 [2, 2, 2, 2, 2, 5, 103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16691 : Nat.Prime 16691 :=
  lucas_cert 16691 6 2 [2, 5, 1669]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_1669])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18121 : Nat.Prime 18121 :=
  lucas_cert 18121 23 2 [2, 2, 2, 3, 5, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18287 : Nat.Prime 18287 :=
  lucas_cert 18287 5 2 [2, 41, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18367 : Nat.Prime 18367 :=
  lucas_cert 18367 3 2 [2, 3, 3061]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3061])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18401 : Nat.Prime 18401 :=
  lucas_cert 18401 3 2 [2, 2, 2, 2, 2, 5, 5, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18617 : Nat.Prime 18617 :=
  lucas_cert 18617 3 2 [2, 2, 2, 13, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19273 : Nat.Prime 19273 :=
  lucas_cert 19273 5 2 [2, 2, 2, 3, 11, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19441 : Nat.Prime 19441 :=
  lucas_cert 19441 13 2 [2, 2, 2, 2, 3, 3, 3, 3, 3, 5]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_5])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20857 : Nat.Prime 20857 :=
  lucas_cert 20857 10 2 [2, 2, 2, 3, 11, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21059 : Nat.Prime 21059 :=
  lucas_cert 21059 2 2 [2, 10529]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_10529])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21221 : Nat.Prime 21221 :=
  lucas_cert 21221 2 2 [2, 2, 5, 1061]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_1061])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22453 : Nat.Prime 22453 :=
  lucas_cert 22453 5 2 [2, 2, 3, 1871]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1871])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22541 : Nat.Prime 22541 :=
  lucas_cert 22541 3 2 [2, 2, 5, 7, 7, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_7, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23593 : Nat.Prime 23593 :=
  lucas_cert 23593 5 2 [2, 2, 2, 3, 983]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_983])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24517 : Nat.Prime 24517 :=
  lucas_cert 24517 5 2 [2, 2, 3, 3, 3, 227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24971 : Nat.Prime 24971 :=
  lucas_cert 24971 2 2 [2, 5, 11, 227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25321 : Nat.Prime 25321 :=
  lucas_cert 25321 19 2 [2, 2, 2, 3, 5, 211]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_211])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25759 : Nat.Prime 25759 :=
  lucas_cert 25759 3 2 [2, 3, 3, 3, 3, 3, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27017 : Nat.Prime 27017 :=
  lucas_cert 27017 5 2 [2, 2, 2, 11, 307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27803 : Nat.Prime 27803 :=
  lucas_cert 27803 2 2 [2, 13901]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_13901])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27961 : Nat.Prime 27961 :=
  lucas_cert 27961 13 2 [2, 2, 2, 3, 5, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29167 : Nat.Prime 29167 :=
  lucas_cert 29167 3 2 [2, 3, 4861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_4861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29443 : Nat.Prime 29443 :=
  lucas_cert 29443 2 2 [2, 3, 7, 701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29501 : Nat.Prime 29501 :=
  lucas_cert 29501 2 2 [2, 2, 5, 5, 5, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_5, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29527 : Nat.Prime 29527 :=
  lucas_cert 29527 3 2 [2, 3, 7, 19, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_19, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30803 : Nat.Prime 30803 :=
  lucas_cert 30803 2 2 [2, 15401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_15401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31751 : Nat.Prime 31751 :=
  lucas_cert 31751 11 2 [2, 5, 5, 5, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34487 : Nat.Prime 34487 :=
  lucas_cert 34487 5 2 [2, 43, 401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_43, pr_401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35507 : Nat.Prime 35507 :=
  lucas_cert 35507 2 2 [2, 41, 433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36643 : Nat.Prime 36643 :=
  lucas_cert 36643 3 2 [2, 3, 31, 197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36767 : Nat.Prime 36767 :=
  lucas_cert 36767 5 2 [2, 31, 593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_31, pr_593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37987 : Nat.Prime 37987 :=
  lucas_cert 37987 5 2 [2, 3, 13, 487]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_487])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38189 : Nat.Prime 38189 :=
  lucas_cert 38189 2 2 [2, 2, 9547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_9547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39041 : Nat.Prime 39041 :=
  lucas_cert 39041 3 2 [2, 2, 2, 2, 2, 2, 2, 5, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40949 : Nat.Prime 40949 :=
  lucas_cert 40949 2 2 [2, 2, 29, 353]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_29, pr_353])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43399 : Nat.Prime 43399 :=
  lucas_cert 43399 13 2 [2, 3, 3, 2411]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_2411])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43441 : Nat.Prime 43441 :=
  lucas_cert 43441 11 2 [2, 2, 2, 2, 3, 5, 181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50333 : Nat.Prime 50333 :=
  lucas_cert 50333 2 2 [2, 2, 12583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_12583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51341 : Nat.Prime 51341 :=
  lucas_cert 51341 2 2 [2, 2, 5, 17, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_17, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52981 : Nat.Prime 52981 :=
  lucas_cert 52981 2 2 [2, 2, 3, 5, 883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54631 : Nat.Prime 54631 :=
  lucas_cert 54631 6 2 [2, 3, 3, 5, 607]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_607])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55457 : Nat.Prime 55457 :=
  lucas_cert 55457 3 2 [2, 2, 2, 2, 2, 1733]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_1733])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55871 : Nat.Prime 55871 :=
  lucas_cert 55871 7 2 [2, 5, 37, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_37, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_59957 : Nat.Prime 59957 :=
  lucas_cert 59957 2 2 [2, 2, 13, 1153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_1153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_63691 : Nat.Prime 63691 :=
  lucas_cert 63691 15 2 [2, 3, 5, 11, 193]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_11, pr_193])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_66863 : Nat.Prime 66863 :=
  lucas_cert 66863 5 3 [2, 101, 331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_101, pr_331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67187 : Nat.Prime 67187 :=
  lucas_cert 67187 2 3 [2, 7, 4799]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_4799])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67213 : Nat.Prime 67213 :=
  lucas_cert 67213 2 3 [2, 2, 3, 3, 1867]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_1867])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68713 : Nat.Prime 68713 :=
  lucas_cert 68713 5 3 [2, 2, 2, 3, 7, 409]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_409])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68909 : Nat.Prime 68909 :=
  lucas_cert 68909 2 3 [2, 2, 7, 23, 107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_23, pr_107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70009 : Nat.Prime 70009 :=
  lucas_cert 70009 19 3 [2, 2, 2, 3, 2917]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_2917])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71287 : Nat.Prime 71287 :=
  lucas_cert 71287 3 3 [2, 3, 109, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_109, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71593 : Nat.Prime 71593 :=
  lucas_cert 71593 5 3 [2, 2, 2, 3, 19, 157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_19, pr_157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_72109 : Nat.Prime 72109 :=
  lucas_cert 72109 2 3 [2, 2, 3, 3, 2003]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_2003])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_73783 : Nat.Prime 73783 :=
  lucas_cert 73783 3 3 [2, 3, 3, 4099]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_4099])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_76831 : Nat.Prime 76831 :=
  lucas_cert 76831 29 3 [2, 3, 5, 13, 197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_13, pr_197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_77141 : Nat.Prime 77141 :=
  lucas_cert 77141 3 3 [2, 2, 5, 7, 19, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_19, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_81197 : Nat.Prime 81197 :=
  lucas_cert 81197 2 3 [2, 2, 53, 383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_53, pr_383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86743 : Nat.Prime 86743 :=
  lucas_cert 86743 3 3 [2, 3, 3, 61, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_61, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_90199 : Nat.Prime 90199 :=
  lucas_cert 90199 3 3 [2, 3, 3, 5011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_94603 : Nat.Prime 94603 :=
  lucas_cert 94603 5 3 [2, 3, 15767]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_15767])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_101089 : Nat.Prime 101089 :=
  lucas_cert 101089 31 3 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106669 : Nat.Prime 106669 :=
  lucas_cert 106669 19 3 [2, 2, 3, 3, 2963]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_2963])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_110491 : Nat.Prime 110491 :=
  lucas_cert 110491 2 3 [2, 3, 5, 29, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_29, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_111731 : Nat.Prime 111731 :=
  lucas_cert 111731 2 3 [2, 5, 11173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_115079 : Nat.Prime 115079 :=
  lucas_cert 115079 17 3 [2, 163, 353]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_163, pr_353])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_117191 : Nat.Prime 117191 :=
  lucas_cert 117191 7 3 [2, 5, 11719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_124753 : Nat.Prime 124753 :=
  lucas_cert 124753 5 3 [2, 2, 2, 2, 3, 23, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_23, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_128831 : Nat.Prime 128831 :=
  lucas_cert 128831 17 3 [2, 5, 13, 991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_129629 : Nat.Prime 129629 :=
  lucas_cert 129629 3 3 [2, 2, 23, 1409]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_1409])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_135173 : Nat.Prime 135173 :=
  lucas_cert 135173 2 3 [2, 2, 47, 719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_47, pr_719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_135607 : Nat.Prime 135607 :=
  lucas_cert 135607 3 3 [2, 3, 97, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_97, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_136421 : Nat.Prime 136421 :=
  lucas_cert 136421 3 3 [2, 2, 5, 19, 359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_19, pr_359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_147449 : Nat.Prime 147449 :=
  lucas_cert 147449 3 3 [2, 2, 2, 7, 2633]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_2633])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_150287 : Nat.Prime 150287 :=
  lucas_cert 150287 5 3 [2, 163, 461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_163, pr_461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_153649 : Nat.Prime 153649 :=
  lucas_cert 153649 7 3 [2, 2, 2, 2, 3, 3, 11, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_11, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_155291 : Nat.Prime 155291 :=
  lucas_cert 155291 6 3 [2, 5, 53, 293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_53, pr_293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_155377 : Nat.Prime 155377 :=
  lucas_cert 155377 5 3 [2, 2, 2, 2, 3, 3, 13, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_13, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_156941 : Nat.Prime 156941 :=
  lucas_cert 156941 2 3 [2, 2, 5, 7, 19, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_19, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_164963 : Nat.Prime 164963 :=
  lucas_cert 164963 2 3 [2, 7, 11783]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11783])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_165799 : Nat.Prime 165799 :=
  lucas_cert 165799 7 3 [2, 3, 3, 61, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_61, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_174763 : Nat.Prime 174763 :=
  lucas_cert 174763 17 3 [2, 3, 3, 7, 19, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_19, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_176383 : Nat.Prime 176383 :=
  lucas_cert 176383 3 3 [2, 3, 3, 41, 239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_41, pr_239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_180497 : Nat.Prime 180497 :=
  lucas_cert 180497 3 3 [2, 2, 2, 2, 29, 389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_29, pr_389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_195593 : Nat.Prime 195593 :=
  lucas_cert 195593 3 3 [2, 2, 2, 23, 1063]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_1063])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_196271 : Nat.Prime 196271 :=
  lucas_cert 196271 11 3 [2, 5, 19, 1033]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_19, pr_1033])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_196687 : Nat.Prime 196687 :=
  lucas_cert 196687 3 3 [2, 3, 3, 7, 7, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_7, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_197773 : Nat.Prime 197773 :=
  lucas_cert 197773 2 3 [2, 2, 3, 16481]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_16481])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_213043 : Nat.Prime 213043 :=
  lucas_cert 213043 2 3 [2, 3, 35507]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_35507])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_217003 : Nat.Prime 217003 :=
  lucas_cert 217003 3 3 [2, 3, 59, 613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_59, pr_613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_217823 : Nat.Prime 217823 :=
  lucas_cert 217823 5 3 [2, 11, 9901]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_9901])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_220553 : Nat.Prime 220553 :=
  lucas_cert 220553 3 3 [2, 2, 2, 19, 1451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_19, pr_1451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_225299 : Nat.Prime 225299 :=
  lucas_cert 225299 2 3 [2, 127, 887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_127, pr_887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_227453 : Nat.Prime 227453 :=
  lucas_cert 227453 2 3 [2, 2, 101, 563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_101, pr_563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_242483 : Nat.Prime 242483 :=
  lucas_cert 242483 2 3 [2, 31, 3911]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_31, pr_3911])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_253567 : Nat.Prime 253567 :=
  lucas_cert 253567 5 3 [2, 3, 3, 14087]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_14087])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_269327 : Nat.Prime 269327 :=
  lucas_cert 269327 5 3 [2, 311, 433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_311, pr_433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_297371 : Nat.Prime 297371 :=
  lucas_cert 297371 6 3 [2, 5, 131, 227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_131, pr_227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_314953 : Nat.Prime 314953 :=
  lucas_cert 314953 13 3 [2, 2, 2, 3, 11, 1193]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_1193])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_335567 : Nat.Prime 335567 :=
  lucas_cert 335567 5 3 [2, 7, 11, 2179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_2179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_340337 : Nat.Prime 340337 :=
  lucas_cert 340337 3 3 [2, 2, 2, 2, 89, 239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_89, pr_239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_352951 : Nat.Prime 352951 :=
  lucas_cert 352951 3 3 [2, 3, 5, 5, 13, 181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_13, pr_181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_353819 : Nat.Prime 353819 :=
  lucas_cert 353819 2 3 [2, 19, 9311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_9311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_380629 : Nat.Prime 380629 :=
  lucas_cert 380629 2 3 [2, 2, 3, 3, 97, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_97, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_398731 : Nat.Prime 398731 :=
  lucas_cert 398731 3 3 [2, 3, 5, 13291]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_13291])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_411743 : Nat.Prime 411743 :=
  lucas_cert 411743 10 3 [2, 29, 31, 229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_31, pr_229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_412987 : Nat.Prime 412987 :=
  lucas_cert 412987 2 3 [2, 3, 7, 9833]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_9833])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_414991 : Nat.Prime 414991 :=
  lucas_cert 414991 6 3 [2, 3, 3, 3, 5, 29, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_29, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_432589 : Nat.Prime 432589 :=
  lucas_cert 432589 2 3 [2, 2, 3, 13, 47, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_13, pr_47, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_435647 : Nat.Prime 435647 :=
  lucas_cert 435647 5 3 [2, 217823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_217823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_441569 : Nat.Prime 441569 :=
  lucas_cert 441569 3 3 [2, 2, 2, 2, 2, 13799]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_13799])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_442699 : Nat.Prime 442699 :=
  lucas_cert 442699 2 3 [2, 3, 73783]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_73783])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_445789 : Nat.Prime 445789 :=
  lucas_cert 445789 10 3 [2, 2, 3, 3, 7, 29, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_7, pr_29, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_454907 : Nat.Prime 454907 :=
  lucas_cert 454907 2 3 [2, 227453]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_227453])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_463663 : Nat.Prime 463663 :=
  lucas_cert 463663 6 3 [2, 3, 3, 25759]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_25759])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_486307 : Nat.Prime 486307 :=
  lucas_cert 486307 3 3 [2, 3, 3, 27017]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_27017])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_524287 : Nat.Prime 524287 :=
  lucas_cert 524287 3 3 [2, 3, 3, 3, 7, 19, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_19, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_540437 : Nat.Prime 540437 :=
  lucas_cert 540437 2 3 [2, 2, 13, 19, 547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_19, pr_547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_553873 : Nat.Prime 553873 :=
  lucas_cert 553873 7 3 [2, 2, 2, 2, 3, 11, 1049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_1049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_599479 : Nat.Prime 599479 :=
  lucas_cert 599479 6 3 [2, 3, 11, 31, 293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_31, pr_293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_600877 : Nat.Prime 600877 :=
  lucas_cert 600877 11 3 [2, 2, 3, 3, 16691]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_16691])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_622577 : Nat.Prime 622577 :=
  lucas_cert 622577 3 3 [2, 2, 2, 2, 167, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_167, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_623531 : Nat.Prime 623531 :=
  lucas_cert 623531 2 3 [2, 5, 23, 2711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_23, pr_2711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_635021 : Nat.Prime 635021 :=
  lucas_cert 635021 2 3 [2, 2, 5, 31751]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_31751])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_704161 : Nat.Prime 704161 :=
  lucas_cert 704161 19 3 [2, 2, 2, 2, 2, 3, 3, 3, 5, 163]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_163])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_730753 : Nat.Prime 730753 :=
  lucas_cert 730753 5 3 [2, 2, 2, 2, 2, 2, 2, 3, 11, 173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_772843 : Nat.Prime 772843 :=
  lucas_cert 772843 2 3 [2, 3, 7, 18401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_18401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_811039 : Nat.Prime 811039 :=
  lucas_cert 811039 3 3 [2, 3, 135173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_135173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_815251 : Nat.Prime 815251 :=
  lucas_cert 815251 2 3 [2, 3, 5, 5, 5, 1087]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_5, pr_1087])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_840943 : Nat.Prime 840943 :=
  lucas_cert 840943 3 3 [2, 3, 3, 3, 3, 29, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_29, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_847697 : Nat.Prime 847697 :=
  lucas_cert 847697 3 3 [2, 2, 2, 2, 52981]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_52981])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1032839 : Nat.Prime 1032839 :=
  lucas_cert 1032839 11 3 [2, 23, 22453]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_22453])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1071379 : Nat.Prime 1071379 :=
  lucas_cert 1071379 2 3 [2, 3, 3, 7, 11, 773]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_11, pr_773])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1147621 : Nat.Prime 1147621 :=
  lucas_cert 1147621 6 3 [2, 2, 3, 5, 31, 617]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_31, pr_617])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1164193 : Nat.Prime 1164193 :=
  lucas_cert 1164193 5 3 [2, 2, 2, 2, 2, 3, 67, 181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_67, pr_181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1247063 : Nat.Prime 1247063 :=
  lucas_cert 1247063 5 3 [2, 623531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_623531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1362421 : Nat.Prime 1362421 :=
  lucas_cert 1362421 10 3 [2, 2, 3, 3, 3, 3, 5, 29, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_29, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1394711 : Nat.Prime 1394711 :=
  lucas_cert 1394711 26 3 [2, 5, 211, 661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_211, pr_661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1441883 : Nat.Prime 1441883 :=
  lucas_cert 1441883 2 3 [2, 13, 55457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_55457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1466449 : Nat.Prime 1466449 :=
  lucas_cert 1466449 7 3 [2, 2, 2, 2, 3, 137, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_137, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1481951 : Nat.Prime 1481951 :=
  lucas_cert 1481951 7 3 [2, 5, 5, 107, 277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_107, pr_277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1504073 : Nat.Prime 1504073 :=
  lucas_cert 1504073 3 3 [2, 2, 2, 229, 821]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_229, pr_821])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1505447 : Nat.Prime 1505447 :=
  lucas_cert 1505447 5 3 [2, 19, 173, 229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_173, pr_229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1609403 : Nat.Prime 1609403 :=
  lucas_cert 1609403 2 3 [2, 23, 59, 593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_59, pr_593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1676281 : Nat.Prime 1676281 :=
  lucas_cert 1676281 7 3 [2, 2, 2, 3, 5, 61, 229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_61, pr_229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1726913 : Nat.Prime 1726913 :=
  lucas_cert 1726913 5 3 [2, 2, 2, 2, 2, 2, 11, 11, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_11, pr_11, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1730357 : Nat.Prime 1730357 :=
  lucas_cert 1730357 2 3 [2, 2, 432589]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_432589])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1777483 : Nat.Prime 1777483 :=
  lucas_cert 1777483 5 3 [2, 3, 3, 7, 14107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_14107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2216897 : Nat.Prime 2216897 :=
  lucas_cert 2216897 3 3 [2, 2, 2, 2, 2, 2, 11, 47, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_11, pr_47, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2220971 : Nat.Prime 2220971 :=
  lucas_cert 2220971 6 3 [2, 5, 41, 5417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_41, pr_5417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2271281 : Nat.Prime 2271281 :=
  lucas_cert 2271281 3 3 [2, 2, 2, 2, 5, 11, 29, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_11, pr_29, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2293751 : Nat.Prime 2293751 :=
  lucas_cert 2293751 11 3 [2, 5, 5, 5, 5, 5, 367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_5, pr_5, pr_367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2332951 : Nat.Prime 2332951 :=
  lucas_cert 2332951 21 3 [2, 3, 5, 5, 103, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_103, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2349023 : Nat.Prime 2349023 :=
  lucas_cert 2349023 5 3 [2, 13, 167, 541]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_167, pr_541])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2350291 : Nat.Prime 2350291 :=
  lucas_cert 2350291 17 3 [2, 3, 5, 157, 499]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_157, pr_499])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2489947 : Nat.Prime 2489947 :=
  lucas_cert 2489947 3 3 [2, 3, 414991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_414991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2613883 : Nat.Prime 2613883 :=
  lucas_cert 2613883 5 3 [2, 3, 435647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_435647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2916841 : Nat.Prime 2916841 :=
  lucas_cert 2916841 13 3 [2, 2, 2, 3, 5, 109, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_109, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2963903 : Nat.Prime 2963903 :=
  lucas_cert 2963903 5 3 [2, 1481951]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_1481951])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2973161 : Nat.Prime 2973161 :=
  lucas_cert 2973161 15 3 [2, 2, 2, 5, 239, 311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_239, pr_311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3242623 : Nat.Prime 3242623 :=
  lucas_cert 3242623 3 3 [2, 3, 540437]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_540437])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3401443 : Nat.Prime 3401443 :=
  lucas_cert 3401443 3 3 [2, 3, 3, 11, 41, 419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_41, pr_419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3635377 : Nat.Prime 3635377 :=
  lucas_cert 3635377 13 3 [2, 2, 2, 2, 3, 53, 1429]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_53, pr_1429])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3690437 : Nat.Prime 3690437 :=
  lucas_cert 3690437 2 3 [2, 2, 173, 5333]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_173, pr_5333])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3750113 : Nat.Prime 3750113 :=
  lucas_cert 3750113 3 3 [2, 2, 2, 2, 2, 117191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_117191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3987311 : Nat.Prime 3987311 :=
  lucas_cert 3987311 11 3 [2, 5, 398731]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_398731])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4429037 : Nat.Prime 4429037 :=
  lucas_cert 4429037 2 3 [2, 2, 163, 6793]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_163, pr_6793])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4684123 : Nat.Prime 4684123 :=
  lucas_cert 4684123 3 3 [2, 3, 3, 3, 86743]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_86743])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4774559 : Nat.Prime 4774559 :=
  lucas_cert 4774559 11 3 [2, 31, 53, 1453]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_31, pr_53, pr_1453])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5242903 : Nat.Prime 5242903 :=
  lucas_cert 5242903 3 3 [2, 3, 7, 7, 17, 1049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_7, pr_17, pr_1049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5688127 : Nat.Prime 5688127 :=
  lucas_cert 5688127 3 3 [2, 3, 3, 43, 7349]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_43, pr_7349])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6042277 : Nat.Prime 6042277 :=
  lucas_cert 6042277 2 3 [2, 2, 3, 3, 3, 3, 17, 1097]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_17, pr_1097])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7210901 : Nat.Prime 7210901 :=
  lucas_cert 7210901 3 3 [2, 2, 5, 5, 72109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_72109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7648337 : Nat.Prime 7648337 :=
  lucas_cert 7648337 3 3 [2, 2, 2, 2, 19, 139, 181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_19, pr_139, pr_181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7812551 : Nat.Prime 7812551 :=
  lucas_cert 7812551 13 3 [2, 5, 5, 37, 41, 103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_37, pr_41, pr_103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8597989 : Nat.Prime 8597989 :=
  lucas_cert 8597989 2 3 [2, 2, 3, 3, 3, 3, 7, 17, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_7, pr_17, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9381319 : Nat.Prime 9381319 :=
  lucas_cert 9381319 33 3 [2, 3, 53, 29501]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_53, pr_29501])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9878177 : Nat.Prime 9878177 :=
  lucas_cert 9878177 3 3 [2, 2, 2, 2, 2, 7, 11, 19, 211]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_11, pr_19, pr_211])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11925869 : Nat.Prime 11925869 :=
  lucas_cert 11925869 2 3 [2, 2, 23, 129629]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_129629])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12043441 : Nat.Prime 12043441 :=
  lucas_cert 12043441 13 3 [2, 2, 2, 2, 3, 3, 5, 43, 389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_43, pr_389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13821503 : Nat.Prime 13821503 :=
  lucas_cert 13821503 5 3 [2, 61, 193, 587]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_61, pr_193, pr_587])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13883549 : Nat.Prime 13883549 :=
  lucas_cert 13883549 2 3 [2, 2, 7, 109, 4549]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_109, pr_4549])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16306547 : Nat.Prime 16306547 :=
  lucas_cert 16306547 2 3 [2, 43, 127, 1493]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_43, pr_127, pr_1493])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17661023 : Nat.Prime 17661023 :=
  lucas_cert 17661023 5 4 [2, 1171, 7541]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_1171, pr_7541])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17735177 : Nat.Prime 17735177 :=
  lucas_cert 17735177 3 4 [2, 2, 2, 2216897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2216897])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17783419 : Nat.Prime 17783419 :=
  lucas_cert 17783419 2 4 [2, 3, 2963903]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2963903])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18754643 : Nat.Prime 18754643 :=
  lucas_cert 18754643 5 4 [2, 229, 40949]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_229, pr_40949])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19628971 : Nat.Prime 19628971 :=
  lucas_cert 19628971 2 4 [2, 3, 5, 73, 8963]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_73, pr_8963])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19917467 : Nat.Prime 19917467 :=
  lucas_cert 19917467 2 4 [2, 73, 136421]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_73, pr_136421])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20407993 : Nat.Prime 20407993 :=
  lucas_cert 20407993 5 4 [2, 2, 2, 3, 11, 23, 3361]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_23, pr_3361])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20492753 : Nat.Prime 20492753 :=
  lucas_cert 20492753 3 4 [2, 2, 2, 2, 7, 17, 47, 229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_17, pr_47, pr_229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22000409 : Nat.Prime 22000409 :=
  lucas_cert 22000409 3 4 [2, 2, 2, 241, 11411]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_241, pr_11411])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22795511 : Nat.Prime 22795511 :=
  lucas_cert 22795511 7 4 [2, 5, 149, 15299]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_149, pr_15299])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23262667 : Nat.Prime 23262667 :=
  lucas_cert 23262667 2 4 [2, 3, 7, 553873]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_553873])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24169109 : Nat.Prime 24169109 :=
  lucas_cert 24169109 2 4 [2, 2, 6042277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_6042277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27644251 : Nat.Prime 27644251 :=
  lucas_cert 27644251 2 4 [2, 3, 5, 5, 5, 29, 31, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_5, pr_29, pr_31, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27767099 : Nat.Prime 27767099 :=
  lucas_cert 27767099 2 4 [2, 13883549]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_13883549])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31675363 : Nat.Prime 31675363 :=
  lucas_cert 31675363 3 4 [2, 3, 181, 29167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_181, pr_29167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35679139 : Nat.Prime 35679139 :=
  lucas_cert 35679139 10 4 [2, 3, 11, 193, 2801]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_193, pr_2801])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37038077 : Nat.Prime 37038077 :=
  lucas_cert 37038077 2 4 [2, 2, 59, 156941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_59, pr_156941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38455129 : Nat.Prime 38455129 :=
  lucas_cert 38455129 7 4 [2, 2, 2, 3, 3, 3, 31, 5743]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_31, pr_5743])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41593553 : Nat.Prime 41593553 :=
  lucas_cert 41593553 10 4 [2, 2, 2, 2, 7, 7, 7, 11, 13, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_7, pr_7, pr_11, pr_13, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44272187 : Nat.Prime 44272187 :=
  lucas_cert 44272187 7 4 [2, 7, 7, 271, 1667]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_271, pr_1667])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45591023 : Nat.Prime 45591023 :=
  lucas_cert 45591023 5 4 [2, 22795511]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_22795511])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_47889007 : Nat.Prime 47889007 :=
  lucas_cert 47889007 3 4 [2, 3, 11, 19, 38189]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_19, pr_38189])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48094147 : Nat.Prime 48094147 :=
  lucas_cert 48094147 2 4 [2, 3, 3, 107, 24971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_107, pr_24971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51339727 : Nat.Prime 51339727 :=
  lucas_cert 51339727 3 4 [2, 3, 3, 23, 269, 461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_23, pr_269, pr_461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79722667 : Nat.Prime 79722667 :=
  lucas_cert 79722667 3 4 [2, 3, 3, 4429037]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_4429037])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_83187107 : Nat.Prime 83187107 :=
  lucas_cert 83187107 2 4 [2, 41593553]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_41593553])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_93630827 : Nat.Prime 93630827 :=
  lucas_cert 93630827 2 4 [2, 6737, 6949]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_6737, pr_6949])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_95296771 : Nat.Prime 95296771 :=
  lucas_cert 95296771 3 4 [2, 3, 3, 3, 5, 352951]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_352951])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_110211473 : Nat.Prime 110211473 :=
  lucas_cert 110211473 3 4 [2, 2, 2, 2, 7, 163, 6037]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_163, pr_6037])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_134000609 : Nat.Prime 134000609 :=
  lucas_cert 134000609 11 4 [2, 2, 2, 2, 2, 7, 239, 2503]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_239, pr_2503])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_152963347 : Nat.Prime 152963347 :=
  lucas_cert 152963347 2 4 [2, 3, 239, 106669]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_239, pr_106669])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_158138191 : Nat.Prime 158138191 :=
  lucas_cert 158138191 6 4 [2, 3, 3, 3, 5, 7, 7, 11953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_7, pr_7, pr_11953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_193396319 : Nat.Prime 193396319 :=
  lucas_cert 193396319 7 4 [2, 17, 5688127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_5688127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_198361099 : Nat.Prime 198361099 :=
  lucas_cert 198361099 3 4 [2, 3, 3, 13, 847697]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_847697])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_203459639 : Nat.Prime 203459639 :=
  lucas_cert 203459639 11 4 [2, 17, 19, 314953]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_19, pr_314953])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_211932277 : Nat.Prime 211932277 :=
  lucas_cert 211932277 5 4 [2, 2, 3, 17661023]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_17661023])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_262712897 : Nat.Prime 262712897 :=
  lucas_cert 262712897 3 4 [2, 2, 2, 2, 2, 2, 67, 197, 311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_67, pr_197, pr_311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_420778751 : Nat.Prime 420778751 :=
  lucas_cert 420778751 7 4 [2, 5, 5, 5, 5, 7, 19, 2531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_5, pr_7, pr_19, pr_2531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_456666521 : Nat.Prime 456666521 :=
  lucas_cert 456666521 6 4 [2, 2, 2, 5, 19, 600877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_19, pr_600877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_464843191 : Nat.Prime 464843191 :=
  lucas_cert 464843191 7 4 [2, 3, 5, 7, 1409, 1571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_1409, pr_1571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_504590309 : Nat.Prime 504590309 :=
  lucas_cert 504590309 2 4 [2, 2, 47, 73, 36767]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_47, pr_73, pr_36767])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_546214519 : Nat.Prime 546214519 :=
  lucas_cert 546214519 3 4 [2, 3, 3, 4327, 7013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_4327, pr_7013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_574910701 : Nat.Prime 574910701 :=
  lucas_cert 574910701 2 4 [2, 2, 3, 5, 5, 7, 13, 21059]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_7, pr_13, pr_21059])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_594632201 : Nat.Prime 594632201 :=
  lucas_cert 594632201 3 4 [2, 2, 2, 5, 5, 2973161]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_2973161])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_756209897 : Nat.Prime 756209897 :=
  lucas_cert 756209897 3 4 [2, 2, 2, 13, 1289, 5641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_1289, pr_5641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_797226671 : Nat.Prime 797226671 :=
  lucas_cert 797226671 13 4 [2, 5, 79722667]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_79722667])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_852133201 : Nat.Prime 852133201 :=
  lucas_cert 852133201 17 4 [2, 2, 2, 2, 3, 5, 5, 157, 4523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_157, pr_4523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1009180619 : Nat.Prime 1009180619 :=
  lucas_cert 1009180619 2 4 [2, 504590309]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_504590309])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1132045531 : Nat.Prime 1132045531 :=
  lucas_cert 1132045531 2 4 [2, 3, 5, 7, 7, 11, 70009]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_7, pr_11, pr_70009])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1199324341 : Nat.Prime 1199324341 :=
  lucas_cert 1199324341 2 4 [2, 2, 3, 3, 3, 5, 2220971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_2220971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1218757957 : Nat.Prime 1218757957 :=
  lucas_cert 1218757957 5 4 [2, 2, 3, 13, 7812551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_13, pr_7812551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1232153449 : Nat.Prime 1232153449 :=
  lucas_cert 1232153449 11 4 [2, 2, 2, 3, 51339727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_51339727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1357028363 : Nat.Prime 1357028363 :=
  lucas_cert 1357028363 2 4 [2, 199, 257, 13267]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_199, pr_257, pr_13267])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1468976569 : Nat.Prime 1468976569 :=
  lucas_cert 1468976569 13 4 [2, 2, 2, 3, 911, 67187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_911, pr_67187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1764234391 : Nat.Prime 1764234391 :=
  lucas_cert 1764234391 3 4 [2, 3, 5, 271, 217003]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_271, pr_217003])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1871670769 : Nat.Prime 1871670769 :=
  lucas_cert 1871670769 13 4 [2, 2, 2, 2, 3, 11, 193, 18367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_193, pr_18367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3402277943 : Nat.Prime 3402277943 :=
  lucas_cert 3402277943 5 4 [2, 7, 151, 1609403]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_151, pr_1609403])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4991226421 : Nat.Prime 4991226421 :=
  lucas_cert 4991226421 6 5 [2, 2, 3, 5, 83187107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_83187107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5078518021 : Nat.Prime 5078518021 :=
  lucas_cert 5078518021 2 5 [2, 2, 3, 3, 3, 5, 73, 128831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_73, pr_128831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5344743097 : Nat.Prime 5344743097 :=
  lucas_cert 5344743097 15 5 [2, 2, 2, 3, 3, 3, 7, 11, 211, 1523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_11, pr_211, pr_1523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5875906277 : Nat.Prime 5875906277 :=
  lucas_cert 5875906277 2 5 [2, 2, 1468976569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1468976569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7068569257 : Nat.Prime 7068569257 :=
  lucas_cert 7068569257 5 5 [2, 2, 2, 3, 3, 7, 97, 191, 757]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_97, pr_191, pr_757])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8223291929 : Nat.Prime 8223291929 :=
  lucas_cert 8223291929 3 5 [2, 2, 2, 317, 3242623]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_317, pr_3242623])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8367177439 : Nat.Prime 8367177439 :=
  lucas_cert 8367177439 6 5 [2, 3, 3, 464843191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_464843191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10277406707 : Nat.Prime 10277406707 :=
  lucas_cert 10277406707 2 5 [2, 7, 7, 59, 1777483]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_59, pr_1777483])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10411181203 : Nat.Prime 10411181203 :=
  lucas_cert 10411181203 3 5 [2, 3, 101, 241, 71287]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_101, pr_241, pr_71287])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11281292593 : Nat.Prime 11281292593 :=
  lucas_cert 11281292593 5 5 [2, 2, 2, 2, 3, 163, 1441883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_163, pr_1441883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11627230793 : Nat.Prime 11627230793 :=
  lucas_cert 11627230793 3 5 [2, 2, 2, 6451, 225299]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_6451, pr_225299])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13455809771 : Nat.Prime 13455809771 :=
  lucas_cert 13455809771 6 5 [2, 5, 13, 83, 1247063]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_83, pr_1247063])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15516038269 : Nat.Prime 15516038269 :=
  lucas_cert 15516038269 2 5 [2, 2, 3, 3, 3, 3, 47889007]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_47889007])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20183612381 : Nat.Prime 20183612381 :=
  lucas_cert 20183612381 2 5 [2, 2, 5, 1009180619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_1009180619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22392890561 : Nat.Prime 22392890561 :=
  lucas_cert 22392890561 3 5 [2, 2, 2, 2, 2, 2, 5, 29, 47, 51341]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_29, pr_47, pr_51341])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27669118297 : Nat.Prime 27669118297 :=
  lucas_cert 27669118297 11 5 [2, 2, 2, 3, 19, 37, 163, 10061]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_19, pr_37, pr_163, pr_10061])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28046273581 : Nat.Prime 28046273581 :=
  lucas_cert 28046273581 2 5 [2, 2, 3, 3, 5, 13, 307, 39041]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_13, pr_307, pr_39041])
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

theorem pr_33961365931 : Nat.Prime 33961365931 :=
  lucas_cert 33961365931 2 5 [2, 3, 5, 1132045531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_1132045531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35374479827 : Nat.Prime 35374479827 :=
  lucas_cert 35374479827 7 5 [2, 7, 23, 173, 635021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_23, pr_173, pr_635021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39940132241 : Nat.Prime 39940132241 :=
  lucas_cert 39940132241 3 5 [2, 2, 2, 2, 5, 191, 2613883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_191, pr_2613883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45046959157 : Nat.Prime 45046959157 :=
  lucas_cert 45046959157 2 5 [2, 2, 3, 3, 18617, 67213]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_18617, pr_67213])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_47635010587 : Nat.Prime 47635010587 :=
  lucas_cert 47635010587 3 5 [2, 3, 3, 173, 2437, 6277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_173, pr_2437, pr_6277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58745093521 : Nat.Prime 58745093521 :=
  lucas_cert 58745093521 19 5 [2, 2, 2, 2, 3, 5, 29, 61, 179, 773]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_29, pr_61, pr_179, pr_773])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_60726444167 : Nat.Prime 60726444167 :=
  lucas_cert 60726444167 5 5 [2, 157, 193396319]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_157, pr_193396319])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71925114571 : Nat.Prime 71925114571 :=
  lucas_cert 71925114571 2 5 [2, 3, 5, 29527, 81197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_29527, pr_81197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_77537251093 : Nat.Prime 77537251093 :=
  lucas_cert 77537251093 22 5 [2, 2, 3, 7, 4703, 196271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_4703, pr_196271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_88114244437 : Nat.Prime 88114244437 :=
  lucas_cert 88114244437 2 5 [2, 2, 3, 3, 983, 2489947]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_983, pr_2489947])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_112522002707 : Nat.Prime 112522002707 :=
  lucas_cert 112522002707 2 5 [2, 12011, 4684123]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_12011, pr_4684123])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_164504919713 : Nat.Prime 164504919713 :=
  lucas_cert 164504919713 3 5 [2, 2, 2, 2, 2, 7, 199, 3690437]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_199, pr_3690437])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_179299534877 : Nat.Prime 179299534877 :=
  lucas_cert 179299534877 2 5 [2, 2, 7, 11, 53, 73, 379, 397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_11, pr_53, pr_73, pr_379, pr_397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_197002597249 : Nat.Prime 197002597249 :=
  lucas_cert 197002597249 7 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 59, 197, 14713]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_59, pr_197, pr_14713])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_199061567251 : Nat.Prime 199061567251 :=
  lucas_cert 199061567251 3 5 [2, 3, 5, 5, 5, 7, 13, 23, 211, 601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_5, pr_7, pr_13, pr_23, pr_211, pr_601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_213499192307 : Nat.Prime 213499192307 :=
  lucas_cert 213499192307 2 5 [2, 17, 29, 467, 463663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_29, pr_467, pr_463663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_219256122131 : Nat.Prime 219256122131 :=
  lucas_cert 219256122131 6 5 [2, 5, 223, 293, 335567]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_223, pr_293, pr_335567])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_219474210311 : Nat.Prime 219474210311 :=
  lucas_cert 219474210311 11 5 [2, 5, 23, 7649, 124753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_23, pr_7649, pr_124753])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_230846251579 : Nat.Prime 230846251579 :=
  lucas_cert 230846251579 2 5 [2, 3, 47, 27803, 29443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_47, pr_27803, pr_29443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_316831753783 : Nat.Prime 316831753783 :=
  lucas_cert 316831753783 5 5 [2, 3, 3, 67, 262712897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_67, pr_262712897])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_329227890301 : Nat.Prime 329227890301 :=
  lucas_cert 329227890301 2 5 [2, 2, 3, 3, 5, 5, 19, 23, 73, 11467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_19, pr_23, pr_73, pr_11467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_340721180537 : Nat.Prime 340721180537 :=
  lucas_cert 340721180537 3 5 [2, 2, 2, 11, 41, 73, 313, 4133]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_41, pr_73, pr_313, pr_4133])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_397672815679 : Nat.Prime 397672815679 :=
  lucas_cert 397672815679 3 5 [2, 3, 3727, 17783419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3727, pr_17783419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1097821317841 : Nat.Prime 1097821317841 :=
  lucas_cert 1097821317841 14 5 [2, 2, 2, 2, 3, 5, 13, 19, 2861, 6473]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_13, pr_19, pr_2861, pr_6473])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1254203895811 : Nat.Prime 1254203895811 :=
  lucas_cert 1254203895811 2 6 [2, 3, 5, 1543, 1979, 13691]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_1543, pr_1979, pr_13691])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1390328121389 : Nat.Prime 1390328121389 :=
  lucas_cert 1390328121389 3 6 [2, 2, 23, 4157, 3635377]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_4157, pr_3635377])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1654058017289 : Nat.Prime 1654058017289 :=
  lucas_cert 1654058017289 3 6 [2, 2, 2, 157, 5431, 242483]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_157, pr_5431, pr_242483])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1804069779739 : Nat.Prime 1804069779739 :=
  lucas_cert 1804069779739 3 6 [2, 3, 523, 574910701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_523, pr_574910701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1817825866271 : Nat.Prime 1817825866271 :=
  lucas_cert 1817825866271 7 6 [2, 5, 17, 139, 761, 101089]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_139, pr_761, pr_101089])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1874910559813 : Nat.Prime 1874910559813 :=
  lucas_cert 1874910559813 2 6 [2, 2, 3, 19, 8223291929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_19, pr_8223291929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2812085643403 : Nat.Prime 2812085643403 :=
  lucas_cert 2812085643403 3 6 [2, 3, 3, 3, 7, 379, 19628971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_379, pr_19628971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3139258129883 : Nat.Prime 3139258129883 :=
  lucas_cert 3139258129883 2 6 [2, 7, 2411, 3673, 25321]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_2411, pr_3673, pr_25321])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4116786248647 : Nat.Prime 4116786248647 :=
  lucas_cert 4116786248647 3 6 [2, 3, 3, 1153, 198361099]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_1153, pr_198361099])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4196523667099 : Nat.Prime 4196523667099 :=
  lucas_cert 4196523667099 2 6 [2, 3, 7, 11621, 8597989]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11621, pr_8597989])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10669663641337 : Nat.Prime 10669663641337 :=
  lucas_cert 10669663641337 5 6 [2, 2, 2, 3, 7, 131, 15739, 30803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_131, pr_15739, pr_30803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11248342573613 : Nat.Prime 11248342573613 :=
  lucas_cert 11248342573613 2 6 [2, 2, 2812085643403]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2812085643403])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11249463358879 : Nat.Prime 11249463358879 :=
  lucas_cert 11249463358879 6 6 [2, 3, 1874910559813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1874910559813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13763928942941 : Nat.Prime 13763928942941 :=
  lucas_cert 13763928942941 3 6 [2, 2, 5, 11, 137, 456666521]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_11, pr_137, pr_456666521])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14975479597951 : Nat.Prime 14975479597951 :=
  lucas_cert 14975479597951 6 6 [2, 3, 3, 5, 5, 41, 11779, 68909]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_41, pr_11779, pr_68909])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18717738334417 : Nat.Prime 18717738334417 :=
  lucas_cert 18717738334417 5 6 [2, 2, 2, 2, 3, 3, 11, 19, 23, 131, 151, 1367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_11, pr_19, pr_23, pr_131, pr_151, pr_1367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27620616419603 : Nat.Prime 27620616419603 :=
  lucas_cert 27620616419603 2 6 [2, 239, 68713, 840943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_239, pr_68713, pr_840943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31139711994473 : Nat.Prime 31139711994473 :=
  lucas_cert 31139711994473 3 6 [2, 2, 2, 815251, 4774559]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_815251, pr_4774559])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32910082955041 : Nat.Prime 32910082955041 :=
  lucas_cert 32910082955041 7 6 [2, 2, 2, 2, 2, 3, 5, 61, 109, 109, 94603]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_61, pr_109, pr_109, pr_94603])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58471012932973 : Nat.Prime 58471012932973 :=
  lucas_cert 58471012932973 2 6 [2, 2, 3, 59, 461, 7307, 24517]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_59, pr_461, pr_7307, pr_24517])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_89343446586991 : Nat.Prime 89343446586991 :=
  lucas_cert 89343446586991 7 6 [2, 3, 5, 2417, 1232153449]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_2417, pr_1232153449])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_242099935645987 : Nat.Prime 242099935645987 :=
  lucas_cert 242099935645987 3 6 [2, 3, 3, 11, 17, 71925114571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_17, pr_71925114571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_332584516519201 : Nat.Prime 332584516519201 :=
  lucas_cert 332584516519201 13 7 [2, 2, 2, 2, 2, 3, 3, 5, 5, 11, 23, 131, 191, 7297]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_11, pr_23, pr_131, pr_191, pr_7297])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_358746578887223 : Nat.Prime 358746578887223 :=
  lucas_cert 358746578887223 5 7 [2, 15427, 11627230793]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_15427, pr_11627230793])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_461066392337209 : Nat.Prime 461066392337209 :=
  lucas_cert 461066392337209 11 7 [2, 2, 2, 3, 7, 17, 3541, 45591023]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_17, pr_3541, pr_45591023])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1006899372850711 : Nat.Prime 1006899372850711 :=
  lucas_cert 1006899372850711 7 7 [2, 3, 5, 164963, 203459639]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_164963, pr_203459639])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1023398150341859 : Nat.Prime 1023398150341859 :=
  lucas_cert 1023398150341859 6 7 [2, 163, 3139258129883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_163, pr_3139258129883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1159540629640123 : Nat.Prime 1159540629640123 :=
  lucas_cert 1159540629640123 2 7 [2, 3, 587, 329227890301]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_587, pr_329227890301])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2134387368610417 : Nat.Prime 2134387368610417 :=
  lucas_cert 2134387368610417 11 7 [2, 2, 2, 2, 3, 3, 3, 157, 199, 158138191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_157, pr_199, pr_158138191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6869636755322659 : Nat.Prime 6869636755322659 :=
  lucas_cert 6869636755322659 14 7 [2, 3, 193, 709, 8367177439]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_193, pr_709, pr_8367177439])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7455099975844049 : Nat.Prime 7455099975844049 :=
  lucas_cert 7455099975844049 3 7 [2, 2, 2, 2, 11, 193, 219474210311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_193, pr_219474210311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8795236279259491 : Nat.Prime 8795236279259491 :=
  lucas_cert 8795236279259491 2 7 [2, 3, 5, 43, 389, 3343, 5242903]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_43, pr_389, pr_3343, pr_5242903])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13009975360894471 : Nat.Prime 13009975360894471 :=
  lucas_cert 13009975360894471 3 7 [2, 3, 5, 7, 17, 47, 77537251093]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_17, pr_47, pr_77537251093])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15059828108442641 : Nat.Prime 15059828108442641 :=
  lucas_cert 15059828108442641 3 7 [2, 2, 2, 2, 5, 23, 241, 33961365931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_23, pr_241, pr_33961365931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17241979782471361 : Nat.Prime 17241979782471361 :=
  lucas_cert 17241979782471361 13 7 [2, 2, 2, 2, 2, 2, 3, 5, 7, 213043, 12043441]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_213043, pr_12043441])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17751783757817897 : Nat.Prime 17751783757817897 :=
  lucas_cert 17751783757817897 5 7 [2, 2, 2, 17, 89, 157, 211, 44272187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_89, pr_157, pr_211, pr_44272187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25707142489064167 : Nat.Prime 25707142489064167 :=
  lucas_cert 25707142489064167 5 7 [2, 3, 3, 3, 13, 3469, 71593, 147449]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_13, pr_3469, pr_71593, pr_147449])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26986333437777017 : Nat.Prime 26986333437777017 :=
  lucas_cert 26986333437777017 3 7 [2, 2, 2, 89, 137, 227, 1218757957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_89, pr_137, pr_227, pr_1218757957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27240797141421041 : Nat.Prime 27240797141421041 :=
  lucas_cert 27240797141421041 3 7 [2, 2, 2, 2, 5, 7559, 45046959157]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_7559, pr_45046959157])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34741861125639557 : Nat.Prime 34741861125639557 :=
  lucas_cert 34741861125639557 13 7 [2, 2, 7, 7, 7, 31, 463, 1764234391]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_7, pr_7, pr_31, pr_463, pr_1764234391])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_59833457464970183 : Nat.Prime 59833457464970183 :=
  lucas_cert 59833457464970183 5 7 [2, 7, 17, 229, 1097821317841]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_17, pr_229, pr_1097821317841])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70084436712553223 : Nat.Prime 70084436712553223 :=
  lucas_cert 70084436712553223 5 7 [2, 173, 3181, 37987, 1676281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_173, pr_3181, pr_37987, pr_1676281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_317476714947585913 : Nat.Prime 317476714947585913 :=
  lucas_cert 317476714947585913 10 8 [2, 2, 2, 3, 3, 19, 1087, 213499192307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_19, pr_1087, pr_213499192307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_544746695517252923 : Nat.Prime 544746695517252923 :=
  lucas_cert 544746695517252923 2 8 [2, 887, 2729, 112522002707]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_887, pr_2729, pr_112522002707])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1348959352853811313 : Nat.Prime 1348959352853811313 :=
  lucas_cert 1348959352853811313 7 8 [2, 2, 2, 2, 3, 3, 197, 3987311, 11925869]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_197, pr_3987311, pr_11925869])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1886207025941644529 : Nat.Prime 1886207025941644529 :=
  lucas_cert 1886207025941644529 3 8 [2, 2, 2, 2, 103, 1087, 772843, 1362421]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_103, pr_1087, pr_772843, pr_1362421])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3011347479614249131 : Nat.Prime 3011347479614249131 :=
  lucas_cert 3011347479614249131 11 8 [2, 3, 5, 19, 59957, 88114244437]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_19, pr_59957, pr_88114244437])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3454631579714210387 : Nat.Prime 3454631579714210387 :=
  lucas_cert 3454631579714210387 5 8 [2, 227, 457, 2393, 77141, 90199]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_227, pr_457, pr_2393, pr_77141, pr_90199])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3603914017261398079 : Nat.Prime 3603914017261398079 :=
  lucas_cert 3603914017261398079 3 8 [2, 3, 7, 31, 269327, 10277406707]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_31, pr_269327, pr_10277406707])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8363266032167696303 : Nat.Prime 8363266032167696303 :=
  lucas_cert 8363266032167696303 5 8 [2, 149, 2039, 13763928942941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_149, pr_2039, pr_13763928942941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10894933910345058461 : Nat.Prime 10894933910345058461 :=
  lucas_cert 10894933910345058461 3 8 [2, 2, 5, 544746695517252923]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_544746695517252923])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17183116922032061537 : Nat.Prime 17183116922032061537 :=
  lucas_cert 17183116922032061537 3 8 [2, 2, 2, 2, 2, 19441, 27620616419603]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_19441, pr_27620616419603])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21789867820690116923 : Nat.Prime 21789867820690116923 :=
  lucas_cert 21789867820690116923 2 9 [2, 10894933910345058461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_10894933910345058461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28048204893115722583 : Nat.Prime 28048204893115722583 :=
  lucas_cert 28048204893115722583 3 9 [2, 3, 3, 3, 17, 76831, 397672815679]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_17, pr_76831, pr_397672815679])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36131535570665139281 : Nat.Prime 36131535570665139281 :=
  lucas_cert 36131535570665139281 3 9 [2, 2, 2, 2, 5, 13, 34741861125639557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_13, pr_34741861125639557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36230454570129675721 : Nat.Prime 36230454570129675721 :=
  lucas_cert 36230454570129675721 7 9 [2, 2, 2, 3, 5, 163, 181, 457, 22392890561]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_163, pr_181, pr_457, pr_22392890561])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54645039065690608247 : Nat.Prime 54645039065690608247 :=
  lucas_cert 54645039065690608247 5 9 [2, 17, 59, 27240797141421041]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_59, pr_27240797141421041])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_60272956433838849161 : Nat.Prime 60272956433838849161 :=
  lucas_cert 60272956433838849161 3 9 [2, 2, 2, 5, 211, 353819, 20183612381]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_211, pr_353819, pr_20183612381])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_87274497124602996457 : Nat.Prime 87274497124602996457 :=
  lucas_cert 87274497124602996457 5 9 [2, 2, 2, 3, 31, 191, 1032839, 594632201]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_31, pr_191, pr_1032839, pr_594632201])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_96833299198971305921 : Nat.Prime 96833299198971305921 :=
  lucas_cert 96833299198971305921 3 9 [2, 2, 2, 2, 2, 2, 5, 23, 29, 157, 569, 5078518021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_23, pr_29, pr_157, pr_569, pr_5078518021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_137464935376256492297 : Nat.Prime 137464935376256492297 :=
  lucas_cert 137464935376256492297 3 9 [2, 2, 2, 17183116922032061537]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17183116922032061537])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_258873118903673631167 : Nat.Prime 258873118903673631167 :=
  lucas_cert 258873118903673631167 5 9 [2, 19, 454907, 14975479597951]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_454907, pr_14975479597951])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_518760471203598079123 : Nat.Prime 518760471203598079123 :=
  lucas_cert 518760471203598079123 2 9 [2, 3, 23593, 38455129, 95296771]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23593, pr_38455129, pr_95296771])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_842118471607630086011 : Nat.Prime 842118471607630086011 :=
  lucas_cert 842118471607630086011 2 9 [2, 5, 599, 977, 180497, 797226671]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_599, pr_977, pr_180497, pr_797226671])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1280761337388845898643 : Nat.Prime 1280761337388845898643 :=
  lucas_cert 1280761337388845898643 3 9 [2, 3, 7, 23, 193, 6869636755322659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_23, pr_193, pr_6869636755322659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1469495262398780123809 : Nat.Prime 1469495262398780123809 :=
  lucas_cert 1469495262398780123809 17 9 [2, 2, 2, 2, 2, 3, 7, 7, 223, 411743, 3402277943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_223, pr_411743, pr_3402277943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22502449819483819230971 : Nat.Prime 22502449819483819230971 :=
  lucas_cert 22502449819483819230971 2 10 [2, 5, 1193, 1886207025941644529]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_1193, pr_1886207025941644529])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35809669102252189961563 : Nat.Prime 35809669102252189961563 :=
  lucas_cert 35809669102252189961563 2 10 [2, 3, 1399, 3401443, 1254203895811]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1399, pr_3401443, pr_1254203895811])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57912614113275649087721 : Nat.Prime 57912614113275649087721 :=
  lucas_cert 57912614113275649087721 6 10 [2, 2, 2, 5, 83, 383, 4049, 11248342573613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_83, pr_383, pr_4049, pr_11248342573613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61654440233248340616559 : Nat.Prime 61654440233248340616559 :=
  lucas_cert 61654440233248340616559 7 10 [2, 3, 3, 7, 193, 1394711, 1817825866271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_193, pr_1394711, pr_1817825866271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_155285743288572277679887 : Nat.Prime 155285743288572277679887 :=
  lucas_cert 155285743288572277679887 7 10 [2, 3, 7, 37, 37, 83, 173, 1049, 179299534877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_37, pr_37, pr_83, pr_173, pr_1049, pr_179299534877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_337570547050390415041769 : Nat.Prime 337570547050390415041769 :=
  lucas_cert 337570547050390415041769 3 10 [2, 2, 2, 163, 258873118903673631167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_163, pr_258873118903673631167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_596242599987116128415063 : Nat.Prime 596242599987116128415063 :=
  lucas_cert 596242599987116128415063 5 10 [2, 37, 223, 36131535570665139281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_37, pr_223, pr_36131535570665139281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1303614986151827435932039 : Nat.Prime 1303614986151827435932039 :=
  lucas_cert 1303614986151827435932039 6 11 [2, 3, 19, 19, 167, 3603914017261398079]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_19, pr_167, pr_3603914017261398079])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1643464247728189221623609 : Nat.Prime 1643464247728189221623609 :=
  lucas_cert 1643464247728189221623609 3 11 [2, 2, 2, 17, 173, 22541, 110491, 28046273581]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_173, pr_22541, pr_110491, pr_28046273581])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4115149328628111851462027 : Nat.Prime 4115149328628111851462027 :=
  lucas_cert 4115149328628111851462027 2 11 [2, 103, 2271281, 8795236279259491]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_103, pr_2271281, pr_8795236279259491])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7289088383388253664437433 : Nat.Prime 7289088383388253664437433 :=
  lucas_cert 7289088383388253664437433 3 11 [2, 2, 2, 7, 59, 151, 1123, 13009975360894471]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_59, pr_151, pr_1123, pr_13009975360894471])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26012211786441160350193369 : Nat.Prime 26012211786441160350193369 :=
  lucas_cert 26012211786441160350193369 19 11 [2, 2, 2, 3, 3, 7, 7, 7, 93630827, 11249463358879]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_7, pr_7, pr_93630827, pr_11249463358879])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32605142983704221670173899 : Nat.Prime 32605142983704221670173899 :=
  lucas_cert 32605142983704221670173899 3 11 [2, 3, 3, 3, 3, 239, 842118471607630086011]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_239, pr_842118471607630086011])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_91253049030627920515242731 : Nat.Prime 91253049030627920515242731 :=
  lucas_cert 91253049030627920515242731 2 11 [2, 5, 7, 1303614986151827435932039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_1303614986151827435932039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_602702831155456667576098259 : Nat.Prime 602702831155456667576098259 :=
  lucas_cert 602702831155456667576098259 2 12 [2, 23, 419, 3739, 8363266032167696303]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_419, pr_3739, pr_8363266032167696303])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4618440943201902735074770153 : Nat.Prime 4618440943201902735074770153 :=
  lucas_cert 4618440943201902735074770153 5 12 [2, 2, 2, 3, 7, 11, 23, 23, 197773, 19917467, 1199324341]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_11, pr_23, pr_23, pr_197773, pr_19917467, pr_1199324341])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5272122424631112473919174709 : Nat.Prime 5272122424631112473919174709 :=
  lucas_cert 5272122424631112473919174709 6 12 [2, 2, 3, 577, 756209897, 1006899372850711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_577, pr_756209897, pr_1006899372850711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5437119521861678005855981879 : Nat.Prime 5437119521861678005855981879 :=
  lucas_cert 5437119521861678005855981879 3 12 [2, 3, 59, 111731, 137464935376256492297]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_59, pr_111731, pr_137464935376256492297])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14732265321145317331353282383 : Nat.Prime 14732265321145317331353282383 :=
  lucas_cert 14732265321145317331353282383 5 12 [2, 61, 193, 1357028363, 461066392337209]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_61, pr_193, pr_1357028363, pr_461066392337209])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36731771956182287320471535173 : Nat.Prime 36731771956182287320471535173 :=
  lucas_cert 36731771956182287320471535173 2 12 [2, 2, 3, 23, 14149, 115079, 380629, 441569, 486307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_23, pr_14149, pr_115079, pr_380629, pr_441569, pr_486307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_172768293618482115228229856003 : Nat.Prime 172768293618482115228229856003 :=
  lucas_cert 172768293618482115228229856003 2 13 [2, 13, 13, 11491, 1730357, 25707142489064167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_13, pr_11491, pr_1730357, pr_25707142489064167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_251951573867253012259144010843 : Nat.Prime 251951573867253012259144010843 :=
  lucas_cert 251951573867253012259144010843 5 13 [2, 7, 17, 167, 197, 50333, 155291, 4116786248647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_17, pr_167, pr_197, pr_50333, pr_155291, pr_4116786248647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_629288275613239038714753119371 : Nat.Prime 629288275613239038714753119371 :=
  lucas_cert 629288275613239038714753119371 2 13 [2, 3, 5, 58471012932973, 358746578887223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_58471012932973, pr_358746578887223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_895464973551033225159378995609 : Nat.Prime 895464973551033225159378995609 :=
  lucas_cert 895464973551033225159378995609 6 13 [2, 2, 2, 23, 9381319, 518760471203598079123]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_23, pr_9381319, pr_518760471203598079123])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1262459819501720324200409493797 : Nat.Prime 1262459819501720324200409493797 :=
  lucas_cert 1262459819501720324200409493797 2 13 [2, 2, 19, 877, 4013, 14867, 317476714947585913]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_19, pr_877, pr_4013, pr_14867, pr_317476714947585913])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3459220582653043210891821446749 : Nat.Prime 3459220582653043210891821446749 :=
  lucas_cert 3459220582653043210891821446749 2 13 [2, 2, 3, 3, 3, 3, 3, 3, 13, 91253049030627920515242731]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_3, pr_13, pr_91253049030627920515242731])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22481127512575175864234185190299 : Nat.Prime 22481127512575175864234185190299 :=
  lucas_cert 22481127512575175864234185190299 3 14 [2, 3, 3, 37, 211, 569, 16306547, 17241979782471361]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_37, pr_211, pr_569, pr_16306547, pr_17241979782471361])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50834050824100779677306460621499 : Nat.Prime 50834050824100779677306460621499 :=
  lucas_cert 50834050824100779677306460621499 10 14 [2, 3, 11, 11, 47, 151, 316831753783, 31139711994473]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_11, pr_47, pr_151, pr_316831753783, pr_31139711994473])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79290322727268118878058893040747 : Nat.Prime 79290322727268118878058893040747 :=
  lucas_cert 79290322727268118878058893040747 3 14 [2, 3, 3, 7, 629288275613239038714753119371]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_629288275613239038714753119371])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_443986517867884505878629378943727 : Nat.Prime 443986517867884505878629378943727 :=
  lucas_cert 443986517867884505878629378943727 7 14 [2, 13, 41, 79, 5272122424631112473919174709]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_41, pr_79, pr_5272122424631112473919174709])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_603681734184069586580090396931991 : Nat.Prime 603681734184069586580090396931991 :=
  lucas_cert 603681734184069586580090396931991 21 14 [2, 3, 5, 61, 34487, 54631, 195593, 24169109, 37038077]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_61, pr_34487, pr_54631, pr_195593, pr_24169109, pr_37038077])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_950730248890788022133396044477987 : Nat.Prime 950730248890788022133396044477987 :=
  lucas_cert 950730248890788022133396044477987 2 14 [2, 3, 349, 1021, 20407993, 21789867820690116923]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_349, pr_1021, pr_20407993, pr_21789867820690116923])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4377829335516737914555053958986007 : Nat.Prime 4377829335516737914555053958986007 :=
  lucas_cert 4377829335516737914555053958986007 5 14 [2, 3, 47, 253567, 811039, 2293751, 32910082955041]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_47, pr_253567, pr_811039, pr_2293751, pr_32910082955041])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_161135893658601063335775999629882191 : Nat.Prime 161135893658601063335775999629882191 :=
  lucas_cert 161135893658601063335775999629882191 3 15 [2, 3, 5, 7, 59, 337, 19273, 36643, 54645039065690608247]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_59, pr_337, pr_19273, pr_36643, pr_54645039065690608247])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7923871097285295625344647665764672671 : Nat.Prime 7923871097285295625344647665764672671 :=
  lucas_cert 7923871097285295625344647665764672671 11 16 [2, 5, 181, 4377829335516737914555053958986007]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_181, pr_4377829335516737914555053958986007])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13432379353433543444408456973441015269 : Nat.Prime 13432379353433543444408456973441015269 :=
  lucas_cert 13432379353433543444408456973441015269 2 16 [2, 2, 3750113, 895464973551033225159378995609]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3750113, pr_895464973551033225159378995609])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_467795120187583723534280000348743236593 : Nat.Prime 467795120187583723534280000348743236593 :=
  lucas_cert 467795120187583723534280000348743236593 3 17 [2, 2, 2, 2, 229, 27644251, 4618440943201902735074770153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_229, pr_27644251, pr_4618440943201902735074770153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3593875704495823757388199894268773153439 : Nat.Prime 3593875704495823757388199894268773153439 :=
  lucas_cert 3593875704495823757388199894268773153439 7 17 [2, 37, 211, 15516038269, 1390328121389, 10669663641337]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_37, pr_211, pr_15516038269, pr_1390328121389, pr_10669663641337])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5399816500080284464652199703323288138139 : Nat.Prime 5399816500080284464652199703323288138139 :=
  lucas_cert 5399816500080284464652199703323288138139 2 17 [2, 3, 67, 13432379353433543444408456973441015269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_67, pr_13432379353433543444408456973441015269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26537037220992112785174856161239437662001 : Nat.Prime 26537037220992112785174856161239437662001 :=
  lucas_cert 26537037220992112785174856161239437662001 7 17 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 239, 953, 1726913, 230846251579, 1804069779739]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_5, pr_5, pr_239, pr_953, pr_1726913, pr_230846251579, pr_1804069779739])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3115949925222900514664736941746248477210667 : Nat.Prime 3115949925222900514664736941746248477210667 :=
  lucas_cert 3115949925222900514664736941746248477210667 3 18 [2, 3, 3, 3, 241, 11657, 4991226421, 4115149328628111851462027]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_241, pr_11657, pr_4991226421, pr_4115149328628111851462027])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4347868190665879373495950562775707707143803 : Nat.Prime 4347868190665879373495950562775707707143803 :=
  lucas_cert 4347868190665879373495950562775707707143803 5 18 [2, 73, 179, 48094147, 3459220582653043210891821446749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_73, pr_179, pr_48094147, pr_3459220582653043210891821446749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17810163630112624579342811733978085990447907 : Nat.Prime 17810163630112624579342811733978085990447907 :=
  lucas_cert 17810163630112624579342811733978085990447907 5 18 [2, 181, 412987, 27767099, 152963347, 28048204893115722583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_181, pr_412987, pr_27767099, pr_152963347, pr_28048204893115722583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_69982170658265444713117545258712031103399659 : Nat.Prime 69982170658265444713117545258712031103399659 :=
  lucas_cert 69982170658265444713117545258712031103399659 6 19 [2, 227, 4196523667099, 36731771956182287320471535173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_227, pr_4196523667099, pr_36731771956182287320471535173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79638304766856507377778616296087448490695649 : Nat.Prime 79638304766856507377778616296087448490695649 :=
  lucas_cert 79638304766856507377778616296087448490695649 3 19 [2, 2, 2, 2, 2, 11, 37, 167, 211932277, 172768293618482115228229856003]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_11, pr_37, pr_167, pr_211932277, pr_172768293618482115228229856003])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1489459109360039866456940197095433721664951999121 : Nat.Prime 1489459109360039866456940197095433721664951999121 :=
  lucas_cert 1489459109360039866456940197095433721664951999121 19 21 [2, 2, 2, 2, 3, 5, 7, 41, 163, 179, 643, 919, 43399, 1071379, 23262667, 1159540629640123]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_41, pr_163, pr_179, pr_643, pr_919, pr_43399, pr_1071379, pr_23262667, pr_1159540629640123])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4884164093883941177660049098586324302977543600799 : Nat.Prime 4884164093883941177660049098586324302977543600799 :=
  lucas_cert 4884164093883941177660049098586324302977543600799 7 21 [2, 7, 199, 433, 63691, 66863, 950730248890788022133396044477987]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_199, pr_433, pr_63691, pr_66863, pr_950730248890788022133396044477987])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7110008717824458123105014279253754096863768062879 : Nat.Prime 7110008717824458123105014279253754096863768062879 :=
  lucas_cert 7110008717824458123105014279253754096863768062879 7 21 [2, 13, 13, 239, 546214519, 161135893658601063335775999629882191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_13, pr_239, pr_546214519, pr_161135893658601063335775999629882191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62357403192785191176690552862561408838653121833643 : Nat.Prime 62357403192785191176690552862561408838653121833643 :=
  lucas_cert 62357403192785191176690552862561408838653121833643 5 21 [2, 167, 499, 1163, 2657, 155377, 13455809771, 57912614113275649087721]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_167, pr_499, pr_1163, pr_2657, pr_155377, pr_13455809771, pr_57912614113275649087721])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1729586057112292441473210838016372059864829552367799 : Nat.Prime 1729586057112292441473210838016372059864829552367799 :=
  lucas_cert 1729586057112292441473210838016372059864829552367799 3 22 [2, 3, 3, 11, 17, 131, 445789, 1147621, 340721180537, 22502449819483819230971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_17, pr_131, pr_445789, pr_1147621, pr_340721180537, pr_22502449819483819230971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7992177738205979626491506950867720953545660121688631 : Nat.Prime 7992177738205979626491506950867720953545660121688631 :=
  lucas_cert 7992177738205979626491506950867720953545660121688631 7 22 [2, 5, 7, 71, 227, 89343446586991, 79290322727268118878058893040747]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_71, pr_227, pr_89343446586991, pr_79290322727268118878058893040747])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1034256659670386919671632808573550276295685663655123661 : Nat.Prime 1034256659670386919671632808573550276295685663655123661 :=
  lucas_cert 1034256659670386919671632808573550276295685663655123661 2 23 [2, 2, 3, 5, 442699, 7210901, 5399816500080284464652199703323288138139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_442699, pr_7210901, pr_5399816500080284464652199703323288138139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20493495920905043950407650450918171260318303154708405513 : Nat.Prime 20493495920905043950407650450918171260318303154708405513 :=
  lucas_cert 20493495920905043950407650450918171260318303154708405513 3 23 [2, 2, 2, 59, 223, 35809669102252189961563, 5437119521861678005855981879]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_59, pr_223, pr_35809669102252189961563, pr_5437119521861678005855981879])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26828803997912886929710867041891989490486893845712448833 : Nat.Prime 26828803997912886929710867041891989490486893845712448833 :=
  lucas_cert 26828803997912886929710867041891989490486893845712448833 3 24 [2, 2, 2, 2, 2, 2, 197, 433, 1193, 1579, 5875906277, 443986517867884505878629378943727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_197, pr_433, pr_1193, pr_1579, pr_5875906277, pr_443986517867884505878629378943727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_116868129879077600270344856324766260085066532853492178431 : Nat.Prime 116868129879077600270344856324766260085066532853492178431 :=
  lucas_cert 116868129879077600270344856324766260085066532853492178431 11 24 [2, 5, 29, 233, 1729586057112292441473210838016372059864829552367799]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_29, pr_233, pr_1729586057112292441473210838016372059864829552367799])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1046183622564446793972631570534611069350392574077339085483 : Nat.Prime 1046183622564446793972631570534611069350392574077339085483 :=
  lucas_cert 1046183622564446793972631570534611069350392574077339085483 5 24 [2, 11, 31, 191, 2281, 174763, 524287, 420778751, 30327152671, 3011347479614249131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_31, pr_191, pr_2281, pr_174763, pr_524287, pr_420778751, pr_30327152671, pr_3011347479614249131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_267823007376498379256993682056860433753700498963798805883563 : Nat.Prime 267823007376498379256993682056860433753700498963798805883563 :=
  lucas_cert 267823007376498379256993682056860433753700498963798805883563 3 25 [2, 3, 3, 7, 19, 23, 67, 73, 89, 199, 683, 5347, 20857, 153649, 599479, 33057806959, 242099935645987]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_19, pr_23, pr_67, pr_73, pr_89, pr_199, pr_683, pr_5347, pr_20857, pr_153649, pr_599479, pr_33057806959, pr_242099935645987])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15333417141003794339164342447265426158851946182451963484372297 : Nat.Prime 15333417141003794339164342447265426158851946182451963484372297 :=
  lucas_cert 15333417141003794339164342447265426158851946182451963484372297 3 26 [2, 2, 2, 11, 229, 602702831155456667576098259, 1262459819501720324200409493797]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_229, pr_602702831155456667576098259, pr_1262459819501720324200409493797])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_352369374013660139472574531568890678155040563007620742839120913 : Nat.Prime 352369374013660139472574531568890678155040563007620742839120913 :=
  lucas_cert 352369374013660139472574531568890678155040563007620742839120913 15 26 [2, 2, 2, 2, 3, 41, 233, 743, 1034256659670386919671632808573550276295685663655123661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_41, pr_233, pr_743, pr_1034256659670386919671632808573550276295685663655123661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_160619474372352289412737508720216839225805656328990879953332340439 : Nat.Prime 160619474372352289412737508720216839225805656328990879953332340439 :=
  lucas_cert 160619474372352289412737508720216839225805656328990879953332340439 7 28 [2, 241, 21221, 26012211786441160350193369, 603681734184069586580090396931991]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_241, pr_21221, pr_26012211786441160350193369, pr_603681734184069586580090396931991])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  · exact key [3, 18121, 55871, 165799, 2332951, 18717738334417, 7289088383388253664437433, 50834050824100779677306460621499]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_18121, pr_55871, pr_165799, pr_2332951, pr_18717738334417, pr_7289088383388253664437433, pr_50834050824100779677306460621499])
      (by decide +kernel)
  · exact key [3, 15073, 2350291, 852133201, 60726444167, 1654058017289, 2134387368610417, 17751783757817897, 96833299198971305921]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_15073, pr_2350291, pr_852133201, pr_60726444167, pr_1654058017289, pr_2134387368610417, pr_17751783757817897, pr_96833299198971305921])
      (by decide +kernel)
  · exact key [3, 150287, 704161, 110211473, 11281292593, 27669118297, 1023398150341859, 36230454570129675721, 337570547050390415041769]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_150287, pr_704161, pr_110211473, pr_11281292593, pr_27669118297, pr_1023398150341859, pr_36230454570129675721, pr_337570547050390415041769])
      (by decide +kernel)
  · exact key [3, 2349023, 79638304766856507377778616296087448490695649, 62357403192785191176690552862561408838653121833643]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_3, pr_2349023, pr_79638304766856507377778616296087448490695649, pr_62357403192785191176690552862561408838653121833643])
      (by decide +kernel)
  · exact key [3, 347, 4153, 730753, 1505447, 35374479827, 47635010587, 70084436712553223, 155285743288572277679887, 1643464247728189221623609]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_347, pr_4153, pr_730753, pr_1505447, pr_35374479827, pr_47635010587, pr_70084436712553223, pr_155285743288572277679887, pr_1643464247728189221623609])
      (by decide +kernel)
  · exact key [3, 359, 1433, 58745093521, 4347868190665879373495950562775707707143803, 1489459109360039866456940197095433721664951999121]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_359, pr_1433, pr_58745093521, pr_4347868190665879373495950562775707707143803, pr_1489459109360039866456940197095433721664951999121])
      (by decide +kernel)
  · exact key [3, 1811, 43441, 1164193, 7648337, 31675363, 7923871097285295625344647665764672671, 17810163630112624579342811733978085990447907]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_1811, pr_43441, pr_1164193, pr_7648337, pr_31675363, pr_7923871097285295625344647665764672671, pr_17810163630112624579342811733978085990447907])
      (by decide +kernel)
  · exact key [3, 383, 7068569257, 39940132241, 332584516519201, 87274497124602996457, 1046183622564446793972631570534611069350392574077339085483]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_383, pr_7068569257, pr_39940132241, pr_332584516519201, pr_87274497124602996457, pr_1046183622564446793972631570534611069350392574077339085483])
      (by decide +kernel)
  · exact key [3, 6563, 13821503, 35679139, 1871670769, 7455099975844049, 1280761337388845898643, 61654440233248340616559, 14732265321145317331353282383]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_6563, pr_13821503, pr_35679139, pr_1871670769, pr_7455099975844049, pr_1280761337388845898643, pr_61654440233248340616559, pr_14732265321145317331353282383])
      (by decide +kernel)
  · exact key [3, 7487, 197002597249, 1348959352853811313, 251951573867253012259144010843, 26828803997912886929710867041891989490486893845712448833]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_7487, pr_197002597249, pr_1348959352853811313, pr_251951573867253012259144010843, pr_26828803997912886929710867041891989490486893845712448833])
      (by decide +kernel)
  · exact key [3, 164504919713, 4884164093883941177660049098586324302977543600799, 267823007376498379256993682056860433753700498963798805883563]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_3, pr_164504919713, pr_4884164093883941177660049098586324302977543600799, pr_267823007376498379256993682056860433753700498963798805883563])
      (by decide +kernel)
  · exact key [3, 4643, 15193, 9878177, 5344743097, 199061567251, 60272956433838849161, 22481127512575175864234185190299, 3593875704495823757388199894268773153439]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_4643, pr_15193, pr_9878177, pr_5344743097, pr_199061567251, pr_60272956433838849161, pr_22481127512575175864234185190299, pr_3593875704495823757388199894268773153439])
      (by decide +kernel)
  · exact key [3, 18287, 196687, 1466449, 2916841, 219256122131, 1469495262398780123809, 596242599987116128415063, 20493495920905043950407650450918171260318303154708405513]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_18287, pr_196687, pr_1466449, pr_2916841, pr_219256122131, pr_1469495262398780123809, pr_596242599987116128415063, pr_20493495920905043950407650450918171260318303154708405513])
      (by decide +kernel)
  · exact key [3, 297371, 26986333437777017, 3454631579714210387, 69982170658265444713117545258712031103399659, 7992177738205979626491506950867720953545660121688631]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_297371, pr_26986333437777017, pr_3454631579714210387, pr_69982170658265444713117545258712031103399659, pr_7992177738205979626491506950867720953545660121688631])
      (by decide +kernel)
  · exact key [3, 1504073, 18754643, 20492753, 59833457464970183, 467795120187583723534280000348743236593, 15333417141003794339164342447265426158851946182451963484372297]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_1504073, pr_18754643, pr_20492753, pr_59833457464970183, pr_467795120187583723534280000348743236593, pr_15333417141003794339164342447265426158851946182451963484372297])
      (by decide +kernel)
  · exact key [3, 467, 1399, 27961, 135607, 622577, 116868129879077600270344856324766260085066532853492178431, 352369374013660139472574531568890678155040563007620742839120913]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_467, pr_1399, pr_27961, pr_135607, pr_622577, pr_116868129879077600270344856324766260085066532853492178431, pr_352369374013660139472574531568890678155040563007620742839120913])
      (by decide +kernel)
  · exact key [3, 479, 1913, 5737, 176383, 340337, 134000609, 32605142983704221670173899, 26537037220992112785174856161239437662001, 7110008717824458123105014279253754096863768062879]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_479, pr_1913, pr_5737, pr_176383, pr_340337, pr_134000609, pr_32605142983704221670173899, pr_26537037220992112785174856161239437662001, pr_7110008717824458123105014279253754096863768062879])
      (by decide +kernel)
  · exact key [3, 2411, 22000409, 10411181203, 15059828108442641, 3115949925222900514664736941746248477210667, 160619474372352289412737508720216839225805656328990879953332340439]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_2411, pr_22000409, pr_10411181203, pr_15059828108442641, pr_3115949925222900514664736941746248477210667, pr_160619474372352289412737508720216839225805656328990879953332340439])
      (by decide +kernel)

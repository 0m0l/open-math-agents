import OMAReductions.R_oeis_a248588_R1

namespace OMA.P_oeis_a248588_R1_H1

open ArithmeticFunction

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrime1000 (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 31) : d ∈ smallPrimes := by
  have hd2 : 2 ≤ d := hd.two_le
  interval_cases d
  all_goals first | (exact absurd hd (by decide)) | (simp [smallPrimes])

private lemma isPrime1000_sound {v : ℕ} (hv : v ≤ 1000) (h : isPrime1000 v = true) : v.Prime := by
  simp only [isPrime1000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 31 := by nlinarith
  have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geomSum p e + p ^ (e + 1)

private lemma sigma_prime_pow_eq (p : ℕ) (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = geomSum p e := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow hp,
    Finset.sum_map, Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [geomSum]
  | succ e ih =>
    rw [Finset.sum_range_succ, ih, geomSum]

private def evalProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * evalProd rest

private def evalSig : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => geomSum p e * evalSig rest

private def validFact : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest =>
    decide (p ≤ 1000) && isPrime1000 p && decide (1 ≤ e) &&
    rest.all (fun pe => decide (p < pe.1)) && validFact rest

private lemma coprime_evalProd {p : ℕ} (hp : p.Prime) :
    ∀ L : List (ℕ × ℕ), validFact L = true → L.all (fun pe => decide (p < pe.1)) = true →
      Nat.Coprime p (evalProd L)
  | [], _, _ => Nat.coprime_one_right p
  | (q, e) :: rest, hval, hlt => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq] at hval
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hlt
    have hq : q.Prime := isPrime1000_sound hval.1.1.1.1 hval.1.1.1.2
    have hpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
    exact Nat.Coprime.mul_right (hpq.pow_right e) (coprime_evalProd hp rest hval.2 hlt.2)

private lemma evalProd_pos : ∀ L : List (ℕ × ℕ), validFact L = true → 0 < evalProd L
  | [], _ => by simp [evalProd]
  | (p, e) :: rest, hval => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq] at hval
    have hp : p.Prime := isPrime1000_sound hval.1.1.1.1 hval.1.1.1.2
    have h1 : 0 < p ^ e := Nat.pos_of_ne_zero (pow_ne_zero e hp.ne_zero)
    exact Nat.mul_pos h1 (evalProd_pos rest hval.2)

private lemma sigma_evalProd : ∀ L : List (ℕ × ℕ), validFact L = true →
    sigma 1 (evalProd L) = evalSig L
  | [], _ => by simp [evalProd, evalSig]
  | (p, e) :: rest, hval => by
    simp only [validFact, Bool.and_eq_true, decide_eq_true_eq] at hval
    have hp : p.Prime := isPrime1000_sound hval.1.1.1.1 hval.1.1.1.2
    have hcop : Nat.Coprime (p ^ e) (evalProd rest) :=
      (coprime_evalProd hp rest hval.2 hval.1.2).pow_left e
    simp only [evalProd, evalSig]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_prime_pow_eq p hp e, sigma_evalProd rest hval.2]

private def witnesses : List (ℕ × List (ℕ × ℕ)) := [
  (1, [(2, 1)]),
  (2, [(2, 2), (3, 1)]),
  (3, [(2, 2)]),
  (4, [(3, 2)]),
  (5, [(2, 3), (5, 1)]),
  (6, [(2, 1), (3, 1)]),
  (7, [(2, 3)]),
  (8, [(2, 1), (5, 1)]),
  (9, [(3, 1), (5, 1)]),
  (10, [(2, 1), (7, 1)]),
  (11, [(3, 1), (7, 1)]),
  (12, [(2, 4), (7, 1)]),
  (13, [(3, 3)]),
  (14, [(2, 1), (11, 1)]),
  (15, [(2, 4)]),
  (16, [(2, 2), (3, 1)]),
  (17, [(3, 1), (13, 1)]),
  (18, [(17, 2)]),
  (19, [(5, 1), (13, 1)]),
  (20, [(2, 1), (17, 1)]),
  (21, [(2, 1), (3, 2)]),
  (22, [(2, 2), (5, 1)]),
  (23, [(3, 1), (19, 1)]),
  (24, [(2, 2), (3, 1), (5, 1)]),
  (25, [(5, 1), (19, 1)]),
  (26, [(2, 1), (23, 1)]),
  (27, [(3, 1), (23, 1)]),
  (28, [(2, 2), (7, 1)]),
  (29, [(5, 1), (23, 1)]),
  (30, [(2, 5), (3, 1)]),
  (31, [(2, 5)]),
  (32, [(2, 1), (29, 1)]),
  (33, [(3, 2), (5, 1)]),
  (34, [(2, 1), (31, 1)]),
  (35, [(3, 1), (31, 1)]),
  (36, [(2, 3), (3, 1)]),
  (37, [(5, 1), (31, 1)]),
  (38, [(2, 2), (5, 1), (17, 1)]),
  (39, [(7, 1), (31, 1)]),
  (40, [(2, 2), (11, 1)]),
  (41, [(3, 2), (7, 1)]),
  (42, [(2, 1), (3, 1), (5, 1)]),
  (43, [(2, 1), (5, 2)]),
  (44, [(2, 1), (41, 1)]),
  (45, [(3, 1), (41, 1)]),
  (46, [(2, 2), (13, 1)]),
  (47, [(3, 1), (43, 1)]),
  (48, [(2, 2), (3, 1), (17, 1)]),
  (49, [(3, 1), (5, 2)]),
  (50, [(2, 3), (5, 1)]),
  (51, [(3, 1), (47, 1)]),
  (52, [(2, 2), (3, 1), (19, 1)]),
  (53, [(5, 1), (47, 1)]),
  (54, [(2, 1), (3, 1), (7, 1)]),
  (55, [(2, 2), (3, 2)]),
  (56, [(2, 1), (53, 1)]),
  (57, [(3, 2), (11, 1)]),
  (58, [(2, 2), (17, 1)]),
  (59, [(5, 1), (53, 1)]),
  (60, [(2, 3), (3, 1), (5, 1)]),
  (61, [(2, 6), (5, 1)]),
  (62, [(2, 1), (59, 1)]),
  (63, [(2, 6)]),
  (64, [(2, 3), (7, 1)]),
  (65, [(3, 2), (13, 1)]),
  (66, [(2, 1), (3, 3)]),
  (67, [(5, 1), (61, 1)]),
  (68, [(2, 2), (5, 1), (47, 1)]),
  (69, [(7, 1), (61, 1)]),
  (70, [(2, 1), (67, 1)]),
  (71, [(3, 1), (67, 1)]),
  (72, [(2, 3), (3, 1), (7, 1)]),
  (73, [(2, 1), (7, 2)]),
  (74, [(2, 1), (5, 1), (7, 1)]),
  (75, [(3, 1), (71, 1)]),
  (76, [(2, 4), (3, 1)]),
  (77, [(3, 1), (73, 1)]),
  (78, [(2, 1), (3, 1), (11, 1)]),
  (79, [(5, 1), (73, 1)]),
  (80, [(2, 3), (5, 1), (7, 1)]),
  (81, [(3, 1), (7, 2)]),
  (82, [(2, 1), (79, 1)]),
  (83, [(3, 1), (79, 1)]),
  (84, [(2, 3), (3, 3)]),
  (85, [(5, 1), (79, 1)]),
  (86, [(2, 1), (83, 1)]),
  (87, [(3, 1), (5, 1), (7, 1)]),
  (88, [(2, 2), (3, 1), (37, 1)]),
  (89, [(3, 2), (19, 1)]),
  (90, [(2, 1), (3, 1), (13, 1)]),
  (91, [(7, 1), (83, 1)]),
  (92, [(2, 3), (11, 1)]),
  (93, [(2, 2), (3, 2), (5, 1)]),
  (94, [(2, 2), (29, 1)]),
  (95, [(5, 1), (89, 1)]),
  (96, [(2, 3), (3, 1), (11, 1)]),
  (97, [(5, 1), (7, 2)]),
  (98, [(2, 1), (5, 1), (7, 1), (13, 1)]),
  (99, [(2, 1), (3, 2), (53, 1)]),
  (100, [(2, 2), (31, 1)])
]

private def checkAll : Bool :=
  (List.range 101).all fun n =>
    decide (n = 0) ||
      match witnesses.getD (n - 1) (0, []) with
      | (n', L) =>
        decide (n' = n) && validFact L && decide (evalSig L % (evalProd L + n) = 0)

set_option maxRecDepth 4000 in
private lemma checkAll_eq : checkAll = true := by rfl

end OMA.P_oeis_a248588_R1_H1

theorem OMA.solution : OMA.R_oeis_a248588_R1.H1 := by
  intro n hle hpos
  have hchk := OMA.P_oeis_a248588_R1_H1.checkAll_eq
  unfold OMA.P_oeis_a248588_R1_H1.checkAll at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h0 | hok
  · omega
  · cases hget : OMA.P_oeis_a248588_R1_H1.witnesses.getD (n - 1) (0, []) with
    | mk n' L =>
      rw [hget] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨_, hval⟩, hmod⟩ := hok
      refine ⟨OMA.P_oeis_a248588_R1_H1.evalProd L,
        OMA.P_oeis_a248588_R1_H1.evalProd_pos L hval, ?_⟩
      rw [OMA.P_oeis_a248588_R1_H1.sigma_evalProd L hval]
      exact Nat.dvd_of_mod_eq_zero hmod

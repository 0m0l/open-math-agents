import OMAReductions.R_oeis_a236531_R1_H1_R1

-- Step oeis-a236531.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a236531.R1.H1.R1
-- Credit: @JieMing-0625
-- H1 := ∀ n : ℕ, 3 < n → n ≠ 11 → n ≠ 125 → n ≤ 503 → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ (6*k-1).Prime ∧ (6*k+1).Prime ∧ (prime m+2).Prime ∧ (3*prime m-10).Prime
--
-- Proof: a finite certificate table gives one witness (k,m) for each n in range.  Primality of
-- 6*k±1 and of p+2 is checked by reflection through a fast bounded-trial predicate equivalent
-- to `Nat.Prime` below 3600.  The 24 values `prime m` appearing in the certificate are proved
-- by reducing `Nat.count Nat.Prime p` to the same fast predicate and using `Nat.nth_count`.

namespace OMA.A236531H1

open OMA.S_oeis_a236531 OMA.R_oeis_a236531_R1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

/-- Fast bounded-trial predicate, valid for `n ≤ 3600`. -/
private def FastPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all (fun p =>
    !(decide (p * p ≤ n) && decide (n % p = 0)))

private lemma smallPrimes_ge_two : ∀ p ∈ smallPrimes, 2 ≤ p := by decide

private lemma smallPrimes_complete : ∀ p < 61, Nat.Prime p → p ∈ smallPrimes := by decide

private lemma fastPrime_iff {n : ℕ} :
    FastPrime n = true ↔
      2 ≤ n ∧ ∀ p ∈ smallPrimes, p * p ≤ n → n % p ≠ 0 := by
  rw [FastPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, ?_⟩
    intro p hp hpp hzero
    have hb := h p hp
    simp [hpp, hzero] at hb
  · rintro ⟨h2, h⟩
    refine ⟨h2, ?_⟩
    intro p hp
    by_cases hpp : p * p ≤ n
    · have hne : n % p ≠ 0 := h p hp hpp
      simp [hpp, hne]
    · simp [hpp]

private lemma prime_iff_fast {n : ℕ} (hn : n ≤ 3600) :
    Nat.Prime n ↔ FastPrime n = true := by
  rw [fastPrime_iff]
  constructor
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro p hpList hpp hzero
    have hp2 : 2 ≤ p := smallPrimes_ge_two p hpList
    have hdvd : p ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hpn : p = n := (Nat.dvd_prime_two_le hp hp2).mp hdvd
    subst hpn
    nlinarith
  · intro hf
    rw [Nat.prime_def_le_sqrt]
    refine ⟨hf.1, ?_⟩
    intro m hm2 hmle hdvd
    have hmm : m * m ≤ n := (Nat.le_sqrt).mp hmle
    have hm_ne1 : m ≠ 1 := by omega
    obtain ⟨p, hpPrime, hpm⟩ := Nat.exists_prime_and_dvd hm_ne1
    have hpn : p ∣ n := hpm.trans hdvd
    have hp2 : 2 ≤ p := hpPrime.two_le
    have hpm_le : p ≤ m := Nat.le_of_dvd (by omega) hpm
    have hsqrt : Nat.sqrt n ≤ 60 := by
      have h1 : Nat.sqrt n ≤ Nat.sqrt 3600 := Nat.sqrt_le_sqrt hn
      norm_num at h1 ⊢
      exact h1
    have hp61 : p < 61 := by omega
    have hpp : p * p ≤ n := by nlinarith
    have hmem : p ∈ smallPrimes := smallPrimes_complete p hp61 hpPrime
    exact hf.2 p hmem hpp (Nat.mod_eq_zero_of_dvd hpn)

private lemma fast_prime {n : ℕ} (hn : n ≤ 3600) (h : FastPrime n = true) : n.Prime :=
  (prime_iff_fast hn).mpr h

private lemma count_fast_eq (p c : ℕ) (hp : p ≤ 3600)
    (h : Nat.count (fun n => FastPrime n = true) p = c) : Nat.count Nat.Prime p = c := by
  have hcongr : Nat.count Nat.Prime p = Nat.count (fun n => FastPrime n = true) p := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro x hx
    rw [Finset.mem_range] at hx
    exact prime_iff_fast (le_trans hx.le hp)
  rw [hcongr, h]

private def primeTable : List (ℕ × ℕ) := [
  (3, 5),
  (7, 17),
  (57, 269),
  (13, 41),
  (109, 599),
  (28, 107),
  (89, 461),
  (26, 101),
  (116, 641),
  (140, 809),
  (5, 11),
  (69, 347),
  (43, 191),
  (17, 59),
  (104, 569),
  (268, 1721),
  (152, 881),
  (176, 1049),
  (206, 1277),
  (225, 1427),
  (83, 431),
  (201, 1229),
  (215, 1319),
  (458, 3251)
]

set_option maxRecDepth 20000 in
private lemma primeVal_3 : prime 3 = 5 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 5 = 2 := by decide
  have hc : Nat.count Nat.Prime 5 = 2 := count_fast_eq 5 2 (by norm_num) hcnt
  exact rank (q := 5) (i := 2) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_7 : prime 7 = 17 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 17 = 6 := by decide
  have hc : Nat.count Nat.Prime 17 = 6 := count_fast_eq 17 6 (by norm_num) hcnt
  exact rank (q := 17) (i := 6) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_57 : prime 57 = 269 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 269 = 56 := by decide
  have hc : Nat.count Nat.Prime 269 = 56 := count_fast_eq 269 56 (by norm_num) hcnt
  exact rank (q := 269) (i := 56) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_13 : prime 13 = 41 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 41 = 12 := by decide
  have hc : Nat.count Nat.Prime 41 = 12 := count_fast_eq 41 12 (by norm_num) hcnt
  exact rank (q := 41) (i := 12) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_109 : prime 109 = 599 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 599 = 108 := by decide
  have hc : Nat.count Nat.Prime 599 = 108 := count_fast_eq 599 108 (by norm_num) hcnt
  exact rank (q := 599) (i := 108) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_28 : prime 28 = 107 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 107 = 27 := by decide
  have hc : Nat.count Nat.Prime 107 = 27 := count_fast_eq 107 27 (by norm_num) hcnt
  exact rank (q := 107) (i := 27) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_89 : prime 89 = 461 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 461 = 88 := by decide
  have hc : Nat.count Nat.Prime 461 = 88 := count_fast_eq 461 88 (by norm_num) hcnt
  exact rank (q := 461) (i := 88) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_26 : prime 26 = 101 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 101 = 25 := by decide
  have hc : Nat.count Nat.Prime 101 = 25 := count_fast_eq 101 25 (by norm_num) hcnt
  exact rank (q := 101) (i := 25) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_116 : prime 116 = 641 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 641 = 115 := by decide
  have hc : Nat.count Nat.Prime 641 = 115 := count_fast_eq 641 115 (by norm_num) hcnt
  exact rank (q := 641) (i := 115) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_140 : prime 140 = 809 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 809 = 139 := by decide
  have hc : Nat.count Nat.Prime 809 = 139 := count_fast_eq 809 139 (by norm_num) hcnt
  exact rank (q := 809) (i := 139) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_5 : prime 5 = 11 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 11 = 4 := by decide
  have hc : Nat.count Nat.Prime 11 = 4 := count_fast_eq 11 4 (by norm_num) hcnt
  exact rank (q := 11) (i := 4) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_69 : prime 69 = 347 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 347 = 68 := by decide
  have hc : Nat.count Nat.Prime 347 = 68 := count_fast_eq 347 68 (by norm_num) hcnt
  exact rank (q := 347) (i := 68) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_43 : prime 43 = 191 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 191 = 42 := by decide
  have hc : Nat.count Nat.Prime 191 = 42 := count_fast_eq 191 42 (by norm_num) hcnt
  exact rank (q := 191) (i := 42) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_17 : prime 17 = 59 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 59 = 16 := by decide
  have hc : Nat.count Nat.Prime 59 = 16 := count_fast_eq 59 16 (by norm_num) hcnt
  exact rank (q := 59) (i := 16) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_104 : prime 104 = 569 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 569 = 103 := by decide
  have hc : Nat.count Nat.Prime 569 = 103 := count_fast_eq 569 103 (by norm_num) hcnt
  exact rank (q := 569) (i := 103) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_268 : prime 268 = 1721 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 1721 = 267 := by decide
  have hc : Nat.count Nat.Prime 1721 = 267 := count_fast_eq 1721 267 (by norm_num) hcnt
  exact rank (q := 1721) (i := 267) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_152 : prime 152 = 881 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 881 = 151 := by decide
  have hc : Nat.count Nat.Prime 881 = 151 := count_fast_eq 881 151 (by norm_num) hcnt
  exact rank (q := 881) (i := 151) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_176 : prime 176 = 1049 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 1049 = 175 := by decide
  have hc : Nat.count Nat.Prime 1049 = 175 := count_fast_eq 1049 175 (by norm_num) hcnt
  exact rank (q := 1049) (i := 175) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_206 : prime 206 = 1277 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 1277 = 205 := by decide
  have hc : Nat.count Nat.Prime 1277 = 205 := count_fast_eq 1277 205 (by norm_num) hcnt
  exact rank (q := 1277) (i := 205) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_225 : prime 225 = 1427 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 1427 = 224 := by decide
  have hc : Nat.count Nat.Prime 1427 = 224 := count_fast_eq 1427 224 (by norm_num) hcnt
  exact rank (q := 1427) (i := 224) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_83 : prime 83 = 431 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 431 = 82 := by decide
  have hc : Nat.count Nat.Prime 431 = 82 := count_fast_eq 431 82 (by norm_num) hcnt
  exact rank (q := 431) (i := 82) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_201 : prime 201 = 1229 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 1229 = 200 := by decide
  have hc : Nat.count Nat.Prime 1229 = 200 := count_fast_eq 1229 200 (by norm_num) hcnt
  exact rank (q := 1229) (i := 200) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_215 : prime 215 = 1319 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 1319 = 214 := by decide
  have hc : Nat.count Nat.Prime 1319 = 214 := count_fast_eq 1319 214 (by norm_num) hcnt
  exact rank (q := 1319) (i := 214) (by norm_num) hc
set_option maxRecDepth 20000 in
private lemma primeVal_458 : prime 458 = 3251 := by
  have hcnt : Nat.count (fun n => FastPrime n = true) 3251 = 457 := by decide
  have hc : Nat.count Nat.Prime 3251 = 457 := count_fast_eq 3251 457 (by norm_num) hcnt
  exact rank (q := 3251) (i := 457) (by norm_num) hc

private lemma table_sound : ∀ m p, (m, p) ∈ primeTable →
    prime m = p ∧ (p + 2).Prime ∧ (3 * p - 10).Prime := by
  intro m p h
  simp [primeTable] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨primeVal_3, by norm_num, by norm_num⟩
  · exact ⟨primeVal_7, by norm_num, by norm_num⟩
  · exact ⟨primeVal_57, by norm_num, by norm_num⟩
  · exact ⟨primeVal_13, by norm_num, by norm_num⟩
  · exact ⟨primeVal_109, by norm_num, by norm_num⟩
  · exact ⟨primeVal_28, by norm_num, by norm_num⟩
  · exact ⟨primeVal_89, by norm_num, by norm_num⟩
  · exact ⟨primeVal_26, by norm_num, by norm_num⟩
  · exact ⟨primeVal_116, by norm_num, by norm_num⟩
  · exact ⟨primeVal_140, by norm_num, by norm_num⟩
  · exact ⟨primeVal_5, by norm_num, by norm_num⟩
  · exact ⟨primeVal_69, by norm_num, by norm_num⟩
  · exact ⟨primeVal_43, by norm_num, by norm_num⟩
  · exact ⟨primeVal_17, by norm_num, by norm_num⟩
  · exact ⟨primeVal_104, by norm_num, by norm_num⟩
  · exact ⟨primeVal_268, by norm_num, by norm_num⟩
  · exact ⟨primeVal_152, by norm_num, by norm_num⟩
  · exact ⟨primeVal_176, by norm_num, by norm_num⟩
  · exact ⟨primeVal_206, by norm_num, by norm_num⟩
  · exact ⟨primeVal_225, by norm_num, by norm_num⟩
  · exact ⟨primeVal_83, by norm_num, by norm_num⟩
  · exact ⟨primeVal_201, by norm_num, by norm_num⟩
  · exact ⟨primeVal_215, by norm_num, by norm_num⟩
  · exact ⟨primeVal_458, by norm_num, by norm_num⟩

private def cert : List (ℕ × ℕ × ℕ × ℕ) := [
  (4, 1, 3, 5),
  (5, 2, 3, 5),
  (6, 3, 3, 5),
  (7, 2, 5, 11),
  (8, 5, 3, 5),
  (9, 2, 7, 17),
  (10, 7, 3, 5),
  (12, 5, 7, 17),
  (13, 10, 3, 5),
  (14, 7, 7, 17),
  (15, 12, 3, 5),
  (16, 3, 13, 41),
  (17, 10, 7, 17),
  (18, 5, 13, 41),
  (19, 12, 7, 17),
  (20, 17, 3, 5),
  (21, 18, 3, 5),
  (22, 17, 5, 11),
  (23, 10, 13, 41),
  (24, 17, 7, 17),
  (25, 18, 7, 17),
  (26, 23, 3, 5),
  (27, 1, 26, 101),
  (28, 25, 3, 5),
  (29, 1, 28, 107),
  (30, 23, 7, 17),
  (31, 18, 13, 41),
  (32, 25, 7, 17),
  (33, 30, 3, 5),
  (34, 17, 17, 59),
  (35, 32, 3, 5),
  (36, 33, 3, 5),
  (37, 30, 7, 17),
  (38, 25, 13, 41),
  (39, 32, 7, 17),
  (40, 33, 7, 17),
  (41, 38, 3, 5),
  (42, 25, 17, 59),
  (43, 40, 3, 5),
  (44, 18, 26, 101),
  (45, 38, 7, 17),
  (46, 33, 13, 41),
  (47, 40, 7, 17),
  (48, 45, 3, 5),
  (49, 23, 26, 101),
  (50, 47, 3, 5),
  (51, 38, 13, 41),
  (52, 45, 7, 17),
  (53, 40, 13, 41),
  (54, 47, 7, 17),
  (55, 52, 3, 5),
  (56, 30, 26, 101),
  (57, 52, 5, 11),
  (58, 1, 57, 269),
  (59, 52, 7, 17),
  (60, 3, 57, 269),
  (61, 58, 3, 5),
  (62, 5, 57, 269),
  (63, 58, 5, 11),
  (64, 7, 57, 269),
  (65, 58, 7, 17),
  (66, 38, 28, 107),
  (67, 10, 57, 269),
  (68, 40, 28, 107),
  (69, 12, 57, 269),
  (70, 1, 69, 347),
  (71, 58, 13, 41),
  (72, 3, 69, 347),
  (73, 70, 3, 5),
  (74, 17, 57, 269),
  (75, 72, 3, 5),
  (76, 7, 69, 347),
  (77, 70, 7, 17),
  (78, 52, 26, 101),
  (79, 72, 7, 17),
  (80, 77, 3, 5),
  (81, 12, 69, 347),
  (82, 25, 57, 269),
  (83, 70, 13, 41),
  (84, 77, 7, 17),
  (85, 72, 13, 41),
  (86, 58, 28, 107),
  (87, 30, 57, 269),
  (88, 45, 43, 191),
  (89, 32, 57, 269),
  (90, 87, 3, 5),
  (91, 2, 89, 461),
  (92, 3, 89, 461),
  (93, 10, 83, 431),
  (94, 87, 7, 17),
  (95, 38, 57, 269),
  (96, 7, 89, 461),
  (97, 40, 57, 269),
  (98, 95, 3, 5),
  (99, 10, 89, 461),
  (100, 87, 13, 41),
  (101, 12, 89, 461),
  (102, 95, 7, 17),
  (103, 100, 3, 5),
  (104, 47, 57, 269),
  (105, 77, 28, 107),
  (106, 103, 3, 5),
  (107, 100, 7, 17),
  (108, 95, 13, 41),
  (109, 52, 57, 269),
  (110, 107, 3, 5),
  (111, 2, 109, 599),
  (112, 3, 109, 599),
  (113, 110, 3, 5),
  (114, 107, 7, 17),
  (115, 58, 57, 269),
  (116, 103, 13, 41),
  (117, 110, 7, 17),
  (118, 2, 116, 641),
  (119, 10, 109, 599),
  (120, 107, 13, 41),
  (121, 12, 109, 599),
  (122, 33, 89, 461),
  (123, 110, 13, 41),
  (124, 107, 17, 59),
  (126, 17, 109, 599),
  (127, 70, 57, 269),
  (128, 100, 28, 107),
  (129, 72, 57, 269),
  (130, 87, 43, 191),
  (131, 103, 28, 107),
  (132, 23, 109, 599),
  (133, 107, 26, 101),
  (134, 77, 57, 269),
  (135, 107, 28, 107),
  (136, 47, 89, 461),
  (137, 33, 104, 569),
  (138, 135, 3, 5),
  (139, 30, 109, 599),
  (140, 137, 3, 5),
  (141, 138, 3, 5),
  (142, 135, 7, 17),
  (143, 3, 140, 809),
  (144, 137, 7, 17),
  (145, 138, 7, 17),
  (146, 143, 3, 5),
  (147, 38, 109, 599),
  (148, 135, 13, 41),
  (149, 40, 109, 599),
  (150, 147, 3, 5),
  (151, 138, 13, 41),
  (152, 95, 57, 269),
  (153, 110, 43, 191),
  (154, 147, 7, 17),
  (155, 138, 17, 59),
  (156, 143, 13, 41),
  (157, 100, 57, 269),
  (158, 18, 140, 809),
  (159, 70, 89, 461),
  (160, 103, 57, 269),
  (161, 52, 109, 599),
  (162, 58, 104, 569),
  (163, 135, 28, 107),
  (164, 107, 57, 269),
  (165, 137, 28, 107),
  (166, 138, 28, 107),
  (167, 110, 57, 269),
  (168, 52, 116, 641),
  (169, 143, 26, 101),
  (170, 30, 140, 809),
  (171, 143, 28, 107),
  (172, 32, 140, 809),
  (173, 170, 3, 5),
  (174, 58, 116, 641),
  (175, 172, 3, 5),
  (176, 87, 89, 461),
  (177, 170, 7, 17),
  (178, 175, 3, 5),
  (179, 172, 7, 17),
  (180, 177, 3, 5),
  (181, 72, 109, 599),
  (182, 175, 7, 17),
  (183, 170, 13, 41),
  (184, 177, 7, 17),
  (185, 182, 3, 5),
  (186, 77, 109, 599),
  (187, 47, 140, 809),
  (188, 175, 13, 41),
  (189, 182, 7, 17),
  (190, 177, 13, 41),
  (191, 87, 104, 569),
  (192, 135, 57, 269),
  (193, 77, 116, 641),
  (194, 137, 57, 269),
  (195, 192, 3, 5),
  (196, 87, 109, 599),
  (197, 192, 5, 11),
  (198, 170, 28, 107),
  (199, 192, 7, 17),
  (200, 143, 57, 269),
  (201, 175, 26, 101),
  (202, 1, 201, 1229),
  (203, 175, 28, 107),
  (204, 147, 57, 269),
  (205, 192, 13, 41),
  (206, 137, 69, 347),
  (207, 138, 69, 347),
  (208, 205, 3, 5),
  (209, 100, 109, 599),
  (210, 182, 28, 107),
  (211, 95, 116, 641),
  (212, 205, 7, 17),
  (213, 170, 43, 191),
  (214, 110, 104, 569),
  (215, 172, 43, 191),
  (216, 213, 3, 5),
  (217, 77, 140, 809),
  (218, 215, 3, 5),
  (219, 110, 109, 599),
  (220, 217, 3, 5),
  (221, 45, 176, 1049),
  (222, 215, 7, 17),
  (223, 220, 3, 5),
  (224, 217, 7, 17),
  (225, 220, 5, 11),
  (226, 213, 13, 41),
  (227, 220, 7, 17),
  (228, 215, 13, 41),
  (229, 172, 57, 269),
  (230, 217, 13, 41),
  (231, 205, 26, 101),
  (232, 175, 57, 269),
  (233, 220, 13, 41),
  (234, 177, 57, 269),
  (235, 95, 140, 809),
  (236, 147, 89, 461),
  (237, 220, 17, 59),
  (238, 32, 206, 1277),
  (239, 182, 57, 269),
  (240, 100, 140, 809),
  (241, 238, 3, 5),
  (242, 138, 104, 569),
  (243, 215, 28, 107),
  (244, 135, 109, 599),
  (245, 242, 3, 5),
  (246, 137, 109, 599),
  (247, 138, 109, 599),
  (248, 220, 28, 107),
  (249, 242, 7, 17),
  (250, 247, 3, 5),
  (251, 248, 3, 5),
  (252, 143, 109, 599),
  (253, 137, 116, 641),
  (254, 247, 7, 17),
  (255, 248, 7, 17),
  (256, 147, 109, 599),
  (257, 32, 225, 1427),
  (258, 215, 43, 191),
  (259, 170, 89, 461),
  (260, 247, 13, 41),
  (261, 248, 13, 41),
  (262, 205, 57, 269),
  (263, 147, 116, 641),
  (264, 175, 89, 461),
  (265, 248, 17, 59),
  (266, 238, 28, 107),
  (267, 52, 215, 1319),
  (268, 242, 26, 101),
  (269, 1, 268, 1721),
  (270, 213, 57, 269),
  (271, 268, 3, 5),
  (272, 215, 57, 269),
  (273, 270, 3, 5),
  (274, 217, 57, 269),
  (275, 268, 7, 17),
  (276, 248, 28, 107),
  (277, 270, 7, 17),
  (278, 138, 140, 809),
  (279, 170, 109, 599),
  (280, 12, 268, 1721),
  (281, 278, 3, 5),
  (282, 213, 69, 347),
  (283, 270, 13, 41),
  (284, 175, 109, 599),
  (285, 278, 7, 17),
  (286, 283, 3, 5),
  (287, 147, 140, 809),
  (288, 172, 116, 641),
  (289, 220, 69, 347),
  (290, 287, 3, 5),
  (291, 278, 13, 41),
  (292, 287, 5, 11),
  (293, 177, 116, 641),
  (294, 287, 7, 17),
  (295, 238, 57, 269),
  (296, 283, 13, 41),
  (297, 72, 225, 1427),
  (298, 270, 28, 107),
  (299, 242, 57, 269),
  (300, 287, 13, 41),
  (301, 298, 3, 5),
  (302, 213, 89, 461),
  (303, 298, 5, 11),
  (304, 247, 57, 269),
  (305, 298, 7, 17),
  (306, 278, 28, 107),
  (307, 238, 69, 347),
  (308, 192, 116, 641),
  (309, 220, 89, 461),
  (310, 170, 140, 809),
  (311, 298, 13, 41),
  (312, 172, 140, 809),
  (313, 287, 26, 101),
  (314, 205, 109, 599),
  (315, 312, 3, 5),
  (316, 313, 3, 5),
  (317, 177, 140, 809),
  (318, 313, 5, 11),
  (319, 312, 7, 17),
  (320, 313, 7, 17),
  (321, 205, 116, 641),
  (322, 213, 109, 599),
  (323, 147, 176, 1049),
  (324, 215, 109, 599),
  (325, 322, 3, 5),
  (326, 313, 13, 41),
  (327, 270, 57, 269),
  (328, 325, 3, 5),
  (329, 322, 7, 17),
  (330, 325, 5, 11),
  (331, 242, 89, 461),
  (332, 325, 7, 17),
  (333, 217, 116, 641),
  (334, 182, 152, 881),
  (335, 278, 57, 269),
  (336, 333, 3, 5),
  (337, 248, 89, 461),
  (338, 325, 13, 41),
  (339, 313, 26, 101),
  (340, 333, 7, 17),
  (341, 338, 3, 5),
  (342, 325, 17, 59),
  (343, 338, 5, 11),
  (344, 287, 57, 269),
  (345, 338, 7, 17),
  (346, 333, 13, 41),
  (347, 238, 109, 599),
  (348, 322, 26, 101),
  (349, 143, 206, 1277),
  (350, 347, 3, 5),
  (351, 348, 3, 5),
  (352, 347, 5, 11),
  (353, 325, 28, 107),
  (354, 347, 7, 17),
  (355, 352, 3, 5),
  (356, 247, 109, 599),
  (357, 248, 109, 599),
  (358, 355, 3, 5),
  (359, 352, 7, 17),
  (360, 357, 3, 5),
  (361, 348, 13, 41),
  (362, 355, 7, 17),
  (363, 247, 116, 641),
  (364, 357, 7, 17),
  (365, 352, 13, 41),
  (366, 338, 28, 107),
  (367, 278, 89, 461),
  (368, 355, 13, 41),
  (369, 312, 57, 269),
  (370, 313, 57, 269),
  (371, 103, 268, 1721),
  (372, 283, 89, 461),
  (373, 347, 26, 101),
  (374, 348, 26, 101),
  (375, 347, 28, 107),
  (376, 373, 3, 5),
  (377, 268, 109, 599),
  (378, 352, 26, 101),
  (379, 322, 57, 269),
  (380, 373, 7, 17),
  (381, 378, 3, 5),
  (382, 325, 57, 269),
  (383, 355, 28, 107),
  (384, 268, 116, 641),
  (385, 378, 7, 17),
  (386, 373, 13, 41),
  (387, 278, 109, 599),
  (388, 385, 3, 5),
  (389, 213, 176, 1049),
  (390, 333, 57, 269),
  (391, 378, 13, 41),
  (392, 385, 7, 17),
  (393, 390, 3, 5),
  (394, 278, 116, 641),
  (395, 338, 57, 269),
  (396, 287, 109, 599),
  (397, 390, 7, 17),
  (398, 385, 13, 41),
  (399, 373, 26, 101),
  (400, 397, 3, 5),
  (401, 373, 28, 107),
  (402, 313, 89, 461),
  (403, 390, 13, 41),
  (404, 397, 7, 17),
  (405, 348, 57, 269),
  (406, 378, 28, 107),
  (407, 298, 109, 599),
  (408, 268, 140, 809),
  (409, 352, 57, 269),
  (410, 397, 13, 41),
  (411, 322, 89, 461),
  (412, 355, 57, 269),
  (413, 385, 28, 107),
  (414, 357, 57, 269),
  (415, 147, 268, 1721),
  (416, 390, 26, 101),
  (417, 348, 69, 347),
  (418, 390, 28, 107),
  (419, 213, 206, 1277),
  (420, 268, 152, 881),
  (421, 312, 109, 599),
  (422, 313, 109, 599),
  (423, 397, 26, 101),
  (424, 355, 69, 347),
  (425, 397, 28, 107),
  (426, 357, 69, 347),
  (427, 338, 89, 461),
  (428, 425, 3, 5),
  (429, 313, 116, 641),
  (430, 373, 57, 269),
  (431, 322, 109, 599),
  (432, 425, 7, 17),
  (433, 390, 43, 191),
  (434, 325, 109, 599),
  (435, 432, 3, 5),
  (436, 347, 89, 461),
  (437, 348, 89, 461),
  (438, 425, 13, 41),
  (439, 432, 7, 17),
  (440, 397, 43, 191),
  (441, 352, 89, 461),
  (442, 385, 57, 269),
  (443, 175, 268, 1721),
  (444, 355, 89, 461),
  (445, 432, 13, 41),
  (446, 443, 3, 5),
  (447, 390, 57, 269),
  (448, 443, 5, 11),
  (449, 333, 116, 641),
  (450, 443, 7, 17),
  (451, 448, 3, 5),
  (452, 312, 140, 809),
  (453, 425, 28, 107),
  (454, 397, 57, 269),
  (455, 452, 3, 5),
  (456, 443, 13, 41),
  (457, 348, 109, 599),
  (458, 455, 3, 5),
  (459, 452, 7, 17),
  (460, 432, 28, 107),
  (461, 448, 13, 41),
  (462, 455, 7, 17),
  (463, 347, 116, 641),
  (464, 355, 109, 599),
  (465, 452, 13, 41),
  (466, 357, 109, 599),
  (467, 378, 89, 461),
  (468, 465, 3, 5),
  (469, 443, 26, 101),
  (470, 467, 3, 5),
  (471, 443, 28, 107),
  (472, 465, 7, 17),
  (473, 357, 116, 641),
  (474, 467, 7, 17),
  (475, 432, 43, 191),
  (476, 448, 28, 107),
  (477, 373, 104, 569),
  (478, 465, 13, 41),
  (479, 390, 89, 461),
  (480, 467, 13, 41),
  (481, 455, 26, 101),
  (482, 425, 57, 269),
  (483, 455, 28, 107),
  (484, 467, 17, 59),
  (485, 217, 268, 1721),
  (486, 397, 89, 461),
  (487, 378, 109, 599),
  (488, 348, 140, 809),
  (489, 432, 57, 269),
  (490, 338, 152, 881),
  (491, 465, 26, 101),
  (492, 352, 140, 809),
  (493, 465, 28, 107),
  (494, 385, 109, 599),
  (495, 467, 28, 107),
  (496, 38, 458, 3251),
  (497, 357, 140, 809),
  (498, 495, 3, 5),
  (499, 390, 109, 599),
  (500, 443, 57, 269),
  (501, 385, 116, 641),
  (502, 495, 7, 17),
  (503, 500, 3, 5)
]

private def checkEntry (n k m p : ℕ) : Bool :=
  decide (0 < k ∧ 0 < m ∧ n = k + m ∧ k ≤ 500) &&
    (primeTable.any (fun e => decide (e.1 = m ∧ e.2 = p)) &&
      (FastPrime (6 * k - 1) && FastPrime (6 * k + 1)))

private def checkTriple : (ℕ × ℕ × ℕ × ℕ) → Bool
  | (n, k, m, p) => checkEntry n k m p

private lemma entry_sound {n k m p : ℕ} (hchk : checkEntry n k m p = true) :
    0 < k ∧ 0 < m ∧ n = k + m ∧
    prime m = p ∧ (prime m + 2).Prime ∧ (3 * prime m - 10).Prime ∧
    (6 * k - 1).Prime ∧ (6 * k + 1).Prime := by
  unfold checkEntry at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hbase, htab, hfp1, hfp2⟩
  rcases hbase with ⟨hk, hm, hnm, hk500⟩
  obtain ⟨e, hem, hechk⟩ := List.any_eq_true.mp htab
  rcases e with ⟨me, pe⟩
  simp only [decide_eq_true_eq] at hechk
  rcases hechk with ⟨hme, hpe⟩
  subst me
  subst pe
  obtain ⟨hpm, hp2, h3p⟩ := table_sound m p hem
  have hkp1 : (6 * k - 1).Prime := fast_prime (by omega) hfp1
  have hkp2 : (6 * k + 1).Prime := fast_prime (by omega) hfp2
  exact ⟨hk, hm, hnm, hpm, by simpa [hpm] using hp2, by simpa [hpm] using h3p, hkp1, hkp2⟩

private def needed (n : ℕ) : Bool :=
  decide (3 < n ∧ n ≠ 11 ∧ n ≠ 125 ∧ n ≤ 503)

private def coverOne (n : ℕ) : Bool :=
  !needed n || cert.any (fun t => decide (t.1 = n))

set_option maxRecDepth 20000 in
private lemma cert_check :
    cert.all checkTriple = true ∧ (List.range 504).all coverOne = true := by
  constructor <;> decide

end OMA.A236531H1

open OMA.A236531H1

theorem OMA.solution : OMA.R_oeis_a236531_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a236531_R1_H1_R1.H1
  intro n hn3 hn11 hn125 hnle
  have hmem : n ∈ List.range 504 := List.mem_range.mpr (by omega)
  have hneed : needed n = true := by
    unfold needed
    exact _root_.decide_eq_true_eq.mpr ⟨hn3, hn11, hn125, hnle⟩
  have hcover_n := (List.all_eq_true.mp cert_check.2) n hmem
  simp [coverOne, hneed] at hcover_n
  obtain ⟨k, m, p, htm⟩ := hcover_n
  have hct : checkTriple (n, k, m, p) = true :=
    (List.all_eq_true.mp cert_check.1) (n, k, m, p) htm
  have hct' : checkEntry n k m p = true := hct
  obtain ⟨hk, hm, hnm, hpm, hp2, h3p, h6a, h6b⟩ := entry_sound hct'
  exact ⟨k, m, hk, hm, hnm, h6a, h6b, hp2, h3p⟩

import OMAReductions.R_oeis_a221218_R3

open OMA.S_oeis_a221218 (f st b)

private lemma f_prime {p : ℕ} (hp : p.Prime) : f p = p := by
  unfold f
  have hlen : p.primeFactorsList.length = 1 := by
    rw [Nat.primeFactorsList_prime hp, List.length_singleton]
  simp [hlen]

private lemma f_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    f (p * q) = p := by
  unfold f
  have hperm : (p * q).primeFactorsList.Perm (p.primeFactorsList ++ q.primeFactorsList) :=
    Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
  have hlen : (p * q).primeFactorsList.length = 2 := by
    rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp,
      Nat.primeFactorsList_prime hq]
    simp
  have hmin : (p * q).minFac = p := by
    have hle : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
    have hmp : (p * q).minFac.Prime := Nat.minFac_prime (by nlinarith [hp.two_le, hq.two_le])
    have hdvd : (p * q).minFac ∣ p * q := Nat.minFac_dvd (p * q)
    have hge : p ≤ (p * q).minFac := by
      rcases hmp.dvd_mul.mp hdvd with hdp | hdq
      · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hmp hp).mp hdp).symm
      · exact hpq.trans (le_of_eq ((Nat.prime_dvd_prime_iff_eq hmp hq).mp hdq).symm)
    exact le_antisymm hle hge
  simp [hlen, hmin]

private lemma f_three {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    f (a * b * c) = a * b * c := by
  unfold f
  have hlen : 3 ≤ (a * b * c).primeFactorsList.length := by
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hc0 : c ≠ 0 := by omega
    have h1 : (a * b * c).primeFactorsList.length =
        a.primeFactorsList.length + b.primeFactorsList.length + c.primeFactorsList.length := by
      rw [(Nat.perm_primeFactorsList_mul (mul_ne_zero ha0 hb0) hc0).length_eq,
        List.length_append,
        (Nat.perm_primeFactorsList_mul ha0 hb0).length_eq,
        List.length_append]
    have hpos : ∀ x : ℕ, 2 ≤ x → 1 ≤ x.primeFactorsList.length := by
      intro x hx
      have hne : x.primeFactorsList ≠ [] := by
        intro hnil
        have := Nat.prod_primeFactorsList (by omega : x ≠ 0)
        rw [hnil, List.prod_nil] at this
        omega
      exact List.length_pos_of_ne_nil hne
    have := hpos a ha; have := hpos b hb; have := hpos c hc
    omega
  have hne2 : (a * b * c).primeFactorsList.length ≠ 2 := by omega
  simp [hne2]

private noncomputable def stepP (x : ℕ × ℕ) : ℕ × ℕ := (x.2, f (x.1 + x.2))

private lemma st_eq_iter (n m : ℕ) : st n m = stepP^[m] (st n 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

private def Reach (x : ℕ × ℕ) : Prop := ∃ m : ℕ, 570 ≤ (stepP^[m] x).1

private lemma reach_of_ge {a b : ℕ} (h : 570 ≤ a) : Reach (a, b) := ⟨0, h⟩

private lemma reach_step {a b c : ℕ} (hc : f (a + b) = c) (hr : Reach (b, c)) : Reach (a, b) := by
  obtain ⟨m, hm⟩ := hr
  refine ⟨m + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  simpa [stepP, hc] using hm

private lemma nth_prime_succ {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hno : ∀ k : ℕ, p < k → k < q → ¬ k.Prime) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q := by
  have hq_idx : Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
    have hle : Nat.count Nat.Prime p + 1 ≤ Nat.count Nat.Prime q := by
      have h1 : Nat.count Nat.Prime p < Nat.count Nat.Prime q :=
        Nat.count_strict_mono hp hpq
      omega
    have hge : Nat.count Nat.Prime q ≤ Nat.count Nat.Prime p + 1 := by
      have hsub : (Finset.range q).filter Nat.Prime ⊆ (Finset.range (p + 1)).filter Nat.Prime := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        refine ⟨?_, hk.2⟩
        by_contra hgt
        exact hno k (by omega) hk.1 hk.2
      have hc1 : Nat.count Nat.Prime q = ((Finset.range q).filter Nat.Prime).card := Nat.count_eq_card_filter_range _ _
      have hc2 : Nat.count Nat.Prime (p + 1) = ((Finset.range (p + 1)).filter Nat.Prime).card := Nat.count_eq_card_filter_range _ _
      have hc3 : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1 := by
        rw [Nat.count_succ, if_pos hp]
      rw [hc1, ← hc3, hc2]
      exact Finset.card_le_card hsub
    omega
  rw [← hq_idx, Nat.nth_count hq]

private lemma r_570_11 : Reach (570, 11) := reach_of_ge (by decide)
private lemma r_13_570 : Reach (13, 570) := reach_step (c := 11) (by simpa using f_semiprime (p := 11) (q := 53) (by norm_num) (by norm_num) (by norm_num)) r_570_11
private lemma r_557_13 : Reach (557, 13) := reach_step (c := 570) (by simpa using f_three (a := 2) (b := 3) (c := 95) (by norm_num) (by norm_num) (by norm_num)) r_13_570
private lemma r_2_557 : Reach (2, 557) := reach_step (c := 13) (by simpa using f_semiprime (p := 13) (q := 43) (by norm_num) (by norm_num) (by norm_num)) r_557_13
private lemma r_555_2 : Reach (555, 2) := reach_step (c := 557) (by simpa using f_prime (by norm_num : (557).Prime)) r_2_557
private lemma r_343_555 : Reach (343, 555) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 449) (by norm_num) (by norm_num) (by norm_num)) r_555_2
private lemma r_212_343 : Reach (212, 343) := reach_step (c := 555) (by simpa using f_three (a := 3) (b := 5) (c := 37) (by norm_num) (by norm_num) (by norm_num)) r_343_555
private lemma r_131_212 : Reach (131, 212) := reach_step (c := 343) (by simpa using f_three (a := 7) (b := 7) (c := 7) (by norm_num) (by norm_num) (by norm_num)) r_212_343
private lemma r_81_131 : Reach (81, 131) := reach_step (c := 212) (by simpa using f_three (a := 2) (b := 2) (c := 53) (by norm_num) (by norm_num) (by norm_num)) r_131_212
private lemma r_50_81 : Reach (50, 81) := reach_step (c := 131) (by simpa using f_prime (by norm_num : (131).Prime)) r_81_131
private lemma r_31_50 : Reach (31, 50) := reach_step (c := 81) (by simpa using f_three (a := 3) (b := 3) (c := 9) (by norm_num) (by norm_num) (by norm_num)) r_50_81
private lemma r_19_31 : Reach (19, 31) := reach_step (c := 50) (by simpa using f_three (a := 2) (b := 5) (c := 5) (by norm_num) (by norm_num) (by norm_num)) r_31_50
private lemma r_12_19 : Reach (12, 19) := reach_step (c := 31) (by simpa using f_prime (by norm_num : (31).Prime)) r_19_31
private lemma r_7_12 : Reach (7, 12) := reach_step (c := 19) (by simpa using f_prime (by norm_num : (19).Prime)) r_12_19
private lemma r_5_7 : Reach (5, 7) := reach_step (c := 12) (by simpa using f_three (a := 2) (b := 2) (c := 3) (by norm_num) (by norm_num) (by norm_num)) r_7_12
private lemma r_2_5 : Reach (2, 5) := reach_step (c := 7) (by simpa using f_prime (by norm_num : (7).Prime)) r_5_7
private lemma r_53_2 : Reach (53, 2) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 11) (by norm_num) (by norm_num) (by norm_num)) r_2_5
private lemma r_29_53 : Reach (29, 53) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 41) (by norm_num) (by norm_num) (by norm_num)) r_53_2
private lemma r_24_29 : Reach (24, 29) := reach_step (c := 53) (by simpa using f_prime (by norm_num : (53).Prime)) r_29_53
private lemma r_5_24 : Reach (5, 24) := reach_step (c := 29) (by simpa using f_prime (by norm_num : (29).Prime)) r_24_29
private lemma r_19_5 : Reach (19, 5) := reach_step (c := 24) (by simpa using f_three (a := 2) (b := 2) (c := 6) (by norm_num) (by norm_num) (by norm_num)) r_5_24
private lemma r_16_19 : Reach (16, 19) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 7) (by norm_num) (by norm_num) (by norm_num)) r_19_5
private lemma r_3_16 : Reach (3, 16) := reach_step (c := 19) (by simpa using f_prime (by norm_num : (19).Prime)) r_16_19
private lemma r_13_3 : Reach (13, 3) := reach_step (c := 16) (by simpa using f_three (a := 2) (b := 2) (c := 4) (by norm_num) (by norm_num) (by norm_num)) r_3_16
private lemma r_8_13 : Reach (8, 13) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num)) r_13_3
private lemma r_5_8 : Reach (5, 8) := reach_step (c := 13) (by simpa using f_prime (by norm_num : (13).Prime)) r_8_13
private lemma r_3_5 : Reach (3, 5) := reach_step (c := 8) (by simpa using f_three (a := 2) (b := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num)) r_5_8
private lemma r_2_3 : Reach (2, 3) := reach_step (c := 5) (by simpa using f_prime (by norm_num : (5).Prime)) r_3_5
private lemma r_164_13 : Reach (164, 13) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 59) (by norm_num) (by norm_num) (by norm_num)) r_13_3
private lemma r_83_164 : Reach (83, 164) := reach_step (c := 13) (by simpa using f_semiprime (p := 13) (q := 19) (by norm_num) (by norm_num) (by norm_num)) r_164_13
private lemma r_81_83 : Reach (81, 83) := reach_step (c := 164) (by simpa using f_three (a := 2) (b := 2) (c := 41) (by norm_num) (by norm_num) (by norm_num)) r_83_164
private lemma r_2_81 : Reach (2, 81) := reach_step (c := 83) (by simpa using f_prime (by norm_num : (83).Prime)) r_81_83
private lemma r_79_2 : Reach (79, 2) := reach_step (c := 81) (by simpa using f_three (a := 3) (b := 3) (c := 9) (by norm_num) (by norm_num) (by norm_num)) r_2_81
private lemma r_3_79 : Reach (3, 79) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 41) (by norm_num) (by norm_num) (by norm_num)) r_79_2
private lemma r_76_3 : Reach (76, 3) := reach_step (c := 79) (by simpa using f_prime (by norm_num : (79).Prime)) r_3_79
private lemma r_47_76 : Reach (47, 76) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 41) (by norm_num) (by norm_num) (by norm_num)) r_76_3
private lemma r_29_47 : Reach (29, 47) := reach_step (c := 76) (by simpa using f_three (a := 2) (b := 2) (c := 19) (by norm_num) (by norm_num) (by norm_num)) r_47_76
private lemma r_18_29 : Reach (18, 29) := reach_step (c := 47) (by simpa using f_prime (by norm_num : (47).Prime)) r_29_47
private lemma r_11_18 : Reach (11, 18) := reach_step (c := 29) (by simpa using f_prime (by norm_num : (29).Prime)) r_18_29
private lemma r_7_11 : Reach (7, 11) := reach_step (c := 18) (by simpa using f_three (a := 2) (b := 3) (c := 3) (by norm_num) (by norm_num) (by norm_num)) r_11_18
private lemma r_897_31 : Reach (897, 31) := reach_of_ge (by decide)
private lemma r_560_897 : Reach (560, 897) := reach_step (c := 31) (by simpa using f_semiprime (p := 31) (q := 47) (by norm_num) (by norm_num) (by norm_num)) r_897_31
private lemma r_337_560 : Reach (337, 560) := reach_step (c := 897) (by simpa using f_three (a := 3) (b := 13) (c := 23) (by norm_num) (by norm_num) (by norm_num)) r_560_897
private lemma r_223_337 : Reach (223, 337) := reach_step (c := 560) (by simpa using f_three (a := 2) (b := 2) (c := 140) (by norm_num) (by norm_num) (by norm_num)) r_337_560
private lemma r_114_223 : Reach (114, 223) := reach_step (c := 337) (by simpa using f_prime (by norm_num : (337).Prime)) r_223_337
private lemma r_109_114 : Reach (109, 114) := reach_step (c := 223) (by simpa using f_prime (by norm_num : (223).Prime)) r_114_223
private lemma r_5_109 : Reach (5, 109) := reach_step (c := 114) (by simpa using f_three (a := 2) (b := 3) (c := 19) (by norm_num) (by norm_num) (by norm_num)) r_109_114
private lemma r_104_5 : Reach (104, 5) := reach_step (c := 109) (by simpa using f_prime (by norm_num : (109).Prime)) r_5_109
private lemma r_101_104 : Reach (101, 104) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 41) (by norm_num) (by norm_num) (by norm_num)) r_104_5
private lemma r_3_101 : Reach (3, 101) := reach_step (c := 104) (by simpa using f_three (a := 2) (b := 2) (c := 26) (by norm_num) (by norm_num) (by norm_num)) r_101_104
private lemma r_98_3 : Reach (98, 3) := reach_step (c := 101) (by simpa using f_prime (by norm_num : (101).Prime)) r_3_101
private lemma r_61_98 : Reach (61, 98) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 53) (by norm_num) (by norm_num) (by norm_num)) r_98_3
private lemma r_37_61 : Reach (37, 61) := reach_step (c := 98) (by simpa using f_three (a := 2) (b := 7) (c := 7) (by norm_num) (by norm_num) (by norm_num)) r_61_98
private lemma r_24_37 : Reach (24, 37) := reach_step (c := 61) (by simpa using f_prime (by norm_num : (61).Prime)) r_37_61
private lemma r_13_24 : Reach (13, 24) := reach_step (c := 37) (by simpa using f_prime (by norm_num : (37).Prime)) r_24_37
private lemma r_11_13 : Reach (11, 13) := reach_step (c := 24) (by simpa using f_three (a := 2) (b := 2) (c := 6) (by norm_num) (by norm_num) (by norm_num)) r_13_24
private lemma r_711_1070 : Reach (711, 1070) := reach_of_ge (by decide)
private lemma r_359_711 : Reach (359, 711) := reach_step (c := 1070) (by simpa using f_three (a := 2) (b := 5) (c := 107) (by norm_num) (by norm_num) (by norm_num)) r_711_1070
private lemma r_352_359 : Reach (352, 359) := reach_step (c := 711) (by simpa using f_three (a := 3) (b := 3) (c := 79) (by norm_num) (by norm_num) (by norm_num)) r_359_711
private lemma r_7_352 : Reach (7, 352) := reach_step (c := 359) (by simpa using f_prime (by norm_num : (359).Prime)) r_352_359
private lemma r_345_7 : Reach (345, 7) := reach_step (c := 352) (by simpa using f_three (a := 2) (b := 2) (c := 88) (by norm_num) (by norm_num) (by norm_num)) r_7_352
private lemma r_208_345 : Reach (208, 345) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 79) (by norm_num) (by norm_num) (by norm_num)) r_345_7
private lemma r_137_208 : Reach (137, 208) := reach_step (c := 345) (by simpa using f_three (a := 3) (b := 5) (c := 23) (by norm_num) (by norm_num) (by norm_num)) r_208_345
private lemma r_71_137 : Reach (71, 137) := reach_step (c := 208) (by simpa using f_three (a := 2) (b := 2) (c := 52) (by norm_num) (by norm_num) (by norm_num)) r_137_208
private lemma r_66_71 : Reach (66, 71) := reach_step (c := 137) (by simpa using f_prime (by norm_num : (137).Prime)) r_71_137
private lemma r_5_66 : Reach (5, 66) := reach_step (c := 71) (by simpa using f_prime (by norm_num : (71).Prime)) r_66_71
private lemma r_61_5 : Reach (61, 5) := reach_step (c := 66) (by simpa using f_three (a := 2) (b := 3) (c := 11) (by norm_num) (by norm_num) (by norm_num)) r_5_66
private lemma r_54_61 : Reach (54, 61) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 23) (by norm_num) (by norm_num) (by norm_num)) r_61_5
private lemma r_7_54 : Reach (7, 54) := reach_step (c := 61) (by simpa using f_prime (by norm_num : (61).Prime)) r_54_61
private lemma r_47_7 : Reach (47, 7) := reach_step (c := 54) (by simpa using f_three (a := 2) (b := 3) (c := 9) (by norm_num) (by norm_num) (by norm_num)) r_7_54
private lemma r_30_47 : Reach (30, 47) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 11) (by norm_num) (by norm_num) (by norm_num)) r_47_7
private lemma r_17_30 : Reach (17, 30) := reach_step (c := 47) (by simpa using f_prime (by norm_num : (47).Prime)) r_30_47
private lemma r_13_17 : Reach (13, 17) := reach_step (c := 30) (by simpa using f_three (a := 2) (b := 3) (c := 5) (by norm_num) (by norm_num) (by norm_num)) r_17_30
private lemma r_3_2 : Reach (3, 2) := reach_step (c := 5) (by simpa using f_prime (by norm_num : (5).Prime)) r_2_5
private lemma r_31_3 : Reach (31, 3) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 17) (by norm_num) (by norm_num) (by norm_num)) r_3_2
private lemma r_2_31 : Reach (2, 31) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 11) (by norm_num) (by norm_num) (by norm_num)) r_31_3
private lemma r_29_2 : Reach (29, 2) := reach_step (c := 31) (by simpa using f_prime (by norm_num : (31).Prime)) r_2_31
private lemma r_17_29 : Reach (17, 29) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 23) (by norm_num) (by norm_num) (by norm_num)) r_29_2
private lemma r_12_17 : Reach (12, 17) := reach_step (c := 29) (by simpa using f_prime (by norm_num : (29).Prime)) r_17_29
private lemma r_5_12 : Reach (5, 12) := reach_step (c := 17) (by simpa using f_prime (by norm_num : (17).Prime)) r_12_17
private lemma r_7_5 : Reach (7, 5) := reach_step (c := 12) (by simpa using f_three (a := 2) (b := 2) (c := 3) (by norm_num) (by norm_num) (by norm_num)) r_5_12
private lemma r_88_7 : Reach (88, 7) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 19) (by norm_num) (by norm_num) (by norm_num)) r_7_5
private lemma r_45_88 : Reach (45, 88) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 19) (by norm_num) (by norm_num) (by norm_num)) r_88_7
private lemma r_43_45 : Reach (43, 45) := reach_step (c := 88) (by simpa using f_three (a := 2) (b := 2) (c := 22) (by norm_num) (by norm_num) (by norm_num)) r_45_88
private lemma r_2_43 : Reach (2, 43) := reach_step (c := 45) (by simpa using f_three (a := 3) (b := 3) (c := 5) (by norm_num) (by norm_num) (by norm_num)) r_43_45
private lemma r_41_2 : Reach (41, 2) := reach_step (c := 43) (by simpa using f_prime (by norm_num : (43).Prime)) r_2_43
private lemma r_5_41 : Reach (5, 41) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 23) (by norm_num) (by norm_num) (by norm_num)) r_41_2
private lemma r_36_5 : Reach (36, 5) := reach_step (c := 41) (by simpa using f_prime (by norm_num : (41).Prime)) r_5_41
private lemma r_19_36 : Reach (19, 36) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 11) (by norm_num) (by norm_num) (by norm_num)) r_36_5
private lemma r_17_19 : Reach (17, 19) := reach_step (c := 36) (by simpa using f_three (a := 2) (b := 2) (c := 9) (by norm_num) (by norm_num) (by norm_num)) r_19_36
private lemma r_651_1052 : Reach (651, 1052) := reach_of_ge (by decide)
private lemma r_401_651 : Reach (401, 651) := reach_step (c := 1052) (by simpa using f_three (a := 2) (b := 2) (c := 263) (by norm_num) (by norm_num) (by norm_num)) r_651_1052
private lemma r_250_401 : Reach (250, 401) := reach_step (c := 651) (by simpa using f_three (a := 3) (b := 7) (c := 31) (by norm_num) (by norm_num) (by norm_num)) r_401_651
private lemma r_151_250 : Reach (151, 250) := reach_step (c := 401) (by simpa using f_prime (by norm_num : (401).Prime)) r_250_401
private lemma r_99_151 : Reach (99, 151) := reach_step (c := 250) (by simpa using f_three (a := 2) (b := 5) (c := 25) (by norm_num) (by norm_num) (by norm_num)) r_151_250
private lemma r_52_99 : Reach (52, 99) := reach_step (c := 151) (by simpa using f_prime (by norm_num : (151).Prime)) r_99_151
private lemma r_47_52 : Reach (47, 52) := reach_step (c := 99) (by simpa using f_three (a := 3) (b := 3) (c := 11) (by norm_num) (by norm_num) (by norm_num)) r_52_99
private lemma r_5_47 : Reach (5, 47) := reach_step (c := 52) (by simpa using f_three (a := 2) (b := 2) (c := 13) (by norm_num) (by norm_num) (by norm_num)) r_47_52
private lemma r_42_5 : Reach (42, 5) := reach_step (c := 47) (by simpa using f_prime (by norm_num : (47).Prime)) r_5_47
private lemma r_23_42 : Reach (23, 42) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 13) (by norm_num) (by norm_num) (by norm_num)) r_42_5
private lemma r_19_23 : Reach (19, 23) := reach_step (c := 42) (by simpa using f_three (a := 2) (b := 3) (c := 7) (by norm_num) (by norm_num) (by norm_num)) r_23_42
private lemma r_7_3 : Reach (7, 3) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num)) r_3_2
private lemma r_2_7 : Reach (2, 7) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 3) (by norm_num) (by norm_num) (by norm_num)) r_7_3
private lemma r_425_2 : Reach (425, 2) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 61) (by norm_num) (by norm_num) (by norm_num)) r_2_7
private lemma r_281_425 : Reach (281, 425) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 353) (by norm_num) (by norm_num) (by norm_num)) r_425_2
private lemma r_144_281 : Reach (144, 281) := reach_step (c := 425) (by simpa using f_three (a := 5) (b := 5) (c := 17) (by norm_num) (by norm_num) (by norm_num)) r_281_425
private lemma r_137_144 : Reach (137, 144) := reach_step (c := 281) (by simpa using f_prime (by norm_num : (281).Prime)) r_144_281
private lemma r_7_137 : Reach (7, 137) := reach_step (c := 144) (by simpa using f_three (a := 2) (b := 2) (c := 36) (by norm_num) (by norm_num) (by norm_num)) r_137_144
private lemma r_130_7 : Reach (130, 7) := reach_step (c := 137) (by simpa using f_prime (by norm_num : (137).Prime)) r_7_137
private lemma r_3_130 : Reach (3, 130) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 19) (by norm_num) (by norm_num) (by norm_num)) r_130_7
private lemma r_127_3 : Reach (127, 3) := reach_step (c := 130) (by simpa using f_three (a := 2) (b := 5) (c := 13) (by norm_num) (by norm_num) (by norm_num)) r_3_130
private lemma r_2_127 : Reach (2, 127) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 43) (by norm_num) (by norm_num) (by norm_num)) r_127_3
private lemma r_125_2 : Reach (125, 2) := reach_step (c := 127) (by simpa using f_prime (by norm_num : (127).Prime)) r_2_127
private lemma r_81_125 : Reach (81, 125) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 103) (by norm_num) (by norm_num) (by norm_num)) r_125_2
private lemma r_44_81 : Reach (44, 81) := reach_step (c := 125) (by simpa using f_three (a := 5) (b := 5) (c := 5) (by norm_num) (by norm_num) (by norm_num)) r_81_125
private lemma r_37_44 : Reach (37, 44) := reach_step (c := 81) (by simpa using f_three (a := 3) (b := 3) (c := 9) (by norm_num) (by norm_num) (by norm_num)) r_44_81
private lemma r_7_37 : Reach (7, 37) := reach_step (c := 44) (by simpa using f_three (a := 2) (b := 2) (c := 11) (by norm_num) (by norm_num) (by norm_num)) r_37_44
private lemma r_30_7 : Reach (30, 7) := reach_step (c := 37) (by simpa using f_prime (by norm_num : (37).Prime)) r_7_37
private lemma r_19_30 : Reach (19, 30) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 7) (by norm_num) (by norm_num) (by norm_num)) r_30_7
private lemma r_11_19 : Reach (11, 19) := reach_step (c := 30) (by simpa using f_three (a := 2) (b := 3) (c := 5) (by norm_num) (by norm_num) (by norm_num)) r_19_30
private lemma r_8_11 : Reach (8, 11) := reach_step (c := 19) (by simpa using f_prime (by norm_num : (19).Prime)) r_11_19
private lemma r_3_8 : Reach (3, 8) := reach_step (c := 11) (by simpa using f_prime (by norm_num : (11).Prime)) r_8_11
private lemma r_5_3 : Reach (5, 3) := reach_step (c := 8) (by simpa using f_three (a := 2) (b := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num)) r_3_8
private lemma r_88_5 : Reach (88, 5) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 31) (by norm_num) (by norm_num) (by norm_num)) r_5_3
private lemma r_7_88 : Reach (7, 88) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 19) (by norm_num) (by norm_num) (by norm_num)) r_88_5
private lemma r_81_7 : Reach (81, 7) := reach_step (c := 88) (by simpa using f_three (a := 2) (b := 2) (c := 22) (by norm_num) (by norm_num) (by norm_num)) r_7_88
private lemma r_52_81 : Reach (52, 81) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 19) (by norm_num) (by norm_num) (by norm_num)) r_81_7
private lemma r_29_52 : Reach (29, 52) := reach_step (c := 81) (by simpa using f_three (a := 3) (b := 3) (c := 9) (by norm_num) (by norm_num) (by norm_num)) r_52_81
private lemma r_23_29 : Reach (23, 29) := reach_step (c := 52) (by simpa using f_three (a := 2) (b := 2) (c := 13) (by norm_num) (by norm_num) (by norm_num)) r_29_52
private lemma r_67_2 : Reach (67, 2) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 23) (by norm_num) (by norm_num) (by norm_num)) r_2_3
private lemma r_7_67 : Reach (7, 67) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 37) (by norm_num) (by norm_num) (by norm_num)) r_67_2
private lemma r_60_7 : Reach (60, 7) := reach_step (c := 67) (by simpa using f_prime (by norm_num : (67).Prime)) r_7_67
private lemma r_31_60 : Reach (31, 60) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 13) (by norm_num) (by norm_num) (by norm_num)) r_60_7
private lemma r_29_31 : Reach (29, 31) := reach_step (c := 60) (by simpa using f_three (a := 2) (b := 2) (c := 15) (by norm_num) (by norm_num) (by norm_num)) r_31_60
private lemma r_175_3 : Reach (175, 3) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 89) (by norm_num) (by norm_num) (by norm_num)) r_3_2
private lemma r_2_175 : Reach (2, 175) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 59) (by norm_num) (by norm_num) (by norm_num)) r_175_3
private lemma r_173_2 : Reach (173, 2) := reach_step (c := 175) (by simpa using f_three (a := 5) (b := 5) (c := 7) (by norm_num) (by norm_num) (by norm_num)) r_2_175
private lemma r_105_173 : Reach (105, 173) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 139) (by norm_num) (by norm_num) (by norm_num)) r_173_2
private lemma r_68_105 : Reach (68, 105) := reach_step (c := 173) (by simpa using f_prime (by norm_num : (173).Prime)) r_105_173
private lemma r_37_68 : Reach (37, 68) := reach_step (c := 105) (by simpa using f_three (a := 3) (b := 5) (c := 7) (by norm_num) (by norm_num) (by norm_num)) r_68_105
private lemma r_31_37 : Reach (31, 37) := reach_step (c := 68) (by simpa using f_three (a := 2) (b := 2) (c := 17) (by norm_num) (by norm_num) (by norm_num)) r_37_68
private lemma r_78_7 : Reach (78, 7) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 17) (by norm_num) (by norm_num) (by norm_num)) r_7_5
private lemma r_41_78 : Reach (41, 78) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 17) (by norm_num) (by norm_num) (by norm_num)) r_78_7
private lemma r_37_41 : Reach (37, 41) := reach_step (c := 78) (by simpa using f_three (a := 2) (b := 3) (c := 13) (by norm_num) (by norm_num) (by norm_num)) r_41_78
private lemma r_887_1436 : Reach (887, 1436) := reach_of_ge (by decide)
private lemma r_549_887 : Reach (549, 887) := reach_step (c := 1436) (by simpa using f_three (a := 2) (b := 2) (c := 359) (by norm_num) (by norm_num) (by norm_num)) r_887_1436
private lemma r_338_549 : Reach (338, 549) := reach_step (c := 887) (by simpa using f_prime (by norm_num : (887).Prime)) r_549_887
private lemma r_211_338 : Reach (211, 338) := reach_step (c := 549) (by simpa using f_three (a := 3) (b := 3) (c := 61) (by norm_num) (by norm_num) (by norm_num)) r_338_549
private lemma r_127_211 : Reach (127, 211) := reach_step (c := 338) (by simpa using f_three (a := 2) (b := 13) (c := 13) (by norm_num) (by norm_num) (by norm_num)) r_211_338
private lemma r_84_127 : Reach (84, 127) := reach_step (c := 211) (by simpa using f_prime (by norm_num : (211).Prime)) r_127_211
private lemma r_43_84 : Reach (43, 84) := reach_step (c := 127) (by simpa using f_prime (by norm_num : (127).Prime)) r_84_127
private lemma r_41_43 : Reach (41, 43) := reach_step (c := 84) (by simpa using f_three (a := 2) (b := 2) (c := 21) (by norm_num) (by norm_num) (by norm_num)) r_43_84
private lemma r_11_3 : Reach (11, 3) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num)) r_3_2
private lemma r_370_11 : Reach (370, 11) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 127) (by norm_num) (by norm_num) (by norm_num)) r_11_3
private lemma r_367_370 : Reach (367, 370) := reach_step (c := 11) (by simpa using f_semiprime (p := 11) (q := 67) (by norm_num) (by norm_num) (by norm_num)) r_370_11
private lemma r_3_367 : Reach (3, 367) := reach_step (c := 370) (by simpa using f_three (a := 2) (b := 5) (c := 37) (by norm_num) (by norm_num) (by norm_num)) r_367_370
private lemma r_364_3 : Reach (364, 3) := reach_step (c := 367) (by simpa using f_prime (by norm_num : (367).Prime)) r_3_367
private lemma r_227_364 : Reach (227, 364) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 197) (by norm_num) (by norm_num) (by norm_num)) r_364_3
private lemma r_137_227 : Reach (137, 227) := reach_step (c := 364) (by simpa using f_three (a := 2) (b := 2) (c := 91) (by norm_num) (by norm_num) (by norm_num)) r_227_364
private lemma r_90_137 : Reach (90, 137) := reach_step (c := 227) (by simpa using f_prime (by norm_num : (227).Prime)) r_137_227
private lemma r_47_90 : Reach (47, 90) := reach_step (c := 137) (by simpa using f_prime (by norm_num : (137).Prime)) r_90_137
private lemma r_43_47 : Reach (43, 47) := reach_step (c := 90) (by simpa using f_three (a := 2) (b := 3) (c := 15) (by norm_num) (by norm_num) (by norm_num)) r_47_90
private lemma r_164_175 : Reach (164, 175) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 113) (by norm_num) (by norm_num) (by norm_num)) r_175_3
private lemma r_11_164 : Reach (11, 164) := reach_step (c := 175) (by simpa using f_three (a := 5) (b := 5) (c := 7) (by norm_num) (by norm_num) (by norm_num)) r_164_175
private lemma r_153_11 : Reach (153, 11) := reach_step (c := 164) (by simpa using f_three (a := 2) (b := 2) (c := 41) (by norm_num) (by norm_num) (by norm_num)) r_11_164
private lemma r_100_153 : Reach (100, 153) := reach_step (c := 11) (by simpa using f_semiprime (p := 11) (q := 23) (by norm_num) (by norm_num) (by norm_num)) r_153_11
private lemma r_53_100 : Reach (53, 100) := reach_step (c := 153) (by simpa using f_three (a := 3) (b := 3) (c := 17) (by norm_num) (by norm_num) (by norm_num)) r_100_153
private lemma r_47_53 : Reach (47, 53) := reach_step (c := 100) (by simpa using f_three (a := 2) (b := 2) (c := 25) (by norm_num) (by norm_num) (by norm_num)) r_53_100
private lemma r_13_2 : Reach (13, 2) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num)) r_2_3
private lemma r_105_13 : Reach (105, 13) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 59) (by norm_num) (by norm_num) (by norm_num)) r_13_2
private lemma r_64_105 : Reach (64, 105) := reach_step (c := 13) (by simpa using f_semiprime (p := 13) (q := 13) (by norm_num) (by norm_num) (by norm_num)) r_105_13
private lemma r_41_64 : Reach (41, 64) := reach_step (c := 105) (by simpa using f_three (a := 3) (b := 5) (c := 7) (by norm_num) (by norm_num) (by norm_num)) r_64_105
private lemma r_23_41 : Reach (23, 41) := reach_step (c := 64) (by simpa using f_three (a := 2) (b := 2) (c := 16) (by norm_num) (by norm_num) (by norm_num)) r_41_64
private lemma r_18_23 : Reach (18, 23) := reach_step (c := 41) (by simpa using f_prime (by norm_num : (41).Prime)) r_23_41
private lemma r_5_18 : Reach (5, 18) := reach_step (c := 23) (by simpa using f_prime (by norm_num : (23).Prime)) r_18_23
private lemma r_13_5 : Reach (13, 5) := reach_step (c := 18) (by simpa using f_three (a := 2) (b := 3) (c := 3) (by norm_num) (by norm_num) (by norm_num)) r_5_18
private lemma r_292_13 : Reach (292, 13) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 61) (by norm_num) (by norm_num) (by norm_num)) r_13_5
private lemma r_7_292 : Reach (7, 292) := reach_step (c := 13) (by simpa using f_semiprime (p := 13) (q := 23) (by norm_num) (by norm_num) (by norm_num)) r_292_13
private lemma r_285_7 : Reach (285, 7) := reach_step (c := 292) (by simpa using f_three (a := 2) (b := 2) (c := 73) (by norm_num) (by norm_num) (by norm_num)) r_7_292
private lemma r_2_285 : Reach (2, 285) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 41) (by norm_num) (by norm_num) (by norm_num)) r_285_7
private lemma r_283_2 : Reach (283, 2) := reach_step (c := 285) (by simpa using f_three (a := 3) (b := 5) (c := 19) (by norm_num) (by norm_num) (by norm_num)) r_2_285
private lemma r_171_283 : Reach (171, 283) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 227) (by norm_num) (by norm_num) (by norm_num)) r_283_2
private lemma r_112_171 : Reach (112, 171) := reach_step (c := 283) (by simpa using f_prime (by norm_num : (283).Prime)) r_171_283
private lemma r_59_112 : Reach (59, 112) := reach_step (c := 171) (by simpa using f_three (a := 3) (b := 3) (c := 19) (by norm_num) (by norm_num) (by norm_num)) r_112_171
private lemma r_53_59 : Reach (53, 59) := reach_step (c := 112) (by simpa using f_three (a := 2) (b := 2) (c := 28) (by norm_num) (by norm_num) (by norm_num)) r_59_112
private lemma r_578_31 : Reach (578, 31) := reach_of_ge (by decide)
private lemma r_383_578 : Reach (383, 578) := reach_step (c := 31) (by simpa using f_semiprime (p := 31) (q := 31) (by norm_num) (by norm_num) (by norm_num)) r_578_31
private lemma r_195_383 : Reach (195, 383) := reach_step (c := 578) (by simpa using f_three (a := 2) (b := 17) (c := 17) (by norm_num) (by norm_num) (by norm_num)) r_383_578
private lemma r_188_195 : Reach (188, 195) := reach_step (c := 383) (by simpa using f_prime (by norm_num : (383).Prime)) r_195_383
private lemma r_7_188 : Reach (7, 188) := reach_step (c := 195) (by simpa using f_three (a := 3) (b := 5) (c := 13) (by norm_num) (by norm_num) (by norm_num)) r_188_195
private lemma r_181_7 : Reach (181, 7) := reach_step (c := 188) (by simpa using f_three (a := 2) (b := 2) (c := 47) (by norm_num) (by norm_num) (by norm_num)) r_7_188
private lemma r_120_181 : Reach (120, 181) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 43) (by norm_num) (by norm_num) (by norm_num)) r_181_7
private lemma r_61_120 : Reach (61, 120) := reach_step (c := 181) (by simpa using f_prime (by norm_num : (181).Prime)) r_120_181
private lemma r_59_61 : Reach (59, 61) := reach_step (c := 120) (by simpa using f_three (a := 2) (b := 2) (c := 30) (by norm_num) (by norm_num) (by norm_num)) r_61_120
private lemma r_670_11 : Reach (670, 11) := reach_of_ge (by decide)
private lemma r_441_670 : Reach (441, 670) := reach_step (c := 11) (by simpa using f_semiprime (p := 11) (q := 101) (by norm_num) (by norm_num) (by norm_num)) r_670_11
private lemma r_229_441 : Reach (229, 441) := reach_step (c := 670) (by simpa using f_three (a := 2) (b := 5) (c := 67) (by norm_num) (by norm_num) (by norm_num)) r_441_670
private lemma r_212_229 : Reach (212, 229) := reach_step (c := 441) (by simpa using f_three (a := 3) (b := 3) (c := 49) (by norm_num) (by norm_num) (by norm_num)) r_229_441
private lemma r_17_212 : Reach (17, 212) := reach_step (c := 229) (by simpa using f_prime (by norm_num : (229).Prime)) r_212_229
private lemma r_195_17 : Reach (195, 17) := reach_step (c := 212) (by simpa using f_three (a := 2) (b := 2) (c := 53) (by norm_num) (by norm_num) (by norm_num)) r_17_212
private lemma r_128_195 : Reach (128, 195) := reach_step (c := 17) (by simpa using f_semiprime (p := 17) (q := 19) (by norm_num) (by norm_num) (by norm_num)) r_195_17
private lemma r_67_128 : Reach (67, 128) := reach_step (c := 195) (by simpa using f_three (a := 3) (b := 5) (c := 13) (by norm_num) (by norm_num) (by norm_num)) r_128_195
private lemma r_61_67 : Reach (61, 67) := reach_step (c := 128) (by simpa using f_three (a := 2) (b := 2) (c := 32) (by norm_num) (by norm_num) (by norm_num)) r_67_128
private lemma r_499_3 : Reach (499, 3) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 251) (by norm_num) (by norm_num) (by norm_num)) r_3_2
private lemma r_332_499 : Reach (332, 499) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 277) (by norm_num) (by norm_num) (by norm_num)) r_499_3
private lemma r_167_332 : Reach (167, 332) := reach_step (c := 499) (by simpa using f_prime (by norm_num : (499).Prime)) r_332_499
private lemma r_165_167 : Reach (165, 167) := reach_step (c := 332) (by simpa using f_three (a := 2) (b := 2) (c := 83) (by norm_num) (by norm_num) (by norm_num)) r_167_332
private lemma r_2_165 : Reach (2, 165) := reach_step (c := 167) (by simpa using f_prime (by norm_num : (167).Prime)) r_165_167
private lemma r_163_2 : Reach (163, 2) := reach_step (c := 165) (by simpa using f_three (a := 3) (b := 5) (c := 11) (by norm_num) (by norm_num) (by norm_num)) r_2_165
private lemma r_3_163 : Reach (3, 163) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 83) (by norm_num) (by norm_num) (by norm_num)) r_163_2
private lemma r_160_3 : Reach (160, 3) := reach_step (c := 163) (by simpa using f_prime (by norm_num : (163).Prime)) r_3_163
private lemma r_149_160 : Reach (149, 160) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 103) (by norm_num) (by norm_num) (by norm_num)) r_160_3
private lemma r_11_149 : Reach (11, 149) := reach_step (c := 160) (by simpa using f_three (a := 2) (b := 2) (c := 40) (by norm_num) (by norm_num) (by norm_num)) r_149_160
private lemma r_138_11 : Reach (138, 11) := reach_step (c := 149) (by simpa using f_prime (by norm_num : (149).Prime)) r_11_149
private lemma r_71_138 : Reach (71, 138) := reach_step (c := 11) (by simpa using f_semiprime (p := 11) (q := 19) (by norm_num) (by norm_num) (by norm_num)) r_138_11
private lemma r_67_71 : Reach (67, 71) := reach_step (c := 138) (by simpa using f_three (a := 2) (b := 3) (c := 23) (by norm_num) (by norm_num) (by norm_num)) r_71_138
private lemma r_5_2 : Reach (5, 2) := reach_step (c := 7) (by simpa using f_prime (by norm_num : (7).Prime)) r_2_7
private lemma r_153_5 : Reach (153, 5) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 79) (by norm_num) (by norm_num) (by norm_num)) r_5_2
private lemma r_2_153 : Reach (2, 153) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 31) (by norm_num) (by norm_num) (by norm_num)) r_153_5
private lemma r_151_2 : Reach (151, 2) := reach_step (c := 153) (by simpa using f_three (a := 3) (b := 3) (c := 17) (by norm_num) (by norm_num) (by norm_num)) r_2_153
private lemma r_7_151 : Reach (7, 151) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 79) (by norm_num) (by norm_num) (by norm_num)) r_151_2
private lemma r_144_7 : Reach (144, 7) := reach_step (c := 151) (by simpa using f_prime (by norm_num : (151).Prime)) r_7_151
private lemma r_73_144 : Reach (73, 144) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 31) (by norm_num) (by norm_num) (by norm_num)) r_144_7
private lemma r_71_73 : Reach (71, 73) := reach_step (c := 144) (by simpa using f_three (a := 2) (b := 2) (c := 36) (by norm_num) (by norm_num) (by norm_num)) r_73_144
private lemma r_772_19 : Reach (772, 19) := reach_of_ge (by decide)
private lemma r_387_772 : Reach (387, 772) := reach_step (c := 19) (by simpa using f_semiprime (p := 19) (q := 61) (by norm_num) (by norm_num) (by norm_num)) r_772_19
private lemma r_385_387 : Reach (385, 387) := reach_step (c := 772) (by simpa using f_three (a := 2) (b := 2) (c := 193) (by norm_num) (by norm_num) (by norm_num)) r_387_772
private lemma r_2_385 : Reach (2, 385) := reach_step (c := 387) (by simpa using f_three (a := 3) (b := 3) (c := 43) (by norm_num) (by norm_num) (by norm_num)) r_385_387
private lemma r_383_2 : Reach (383, 2) := reach_step (c := 385) (by simpa using f_three (a := 5) (b := 7) (c := 11) (by norm_num) (by norm_num) (by norm_num)) r_2_385
private lemma r_231_383 : Reach (231, 383) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 307) (by norm_num) (by norm_num) (by norm_num)) r_383_2
private lemma r_152_231 : Reach (152, 231) := reach_step (c := 383) (by simpa using f_prime (by norm_num : (383).Prime)) r_231_383
private lemma r_79_152 : Reach (79, 152) := reach_step (c := 231) (by simpa using f_three (a := 3) (b := 7) (c := 11) (by norm_num) (by norm_num) (by norm_num)) r_152_231
private lemma r_73_79 : Reach (73, 79) := reach_step (c := 152) (by simpa using f_three (a := 2) (b := 2) (c := 38) (by norm_num) (by norm_num) (by norm_num)) r_79_152
private lemma r_7_2 : Reach (7, 2) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 3) (by norm_num) (by norm_num) (by norm_num)) r_2_3
private lemma r_3_7 : Reach (3, 7) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num)) r_7_2
private lemma r_256_3 : Reach (256, 3) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 37) (by norm_num) (by norm_num) (by norm_num)) r_3_7
private lemma r_11_256 : Reach (11, 256) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 89) (by norm_num) (by norm_num) (by norm_num)) r_256_3
private lemma r_245_11 : Reach (245, 11) := reach_step (c := 256) (by simpa using f_three (a := 2) (b := 2) (c := 64) (by norm_num) (by norm_num) (by norm_num)) r_11_256
private lemma r_162_245 : Reach (162, 245) := reach_step (c := 11) (by simpa using f_semiprime (p := 11) (q := 37) (by norm_num) (by norm_num) (by norm_num)) r_245_11
private lemma r_83_162 : Reach (83, 162) := reach_step (c := 245) (by simpa using f_three (a := 5) (b := 7) (c := 7) (by norm_num) (by norm_num) (by norm_num)) r_162_245
private lemma r_79_83 : Reach (79, 83) := reach_step (c := 162) (by simpa using f_three (a := 2) (b := 3) (c := 27) (by norm_num) (by norm_num) (by norm_num)) r_83_162
private lemma r_19_2 : Reach (19, 2) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num)) r_2_3
private lemma r_435_19 : Reach (435, 19) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 227) (by norm_num) (by norm_num) (by norm_num)) r_19_2
private lemma r_2_435 : Reach (2, 435) := reach_step (c := 19) (by simpa using f_semiprime (p := 19) (q := 23) (by norm_num) (by norm_num) (by norm_num)) r_435_19
private lemma r_433_2 : Reach (433, 2) := reach_step (c := 435) (by simpa using f_three (a := 3) (b := 5) (c := 29) (by norm_num) (by norm_num) (by norm_num)) r_2_435
private lemma r_261_433 : Reach (261, 433) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 347) (by norm_num) (by norm_num) (by norm_num)) r_433_2
private lemma r_172_261 : Reach (172, 261) := reach_step (c := 433) (by simpa using f_prime (by norm_num : (433).Prime)) r_261_433
private lemma r_89_172 : Reach (89, 172) := reach_step (c := 261) (by simpa using f_three (a := 3) (b := 3) (c := 29) (by norm_num) (by norm_num) (by norm_num)) r_172_261
private lemma r_83_89 : Reach (83, 89) := reach_step (c := 172) (by simpa using f_three (a := 2) (b := 2) (c := 43) (by norm_num) (by norm_num) (by norm_num)) r_89_172
private lemma r_587_884 : Reach (587, 884) := reach_of_ge (by decide)
private lemma r_297_587 : Reach (297, 587) := reach_step (c := 884) (by simpa using f_three (a := 2) (b := 2) (c := 221) (by norm_num) (by norm_num) (by norm_num)) r_587_884
private lemma r_290_297 : Reach (290, 297) := reach_step (c := 587) (by simpa using f_prime (by norm_num : (587).Prime)) r_297_587
private lemma r_7_290 : Reach (7, 290) := reach_step (c := 297) (by simpa using f_three (a := 3) (b := 3) (c := 33) (by norm_num) (by norm_num) (by norm_num)) r_290_297
private lemma r_283_7 : Reach (283, 7) := reach_step (c := 290) (by simpa using f_three (a := 2) (b := 5) (c := 29) (by norm_num) (by norm_num) (by norm_num)) r_7_290
private lemma r_186_283 : Reach (186, 283) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 67) (by norm_num) (by norm_num) (by norm_num)) r_283_7
private lemma r_97_186 : Reach (97, 186) := reach_step (c := 283) (by simpa using f_prime (by norm_num : (283).Prime)) r_186_283
private lemma r_89_97 : Reach (89, 97) := reach_step (c := 186) (by simpa using f_three (a := 2) (b := 3) (c := 31) (by norm_num) (by norm_num) (by norm_num)) r_97_186
private lemma r_659_2 : Reach (659, 2) := reach_of_ge (by decide)
private lemma r_435_659 : Reach (435, 659) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 547) (by norm_num) (by norm_num) (by norm_num)) r_659_2
private lemma r_224_435 : Reach (224, 435) := reach_step (c := 659) (by simpa using f_prime (by norm_num : (659).Prime)) r_435_659
private lemma r_211_224 : Reach (211, 224) := reach_step (c := 435) (by simpa using f_three (a := 3) (b := 5) (c := 29) (by norm_num) (by norm_num) (by norm_num)) r_224_435
private lemma r_13_211 : Reach (13, 211) := reach_step (c := 224) (by simpa using f_three (a := 2) (b := 2) (c := 56) (by norm_num) (by norm_num) (by norm_num)) r_211_224
private lemma r_198_13 : Reach (198, 13) := reach_step (c := 211) (by simpa using f_prime (by norm_num : (211).Prime)) r_13_211
private lemma r_101_198 : Reach (101, 198) := reach_step (c := 13) (by simpa using f_semiprime (p := 13) (q := 23) (by norm_num) (by norm_num) (by norm_num)) r_198_13
private lemma r_97_101 : Reach (97, 101) := reach_step (c := 198) (by simpa using f_three (a := 2) (b := 3) (c := 33) (by norm_num) (by norm_num) (by norm_num)) r_101_198
private lemma r_307_7 : Reach (307, 7) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 157) (by norm_num) (by norm_num) (by norm_num)) r_7_2
private lemma r_204_307 : Reach (204, 307) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 73) (by norm_num) (by norm_num) (by norm_num)) r_307_7
private lemma r_103_204 : Reach (103, 204) := reach_step (c := 307) (by simpa using f_prime (by norm_num : (307).Prime)) r_204_307
private lemma r_101_103 : Reach (101, 103) := reach_step (c := 204) (by simpa using f_three (a := 2) (b := 2) (c := 51) (by norm_num) (by norm_num) (by norm_num)) r_103_204
private lemma r_19_3 : Reach (19, 3) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 11) (by norm_num) (by norm_num) (by norm_num)) r_3_2
private lemma r_2_19 : Reach (2, 19) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num)) r_19_3
private lemma r_17_2 : Reach (17, 2) := reach_step (c := 19) (by simpa using f_prime (by norm_num : (19).Prime)) r_2_19
private lemma r_317_17 : Reach (317, 17) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 167) (by norm_num) (by norm_num) (by norm_num)) r_17_2
private lemma r_210_317 : Reach (210, 317) := reach_step (c := 17) (by simpa using f_semiprime (p := 17) (q := 31) (by norm_num) (by norm_num) (by norm_num)) r_317_17
private lemma r_107_210 : Reach (107, 210) := reach_step (c := 317) (by simpa using f_prime (by norm_num : (317).Prime)) r_210_317
private lemma r_103_107 : Reach (103, 107) := reach_step (c := 210) (by simpa using f_three (a := 2) (b := 3) (c := 35) (by norm_num) (by norm_num) (by norm_num)) r_107_210
private lemma r_541_2 : Reach (541, 2) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 181) (by norm_num) (by norm_num) (by norm_num)) r_2_3
private lemma r_325_541 : Reach (325, 541) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 433) (by norm_num) (by norm_num) (by norm_num)) r_541_2
private lemma r_216_325 : Reach (216, 325) := reach_step (c := 541) (by simpa using f_prime (by norm_num : (541).Prime)) r_325_541
private lemma r_109_216 : Reach (109, 216) := reach_step (c := 325) (by simpa using f_three (a := 5) (b := 5) (c := 13) (by norm_num) (by norm_num) (by norm_num)) r_216_325
private lemma r_107_109 : Reach (107, 109) := reach_step (c := 216) (by simpa using f_three (a := 2) (b := 2) (c := 54) (by norm_num) (by norm_num) (by norm_num)) r_109_216
private lemma r_691_1150 : Reach (691, 1150) := reach_of_ge (by decide)
private lemma r_459_691 : Reach (459, 691) := reach_step (c := 1150) (by simpa using f_three (a := 2) (b := 5) (c := 115) (by norm_num) (by norm_num) (by norm_num)) r_691_1150
private lemma r_232_459 : Reach (232, 459) := reach_step (c := 691) (by simpa using f_prime (by norm_num : (691).Prime)) r_459_691
private lemma r_227_232 : Reach (227, 232) := reach_step (c := 459) (by simpa using f_three (a := 3) (b := 3) (c := 51) (by norm_num) (by norm_num) (by norm_num)) r_232_459
private lemma r_5_227 : Reach (5, 227) := reach_step (c := 232) (by simpa using f_three (a := 2) (b := 2) (c := 58) (by norm_num) (by norm_num) (by norm_num)) r_227_232
private lemma r_222_5 : Reach (222, 5) := reach_step (c := 227) (by simpa using f_prime (by norm_num : (227).Prime)) r_5_227
private lemma r_113_222 : Reach (113, 222) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 67) (by norm_num) (by norm_num) (by norm_num)) r_222_5
private lemma r_109_113 : Reach (109, 113) := reach_step (c := 222) (by simpa using f_three (a := 2) (b := 3) (c := 37) (by norm_num) (by norm_num) (by norm_num)) r_113_222
private lemma r_607_2 : Reach (607, 2) := reach_of_ge (by decide)
private lemma r_367_607 : Reach (367, 607) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 487) (by norm_num) (by norm_num) (by norm_num)) r_607_2
private lemma r_240_367 : Reach (240, 367) := reach_step (c := 607) (by simpa using f_prime (by norm_num : (607).Prime)) r_367_607
private lemma r_127_240 : Reach (127, 240) := reach_step (c := 367) (by simpa using f_prime (by norm_num : (367).Prime)) r_240_367
private lemma r_113_127 : Reach (113, 127) := reach_step (c := 240) (by simpa using f_three (a := 2) (b := 2) (c := 60) (by norm_num) (by norm_num) (by norm_num)) r_127_240
private lemma r_647_1036 : Reach (647, 1036) := reach_of_ge (by decide)
private lemma r_389_647 : Reach (389, 647) := reach_step (c := 1036) (by simpa using f_three (a := 2) (b := 2) (c := 259) (by norm_num) (by norm_num) (by norm_num)) r_647_1036
private lemma r_258_389 : Reach (258, 389) := reach_step (c := 647) (by simpa using f_prime (by norm_num : (647).Prime)) r_389_647
private lemma r_131_258 : Reach (131, 258) := reach_step (c := 389) (by simpa using f_prime (by norm_num : (389).Prime)) r_258_389
private lemma r_127_131 : Reach (127, 131) := reach_step (c := 258) (by simpa using f_three (a := 2) (b := 3) (c := 43) (by norm_num) (by norm_num) (by norm_num)) r_131_258
private lemma r_673_1078 : Reach (673, 1078) := reach_of_ge (by decide)
private lemma r_405_673 : Reach (405, 673) := reach_step (c := 1078) (by simpa using f_three (a := 2) (b := 7) (c := 77) (by norm_num) (by norm_num) (by norm_num)) r_673_1078
private lemma r_268_405 : Reach (268, 405) := reach_step (c := 673) (by simpa using f_prime (by norm_num : (673).Prime)) r_405_673
private lemma r_137_268 : Reach (137, 268) := reach_step (c := 405) (by simpa using f_three (a := 3) (b := 3) (c := 45) (by norm_num) (by norm_num) (by norm_num)) r_268_405
private lemma r_131_137 : Reach (131, 137) := reach_step (c := 268) (by simpa using f_three (a := 2) (b := 2) (c := 67) (by norm_num) (by norm_num) (by norm_num)) r_137_268
private lemma r_853_1420 : Reach (853, 1420) := reach_of_ge (by decide)
private lemma r_567_853 : Reach (567, 853) := reach_step (c := 1420) (by simpa using f_three (a := 2) (b := 2) (c := 355) (by norm_num) (by norm_num) (by norm_num)) r_853_1420
private lemma r_286_567 : Reach (286, 567) := reach_step (c := 853) (by simpa using f_prime (by norm_num : (853).Prime)) r_567_853
private lemma r_281_286 : Reach (281, 286) := reach_step (c := 567) (by simpa using f_three (a := 3) (b := 3) (c := 63) (by norm_num) (by norm_num) (by norm_num)) r_286_567
private lemma r_5_281 : Reach (5, 281) := reach_step (c := 286) (by simpa using f_three (a := 2) (b := 11) (c := 13) (by norm_num) (by norm_num) (by norm_num)) r_281_286
private lemma r_276_5 : Reach (276, 5) := reach_step (c := 281) (by simpa using f_prime (by norm_num : (281).Prime)) r_5_281
private lemma r_139_276 : Reach (139, 276) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 83) (by norm_num) (by norm_num) (by norm_num)) r_276_5
private lemma r_137_139 : Reach (137, 139) := reach_step (c := 276) (by simpa using f_three (a := 2) (b := 2) (c := 69) (by norm_num) (by norm_num) (by norm_num)) r_139_276
private lemma r_307_2 : Reach (307, 2) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 103) (by norm_num) (by norm_num) (by norm_num)) r_2_3
private lemma r_19_307 : Reach (19, 307) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 163) (by norm_num) (by norm_num) (by norm_num)) r_307_2
private lemma r_288_19 : Reach (288, 19) := reach_step (c := 307) (by simpa using f_prime (by norm_num : (307).Prime)) r_19_307
private lemma r_149_288 : Reach (149, 288) := reach_step (c := 19) (by simpa using f_semiprime (p := 19) (q := 23) (by norm_num) (by norm_num) (by norm_num)) r_288_19
private lemma r_139_149 : Reach (139, 149) := reach_step (c := 288) (by simpa using f_three (a := 2) (b := 2) (c := 72) (by norm_num) (by norm_num) (by norm_num)) r_149_288
private lemma r_653_981 : Reach (653, 981) := reach_of_ge (by decide)
private lemma r_328_653 : Reach (328, 653) := reach_step (c := 981) (by simpa using f_three (a := 3) (b := 3) (c := 109) (by norm_num) (by norm_num) (by norm_num)) r_653_981
private lemma r_325_328 : Reach (325, 328) := reach_step (c := 653) (by simpa using f_prime (by norm_num : (653).Prime)) r_328_653
private lemma r_3_325 : Reach (3, 325) := reach_step (c := 328) (by simpa using f_three (a := 2) (b := 2) (c := 82) (by norm_num) (by norm_num) (by norm_num)) r_325_328
private lemma r_322_3 : Reach (322, 3) := reach_step (c := 325) (by simpa using f_three (a := 5) (b := 5) (c := 13) (by norm_num) (by norm_num) (by norm_num)) r_3_325
private lemma r_311_322 : Reach (311, 322) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 211) (by norm_num) (by norm_num) (by norm_num)) r_322_3
private lemma r_11_311 : Reach (11, 311) := reach_step (c := 322) (by simpa using f_three (a := 2) (b := 7) (c := 23) (by norm_num) (by norm_num) (by norm_num)) r_311_322
private lemma r_300_11 : Reach (300, 11) := reach_step (c := 311) (by simpa using f_prime (by norm_num : (311).Prime)) r_11_311
private lemma r_151_300 : Reach (151, 300) := reach_step (c := 11) (by simpa using f_semiprime (p := 11) (q := 41) (by norm_num) (by norm_num) (by norm_num)) r_300_11
private lemma r_149_151 : Reach (149, 151) := reach_step (c := 300) (by simpa using f_three (a := 2) (b := 2) (c := 75) (by norm_num) (by norm_num) (by norm_num)) r_151_300
private lemma r_773_2 : Reach (773, 2) := reach_of_ge (by decide)
private lemma r_465_773 : Reach (465, 773) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 619) (by norm_num) (by norm_num) (by norm_num)) r_773_2
private lemma r_308_465 : Reach (308, 465) := reach_step (c := 773) (by simpa using f_prime (by norm_num : (773).Prime)) r_465_773
private lemma r_157_308 : Reach (157, 308) := reach_step (c := 465) (by simpa using f_three (a := 3) (b := 5) (c := 31) (by norm_num) (by norm_num) (by norm_num)) r_308_465
private lemma r_151_157 : Reach (151, 157) := reach_step (c := 308) (by simpa using f_three (a := 2) (b := 2) (c := 77) (by norm_num) (by norm_num) (by norm_num)) r_157_308
private lemma r_1048_1573 : Reach (1048, 1573) := reach_of_ge (by decide)
private lemma r_525_1048 : Reach (525, 1048) := reach_step (c := 1573) (by simpa using f_three (a := 11) (b := 11) (c := 13) (by norm_num) (by norm_num) (by norm_num)) r_1048_1573
private lemma r_523_525 : Reach (523, 525) := reach_step (c := 1048) (by simpa using f_three (a := 2) (b := 2) (c := 262) (by norm_num) (by norm_num) (by norm_num)) r_525_1048
private lemma r_2_523 : Reach (2, 523) := reach_step (c := 525) (by simpa using f_three (a := 3) (b := 5) (c := 35) (by norm_num) (by norm_num) (by norm_num)) r_523_525
private lemma r_521_2 : Reach (521, 2) := reach_step (c := 523) (by simpa using f_prime (by norm_num : (523).Prime)) r_2_523
private lemma r_17_521 : Reach (17, 521) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 269) (by norm_num) (by norm_num) (by norm_num)) r_521_2
private lemma r_504_17 : Reach (504, 17) := reach_step (c := 521) (by simpa using f_prime (by norm_num : (521).Prime)) r_17_521
private lemma r_499_504 : Reach (499, 504) := reach_step (c := 17) (by simpa using f_semiprime (p := 17) (q := 59) (by norm_num) (by norm_num) (by norm_num)) r_504_17
private lemma r_5_499 : Reach (5, 499) := reach_step (c := 504) (by simpa using f_three (a := 2) (b := 2) (c := 126) (by norm_num) (by norm_num) (by norm_num)) r_499_504
private lemma r_494_5 : Reach (494, 5) := reach_step (c := 499) (by simpa using f_prime (by norm_num : (499).Prime)) r_5_499
private lemma r_11_494 : Reach (11, 494) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 101) (by norm_num) (by norm_num) (by norm_num)) r_494_5
private lemma r_483_11 : Reach (483, 11) := reach_step (c := 494) (by simpa using f_three (a := 2) (b := 13) (c := 19) (by norm_num) (by norm_num) (by norm_num)) r_11_494
private lemma r_320_483 : Reach (320, 483) := reach_step (c := 11) (by simpa using f_semiprime (p := 11) (q := 73) (by norm_num) (by norm_num) (by norm_num)) r_483_11
private lemma r_163_320 : Reach (163, 320) := reach_step (c := 483) (by simpa using f_three (a := 3) (b := 7) (c := 23) (by norm_num) (by norm_num) (by norm_num)) r_320_483
private lemma r_157_163 : Reach (157, 163) := reach_step (c := 320) (by simpa using f_three (a := 2) (b := 2) (c := 80) (by norm_num) (by norm_num) (by norm_num)) r_163_320
private lemma r_751_5 : Reach (751, 5) := reach_of_ge (by decide)
private lemma r_384_751 : Reach (384, 751) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 227) (by norm_num) (by norm_num) (by norm_num)) r_751_5
private lemma r_367_384 : Reach (367, 384) := reach_step (c := 751) (by simpa using f_prime (by norm_num : (751).Prime)) r_384_751
private lemma r_17_367 : Reach (17, 367) := reach_step (c := 384) (by simpa using f_three (a := 2) (b := 2) (c := 96) (by norm_num) (by norm_num) (by norm_num)) r_367_384
private lemma r_350_17 : Reach (350, 17) := reach_step (c := 367) (by simpa using f_prime (by norm_num : (367).Prime)) r_17_367
private lemma r_347_350 : Reach (347, 350) := reach_step (c := 17) (by simpa using f_semiprime (p := 17) (q := 41) (by norm_num) (by norm_num) (by norm_num)) r_350_17
private lemma r_3_347 : Reach (3, 347) := reach_step (c := 350) (by simpa using f_three (a := 2) (b := 5) (c := 35) (by norm_num) (by norm_num) (by norm_num)) r_347_350
private lemma r_344_3 : Reach (344, 3) := reach_step (c := 347) (by simpa using f_prime (by norm_num : (347).Prime)) r_3_347
private lemma r_337_344 : Reach (337, 344) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 227) (by norm_num) (by norm_num) (by norm_num)) r_344_3
private lemma r_7_337 : Reach (7, 337) := reach_step (c := 344) (by simpa using f_three (a := 2) (b := 2) (c := 86) (by norm_num) (by norm_num) (by norm_num)) r_337_344
private lemma r_330_7 : Reach (330, 7) := reach_step (c := 337) (by simpa using f_prime (by norm_num : (337).Prime)) r_7_337
private lemma r_167_330 : Reach (167, 330) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 71) (by norm_num) (by norm_num) (by norm_num)) r_330_7
private lemma r_163_167 : Reach (163, 167) := reach_step (c := 330) (by simpa using f_three (a := 2) (b := 3) (c := 55) (by norm_num) (by norm_num) (by norm_num)) r_167_330
private lemma r_853_2 : Reach (853, 2) := reach_of_ge (by decide)
private lemma r_513_853 : Reach (513, 853) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 683) (by norm_num) (by norm_num) (by norm_num)) r_853_2
private lemma r_340_513 : Reach (340, 513) := reach_step (c := 853) (by simpa using f_prime (by norm_num : (853).Prime)) r_513_853
private lemma r_173_340 : Reach (173, 340) := reach_step (c := 513) (by simpa using f_three (a := 3) (b := 3) (c := 57) (by norm_num) (by norm_num) (by norm_num)) r_340_513
private lemma r_167_173 : Reach (167, 173) := reach_step (c := 340) (by simpa using f_three (a := 2) (b := 2) (c := 85) (by norm_num) (by norm_num) (by norm_num)) r_173_340
private lemma r_883_1414 : Reach (883, 1414) := reach_of_ge (by decide)
private lemma r_531_883 : Reach (531, 883) := reach_step (c := 1414) (by simpa using f_three (a := 2) (b := 7) (c := 101) (by norm_num) (by norm_num) (by norm_num)) r_883_1414
private lemma r_352_531 : Reach (352, 531) := reach_step (c := 883) (by simpa using f_prime (by norm_num : (883).Prime)) r_531_883
private lemma r_179_352 : Reach (179, 352) := reach_step (c := 531) (by simpa using f_three (a := 3) (b := 3) (c := 59) (by norm_num) (by norm_num) (by norm_num)) r_352_531
private lemma r_173_179 : Reach (173, 179) := reach_step (c := 352) (by simpa using f_three (a := 2) (b := 2) (c := 88) (by norm_num) (by norm_num) (by norm_num)) r_179_352
private lemma r_575_11 : Reach (575, 11) := reach_of_ge (by decide)
private lemma r_558_575 : Reach (558, 575) := reach_step (c := 11) (by simpa using f_semiprime (p := 11) (q := 103) (by norm_num) (by norm_num) (by norm_num)) r_575_11
private lemma r_17_558 : Reach (17, 558) := reach_step (c := 575) (by simpa using f_three (a := 5) (b := 5) (c := 23) (by norm_num) (by norm_num) (by norm_num)) r_558_575
private lemma r_541_17 : Reach (541, 17) := reach_step (c := 558) (by simpa using f_three (a := 2) (b := 3) (c := 93) (by norm_num) (by norm_num) (by norm_num)) r_17_558
private lemma r_360_541 : Reach (360, 541) := reach_step (c := 17) (by simpa using f_semiprime (p := 17) (q := 53) (by norm_num) (by norm_num) (by norm_num)) r_541_17
private lemma r_181_360 : Reach (181, 360) := reach_step (c := 541) (by simpa using f_prime (by norm_num : (541).Prime)) r_360_541
private lemma r_179_181 : Reach (179, 181) := reach_step (c := 360) (by simpa using f_three (a := 2) (b := 2) (c := 90) (by norm_num) (by norm_num) (by norm_num)) r_181_360
private lemma r_935_1498 : Reach (935, 1498) := reach_of_ge (by decide)
private lemma r_563_935 : Reach (563, 935) := reach_step (c := 1498) (by simpa using f_three (a := 2) (b := 7) (c := 107) (by norm_num) (by norm_num) (by norm_num)) r_935_1498
private lemma r_372_563 : Reach (372, 563) := reach_step (c := 935) (by simpa using f_three (a := 5) (b := 11) (c := 17) (by norm_num) (by norm_num) (by norm_num)) r_563_935
private lemma r_191_372 : Reach (191, 372) := reach_step (c := 563) (by simpa using f_prime (by norm_num : (563).Prime)) r_372_563
private lemma r_181_191 : Reach (181, 191) := reach_step (c := 372) (by simpa using f_three (a := 2) (b := 2) (c := 93) (by norm_num) (by norm_num) (by norm_num)) r_191_372
private lemma r_577_31 : Reach (577, 31) := reach_of_ge (by decide)
private lemma r_384_577 : Reach (384, 577) := reach_step (c := 31) (by simpa using f_semiprime (p := 31) (q := 31) (by norm_num) (by norm_num) (by norm_num)) r_577_31
private lemma r_193_384 : Reach (193, 384) := reach_step (c := 577) (by simpa using f_prime (by norm_num : (577).Prime)) r_384_577
private lemma r_191_193 : Reach (191, 193) := reach_step (c := 384) (by simpa using f_three (a := 2) (b := 2) (c := 96) (by norm_num) (by norm_num) (by norm_num)) r_193_384
private lemma r_587_977 : Reach (587, 977) := reach_of_ge (by decide)
private lemma r_390_587 : Reach (390, 587) := reach_step (c := 977) (by simpa using f_prime (by norm_num : (977).Prime)) r_587_977
private lemma r_197_390 : Reach (197, 390) := reach_step (c := 587) (by simpa using f_prime (by norm_num : (587).Prime)) r_390_587
private lemma r_193_197 : Reach (193, 197) := reach_step (c := 390) (by simpa using f_three (a := 2) (b := 3) (c := 65) (by norm_num) (by norm_num) (by norm_num)) r_197_390
private lemma r_595_991 : Reach (595, 991) := reach_of_ge (by decide)
private lemma r_396_595 : Reach (396, 595) := reach_step (c := 991) (by simpa using f_prime (by norm_num : (991).Prime)) r_595_991
private lemma r_199_396 : Reach (199, 396) := reach_step (c := 595) (by simpa using f_three (a := 5) (b := 7) (c := 17) (by norm_num) (by norm_num) (by norm_num)) r_396_595
private lemma r_197_199 : Reach (197, 199) := reach_step (c := 396) (by simpa using f_three (a := 2) (b := 2) (c := 99) (by norm_num) (by norm_num) (by norm_num)) r_199_396
private lemma r_621_1031 : Reach (621, 1031) := reach_of_ge (by decide)
private lemma r_410_621 : Reach (410, 621) := reach_step (c := 1031) (by simpa using f_prime (by norm_num : (1031).Prime)) r_621_1031
private lemma r_211_410 : Reach (211, 410) := reach_step (c := 621) (by simpa using f_three (a := 3) (b := 3) (c := 69) (by norm_num) (by norm_num) (by norm_num)) r_410_621
private lemma r_199_211 : Reach (199, 211) := reach_step (c := 410) (by simpa using f_three (a := 2) (b := 5) (c := 41) (by norm_num) (by norm_num) (by norm_num)) r_211_410
private lemma r_657_1091 : Reach (657, 1091) := reach_of_ge (by decide)
private lemma r_434_657 : Reach (434, 657) := reach_step (c := 1091) (by simpa using f_prime (by norm_num : (1091).Prime)) r_657_1091
private lemma r_223_434 : Reach (223, 434) := reach_step (c := 657) (by simpa using f_three (a := 3) (b := 3) (c := 73) (by norm_num) (by norm_num) (by norm_num)) r_434_657
private lemma r_211_223 : Reach (211, 223) := reach_step (c := 434) (by simpa using f_three (a := 2) (b := 7) (c := 31) (by norm_num) (by norm_num) (by norm_num)) r_223_434
private lemma r_677_1127 : Reach (677, 1127) := reach_of_ge (by decide)
private lemma r_450_677 : Reach (450, 677) := reach_step (c := 1127) (by simpa using f_three (a := 7) (b := 7) (c := 23) (by norm_num) (by norm_num) (by norm_num)) r_677_1127
private lemma r_227_450 : Reach (227, 450) := reach_step (c := 677) (by simpa using f_prime (by norm_num : (677).Prime)) r_450_677
private lemma r_223_227 : Reach (223, 227) := reach_step (c := 450) (by simpa using f_three (a := 2) (b := 3) (c := 75) (by norm_num) (by norm_num) (by norm_num)) r_227_450
private lemma r_928_7 : Reach (928, 7) := reach_of_ge (by decide)
private lemma r_465_928 : Reach (465, 928) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 199) (by norm_num) (by norm_num) (by norm_num)) r_928_7
private lemma r_463_465 : Reach (463, 465) := reach_step (c := 928) (by simpa using f_three (a := 2) (b := 2) (c := 232) (by norm_num) (by norm_num) (by norm_num)) r_465_928
private lemma r_2_463 : Reach (2, 463) := reach_step (c := 465) (by simpa using f_three (a := 3) (b := 5) (c := 31) (by norm_num) (by norm_num) (by norm_num)) r_463_465
private lemma r_461_2 : Reach (461, 2) := reach_step (c := 463) (by simpa using f_prime (by norm_num : (463).Prime)) r_2_463
private lemma r_5_461 : Reach (5, 461) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 233) (by norm_num) (by norm_num) (by norm_num)) r_461_2
private lemma r_456_5 : Reach (456, 5) := reach_step (c := 461) (by simpa using f_prime (by norm_num : (461).Prime)) r_5_461
private lemma r_229_456 : Reach (229, 456) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 137) (by norm_num) (by norm_num) (by norm_num)) r_456_5
private lemma r_227_229 : Reach (227, 229) := reach_step (c := 456) (by simpa using f_three (a := 2) (b := 2) (c := 114) (by norm_num) (by norm_num) (by norm_num)) r_229_456
private lemma r_956_1435 : Reach (956, 1435) := reach_of_ge (by decide)
private lemma r_479_956 : Reach (479, 956) := reach_step (c := 1435) (by simpa using f_three (a := 5) (b := 7) (c := 41) (by norm_num) (by norm_num) (by norm_num)) r_956_1435
private lemma r_477_479 : Reach (477, 479) := reach_step (c := 956) (by simpa using f_three (a := 2) (b := 2) (c := 239) (by norm_num) (by norm_num) (by norm_num)) r_479_956
private lemma r_2_477 : Reach (2, 477) := reach_step (c := 479) (by simpa using f_prime (by norm_num : (479).Prime)) r_477_479
private lemma r_475_2 : Reach (475, 2) := reach_step (c := 477) (by simpa using f_three (a := 3) (b := 3) (c := 53) (by norm_num) (by norm_num) (by norm_num)) r_2_477
private lemma r_3_475 : Reach (3, 475) := reach_step (c := 2) (by simpa using f_semiprime (p := 2) (q := 239) (by norm_num) (by norm_num) (by norm_num)) r_475_2
private lemma r_472_3 : Reach (472, 3) := reach_step (c := 475) (by simpa using f_three (a := 5) (b := 5) (c := 19) (by norm_num) (by norm_num) (by norm_num)) r_3_475
private lemma r_467_472 : Reach (467, 472) := reach_step (c := 3) (by simpa using f_semiprime (p := 3) (q := 313) (by norm_num) (by norm_num) (by norm_num)) r_472_3
private lemma r_5_467 : Reach (5, 467) := reach_step (c := 472) (by simpa using f_three (a := 2) (b := 2) (c := 118) (by norm_num) (by norm_num) (by norm_num)) r_467_472
private lemma r_462_5 : Reach (462, 5) := reach_step (c := 467) (by simpa using f_prime (by norm_num : (467).Prime)) r_5_467
private lemma r_233_462 : Reach (233, 462) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 139) (by norm_num) (by norm_num) (by norm_num)) r_462_5
private lemma r_229_233 : Reach (229, 233) := reach_step (c := 462) (by simpa using f_three (a := 2) (b := 3) (c := 77) (by norm_num) (by norm_num) (by norm_num)) r_233_462
private lemma r_711_1183 : Reach (711, 1183) := reach_of_ge (by decide)
private lemma r_472_711 : Reach (472, 711) := reach_step (c := 1183) (by simpa using f_three (a := 7) (b := 13) (c := 13) (by norm_num) (by norm_num) (by norm_num)) r_711_1183
private lemma r_239_472 : Reach (239, 472) := reach_step (c := 711) (by simpa using f_three (a := 3) (b := 3) (c := 79) (by norm_num) (by norm_num) (by norm_num)) r_472_711
private lemma r_233_239 : Reach (233, 239) := reach_step (c := 472) (by simpa using f_three (a := 2) (b := 2) (c := 118) (by norm_num) (by norm_num) (by norm_num)) r_239_472
private lemma r_981_1475 : Reach (981, 1475) := reach_of_ge (by decide)
private lemma r_494_981 : Reach (494, 981) := reach_step (c := 1475) (by simpa using f_three (a := 5) (b := 5) (c := 59) (by norm_num) (by norm_num) (by norm_num)) r_981_1475
private lemma r_487_494 : Reach (487, 494) := reach_step (c := 981) (by simpa using f_three (a := 3) (b := 3) (c := 109) (by norm_num) (by norm_num) (by norm_num)) r_494_981
private lemma r_7_487 : Reach (7, 487) := reach_step (c := 494) (by simpa using f_three (a := 2) (b := 13) (c := 19) (by norm_num) (by norm_num) (by norm_num)) r_487_494
private lemma r_480_7 : Reach (480, 7) := reach_step (c := 487) (by simpa using f_prime (by norm_num : (487).Prime)) r_7_487
private lemma r_241_480 : Reach (241, 480) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 103) (by norm_num) (by norm_num) (by norm_num)) r_480_7
private lemma r_239_241 : Reach (239, 241) := reach_step (c := 480) (by simpa using f_three (a := 2) (b := 2) (c := 120) (by norm_num) (by norm_num) (by norm_num)) r_241_480
private lemma r_743_1235 : Reach (743, 1235) := reach_of_ge (by decide)
private lemma r_492_743 : Reach (492, 743) := reach_step (c := 1235) (by simpa using f_three (a := 5) (b := 13) (c := 19) (by norm_num) (by norm_num) (by norm_num)) r_743_1235
private lemma r_251_492 : Reach (251, 492) := reach_step (c := 743) (by simpa using f_prime (by norm_num : (743).Prime)) r_492_743
private lemma r_241_251 : Reach (241, 251) := reach_step (c := 492) (by simpa using f_three (a := 2) (b := 2) (c := 123) (by norm_num) (by norm_num) (by norm_num)) r_251_492
private lemma r_765_19 : Reach (765, 19) := reach_of_ge (by decide)
private lemma r_508_765 : Reach (508, 765) := reach_step (c := 19) (by simpa using f_semiprime (p := 19) (q := 67) (by norm_num) (by norm_num) (by norm_num)) r_765_19
private lemma r_257_508 : Reach (257, 508) := reach_step (c := 765) (by simpa using f_three (a := 3) (b := 3) (c := 85) (by norm_num) (by norm_num) (by norm_num)) r_508_765
private lemma r_251_257 : Reach (251, 257) := reach_step (c := 508) (by simpa using f_three (a := 2) (b := 2) (c := 127) (by norm_num) (by norm_num) (by norm_num)) r_257_508
private lemma r_783_1303 : Reach (783, 1303) := reach_of_ge (by decide)
private lemma r_520_783 : Reach (520, 783) := reach_step (c := 1303) (by simpa using f_prime (by norm_num : (1303).Prime)) r_783_1303
private lemma r_263_520 : Reach (263, 520) := reach_step (c := 783) (by simpa using f_three (a := 3) (b := 3) (c := 87) (by norm_num) (by norm_num) (by norm_num)) r_520_783
private lemma r_257_263 : Reach (257, 263) := reach_step (c := 520) (by simpa using f_three (a := 2) (b := 2) (c := 130) (by norm_num) (by norm_num) (by norm_num)) r_263_520
private lemma r_801_31 : Reach (801, 31) := reach_of_ge (by decide)
private lemma r_532_801 : Reach (532, 801) := reach_step (c := 31) (by simpa using f_semiprime (p := 31) (q := 43) (by norm_num) (by norm_num) (by norm_num)) r_801_31
private lemma r_269_532 : Reach (269, 532) := reach_step (c := 801) (by simpa using f_three (a := 3) (b := 3) (c := 89) (by norm_num) (by norm_num) (by norm_num)) r_532_801
private lemma r_263_269 : Reach (263, 269) := reach_step (c := 532) (by simpa using f_three (a := 2) (b := 2) (c := 133) (by norm_num) (by norm_num) (by norm_num)) r_269_532
private lemma r_811_7 : Reach (811, 7) := reach_of_ge (by decide)
private lemma r_540_811 : Reach (540, 811) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 193) (by norm_num) (by norm_num) (by norm_num)) r_811_7
private lemma r_271_540 : Reach (271, 540) := reach_step (c := 811) (by simpa using f_prime (by norm_num : (811).Prime)) r_540_811
private lemma r_269_271 : Reach (269, 271) := reach_step (c := 540) (by simpa using f_three (a := 2) (b := 2) (c := 135) (by norm_num) (by norm_num) (by norm_num)) r_271_540
private lemma r_825_1373 : Reach (825, 1373) := reach_of_ge (by decide)
private lemma r_548_825 : Reach (548, 825) := reach_step (c := 1373) (by simpa using f_prime (by norm_num : (1373).Prime)) r_825_1373
private lemma r_277_548 : Reach (277, 548) := reach_step (c := 825) (by simpa using f_three (a := 3) (b := 5) (c := 55) (by norm_num) (by norm_num) (by norm_num)) r_548_825
private lemma r_271_277 : Reach (271, 277) := reach_step (c := 548) (by simpa using f_three (a := 2) (b := 2) (c := 137) (by norm_num) (by norm_num) (by norm_num)) r_277_548
private lemma r_839_11 : Reach (839, 11) := reach_of_ge (by decide)
private lemma r_558_839 : Reach (558, 839) := reach_step (c := 11) (by simpa using f_semiprime (p := 11) (q := 127) (by norm_num) (by norm_num) (by norm_num)) r_839_11
private lemma r_281_558 : Reach (281, 558) := reach_step (c := 839) (by simpa using f_prime (by norm_num : (839).Prime)) r_558_839
private lemma r_277_281 : Reach (277, 281) := reach_step (c := 558) (by simpa using f_three (a := 2) (b := 3) (c := 93) (by norm_num) (by norm_num) (by norm_num)) r_281_558
private lemma r_847_17 : Reach (847, 17) := reach_of_ge (by decide)
private lemma r_564_847 : Reach (564, 847) := reach_step (c := 17) (by simpa using f_semiprime (p := 17) (q := 83) (by norm_num) (by norm_num) (by norm_num)) r_847_17
private lemma r_283_564 : Reach (283, 564) := reach_step (c := 847) (by simpa using f_three (a := 7) (b := 11) (c := 11) (by norm_num) (by norm_num) (by norm_num)) r_564_847
private lemma r_281_283 : Reach (281, 283) := reach_step (c := 564) (by simpa using f_three (a := 2) (b := 2) (c := 141) (by norm_num) (by norm_num) (by norm_num)) r_283_564
private lemma r_576_11 : Reach (576, 11) := reach_of_ge (by decide)
private lemma r_293_576 : Reach (293, 576) := reach_step (c := 11) (by simpa using f_semiprime (p := 11) (q := 79) (by norm_num) (by norm_num) (by norm_num)) r_576_11
private lemma r_283_293 : Reach (283, 293) := reach_step (c := 576) (by simpa using f_three (a := 2) (b := 2) (c := 144) (by norm_num) (by norm_num) (by norm_num)) r_293_576
private lemma r_600_907 : Reach (600, 907) := reach_of_ge (by decide)
private lemma r_307_600 : Reach (307, 600) := reach_step (c := 907) (by simpa using f_prime (by norm_num : (907).Prime)) r_600_907
private lemma r_293_307 : Reach (293, 307) := reach_step (c := 600) (by simpa using f_three (a := 2) (b := 2) (c := 150) (by norm_num) (by norm_num) (by norm_num)) r_307_600
private lemma r_618_929 : Reach (618, 929) := reach_of_ge (by decide)
private lemma r_311_618 : Reach (311, 618) := reach_step (c := 929) (by simpa using f_prime (by norm_num : (929).Prime)) r_618_929
private lemma r_307_311 : Reach (307, 311) := reach_step (c := 618) (by simpa using f_three (a := 2) (b := 3) (c := 103) (by norm_num) (by norm_num) (by norm_num)) r_311_618
private lemma r_624_937 : Reach (624, 937) := reach_of_ge (by decide)
private lemma r_313_624 : Reach (313, 624) := reach_step (c := 937) (by simpa using f_prime (by norm_num : (937).Prime)) r_624_937
private lemma r_311_313 : Reach (311, 313) := reach_step (c := 624) (by simpa using f_three (a := 2) (b := 2) (c := 156) (by norm_num) (by norm_num) (by norm_num)) r_313_624
private lemma r_630_947 : Reach (630, 947) := reach_of_ge (by decide)
private lemma r_317_630 : Reach (317, 630) := reach_step (c := 947) (by simpa using f_prime (by norm_num : (947).Prime)) r_630_947
private lemma r_313_317 : Reach (313, 317) := reach_step (c := 630) (by simpa using f_three (a := 2) (b := 3) (c := 105) (by norm_num) (by norm_num) (by norm_num)) r_317_630
private lemma r_648_11 : Reach (648, 11) := reach_of_ge (by decide)
private lemma r_331_648 : Reach (331, 648) := reach_step (c := 11) (by simpa using f_semiprime (p := 11) (q := 89) (by norm_num) (by norm_num) (by norm_num)) r_648_11
private lemma r_317_331 : Reach (317, 331) := reach_step (c := 648) (by simpa using f_three (a := 2) (b := 2) (c := 162) (by norm_num) (by norm_num) (by norm_num)) r_331_648
private lemma r_668_1005 : Reach (668, 1005) := reach_of_ge (by decide)
private lemma r_337_668 : Reach (337, 668) := reach_step (c := 1005) (by simpa using f_three (a := 3) (b := 5) (c := 67) (by norm_num) (by norm_num) (by norm_num)) r_668_1005
private lemma r_331_337 : Reach (331, 337) := reach_step (c := 668) (by simpa using f_three (a := 2) (b := 2) (c := 167) (by norm_num) (by norm_num) (by norm_num)) r_337_668
private lemma r_684_1031 : Reach (684, 1031) := reach_of_ge (by decide)
private lemma r_347_684 : Reach (347, 684) := reach_step (c := 1031) (by simpa using f_prime (by norm_num : (1031).Prime)) r_684_1031
private lemma r_337_347 : Reach (337, 347) := reach_step (c := 684) (by simpa using f_three (a := 2) (b := 2) (c := 171) (by norm_num) (by norm_num) (by norm_num)) r_347_684
private lemma r_696_1045 : Reach (696, 1045) := reach_of_ge (by decide)
private lemma r_349_696 : Reach (349, 696) := reach_step (c := 1045) (by simpa using f_three (a := 5) (b := 11) (c := 19) (by norm_num) (by norm_num) (by norm_num)) r_696_1045
private lemma r_347_349 : Reach (347, 349) := reach_step (c := 696) (by simpa using f_three (a := 2) (b := 2) (c := 174) (by norm_num) (by norm_num) (by norm_num)) r_349_696
private lemma r_702_5 : Reach (702, 5) := reach_of_ge (by decide)
private lemma r_353_702 : Reach (353, 702) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 211) (by norm_num) (by norm_num) (by norm_num)) r_702_5
private lemma r_349_353 : Reach (349, 353) := reach_step (c := 702) (by simpa using f_three (a := 2) (b := 3) (c := 117) (by norm_num) (by norm_num) (by norm_num)) r_353_702
private lemma r_712_1071 : Reach (712, 1071) := reach_of_ge (by decide)
private lemma r_359_712 : Reach (359, 712) := reach_step (c := 1071) (by simpa using f_three (a := 3) (b := 3) (c := 119) (by norm_num) (by norm_num) (by norm_num)) r_712_1071
private lemma r_353_359 : Reach (353, 359) := reach_step (c := 712) (by simpa using f_three (a := 2) (b := 2) (c := 178) (by norm_num) (by norm_num) (by norm_num)) r_359_712
private lemma r_726_1093 : Reach (726, 1093) := reach_of_ge (by decide)
private lemma r_367_726 : Reach (367, 726) := reach_step (c := 1093) (by simpa using f_prime (by norm_num : (1093).Prime)) r_726_1093
private lemma r_359_367 : Reach (359, 367) := reach_step (c := 726) (by simpa using f_three (a := 2) (b := 3) (c := 121) (by norm_num) (by norm_num) (by norm_num)) r_367_726
private lemma r_740_1113 : Reach (740, 1113) := reach_of_ge (by decide)
private lemma r_373_740 : Reach (373, 740) := reach_step (c := 1113) (by simpa using f_three (a := 3) (b := 7) (c := 53) (by norm_num) (by norm_num) (by norm_num)) r_740_1113
private lemma r_367_373 : Reach (367, 373) := reach_step (c := 740) (by simpa using f_three (a := 2) (b := 2) (c := 185) (by norm_num) (by norm_num) (by norm_num)) r_373_740
private lemma r_752_1131 : Reach (752, 1131) := reach_of_ge (by decide)
private lemma r_379_752 : Reach (379, 752) := reach_step (c := 1131) (by simpa using f_three (a := 3) (b := 13) (c := 29) (by norm_num) (by norm_num) (by norm_num)) r_752_1131
private lemma r_373_379 : Reach (373, 379) := reach_step (c := 752) (by simpa using f_three (a := 2) (b := 2) (c := 188) (by norm_num) (by norm_num) (by norm_num)) r_379_752
private lemma r_762_5 : Reach (762, 5) := reach_of_ge (by decide)
private lemma r_383_762 : Reach (383, 762) := reach_step (c := 5) (by simpa using f_semiprime (p := 5) (q := 229) (by norm_num) (by norm_num) (by norm_num)) r_762_5
private lemma r_379_383 : Reach (379, 383) := reach_step (c := 762) (by simpa using f_three (a := 2) (b := 3) (c := 127) (by norm_num) (by norm_num) (by norm_num)) r_383_762
private lemma r_772_1161 : Reach (772, 1161) := reach_of_ge (by decide)
private lemma r_389_772 : Reach (389, 772) := reach_step (c := 1161) (by simpa using f_three (a := 3) (b := 3) (c := 129) (by norm_num) (by norm_num) (by norm_num)) r_772_1161
private lemma r_383_389 : Reach (383, 389) := reach_step (c := 772) (by simpa using f_three (a := 2) (b := 2) (c := 193) (by norm_num) (by norm_num) (by norm_num)) r_389_772
private lemma r_786_1183 : Reach (786, 1183) := reach_of_ge (by decide)
private lemma r_397_786 : Reach (397, 786) := reach_step (c := 1183) (by simpa using f_three (a := 7) (b := 13) (c := 13) (by norm_num) (by norm_num) (by norm_num)) r_786_1183
private lemma r_389_397 : Reach (389, 397) := reach_step (c := 786) (by simpa using f_three (a := 2) (b := 3) (c := 131) (by norm_num) (by norm_num) (by norm_num)) r_397_786
private lemma r_798_11 : Reach (798, 11) := reach_of_ge (by decide)
private lemma r_401_798 : Reach (401, 798) := reach_step (c := 11) (by simpa using f_semiprime (p := 11) (q := 109) (by norm_num) (by norm_num) (by norm_num)) r_798_11
private lemma r_397_401 : Reach (397, 401) := reach_step (c := 798) (by simpa using f_three (a := 2) (b := 3) (c := 133) (by norm_num) (by norm_num) (by norm_num)) r_401_798
private lemma r_810_23 : Reach (810, 23) := reach_of_ge (by decide)
private lemma r_409_810 : Reach (409, 810) := reach_step (c := 23) (by simpa using f_semiprime (p := 23) (q := 53) (by norm_num) (by norm_num) (by norm_num)) r_810_23
private lemma r_401_409 : Reach (401, 409) := reach_step (c := 810) (by simpa using f_three (a := 2) (b := 3) (c := 135) (by norm_num) (by norm_num) (by norm_num)) r_409_810
private lemma r_828_29 : Reach (828, 29) := reach_of_ge (by decide)
private lemma r_419_828 : Reach (419, 828) := reach_step (c := 29) (by simpa using f_semiprime (p := 29) (q := 43) (by norm_num) (by norm_num) (by norm_num)) r_828_29
private lemma r_409_419 : Reach (409, 419) := reach_step (c := 828) (by simpa using f_three (a := 2) (b := 2) (c := 207) (by norm_num) (by norm_num) (by norm_num)) r_419_828
private lemma r_840_13 : Reach (840, 13) := reach_of_ge (by decide)
private lemma r_421_840 : Reach (421, 840) := reach_step (c := 13) (by simpa using f_semiprime (p := 13) (q := 97) (by norm_num) (by norm_num) (by norm_num)) r_840_13
private lemma r_419_421 : Reach (419, 421) := reach_step (c := 840) (by simpa using f_three (a := 2) (b := 2) (c := 210) (by norm_num) (by norm_num) (by norm_num)) r_421_840
private lemma r_852_1283 : Reach (852, 1283) := reach_of_ge (by decide)
private lemma r_431_852 : Reach (431, 852) := reach_step (c := 1283) (by simpa using f_prime (by norm_num : (1283).Prime)) r_852_1283
private lemma r_421_431 : Reach (421, 431) := reach_step (c := 852) (by simpa using f_three (a := 2) (b := 2) (c := 213) (by norm_num) (by norm_num) (by norm_num)) r_431_852
private lemma r_864_1297 : Reach (864, 1297) := reach_of_ge (by decide)
private lemma r_433_864 : Reach (433, 864) := reach_step (c := 1297) (by simpa using f_prime (by norm_num : (1297).Prime)) r_864_1297
private lemma r_431_433 : Reach (431, 433) := reach_step (c := 864) (by simpa using f_three (a := 2) (b := 2) (c := 216) (by norm_num) (by norm_num) (by norm_num)) r_433_864
private lemma r_872_1311 : Reach (872, 1311) := reach_of_ge (by decide)
private lemma r_439_872 : Reach (439, 872) := reach_step (c := 1311) (by simpa using f_three (a := 3) (b := 19) (c := 23) (by norm_num) (by norm_num) (by norm_num)) r_872_1311
private lemma r_433_439 : Reach (433, 439) := reach_step (c := 872) (by simpa using f_three (a := 2) (b := 2) (c := 218) (by norm_num) (by norm_num) (by norm_num)) r_439_872
private lemma r_882_1325 : Reach (882, 1325) := reach_of_ge (by decide)
private lemma r_443_882 : Reach (443, 882) := reach_step (c := 1325) (by simpa using f_three (a := 5) (b := 5) (c := 53) (by norm_num) (by norm_num) (by norm_num)) r_882_1325
private lemma r_439_443 : Reach (439, 443) := reach_step (c := 882) (by simpa using f_three (a := 2) (b := 3) (c := 147) (by norm_num) (by norm_num) (by norm_num)) r_443_882
private lemma r_892_1341 : Reach (892, 1341) := reach_of_ge (by decide)
private lemma r_449_892 : Reach (449, 892) := reach_step (c := 1341) (by simpa using f_three (a := 3) (b := 3) (c := 149) (by norm_num) (by norm_num) (by norm_num)) r_892_1341
private lemma r_443_449 : Reach (443, 449) := reach_step (c := 892) (by simpa using f_three (a := 2) (b := 2) (c := 223) (by norm_num) (by norm_num) (by norm_num)) r_449_892
private lemma r_906_29 : Reach (906, 29) := reach_of_ge (by decide)
private lemma r_457_906 : Reach (457, 906) := reach_step (c := 29) (by simpa using f_semiprime (p := 29) (q := 47) (by norm_num) (by norm_num) (by norm_num)) r_906_29
private lemma r_449_457 : Reach (449, 457) := reach_step (c := 906) (by simpa using f_three (a := 2) (b := 3) (c := 151) (by norm_num) (by norm_num) (by norm_num)) r_457_906
private lemma r_918_7 : Reach (918, 7) := reach_of_ge (by decide)
private lemma r_461_918 : Reach (461, 918) := reach_step (c := 7) (by simpa using f_semiprime (p := 7) (q := 197) (by norm_num) (by norm_num) (by norm_num)) r_918_7
private lemma r_457_461 : Reach (457, 461) := reach_step (c := 918) (by simpa using f_three (a := 2) (b := 3) (c := 153) (by norm_num) (by norm_num) (by norm_num)) r_461_918
private lemma r_924_19 : Reach (924, 19) := reach_of_ge (by decide)
private lemma r_463_924 : Reach (463, 924) := reach_step (c := 19) (by simpa using f_semiprime (p := 19) (q := 73) (by norm_num) (by norm_num) (by norm_num)) r_924_19
private lemma r_461_463 : Reach (461, 463) := reach_step (c := 924) (by simpa using f_three (a := 2) (b := 2) (c := 231) (by norm_num) (by norm_num) (by norm_num)) r_463_924
private lemma r_930_11 : Reach (930, 11) := reach_of_ge (by decide)
private lemma r_467_930 : Reach (467, 930) := reach_step (c := 11) (by simpa using f_semiprime (p := 11) (q := 127) (by norm_num) (by norm_num) (by norm_num)) r_930_11
private lemma r_463_467 : Reach (463, 467) := reach_step (c := 930) (by simpa using f_three (a := 2) (b := 3) (c := 155) (by norm_num) (by norm_num) (by norm_num)) r_467_930
private lemma r_946_1425 : Reach (946, 1425) := reach_of_ge (by decide)
private lemma r_479_946 : Reach (479, 946) := reach_step (c := 1425) (by simpa using f_three (a := 3) (b := 5) (c := 95) (by norm_num) (by norm_num) (by norm_num)) r_946_1425
private lemma r_467_479 : Reach (467, 479) := reach_step (c := 946) (by simpa using f_three (a := 2) (b := 11) (c := 43) (by norm_num) (by norm_num) (by norm_num)) r_479_946
private lemma r_966_1453 : Reach (966, 1453) := reach_of_ge (by decide)
private lemma r_487_966 : Reach (487, 966) := reach_step (c := 1453) (by simpa using f_prime (by norm_num : (1453).Prime)) r_966_1453
private lemma r_479_487 : Reach (479, 487) := reach_step (c := 966) (by simpa using f_three (a := 2) (b := 3) (c := 161) (by norm_num) (by norm_num) (by norm_num)) r_487_966
private lemma r_978_13 : Reach (978, 13) := reach_of_ge (by decide)
private lemma r_491_978 : Reach (491, 978) := reach_step (c := 13) (by simpa using f_semiprime (p := 13) (q := 113) (by norm_num) (by norm_num) (by norm_num)) r_978_13
private lemma r_487_491 : Reach (487, 491) := reach_step (c := 978) (by simpa using f_three (a := 2) (b := 3) (c := 163) (by norm_num) (by norm_num) (by norm_num)) r_491_978
private lemma r_990_1489 : Reach (990, 1489) := reach_of_ge (by decide)
private lemma r_499_990 : Reach (499, 990) := reach_step (c := 1489) (by simpa using f_prime (by norm_num : (1489).Prime)) r_990_1489
private lemma r_491_499 : Reach (491, 499) := reach_step (c := 990) (by simpa using f_three (a := 2) (b := 3) (c := 165) (by norm_num) (by norm_num) (by norm_num)) r_499_990
private lemma r_1002_1505 : Reach (1002, 1505) := reach_of_ge (by decide)
private lemma r_503_1002 : Reach (503, 1002) := reach_step (c := 1505) (by simpa using f_three (a := 5) (b := 7) (c := 43) (by norm_num) (by norm_num) (by norm_num)) r_1002_1505
private lemma r_499_503 : Reach (499, 503) := reach_step (c := 1002) (by simpa using f_three (a := 2) (b := 3) (c := 167) (by norm_num) (by norm_num) (by norm_num)) r_503_1002
private lemma r_1012_1521 : Reach (1012, 1521) := reach_of_ge (by decide)
private lemma r_509_1012 : Reach (509, 1012) := reach_step (c := 1521) (by simpa using f_three (a := 3) (b := 3) (c := 169) (by norm_num) (by norm_num) (by norm_num)) r_1012_1521
private lemma r_503_509 : Reach (503, 509) := reach_step (c := 1012) (by simpa using f_three (a := 2) (b := 2) (c := 253) (by norm_num) (by norm_num) (by norm_num)) r_509_1012
private lemma r_1030_1551 : Reach (1030, 1551) := reach_of_ge (by decide)
private lemma r_521_1030 : Reach (521, 1030) := reach_step (c := 1551) (by simpa using f_three (a := 3) (b := 11) (c := 47) (by norm_num) (by norm_num) (by norm_num)) r_1030_1551
private lemma r_509_521 : Reach (509, 521) := reach_step (c := 1030) (by simpa using f_three (a := 2) (b := 5) (c := 103) (by norm_num) (by norm_num) (by norm_num)) r_521_1030
private lemma r_1044_1567 : Reach (1044, 1567) := reach_of_ge (by decide)
private lemma r_523_1044 : Reach (523, 1044) := reach_step (c := 1567) (by simpa using f_prime (by norm_num : (1567).Prime)) r_1044_1567
private lemma r_521_523 : Reach (521, 523) := reach_step (c := 1044) (by simpa using f_three (a := 2) (b := 2) (c := 261) (by norm_num) (by norm_num) (by norm_num)) r_523_1044
private lemma r_1064_1605 : Reach (1064, 1605) := reach_of_ge (by decide)
private lemma r_541_1064 : Reach (541, 1064) := reach_step (c := 1605) (by simpa using f_three (a := 3) (b := 5) (c := 107) (by norm_num) (by norm_num) (by norm_num)) r_1064_1605
private lemma r_523_541 : Reach (523, 541) := reach_step (c := 1064) (by simpa using f_three (a := 2) (b := 2) (c := 266) (by norm_num) (by norm_num) (by norm_num)) r_541_1064
private lemma r_1088_1635 : Reach (1088, 1635) := reach_of_ge (by decide)
private lemma r_547_1088 : Reach (547, 1088) := reach_step (c := 1635) (by simpa using f_three (a := 3) (b := 5) (c := 109) (by norm_num) (by norm_num) (by norm_num)) r_1088_1635
private lemma r_541_547 : Reach (541, 547) := reach_step (c := 1088) (by simpa using f_three (a := 2) (b := 2) (c := 272) (by norm_num) (by norm_num) (by norm_num)) r_547_1088
private lemma r_1104_11 : Reach (1104, 11) := reach_of_ge (by decide)
private lemma r_557_1104 : Reach (557, 1104) := reach_step (c := 11) (by simpa using f_semiprime (p := 11) (q := 151) (by norm_num) (by norm_num) (by norm_num)) r_1104_11
private lemma r_547_557 : Reach (547, 557) := reach_step (c := 1104) (by simpa using f_three (a := 2) (b := 2) (c := 276) (by norm_num) (by norm_num) (by norm_num)) r_557_1104
private lemma r_1120_1683 : Reach (1120, 1683) := reach_of_ge (by decide)
private lemma r_563_1120 : Reach (563, 1120) := reach_step (c := 1683) (by simpa using f_three (a := 3) (b := 3) (c := 187) (by norm_num) (by norm_num) (by norm_num)) r_1120_1683
private lemma r_557_563 : Reach (557, 563) := reach_step (c := 1120) (by simpa using f_three (a := 2) (b := 2) (c := 280) (by norm_num) (by norm_num) (by norm_num)) r_563_1120
private lemma r_1132_1701 : Reach (1132, 1701) := reach_of_ge (by decide)
private lemma r_569_1132 : Reach (569, 1132) := reach_step (c := 1701) (by simpa using f_three (a := 3) (b := 3) (c := 189) (by norm_num) (by norm_num) (by norm_num)) r_1132_1701
private lemma r_563_569 : Reach (563, 569) := reach_step (c := 1132) (by simpa using f_three (a := 2) (b := 2) (c := 283) (by norm_num) (by norm_num) (by norm_num)) r_569_1132
private lemma r_571_1140 : Reach (571, 1140) := reach_of_ge (by decide)
private lemma r_569_571 : Reach (569, 571) := reach_step (c := 1140) (by simpa using f_three (a := 2) (b := 2) (c := 285) (by norm_num) (by norm_num) (by norm_num)) r_571_1140

private lemma rchunk_0_30 (p : ℕ) (h1 : 0 ≤ p) (h2 : p < 30) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 3) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_2_3
  · rw [nth_prime_succ (q := 5) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_3_5
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 7) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_5_7
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 11) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_7_11
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 13) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_11_13
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 17) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_13_17
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 19) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_17_19
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 23) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_19_23
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 29) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_23_29
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 31) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_29_31
private lemma rchunk_30_60 (p : ℕ) (h1 : 30 ≤ p) (h2 : p < 60) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 37) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_31_37
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 41) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_37_41
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 43) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_41_43
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 47) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_43_47
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 53) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_47_53
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 59) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_53_59
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 61) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_59_61
private lemma rchunk_60_90 (p : ℕ) (h1 : 60 ≤ p) (h2 : p < 90) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 67) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_61_67
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 71) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_67_71
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 73) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_71_73
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 79) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_73_79
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 83) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_79_83
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 89) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_83_89
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 97) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_89_97
private lemma rchunk_90_120 (p : ℕ) (h1 : 90 ≤ p) (h2 : p < 120) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 101) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_97_101
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 103) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_101_103
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 107) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_103_107
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 109) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_107_109
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 113) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_109_113
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 127) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_113_127
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
private lemma rchunk_120_150 (p : ℕ) (h1 : 120 ≤ p) (h2 : p < 150) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 131) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_127_131
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 137) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_131_137
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 139) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_137_139
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 149) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_139_149
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 151) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_149_151
private lemma rchunk_150_180 (p : ℕ) (h1 : 150 ≤ p) (h2 : p < 180) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 157) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_151_157
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 163) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_157_163
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 167) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_163_167
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 173) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_167_173
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 179) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_173_179
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 181) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_179_181
private lemma rchunk_180_210 (p : ℕ) (h1 : 180 ≤ p) (h2 : p < 210) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 191) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_181_191
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 193) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_191_193
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 197) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_193_197
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 199) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_197_199
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 211) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_199_211
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
private lemma rchunk_210_240 (p : ℕ) (h1 : 210 ≤ p) (h2 : p < 240) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 223) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_211_223
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 227) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_223_227
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 229) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_227_229
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 233) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_229_233
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 239) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_233_239
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 241) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_239_241
private lemma rchunk_240_270 (p : ℕ) (h1 : 240 ≤ p) (h2 : p < 270) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 251) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_241_251
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 257) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_251_257
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 263) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_257_263
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 269) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_263_269
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 271) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_269_271
private lemma rchunk_270_300 (p : ℕ) (h1 : 270 ≤ p) (h2 : p < 300) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 277) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_271_277
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 281) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_277_281
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 283) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_281_283
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 293) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_283_293
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 307) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_293_307
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
private lemma rchunk_300_330 (p : ℕ) (h1 : 300 ≤ p) (h2 : p < 330) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 311) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_307_311
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 313) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_311_313
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 317) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_313_317
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 331) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_317_331
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
private lemma rchunk_330_360 (p : ℕ) (h1 : 330 ≤ p) (h2 : p < 360) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 337) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_331_337
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 347) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_337_347
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 349) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_347_349
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 353) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_349_353
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 359) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_353_359
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 367) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_359_367
private lemma rchunk_360_390 (p : ℕ) (h1 : 360 ≤ p) (h2 : p < 390) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 373) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_367_373
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 379) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_373_379
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 383) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_379_383
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 389) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_383_389
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 397) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_389_397
private lemma rchunk_390_420 (p : ℕ) (h1 : 390 ≤ p) (h2 : p < 420) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 401) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_397_401
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 409) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_401_409
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 419) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_409_419
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 421) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_419_421
private lemma rchunk_420_450 (p : ℕ) (h1 : 420 ≤ p) (h2 : p < 450) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 431) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_421_431
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 433) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_431_433
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 439) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_433_439
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 443) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_439_443
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 449) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_443_449
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 457) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_449_457
private lemma rchunk_450_480 (p : ℕ) (h1 : 450 ≤ p) (h2 : p < 480) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 461) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_457_461
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 463) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_461_463
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 467) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_463_467
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 479) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_467_479
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 487) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_479_487
private lemma rchunk_480_510 (p : ℕ) (h1 : 480 ≤ p) (h2 : p < 510) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 491) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_487_491
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 499) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_491_499
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 503) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_499_503
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 509) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_503_509
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 521) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_509_521
private lemma rchunk_510_540 (p : ℕ) (h1 : 510 ≤ p) (h2 : p < 540) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 523) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_521_523
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 541) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_523_541
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
private lemma rchunk_540_570 (p : ℕ) (h1 : 540 ≤ p) (h2 : p < 570) (hp : p.Prime) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 547) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_541_547
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 557) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_547_557
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 563) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_557_563
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 569) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_563_569
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [nth_prime_succ (q := 571) (by norm_num) (by norm_num) (by norm_num) (by intro j hj1 hj2; interval_cases j <;> norm_num)]; exact r_569_571

private lemma reach_lt570 (p : ℕ) (hp : p.Prime) (hlt : p < 570) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  by_cases h30 : p < 30
  · exact rchunk_0_30 p (by omega) h30 hp
  by_cases h60 : p < 60
  · exact rchunk_30_60 p (by omega) h60 hp
  by_cases h90 : p < 90
  · exact rchunk_60_90 p (by omega) h90 hp
  by_cases h120 : p < 120
  · exact rchunk_90_120 p (by omega) h120 hp
  by_cases h150 : p < 150
  · exact rchunk_120_150 p (by omega) h150 hp
  by_cases h180 : p < 180
  · exact rchunk_150_180 p (by omega) h180 hp
  by_cases h210 : p < 210
  · exact rchunk_180_210 p (by omega) h210 hp
  by_cases h240 : p < 240
  · exact rchunk_210_240 p (by omega) h240 hp
  by_cases h270 : p < 270
  · exact rchunk_240_270 p (by omega) h270 hp
  by_cases h300 : p < 300
  · exact rchunk_270_300 p (by omega) h300 hp
  by_cases h330 : p < 330
  · exact rchunk_300_330 p (by omega) h330 hp
  by_cases h360 : p < 360
  · exact rchunk_330_360 p (by omega) h360 hp
  by_cases h390 : p < 390
  · exact rchunk_360_390 p (by omega) h390 hp
  by_cases h420 : p < 420
  · exact rchunk_390_420 p (by omega) h420 hp
  by_cases h450 : p < 450
  · exact rchunk_420_450 p (by omega) h450 hp
  by_cases h480 : p < 480
  · exact rchunk_450_480 p (by omega) h480 hp
  by_cases h510 : p < 510
  · exact rchunk_480_510 p (by omega) h510 hp
  by_cases h540 : p < 540
  · exact rchunk_510_540 p (by omega) h540 hp
  by_cases h570 : p < 570
  · exact rchunk_540_570 p (by omega) h570 hp
  · omega

theorem OMA.solution : OMA.R_oeis_a221218_R3.H1 := by
  intro n hn
  have hp0 : (Nat.nth Nat.Prime (n - 1)).Prime := Nat.prime_nth_prime (n - 1)
  have hcnt0 : Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1)) + 1 = n := by
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n - 1)]
    omega
  by_cases h570 : 570 ≤ Nat.nth Nat.Prime (n - 1)
  · exact ⟨0, by simpa [b, st] using h570⟩
  · have hlt0 : Nat.nth Nat.Prime (n - 1) < 570 := by omega
    have hst0 : st n 0 = (Nat.nth Nat.Prime (n - 1), Nat.nth Nat.Prime (Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1)) + 1)) := by
      simp [st, hcnt0]
    suffices hreach : Reach (st n 0) by
      obtain ⟨m, hm⟩ := hreach
      exact ⟨m, by rw [b, st_eq_iter]; exact hm⟩
    rw [hst0]
    exact reach_lt570 _ hp0 hlt0

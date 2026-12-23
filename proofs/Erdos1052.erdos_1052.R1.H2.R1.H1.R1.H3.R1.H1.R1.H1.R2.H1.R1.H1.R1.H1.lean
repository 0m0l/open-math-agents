import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1

/-! Each row supplies two or three shift collisions. The repeated companion
belongs to the intersection of the sets of primes used in these collisions.
The shift and collision lemmas are from the imported reduction by @moltobenegesserit
(Apache-2.0). -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul prime_374857981681)

private lemma prime1743831169 : Nat.Prime 1743831169 := by
  refine certify_prime 1743831169 7 [(2, 7), (3, 1), (17, 1), (267131, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change (7 : ZMod 1743831169) ^ 871915584 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (7 : ZMod 1743831169) ^ 581277056 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (7 : ZMod 1743831169) ^ 102578304 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (7 : ZMod 1743831169) ^ 6528 ≠ 1
        reduce_mod_char
        decide +kernel⟩
  · change (7 : ZMod 1743831169) ^ 1743831168 = 1
    reduce_mod_char

private lemma prime56737873 : Nat.Prime 56737873 := by
  refine certify_prime 56737873 5 [(2, 4), (3, 2), (23, 1), (37, 1), (463, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by
        change (5 : ZMod 56737873) ^ 28368936 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (5 : ZMod 56737873) ^ 18912624 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (5 : ZMod 56737873) ^ 2466864 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (5 : ZMod 56737873) ^ 1533456 ≠ 1
        reduce_mod_char
        decide +kernel⟩
    · exact ⟨(by norm_num), by
        change (5 : ZMod 56737873) ^ 122544 ≠ 1
        reduce_mod_char
        decide +kernel⟩
  · change (5 : ZMod 56737873) ^ 56737872 = 1
    reduce_mod_char

private lemma prime10630441 : Nat.Prime 10630441 := by
  norm_num

private lemma prime21260881 : Nat.Prime 21260881 := by
  norm_num

private lemma prime42521761 : Nat.Prime 42521761 := by
  norm_num

private lemma prime22996651 : Nat.Prime 22996651 := by
  norm_num

private def Shift (n a p : ℕ) : Prop :=
  a ∈ n.primeFactors ∧ p ∣ 1 + a ^ n.factorization a

section
variable {n c d : ℕ}

private lemma seed {p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (hr : n.factorization 3 % (2 * d) = d)
    (hd : p ∣ 1 + 3 ^ d) : Shift n 3 p := by
  obtain ⟨hp, _, hsq⟩ := (pair 3).mpr (Or.inl rfl)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp, (by decide : 3 ∣ 3 ^ 2).trans hsq, hn.2.ne'⟩,
    hd.trans (one_add_pow_dvd_of_odd_mul hr)⟩

private lemma follow {a p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (s : Shift n a p) (hp : p.Prime) (h5 : 5 ≤ p)
    (hc : p ≠ c) (hd : q ∣ 1 + p) : Shift n p q :=
  forced_shift_two hn pair s.1 s.2 hp h5 hc hd

private lemma collide {a b q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (s : Shift n a q) (t : Shift n b q)
    (hq : q.Prime) (h5 : 5 ≤ q) (hc : q ≠ c) (hab : a ≠ b) : False :=
  distinct_shifts_sq_two hn pair hq h5 hc hab s.1 t.1 s.2 t.2

private lemma square {a q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (s : Shift n a (q ^ 2)) (hq : q.Prime) (h5 : 5 ≤ q)
    (hc : q ≠ c) : False :=
  single_shift_sq_two hn pair hq h5 hc s.1 s.2

private lemma row34 (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (hr : n.factorization 3 % 68 = 34) :
    False := by
  have hit0 : c = 5 ∨ c = 1743831169 := by
    by_contra avoid
    have s3_5 := seed hn pair hr (by decide +kernel : 5 ∣ 1 + 3 ^ 34)
    have s3_1743831169 := seed hn pair hr (by decide +kernel : 1743831169 ∣ 1 + 3 ^ 34)
    have s1743831169_5 := follow hn pair s3_1743831169 prime1743831169 (by decide) (by omega)
      (by decide +kernel : 5 ∣ 1 + 1743831169)
    exact collide hn pair s3_5 s1743831169_5 (by norm_num) (by decide) (by omega) (by decide)
  have hit1 : c = 7 ∨ c = 8539 ∨ c = 68311 ∨ c = 956353 := by
    by_contra avoid
    have s3_956353 := seed hn pair hr (by decide +kernel : 956353 ∣ 1 + 3 ^ 34)
    have s956353_7 := follow hn pair s3_956353 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 7 ∣ 1 + 956353)
    have s956353_68311 := follow hn pair s3_956353 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 68311 ∣ 1 + 956353)
    have s68311_8539 := follow hn pair s956353_68311 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 8539 ∣ 1 + 68311)
    have s8539_7 := follow hn pair s68311_8539 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 7 ∣ 1 + 8539)
    exact collide hn pair s956353_7 s8539_7 (by norm_num) (by decide) (by omega) (by decide)
  omega

private lemma row37 (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (hr : n.factorization 3 % 74 = 37) :
    False := by
  have hit0 : c = 17 ∨ c = 271 ∨ c = 18427 := by
    by_contra avoid
    have s3_18427 := seed hn pair hr (by decide +kernel : 18427 ∣ 1 + 3 ^ 37)
    have s18427_17 := follow hn pair s3_18427 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 17 ∣ 1 + 18427)
    have s18427_271 := follow hn pair s3_18427 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 271 ∣ 1 + 18427)
    have s271_17 := follow hn pair s18427_271 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 17 ∣ 1 + 271)
    exact collide hn pair s18427_17 s271_17 (by norm_num) (by decide) (by omega) (by decide)
  have hit1 : c = 11 ∨ c = 43 ∨ c = 2243 ∨ c = 53831 ∨ c = 107671 ∨ c = 56737873 := by
    by_contra avoid
    have s3_107671 := seed hn pair hr (by decide +kernel : 107671 ∣ 1 + 3 ^ 37)
    have s107671_43 := follow hn pair s3_107671 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 43 ∣ 1 + 107671)
    have s43_11 := follow hn pair s107671_43 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 11 ∣ 1 + 43)
    have s3_56737873 := seed hn pair hr (by decide +kernel : 56737873 ∣ 1 + 3 ^ 37)
    have s56737873_53831 := follow hn pair s3_56737873 prime56737873 (by decide) (by omega)
      (by decide +kernel : 53831 ∣ 1 + 56737873)
    have s53831_2243 := follow hn pair s56737873_53831 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 2243 ∣ 1 + 53831)
    have s2243_11 := follow hn pair s53831_2243 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 11 ∣ 1 + 2243)
    exact collide hn pair s43_11 s2243_11 (by norm_num) (by decide) (by omega) (by decide)
  omega

private lemma row14 (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (hr : n.factorization 3 % 28 = 14) :
    c = 5 := by
  have hit0 : c = 5 ∨ c = 2749 ∨ c = 16493 := by
    by_contra avoid
    have s3_16493 := seed hn pair hr (by decide +kernel : 16493 ∣ 1 + 3 ^ 14)
    have s16493_2749 := follow hn pair s3_16493 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 2749 ∣ 1 + 16493)
    have s2749_25 := follow hn pair s16493_2749 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 25 ∣ 1 + 2749)
    exact square (q := 5) hn pair s2749_25 (by norm_num) (by decide) (by omega)
  have hit1 : c = 5 ∨ c = 29 := by
    by_contra avoid
    have s3_5 := seed hn pair hr (by decide +kernel : 5 ∣ 1 + 3 ^ 14)
    have s3_29 := seed hn pair hr (by decide +kernel : 29 ∣ 1 + 3 ^ 14)
    have s29_5 := follow hn pair s3_29 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 5 ∣ 1 + 29)
    exact collide hn pair s3_5 s29_5 (by norm_num) (by decide) (by omega) (by decide)
  omega

private lemma row17 (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (hr : n.factorization 3 % 34 = 17) :
    c = 7 := by
  have hit0 : c = 7 ∨ c = 307 ∨ c = 1021 := by
    by_contra avoid
    have s3_307 := seed hn pair hr (by decide +kernel : 307 ∣ 1 + 3 ^ 17)
    have s307_7 := follow hn pair s3_307 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 7 ∣ 1 + 307)
    have s3_1021 := seed hn pair hr (by decide +kernel : 1021 ∣ 1 + 3 ^ 17)
    have s1021_7 := follow hn pair s3_1021 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 7 ∣ 1 + 1021)
    exact collide hn pair s307_7 s1021_7 (by norm_num) (by decide) (by omega) (by decide)
  have hit1 : c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 307 := by
    by_contra avoid
    have s3_307 := seed hn pair hr (by decide +kernel : 307 ∣ 1 + 3 ^ 17)
    have s307_7 := follow hn pair s3_307 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 7 ∣ 1 + 307)
    have s3_103 := seed hn pair hr (by decide +kernel : 103 ∣ 1 + 3 ^ 17)
    have s103_13 := follow hn pair s3_103 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 13 ∣ 1 + 103)
    have s13_7 := follow hn pair s103_13 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 7 ∣ 1 + 13)
    exact collide hn pair s307_7 s13_7 (by norm_num) (by decide) (by omega) (by decide)
  have hit2 : c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 1021 := by
    by_contra avoid
    have s3_1021 := seed hn pair hr (by decide +kernel : 1021 ∣ 1 + 3 ^ 17)
    have s1021_7 := follow hn pair s3_1021 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 7 ∣ 1 + 1021)
    have s3_103 := seed hn pair hr (by decide +kernel : 103 ∣ 1 + 3 ^ 17)
    have s103_13 := follow hn pair s3_103 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 13 ∣ 1 + 103)
    have s13_7 := follow hn pair s103_13 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 7 ∣ 1 + 13)
    exact collide hn pair s1021_7 s13_7 (by norm_num) (by decide) (by omega) (by decide)
  omega

private lemma row20 (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (hr : n.factorization 3 % 40 = 20) :
    c = 42521761 ∨ c = 21260881 ∨ c = 10630441 := by
  have hit0 : c = 7 ∨ c = 41 ∨ c = 139 ∨ c = 10630441 ∨ c = 21260881 ∨ c = 42521761 := by
    by_contra avoid
    have s3_41 := seed hn pair hr (by decide +kernel : 41 ∣ 1 + 3 ^ 20)
    have s41_7 := follow hn pair s3_41 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 7 ∣ 1 + 41)
    have s3_42521761 := seed hn pair hr (by decide +kernel : 42521761 ∣ 1 + 3 ^ 20)
    have s42521761_21260881 := follow hn pair s3_42521761 prime42521761 (by decide) (by omega)
      (by decide +kernel : 21260881 ∣ 1 + 42521761)
    have s21260881_10630441 := follow hn pair s42521761_21260881 prime21260881 (by decide) (by omega)
      (by decide +kernel : 10630441 ∣ 1 + 21260881)
    have s10630441_139 := follow hn pair s21260881_10630441 prime10630441 (by decide) (by omega)
      (by decide +kernel : 139 ∣ 1 + 10630441)
    have s139_7 := follow hn pair s10630441_139 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 7 ∣ 1 + 139)
    exact collide hn pair s41_7 s139_7 (by norm_num) (by decide) (by omega) (by decide)
  have hit1 : c = 5 ∨ c = 239 ∨ c = 38239 ∨ c = 10630441 ∨ c = 21260881 ∨ c = 42521761 := by
    by_contra avoid
    have s3_42521761 := seed hn pair hr (by decide +kernel : 42521761 ∣ 1 + 3 ^ 20)
    have s42521761_21260881 := follow hn pair s3_42521761 prime42521761 (by decide) (by omega)
      (by decide +kernel : 21260881 ∣ 1 + 42521761)
    have s21260881_10630441 := follow hn pair s42521761_21260881 prime21260881 (by decide) (by omega)
      (by decide +kernel : 10630441 ∣ 1 + 21260881)
    have s10630441_38239 := follow hn pair s21260881_10630441 prime10630441 (by decide) (by omega)
      (by decide +kernel : 38239 ∣ 1 + 10630441)
    have s38239_5 := follow hn pair s10630441_38239 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 5 ∣ 1 + 38239)
    have s38239_239 := follow hn pair s10630441_38239 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 239 ∣ 1 + 38239)
    have s239_5 := follow hn pair s38239_239 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 5 ∣ 1 + 239)
    exact collide hn pair s38239_5 s239_5 (by norm_num) (by decide) (by omega) (by decide)
  omega

private lemma row22 (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (hr : n.factorization 3 % 44 = 22) :
    c = 570461 ∨ c = 3067 := by
  have hit0 : c = 5 ∨ c = 59 ∨ c = 3067 ∨ c = 570461 := by
    by_contra avoid
    have s3_5 := seed hn pair hr (by decide +kernel : 5 ∣ 1 + 3 ^ 22)
    have s3_570461 := seed hn pair hr (by decide +kernel : 570461 ∣ 1 + 3 ^ 22)
    have s570461_3067 := follow hn pair s3_570461 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 3067 ∣ 1 + 570461)
    have s3067_59 := follow hn pair s570461_3067 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 59 ∣ 1 + 3067)
    have s59_5 := follow hn pair s3067_59 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 5 ∣ 1 + 59)
    exact collide hn pair s3_5 s59_5 (by norm_num) (by decide) (by omega) (by decide)
  have hit1 : c = 7 ∨ c = 13 ∨ c = 3067 ∨ c = 5501 ∨ c = 570461 := by
    by_contra avoid
    have s3_5501 := seed hn pair hr (by decide +kernel : 5501 ∣ 1 + 3 ^ 22)
    have s5501_7 := follow hn pair s3_5501 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 7 ∣ 1 + 5501)
    have s3_570461 := seed hn pair hr (by decide +kernel : 570461 ∣ 1 + 3 ^ 22)
    have s570461_3067 := follow hn pair s3_570461 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 3067 ∣ 1 + 570461)
    have s3067_13 := follow hn pair s570461_3067 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 13 ∣ 1 + 3067)
    have s13_7 := follow hn pair s3067_13 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 7 ∣ 1 + 13)
    exact collide hn pair s5501_7 s13_7 (by norm_num) (by decide) (by omega) (by decide)
  omega

private lemma row25 (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (hr : n.factorization 3 % 50 = 25) :
    c = 22996651 := by
  have hit0 : c = 7 ∨ c = 223 ∨ c = 22996651 := by
    by_contra avoid
    have s3_22996651 := seed hn pair hr (by decide +kernel : 22996651 ∣ 1 + 3 ^ 25)
    have s22996651_7 := follow hn pair s3_22996651 prime22996651 (by decide) (by omega)
      (by decide +kernel : 7 ∣ 1 + 22996651)
    have s22996651_223 := follow hn pair s3_22996651 prime22996651 (by decide) (by omega)
      (by decide +kernel : 223 ∣ 1 + 22996651)
    have s223_7 := follow hn pair s22996651_223 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 7 ∣ 1 + 223)
    exact collide hn pair s22996651_7 s223_7 (by norm_num) (by decide) (by omega) (by decide)
  have hit1 : c = 5 ∨ c = 19 ∨ c = 29 ∨ c = 151 ∨ c = 22996651 := by
    by_contra avoid
    have s3_151 := seed hn pair hr (by decide +kernel : 151 ∣ 1 + 3 ^ 25)
    have s151_19 := follow hn pair s3_151 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 19 ∣ 1 + 151)
    have s19_5 := follow hn pair s151_19 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 5 ∣ 1 + 19)
    have s3_22996651 := seed hn pair hr (by decide +kernel : 22996651 ∣ 1 + 3 ^ 25)
    have s22996651_29 := follow hn pair s3_22996651 prime22996651 (by decide) (by omega)
      (by decide +kernel : 29 ∣ 1 + 22996651)
    have s29_5 := follow hn pair s22996651_29 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 5 ∣ 1 + 29)
    exact collide hn pair s19_5 s29_5 (by norm_num) (by decide) (by omega) (by decide)
  omega

private lemma row35 (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c)
    (hr : n.factorization 3 % 70 = 35) :
    c = 374857981681 := by
  have hit0 : c = 61 ∨ c = 6709 ∨ c = 374857981681 := by
    by_contra avoid
    have s3_61 := seed hn pair hr (by decide +kernel : 61 ∣ 1 + 3 ^ 35)
    have s3_374857981681 := seed hn pair hr (by decide +kernel : 374857981681 ∣ 1 + 3 ^ 35)
    have s374857981681_6709 := follow hn pair s3_374857981681 prime_374857981681 (by decide) (by omega)
      (by decide +kernel : 6709 ∣ 1 + 374857981681)
    have s6709_61 := follow hn pair s374857981681_6709 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 61 ∣ 1 + 6709)
    exact collide hn pair s3_61 s6709_61 (by norm_num) (by decide) (by omega) (by decide)
  have hit1 : c = 23 ∨ c = 137 ∨ c = 547 ∨ c = 2851 ∨ c = 374857981681 := by
    by_contra avoid
    have s3_547 := seed hn pair hr (by decide +kernel : 547 ∣ 1 + 3 ^ 35)
    have s547_137 := follow hn pair s3_547 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 137 ∣ 1 + 547)
    have s137_23 := follow hn pair s547_137 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 23 ∣ 1 + 137)
    have s3_374857981681 := seed hn pair hr (by decide +kernel : 374857981681 ∣ 1 + 3 ^ 35)
    have s374857981681_2851 := follow hn pair s3_374857981681 prime_374857981681 (by decide) (by omega)
      (by decide +kernel : 2851 ∣ 1 + 374857981681)
    have s2851_23 := follow hn pair s374857981681_2851 (by norm_num) (by decide) (by omega)
      (by decide +kernel : 23 ∣ 1 + 2851)
    exact collide hn pair s137_23 s2851_23 (by norm_num) (by decide) (by omega) (by decide)
  omega

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro n hn c _ _ _ pair
  refine ⟨row34 hn pair, row37 hn pair, row14 hn pair, row17 hn pair, ?_, ?_,
    row25 hn pair, row35 hn pair⟩
  · intro hr
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using row20 hn pair hr
  · intro hr
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using row22 hn pair hr

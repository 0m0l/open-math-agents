import OMAReductions.R_oeis_a174056_R1_H1_R1

-- Step oeis-a174056.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a174056.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ e : ℕ, e ≤ 3321 → (mersenne e).Prime → (e=3 ∨ e%6=5) →
--   (2^e+5).Prime → 2^e+5 ∈ ({13,37} : Set ℕ)

private def modPow2 : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | n + 1, m =>
    let half := modPow2 ((n + 1) / 2) m
    let sq := (half * half) % m
    if (n + 1) % 2 = 0 then sq else (sq * 2) % m

private lemma modPow2_eq (e m : ℕ) : modPow2 e m = 2 ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero =>
      simp [modPow2]
    | succ n =>
      unfold modPow2
      have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
      rw [ih ((n + 1) / 2) hlt]
      dsimp only
      have hsq : 2 ^ ((n + 1) / 2) % m * (2 ^ ((n + 1) / 2) % m) % m =
          2 ^ (2 * ((n + 1) / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      rw [hsq]
      split_ifs with heven
      · have h2 : 2 * ((n + 1) / 2) = n + 1 := by omega
        rw [h2]
      · have h2 : 2 * ((n + 1) / 2) + 1 = n + 1 := by omega
        rw [Nat.mod_mul_mod, ← pow_succ, h2]

private def sqPowMod (x : ℕ) : ℕ → ℕ → ℕ
  | 0, m => x % m
  | n + 1, m => sqPowMod ((x * x) % m) n m

private lemma sqPowMod_eq (e x m : ℕ) : sqPowMod x e m = x ^ (2 ^ e) % m := by
  induction e generalizing x with
  | zero =>
    simp [sqPowMod]
  | succ n ih =>
    simp only [sqPowMod, ih]
    rw [← Nat.pow_mod, ← sq, ← pow_mul, ← pow_succ']

private lemma not_prime_mersenne_of_dvd {d e : ℕ} (hd1 : 1 < d) (hde : d < e) (hdvd : d ∣ e) :
    ¬ (mersenne e).Prime := by
  rcases hdvd with ⟨k, rfl⟩
  have h1 : 1 < mersenne d := by
    have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
    simp only [mersenne]
    omega
  have hlt : mersenne d < mersenne (d * k) := by
    have hpow : 2 ^ d < 2 ^ (d * k) := Nat.pow_lt_pow_right (by norm_num) hde
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    simp only [mersenne]
    omega
  have hdiv : mersenne d ∣ mersenne (d * k) := by
    have hmod : 2 ^ d ≡ 1 [MOD mersenne d] := by
      rw [Nat.ModEq]
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hsub : 2 ^ d = mersenne d + 1 := by simp only [mersenne]; omega
      rw [hsub, Nat.add_mod_left]
    have hpow : (2 ^ d) ^ k ≡ 1 ^ k [MOD mersenne d] := hmod.pow k
    rw [← pow_mul, one_pow] at hpow
    have hpos : 1 ≤ 2 ^ (d * k) := Nat.one_le_two_pow
    exact (Nat.modEq_iff_dvd' hpos).1 hpow.symm
  intro hp
  rcases hp.eq_one_or_self_of_dvd (mersenne d) hdiv with h | h <;> omega

private lemma not_prime_mersenne_of_factor {e q : ℕ} (hq1 : 1 < q)
    (hqlt : q < 2 ^ (min e 30) - 1) (hmod : modPow2 e q = 1) :
    ¬ (mersenne e).Prime := by
  rw [modPow2_eq] at hmod
  have hpow_le : 2 ^ (min e 30) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (min_le_left e 30)
  have hqlt' : q < mersenne e := by simp only [mersenne]; omega
  have hpos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hdiv : q ∣ mersenne e := by
    have hme : 1 ≡ 2 ^ e [MOD q] := by
      rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt hq1]
    exact (Nat.modEq_iff_dvd' hpos).1 hme
  intro hp
  rcases hp.eq_one_or_self_of_dvd q hdiv with h | h <;> omega

private lemma not_prime_add_five_of_factor {e q : ℕ} (hq1 : 1 < q)
    (hqlt : q < 2 ^ (min e 30) + 5) (hmod : (modPow2 e q + 5) % q = 0) :
    ¬ (2 ^ e + 5).Prime := by
  rw [modPow2_eq] at hmod
  have hpow_le : 2 ^ (min e 30) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (min_le_left e 30)
  have hqlt' : q < 2 ^ e + 5 := by omega
  have hdiv : q ∣ 2 ^ e + 5 := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
    exact hmod
  intro hp
  rcases hp.eq_one_or_self_of_dvd q hdiv with h | h <;> omega

private lemma not_prime_mersenne_of_fermat {e : ℕ} (he : 5 ≤ e)
    (hneq : sqPowMod 3 e (2 ^ e - 1) ≠ 9) : ¬ (mersenne e).Prime := by
  intro hp
  have : Fact (mersenne e).Prime := ⟨hp⟩
  have hge31 : 31 ≤ mersenne e := by
    have : 2 ^ 5 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    simp only [mersenne]
    omega
  have h3ne : (3 : ZMod (mersenne e)) ≠ 0 := by
    intro h0
    have hdvd : mersenne e ∣ 3 := (ZMod.natCast_eq_zero_iff 3 (mersenne e)).1 h0
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hflt : (3 : ZMod (mersenne e)) ^ (mersenne e - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one h3ne
  have hexp : mersenne e - 1 + 2 = 2 ^ e := by
    have hme : mersenne e = 2 ^ e - 1 := rfl
    have h2e : 32 ≤ 2 ^ e := by
      have : 2 ^ 5 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
      omega
    omega
  have hpow : (3 : ZMod (mersenne e)) ^ (2 ^ e) = (9 : ZMod (mersenne e)) := by
    rw [← hexp, pow_add, hflt, one_mul]
    norm_num
  have hmod : 3 ^ (2 ^ e) % mersenne e = 9 % mersenne e := by
    have hcast : ((3 ^ (2 ^ e) : ℕ) : ZMod (mersenne e)) = ((9 : ℕ) : ZMod (mersenne e)) := by
      push_cast
      exact hpow
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hcast
  rw [Nat.mod_eq_of_lt (by omega : 9 < mersenne e)] at hmod
  rw [sqPowMod_eq] at hneq
  exact hneq hmod

private def witnessTable : Array (ℕ × ℕ) := #[
  (1, 23), (2, 23), (1, 47), (2, 11), (0, 5), (2, 37), (1, 2351), (1, 6361),
  (2, 11), (0, 5), (2, 34961), (0, 7), (2, 23), (2, 11), (0, 5), (2, 47),
  (2, 95569), (2, 37), (0, 7), (0, 5), (2, 103), (2, 41), (0, 11), (2, 11),
  (0, 5), (0, 7), (2, 61613), (1, 730753), (2, 11), (0, 5), (1, 383), (2, 41),
  (0, 7), (0, 11), (0, 5), (0, 13), (2, 179), (2, 103), (2, 11), (0, 5),
  (1, 503), (2, 37), (1, 23671), (2, 11), (0, 5), (2, 23), (0, 7), (2, 37),
  (0, 13), (0, 5), (1, 5344847), (2, 41), (0, 17), (0, 7), (0, 5), (0, 11),
  (2, 23), (2, 1459), (2, 11), (0, 5), (0, 7), (0, 13), (2, 59), (2, 11),
  (0, 5), (2, 37), (0, 11), (0, 7), (2, 11), (0, 5), (2, 139), (0, 19),
  (1, 887), (2, 11), (0, 5), (2, 503), (2, 7237), (0, 11), (2, 11), (0, 5),
  (1, 983), (0, 7), (3, 0), (2, 11), (0, 5), (2, 3929), (0, 17), (0, 13),
  (0, 7), (0, 5), (0, 19), (2, 41), (3, 0), (2, 11), (0, 5), (0, 7),
  (1, 554129), (2, 53), (2, 11), (0, 5), (0, 13), (2, 37), (0, 7), (0, 17),
  (0, 5), (2, 103), (2, 50287), (2, 37), (2, 11), (0, 5), (0, 11), (2, 23),
  (2, 251), (0, 13), (0, 5), (1, 796337), (0, 7), (0, 23), (2, 11), (0, 5),
  (0, 17), (0, 11), (2, 23), (0, 7), (0, 5), (2, 37), (0, 13), (2, 1423),
  (0, 19), (0, 5), (0, 7), (2, 37), (0, 11), (2, 11), (0, 5), (3, 0),
  (2, 63241), (0, 7), (2, 11), (0, 5), (0, 23), (2, 41), (1, 8258911), (0, 11),
  (0, 5), (1, 26431), (1, 16173559), (0, 19), (0, 29), (0, 5), (1, 1823), (0, 7),
  (0, 13), (2, 11), (0, 5), (2, 23), (2, 103), (2, 641), (0, 7), (0, 5),
  (2, 197), (2, 37), (2, 139), (0, 23), (0, 5), (0, 7), (0, 19), (2, 37),
  (2, 11), (0, 5), (2, 1889), (0, 17), (0, 7), (2, 11), (0, 5), (2, 53),
  (0, 11), (0, 29), (0, 13), (0, 5), (1, 87281), (2, 41), (1, 2207), (2, 11),
  (0, 5), (0, 19), (0, 7), (0, 11), (0, 17), (0, 5), (2, 103), (0, 13),
  (3, 0), (0, 7), (0, 5), (2, 2663), (1, 256393), (2, 37), (0, 11), (0, 5),
  (0, 7), (2, 41), (2, 967), (2, 11), (0, 5), (0, 17), (0, 29), (0, 7),
  (2, 11), (0, 5), (0, 31), (2, 41), (2, 251), (2, 11), (0, 5), (2, 37),
  (2, 89849), (0, 13), (2, 11), (0, 5), (0, 11), (0, 7), (0, 17), (0, 19),
  (0, 5), (1, 8167), (1, 10937), (2, 37), (0, 7), (0, 5), (0, 13), (0, 11),
  (0, 23), (2, 11), (0, 5), (0, 7), (2, 59), (2, 251), (2, 11), (0, 5),
  (1, 2903), (0, 31), (0, 7), (0, 13), (0, 5), (2, 37), (2, 293), (3, 0),
  (2, 11), (0, 5), (1, 3023), (0, 37), (1, 2522089), (0, 11), (0, 5), (0, 23),
  (0, 7), (2, 37), (2, 11), (0, 5), (2, 116201), (0, 19), (2, 251), (0, 7),
  (0, 5), (2, 23), (2, 19583), (3, 0), (2, 11), (0, 5), (0, 7), (2, 41),
  (0, 31), (0, 17), (0, 5), (0, 11), (2, 23), (0, 7), (0, 23), (0, 5),
  (0, 19), (2, 37), (0, 13), (2, 11), (0, 5), (2, 641), (0, 11), (2, 23),
  (0, 37), (0, 5), (0, 17), (0, 7), (0, 41), (0, 29), (0, 5), (0, 13),
  (3, 0), (0, 11), (0, 7), (0, 5), (2, 139), (0, 23), (1, 120319), (0, 31),
  (0, 5), (0, 7), (2, 22343), (0, 17), (0, 11), (0, 5), (2, 2161), (2, 37),
  (0, 7), (2, 11), (0, 5), (2, 1597), (3, 0), (2, 37), (0, 19), (0, 5),
  (2, 23), (0, 13), (0, 29), (2, 11), (0, 5), (0, 37), (0, 7), (2, 3023),
  (2, 11), (0, 5), (0, 11), (2, 23), (2, 1373), (0, 7), (0, 5), (0, 43),
  (2, 1213), (0, 19), (2, 11), (0, 5), (0, 7), (0, 11), (2, 23), (2, 11),
  (0, 5), (1, 266369), (2, 139), (0, 7), (2, 11), (0, 5), (1, 341983), (0, 29),
  (0, 11), (2, 11), (0, 5), (1, 389663), (0, 19), (2, 53), (0, 17), (0, 5),
  (0, 13), (0, 7), (0, 37), (0, 11), (0, 5), (0, 31), (1, 123593), (2, 2423),
  (0, 7), (0, 5), (0, 23), (2, 37), (2, 445877), (0, 13), (0, 5), (0, 7),
  (3, 0), (2, 37), (0, 43), (0, 5), (0, 29), (2, 41), (0, 7), (2, 11),
  (0, 5), (0, 11), (0, 13), (2, 251), (2, 11), (0, 5), (2, 167), (2, 41),
  (0, 17), (0, 23), (0, 5), (2, 37), (0, 7), (2, 23), (2, 11), (0, 5),
  (1, 19289), (2, 37), (2, 1699), (0, 7), (0, 5), (3, 0), (2, 47), (0, 11),
  (2, 11), (0, 5), (0, 7), (2, 41), (0, 13), (0, 19), (0, 5), (0, 41),
  (0, 23), (0, 7), (0, 11), (0, 5), (1, 789673), (0, 43), (2, 809), (2, 11),
  (0, 5), (0, 13), (0, 17), (0, 31), (2, 11), (0, 5), (2, 23), (0, 7),
  (0, 19), (2, 11), (0, 5), (2, 53), (0, 37), (2, 37), (0, 7), (0, 5),
  (0, 11), (2, 23), (1, 63913), (0, 17), (0, 5), (0, 7), (1, 198839), (2, 410983),
  (2, 11), (0, 5), (2, 131), (0, 11), (0, 7), (2, 11), (0, 5), (2, 37),
  (0, 41), (1, 4795727), (0, 31), (0, 5), (0, 17), (2, 37), (0, 11), (2, 11),
  (0, 5), (3, 0), (0, 7), (0, 29), (2, 11), (0, 5), (0, 19), (2, 41),
  (2, 863), (0, 7), (0, 5), (2, 47), (0, 47), (0, 13), (2, 11), (0, 5),
  (0, 7), (2, 41), (1, 5807), (2, 11), (0, 5), (0, 23), (3, 0), (0, 7),
  (2, 11), (0, 5), (0, 13), (2, 37), (1, 5927), (2, 11), (0, 5), (0, 11),
  (0, 29), (0, 41), (2, 11), (0, 5), (2, 3041), (0, 7), (1, 6047), (0, 13),
  (0, 5), (1, 24329), (0, 11), (0, 43), (0, 7), (0, 5), (0, 37), (0, 17),
  (2, 251), (2, 11), (0, 5), (0, 7), (0, 13), (0, 11), (2, 11), (0, 5),
  (0, 31), (2, 37), (0, 7), (0, 47), (0, 5), (0, 29), (2, 59), (0, 19),
  (0, 11), (0, 5), (2, 103), (0, 23), (3, 0), (2, 11), (0, 5), (2, 173),
  (0, 7), (0, 53), (0, 41), (0, 5), (2, 23), (2, 41), (0, 13), (0, 7),
  (0, 5), (0, 17), (0, 19), (0, 37), (2, 11), (0, 5), (0, 7), (0, 31)
]

private def checkSmallEntry (e kind val : ℕ) : Bool :=
  if kind == 0 then
    1 < val && val < e && e % val == 0
  else if kind == 1 then
    1 < val && val < 2 ^ (min e 30) - 1 && modPow2 e val == 1
  else if kind == 2 then
    1 < val && val < 2 ^ (min e 30) + 5 && (modPow2 e val + 5) % val == 0
  else
    kind == 3

private def checkFermatList : List ℕ :=
  [503, 563, 821, 1163, 1493, 1613, 1787, 1907, 2267, 2441, 2801, 2927, 3203]

private def checkAllSmall : Bool :=
  (List.range 552).all fun j =>
    let e := 6 * j + 11
    let entry := witnessTable.getD j (0, 0)
    if entry.1 == 3 then e ∈ checkFermatList else checkSmallEntry e entry.1 entry.2

set_option maxRecDepth 8192 in
private lemma checkAllSmall_true : checkAllSmall = true := by decide +kernel

private lemma fermat_503 : sqPowMod 3 503 (2 ^ 503 - 1) ≠ 9 := by decide +kernel
private lemma fermat_563 : sqPowMod 3 563 (2 ^ 563 - 1) ≠ 9 := by decide +kernel
private lemma fermat_821 : sqPowMod 3 821 (2 ^ 821 - 1) ≠ 9 := by decide +kernel
private lemma fermat_1163 : sqPowMod 3 1163 (2 ^ 1163 - 1) ≠ 9 := by decide +kernel
private lemma fermat_1493 : sqPowMod 3 1493 (2 ^ 1493 - 1) ≠ 9 := by decide +kernel
private lemma fermat_1613 : sqPowMod 3 1613 (2 ^ 1613 - 1) ≠ 9 := by decide +kernel
private lemma fermat_1787 : sqPowMod 3 1787 (2 ^ 1787 - 1) ≠ 9 := by decide +kernel
private lemma fermat_1907 : sqPowMod 3 1907 (2 ^ 1907 - 1) ≠ 9 := by decide +kernel
private lemma fermat_2267 : sqPowMod 3 2267 (2 ^ 2267 - 1) ≠ 9 := by decide +kernel
private lemma fermat_2441 : sqPowMod 3 2441 (2 ^ 2441 - 1) ≠ 9 := by decide +kernel
private lemma fermat_2801 : sqPowMod 3 2801 (2 ^ 2801 - 1) ≠ 9 := by decide +kernel
private lemma fermat_2927 : sqPowMod 3 2927 (2 ^ 2927 - 1) ≠ 9 := by decide +kernel
private lemma fermat_3203 : sqPowMod 3 3203 (2 ^ 3203 - 1) ≠ 9 := by decide +kernel

private lemma not_prime_of_fermat_list {e : ℕ} (he : e ∈ checkFermatList) :
    ¬ (mersenne e).Prime := by
  simp only [checkFermatList, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_mersenne_of_fermat (by omega) fermat_503
  · exact not_prime_mersenne_of_fermat (by omega) fermat_563
  · exact not_prime_mersenne_of_fermat (by omega) fermat_821
  · exact not_prime_mersenne_of_fermat (by omega) fermat_1163
  · exact not_prime_mersenne_of_fermat (by omega) fermat_1493
  · exact not_prime_mersenne_of_fermat (by omega) fermat_1613
  · exact not_prime_mersenne_of_fermat (by omega) fermat_1787
  · exact not_prime_mersenne_of_fermat (by omega) fermat_1907
  · exact not_prime_mersenne_of_fermat (by omega) fermat_2267
  · exact not_prime_mersenne_of_fermat (by omega) fermat_2441
  · exact not_prime_mersenne_of_fermat (by omega) fermat_2801
  · exact not_prime_mersenne_of_fermat (by omega) fermat_2927
  · exact not_prime_mersenne_of_fermat (by omega) fermat_3203

theorem OMA.solution : OMA.R_oeis_a174056_R1_H1_R1.H1 := by
  intro e he hmp hcls hp5
  rcases hcls with rfl | hmod6
  · left; norm_num
  · by_cases he5 : e = 5
    · subst he5; right; norm_num
    · exfalso
      have he11 : 11 ≤ e := by omega
      set j := (e - 11) / 6
      have hj_lt : j < 552 := by omega
      have he_eq : 6 * j + 11 = e := by omega
      have hchk :
          (let entry := witnessTable.getD j (0, 0)
           if entry.1 == 3 then decide (e ∈ checkFermatList) else checkSmallEntry e entry.1 entry.2) = true := by
        have h := List.all_eq_true.1 checkAllSmall_true j (List.mem_range.2 hj_lt)
        simpa only [he_eq] using h
      generalize witnessTable.getD j (0, 0) = entry at hchk
      rcases entry with ⟨kind, val⟩
      dsimp only at hchk
      by_cases hk3 : (kind == 3) = true
      · rw [hk3] at hchk
        simp only [↓reduceIte, decide_eq_true_eq] at hchk
        exact not_prime_of_fermat_list hchk hmp
      · rw [Bool.eq_false_iff.2 hk3] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        unfold checkSmallEntry at hchk
        by_cases hk0 : (kind == 0) = true
        · rw [hk0] at hchk
          simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
          exact not_prime_mersenne_of_dvd hchk.1.1 hchk.1.2 (Nat.dvd_of_mod_eq_zero hchk.2) hmp
        · rw [Bool.eq_false_iff.2 hk0] at hchk
          simp only [Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases hk1 : (kind == 1) = true
          · rw [hk1] at hchk
            simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
            exact not_prime_mersenne_of_factor hchk.1.1 hchk.1.2 hchk.2 hmp
          · rw [Bool.eq_false_iff.2 hk1] at hchk
            simp only [Bool.false_eq_true, ↓reduceIte] at hchk
            by_cases hk2 : (kind == 2) = true
            · rw [hk2] at hchk
              simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
              exact not_prime_add_five_of_factor hchk.1.1 hchk.1.2 hchk.2 hp5
            · rw [Bool.eq_false_iff.2 hk2] at hchk
              simp only [Bool.false_eq_true, ↓reduceIte] at hchk
              exact hk3 hchk

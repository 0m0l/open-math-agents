import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H3_R2

private lemma two_dvd_iff_even (n : ℕ) : 2 ∣ n ↔ Even n := even_iff_two_dvd.symm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H3_R2.H3 := by
  intro p e he
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hp : Even p
  · have hpe : Even (p ^ e) := hp.pow_of_ne_zero (Nat.ne_of_gt he)
    have hnot : ¬ (2 ∣ p ^ e + 1) := by
      rcases hpe with ⟨k, hk⟩
      omega
    rw [padicValNat.eq_zero_of_not_dvd hnot]
    exact Nat.zero_le _
  · have hp_odd : Odd p := Nat.not_even_iff_odd.mp hp
    by_cases ho : Odd e
    · rw [if_pos ho]
      let S : ℤ := ∑ i ∈ Finset.range e, (-(p : ℤ)) ^ i
      have hmul : ((p : ℤ) + 1) * S = (p : ℤ) ^ e + 1 := by
        have hgeom := geom_sum_mul (-(p : ℤ)) e
        have hneg : (-(p : ℤ)) ^ e = -((p : ℤ) ^ e) := ho.neg_pow (p : ℤ)
        have h1 : S * (-(p : ℤ) - 1) = (-(p : ℤ)) ^ e - 1 := hgeom
        rw [hneg] at h1
        linarith
      have hS_pos : 0 < S := by
        have hpos1 : (0 : ℤ) < (p : ℤ) + 1 := by positivity
        have hpos2 : (0 : ℤ) < (p : ℤ) ^ e + 1 := by positivity
        nlinarith
      let q : ℕ := S.toNat
      have hq_cast : (q : ℤ) = S := Int.toNat_of_nonneg (le_of_lt hS_pos)
      have hq_pos : 0 < q := by omega
      have hnat_mul : p ^ e + 1 = (p + 1) * q := by
        zify
        rw [hq_cast]
        linarith
      have hS_odd : S % 2 = 1 := by
        rcases hp_odd with ⟨k, hk⟩
        have hpz : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
        have hpow : ∀ i : ℕ, (-(p : ℤ)) ^ i % 2 = 1 := by
          intro i
          induction i with
          | zero => simp
          | succ i ih =>
            rw [pow_succ, Int.mul_emod, ih, hpz]
            omega
        have hmod : S % 2 = (∑ i ∈ Finset.range e, ((1 : ℤ))) % 2 := by
          rw [Finset.sum_int_mod, Finset.sum_int_mod]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [hpow i]
          norm_num
        rw [hmod]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rcases ho with ⟨m, hm⟩
        have hez : (e : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
        omega
      have hq_not_dvd : ¬ (2 ∣ q) := by
        intro h2q
        rcases h2q with ⟨m, hm⟩
        have hqm : (q : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hm
        rw [hq_cast] at hqm
        omega
      rw [hnat_mul, padicValNat.mul (Nat.succ_ne_zero p) (Nat.ne_of_gt hq_pos),
        padicValNat.eq_zero_of_not_dvd hq_not_dvd, add_zero]
    · rw [if_neg ho]
      have he_even : Even e := Nat.not_odd_iff_even.mp ho
      rcases he_even with ⟨k, hk⟩
      rcases hp_odd with ⟨m, hm⟩
      have hp2 : p ^ 2 % 4 = 1 := by
        rw [hm]
        have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
        omega
      have hpe4 : p ^ e % 4 = 1 := by
        have h1 : p ^ e = (p ^ 2) ^ k := by rw [hk, ← two_mul, pow_mul]
        rw [h1, Nat.pow_mod, hp2]
        simp
      have hnot4 : ¬ (2 ^ 2 ∣ p ^ e + 1) := by omega
      by_contra hgt
      push Not at hgt
      have hle : 2 ≤ padicValNat 2 (p ^ e + 1) := hgt
      have hdvd : 2 ^ padicValNat 2 (p ^ e + 1) ∣ p ^ e + 1 := pow_padicValNat_dvd
      exact hnot4 ((Nat.pow_dvd_pow 2 hle).trans hdvd)

import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1

-- Step Mathoverflow17560.mathoverflow_17560.R1.H2.R1.H2
-- Credit: @ryanchard

namespace OMA.MO17560H2

lemma li_one_x (x : ℝ) (hx : Irrational x) : LinearIndependent ℚ ![1, (x : ℂ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  rw [Rat.smul_def, Rat.smul_def] at h
  have h' : ((s : ℝ) + (t : ℝ) * x : ℝ) = 0 := by
    apply Complex.ofReal_injective
    push_cast
    simpa using h
  by_cases ht : t = 0
  · subst ht
    simp at h'
    exact ⟨h', rfl⟩
  · exfalso
    apply hx
    refine ⟨-s / t, ?_⟩
    have htr : (t : ℝ) ≠ 0 := by exact_mod_cast ht
    push_cast
    field_simp
    linarith

lemma li_log (s t : ℚ) (h : (s : ℝ) * Real.log 2 + (t : ℝ) * Real.log 3 = 0) :
    s = 0 ∧ t = 0 := by
  set a : ℤ := s.num * t.den with ha
  set b : ℤ := t.num * s.den with hb
  have hs : (s : ℝ) = s.num / s.den := by exact_mod_cast (Rat.num_div_den s).symm
  have ht : (t : ℝ) = t.num / t.den := by exact_mod_cast (Rat.num_div_den t).symm
  have hsd : (s.den : ℝ) ≠ 0 := by positivity
  have htd : (t.den : ℝ) ≠ 0 := by positivity
  have hab : (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 = 0 := by
    have : (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3
        = (s.den * t.den : ℝ) * ((s : ℝ) * Real.log 2 + (t : ℝ) * Real.log 3) := by
      rw [hs, ht, ha, hb]
      push_cast
      field_simp
    rw [this, h, mul_zero]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ a * (3 : ℝ) ^ b := by positivity
  have hlog : Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b) = 0 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_zpow]
    exact hab
  have h1 : (2 : ℝ) ^ a * (3 : ℝ) ^ b = 1 :=
    Real.eq_one_of_pos_of_log_eq_zero hpos hlog
  have hq : (2 : ℚ) ^ a * (3 : ℚ) ^ b = 1 := by
    have key : (((2 : ℚ) ^ a * (3 : ℚ) ^ b : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by
      rw [Rat.cast_mul, Rat.cast_zpow, Rat.cast_zpow, Rat.cast_one, Rat.cast_ofNat,
        Rat.cast_ofNat]
      exact h1
    exact Rat.cast_injective key
  have v2 := congrArg (padicValRat 2) hq
  have v3 := congrArg (padicValRat 3) hq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [padicValRat.mul (by positivity) (by positivity), padicValRat.zpow, padicValRat.zpow,
    padicValRat.one] at v2 v3
  have e23 : padicValRat 2 (3 : ℚ) = 0 := by
    have : padicValRat 2 ((3 : ℕ) : ℚ) = padicValNat 2 3 := padicValRat.of_nat
    rw [show ((3 : ℕ) : ℚ) = (3 : ℚ) by norm_num] at this
    rw [this]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by norm_num)]
  have e32 : padicValRat 3 (2 : ℚ) = 0 := by
    have : padicValRat 3 ((2 : ℕ) : ℚ) = padicValNat 3 2 := padicValRat.of_nat
    rw [show ((2 : ℕ) : ℚ) = (2 : ℚ) by norm_num] at this
    rw [this]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by norm_num)]
  have e22 : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) (by norm_num)
  have e33 : padicValRat 3 (3 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 3) (by norm_num)
  rw [e22, e23] at v2
  rw [e33, e32] at v3
  have ha0 : a = 0 := by simpa using v2
  have hb0 : b = 0 := by simpa using v3
  have hsn : s.num = 0 := by
    rw [ha] at ha0
    rcases mul_eq_zero.mp ha0 with h0 | h0
    · exact h0
    · exact absurd h0 (by exact_mod_cast t.den_nz)
  have htn : t.num = 0 := by
    rw [hb] at hb0
    rcases mul_eq_zero.mp hb0 with h0 | h0
    · exact h0
    · exact absurd h0 (by exact_mod_cast s.den_nz)
  exact ⟨Rat.num_eq_zero.mp hsn, Rat.num_eq_zero.mp htn⟩

lemma li_logs : LinearIndependent ℚ ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  rw [Rat.smul_def, Rat.smul_def] at h
  apply li_log
  apply Complex.ofReal_injective
  push_cast
  simpa using h

end OMA.MO17560H2

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1.H2 := by
  intro x hx
  exact ⟨OMA.MO17560H2.li_one_x x hx, OMA.MO17560H2.li_logs⟩

import OMAReductions.R_Erdos52_erdos_52_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R1_H2_R1.H1 := by
  intro E P h ε hε hε₁
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let m : ℕ := k + 1
  have hm : 1 ≤ m := Nat.succ_pos k
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let δ : ℝ := 1 / (m : ℝ)
  have hδε : δ < ε := by simpa [δ, m] using hk
  have hd : δ * (m : ℝ) = 1 := div_mul_cancel₀ _ hmR.ne'
  obtain ⟨A, hA, h⟩ := h m hm
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  refine ⟨1 / (A : ℝ), one_div_pos.2 hAR, fun S M hp he => ?_⟩
  by_cases hz : S.card = 0
  · simp [hz, Real.zero_rpow (show (2 : ℝ) - ε ≠ 0 by linarith)]
  have hn : (1 : ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by omega)
  have hin : (S.card : ℝ) ^ (2 + δ) < (E S : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith)).trans_lt he
  have hpow := pow_lt_pow_left₀ hin (by positivity) (show m ≠ 0 by omega)
  have heq₁ : (2 + δ) * (m : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith only [hd, add_mul (2 : ℝ) δ (m : ℝ)]
  rw [← Real.rpow_mul_natCast (by positivity), heq₁, Real.rpow_natCast] at hpow
  have hout := h S M hp (by exact_mod_cast hpow)
  have houtR : (S.card : ℝ) ^ (2 * m - 1 : ℕ) ≤ ((A : ℝ) * (M : ℝ)) ^ m := by
    exact_mod_cast hout
  have heq₂ : (2 - δ) * (m : ℝ) = ((2 * m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith only [hd, sub_mul (2 : ℝ) δ (m : ℝ)]
  rw [← Real.rpow_natCast, ← heq₂, Real.rpow_mul_natCast (by positivity)] at houtR
  have hbound : (S.card : ℝ) ^ (2 - δ) ≤ (A : ℝ) * (M : ℝ) :=
    le_of_pow_le_pow_left₀ (show m ≠ 0 by omega) (by positivity) houtR
  have hfinal := (Real.rpow_le_rpow_of_exponent_le hn (show 2 - ε ≤ 2 - δ by linarith)).trans hbound
  rw [one_div_mul_eq_div]
  exact (div_le_iff₀ hAR).2 (by simpa [mul_comm] using hfinal)

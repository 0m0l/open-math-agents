import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1_H2_R1

open Filter

/-!
Real-variable bounds for Erdős 142 glue steps. For `A > 1` and `c > 0` the function
`u ↦ -c u^A + 2u` is bounded above on `[0, ∞)`: past `T = (2/c)^(1/(A-1))` one has
`c u^A ≥ 2u`, and below `T` the expression is at most `2u ≤ 2T`.
-/

namespace OMA.GK4E142R

theorem core {A c : ℝ} (hA : 1 < A) (hc : 0 < c) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ u : ℝ, 0 ≤ u → -c * u ^ A + 2 * u ≤ 2 * T := by
  have hA1 : 0 < A - 1 := sub_pos.mpr hA
  refine ⟨(2 / c) ^ (A - 1)⁻¹, (Real.rpow_pos_of_pos (by positivity) _).le, fun u hu => ?_⟩
  have hT0 : 0 < (2 / c) ^ (A - 1)⁻¹ := Real.rpow_pos_of_pos (by positivity) _
  rcases le_or_gt u ((2 / c) ^ (A - 1)⁻¹) with h | h
  · have : 0 ≤ c * u ^ A := mul_nonneg hc.le (Real.rpow_nonneg hu _)
    linarith
  · have hu0 : 0 < u := hT0.trans h
    have h1 : u ^ A = u * u ^ (A - 1) := by
      have := Real.rpow_add hu0 1 (A - 1)
      rw [Real.rpow_one, show (1 : ℝ) + (A - 1) = A by ring] at this
      exact this
    have h3 : ((2 / c) ^ (A - 1)⁻¹) ^ (A - 1) = 2 / c :=
      Real.rpow_inv_rpow (by positivity) hA1.ne'
    have h2 : 2 / c ≤ u ^ (A - 1) := by
      rw [← h3]
      exact Real.rpow_le_rpow hT0.le h.le hA1.le
    have h2' : 2 ≤ u ^ (A - 1) * c := (div_le_iff₀ hc).mp h2
    have h5 : u * 2 ≤ u * (u ^ (A - 1) * c) := mul_le_mul_of_nonneg_left h2' hu0.le
    have h6 : c * u ^ A = u * (u ^ (A - 1) * c) := by rw [h1]; ring
    linarith

theorem gen {A c T : ℝ} (hcore : ∀ u : ℝ, 0 ≤ u → -c * u ^ A + 2 * u ≤ 2 * T)
    (y : ℝ) (hy : 1 ≤ y) :
    Real.exp (-c * Real.log y ^ A) * y ^ (2 : ℝ) ≤ Real.exp (2 * T) := by
  have hypos : 0 < y := by linarith
  have ht : 0 ≤ Real.log y := Real.log_nonneg hy
  rw [Real.rpow_def_of_pos hypos, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := hcore _ ht
  linarith

end OMA.GK4E142R

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro c ε hc hε
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hκpos : 0 < c * Real.log 3 ^ ε / 3 := by positivity
  have hlo := (isLittleO_log_rpow_atTop hε).bound hκpos
  have hev : ∀ᶠ m : ℕ in atTop,
      ‖Real.log (m : ℝ)‖ ≤ c * Real.log 3 ^ ε / 3 * ‖(m : ℝ) ^ ε‖ :=
    tendsto_natCast_atTop_atTop.eventually hlo
  filter_upwards [hev, eventually_ge_atTop 2] with m hm hm2
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmpos : (0 : ℝ) < m := by linarith
  have hlm : 0 < Real.log m := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg hlm.le, Real.norm_of_nonneg (Real.rpow_nonneg hmpos.le _)] at hm
  rw [Real.log_pow, Real.mul_rpow hmpos.le hl3.le]
  have hD : 0 < (m : ℝ) * Real.log m ^ 2 := by positivity
  rw [le_div_iff₀ hD]
  have h1 : Real.log m ≤ m := (Real.log_le_sub_one_of_pos hmpos).trans (by linarith)
  have h2 : (m : ℝ) * Real.log m ^ 2 ≤ Real.exp (3 * Real.log m) := by
    have e : Real.exp (3 * Real.log m) = (m : ℝ) ^ 3 := by
      rw [show 3 * Real.log m = Real.log ((m : ℝ) ^ 3) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    rw [e]
    have : Real.log m ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hlm.le h1 2
    calc (m : ℝ) * Real.log m ^ 2 ≤ m * m ^ 2 := mul_le_mul_of_nonneg_left this hmpos.le
      _ = m ^ 3 := by ring
  have e3 : c * ((m : ℝ) ^ ε * Real.log 3 ^ ε) = 3 * (c * Real.log 3 ^ ε / 3 * (m : ℝ) ^ ε) := by
    ring
  have h3 : 3 * Real.log m ≤ c * ((m : ℝ) ^ ε * Real.log 3 ^ ε) := by
    rw [e3]; linarith
  calc Real.exp (-c * ((m : ℝ) ^ ε * Real.log 3 ^ ε)) * ((m : ℝ) * Real.log m ^ 2)
      ≤ Real.exp (-c * ((m : ℝ) ^ ε * Real.log 3 ^ ε)) *
        Real.exp (c * ((m : ℝ) ^ ε * Real.log 3 ^ ε)) :=
        mul_le_mul_of_nonneg_left (h2.trans (Real.exp_le_exp.mpr h3)) (Real.exp_pos _).le
    _ = 1 := by
      rw [← Real.exp_add, show -c * ((m : ℝ) ^ ε * Real.log 3 ^ ε) +
        c * ((m : ℝ) ^ ε * Real.log 3 ^ ε) = 0 by ring, Real.exp_zero]

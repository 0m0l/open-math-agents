import OMAStatements.S_mo_362312
import Mathlib

open Set Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362312.main) := by
  intro H
  have := H ℝ (fun x => 1 + |x|) (fun a => 1 + a) (fun a => 1 + a) 1 2 4 0 (fun x => x / 2)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun a _ b _ hab => by simpa using hab) (fun a _ b _ hab => by simpa using hab)
    (fun a ha => ⟨by show (1:ℝ) ≤ 1 + a; linarith, by show (1:ℝ) ≤ 1 + a; linarith⟩)
    (fun x => ⟨by simp, by simp⟩)
    (tendsto_atTop_add_const_left _ _ tendsto_id)
    (by norm_num) (by norm_num) (fun a ha => by simp only [Real.rpow_two]; nlinarith) (by norm_num) (by norm_num)
    (by fun_prop) (by simp)
    (by
      intro c c' hc hc' hd
      have hI : IntervalIntegrable c' MeasureTheory.volume 0 1 := by
        apply ContinuousOn.intervalIntegrable
        rwa [Set.uIcc_of_le zero_le_one]
      have hft : ∫ t in (0:ℝ)..1, c' t = c 1 - c 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hI
      have h2 : |∫ t in (0:ℝ)..1, c' t| ≤ ∫ t in (0:ℝ)..1, ‖c' t‖ := by
        simpa using intervalIntegral.abs_integral_le_integral_abs (f := c') (zero_le_one)
      have h3 : ∫ t in (0:ℝ)..1, ‖c' t‖ ≤ ∫ t in (0:ℝ)..1, (1 + |c t|) * ‖c' t‖ := by
        apply intervalIntegral.integral_mono_on zero_le_one
        · exact (hI.norm)
        · apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le zero_le_one]
          exact (continuousOn_const.add hc.abs).mul hc'.norm
        · intro t _
          have : 0 ≤ ‖c' t‖ := norm_nonneg _
          have : 0 ≤ |c t| := abs_nonneg _
          nlinarith
      rw [hft] at h2
      have : |(c 1) / 2 - (c 0) / 2| = |c 1 - c 0| / 2 := by
        rw [← sub_div, abs_div]; norm_num
      show |c 1 / 2 - c 0 / 2| ≤ _
      rw [this]
      have := abs_nonneg (c 1 - c 0)
      linarith)
    0
  have hd : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).div_const 2
  have e : (fderiv ℝ (fun x : ℝ => x / 2) 0) 1 = 1 / 2 := by
    rw [fderiv_apply_one_eq_deriv, hd.deriv]
  have := (fderiv ℝ (fun x : ℝ => x / 2) 0).le_opNorm 1
  rw [e] at this
  norm_num at this ⊢
  simp at *
  linarith

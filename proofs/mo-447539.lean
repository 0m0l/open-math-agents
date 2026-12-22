import OMAStatements.S_mo_447539

/-! Bound the expected residual clock by integrating the quadratic potential. -/

open OMA.S_mo_447539 MeasureTheory Filter Set in
theorem OMA.solution : type_of% @OMA.S_mo_447539.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y m hxy hx hy hExit
    rcases hExit with (hl | hu) | (hl | hu)
    · exact Or.inl ⟨hl, by linarith⟩
    · exact Or.inr ⟨by linarith [hy.2], by linarith [hy.2]⟩
    · exact Or.inl ⟨by linarith [hx.1], by linarith [hx.1]⟩
    · exact Or.inr ⟨hu, by linarith⟩
  · intro p a b hab hp hCost hClock
    constructor
    · apply intervalIntegral.integral_nonneg hab
      intro t ht
      linarith [Real.log_nonneg (hp t ht)]
    · apply intervalIntegral.integral_mono_on hab hCost hClock
      intro t ht
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (hp t ht))]
  · intro Ω _ μ _ Cx Cy clock start step δ hδ hCx hCy hClock hStart hLin hSq hWhich hTerm hMean hSquare hPath
    have hF : (∫ ω, clock ω ∂μ) ≤ ∫ ω, potential (start ω) ∂μ := by
      have he (ω : Ω) : potential (start ω+step ω) =
          potential (start ω) - (2*start ω-1)*step ω - (step ω)^2 := by
        unfold potential
        ring
      have h0 : 0 ≤ ∫ ω, potential (start ω+step ω) ∂μ := by
        apply integral_nonneg_of_ae
        filter_upwards [hTerm] with ω hw
        exact mul_nonneg hw.1 (sub_nonneg.mpr hw.2)
      simp_rw [he] at h0
      change (0:ℝ) ≤ ∫ ω, ((fun ω => potential (start ω)) -
        (fun ω => (2*start ω-1)*step ω)) ω - (step ω)^2 ∂μ at h0
      rw [integral_sub (hStart.sub hLin) hSq, integral_sub' hStart hLin, hMean, hSquare] at h0
      linarith
    have hP : (∫ ω, potential (start ω) ∂μ) ≤ δ*(1-δ) := by
      calc
        _ ≤ (∫ _ : Ω, δ*(1-δ) ∂μ) := integral_mono_ae hStart (integrable_const _) (by
          filter_upwards [hWhich] with ω how
          rcases how with h | h | h <;> rw [h] <;> unfold potential
          · simpa using mul_nonneg hδ.1 (sub_nonneg.mpr hδ.2)
          · rfl
          · nlinarith)
        _ = _ := by simp
    have hC : (∫ ω, |Cx ω-Cy ω| ∂μ) ≤ (∫ ω, clock ω ∂μ)/2 := by
      have h := integral_mono_ae (hCx.sub hCy).abs (hClock.div_const 2) hPath
      rwa [integral_div] at h
    calc
      _ = |∫ ω, Cx ω-Cy ω ∂μ| := by rw [integral_sub hCx hCy]
      _ ≤ (∫ ω, |Cx ω-Cy ω| ∂μ) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun ω => Cx ω-Cy ω)
      _ ≤ _ := by linarith

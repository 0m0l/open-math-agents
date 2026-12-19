import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2

/-!
# Removing the archimedean factor near the center

Oceanswave proved this step and its parent reduction in PR #177669.
The quotient of the factors at `z` and `2 - z` is continuous at their common center.
-/
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2.H1 := by
  intro c d w L hc h
  let A := fun z : ℂ => (c : ℂ) ^ (-z) * Complex.Gamma z ^ d
  have hc₀ := Complex.ofReal_ne_zero.mpr hc.ne'
  have hA : ContinuousAt A 1 :=
    (continuousAt_id.neg.const_cpow (Or.inl hc₀)).mul
      (Complex.differentiableAt_Gamma_one.continuousAt.pow d)
  have h₁ : A 1 ≠ 0 := by
    simpa [A, Complex.Gamma_one] using
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hc₀) : (c : ℂ) ^ (-(1 : ℂ)) ≠ 0)
  have center : (2 : ℂ) - 1 = 1 := by norm_num
  have hR : ContinuousAt (fun z : ℂ => A (2 - z)) 1 :=
    (center.symm ▸ hA : ContinuousAt A (2 - 1)).comp (continuousAt_const.sub continuousAt_id)
  have hn : A (2 - 1) ≠ 0 := center.symm ▸ h₁
  refine ⟨fun z => w * (A z / A (2 - z)), continuousAt_const.mul (hA.div hR hn), ?_, ?_⟩
  · simp [center, h₁]
  · filter_upwards [h, (hR.tendsto.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with z hz hz₀
    change A (2 - z) * L (2 - z) = w * (A z * L z) at hz
    change A (2 - z) ≠ 0 at hz₀
    field_simp [hz₀]
    linear_combination hz

import OMAStatements.S_mo_145179

open OMA.S_mo_145179 MeasureTheory Set Bundle
open scoped ENNReal ContDiff Manifold

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145179.main) := by
  intro hmain
  haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨(riemannianMetricVectorSpace ℝ).inner,
      (riemannianMetricVectorSpace ℝ).contMDiff.of_le (by simp),
      fun _ _ _ => rfl⟩
  obtain ⟨i, B, _, hGood⟩ := hmain ℝ ℝ
  have hdvol : dvol ℝ ℝ = (volume : Measure ℝ) := by
    simp [dvol, Real.volume_ball, ENNReal.div_self (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
  obtain ⟨K, hK, f, hf, hf1, _⟩ := hGood.tight 1 zero_lt_one
  have hmem : MemLp f 2 (volume : Measure ℝ) := by
    rw [← hdvol]
    exact hGood.subL2 f hf
  rw [hdvol] at hf1
  obtain ⟨R, hR⟩ := hK.bddAbove
  have hsub : Ioi R ⊆ Kᶜ := fun x hx hmemK => not_lt_of_ge (hR hmemK) hx
  have hle : volume (Kᶜ) ≤ ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(volume : Measure ℝ) := by
    calc volume (Kᶜ)
        = ∫⁻ _ in Kᶜ, (1 : ℝ≥0∞) ∂volume := by simp
      _ ≤ ∫⁻ x in Kᶜ, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [hf1] with x hx
          have h1 : (1 : ℝ≥0∞) ≤ ‖f x‖ₑ := by
            calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
              _ ≤ ENNReal.ofReal (f x) := ENNReal.ofReal_le_ofReal hx
              _ ≤ ENNReal.ofReal ‖f x‖ := ENNReal.ofReal_le_ofReal (Real.le_norm_self _)
              _ = ‖f x‖ₑ := ofReal_norm_eq_enorm _
          have := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
          simpa using this
      _ ≤ ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := setLIntegral_le_lintegral _ _
  have hlt : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(volume : Measure ℝ) < ⊤ := by
    have := hmem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at this
    simp only [ENNReal.toReal_ofNat] at this
    have hne : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(volume : Measure ℝ) ≠ ⊤ := by
      intro htop
      rw [htop] at this
      simp at this
    exact lt_top_iff_ne_top.mpr hne
  have htop : (⊤ : ℝ≥0∞) ≤ volume (Kᶜ) := by
    rw [← Real.volume_Ioi (a := R)]
    exact measure_mono hsub
  exact not_lt_of_ge (htop.trans hle) hlt

import OMAStatements.S_mo_375256

open OMA.S_mo_375256
open HardyGamma MeasureTheory Set
open scoped ENNReal

namespace OMA.P_mo_375256

lemma star_measurable (k : ℝ → ℝ≥0∞) : Measurable (starFun k) := by
  apply Antitone.measurable
  intro a b hab
  unfold starFun
  apply le_sInf
  intro x hx
  exact sInf_le (show volume {y : ℝ | 0 < y ∧ x < k y} ≤ ENNReal.ofReal b from
    le_trans hx (ENNReal.ofReal_le_ofReal hab))

lemma hardy_measurable (k h : ℝ → ℝ≥0∞) : Measurable (hardy k h) := by
  apply Monotone.measurable
  intro a b hab
  unfold hardy
  refine (lintegral_mono fun y => mul_le_mul_right (lintegral_mono_set ?_) _).trans
    (lintegral_mono_set ?_)
  · exact fun _ hx => ⟨hx.1, hx.2.trans_le hab⟩
  · exact fun _ hx => ⟨hx.1, hx.2.trans_le hab⟩

lemma hardy_bound (k h w : ℝ → ℝ≥0∞) (hh : Measurable h)
    (hw : ∀ s : ℝ, 0 < s → ENNReal.ofReal s * starFun k s ≤ w s)
    (t : ℝ) : hardy k h t ≤ gammaOne w h := by
  let F (y s : ℝ) : ℝ≥0∞ := (Ioo 0 s).indicator h y * starFun k s
  have hF : Measurable (Function.uncurry F) := by
    have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    exact ((hh.comp measurable_fst).indicator hset).mul
      ((star_measurable k).comp measurable_snd)
  have hswap := lintegral_lintegral_swap
    (μ := (volume : Measure ℝ)) (ν := volume.restrict (Ioi (0 : ℝ))) hF.aemeasurable
  calc
    hardy k h t ≤ ∫⁻ y, ∫⁻ s in Ioi (0 : ℝ), F y s := by
      unfold hardy
      refine le_trans (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono ?_))
        (setLIntegral_le_lintegral _ _)
      intro y hy
      have hy' : y ∈ Ioo (0 : ℝ) t := hy
      calc
        h y * (∫⁻ s in Ioo y t, starFun k s) =
            ∫⁻ s in Ioo y t, h y * starFun k s :=
          (lintegral_const_mul _ (star_measurable k)).symm
        _ ≤ ∫⁻ s in Ioo y t, F y s := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := y) (b := t))] with s hs
          have hys : y ∈ Ioo (0 : ℝ) s := ⟨hy'.1, hs.1⟩
          simp [F, indicator_of_mem hys]
        _ ≤ ∫⁻ s in Ioi (0 : ℝ), F y s :=
          lintegral_mono_set fun s hs => hy'.1.trans hs.1
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y, F y s := hswap
    _ ≤ gammaOne w h := by
      unfold gammaOne
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
      have hs' : 0 < s := hs
      have hsub : Ioo (0 : ℝ) s ⊆ Ioi 0 := fun _ hy => hy.1
      have hvol : volume (Ioo (0 : ℝ) s) ≤ ENNReal.ofReal s := by
        simp [Real.volume_Ioo]
      have hsup : (∫⁻ y in Ioo 0 s, h y) ≤
          ⨆ (E : Set ℝ) (_ : MeasurableSet E) (_ : E ⊆ Ioi 0)
            (_ : volume E ≤ ENNReal.ofReal s), ∫⁻ x in E, h x :=
        le_iSup_of_le (Ioo 0 s) (le_iSup_of_le measurableSet_Ioo
          (le_iSup_of_le hsub (le_iSup_of_le hvol le_rfl)))
      calc
        (∫⁻ y, F y s) = (∫⁻ y in Ioo 0 s, h y) * starFun k s := by
          rw [show (fun y => F y s) = fun y => (Ioo 0 s).indicator h y * starFun k s
            from rfl, lintegral_mul_const _ (hh.indicator measurableSet_Ioo),
            lintegral_indicator measurableSet_Ioo]
        _ ≤ (maximalMean h s * ENNReal.ofReal s) * starFun k s := by
          unfold maximalMean
          rw [ENNReal.div_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hs') ENNReal.ofReal_ne_top]
          exact mul_le_mul_left hsup _
        _ ≤ w s * maximalMean h s := by
          rw [mul_assoc, mul_comm (maximalMean h s)]
          exact mul_le_mul_left (hw s hs') _

lemma mean_bound (f : ℝ → ℝ≥0∞) (C : ℝ≥0∞) (hf : ∀ y, f y ≤ C)
    (s : ℝ) (hs : 0 < s) : maximalMean f s ≤ C := by
  unfold maximalMean
  apply (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top).2
  refine iSup_le fun E => iSup_le fun hE => iSup_le fun _ => iSup_le fun hv => ?_
  calc
    (∫⁻ y in E, f y) ≤ ∫⁻ _ in E, C := lintegral_mono hf
    _ = C * volume E := by rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      univ_inter]
    _ ≤ C * ENNReal.ofReal s := mul_le_mul_right hv _

end OMA.P_mo_375256

open OMA.P_mo_375256

theorem OMA.solution : type_of% @OMA.S_mo_375256.main := by
  intro k h w v _ hh _ hv hw hvfin hhfin
  have hbound : gammaOne v (hardy k h) ≤
      (∫⁻ s in Ioi (0 : ℝ), v s) * gammaOne w h := by
    rw [← lintegral_mul_const _ hv]
    unfold gammaOne
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
    exact mul_le_mul_right (mean_bound _ _ (hardy_bound k h w hh hw) s hs) _
  exact ⟨hardy_measurable k h, hbound, hbound.trans_lt (ENNReal.mul_lt_top hvfin hhfin)⟩

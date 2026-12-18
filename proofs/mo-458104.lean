import OMAStatements.S_mo_458104

open MeasureTheory FourierTransform
open scoped SchwartzMap LineDeriv ENNReal
namespace OMA.S_mo_458104

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable section

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_symbol (v : E) : Continuous (symbol v) := by
  unfold symbol
  fun_prop

omit [FiniteDimensional ℝ E] in
theorem measurable_weight (v : E) : Measurable (weight v) :=
  (continuous_symbol v).measurable.enorm.pow_const 2

instance finiteOnCompacts (v : E) : IsFiniteMeasureOnCompacts (freqMeasure v) where
  lt_top_of_isCompact K hK := by
    rw [freqMeasure, withDensity_apply _ hK.measurableSet]
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_symbol v).continuousOn
    calc
      (∫⁻ x in K, weight v x ∂volume) ≤
          ∫⁻ _ in K, ENNReal.ofReal C ^ (2 : ℕ) ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        rw [weight, ← ofReal_norm]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hC x hx)) 2
      _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hK.measure_lt_top

theorem dense_fourier (v : E) :
    Dense {g : Lp ℂ 2 (freqMeasure v) | ∃ f : 𝓢(E,ℂ), g =ᵐ[freqMeasure v] ((𝓕 f : 𝓢(E,ℂ)) : E → ℂ)} := by
  apply (Lp.dense_hasCompactSupport_contDiff (μ := freqMeasure v) (F := ℂ) (p := 2) (by simp)).mono
  rintro g ⟨h, heq, hcomp, hdiff⟩
  let s : 𝓢(E,ℂ) := hcomp.toSchwartzMap hdiff
  refine ⟨𝓕⁻ s, ?_⟩
  rw [FourierTransform.fourier_fourierInv_eq]
  exact heq

theorem fourier_apply_lineDeriv (v : E) (f : 𝓢(E,ℂ)) (x : E) :
    (𝓕 (∂_{v} f)) x = symbol v x * (𝓕 f) x := by
  have ht : (inner ℝ · v).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  simp [symbol, SchwartzMap.smulLeftCLM_apply_apply ht, mul_assoc, Algebra.smul_def]

theorem weighted_eLpNorm (v : E) (f : 𝓢(E,ℂ)) :
    eLpNorm (((𝓕 f : 𝓢(E,ℂ)) : E → ℂ)) 2 (freqMeasure v) = eLpNorm (((𝓕 (∂_{v} f) : 𝓢(E,ℂ)) : E → ℂ)) 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤),
    freqMeasure, lintegral_withDensity_eq_lintegral_mul volume (measurable_weight v) (by fun_prop)]
  congr 1
  apply lintegral_congr
  intro x
  norm_num [fourier_apply_lineDeriv, weight, enorm_mul, mul_pow]

theorem weighted_norm (v : E) (f : 𝓢(E,ℂ)) :
    eLpNorm (((𝓕 f : 𝓢(E,ℂ)) : E → ℂ)) 2 (freqMeasure v) = eLpNorm (((∂_{v} f : 𝓢(E,ℂ)) : E → ℂ)) 2 volume := by
  rw [weighted_eLpNorm]
  rw [← Lp.enorm_toLp ((𝓕 (∂_{v} f) : 𝓢(E,ℂ)).memLp 2 volume),
      ← Lp.enorm_toLp ((∂_{v} f : 𝓢(E,ℂ)).memLp 2 volume)]
  change ‖(𝓕 (∂_{v} f) : 𝓢(E,ℂ)).toLp 2 volume‖ₑ = ‖(∂_{v} f : 𝓢(E,ℂ)).toLp 2 volume‖ₑ
  rw [← ofReal_norm, ← ofReal_norm, SchwartzMap.norm_fourier_toL2_eq]


theorem realization (v : E) (_hv : v ≠ 0) :
    ∃ T : 𝓢(E,ℂ) →ₗ[ℂ] Lp ℂ 2 (freqMeasure v),
      DenseRange T ∧
      ∀ f, T f =ᵐ[freqMeasure v] ((𝓕 f : 𝓢(E,ℂ)) : E → ℂ) ∧
        ‖T f‖ₑ = eLpNorm ((∂_{v} f : 𝓢(E,ℂ)) : E → ℂ) 2 volume := by
  have hf (f : 𝓢(E,ℂ)) : MemLp ((𝓕 f : 𝓢(E,ℂ)) : E → ℂ) 2 (freqMeasure v) := by
    refine ⟨(𝓕 f : 𝓢(E,ℂ)).continuous.aestronglyMeasurable, ?_⟩
    rw [weighted_norm]
    exact (∂_{v} f : 𝓢(E,ℂ)).memLp 2 volume |>.2
  let lift (f : 𝓢(E,ℂ)) := (hf f).toLp _
  have lift_ae (f : 𝓢(E,ℂ)) : lift f =ᵐ[freqMeasure v]
      ((𝓕 f : 𝓢(E,ℂ)) : E → ℂ) := (hf f).coeFn_toLp
  let T : 𝓢(E,ℂ) →ₗ[ℂ] Lp ℂ 2 (freqMeasure v) :=
    { toFun := lift
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [lift_ae (f+g), lift_ae f, lift_ae g,
          Lp.coeFn_add (lift f) (lift g)] with x hfg hf' hg' ha
        rw [hfg, ha]
        change (𝓕 (f+g) : 𝓢(E,ℂ)) x = lift f x + lift g x
        rw [hf', hg', FourierTransform.fourier_add, SchwartzMap.add_apply]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [lift_ae (c • f), lift_ae f, Lp.coeFn_smul c (lift f)] with x hcf hf' hs
        change lift (c • f) x = (c • lift f) x
        rw [hcf, hs]
        change (𝓕 (c • f) : 𝓢(E,ℂ)) x = c • lift f x
        rw [hf', FourierTransform.fourier_smul, SchwartzMap.smul_apply] }
  refine ⟨T, (dense_fourier v).mono ?_, ?_⟩
  · rintro g ⟨f, h⟩
    exact ⟨f, Lp.ext ((hf f).coeFn_toLp.trans h.symm)⟩
  · intro f
    refine ⟨(hf f).coeFn_toLp, ?_⟩
    exact (Lp.enorm_toLp (hf f)).trans (weighted_norm v f)

end
end OMA.S_mo_458104

open OMA.S_mo_458104

theorem OMA.solution : type_of% @OMA.S_mo_458104.main := @realization

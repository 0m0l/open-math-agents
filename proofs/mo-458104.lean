import OMAStatements.S_mo_458104
import Mathlib

namespace OMA.W239.F
open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap LineDeriv ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem symb_cont (v : E) : Continuous (OMA.S_mo_458104.symbol v) := by
  unfold OMA.S_mo_458104.symbol; fun_prop

theorem fourier_D (v : E) (f : 𝓢(E, ℂ)) (x : E) :
    (𝓕 (∂_{v} f) : 𝓢(E, ℂ)) x = OMA.S_mo_458104.symbol v x * (𝓕 f : 𝓢(E, ℂ)) x := by
  rw [fourier_lineDerivOp_eq]
  have : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  simp [smulLeftCLM_apply_apply this, OMA.S_mo_458104.symbol]
  ring

theorem eLp_D (v : E) (f : 𝓢(E, ℂ)) :
    eLpNorm ((∂_{v} f : 𝓢(E, ℂ)) : E → ℂ) 2 volume =
      eLpNorm (fun x => OMA.S_mo_458104.symbol v x * (𝓕 f : 𝓢(E, ℂ)) x) 2 volume := by
  have h1 := norm_fourier_toL2_eq (∂_{v} f)
  rw [norm_toLp, norm_toLp] at h1
  have h2 := (ENNReal.toReal_eq_toReal_iff' ((𝓕 (∂_{v} f)).memLp 2 volume).eLpNorm_ne_top
    ((∂_{v} f).memLp 2 volume).eLpNorm_ne_top).1 h1
  rw [← h2]
  congr 1
  funext x
  exact fourier_D v f x

theorem eLp_w (v : E) (g : E → ℂ) (hg : Continuous g) :
    eLpNorm g 2 (OMA.S_mo_458104.freqMeasure v) =
      eLpNorm (fun x => OMA.S_mo_458104.symbol v x * g x) 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  congr 1
  rw [OMA.S_mo_458104.freqMeasure, lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (OMA.S_mo_458104.weight v) from (symb_cont v).measurable.enorm.pow_const 2)
    (hg.measurable.enorm.pow_const _)]
  congr 1
  funext x
  simp only [Pi.mul_apply, OMA.S_mo_458104.weight, enorm_mul, ENNReal.toReal_ofNat, ENNReal.rpow_two]
  ring

theorem aux : ∀ (v : E), v ≠ 0 →
    ∃ T : 𝓢(E,ℂ) →ₗ[ℂ] Lp ℂ 2 (OMA.S_mo_458104.freqMeasure v),
      DenseRange T ∧
      ∀ f, T f =ᵐ[OMA.S_mo_458104.freqMeasure v] ((𝓕 f : 𝓢(E,ℂ)) : E → ℂ) ∧
        ‖T f‖ₑ = eLpNorm ((∂_{v} f : 𝓢(E,ℂ)) : E → ℂ) 2 volume := by
  intro v _
  have hmem : ∀ f : 𝓢(E, ℂ), MemLp ((𝓕 f : 𝓢(E, ℂ)) : E → ℂ) 2 (OMA.S_mo_458104.freqMeasure v) :=
    fun f => ⟨(𝓕 f).continuous.aestronglyMeasurable, by
      rw [eLp_w v _ (𝓕 f).continuous, ← eLp_D]
      exact ((∂_{v} f).memLp 2 volume).2⟩
  let T : 𝓢(E,ℂ) →ₗ[ℂ] Lp ℂ 2 (OMA.S_mo_458104.freqMeasure v) :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := by
        intro f g
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => by simp)
      map_smul' := by
        intro c f
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => by simp) }
  have hT : ∀ f, T f = (hmem f).toLp _ := fun f => rfl
  refine ⟨T, ?_, ?_⟩
  · have hw : OMA.S_mo_458104.weight v =
        fun x => ((‖OMA.S_mo_458104.symbol v x‖₊ ^ 2 : NNReal) : ℝ≥0∞) := by
      funext x; simp [OMA.S_mo_458104.weight, enorm_eq_nnnorm]
    have : IsLocallyFiniteMeasure (OMA.S_mo_458104.freqMeasure v) := by
      rw [OMA.S_mo_458104.freqMeasure, hw]
      exact IsLocallyFiniteMeasure.withDensity_coe ((symb_cont v).nnnorm.pow 2)
    have hd := Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := OMA.S_mo_458104.freqMeasure v)
      (p := 2) (by norm_num)
    apply hd.mono
    rintro h ⟨g, hfg, hc, hsm⟩
    refine ⟨𝓕⁻ (hc.toSchwartzMap hsm), ?_⟩
    rw [hT]
    apply Lp.ext
    filter_upwards [(hmem (𝓕⁻ (hc.toSchwartzMap hsm))).coeFn_toLp, hfg] with x h1 h2
    rw [h1, h2, FourierTransform.fourier_fourierInv_eq]
    rfl
  · intro f
    refine ⟨(hmem f).coeFn_toLp, ?_⟩
    rw [hT, Lp.enorm_def, eLpNorm_congr_ae (hmem f).coeFn_toLp, eLp_w v _ (𝓕 f).continuous, eLp_D]

end OMA.W239.F

theorem OMA.solution : type_of% @OMA.S_mo_458104.main := @OMA.W239.F.aux

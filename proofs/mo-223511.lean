import OMAStatements.S_mo_223511

open OMA.S_mo_223511 MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace DriftNeutralCall

theorem tilted_density (u z : ℝ) :
    gaussianPDFReal 0 1 z * tilt u z = gaussianPDFReal u 1 z := by
  unfold gaussianPDFReal tilt
  rw [mul_assoc, ← exp_add]
  push_cast
  congr 2
  ring

theorem mixed_tilt_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (u : Ω → ℝ) (hu : Measurable u) :
    (∫⁻ z, ENNReal.ofReal (gaussianPDFReal 0 1 z.2 * tilt (u z.1) z.2) ∂μ.prod volume) = 1 := by
  have hTilt : Measurable (fun z : Ω × ℝ => tilt (u z.1) z.2) := by
    unfold tilt
    fun_prop
  have hm : Measurable
      (fun z : Ω × ℝ => ENNReal.ofReal (gaussianPDFReal 0 1 z.2 * tilt (u z.1) z.2)) :=
    ((measurable_gaussianPDFReal 0 1).comp measurable_snd |>.mul hTilt).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  have hz (x : Ω) :
      (∫⁻ z, ENNReal.ofReal (gaussianPDFReal 0 1 z * tilt (u x) z)) = 1 := by
    simp_rw [tilted_density]
    have h := ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal (u x) 1)
      (Filter.Eventually.of_forall (gaussianPDFReal_nonneg (u x) 1))
    rw [← h, integral_gaussianPDFReal_eq_one (u x) (by norm_num), ENNReal.ofReal_one]
  simp_rw [hz, lintegral_const, measure_univ, mul_one]

private theorem exp_mul_pdf (u z : ℝ) :
    exp (u*z)*gaussianPDFReal 0 1 z = exp (u^2/2)*gaussianPDFReal u 1 z := by
  rw [← tilted_density u z]
  have he : exp (u^2/2)*tilt u z = exp (u*z) := by
    rw [tilt, ← exp_add]
    congr 1
    ring
  calc
    _ = (exp (u^2/2)*tilt u z)*gaussianPDFReal 0 1 z := by rw [he]
    _ = _ := by ring

theorem integral_tilted_tail (u a : ℝ) :
    (∫ z in Ioi a, exp (u*z)*gaussianPDFReal 0 1 z) =
      exp (u^2/2)*normalTail (a-u) := by
  simp_rw [exp_mul_pdf u]
  rw [integral_const_mul]
  congr 1
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (-u)
  have hp : MeasurePreserving e volume volume := measurePreserving_add_right volume (-u)
  have hs : e ⁻¹' Ioi (a-u) = Ioi a := by
    ext z
    change (a-u < z + -u) ↔ a < z
    constructor <;> intro hh <;> linarith
  have h := hp.setIntegral_preimage_emb e.measurableEmbedding (gaussianPDFReal 0 1) (Ioi (a-u))
  rw [hs] at h
  have hPoint (z : ℝ) : gaussianPDFReal 0 1 (e z) = gaussianPDFReal u 1 z := by
    simp [gaussianPDFReal, e, sub_eq_add_neg]
  simp_rw [hPoint] at h
  exact h

private theorem lognormal_call (base strike w : ℝ)
    (hf : 0 < base) (hk : 0 < strike) (hw : 0 < w) :
    (∫ z, max 0 (base*exp (w*z)-strike)*gaussianPDFReal 0 1 z) =
      base*exp (w^2/2)*normalTail (strikeCutoff base strike w-w) -
        strike*normalTail (strikeCutoff base strike w) := by
  let a := strikeCutoff base strike w
  have hK (z : ℝ) : (strike < base*exp (w*z)) ↔ a < z := by
    calc
      _ ↔ strike/base < exp (w*z) := by
        rw [div_lt_iff₀ hf, mul_comm]
      _ ↔ log (strike/base) < w*z := by
        rw [← exp_log (div_pos hk hf), exp_lt_exp, log_exp]
      _ ↔ _ := by
        rw [show a = log (strike/base)/w from rfl, div_lt_iff₀ hw, mul_comm]
  have hE (z : ℝ) :
      max 0 (base*exp (w*z)-strike)*gaussianPDFReal 0 1 z =
        (Ioi a).indicator (fun z => (base*exp (w*z)-strike)*gaussianPDFReal 0 1 z) z := by
    by_cases hz : a < z
    · rw [indicator_of_mem (show z ∈ Ioi a from hz), max_eq_right (sub_nonneg.mpr ((hK z).mpr hz).le)]
    · rw [indicator_of_notMem (show z ∉ Ioi a from hz),
        max_eq_left (sub_nonpos.mpr (le_of_not_gt (fun h => hz ((hK z).mp h)))), zero_mul]
  simp_rw [hE]
  rw [integral_indicator measurableSet_Ioi]
  have hX : Integrable (fun z => exp (w*z)*gaussianPDFReal 0 1 z) (volume.restrict (Ioi a)) := by
    simp_rw [exp_mul_pdf w]
    exact ((integrable_gaussianPDFReal w 1).const_mul _).integrableOn
  have h1 : Integrable (fun z => base*(exp (w*z)*gaussianPDFReal 0 1 z))
      (volume.restrict (Ioi a)) := hX.const_mul _
  have h2 : Integrable (fun z => strike*gaussianPDFReal 0 1 z) (volume.restrict (Ioi a)) :=
    ((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn
  simp_rw [sub_mul, mul_assoc base]
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul, integral_tilted_tail]
  unfold normalTail
  ring

theorem discounted_call (s strike rateTime w : ℝ)
    (hs : 0 < s) (hk : 0 < strike) (hw : 0 < w) :
    let base := s*exp (rateTime-w^2/2)
    let cut := strikeCutoff base strike w
    exp (-rateTime)*(∫ z, max 0 (s*exp (rateTime-w^2/2+w*z)-strike)*
      gaussianPDFReal 0 1 z) =
      s*normalTail (cut-w) - strike*exp (-rateTime)*normalTail cut := by
  dsimp only
  let base := s*exp (rateTime-w^2/2)
  have hb : 0 < base := mul_pos hs (exp_pos _)
  have he (z : ℝ) : s*exp (rateTime-w^2/2+w*z) = base*exp (w*z) := by
    rw [exp_add]
    unfold base
    ring
  simp_rw [he]
  rw [lognormal_call base strike w hb hk hw]
  have hscale : exp (-rateTime)*(base*exp (w^2/2)) = s := by
    unfold base
    calc
      _ = s*(exp (-rateTime)*exp (rateTime-w^2/2)*exp (w^2/2)) := by ring
      _ = _ := by rw [← exp_add, ← exp_add]; ring_nf; simp
  rw [mul_sub, ← mul_assoc, hscale]
  ring

end DriftNeutralCall

theorem OMA.solution : type_of% @OMA.S_mo_223511.main := by
  refine ⟨DriftNeutralCall.tilted_density, ?_, DriftNeutralCall.integral_tilted_tail,
    DriftNeutralCall.discounted_call⟩
  intro Ω _ μ _ u hu
  exact DriftNeutralCall.mixed_tilt_mass μ u hu

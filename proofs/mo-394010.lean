/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 1336c061293a546cc1e6fd653daac245ddd37ccb).
Proof from @asieke (PR #207450, commit 383ff308e9f07612c359ecda48761d7069260fa6).
Source: https://github.com/asieke/open-math-agents/blob/383ff308e9f07612c359ecda48761d7069260fa6/proofs/mo-394010.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_394010

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace OMA.S_mo_394010

lemma measurable_mk : Measurable (fun z : ℝ × ℝ => Complex.mk z.1 z.2) :=
  Complex.measurableEquivRealProd.symm.measurable

instance instProbCG : IsProbabilityMeasure complexGaussian := by
  unfold complexGaussian
  exact Measure.isProbabilityMeasure_map measurable_mk.aemeasurable

instance instProbGV (n : ℕ) : IsProbabilityMeasure (gaussianVectors n) := by
  unfold gaussianVectors; infer_instance

lemma pdf_half (x : ℝ) :
    gaussianPDF 0 (1/2) x = ENNReal.ofReal ((√Real.pi)⁻¹ * Real.exp (-x^2)) := by
  rw [gaussianPDF, gaussianPDFReal]
  have h1 : (2 * Real.pi * ((1/2 : NNReal) : ℝ)) = Real.pi := by
    push_cast; ring
  have h2 : -(x - 0) ^ 2 / (2 * ((1/2 : NNReal) : ℝ)) = -x^2 := by
    push_cast; ring
  rw [h1, h2]

noncomputable def cgDens (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)

lemma measurable_cgDens : Measurable cgDens := by
  unfold cgDens
  fun_prop

lemma lintegral_cg (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂complexGaussian = ∫⁻ z : ℂ, cgDens z * f z := by
  have hg : gaussianReal 0 (1/2) = volume.withDensity (gaussianPDF 0 (1/2)) :=
    gaussianReal_of_var_ne_zero 0 (by norm_num)
  have hm : Measurable (gaussianPDF 0 (1/2)) := measurable_gaussianPDF 0 (1/2)
  have hmp := MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod
  unfold complexGaussian
  rw [lintegral_map hf measurable_mk, hg, prod_withDensity hm hm,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (show Measurable (fun a : ℝ × ℝ => f (Complex.mk a.1 a.2)) from hf.comp measurable_mk),
    ← hmp.lintegral_comp
      (show Measurable (fun z => cgDens z * f z) from measurable_cgDens.mul hf)]
  refine lintegral_congr fun p => ?_
  have h1 : (Complex.measurableEquivRealProd.symm p) = Complex.mk p.1 p.2 := rfl
  simp only [Pi.mul_apply, h1]
  congr 1
  rw [pdf_half, pdf_half, ← ENNReal.ofReal_mul (by positivity), cgDens]
  congr 1
  have hn : ‖Complex.mk p.1 p.2‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
  rw [hn, neg_add, Real.exp_add]
  have hpi : (√Real.pi)⁻¹ * (√Real.pi)⁻¹ = Real.pi⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt Real.pi_pos.le]
  rw [div_eq_mul_inv, ← hpi]
  ring

lemma cg_eq_withDensity : complexGaussian = (volume : Measure ℂ).withDensity cgDens := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_cg f hf, lintegral_withDensity_eq_lintegral_mul _ measurable_cgDens hf]
  rfl

/-- complex scaling of Lebesgue measure on the plane -/
lemma lintegral_cmul (c : ℂ) (hc : c ≠ 0) (F : ℂ → ℝ≥0∞) :
    ∫⁻ z, F (c * z) = ENNReal.ofReal ((‖c‖ ^ 2)⁻¹) * ∫⁻ z, F z := by
  have hdet : LinearMap.det (Algebra.lmul ℝ ℂ c : ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2 := by
    rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  have hne : LinearMap.det (Algebra.lmul ℝ ℂ c : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
    rw [hdet]; positivity
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) hne
  have hemb : MeasurableEmbedding (fun z : ℂ => c * z) :=
    (Homeomorph.mulLeft₀ c hc).measurableEmbedding
  have hfun : (⇑(Algebra.lmul ℝ ℂ c : ℂ →ₗ[ℝ] ℂ)) = fun z : ℂ => c * z := by
    ext z; simp
  rw [hfun, hdet] at hmap
  rw [← hemb.lintegral_map, hmap, lintegral_smul_measure, abs_of_nonneg (by positivity)]
  rfl

lemma cgDens_mul (c z : ℂ) (hc : ‖c‖ = 1) : cgDens (c * z) = cgDens z := by
  unfold cgDens
  rw [norm_mul, hc, one_mul]

/-- rotation invariance of the complex Gaussian -/
lemma cg_map_rot (c : ℂ) (hc : ‖c‖ = 1) :
    complexGaussian.map (fun z => c * z) = complexGaussian := by
  have hc0 : c ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  have hmeas : Measurable (fun z : ℂ => c * z) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hmeas,
    lintegral_cg _ (show Measurable (fun z => f (c * z)) from hf.comp hmeas), lintegral_cg f hf]
  have h1 : ∫⁻ z : ℂ, cgDens z * f (c * z) = ∫⁻ z : ℂ, (fun w => cgDens w * f w) (c * z) :=
    lintegral_congr fun z => by simp only [cgDens_mul c z hc]
  rw [h1, lintegral_cmul c hc0 (fun w => cgDens w * f w), hc]
  simp

lemma cg_rpow_aux (s : ℝ) (hs : -1 < s) :
    ∫ z : ℂ, ‖z‖ ^ (2 * s) * Real.exp (-‖z‖ ^ 2) = Real.pi * Real.Gamma (s + 1) := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2 * s) (by norm_num)
    (by linarith)
  have h2 : (2 * s + 2) / 2 = s + 1 := by ring
  rw [h2] at h
  have h3 : (2 * Real.pi / 2) = Real.pi := by ring
  rw [h3] at h
  rw [← h]
  congr 1
  ext z
  rw [Real.rpow_two]

/-- radial moments of the complex Gaussian -/
lemma lintegral_cg_rpow (s : ℝ) (hs : -1 < s) :
    ∫⁻ z, ENNReal.ofReal (‖z‖ ^ (2 * s)) ∂complexGaussian
      = ENNReal.ofReal (Real.Gamma (s + 1)) := by
  rw [lintegral_cg _ (by fun_prop)]
  have hG : 0 < Real.Gamma (s + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hint : Integrable (fun z : ℂ => ‖z‖ ^ (2 * s) * Real.exp (-‖z‖ ^ 2)) := by
    by_contra hni
    have h0 := integral_undef hni
    rw [cg_rpow_aux s hs] at h0
    have : 0 < Real.pi * Real.Gamma (s + 1) := mul_pos Real.pi_pos hG
    linarith
  have hpt : ∀ z : ℂ, cgDens z * ENNReal.ofReal (‖z‖ ^ (2 * s))
      = ENNReal.ofReal (Real.pi⁻¹ * (‖z‖ ^ (2 * s) * Real.exp (-‖z‖ ^ 2))) := by
    intro z
    rw [cgDens, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (Eventually.of_forall fun z => by positivity)]
  rw [integral_const_mul, cg_rpow_aux s hs, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]

lemma cg_singleton (w : ℂ) : complexGaussian {w} = 0 := by
  rw [cg_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _ (by simp)


theorem part1 (n : ℕ) (γ : ℝ) (hn : n ≤ 1) : mehta n γ = 1 := by
  have : IsEmpty (Pair n) := ⟨fun p => by
    have h1 : (p.val.1 : ℕ) < p.val.2 := p.property
    have := p.val.2.isLt
    omega⟩
  simp [mehta]


noncomputable def sphDens (ζ : ℂ) : ℝ≥0∞ := ENNReal.ofReal ((Real.pi * (1 + ‖ζ‖ ^ 2) ^ 2)⁻¹)

noncomputable def sph : Measure ℂ := (volume : Measure ℂ).withDensity sphDens

lemma measurable_sphDens : Measurable sphDens := by
  unfold sphDens
  fun_prop

lemma lintegral_pi_two (Ψ : ℂ × ℂ → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ∫⁻ a, Ψ (a 0, a 1) ∂(Measure.pi (fun _ : Fin 2 => complexGaussian)) =
      ∫⁻ a0, ∫⁻ a1, Ψ (a0, a1) ∂complexGaussian ∂complexGaussian := by
  have h := measurePreserving_piFinTwo (fun _ : Fin 2 => complexGaussian)
  have h2 := h.lintegral_comp hΨ
  rw [lintegral_prod _ hΨ.aemeasurable] at h2
  exact h2

/-- independence of direction and radius for a Gaussian vector of the plane -/
lemma L5 (φ : ℂ → ℝ≥0∞) (hφ : Measurable φ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ a, φ (a 1 / a 0) * f (‖a 0‖ ^ 2 + ‖a 1‖ ^ 2)
        ∂(Measure.pi (fun _ : Fin 2 => complexGaussian))
      = (∫⁻ ζ, φ ζ ∂sph) *
          ∫⁻ w, ENNReal.ofReal (‖w‖ ^ 2) * f (‖w‖ ^ 2) ∂complexGaussian := by
  have hRm : Measurable (fun w : ℂ => ENNReal.ofReal (‖w‖ ^ 2) * f (‖w‖ ^ 2)) := by fun_prop
  rw [lintegral_pi_two (fun p : ℂ × ℂ => φ (p.2 / p.1) * f (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
    (by fun_prop)]
  let K : ℂ → ℂ → ℝ≥0∞ := fun a0 ζ =>
    ENNReal.ofReal (‖a0‖ ^ 2) * (cgDens (a0 * ζ) * (φ ζ * f (‖a0‖ ^ 2 * (1 + ‖ζ‖ ^ 2))))
  have hK : Measurable (Function.uncurry K) := by
    have : Function.uncurry K = fun p : ℂ × ℂ =>
        ENNReal.ofReal (‖p.1‖ ^ 2) * (ENNReal.ofReal (Real.exp (-‖p.1 * p.2‖ ^ 2) / Real.pi) *
          (φ p.2 * f (‖p.1‖ ^ 2 * (1 + ‖p.2‖ ^ 2)))) := rfl
    rw [this]
    fun_prop
  have hK2 : Measurable (Function.uncurry fun a0 ζ => cgDens a0 * K a0 ζ) := by
    have : (Function.uncurry fun a0 ζ => cgDens a0 * K a0 ζ) = fun p : ℂ × ℂ =>
        cgDens p.1 * Function.uncurry K p := rfl
    rw [this]
    exact (measurable_cgDens.comp measurable_fst).mul hK
  have h1 : ∀ a0 : ℂ, a0 ≠ 0 →
      ∫⁻ a1, φ (a1 / a0) * f (‖a0‖ ^ 2 + ‖a1‖ ^ 2) ∂complexGaussian = ∫⁻ ζ, K a0 ζ := by
    intro a0 ha0
    rw [lintegral_cg _ (by fun_prop)]
    have hsc := lintegral_cmul a0 ha0
      (fun a1 => cgDens a1 * (φ (a1 / a0) * f (‖a0‖ ^ 2 + ‖a1‖ ^ 2)))
    have hpos : 0 < ‖a0‖ ^ 2 := by positivity
    have hcancel : ENNReal.ofReal (‖a0‖ ^ 2) * ENNReal.ofReal ((‖a0‖ ^ 2)⁻¹) = 1 := by
      rw [← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]
    calc ∫⁻ a1, cgDens a1 * (φ (a1 / a0) * f (‖a0‖ ^ 2 + ‖a1‖ ^ 2))
        = ENNReal.ofReal (‖a0‖ ^ 2) * (ENNReal.ofReal ((‖a0‖ ^ 2)⁻¹) *
            ∫⁻ a1, cgDens a1 * (φ (a1 / a0) * f (‖a0‖ ^ 2 + ‖a1‖ ^ 2))) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ = ENNReal.ofReal (‖a0‖ ^ 2) * ∫⁻ ζ, cgDens (a0 * ζ) *
            (φ (a0 * ζ / a0) * f (‖a0‖ ^ 2 + ‖a0 * ζ‖ ^ 2)) := by
          rw [← hsc]
      _ = ∫⁻ ζ, K a0 ζ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun ζ => ?_
          simp only [K]
          rw [mul_div_cancel_left₀ _ ha0, norm_mul, mul_pow]
          have e : ‖a0‖ ^ 2 + ‖a0‖ ^ 2 * ‖ζ‖ ^ 2 = ‖a0‖ ^ 2 * (1 + ‖ζ‖ ^ 2) := by ring
          rw [e]
  have hae : ∀ᵐ a0 ∂complexGaussian, a0 ≠ 0 := by
    rw [ae_iff]
    simpa using cg_singleton 0
  have h2 : ∫⁻ a0, ∫⁻ a1, φ (a1 / a0) * f (‖a0‖ ^ 2 + ‖a1‖ ^ 2) ∂complexGaussian
        ∂complexGaussian = ∫⁻ a0, (∫⁻ ζ, K a0 ζ) ∂complexGaussian := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with a0 ha0 using h1 a0 ha0
  rw [h2, lintegral_cg _
    (show Measurable (fun a0 => ∫⁻ ζ, K a0 ζ) from hK.lintegral_prod_right')]
  have h3 : ∀ a0 : ℂ, cgDens a0 * ∫⁻ ζ, K a0 ζ = ∫⁻ ζ, cgDens a0 * K a0 ζ := by
    intro a0
    exact (lintegral_const_mul' (cgDens a0) (fun ζ => K a0 ζ)
      (by unfold cgDens; exact ENNReal.ofReal_ne_top)).symm
  simp_rw [h3]
  rw [lintegral_lintegral_swap hK2.aemeasurable]
  have h4 : ∀ ζ : ℂ, ∫⁻ a0, cgDens a0 * K a0 ζ = φ ζ * sphDens ζ *
      ∫⁻ w, ENNReal.ofReal (‖w‖ ^ 2) * f (‖w‖ ^ 2) ∂complexGaussian := by
    intro ζ
    set u : ℝ := 1 + ‖ζ‖ ^ 2 with hu
    have hupos : 0 < u := by positivity
    set t : ℂ := ((Real.sqrt u : ℝ) : ℂ) with ht
    have htn : ‖t‖ ^ 2 = u := by
      rw [ht, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hupos.le]
    have ht0 : t ≠ 0 := by
      intro h
      rw [h, norm_zero] at htn
      nlinarith
    let H : ℂ → ℝ≥0∞ := fun w =>
      ENNReal.ofReal (u⁻¹ / Real.pi) * (cgDens w * (ENNReal.ofReal (‖w‖ ^ 2) * f (‖w‖ ^ 2)))
    have hH : Measurable H := (measurable_cgDens.mul hRm).const_mul _
    have hpt : ∀ a0 : ℂ, cgDens a0 * K a0 ζ = φ ζ * H (t * a0) := by
      intro a0
      simp only [K, H, cgDens]
      rw [norm_mul, norm_mul, mul_pow, mul_pow, htn]
      have e1 : ‖a0‖ ^ 2 * u = u * ‖a0‖ ^ 2 := mul_comm _ _
      have e2 : ENNReal.ofReal (Real.exp (-‖a0‖ ^ 2) / Real.pi) * (ENNReal.ofReal (‖a0‖ ^ 2) *
          ENNReal.ofReal (Real.exp (-(‖a0‖ ^ 2 * ‖ζ‖ ^ 2)) / Real.pi))
          = ENNReal.ofReal (u⁻¹ / Real.pi) *
              (ENNReal.ofReal (Real.exp (-(u * ‖a0‖ ^ 2)) / Real.pi) *
                ENNReal.ofReal (u * ‖a0‖ ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e3 : Real.exp (-(u * ‖a0‖ ^ 2))
            = Real.exp (-‖a0‖ ^ 2) * Real.exp (-(‖a0‖ ^ 2 * ‖ζ‖ ^ 2)) := by
          rw [← Real.exp_add]
          congr 1
          rw [hu]
          ring
        rw [e3]
        field_simp
      rw [e1]
      calc ENNReal.ofReal (Real.exp (-‖a0‖ ^ 2) / Real.pi) *
            (ENNReal.ofReal (‖a0‖ ^ 2) *
              (ENNReal.ofReal (Real.exp (-(‖a0‖ ^ 2 * ‖ζ‖ ^ 2)) / Real.pi) *
                (φ ζ * f (u * ‖a0‖ ^ 2))))
          = (ENNReal.ofReal (Real.exp (-‖a0‖ ^ 2) / Real.pi) * (ENNReal.ofReal (‖a0‖ ^ 2) *
              ENNReal.ofReal (Real.exp (-(‖a0‖ ^ 2 * ‖ζ‖ ^ 2)) / Real.pi))) *
              (φ ζ * f (u * ‖a0‖ ^ 2)) := by ring
        _ = φ ζ * (ENNReal.ofReal (u⁻¹ / Real.pi) *
              (ENNReal.ofReal (Real.exp (-(u * ‖a0‖ ^ 2)) / Real.pi) *
                (ENNReal.ofReal (u * ‖a0‖ ^ 2) * f (u * ‖a0‖ ^ 2)))) := by
            rw [e2]; ring
    simp_rw [hpt]
    rw [lintegral_const_mul (φ ζ) (show Measurable (fun a0 => H (t * a0)) from
        hH.comp (measurable_const.mul measurable_id)),
      lintegral_cmul t ht0 H, htn]
    simp only [H]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_cg _ hRm]
    have e5 : sphDens ζ = ENNReal.ofReal u⁻¹ * ENNReal.ofReal (u⁻¹ / Real.pi) := by
      rw [sphDens, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← hu]
      field_simp
    rw [e5]
    ring
  simp_rw [h4]
  rw [lintegral_mul_const _
    (show Measurable (fun y => φ y * sphDens y) from hφ.mul measurable_sphDens)]
  congr 1
  rw [sph, lintegral_withDensity_eq_lintegral_mul _ measurable_sphDens hφ]
  refine lintegral_congr fun ζ => ?_
  simp only [Pi.mul_apply]
  rw [mul_comm]



noncomputable def Theta (a : Fin 2 → ℂ) : ℂ × ℝ := (a 1 / a 0, ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2)

lemma measurable_Theta : Measurable Theta := by
  unfold Theta
  fun_prop

noncomputable def tauM : Measure ℝ :=
  (complexGaussian.withDensity (fun w => ENNReal.ofReal (‖w‖ ^ 2))).map (fun w => ‖w‖ ^ 2)

lemma lintegral_tau (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ r, f r ∂tauM = ∫⁻ w, ENNReal.ofReal (‖w‖ ^ 2) * f (‖w‖ ^ 2) ∂complexGaussian := by
  have hm : Measurable (fun w : ℂ => ‖w‖ ^ 2) := by fun_prop
  rw [tauM, lintegral_map hf hm,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (show Measurable (fun w : ℂ => f (‖w‖ ^ 2)) from hf.comp hm)]
  rfl

lemma cg_ae_ne_zero : ∀ᵐ w ∂complexGaussian, w ≠ 0 := by
  rw [ae_iff]
  simpa using cg_singleton 0

lemma tau_rpow (s : ℝ) (hs : -2 < s) :
    ∫⁻ r, ENNReal.ofReal (r ^ s) ∂tauM = ENNReal.ofReal (Real.Gamma (s + 2)) := by
  rw [lintegral_tau _ (by fun_prop)]
  have h := lintegral_cg_rpow (s + 1) (by linarith)
  have e : s + 1 + 1 = s + 2 := by ring
  rw [e] at h
  rw [← h]
  refine lintegral_congr_ae ?_
  filter_upwards [cg_ae_ne_zero] with w hw
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
  congr 1
  push_cast
  ring

instance instProbTau : IsProbabilityMeasure tauM := by
  constructor
  have h := tau_rpow 0 (by norm_num)
  simpa using h

instance instProbSph : IsProbabilityMeasure sph := by
  constructor
  have h := L5 (fun _ => 1) measurable_const (fun _ => 1) measurable_const
  have h2 := lintegral_tau (fun _ => 1) measurable_const
  rw [← h2] at h
  simpa using h.symm

/-- direction and squared radius are independent, with explicit laws -/
lemma map_Theta :
    (Measure.pi (fun _ : Fin 2 => complexGaussian)).map Theta = sph.prod tauM := by
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply measurable_Theta (hs.prod ht)]
  have h := L5 (s.indicator 1) (measurable_one.indicator hs) (t.indicator 1)
    (measurable_one.indicator ht)
  rw [lintegral_indicator_one hs, ← lintegral_tau _ (measurable_one.indicator ht),
    lintegral_indicator_one ht] at h
  rw [← h, ← lintegral_indicator_one (measurable_Theta (hs.prod ht))]
  refine lintegral_congr fun a => ?_
  have h1 : (Theta a).1 = a 1 / a 0 := rfl
  have h2 : (Theta a).2 = ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 := rfl
  by_cases hs' : a 1 / a 0 ∈ s <;> by_cases ht' : ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 ∈ t <;>
    simp [Set.indicator, Set.mem_prod, h1, h2, hs', ht']

lemma map_Theta_pi (n : ℕ) :
    (gaussianVectors n).map (fun a i => Theta (a i))
      = Measure.pi (fun _ : Fin n => sph.prod tauM) := by
  unfold gaussianVectors
  have : ∀ i : Fin n, SigmaFinite
      ((Measure.pi (fun _ : Fin 2 => complexGaussian)).map Theta) := by
    intro i
    rw [map_Theta]
    infer_instance
  rw [Measure.pi_map_pi (fun i => measurable_Theta.aemeasurable)]
  simp_rw [map_Theta]

lemma lintegral_pi_prod {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (g : ι → α → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi fun _ : ι => μ) = ∏ i, ∫⁻ y, g i y ∂μ := by
  have hind : iIndepFun (fun i (x : ι → α) => g i (x i)) (Measure.pi fun _ : ι => μ) :=
    iIndepFun_pi (fun i => (hg i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    (fun i => (hg i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval (fun _ : ι => μ) i).lintegral_comp (hg i)

noncomputable def chord (ζ ξ : ℂ) : ℝ := ‖ζ - ξ‖ ^ 2 / ((1 + ‖ζ‖ ^ 2) * (1 + ‖ξ‖ ^ 2))

lemma chord_nonneg (ζ ξ : ℂ) : 0 ≤ chord ζ ξ := by
  unfold chord
  positivity

lemma measurable_chord : Measurable (fun p : ℂ × ℂ => chord p.1 p.2) := by
  unfold chord
  fun_prop

noncomputable def sdeg {n : ℕ} (t : Pair n → ℝ) (i : Fin n) : ℝ :=
  ∑ p : Pair n, if p.val.1 = i ∨ p.val.2 = i then t p else 0

lemma det_factor {n : ℕ} (a : Vectors n) (h : ∀ i, a i 0 ≠ 0) (p : Pair n) :
    ‖determinant a p‖ ^ 2 = (Theta (a p.val.1)).2 * (Theta (a p.val.2)).2 *
      chord (Theta (a p.val.1)).1 (Theta (a p.val.2)).1 := by
  simp only [determinant, Theta, chord]
  set x := a p.val.1 0 with hx
  set y := a p.val.1 1 with hy
  set x' := a p.val.2 0 with hx'
  set y' := a p.val.2 1 with hy'
  have hx0 : x ≠ 0 := h _
  have hx0' : x' ≠ 0 := h _
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hxp' : 0 < ‖x'‖ := norm_pos_iff.mpr hx0'
  have e1 : y / x - y' / x' = -(x * y' - y * x') / (x * x') := by
    field_simp
    ring
  rw [e1, norm_div, norm_neg, norm_mul, norm_div, norm_div]
  field_simp

lemma prod_pair_regroup {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (t : Pair n → ℝ) :
    ∏ p : Pair n, (r p.val.1 ^ t p * r p.val.2 ^ t p) = ∏ i, r i ^ sdeg t i := by
  have h1 : ∀ i, r i ^ sdeg t i
      = ∏ p : Pair n, r i ^ (if p.val.1 = i ∨ p.val.2 = i then t p else 0) :=
    fun i => Real.rpow_sum_of_pos (hr i) _ _
  simp_rw [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
  rw [← Finset.prod_subset (Finset.subset_univ {p.val.1, p.val.2})]
  · rw [Finset.prod_pair hne]
    simp
  · intro i _ hi
    have h2 : ¬ (p.val.1 = i ∨ p.val.2 = i) := by
      intro h3
      apply hi
      rcases h3 with h3 | h3
      · simp [h3]
      · simp [h3]
    simp [h2]

/-- the angular integrand -/
noncomputable def angF {n : ℕ} (t : Pair n → ℝ) (ζ : Fin n → ℂ) : ℝ :=
  ∏ p : Pair n, chord (ζ p.val.1) (ζ p.val.2) ^ t p

lemma measurable_angF {n : ℕ} (t : Pair n → ℝ) : Measurable (angF t) := by
  unfold angF chord
  fun_prop

lemma angF_nonneg {n : ℕ} (t : Pair n → ℝ) (ζ : Fin n → ℂ) : 0 ≤ angF t ζ :=
  Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (chord_nonneg _ _) _

lemma gv_ae_ne_zero (n : ℕ) : ∀ᵐ a ∂(gaussianVectors n), ∀ i, a i 0 ≠ 0 := by
  rw [ae_all_iff]
  intro i
  have h1 : ∀ᵐ v ∂(Measure.pi (fun _ : Fin 2 => complexGaussian)), v 0 ≠ 0 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => complexGaussian) 0).ae cg_ae_ne_zero
  exact (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => Measure.pi (fun _ : Fin 2 => complexGaussian)) i).ae h1

/-- factorisation of the Mehta-type integral into radial and angular parts -/
theorem L7 (n : ℕ) (t : Pair n → ℝ) :
    ∫⁻ a, ENNReal.ofReal (∏ p : Pair n, ‖determinant a p‖ ^ (2 * t p)) ∂(gaussianVectors n)
      = (∏ i : Fin n, ∫⁻ r, ENNReal.ofReal (r ^ sdeg t i) ∂tauM) *
          ∫⁻ ζ, ENNReal.ofReal (angF t ζ) ∂(Measure.pi fun _ : Fin n => sph) := by
  let Φ : (Fin n → ℂ) × (Fin n → ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (angF t q.1) * ∏ i : Fin n, ENNReal.ofReal (q.2 i ^ sdeg t i)
  have hΦ : Measurable Φ := by
    refine ((measurable_angF t).comp measurable_fst).ennreal_ofReal.mul ?_
    refine Finset.measurable_prod _ fun i _ => ?_
    fun_prop
  have hpt : ∀ᵐ a ∂(gaussianVectors n),
      ENNReal.ofReal (∏ p : Pair n, ‖determinant a p‖ ^ (2 * t p))
        = Φ (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℝ (Fin n) (fun i => Theta (a i))) := by
    filter_upwards [gv_ae_ne_zero n] with a ha
    have hr : ∀ i, 0 < (Theta (a i)).2 := by
      intro i
      have : 0 < ‖a i 0‖ := norm_pos_iff.mpr (ha i)
      simp only [Theta]
      positivity
    have h1 : ∀ p : Pair n, ‖determinant a p‖ ^ (2 * t p)
        = ((Theta (a p.val.1)).2 ^ t p * (Theta (a p.val.2)).2 ^ t p) *
          chord (Theta (a p.val.1)).1 (Theta (a p.val.2)).1 ^ t p := by
      intro p
      rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two, det_factor a ha p,
        Real.mul_rpow (mul_nonneg (hr _).le (hr _).le) (chord_nonneg _ _),
        Real.mul_rpow (hr _).le (hr _).le]
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, prod_pair_regroup (fun i => (Theta (a i)).2) hr t,
      ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hr i).le _),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (hr i).le _), mul_comm]
    rfl
  rw [lintegral_congr_ae hpt]
  have hm1 : Measurable (fun (a : Vectors n) (i : Fin n) => Theta (a i)) :=
    measurable_pi_lambda _ fun i => measurable_Theta.comp (measurable_pi_apply i)
  have e1 : ∫⁻ a, Φ (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℝ (Fin n)
        (fun i => Theta (a i))) ∂(gaussianVectors n)
      = ∫⁻ y, Φ (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℝ (Fin n) y)
          ∂(Measure.pi (fun _ : Fin n => sph.prod tauM)) := by
    rw [← map_Theta_pi n]
    exact (lintegral_map (show Measurable (fun y => Φ
      (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℝ (Fin n) y)) from
        hΦ.comp (MeasurableEquiv.measurable _)) hm1).symm
  rw [e1, (measurePreserving_arrowProdEquivProdArrow ℂ ℝ (Fin n) (fun _ => sph)
    (fun _ => tauM)).lintegral_comp hΦ]
  have hgm : Measurable (fun r : Fin n → ℝ => ∏ i, ENNReal.ofReal (r i ^ sdeg t i)) :=
    Finset.measurable_prod _ fun i _ => by fun_prop
  have e2 : ∫⁻ b, Φ b ∂((Measure.pi fun _ : Fin n => sph).prod (Measure.pi fun _ : Fin n => tauM))
      = (∫⁻ ζ, ENNReal.ofReal (angF t ζ) ∂(Measure.pi fun _ : Fin n => sph)) *
        ∫⁻ r : Fin n → ℝ, ∏ i, ENNReal.ofReal (r i ^ sdeg t i)
          ∂(Measure.pi fun _ : Fin n => tauM) :=
    lintegral_prod_mul (f := fun ζ => ENNReal.ofReal (angF t ζ))
      (g := fun r : Fin n → ℝ => ∏ i, ENNReal.ofReal (r i ^ sdeg t i))
      (measurable_angF t).ennreal_ofReal.aemeasurable hgm.aemeasurable
  rw [e2, lintegral_pi_prod tauM (fun i r => ENNReal.ofReal (r ^ sdeg t i))
    (fun i => by fun_prop), mul_comm]


lemma charFun_cg (t : ℂ) : charFun complexGaussian t = Complex.exp (-((‖t‖ ^ 2 / 4 : ℝ) : ℂ)) := by
  rw [charFun_apply]
  unfold complexGaussian
  rw [integral_map measurable_mk.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have h1 : ∀ p : ℝ × ℝ, Complex.exp (((inner ℝ (Complex.mk p.1 p.2) t : ℝ) : ℂ) * Complex.I)
      = Complex.exp ((t.re : ℂ) * (p.1 : ℂ) * Complex.I) *
        Complex.exp ((t.im : ℂ) * (p.2 : ℂ) * Complex.I) := by
    intro p
    rw [← Complex.exp_add]
    congr 1
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    push_cast
    ring
  simp_rw [h1]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((t.re : ℂ) * (x : ℂ) * Complex.I))
    (fun y : ℝ => Complex.exp ((t.im : ℂ) * (y : ℂ) * Complex.I))]
  rw [← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1
  have h2 : ‖t‖ ^ 2 = t.re ^ 2 + t.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [h2]
  push_cast
  ring

/-- the law of a determinant against a fixed vector -/
lemma K2 (a0 a1 : ℂ) :
    (Measure.pi (fun _ : Fin 2 => complexGaussian)).map (fun b => a0 * b 1 - a1 * b 0)
      = complexGaussian.map (fun z => Real.sqrt (‖a0‖ ^ 2 + ‖a1‖ ^ 2) • z) := by
  have hL : Measurable (fun b : Fin 2 → ℂ => a0 * b 1 - a1 * b 0) := by fun_prop
  have hS : Measurable (fun z : ℂ => Real.sqrt (‖a0‖ ^ 2 + ‖a1‖ ^ 2) • z) := by fun_prop
  have i1 : IsProbabilityMeasure ((Measure.pi (fun _ : Fin 2 => complexGaussian)).map
      (fun b => a0 * b 1 - a1 * b 0)) := Measure.isProbabilityMeasure_map hL.aemeasurable
  have i2 : IsProbabilityMeasure (complexGaussian.map
      (fun z => Real.sqrt (‖a0‖ ^ 2 + ‖a1‖ ^ 2) • z)) :=
    Measure.isProbabilityMeasure_map hS.aemeasurable
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_smul, charFun_cg, charFun_apply,
    integral_map hL.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  let c : Fin 2 → ℂ := fun i => if i = 0 then -(starRingEnd ℂ a1) * t else starRingEnd ℂ a0 * t
  have h1 : ∀ b : Fin 2 → ℂ, Complex.exp (((inner ℝ (a0 * b 1 - a1 * b 0) t : ℝ) : ℂ) * Complex.I)
      = ∏ i : Fin 2, Complex.exp (((inner ℝ (b i) (c i) : ℝ) : ℂ) * Complex.I) := by
    intro b
    rw [Fin.prod_univ_two, ← Complex.exp_add]
    congr 1
    rw [← add_mul, ← Complex.ofReal_add]
    congr 2
    simp only [c, Complex.inner]
    simp only [if_true, one_ne_zero, if_false, map_sub, map_mul, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
      Complex.neg_im]
    ring
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod
    (fun i z => Complex.exp (((inner ℝ z (c i) : ℝ) : ℂ) * Complex.I)), Fin.prod_univ_two]
  rw [← charFun_apply, ← charFun_apply, charFun_cg, charFun_cg, ← Complex.exp_add]
  congr 1
  have hs : 0 ≤ ‖a0‖ ^ 2 + ‖a1‖ ^ 2 := by positivity
  have n0 : ‖c 0‖ ^ 2 = ‖a1‖ ^ 2 * ‖t‖ ^ 2 := by
    simp [c, mul_pow]
  have n1 : ‖c 1‖ ^ 2 = ‖a0‖ ^ 2 * ‖t‖ ^ 2 := by
    simp [c, mul_pow]
  have n2 : ‖Real.sqrt (‖a0‖ ^ 2 + ‖a1‖ ^ 2) • t‖ ^ 2 = (‖a0‖ ^ 2 + ‖a1‖ ^ 2) * ‖t‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs]
  rw [n0, n1, n2]
  push_cast
  ring

lemma nu_ae_ne_zero : ∀ᵐ v ∂(Measure.pi (fun _ : Fin 2 => complexGaussian)), v 0 ≠ 0 :=
  (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => complexGaussian) 0).ae cg_ae_ne_zero

/-- the spherical cap integral -/
lemma cap_integral (ζ0 : ℂ) (t : ℝ) (ht : -1 < t) :
    ∫⁻ ζ, ENNReal.ofReal (chord ζ0 ζ ^ t) ∂sph = ENNReal.ofReal (1 / (t + 1)) := by
  set u : ℝ := 1 + ‖ζ0‖ ^ 2 with hu
  have hupos : 0 < u := by positivity
  have hG1 : 0 < Real.Gamma (t + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (t + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hF : Measurable (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ (2 * t))) := by fun_prop
  have hS : Measurable (fun z : ℂ => Real.sqrt (‖(1 : ℂ)‖ ^ 2 + ‖ζ0‖ ^ 2) • z) := by fun_prop
  have hL : Measurable (fun b : Fin 2 → ℂ => (1 : ℂ) * b 1 - ζ0 * b 0) := by fun_prop
  -- first evaluation, through the law of the determinant
  have e1 : ∫⁻ b, ENNReal.ofReal (‖(1 : ℂ) * b 1 - ζ0 * b 0‖ ^ (2 * t))
      ∂(Measure.pi (fun _ : Fin 2 => complexGaussian))
      = ENNReal.ofReal (u ^ t) * ENNReal.ofReal (Real.Gamma (t + 1)) := by
    rw [← lintegral_map hF hL, K2 1 ζ0, lintegral_map hF hS]
    have h1 : ∀ z : ℂ, ENNReal.ofReal (‖Real.sqrt (‖(1 : ℂ)‖ ^ 2 + ‖ζ0‖ ^ 2) • z‖ ^ (2 * t))
        = ENNReal.ofReal (u ^ t) * ENNReal.ofReal (‖z‖ ^ (2 * t)) := by
      intro z
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h3 : ‖(1 : ℂ)‖ ^ 2 + ‖ζ0‖ ^ 2 = u := by rw [hu]; simp
      rw [h3, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg u),
        Real.mul_rpow (Real.sqrt_nonneg u) (norm_nonneg z)]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hupos.le]
      congr 1
      ring
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_cg_rpow t ht]
  -- second evaluation, through the independence of direction and radius
  have e2 : ∫⁻ b, ENNReal.ofReal (‖(1 : ℂ) * b 1 - ζ0 * b 0‖ ^ (2 * t))
      ∂(Measure.pi (fun _ : Fin 2 => complexGaussian))
      = ENNReal.ofReal (u ^ t) * ((∫⁻ ζ, ENNReal.ofReal (chord ζ0 ζ ^ t) ∂sph) *
          ENNReal.ofReal (Real.Gamma (t + 2))) := by
    have hφ : Measurable (fun ζ : ℂ => ENNReal.ofReal (chord ζ0 ζ ^ t)) := by
      unfold chord
      fun_prop
    have hf : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ t)) := by fun_prop
    rw [← tau_rpow t (by linarith), lintegral_tau _ hf, ← L5 _ hφ _ hf,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [nu_ae_ne_zero] with b hb
    have hx : 0 < ‖b 0‖ := norm_pos_iff.mpr hb
    have hr : 0 < ‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 := by positivity
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (chord_nonneg _ _) _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two,
      ← Real.mul_rpow (chord_nonneg _ _) hr.le,
      ← Real.mul_rpow hupos.le (mul_nonneg (chord_nonneg _ _) hr.le)]
    congr 1
    unfold chord
    have e3 : ζ0 - b 1 / b 0 = -((1 : ℂ) * b 1 - ζ0 * b 0) / b 0 := by
      field_simp
      ring
    rw [e3, norm_div, norm_neg, norm_div, ← hu]
    field_simp
  have e4 : (∫⁻ ζ, ENNReal.ofReal (chord ζ0 ζ ^ t) ∂sph) * ENNReal.ofReal (Real.Gamma (t + 2))
      = ENNReal.ofReal (Real.Gamma (t + 1)) := by
    have h5 := e1.symm.trans e2
    have hne : ENNReal.ofReal (u ^ t) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact Real.rpow_pos_of_pos hupos t
    exact ((ENNReal.mul_right_inj hne ENNReal.ofReal_ne_top).mp h5).symm
  have hne2 : ENNReal.ofReal (Real.Gamma (t + 2)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hG2
  have e5 : ∫⁻ ζ, ENNReal.ofReal (chord ζ0 ζ ^ t) ∂sph
      = ENNReal.ofReal (Real.Gamma (t + 1)) / ENNReal.ofReal (Real.Gamma (t + 2)) := by
    rw [ENNReal.eq_div_iff hne2 ENNReal.ofReal_ne_top, mul_comm]
    exact e4
  rw [e5, ← ENNReal.ofReal_div_of_pos hG2]
  congr 1
  have e6 : Real.Gamma (t + 2) = (t + 1) * Real.Gamma (t + 1) := by
    have := Real.Gamma_add_one (s := t + 1) (by linarith)
    rw [← this]
    congr 1
    ring
  rw [e6]
  field_simp


lemma prod_pair_eq {n : ℕ} (F : Fin n → Fin n → ℝ) :
    ∏ p : Pair n, F p.val.1 p.val.2 = ∏ i, ∏ j, if i < j then F i j else 1 := by
  calc ∏ p : Pair n, F p.val.1 p.val.2
      = ∏ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2), F x.1 x.2 :=
        (Finset.prod_subtype (p := fun x : Fin n × Fin n => x.1 < x.2)
          (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2)
          (fun x => by simp) (fun x => F x.1 x.2)).symm
    _ = ∏ x : Fin n × Fin n, if x.1 < x.2 then F x.1 x.2 else 1 := Finset.prod_filter _ _
    _ = ∏ i, ∏ j, if i < j then F i j else 1 := Fintype.prod_prod_type _

lemma sum_pair_eq {n : ℕ} (F : Fin n → Fin n → ℝ) :
    ∑ p : Pair n, F p.val.1 p.val.2 = ∑ i, ∑ j, if i < j then F i j else 0 := by
  calc ∑ p : Pair n, F p.val.1 p.val.2
      = ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2), F x.1 x.2 :=
        (Finset.sum_subtype (p := fun x : Fin n × Fin n => x.1 < x.2)
          (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2)
          (fun x => by simp) (fun x => F x.1 x.2)).symm
    _ = ∑ x : Fin n × Fin n, if x.1 < x.2 then F x.1 x.2 else 0 := Finset.sum_filter _ _
    _ = ∑ i, ∑ j, if i < j then F i j else 0 := Fintype.sum_prod_type _

lemma sdeg_const (n : ℕ) (γ : ℝ) (i : Fin n) :
    sdeg (fun _ : Pair n => γ) i = γ * ((n : ℝ) - 1) := by
  unfold sdeg
  rw [sum_pair_eq (fun a b => if a = i ∨ b = i then γ else 0)]
  have h2 : ∀ a b : Fin n, (if a < b then (if a = i ∨ b = i then γ else 0) else 0)
      = (if a = i then (if i < b then γ else 0) else 0)
        + (if b = i then (if a < i then γ else 0) else 0) := by
    intro a b
    by_cases ha : a = i
    · subst ha
      by_cases hb : b = a
      · subst hb
        simp
      · simp [hb]
    · by_cases hb : b = i
      · subst hb
        simp [ha]
      · simp [ha, hb]
  simp_rw [h2, Finset.sum_add_distrib]
  have h3 : ∑ a : Fin n, ∑ b : Fin n, (if a = i then (if i < b then γ else 0) else 0)
      = ((n - 1 - (i : ℕ) : ℕ) : ℝ) * γ := by
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ i) h)]
    simp only [if_true]
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_lt_eq_Ioi, Fin.card_Ioi,
      nsmul_eq_mul]
  have h4 : ∑ a : Fin n, ∑ b : Fin n, (if b = i then (if a < i then γ else 0) else 0)
      = ((i : ℕ) : ℝ) * γ := by
    have h5 : ∀ a : Fin n, ∑ b : Fin n, (if b = i then (if a < i then γ else 0) else 0)
        = if a < i then γ else 0 := by
      intro a
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    simp_rw [h5]
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_gt_eq_Iio, Fin.card_Iio,
      nsmul_eq_mul]
  rw [h3, h4]
  have h6 : (n - 1 - (i : ℕ)) + (i : ℕ) + 1 = n := by
    have := i.isLt
    omega
  have h7 := congrArg (Nat.cast : ℕ → ℝ) h6
  push_cast at h7
  have h8 : ((n - 1 - (i : ℕ) : ℕ) : ℝ) = (n : ℝ) - 1 - (i : ℕ) := by linarith
  rw [h8]
  ring

noncomputable def ang (n : ℕ) (γ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ζ, ENNReal.ofReal (angF (fun _ : Pair n => γ) ζ) ∂(Measure.pi fun _ : Fin n => sph)

noncomputable def rad (n : ℕ) (γ : ℝ) : ℝ≥0∞ :=
  ∫⁻ r, ENNReal.ofReal (r ^ (γ * ((n : ℝ) - 1))) ∂tauM

lemma mehta_eq (n : ℕ) (γ : ℝ) : mehta n γ = rad n γ ^ n * ang n γ := by
  unfold mehta
  rw [L7 n (fun _ => γ)]
  simp_rw [sdeg_const]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

lemma rad_eq (n : ℕ) (γ : ℝ) (h : -2 < γ * ((n : ℝ) - 1)) :
    rad n γ = ENNReal.ofReal (Real.Gamma (γ * ((n : ℝ) - 1) + 2)) :=
  tau_rpow _ h

lemma rad_ne_zero (n : ℕ) (γ : ℝ) : rad n γ ≠ 0 := by
  intro h
  unfold rad at h
  rw [lintegral_tau _ (by fun_prop), lintegral_eq_zero_iff (by fun_prop)] at h
  have hF : ∀ᵐ w ∂complexGaussian, False := by
    filter_upwards [h, cg_ae_ne_zero] with w h1 h2
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h2
    have h3 : 0 < ‖w‖ ^ 2 * (‖w‖ ^ 2) ^ (γ * ((n : ℝ) - 1)) := by positivity
    simp only [Pi.zero_apply] at h1
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_eq_zero] at h1
    linarith
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hF
  have h4 : complexGaussian Set.univ = 1 := measure_univ
  rw [hF] at h4
  simp at h4

lemma chord_comm (ζ ξ : ℂ) : chord ζ ξ = chord ξ ζ := by
  unfold chord
  rw [norm_sub_rev, mul_comm]

lemma chord_le_one (ζ ξ : ℂ) : chord ζ ξ ≤ 1 := by
  unfold chord
  rw [div_le_one (by positivity)]
  have h := norm_sub_le ζ ξ
  have h0 := norm_nonneg (ζ - ξ)
  have h3 : ‖ζ - ξ‖ ^ 2 ≤ (‖ζ‖ + ‖ξ‖) ^ 2 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (1 - ‖ζ‖ * ‖ξ‖)]

lemma ang_lt_top_nonneg (n : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) : ang n γ < ⊤ := by
  unfold ang
  have h1 : ∀ ζ : Fin n → ℂ, ENNReal.ofReal (angF (fun _ : Pair n => γ) ζ) ≤ 1 := by
    intro ζ
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold angF
    exact Finset.prod_le_one (fun p _ => Real.rpow_nonneg (chord_nonneg _ _) _)
      (fun p _ => Real.rpow_le_one (chord_nonneg _ _) (chord_le_one _ _) hγ)
  calc ∫⁻ ζ, ENNReal.ofReal (angF (fun _ : Pair n => γ) ζ) ∂(Measure.pi fun _ : Fin n => sph)
      ≤ ∫⁻ _ζ, 1 ∂(Measure.pi fun _ : Fin n => sph) := lintegral_mono h1
    _ = 1 := by simp
    _ < ⊤ := ENNReal.one_lt_top

lemma rpow_half_mul (x g : ℝ) (hx : 0 ≤ x) : x ^ (g / 2) * x ^ (g / 2) = x ^ g := by
  rw [← Real.mul_rpow hx hx, ← sq, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

lemma sq_double_prod {n : ℕ} (Y : Fin n → Fin n → ℝ) :
    (∏ i, ∏ j, Y i j) ^ 2 = ∏ i, ∏ j, (Y i j * Y j i) := by
  rw [sq]
  conv_lhs => rhs; rw [Finset.prod_comm]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]

lemma star_identity {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    (hsym : ∀ i j, c i j = c j i) (γ : ℝ) :
    ∏ p : Pair n, c p.val.1 p.val.2 ^ γ
      = ∏ i, (∏ j, if j = i then 1 else c i j ^ ((n : ℝ) * γ / 2)) ^ (1 / (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hR : ∀ i, (∏ j, if j = i then 1 else c i j ^ ((n : ℝ) * γ / 2)) ^ (1 / (n : ℝ))
      = ∏ j, if j = i then 1 else c i j ^ (γ / 2) := by
    intro i
    rw [← Real.finsetProd_rpow _ _ (fun j _ => by
      split_ifs
      · exact zero_le_one
      · exact Real.rpow_nonneg (hc i j) _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · simp
    · rw [← Real.rpow_mul (hc i j)]
      congr 1
      field_simp
  simp_rw [hR]
  rw [prod_pair_eq (fun i j => c i j ^ γ)]
  have hA : 0 ≤ ∏ i, ∏ j, if i < j then c i j ^ γ else 1 :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
      split_ifs
      · exact Real.rpow_nonneg (hc i j) _
      · exact zero_le_one
  have hB : 0 ≤ ∏ i, ∏ j, if j = i then 1 else c i j ^ (γ / 2) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
      split_ifs
      · exact zero_le_one
      · exact Real.rpow_nonneg (hc i j) _
  rw [← pow_left_inj₀ hA hB two_ne_zero, sq_double_prod, sq_double_prod]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · have h1 : ¬ j < i := not_lt.mpr h.le
    have h2 : j ≠ i := (ne_of_lt h).symm
    have h3 : i ≠ j := ne_of_lt h
    simp only [h, h1, h2, h3, if_true, if_false, mul_one]
    rw [hsym j i, rpow_half_mul _ _ (hc i j)]
  · subst h
    simp
  · have h1 : ¬ i < j := not_lt.mpr h.le
    have h2 : j ≠ i := ne_of_lt h
    have h3 : i ≠ j := (ne_of_lt h).symm
    simp only [h, h1, h2, h3, if_true, if_false, one_mul]
    rw [hsym i j, rpow_half_mul _ _ (hc j i)]

/-- the star function used in the Hölder estimate -/
noncomputable def starF {n : ℕ} (β : ℝ) (i : Fin n) (ζ : Fin n → ℂ) : ℝ :=
  ∏ j, if j = i then 1 else chord (ζ i) (ζ j) ^ β

lemma starF_nonneg {n : ℕ} (β : ℝ) (i : Fin n) (ζ : Fin n → ℂ) : 0 ≤ starF β i ζ :=
  Finset.prod_nonneg fun j _ => by
    split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg (chord_nonneg _ _) _

lemma measurable_starF {n : ℕ} (β : ℝ) (i : Fin n) : Measurable (starF β i) := by
  unfold starF
  refine Finset.measurable_prod _ fun j _ => ?_
  split_ifs
  · exact measurable_const
  · unfold chord
    fun_prop

lemma lintegral_starF (m : ℕ) (β : ℝ) (hβ : -1 < β) (i : Fin (m + 1)) :
    ∫⁻ ζ, ENNReal.ofReal (starF β i ζ) ∂(Measure.pi fun _ : Fin (m + 1) => sph)
      = ENNReal.ofReal (1 / (β + 1)) ^ m := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => sph) i
  let Ψ : ℂ × (Fin m → ℂ) → ℝ≥0∞ := fun q =>
    ∏ j : Fin m, ENNReal.ofReal (chord q.1 (q.2 j) ^ β)
  have hΨ : Measurable Ψ := by
    refine Finset.measurable_prod _ fun j _ => ?_
    unfold chord
    fun_prop
  have key : ∀ ζ : Fin (m + 1) → ℂ, ENNReal.ofReal (starF β i ζ)
      = Ψ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) i ζ) := by
    intro ζ
    unfold starF
    rw [Fin.prod_univ_succAbove _ i]
    simp only [if_true, one_mul, Fin.succAbove_ne, if_false]
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => Real.rpow_nonneg (chord_nonneg _ _) _)]
    rfl
  simp_rw [key]
  rw [hmp.lintegral_comp hΨ, lintegral_prod _ hΨ.aemeasurable]
  have h2 : ∀ z : ℂ, ∫⁻ η, Ψ (z, η) ∂(Measure.pi fun _ : Fin m => sph)
      = ENNReal.ofReal (1 / (β + 1)) ^ m := by
    intro z
    have h3 := lintegral_pi_prod sph (fun (_ : Fin m) (y : ℂ) => ENNReal.ofReal (chord z y ^ β))
      (fun _ => by unfold chord; fun_prop)
    simp only [cap_integral z β hβ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
    exact h3
  simp_rw [h2]
  simp

lemma ang_lt_top_neg (m : ℕ) (γ : ℝ) (h1 : -(2 : ℝ) / ((m + 1 : ℕ) : ℝ) < γ) :
    ang (m + 1) γ < ⊤ := by
  have hnpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set β : ℝ := ((m + 1 : ℕ) : ℝ) * γ / 2 with hβdef
  have hβ : -1 < β := by
    rw [div_lt_iff₀ hnpos] at h1
    rw [hβdef]
    linarith
  have hp0 : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
  have step1 : ∀ ζ : Fin (m + 1) → ℂ, ENNReal.ofReal (angF (fun _ : Pair (m + 1) => γ) ζ)
      = ∏ i : Fin (m + 1), ENNReal.ofReal (starF β i ζ) ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
    intro ζ
    have hs := star_identity (Nat.succ_pos m) (fun i j => chord (ζ i) (ζ j))
      (fun i j => chord_nonneg _ _) (fun i j => chord_comm _ _) γ
    have h2 : ∀ i : Fin (m + 1), ENNReal.ofReal (starF β i ζ) ^ (1 / ((m + 1 : ℕ) : ℝ))
        = ENNReal.ofReal (starF β i ζ ^ (1 / ((m + 1 : ℕ) : ℝ))) :=
      fun i => ENNReal.ofReal_rpow_of_nonneg (starF_nonneg β i ζ) hp0
    simp_rw [h2]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (starF_nonneg β i ζ) _)]
    congr 1
  unfold ang
  simp_rw [step1]
  have hol := ENNReal.lintegral_prod_norm_pow_le (μ := Measure.pi fun _ : Fin (m + 1) => sph)
    (Finset.univ : Finset (Fin (m + 1)))
    (f := fun i ζ => ENNReal.ofReal (starF β i ζ))
    (fun i _ => (measurable_starF β i).ennreal_ofReal.aemeasurable)
    (p := fun _ => 1 / ((m + 1 : ℕ) : ℝ))
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp)
    (fun i _ => hp0)
  refine lt_of_le_of_lt hol ?_
  refine ENNReal.prod_lt_top fun i _ => ?_
  refine ENNReal.rpow_lt_top_of_nonneg hp0 ?_
  rw [lintegral_starF m β hβ i]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

lemma finUnivPair2 (F : Fin 2 → Fin 2 → ℝ) : ∏ p : Pair 2, F p.val.1 p.val.2 = F 0 1 := by
  rw [prod_pair_eq, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp

theorem part5 (γ : ℝ) (hγ : -1 < γ) :
    mehta 2 γ = ENNReal.ofReal (Real.Gamma (γ + 2) * Real.Gamma (γ + 1)) := by
  have hG1 : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (γ + 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [mehta_eq, rad_eq 2 γ (by push_cast; linarith)]
  have ha : ang 2 γ = ENNReal.ofReal (1 / (γ + 1)) := by
    unfold ang
    have h1 : ∀ ζ : Fin 2 → ℂ, angF (fun _ : Pair 2 => γ) ζ = chord (ζ 0) (ζ 1) ^ γ := by
      intro ζ
      unfold angF
      exact finUnivPair2 (fun i j => chord (ζ i) (ζ j) ^ γ)
    simp_rw [h1]
    have hΨ : Measurable (fun q : ℂ × ℂ => ENNReal.ofReal (chord q.1 q.2 ^ γ)) := by
      unfold chord
      fun_prop
    have h2 := (measurePreserving_piFinTwo (fun _ : Fin 2 => sph)).lintegral_comp hΨ
    rw [lintegral_prod _ hΨ.aemeasurable] at h2
    simp only [cap_integral _ γ hγ] at h2
    simpa using h2
  have e8 : γ * (((2 : ℕ) : ℝ) - 1) + 2 = γ + 2 := by push_cast; ring
  rw [ha, e8, ← ENNReal.ofReal_pow hG2.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e6 : Real.Gamma (γ + 2) = (γ + 1) * Real.Gamma (γ + 1) := by
    have := Real.Gamma_add_one (s := γ + 1) (by linarith)
    rw [← this]
    congr 1
    ring
  rw [e6]
  field_simp


lemma shell_bound (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (hγ : γ ≤ -(2 : ℝ) / (n : ℝ)) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (d : ℝ) (hd : 0 < d) :
    ((n : ℝ) ^ (γ * ((n : ℝ) - 1))) ^ n * (d * (Real.pi * (1 / 4) ^ 2)) ^ (n - 1)
      ≤ ((s * (n : ℝ)) ^ (γ * ((n : ℝ) - 1))) ^ n * (d * (Real.pi * (s / 4) ^ 2)) ^ (n - 1) := by
  have hnpos : (0 : ℝ) < n := by positivity
  have hγn : γ * n ≤ -2 := by rwa [le_div_iff₀ hnpos] at hγ
  have h1 : (s * (n : ℝ)) ^ (γ * ((n : ℝ) - 1))
      = s ^ (γ * ((n : ℝ) - 1)) * (n : ℝ) ^ (γ * ((n : ℝ) - 1)) :=
    Real.mul_rpow hs0.le hnpos.le
  have h2 : d * (Real.pi * (s / 4) ^ 2) = (d * (Real.pi * (1 / 4) ^ 2)) * s ^ 2 := by ring
  have h3a : (s ^ (γ * ((n : ℝ) - 1))) ^ n = s ^ (γ * ((n : ℝ) - 1) * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
  have h3b : (s ^ 2) ^ (n - 1) = s ^ (2 * ((n : ℝ) - 1)) := by
    rw [← pow_mul, ← Real.rpow_natCast]
    congr 1
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  have h3 : (s ^ (γ * ((n : ℝ) - 1))) ^ n * (s ^ 2) ^ (n - 1)
      = s ^ (γ * ((n : ℝ) - 1) * n + 2 * ((n : ℝ) - 1)) := by
    rw [h3a, h3b, ← Real.rpow_add hs0]
  have h4 : 1 ≤ s ^ (γ * ((n : ℝ) - 1) * n + 2 * ((n : ℝ) - 1)) := by
    apply Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs0 hs1
    have h6 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h5 : γ * ((n : ℝ) - 1) * n + 2 * ((n : ℝ) - 1)
        = -(((n : ℝ) - 1) * (-(γ * n + 2))) := by ring
    rw [h5]
    exact neg_nonpos.mpr (mul_nonneg (by linarith) (by linarith))
  have hn1 : 0 < (n : ℝ) ^ (γ * ((n : ℝ) - 1)) := Real.rpow_pos_of_pos hnpos _
  have hA : 0 ≤ ((n : ℝ) ^ (γ * ((n : ℝ) - 1))) ^ n * (d * (Real.pi * (1 / 4) ^ 2)) ^ (n - 1) := by
    positivity
  calc ((n : ℝ) ^ (γ * ((n : ℝ) - 1))) ^ n * (d * (Real.pi * (1 / 4) ^ 2)) ^ (n - 1)
      = (((n : ℝ) ^ (γ * ((n : ℝ) - 1))) ^ n * (d * (Real.pi * (1 / 4) ^ 2)) ^ (n - 1)) * 1 := by
        ring
    _ ≤ (((n : ℝ) ^ (γ * ((n : ℝ) - 1))) ^ n * (d * (Real.pi * (1 / 4) ^ 2)) ^ (n - 1)) *
          s ^ (γ * ((n : ℝ) - 1) * n + 2 * ((n : ℝ) - 1)) := mul_le_mul_of_nonneg_left h4 hA
    _ = ((s * (n : ℝ)) ^ (γ * ((n : ℝ) - 1))) ^ n * (d * (Real.pi * (s / 4) ^ 2)) ^ (n - 1) := by
        rw [← h3, h1, h2]
        ring

lemma sph_ball_ge (z c : ℂ) (M s : ℝ) (hs0 : 0 < s) (_hM : 0 ≤ M) (hc : ‖c‖ + s / 4 ≤ ‖z‖ + M) :
    ENNReal.ofReal ((Real.pi * (1 + (‖z‖ + M) ^ 2) ^ 2)⁻¹ * (Real.pi * (s / 4) ^ 2))
      ≤ sph (Metric.ball c (s / 4)) := by
  have hpt : ∀ ξ ∈ Metric.ball c (s / 4),
      ENNReal.ofReal ((Real.pi * (1 + (‖z‖ + M) ^ 2) ^ 2)⁻¹) ≤ sphDens ξ := by
    intro ξ hξ
    rw [Metric.mem_ball, dist_eq_norm] at hξ
    have h1 : ‖ξ‖ ≤ ‖z‖ + M := by
      have h2 : ‖ξ‖ ≤ ‖ξ - c‖ + ‖c‖ := by
        have := norm_add_le (ξ - c) c
        simpa using this
      linarith
    unfold sphDens
    refine ENNReal.ofReal_le_ofReal ?_
    refine inv_anti₀ (by positivity) ?_
    have h3 : ‖ξ‖ ^ 2 ≤ (‖z‖ + M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 : (1 + ‖ξ‖ ^ 2) ^ 2 ≤ (1 + (‖z‖ + M) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact mul_le_mul_of_nonneg_left h4 Real.pi_pos.le
  rw [sph, withDensity_apply _ measurableSet_ball]
  calc ENNReal.ofReal ((Real.pi * (1 + (‖z‖ + M) ^ 2) ^ 2)⁻¹ * (Real.pi * (s / 4) ^ 2))
      = ENNReal.ofReal ((Real.pi * (1 + (‖z‖ + M) ^ 2) ^ 2)⁻¹) *
          (volume : Measure ℂ) (Metric.ball c (s / 4)) := by
        rw [Complex.volume_ball, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow (by positivity)]
        congr 1
        rw [mul_comm]
        congr 1
        rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    _ = ∫⁻ _ξ in Metric.ball c (s / 4), ENNReal.ofReal ((Real.pi * (1 + (‖z‖ + M) ^ 2) ^ 2)⁻¹) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ξ in Metric.ball c (s / 4), sphDens ξ :=
        setLIntegral_mono' measurableSet_ball hpt

lemma inner_eq_top (m : ℕ) (hm : 1 ≤ m) (γ : ℝ) (hγ : γ ≤ -(2 : ℝ) / ((m + 1 : ℕ) : ℝ))
    (z : ℂ) :
    ∫⁻ η, ENNReal.ofReal (angF (fun _ : Pair (m + 1) => γ) (Fin.cons z η : Fin (m + 1) → ℂ))
      ∂(Measure.pi fun _ : Fin m => sph) = ⊤ := by
  have hnpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hγ0 : γ < 0 := by
    have : -(2 : ℝ) / ((m + 1 : ℕ) : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hnpos
    linarith
  set d : ℝ := (Real.pi * (1 + (‖z‖ + ((m : ℝ) + 2)) ^ 2) ^ 2)⁻¹ with hd
  have hdpos : 0 < d := by positivity
  set c0 : ℝ := (((m + 1 : ℕ) : ℝ) ^ (γ * (((m + 1 : ℕ) : ℝ) - 1))) ^ (m + 1) *
    (d * (Real.pi * (1 / 4) ^ 2)) ^ (m + 1 - 1) with hc0
  have hc0pos : 0 < c0 := by
    have : 0 < ((m + 1 : ℕ) : ℝ) ^ (γ * (((m + 1 : ℕ) : ℝ) - 1)) := Real.rpow_pos_of_pos hnpos _
    positivity
  let s : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k
  have hs0 : ∀ k, 0 < s k := fun k => by positivity
  have hs1 : ∀ k, s k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  let cen : ℕ → Fin m → ℂ := fun k j => z + ((s k * (((j : ℕ) : ℝ) + 1) : ℝ) : ℂ)
  let R : ℕ → Set (Fin m → ℂ) := fun k =>
    Set.pi Set.univ (fun j => Metric.ball (cen k j) (s k / 4))
  have hRm : ∀ k, MeasurableSet (R k) := fun k =>
    MeasurableSet.univ_pi (fun j => measurableSet_ball)
  have aux : ∀ k l : ℕ, k < l → Disjoint (R k) (R l) := by
    intro k l hkl
    rw [Set.disjoint_left]
    intro η hk hl
    let j0 : Fin m := ⟨0, hm⟩
    have h1 := hk j0 (Set.mem_univ _)
    have h2 := hl j0 (Set.mem_univ _)
    rw [Metric.mem_ball] at h1 h2
    have h3 : dist (cen k j0) (cen l j0) < s k / 4 + s l / 4 := by
      calc dist (cen k j0) (cen l j0) ≤ dist (cen k j0) (η j0) + dist (η j0) (cen l j0) :=
            dist_triangle _ _ _
        _ < s k / 4 + s l / 4 := by
            rw [dist_comm (cen k j0) (η j0)]
            exact add_lt_add h1 h2
    have h4 : s l ≤ s k / 2 := by
      have : (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hkl)
      simp only [s]
      rw [pow_succ] at this
      linarith
    have h5 : dist (cen k j0) (cen l j0) = s k - s l := by
      simp only [cen, j0]
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have : s k * (((0 : ℕ) : ℝ) + 1) - s l * (((0 : ℕ) : ℝ) + 1) = s k - s l := by
        push_cast
        ring
      rw [this, abs_of_nonneg]
      have := hs0 k
      linarith
    have := hs0 k
    linarith
  have hRd : Pairwise (Function.onFun Disjoint R) := by
    intro k l hkl
    rcases lt_or_gt_of_ne hkl with h | h
    · exact aux k l h
    · exact (aux l k h).symm
  have hshell : ∀ k, ENNReal.ofReal c0 ≤ ∫⁻ η in R k,
      ENNReal.ofReal (angF (fun _ : Pair (m + 1) => γ) (Fin.cons z η : Fin (m + 1) → ℂ))
        ∂(Measure.pi fun _ : Fin m => sph) := by
    intro k
    have hsn : 0 < s k * ((m + 1 : ℕ) : ℝ) := mul_pos (hs0 k) hnpos
    have hpt : ∀ η ∈ R k,
        ENNReal.ofReal (((s k * ((m + 1 : ℕ) : ℝ)) ^ (γ * (((m + 1 : ℕ) : ℝ) - 1))) ^ (m + 1))
          ≤ ENNReal.ofReal (angF (fun _ : Pair (m + 1) => γ)
              (Fin.cons z η : Fin (m + 1) → ℂ)) := by
      intro η hη
      refine ENNReal.ofReal_le_ofReal ?_
      set w : Fin (m + 1) → ℂ := Fin.cons z η with hwdef
      have hw : ∀ i : Fin (m + 1),
          ‖w i - (z + ((s k * ((i : ℕ) : ℝ) : ℝ) : ℂ))‖ < s k / 4 := by
        intro i
        refine Fin.cases ?_ ?_ i
        · have := hs0 k
          simp [hwdef]
          linarith
        · intro j
          have h1 := hη j (Set.mem_univ j)
          rw [Metric.mem_ball, dist_eq_norm] at h1
          simpa [hwdef, cen, Fin.val_succ] using h1
      have hdist : ∀ i j : Fin (m + 1), i < j →
          0 < ‖w i - w j‖ ∧ ‖w i - w j‖ ≤ s k * ((m + 1 : ℕ) : ℝ) := by
        intro i j hij
        have hi := hw i
        have hj := hw j
        have hij' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by
          exact_mod_cast (Fin.lt_def.mp hij)
        have hjn : ((j : ℕ) : ℝ) ≤ (m : ℝ) := by
          have := j.isLt
          exact_mod_cast Nat.lt_succ_iff.mp this
        have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        set ci : ℂ := z + ((s k * ((i : ℕ) : ℝ) : ℝ) : ℂ) with hci
        set cj : ℂ := z + ((s k * ((j : ℕ) : ℝ) : ℝ) : ℂ) with hcj
        have hc : ‖ci - cj‖ = s k * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) := by
          rw [hci, hcj, add_sub_add_left_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (hs0 k), abs_sub_comm,
            abs_of_nonneg (by linarith)]
        have hsk := hs0 k
        have hprod : s k * 1 ≤ s k * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hsk.le
        have hprod2 : s k * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ≤ s k * (m : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) hsk.le
        constructor
        · have h2 : ‖ci - cj‖ ≤ ‖w i - w j‖ + ‖w i - ci‖ + ‖w j - cj‖ := by
            have e2 : ci - cj = (w i - w j) - (w i - ci) + (w j - cj) := by ring
            rw [e2]
            exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
          linarith
        · have h2 : ‖w i - w j‖ ≤ ‖w i - ci‖ + ‖w j - cj‖ + ‖ci - cj‖ := by
            have e : w i - w j = (w i - ci) - (w j - cj) + (ci - cj) := by ring
            rw [e]
            exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
          push_cast
          linarith
      have hch : ∀ p : Pair (m + 1),
          (s k * ((m + 1 : ℕ) : ℝ)) ^ γ * (s k * ((m + 1 : ℕ) : ℝ)) ^ γ
            ≤ chord (w p.val.1) (w p.val.2) ^ γ := by
        intro p
        obtain ⟨h1, h2⟩ := hdist p.val.1 p.val.2 p.property
        rw [← Real.mul_rpow hsn.le hsn.le]
        have hpos : 0 < chord (w p.val.1) (w p.val.2) := by
          unfold chord
          exact div_pos (pow_pos h1 2) (by positivity)
        refine Real.rpow_le_rpow_of_nonpos hpos ?_ hγ0.le
        have h3 : chord (w p.val.1) (w p.val.2) ≤ ‖w p.val.1 - w p.val.2‖ ^ 2 := by
          unfold chord
          refine div_le_self (sq_nonneg _) ?_
          have ha : 0 ≤ ‖w p.val.1‖ ^ 2 := sq_nonneg _
          have hb : 0 ≤ ‖w p.val.2‖ ^ 2 := sq_nonneg _
          nlinarith [mul_nonneg ha hb]
        have h4 : ‖w p.val.1 - w p.val.2‖ ^ 2 ≤ (s k * ((m + 1 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ h1.le h2 2
        calc chord (w p.val.1) (w p.val.2) ≤ ‖w p.val.1 - w p.val.2‖ ^ 2 := h3
          _ ≤ (s k * ((m + 1 : ℕ) : ℝ)) ^ 2 := h4
          _ = s k * ((m + 1 : ℕ) : ℝ) * (s k * ((m + 1 : ℕ) : ℝ)) := sq _
      have hreg := prod_pair_regroup (n := m + 1) (fun _ => s k * ((m + 1 : ℕ) : ℝ))
        (fun _ => hsn) (fun _ => γ)
      have hreg3 : ∏ i : Fin (m + 1),
          (s k * ((m + 1 : ℕ) : ℝ)) ^ sdeg (fun _ : Pair (m + 1) => γ) i
          = ((s k * ((m + 1 : ℕ) : ℝ)) ^ (γ * (((m + 1 : ℕ) : ℝ) - 1))) ^ (m + 1) := by
        simp only [sdeg_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← hreg3, ← hreg]
      unfold angF
      exact Finset.prod_le_prod (fun p _ => by positivity) (fun p _ => hch p)
    have hball : ∀ j : Fin m, ENNReal.ofReal (d * (Real.pi * (s k / 4) ^ 2))
        ≤ sph (Metric.ball (cen k j) (s k / 4)) := by
      intro j
      refine sph_ball_ge z (cen k j) ((m : ℝ) + 2) (s k) (hs0 k) (by positivity) ?_
      have hj : ((j : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
        have := j.isLt
        exact_mod_cast this
      have h1 : ‖cen k j‖ ≤ ‖z‖ + s k * (((j : ℕ) : ℝ) + 1) := by
        simp only [cen]
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := hs0 k; positivity)]
      have h2 : s k * (((j : ℕ) : ℝ) + 1) ≤ 1 * (m : ℝ) :=
        mul_le_mul (hs1 k) hj (by positivity) (by norm_num)
      have := hs1 k
      linarith
    have hmeas : (ENNReal.ofReal (d * (Real.pi * (s k / 4) ^ 2))) ^ m
        ≤ (Measure.pi fun _ : Fin m => sph) (R k) := by
      simp only [R]
      rw [Measure.pi_pi]
      calc (ENNReal.ofReal (d * (Real.pi * (s k / 4) ^ 2))) ^ m
          = ∏ _j : Fin m, ENNReal.ofReal (d * (Real.pi * (s k / 4) ^ 2)) := by simp
        _ ≤ ∏ j : Fin m, sph (Metric.ball (cen k j) (s k / 4)) :=
            Finset.prod_le_prod' (fun j _ => hball j)
    have hsb := shell_bound (m + 1) (by omega) γ hγ (s k) (hs0 k) (hs1 k) d hdpos
    calc ENNReal.ofReal c0
        ≤ ENNReal.ofReal (((s k * ((m + 1 : ℕ) : ℝ)) ^ (γ * (((m + 1 : ℕ) : ℝ) - 1))) ^ (m + 1) *
            (d * (Real.pi * (s k / 4) ^ 2)) ^ (m + 1 - 1)) := ENNReal.ofReal_le_ofReal hsb
      _ = ENNReal.ofReal (((s k * ((m + 1 : ℕ) : ℝ)) ^ (γ * (((m + 1 : ℕ) : ℝ) - 1))) ^ (m + 1)) *
            (ENNReal.ofReal (d * (Real.pi * (s k / 4) ^ 2))) ^ m := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ d * (Real.pi * (s k / 4) ^ 2)),
            Nat.add_sub_cancel]
      _ ≤ ENNReal.ofReal (((s k * ((m + 1 : ℕ) : ℝ)) ^ (γ * (((m + 1 : ℕ) : ℝ) - 1))) ^ (m + 1)) *
            (Measure.pi fun _ : Fin m => sph) (R k) := by
          gcongr
      _ = ∫⁻ _η in R k, ENNReal.ofReal
            (((s k * ((m + 1 : ℕ) : ℝ)) ^ (γ * (((m + 1 : ℕ) : ℝ) - 1))) ^ (m + 1))
              ∂(Measure.pi fun _ : Fin m => sph) := (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono' (hRm k) hpt
  apply top_unique
  calc (⊤ : ℝ≥0∞) = ∑' _k : ℕ, ENNReal.ofReal c0 :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (by
          rw [Ne, ENNReal.ofReal_eq_zero, not_le]
          exact hc0pos)).symm
    _ ≤ ∑' k : ℕ, ∫⁻ η in R k,
          ENNReal.ofReal (angF (fun _ : Pair (m + 1) => γ) (Fin.cons z η : Fin (m + 1) → ℂ))
            ∂(Measure.pi fun _ : Fin m => sph) := ENNReal.tsum_le_tsum hshell
    _ = ∫⁻ η in ⋃ k, R k,
          ENNReal.ofReal (angF (fun _ : Pair (m + 1) => γ) (Fin.cons z η : Fin (m + 1) → ℂ))
            ∂(Measure.pi fun _ : Fin m => sph) := (lintegral_iUnion hRm hRd _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem ang_eq_top (m : ℕ) (hm : 1 ≤ m) (γ : ℝ) (hγ : γ ≤ -(2 : ℝ) / ((m + 1 : ℕ) : ℝ)) :
    ang (m + 1) γ = ⊤ := by
  unfold ang
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => sph) 0
  have hG : Measurable (fun ζ : Fin (m + 1) → ℂ =>
      ENNReal.ofReal (angF (fun _ : Pair (m + 1) => γ) ζ)) := (measurable_angF _).ennreal_ofReal
  rw [← (MeasurePreserving.symm _ hmp).lintegral_comp hG,
    lintegral_prod (fun a : ℂ × (Fin m → ℂ) => ENNReal.ofReal (angF (fun _ : Pair (m + 1) => γ)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0).symm a)))
      (hG.comp (MeasurableEquiv.measurable _)).aemeasurable]
  have hcons : ∀ (z : ℂ) (η : Fin m → ℂ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0).symm (z, η)
        = (Fin.cons z η : Fin (m + 1) → ℂ) := fun z η => Fin.insertNth_zero' z η
  simp_rw [hcons, inner_eq_top m hm γ hγ]
  simp


lemma cg_mono_integrable (a b : ℕ) :
    Integrable (fun z : ℂ => z ^ a * (starRingEnd ℂ z) ^ b) complexGaussian := by
  refine ⟨Continuous.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have h : ∀ z : ℂ, ENNReal.ofReal ‖z ^ a * (starRingEnd ℂ z) ^ b‖
      = ENNReal.ofReal (‖z‖ ^ (2 * (((a + b : ℕ) : ℝ) / 2))) := by
    intro z
    congr 1
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add, ← Real.rpow_natCast]
    congr 1
    ring
  simp_rw [h]
  have h0 : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) / 2 := by positivity
  rw [lintegral_cg_rpow _ (by linarith)]
  exact ENNReal.ofReal_lt_top

lemma cg_mono_integral (a b : ℕ) :
    ∫ z, z ^ a * (starRingEnd ℂ z) ^ b ∂complexGaussian
      = if a = b then ((a.factorial : ℕ) : ℂ) else 0 := by
  split_ifs with hab
  · subst hab
    have h1 : ∀ z : ℂ, z ^ a * (starRingEnd ℂ z) ^ a = ((‖z‖ ^ (2 * (a : ℝ)) : ℝ) : ℂ) := by
      intro z
      rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow,
        ← pow_mul, ← Real.rpow_natCast]
      congr 2
      push_cast
      ring
    simp_rw [h1]
    rw [integral_complex_ofReal]
    congr 1
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => by positivity)
      (Measurable.aestronglyMeasurable (by fun_prop)), lintegral_cg_rpow (a : ℝ) (by linarith),
      ENNReal.toReal_ofReal (Real.Gamma_pos_of_pos (by linarith)).le, Real.Gamma_nat_eq_factorial]
  · set I0 := ∫ z, z ^ a * (starRingEnd ℂ z) ^ b ∂complexGaussian with hI
    let θ : ℝ := Real.pi / ((a : ℝ) - b)
    let c : ℂ := Complex.exp (θ * Complex.I)
    have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hcc : c ^ a * (starRingEnd ℂ c) ^ b = -1 := by
      have hne' : ((a : ℂ) - (b : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
      simp only [c]
      rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have h3 : (a : ℂ) * (θ * Complex.I) + (b : ℂ) * (starRingEnd ℂ) (θ * Complex.I)
          = Real.pi * Complex.I := by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, θ]
        push_cast
        field_simp
        ring
      rw [h3, Complex.exp_pi_mul_I]
    have h2 : I0 = c ^ a * (starRingEnd ℂ c) ^ b * I0 := by
      have hm : Measurable (fun z : ℂ => c * z) := by fun_prop
      conv_lhs => rw [hI, ← cg_map_rot c hc]
      rw [integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
        ← integral_const_mul]
      congr 1
      ext z
      rw [map_mul, mul_pow, mul_pow]
      ring
    rw [hcc] at h2
    have h4 : 2 * I0 = 0 := by linear_combination h2
    simpa using h4

noncomputable def monoC {n : ℕ} (α : (Fin n × Fin 2) →₀ ℕ) (a : Vectors n) : ℂ :=
  ∏ x : Fin n × Fin 2, (a x.1 x.2) ^ (α x)

lemma mono_pair (n : ℕ) (α β : (Fin n × Fin 2) →₀ ℕ) :
    Integrable (fun a : Vectors n => monoC α a * (starRingEnd ℂ) (monoC β a))
        (gaussianVectors n) ∧
    ∫ a, monoC α a * (starRingEnd ℂ) (monoC β a) ∂(gaussianVectors n)
      = if α = β then ((∏ x, (α x).factorial : ℕ) : ℂ) else 0 := by
  have hform : (fun a : Vectors n => monoC α a * (starRingEnd ℂ) (monoC β a))
      = fun a : Vectors n => ∏ i : Fin n, ∏ c : Fin 2,
          ((a i c) ^ (α (i, c)) * (starRingEnd ℂ (a i c)) ^ (β (i, c))) := by
    funext a
    unfold monoC
    rw [map_prod, ← Finset.prod_mul_distrib, Fintype.prod_prod_type]
    simp only [map_pow]
  rw [hform]
  unfold gaussianVectors
  constructor
  · exact Integrable.fintype_prod (f := fun (i : Fin n) (v : Fin 2 → ℂ) =>
        ∏ c : Fin 2, ((v c) ^ (α (i, c)) * (starRingEnd ℂ (v c)) ^ (β (i, c))))
      (fun i => Integrable.fintype_prod (f := fun (c : Fin 2) (z : ℂ) =>
        z ^ (α (i, c)) * (starRingEnd ℂ z) ^ (β (i, c))) (fun c => cg_mono_integrable _ _))
  · rw [integral_fintype_prod_eq_prod (fun (i : Fin n) (v : Fin 2 → ℂ) =>
        ∏ c : Fin 2, ((v c) ^ (α (i, c)) * (starRingEnd ℂ (v c)) ^ (β (i, c))))]
    have h1 : ∀ i : Fin n, ∫ v : Fin 2 → ℂ, ∏ c : Fin 2,
        ((v c) ^ (α (i, c)) * (starRingEnd ℂ (v c)) ^ (β (i, c)))
          ∂(Measure.pi fun _ : Fin 2 => complexGaussian)
        = ∏ c : Fin 2, (if α (i, c) = β (i, c) then (((α (i, c)).factorial : ℕ) : ℂ) else 0) := by
      intro i
      rw [integral_fintype_prod_eq_prod (fun (c : Fin 2) (z : ℂ) =>
        z ^ (α (i, c)) * (starRingEnd ℂ z) ^ (β (i, c)))]
      simp_rw [cg_mono_integral]
    simp_rw [h1]
    have h2 : ∏ i : Fin n, ∏ c : Fin 2,
        (if α (i, c) = β (i, c) then (((α (i, c)).factorial : ℕ) : ℂ) else 0)
        = ∏ x : Fin n × Fin 2, (if α x = β x then (((α x).factorial : ℕ) : ℂ) else 0) :=
      (Fintype.prod_prod_type (f := fun x : Fin n × Fin 2 =>
        if α x = β x then (((α x).factorial : ℕ) : ℂ) else 0)).symm
    rw [h2]
    split_ifs with hαβ
    · subst hαβ
      simp [Nat.cast_prod]
    · obtain ⟨x, hx⟩ : ∃ x, α x ≠ β x := by
        by_contra h
        exact hαβ (Finsupp.ext fun x => by
          by_contra hx
          exact h ⟨x, hx⟩)
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])

/-- second moment of an integer combination of distinct monomials -/
lemma lincomb_moment {n : ℕ} {ι : Type*} (s : Finset ι) (m : ι → (Fin n × Fin 2) →₀ ℕ)
    (hm : Set.InjOn m s) (c : ι → ℤ) :
    Integrable (fun a : Vectors n => ‖∑ k ∈ s, ((c k : ℤ) : ℂ) * monoC (m k) a‖ ^ 2)
        (gaussianVectors n) ∧
    ∫ a, ‖∑ k ∈ s, ((c k : ℤ) : ℂ) * monoC (m k) a‖ ^ 2 ∂(gaussianVectors n)
      = ((∑ k ∈ s, (c k).natAbs ^ 2 * ∏ x, (m k x).factorial : ℕ) : ℝ) := by
  classical
  set ev : Vectors n → ℂ := fun a => ∑ k ∈ s, ((c k : ℤ) : ℂ) * monoC (m k) a with hev
  have hexp : (fun a : Vectors n => ev a * (starRingEnd ℂ) (ev a))
      = fun a : Vectors n => ∑ k ∈ s, ∑ l ∈ s, (((c k : ℤ) : ℂ) * ((c l : ℤ) : ℂ)) *
          (monoC (m k) a * (starRingEnd ℂ) (monoC (m l) a)) := by
    funext a
    simp only [hev]
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_intCast]
    ring
  have hterm : ∀ k l, Integrable (fun a : Vectors n => (((c k : ℤ) : ℂ) * ((c l : ℤ) : ℂ)) *
      (monoC (m k) a * (starRingEnd ℂ) (monoC (m l) a))) (gaussianVectors n) :=
    fun k l => (mono_pair n (m k) (m l)).1.const_mul _
  have hintC : Integrable (fun a : Vectors n => ev a * (starRingEnd ℂ) (ev a))
      (gaussianVectors n) := by
    rw [hexp]
    exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hterm k l
  have hvalC : ∫ a, ev a * (starRingEnd ℂ) (ev a) ∂(gaussianVectors n)
      = ((∑ k ∈ s, (c k).natAbs ^ 2 * ∏ x, (m k x).factorial : ℕ) : ℂ) := by
    rw [hexp, integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hterm k l)]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finsetSum _ (fun l _ => hterm k l)]
    simp_rw [integral_const_mul, (mono_pair n _ _).2]
    rw [Finset.sum_eq_single k]
    · simp only [if_true]
      have h : ((c k).natAbs : ℤ) ^ 2 = (c k) ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
      have h' : (((c k).natAbs : ℕ) : ℂ) ^ 2 = ((c k : ℤ) : ℂ) ^ 2 := by
        have h5 := congrArg (Int.cast : ℤ → ℂ) h
        simpa only [Int.cast_pow, Int.cast_natCast] using h5
      push_cast
      rw [h']
      ring
    · intro l hl hlk
      have hne : m k ≠ m l := fun h => hlk (hm hl hk h.symm)
      simp [hne]
    · intro h
      exact absurd hk h
  have hre : (fun a : Vectors n => ‖ev a‖ ^ 2)
      = fun a : Vectors n => (ev a * (starRingEnd ℂ) (ev a)).re := by
    funext a
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  constructor
  · rw [hre]
    exact hintC.re
  · rw [hre]
    have h3 : ∫ a, (ev a * (starRingEnd ℂ) (ev a)).re ∂(gaussianVectors n)
        = (∫ a, ev a * (starRingEnd ℂ) (ev a) ∂(gaussianVectors n)).re := integral_re hintC
    rw [h3, hvalC]
    exact Complex.natCast_re _

lemma evalC_detProd {n : ℕ} (e : Pair n → ℕ) (a : Vectors n) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun x : Fin n × Fin 2 => a x.1 x.2)
      (determinantProduct e) = ∏ p : Pair n, determinant a p ^ e p := by
  unfold determinantProduct determinant
  simp [MvPolynomial.eval₂_prod]

/-- Gaussian moments of products of determinants -/
theorem Mgen (n : ℕ) (e : Pair n → ℕ) :
    ∫⁻ a, ENNReal.ofReal (∏ p : Pair n, ‖determinant a p‖ ^ (2 * (e p : ℝ)))
      ∂(gaussianVectors n) = (gaussianMoment e : ℝ≥0∞) := by
  have hpt : ∀ a : Vectors n, ∏ p : Pair n, ‖determinant a p‖ ^ (2 * (e p : ℝ))
      = ‖∑ α ∈ (determinantProduct e).support,
          (((determinantProduct e).coeff α : ℤ) : ℂ) * monoC α a‖ ^ 2 := by
    intro a
    have h1 : ∑ α ∈ (determinantProduct e).support,
        (((determinantProduct e).coeff α : ℤ) : ℂ) * monoC α a
        = ∏ p : Pair n, determinant a p ^ e p := by
      rw [← evalC_detProd, MvPolynomial.eval₂_eq']
      rfl
    rw [h1, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [norm_pow, ← pow_mul, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  simp_rw [hpt]
  obtain ⟨hint, hval⟩ := lincomb_moment (n := n) (determinantProduct e).support (fun α => α)
    (fun x _ y _ h => h) (fun α => (determinantProduct e).coeff α)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun a => by positivity),
    hval, ENNReal.ofReal_natCast]
  rfl

theorem part3 (n k : ℕ) : mehta n (k : ℝ) = (gaussianMoment (fun _ : Pair n => k) : ℝ≥0∞) :=
  Mgen n (fun _ => k)


noncomputable def vmExp {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n × Fin 2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (fun x => if x.2 = 0 then ((σ.symm x.1).rev : ℕ) else ((σ.symm x.1 : Fin n) : ℕ))

lemma vmExp_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin 2) :
    vmExp σ x = if x.2 = 0 then ((σ.symm x.1).rev : ℕ) else ((σ.symm x.1 : Fin n) : ℕ) := rfl

lemma vmExp_injective {n : ℕ} : Function.Injective (vmExp (n := n)) := by
  intro σ τ h
  have h2 : ∀ k : Fin n, σ.symm k = τ.symm k := by
    intro k
    have h3 := DFunLike.congr_fun h (k, (1 : Fin 2))
    rw [vmExp_apply, vmExp_apply] at h3
    simp only [Fin.isValue, one_ne_zero, if_false] at h3
    exact Fin.ext h3
  have h4 : σ.symm = τ.symm := Equiv.ext h2
  have h5 := congrArg Equiv.symm h4
  simpa using h5

lemma prod_pair_Ioi {n : ℕ} {M : Type*} [CommMonoid M] (F : Fin n → Fin n → M) :
    ∏ p : Pair n, F p.val.1 p.val.2 = ∏ i, ∏ j ∈ Finset.Ioi i, F i j := by
  calc ∏ p : Pair n, F p.val.1 p.val.2
      = ∏ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2), F x.1 x.2 :=
        (Finset.prod_subtype (p := fun x : Fin n × Fin n => x.1 < x.2)
          (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2)
          (fun x => by simp) (fun x => F x.1 x.2)).symm
    _ = ∏ x : Fin n × Fin n, if x.1 < x.2 then F x.1 x.2 else 1 := Finset.prod_filter _ _
    _ = ∏ i, ∏ j, if i < j then F i j else 1 :=
        Fintype.prod_prod_type (f := fun x : Fin n × Fin n => if x.1 < x.2 then F x.1 x.2 else 1)
    _ = ∏ i, ∏ j ∈ Finset.Ioi i, F i j := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_filter, Finset.filter_lt_eq_Ioi]

lemma monoC_vmExp {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Vectors n) :
    monoC (vmExp σ) a = ∏ i : Fin n, (a (σ i) 1) ^ (i : ℕ) * (a (σ i) 0) ^ (i.rev : ℕ) := by
  unfold monoC
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two]
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [vmExp_apply, vmExp_apply]
  simp only [Fin.isValue, if_true, one_ne_zero, if_false, Equiv.symm_apply_apply]
  ring

lemma detSum {n : ℕ} (a : Vectors n) :
    ∏ p : Pair n, determinant a p
      = ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * monoC (vmExp σ) a := by
  have h1 : ∏ p : Pair n, determinant a p
      = (Matrix.projVandermonde (fun i => a i 1) (fun i => a i 0)).det := by
    rw [Matrix.det_projVandermonde,
      ← prod_pair_Ioi (fun i j => a j 1 * a i 0 - a i 1 * a j 0)]
    refine Finset.prod_congr rfl fun p _ => ?_
    unfold determinant
    ring
  rw [h1, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [monoC_vmExp]
  rfl

theorem part4 (n : ℕ) :
    mehta n 1 = ((n.factorial * (∏ j ∈ Finset.range n, j.factorial) ^ 2 : ℕ) : ℝ≥0∞) := by
  unfold mehta
  have hpt : ∀ a : Vectors n, ∏ p : Pair n, ‖determinant a p‖ ^ (2 * (1 : ℝ))
      = ‖∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * monoC (vmExp σ) a‖ ^ 2 := by
    intro a
    rw [← detSum a, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [mul_one, Real.rpow_two]
  simp_rw [hpt]
  obtain ⟨hint, hval⟩ := lincomb_moment (n := n) (Finset.univ : Finset (Equiv.Perm (Fin n)))
    vmExp vmExp_injective.injOn (fun σ => ((Equiv.Perm.sign σ : ℤˣ) : ℤ))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun a => by positivity),
    hval, ENNReal.ofReal_natCast]
  congr 1
  have h1 : ∀ σ : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ)).natAbs ^ 2 * ∏ x, (vmExp σ x).factorial
        = (∏ j ∈ Finset.range n, j.factorial) ^ 2 := by
    intro σ
    rw [Int.units_natAbs, one_pow, one_mul, Fintype.prod_prod_type]
    simp only [Fin.prod_univ_two]
    rw [← Equiv.prod_comp σ]
    have h2 : ∀ i : Fin n, (vmExp σ (σ i, 0)).factorial * (vmExp σ (σ i, 1)).factorial
        = (i.rev : ℕ).factorial * (i : ℕ).factorial := by
      intro i
      rw [vmExp_apply, vmExp_apply]
      simp only [Fin.isValue, if_true, one_ne_zero, if_false, Equiv.symm_apply_apply]
    simp_rw [h2]
    rw [Finset.prod_mul_distrib, sq]
    congr 1
    · rw [← Fin.prod_univ_eq_prod_range (fun j => j.factorial) n]
      exact Equiv.prod_comp Fin.revPerm (fun i : Fin n => (i : ℕ).factorial)
    · exact Fin.prod_univ_eq_prod_range (fun j => j.factorial) n
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]


noncomputable def bcoef (γ : ℝ) (k : ℕ) : ℝ := (-1) ^ k * generalizedChoose γ k

noncomputable def Spart (γ : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), bcoef γ k * (1 - x) ^ k

lemma poly_eq_Spart (γ : ℝ) (m : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (m + 1), coefficient γ m j * x ^ j = Spart γ m x := by
  unfold coefficient Spart bcoef
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hb : (1 - x) ^ k = ∑ j ∈ Finset.range (m + 1), (k.choose j : ℝ) * (-x) ^ j := by
    have h1 : (1 - x) ^ k = (-x + 1) ^ k := by ring
    rw [h1, add_pow, ← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hk'))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, mul_comm]
    · intro j _ hj
      have hkj : k < j := by
        rw [Finset.mem_range, not_lt] at hj
        omega
      rw [Nat.choose_eq_zero_of_lt hkj]
      simp
  rw [hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add, neg_pow x j]
  ring

lemma bcoef_succ (γ : ℝ) (k : ℕ) :
    bcoef γ (k + 1) = bcoef γ k * (((k : ℝ) - γ) / ((k : ℝ) + 1)) := by
  unfold bcoef generalizedChoose
  rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma bcoef_sign (γ : ℝ) :
    (∀ k, ⌈γ⌉₊ ≤ k → 0 ≤ bcoef γ k) ∨ (∀ k, ⌈γ⌉₊ ≤ k → bcoef γ k ≤ 0) := by
  have hfac : ∀ k, ⌈γ⌉₊ ≤ k → 0 ≤ ((k : ℝ) - γ) / ((k : ℝ) + 1) := by
    intro k hk
    have h1 : γ ≤ (k : ℝ) := (Nat.le_ceil γ).trans (by exact_mod_cast hk)
    exact div_nonneg (by linarith) (by positivity)
  rcases le_total 0 (bcoef γ ⌈γ⌉₊) with h | h
  · left
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ k hk ih =>
      rw [bcoef_succ]
      exact mul_nonneg ih (hfac k hk)
  · right
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ k hk ih =>
      rw [bcoef_succ]
      have := mul_nonneg (neg_nonneg.mpr ih) (hfac k hk)
      linarith

lemma dp_smeval (a : ℝ) (n : ℕ) :
    (descPochhammer ℤ n).smeval a = ∏ j ∈ Finset.range n, (a - (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

lemma ringChoose_eq (γ : ℝ) (k : ℕ) : Ring.choose γ k = generalizedChoose γ k := by
  rw [Ring.choose_eq_smul, dp_smeval]
  unfold generalizedChoose
  rw [smul_eq_mul, div_eq_inv_mul]

lemma hasSum_binom (γ x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    HasSum (fun k => bcoef γ k * (1 - x) ^ k) (x ^ γ) := by
  have hball : (x - 1) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
      Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := γ)).hasSum hball
  have e1 : (1 + (0 + (x - 1))) = x := by ring
  rw [e1] at h
  have hfun : (fun k => bcoef γ k * (1 - x) ^ k)
      = (fun k => (binomialSeries ℝ γ k) fun _ => x - 1) := by
    funext k
    rw [binomialSeries_apply, ringChoose_eq]
    simp only [List.ofFn_const, List.prod_replicate, smul_eq_mul]
    unfold bcoef
    have e2 : (x - 1) ^ k = (-1) ^ k * (1 - x) ^ k := by
      rw [← mul_pow]
      congr 1
      ring
    rw [e2]
    ring
  rw [hfun]
  exact h

lemma tendsto_Spart (γ x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Tendsto (fun m => Spart γ m x) atTop (𝓝 (x ^ γ)) := by
  have h := (hasSum_binom γ x hx0 hx1).tendsto_sum_nat
  exact h.comp (tendsto_add_atTop_nat 1)

/-- constant term of the uniform bound on the truncated binomial sums -/
noncomputable def Bconst (γ : ℝ) : ℝ := ∑ k ∈ Finset.range ⌈γ⌉₊, |bcoef γ k|

lemma Bconst_nonneg (γ : ℝ) : 0 ≤ Bconst γ := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma Spart_bound (γ x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (m : ℕ) :
    |Spart γ m x| ≤ Bconst γ + x ^ γ := by
  have hu0 : 0 ≤ 1 - x := by linarith
  have hu1 : 1 - x ≤ 1 := by linarith
  have hxg : 0 ≤ x ^ γ := Real.rpow_nonneg hx0.le γ
  have hterm : ∀ k, |bcoef γ k * (1 - x) ^ k| ≤ |bcoef γ k| := by
    intro k
    rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 k)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu0 hu1)
  have hhead : ∀ s : Finset ℕ, s ⊆ Finset.range ⌈γ⌉₊ →
      |∑ k ∈ s, bcoef γ k * (1 - x) ^ k| ≤ Bconst γ := by
    intro s hs
    calc |∑ k ∈ s, bcoef γ k * (1 - x) ^ k| ≤ ∑ k ∈ s, |bcoef γ k * (1 - x) ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ s, |bcoef γ k| := Finset.sum_le_sum fun k _ => hterm k
      _ ≤ Bconst γ := Finset.sum_le_sum_of_subset_of_nonneg hs fun k _ _ => abs_nonneg _
  have hsum := hasSum_binom γ x hx0 hx1
  unfold Spart
  rcases le_total (m + 1) ⌈γ⌉₊ with hm | hm
  · have := hhead (Finset.range (m + 1)) (Finset.range_subset_range.mpr hm)
    linarith
  · have hsplit : ∑ k ∈ Finset.range (m + 1), bcoef γ k * (1 - x) ^ k
        = ∑ k ∈ Finset.range ⌈γ⌉₊, bcoef γ k * (1 - x) ^ k
          + ∑ k ∈ Finset.Ico ⌈γ⌉₊ (m + 1), bcoef γ k * (1 - x) ^ k :=
      (Finset.sum_range_add_sum_Ico _ hm).symm
    have hH := hhead (Finset.range ⌈γ⌉₊) (Finset.Subset.refl _)
    rw [abs_le] at hH
    rcases bcoef_sign γ with hs | hs
    · have hnn : ∀ k, ⌈γ⌉₊ ≤ k → 0 ≤ bcoef γ k * (1 - x) ^ k :=
        fun k hk => mul_nonneg (hs k hk) (pow_nonneg hu0 k)
      have h1 : ∑ k ∈ Finset.range (m + 1), bcoef γ k * (1 - x) ^ k ≤ x ^ γ := by
        refine sum_le_hasSum _ (fun k hk => ?_) hsum
        rw [Finset.mem_range, not_lt] at hk
        exact hnn k (hm.trans hk)
      have h2 : 0 ≤ ∑ k ∈ Finset.Ico ⌈γ⌉₊ (m + 1), bcoef γ k * (1 - x) ^ k :=
        Finset.sum_nonneg fun k hk => hnn k (Finset.mem_Ico.mp hk).1
      rw [abs_le]
      constructor <;> linarith
    · have hnp : ∀ k, ⌈γ⌉₊ ≤ k → 0 ≤ -(bcoef γ k * (1 - x) ^ k) := by
        intro k hk
        have := mul_nonneg (neg_nonneg.mpr (hs k hk)) (pow_nonneg hu0 k)
        linarith
      have h1 : ∑ k ∈ Finset.range (m + 1), -(bcoef γ k * (1 - x) ^ k) ≤ -(x ^ γ) := by
        refine sum_le_hasSum _ (fun k hk => ?_) hsum.neg
        rw [Finset.mem_range, not_lt] at hk
        exact hnp k (hm.trans hk)
      rw [Finset.sum_neg_distrib] at h1
      have h2 : ∑ k ∈ Finset.Ico ⌈γ⌉₊ (m + 1), bcoef γ k * (1 - x) ^ k ≤ 0 := by
        have h3 : 0 ≤ ∑ k ∈ Finset.Ico ⌈γ⌉₊ (m + 1), -(bcoef γ k * (1 - x) ^ k) :=
          Finset.sum_nonneg fun k hk => hnp k (Finset.mem_Ico.mp hk).1
        rw [Finset.sum_neg_distrib] at h3
        linarith
      rw [abs_le]
      constructor <;> linarith

lemma Bconst_neg (γ : ℝ) (hγ : γ < 0) : Bconst γ = 0 := by
  unfold Bconst
  have : ⌈γ⌉₊ = 0 := Nat.ceil_eq_zero.mpr hγ.le
  rw [this]
  simp

lemma continuous_Spart (γ : ℝ) (m : ℕ) : Continuous (Spart γ m) := by
  unfold Spart
  fun_prop


instance instNSSph : NullSingletonClass sph :=
  ⟨fun x => (withDensity_absolutelyContinuous volume sphDens : sph ≪ volume) (measure_singleton x)⟩

lemma pi_diag_null (n : ℕ) (i j : Fin n) (hij : j ≠ i) :
    (Measure.pi fun _ : Fin n => sph) {ζ : Fin n → ℂ | ζ i = ζ j} = 0 := by
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => sph) (fun k => k ≠ i)
  let S : Set ((∀ _ : {k : Fin n // k ≠ i}, ℂ) × (∀ _ : {k : Fin n // ¬ k ≠ i}, ℂ)) :=
    {z | z.2 ⟨i, fun h => h rfl⟩ = z.1 ⟨j, hij⟩}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hpre : {ζ : Fin n → ℂ | ζ i = ζ j}
      = (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℂ) (fun k => k ≠ i)) ⁻¹' S := by
    ext ζ
    rfl
  rw [hpre, hmp.measure_preimage hS.nullMeasurableSet]
  refine Measure.measure_prod_null_of_ae_null hS (Eventually.of_forall fun y => ?_)
  show (Measure.pi fun _ : {k : Fin n // ¬ k ≠ i} => sph)
    {x | x ⟨i, fun h => h rfl⟩ = y ⟨j, hij⟩} = 0
  exact Measure.pi_hyperplane (fun _ : {k : Fin n // ¬ k ≠ i} => sph) ⟨i, fun h => h rfl⟩
    (y ⟨j, hij⟩)

lemma ae_distinct (n : ℕ) :
    ∀ᵐ ζ ∂(Measure.pi fun _ : Fin n => sph), ∀ p : Pair n, ζ p.val.1 ≠ ζ p.val.2 := by
  rw [ae_all_iff]
  intro p
  have hne : p.val.2 ≠ p.val.1 := ne_of_gt p.property
  exact compl_mem_ae_iff.mpr (pi_diag_null n p.val.1 p.val.2 hne)

lemma chord_pos {ζ ξ : ℂ} (h : ζ ≠ ξ) : 0 < chord ζ ξ := by
  unfold chord
  have : 0 < ‖ζ - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  positivity

lemma sdeg_cast {n : ℕ} (e : Pair n → ℕ) (i : Fin n) :
    sdeg (fun p => (e p : ℝ)) i = ((vertexDegree e i : ℕ) : ℝ) := by
  unfold sdeg vertexDegree
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

lemma angF_nat_le_one {n : ℕ} (e : Pair n → ℕ) (ζ : Fin n → ℂ) :
    angF (fun p => (e p : ℝ)) ζ ≤ 1 := by
  unfold angF
  refine Finset.prod_le_one (fun p _ => Real.rpow_nonneg (chord_nonneg _ _) _) fun p _ => ?_
  exact Real.rpow_le_one (chord_nonneg _ _) (chord_le_one _ _) (Nat.cast_nonneg _)

lemma integrable_angF_nat {n : ℕ} (e : Pair n → ℕ) :
    Integrable (angF (fun p => (e p : ℝ))) (Measure.pi fun _ : Fin n => sph) :=
  ⟨(measurable_angF _).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun ζ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (angF_nonneg _ _)]
      exact angF_nat_le_one e ζ)⟩

lemma angularMoment_eq {n : ℕ} (e : Pair n → ℕ) :
    angularMoment e = ∫ ζ, angF (fun p => (e p : ℝ)) ζ ∂(Measure.pi fun _ : Fin n => sph) := by
  have h1 : (∏ i : Fin n, ∫⁻ r, ENNReal.ofReal (r ^ sdeg (fun p => (e p : ℝ)) i) ∂tauM) *
      ∫⁻ ζ, ENNReal.ofReal (angF (fun p => (e p : ℝ)) ζ) ∂(Measure.pi fun _ : Fin n => sph)
      = (gaussianMoment e : ℝ≥0∞) := (L7 n (fun p => (e p : ℝ))).symm.trans (Mgen n e)
  have h2 : ∀ i : Fin n, ∫⁻ r, ENNReal.ofReal (r ^ sdeg (fun p => (e p : ℝ)) i) ∂tauM
      = ENNReal.ofReal (((vertexDegree e i + 1).factorial : ℕ) : ℝ) := by
    intro i
    have h0 : (0 : ℝ) ≤ ((vertexDegree e i : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [sdeg_cast, tau_rpow _ (by linarith)]
    congr 1
    have e3 : ((vertexDegree e i : ℕ) : ℝ) + 2 = ((vertexDegree e i + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [e3, Real.Gamma_nat_eq_factorial]
  simp_rw [h2] at h1
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ζ => angF_nonneg _ ζ)
    (measurable_angF _).aestronglyMeasurable]
  unfold angularMoment
  have hP : (0 : ℝ) < ∏ i : Fin n, (((vertexDegree e i + 1).factorial : ℕ) : ℝ) :=
    Finset.prod_pos fun i _ => by positivity
  have h3 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hP.le, ENNReal.toReal_natCast] at h3
  rw [← h3]
  field_simp

noncomputable def Fapp (n : ℕ) (γ : ℝ) (m : ℕ) (ζ : Fin n → ℂ) : ℝ :=
  ∏ p : Pair n, Spart γ m (chord (ζ p.val.1) (ζ p.val.2))

lemma measurable_Fapp (n : ℕ) (γ : ℝ) (m : ℕ) : Measurable (Fapp n γ m) := by
  have hc : ∀ p : Pair n, Measurable (fun ζ : Fin n → ℂ => chord (ζ p.val.1) (ζ p.val.2)) := by
    intro p
    unfold chord
    fun_prop
  have hs : Measurable (Spart γ m) := (continuous_Spart γ m).measurable
  have hall : Measurable (fun ζ : Fin n → ℂ =>
      ∏ p : Pair n, Spart γ m (chord (ζ p.val.1) (ζ p.val.2))) :=
    Finset.measurable_prod _ fun p _ => hs.comp (hc p)
  exact hall

lemma approx_eq (n : ℕ) (γ : ℝ) (m : ℕ) :
    approximation n γ m = ∫ ζ, Fapp n γ m ζ ∂(Measure.pi fun _ : Fin n => sph) := by
  unfold approximation
  have hpt : ∀ ζ : Fin n → ℂ, Fapp n γ m ζ
      = ∑ e : Pair n → Fin (m + 1), angF (fun p => (((e p).val : ℕ) : ℝ)) ζ *
          ∏ p : Pair n, coefficient γ m (e p).val := by
    intro ζ
    unfold Fapp angF
    have h1 : ∀ p : Pair n, Spart γ m (chord (ζ p.val.1) (ζ p.val.2))
        = ∑ j : Fin (m + 1), coefficient γ m j.val * chord (ζ p.val.1) (ζ p.val.2) ^ j.val := by
      intro p
      rw [← poly_eq_Spart,
        ← Fin.sum_univ_eq_sum_range
          (fun j => coefficient γ m j * chord (ζ p.val.1) (ζ p.val.2) ^ j) (m + 1)]
    simp_rw [h1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.prod_mul_distrib, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_natCast]
  simp_rw [hpt]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_mul_const, angularMoment_eq]
  · intro e _
    exact (integrable_angF_nat (fun p => (e p).val)).mul_const _

lemma gamma_range (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) (hγ : -(2 : ℝ) / ((k + 1 : ℕ) : ℝ) < γ) :
    -2 < γ * (((k + 1 : ℕ) : ℝ) - 1) := by
  have hN : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
  have h1 : -2 < γ * ((k + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ (by linarith)] at hγ
    exact hγ
  rcases le_or_gt γ 0 with h | h
  · have e : γ * (((k + 1 : ℕ) : ℝ) - 1) = γ * ((k + 1 : ℕ) : ℝ) - γ := by ring
    linarith
  · have := mul_pos h (by linarith : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) - 1)
    linarith

lemma ang_fin (k : ℕ) (γ : ℝ) (hγ : -(2 : ℝ) / ((k + 1 : ℕ) : ℝ) < γ) : ang (k + 1) γ < ⊤ := by
  rcases le_or_gt 0 γ with h | _
  · exact ang_lt_top_nonneg _ _ h
  · exact ang_lt_top_neg k γ hγ

theorem part2 (n : ℕ) (γ : ℝ) (hn : 2 ≤ n) : mehta n γ < ⊤ ↔ -(2 : ℝ) / n < γ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  rw [mehta_eq]
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    rw [ang_eq_top k hk γ hc, ENNReal.mul_top (pow_ne_zero _ (rad_ne_zero _ _))] at h
    exact lt_irrefl _ h
  · intro h
    rw [rad_eq _ _ (gamma_range k hk γ h)]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (ang_fin k γ h)

theorem part6 (n : ℕ) (γ : ℝ) (hn : 2 ≤ n) (hγ : -(2 : ℝ) / n < γ) :
    Tendsto (fun m : ℕ => (Real.Gamma (2 + γ * ((n : ℝ) - 1))) ^ n * approximation n γ m) atTop
      (𝓝 (mehta n γ).toReal) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hang : ang (k + 1) γ < ⊤ := ang_fin k γ hγ
  have hlt : -2 < γ * (((k + 1 : ℕ) : ℝ) - 1) := gamma_range k hk γ hγ
  have hint : Integrable (angF (fun _ : Pair (k + 1) => γ))
      (Measure.pi fun _ : Fin (k + 1) => sph) :=
    ⟨(measurable_angF _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ζ => angF_nonneg _ ζ)).mpr hang⟩
  have hgm : Measurable (fun ζ : Fin (k + 1) → ℂ =>
      ∏ p : Pair (k + 1), (Bconst γ + chord (ζ p.val.1) (ζ p.val.2) ^ γ)) := by
    unfold chord
    fun_prop
  have hgint : Integrable (fun ζ : Fin (k + 1) → ℂ =>
      ∏ p : Pair (k + 1), (Bconst γ + chord (ζ p.val.1) (ζ p.val.2) ^ γ))
      (Measure.pi fun _ : Fin (k + 1) => sph) := by
    rcases lt_or_ge γ 0 with h | h
    · have hfe : (fun ζ : Fin (k + 1) → ℂ =>
          ∏ p : Pair (k + 1), (Bconst γ + chord (ζ p.val.1) (ζ p.val.2) ^ γ))
          = angF (fun _ : Pair (k + 1) => γ) := by
        funext ζ
        unfold angF
        rw [Bconst_neg γ h]
        simp only [zero_add]
      rw [hfe]
      exact hint
    · refine ⟨hgm.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := ∏ _p : Pair (k + 1), (Bconst γ + 1))
          (Eventually.of_forall fun ζ => ?_)⟩
      have h0 : ∀ p : Pair (k + 1), 0 ≤ Bconst γ + chord (ζ p.val.1) (ζ p.val.2) ^ γ :=
        fun p => add_nonneg (Bconst_nonneg γ) (Real.rpow_nonneg (chord_nonneg _ _) _)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun p _ => h0 p)]
      refine Finset.prod_le_prod (fun p _ => h0 p) fun p _ => ?_
      have := Real.rpow_le_one (chord_nonneg (ζ p.val.1) (ζ p.val.2)) (chord_le_one _ _) h
      linarith
  have hbound : ∀ m, ∀ᵐ ζ ∂(Measure.pi fun _ : Fin (k + 1) => sph),
      ‖Fapp (k + 1) γ m ζ‖
        ≤ ∏ p : Pair (k + 1), (Bconst γ + chord (ζ p.val.1) (ζ p.val.2) ^ γ) := by
    intro m
    filter_upwards [ae_distinct (k + 1)] with ζ hζ
    unfold Fapp
    rw [Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_prod (fun p _ => abs_nonneg _) fun p _ => ?_
    exact Spart_bound γ _ (chord_pos (hζ p)) (chord_le_one _ _) m
  have hlim : ∀ᵐ ζ ∂(Measure.pi fun _ : Fin (k + 1) => sph),
      Tendsto (fun m => Fapp (k + 1) γ m ζ) atTop
        (𝓝 (angF (fun _ : Pair (k + 1) => γ) ζ)) := by
    filter_upwards [ae_distinct (k + 1)] with ζ hζ
    unfold Fapp angF
    exact tendsto_finsetProd _ fun p _ =>
      tendsto_Spart γ _ (chord_pos (hζ p)) (chord_le_one _ _)
  have hD := tendsto_integral_of_dominated_convergence _
    (fun m => (measurable_Fapp (k + 1) γ m).aestronglyMeasurable) hgint hbound hlim
  have hval : (mehta (k + 1) γ).toReal
      = Real.Gamma (2 + γ * (((k + 1 : ℕ) : ℝ) - 1)) ^ (k + 1) *
        ∫ ζ, angF (fun _ : Pair (k + 1) => γ) ζ ∂(Measure.pi fun _ : Fin (k + 1) => sph) := by
    have e2 : γ * (((k + 1 : ℕ) : ℝ) - 1) + 2 = 2 + γ * (((k + 1 : ℕ) : ℝ) - 1) := add_comm _ _
    have hpos : 0 < Real.Gamma (2 + γ * (((k + 1 : ℕ) : ℝ) - 1)) :=
      Real.Gamma_pos_of_pos (by linarith)
    rw [mehta_eq, rad_eq _ _ hlt, e2, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hpos.le,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ζ => angF_nonneg _ ζ)
        (measurable_angF _).aestronglyMeasurable]
    rfl
  rw [hval]
  simp_rw [approx_eq]
  exact hD.const_mul _

end OMA.S_mo_394010

theorem OMA.solution : type_of% @OMA.S_mo_394010.main := by
  exact ⟨OMA.S_mo_394010.part1, OMA.S_mo_394010.part2, OMA.S_mo_394010.part3,
    OMA.S_mo_394010.part4, OMA.S_mo_394010.part5, OMA.S_mo_394010.part6⟩

import OMAStatements.S_mo_477100

open OMA.S_mo_477100
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace OMA.P_mo_477100

lemma lower (s : ℝ) (hs : 0 < s) :
    Real.exp (-s) / s ≤ besselKOne s := by
  let g : ℝ → ℝ := fun u => Real.exp (-s * Real.cosh (Real.arsinh u))
  have him : Real.sinh '' Ioi (0 : ℝ) = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Real.sinh_pos_iff.mpr ht
    · intro hu
      exact ⟨Real.arsinh u, Real.arsinh_pos_iff.mpr hu, Real.sinh_arsinh u⟩
  have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t (_ : t ∈ Ioi (0 : ℝ)) => (Real.hasDerivAt_sinh t).hasDerivWithinAt)
    Real.sinh_injective.injOn g
  rw [him] at heq
  have hrep : besselKOne s = ∫ u in Ioi (0 : ℝ), g u := by
    rw [heq, besselKOne]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [g, Real.arsinh_sinh, abs_of_pos (Real.cosh_pos t), smul_eq_mul, mul_comm]
  have hbounds (u : ℝ) (hu : 0 < u) :
      u ≤ Real.cosh (Real.arsinh u) ∧ Real.cosh (Real.arsinh u) ≤ 1 + u := by
    have hp := Real.cosh_pos (Real.arsinh u)
    have hsq := Real.cosh_sq (Real.arsinh u)
    rw [Real.sinh_arsinh] at hsq
    constructor <;> nlinarith
  have hneg : -s < 0 := neg_neg_of_pos hs
  have hex := integrableOn_exp_mul_Ioi hneg 0
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    have hgc : Continuous g := Real.continuous_exp.comp (continuous_const.mul (Real.continuous_cosh.comp Real.continuous_arsinh))
    refine hex.mono' hgc.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    simp only [g, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (hbounds u hu).1 hneg.le
  rw [hrep]
  have hle : (∫ u in Ioi (0 : ℝ), Real.exp (-s) * Real.exp (-s * u)) ≤
      ∫ u in Ioi (0 : ℝ), g u := by
    refine integral_mono_ae (hex.const_mul _) hg ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonpos_left (hbounds u hu).2 hneg.le
    linarith
  rw [integral_const_mul, integral_exp_mul_Ioi hneg] at hle
  simpa [div_eq_mul_inv] using hle

lemma singular (r : ℝ) (hr : 0 < r) :
    ¬ IntegrableOn (fun x : ℂ => (‖x‖ ^ 2)⁻¹) (ball 0 r) := by
  intro h
  have h' := (integrableOn_fun_norm_addHaar (volume : Measure ℂ)
      (f := fun y : ℝ => (y ^ 2)⁻¹)).mp h
  have h'' : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Ioo 0 r) := by
    apply h'.congr_fun _ measurableSet_Ioo
    intro y hy
    simp [Complex.finrank_real_complex, Real.rpow_neg_one, smul_eq_mul]
    field_simp [hy.1.ne']
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mp h''
  linarith

lemma fails (z : ℂ) (f : ℂ → ℂ) (hf : ContinuousAt f z) (hn : f z ≠ 0) :
    ¬ Integrable (fun w => kernel z w * f w) volume := by
  intro hi
  have hp : 0 < ‖f z‖ := norm_pos_iff.mpr hn
  have hev : ∀ᶠ w in 𝓝 z, ‖f z‖ / 2 < ‖f w‖ :=
    continuousAt_const.eventually_lt hf.norm (by linarith)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let R := min r 1
  have hR : 0 < R := lt_min hr zero_lt_one
  have hc : 0 < Real.exp (-1) * (‖f z‖ / 2) := by positivity
  have hit : Integrable (fun x : ℂ => kernel z (x + z) * f (x + z)) volume :=
    hi.comp_add_right z
  have hbig : IntegrableOn (fun x : ℂ =>
      (Real.exp (-1) * (‖f z‖ / 2))⁻¹ * ‖kernel z (x + z) * f (x + z)‖)
      (ball 0 R) := (hit.norm.const_mul _).integrableOn
  apply singular R hR
  refine hbig.mono' (by fun_prop) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_ball] with x hx
  have hxr : ‖x‖ < R := by simpa using hx
  have h1 : ‖x‖ < 1 := hxr.trans_le (min_le_right _ _)
  have hsmall : x + z ∈ ball z r := by
    rw [mem_ball, dist_eq_norm]
    simpa using hxr.trans_le (min_le_left r 1)
  have hfn := hb (x + z) hsmall
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (‖x‖ ^ 2)⁻¹)]
  by_cases hzero : x = 0
  · simp [hzero]
    positivity
  have hsq : 0 < ‖x‖ ^ 2 := by positivity
  have hlow := lower (‖x‖ ^ 2) hsq
  have hB : Real.exp (-1) / ‖x‖ ^ 2 ≤ besselKOne (‖x‖ ^ 2) := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hsq.le) hlow
    apply Real.exp_le_exp.mpr
    nlinarith [norm_nonneg x]
  have hbpos : 0 ≤ besselKOne (‖x‖ ^ 2) :=
    (div_pos (Real.exp_pos _) hsq).le.trans hB
  have he : ‖z - (x + z)‖ = ‖x‖ := by
    rw [show z - (x + z) = -x by ring, norm_neg]
  simp only [kernel, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
    Complex.norm_real, Real.norm_eq_abs, he, abs_of_nonneg hbpos]
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  calc
    (‖x‖ ^ 2)⁻¹ * (Real.exp (-1) * (‖f z‖ / 2)) =
        (Real.exp (-1) / ‖x‖ ^ 2) * (‖f z‖ / 2) := by ring
    _ ≤ besselKOne (‖x‖ ^ 2) * ‖f (x + z)‖ :=
      mul_le_mul hB hfn.le (by positivity) hbpos

end OMA.P_mo_477100

theorem OMA.solution : type_of% @OMA.S_mo_477100.main := by
  constructor
  · exact OMA.P_mo_477100.fails
  let b : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f : ℂ → ℂ := fun x => (b x : ℂ)
  have h : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hs : Function.support f = Function.support b := by
    ext x
    simp [f, Function.mem_support]
  have hone : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → f z = 1 := by
    intro z hz
    have hb : b z = 1 := b.one_of_mem_closedBall (by simpa [b] using hz)
    simp [f, hb]
  refine ⟨f, h, ?_, ?_, hone, fun z hz => OMA.P_mo_477100.fails z f h.continuous.continuousAt ?_⟩
  · simpa only [HasCompactSupport, tsupport, hs] using b.hasCompactSupport
  · rw [hs, b.support_eq]
  · rw [hone z hz]
    exact one_ne_zero

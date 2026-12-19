import OMAStatements.S_mo_434765
import Mathlib
-- Credit: @pankajarm

namespace OMA.X434765
open MeasureTheory Set

/-- The quadratic form `|A u_θ|^2`. -/
noncomputable def Qf (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) : ℝ :=
  (A 0 0 * Real.cos θ + A 0 1 * Real.sin θ) ^ 2 + (A 1 0 * Real.cos θ + A 1 1 * Real.sin θ) ^ 2

lemma Qf_pos (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det = 1) (θ : ℝ) : 0 < Qf A θ := by
  rw [Matrix.det_fin_two] at hA
  unfold Qf
  by_contra hneg
  push Not at hneg
  have hu : A 0 0 * Real.cos θ + A 0 1 * Real.sin θ = 0 := by nlinarith [sq_nonneg (A 0 0 * Real.cos θ + A 0 1 * Real.sin θ), sq_nonneg (A 1 0 * Real.cos θ + A 1 1 * Real.sin θ)]
  have hv : A 1 0 * Real.cos θ + A 1 1 * Real.sin θ = 0 := by nlinarith [sq_nonneg (A 0 0 * Real.cos θ + A 0 1 * Real.sin θ), sq_nonneg (A 1 0 * Real.cos θ + A 1 1 * Real.sin θ)]
  have hc : Real.cos θ = 0 := by linear_combination (A 1 1) * hu - (A 0 1) * hv - Real.cos θ * hA
  have hs : Real.sin θ = 0 := by linear_combination (A 0 0) * hv - (A 1 0) * hu - Real.sin θ * hA
  have := Real.sin_sq_add_cos_sq θ
  rw [hc, hs] at this
  norm_num at this

lemma Qf_one (θ : ℝ) : Qf 1 θ = 1 := by
  simp [Qf, Real.cos_sq_add_sin_sq]

lemma Qf_continuous (A : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (Qf A) := by
  unfold Qf; fun_prop

lemma Qf_periodic (A : Matrix (Fin 2) (Fin 2) ℝ) : Function.Periodic (Qf A) (2 * Real.pi) := by
  intro θ; simp [Qf]

/-- The Gaussian `e^{-|A p|^2}` on the plane. -/
noncomputable def gaussF (A : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-((A 0 0 * p.1 + A 0 1 * p.2) ^ 2 + (A 1 0 * p.1 + A 1 1 * p.2) ^ 2)))

lemma gaussF_measurable (A : Matrix (Fin 2) (Fin 2) ℝ) : Measurable (gaussF A) := by
  unfold gaussF; fun_prop

lemma inner_r (q : ℝ) (hq : 0 < q) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * ENNReal.ofReal (Real.exp (-(q * r ^ 2))) =
      ENNReal.ofReal ((2 * q)⁻¹) := by
  have h1 : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * ENNReal.ofReal (Real.exp (-(q * r ^ 2))) =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r * Real.exp (-q * r ^ 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    rw [ENNReal.ofReal_mul (le_of_lt hr)]; ring_nf
  have hint : Integrable (fun r : ℝ => r * Real.exp (-q * r ^ 2)) (volume.restrict (Ioi 0)) :=
    (integrable_mul_exp_neg_mul_sq hq).integrableOn
  have hval : ∫ r in Ioi (0:ℝ), r * Real.exp (-q * r ^ 2) = (2 * q)⁻¹ := by
    have := integral_mul_cexp_neg_mul_sq (b := (q : ℂ)) (by simpa using hq)
    have h2 : (∫ r in Ioi (0:ℝ), (r : ℂ) * Complex.exp (-(q:ℂ) * (r:ℂ) ^ 2)) =
        ((∫ r in Ioi (0:ℝ), r * Real.exp (-q * r ^ 2) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1; ext r; push_cast; ring_nf
    rw [h2] at this
    exact_mod_cast this
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint, hval]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact mul_nonneg (le_of_lt hr) (Real.exp_pos _).le

lemma polar_gauss (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ θ, 0 < Qf A θ) :
    ∫⁻ p, gaussF A p = ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ((2 * Qf A θ)⁻¹) := by
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod_symm]
  · refine lintegral_congr (fun θ => ?_)
    rw [← inner_r _ (hA θ)]
    refine lintegral_congr (fun r => ?_)
    simp only [polarCoord_symm_apply, gaussF, smul_eq_mul, Qf]
    congr 3
    ring
  · apply Measurable.aemeasurable
    refine Measurable.mul ?_ ((gaussF_measurable A).comp ?_)
    · fun_prop
    · have : (⇑polarCoord.symm) = fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
        ext p <;> simp [polarCoord_symm_apply]
      rw [this]; fun_prop

lemma gauss_invariant (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det = 1) :
    ∫⁻ p, gaussF A p = ∫⁻ p, gaussF 1 p := by
  have hmp := volume_preserving_finTwoArrow ℝ
  rw [← hmp.lintegral_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding,
    ← hmp.lintegral_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding]
  have hlin : Measurable (Matrix.toLin' A) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' A)).measurable
  have hf : ∀ x : Fin 2 → ℝ, gaussF A (MeasurableEquiv.finTwoArrow x) =
      gaussF 1 (MeasurableEquiv.finTwoArrow (Matrix.toLin' A x)) := by
    intro x
    simp [gaussF, MeasurableEquiv.finTwoArrow]
  simp_rw [hf]
  have hm := lintegral_map (μ := (volume : Measure (Fin 2 → ℝ)))
    ((gaussF_measurable 1).comp MeasurableEquiv.finTwoArrow.measurable) hlin
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hA]; norm_num), hA] at hm
  simp only [Function.comp_apply, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at hm
  exact hm.symm

lemma angle_lintegral (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det = 1) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ((2 * Qf A θ)⁻¹) = ENNReal.ofReal Real.pi := by
  rw [← polar_gauss A (Qf_pos A hA), gauss_invariant A hA,
    polar_gauss 1 (fun θ => by rw [Qf_one]; norm_num)]
  simp only [Qf_one, mul_one]
  rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

lemma angle_integral (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det = 1) :
    ∫ θ in (0:ℝ)..(2 * Real.pi), (Qf A θ)⁻¹ = 2 * Real.pi := by
  have hper : Function.Periodic (fun θ => (Qf A θ)⁻¹) (2 * Real.pi) := by
    intro θ; simp only [Qf_periodic A θ]
  have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
  simp only [zero_add] at h1
  rw [← h1, show -Real.pi + 2 * Real.pi = Real.pi by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  have hcont : Continuous (fun θ => (2 * Qf A θ)⁻¹) :=
    (continuous_const.mul (Qf_continuous A)).inv₀ (fun θ => (mul_pos two_pos (Qf_pos A hA θ)).ne')
  have hint : IntegrableOn (fun θ => (2 * Qf A θ)⁻¹) (Ioo (-Real.pi) Real.pi) :=
    (hcont.integrableOn_Icc (a := -Real.pi) (b := Real.pi)).mono_set Ioo_subset_Icc_self
  have h2 : ∫ θ in Ioo (-Real.pi) Real.pi, (2 * Qf A θ)⁻¹ = Real.pi := by
    rw [integral_eq_lintegral_of_nonneg_ae, angle_lintegral A hA,
      ENNReal.toReal_ofReal Real.pi_pos.le]
    · exact Filter.Eventually.of_forall (fun θ => by
        have := Qf_pos A hA θ; positivity)
    · exact hcont.aestronglyMeasurable
  have h3 : ∀ θ, (Qf A θ)⁻¹ = 2 * (2 * Qf A θ)⁻¹ := by
    intro θ; have := Qf_pos A hA θ; field_simp
  simp_rw [h3]
  rw [integral_const_mul, h2]

open OMA.S_mo_434765

lemma real_bound (a H : ℝ) (ha1 : -3/2 ≤ a) (ha2 : a ≤ -1/2) :
    Real.exp (a * H) ≤ 2 * (1 + Real.exp (-2 * H)) ∧
      |H| * Real.exp (a * H) ≤ 2 * (1 + Real.exp (-2 * H)) := by
  have e2 := (Real.exp_pos (-2 * H)).le
  rcases le_or_gt 0 H with hH | hH
  · have h1 : Real.exp (a * H) ≤ Real.exp (-(H/2)) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-(H/2)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : H / 2 + 1 ≤ Real.exp (H/2) := Real.add_one_le_exp _
    have h4 : Real.exp (H/2) * Real.exp (-(H/2)) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 : 0 ≤ Real.exp (-(H/2)) := (Real.exp_pos _).le
    refine ⟨by linarith, ?_⟩
    rw [abs_of_nonneg hH]
    have : H * Real.exp (a * H) ≤ H * Real.exp (-(H/2)) := mul_le_mul_of_nonneg_left h1 hH
    nlinarith
  · have h1 : Real.exp (a * H) ≤ Real.exp (-(3/2 * H)) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-(3/2 * H)) ≤ Real.exp (-2 * H) := Real.exp_le_exp.mpr (by nlinarith)
    have h3 : -H / 2 + 1 ≤ Real.exp (-H/2) := Real.add_one_le_exp _
    have h4 : Real.exp (-H/2) * Real.exp (-(3/2 * H)) = Real.exp (-2 * H) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 : 0 ≤ Real.exp (-(3/2 * H)) := (Real.exp_pos _).le
    refine ⟨by linarith, ?_⟩
    rw [abs_of_neg hH]
    have : -H * Real.exp (a * H) ≤ -H * Real.exp (-(3/2 * H)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith

/-- `H(g k_θ)`. -/
noncomputable def Hf (g : G) (θ : ℝ) : ℝ := iwasawaH ((g : Matrix (Fin 2) (Fin 2) ℝ) * rot θ)

lemma Hf_eq (g : G) (θ : ℝ) : Hf g θ = Real.log (Qf g θ) / 2 := by
  have hQ := Qf_pos (g : Matrix (Fin 2) (Fin 2) ℝ) g.2 θ
  unfold Hf iwasawaH
  rw [Real.log_sqrt (by
    simp only [rot, Matrix.mul_apply, Fin.sum_univ_two]; simp; positivity)]
  congr 2
  simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Qf]

lemma exp_Hf (g : G) (θ : ℝ) : Real.exp (-2 * Hf g θ) = (Qf g θ)⁻¹ := by
  have hQ := Qf_pos (g : Matrix (Fin 2) (Fin 2) ℝ) g.2 θ
  rw [Hf_eq, show -2 * (Real.log (Qf g θ) / 2) = -Real.log (Qf g θ) by ring, Real.exp_neg,
    Real.exp_log hQ]

lemma Hf_continuous : Continuous (fun p : G × ℝ => Hf p.1 p.2) := by
  have hQc : Continuous (fun p : G × ℝ => Qf p.1 p.2) := by
    unfold Qf
    have h : ∀ i j : Fin 2, Continuous (fun p : G × ℝ => (p.1 : Matrix (Fin 2) (Fin 2) ℝ) i j) :=
      fun i j => (continuous_apply_apply i j).comp
        ((Topology.IsEmbedding.subtypeVal.continuous : Continuous (fun g : G => (g : Matrix (Fin 2) (Fin 2) ℝ))).comp continuous_fst)
    have := h 0 0; have := h 0 1; have := h 1 0; have := h 1 1
    fun_prop
  simp_rw [Hf_eq]
  exact (hQc.log (fun p => (Qf_pos _ p.1.2 p.2).ne')).div_const 2

/-- The integrand of the spherical function, for complex parameter. -/
noncomputable def fz (z : ℂ) (g : G) (θ : ℝ) : ℂ :=
  Complex.exp ((Complex.I * z - 1) * (Hf g θ : ℂ))

noncomputable def fz' (z : ℂ) (g : G) (θ : ℝ) : ℂ :=
  Complex.exp ((Complex.I * z - 1) * (Hf g θ : ℂ)) * (Complex.I * (Hf g θ : ℂ))

/-- The pointwise bound. -/
noncomputable def Bd (g : G) (θ : ℝ) : ℝ := 2 * (1 + (Qf g θ)⁻¹)

lemma fz_bound (z : ℂ) (hz : |z.im| ≤ 1/2) (g : G) (θ : ℝ) :
    ‖fz z g θ‖ ≤ Bd g θ ∧ ‖fz' z g θ‖ ≤ Bd g θ := by
  have hre : ((Complex.I * z - 1) * (Hf g θ : ℂ)).re = (-z.im - 1) * Hf g θ := by
    simp [Complex.mul_re]
  have hb := real_bound (-z.im - 1) (Hf g θ) (by linarith [le_abs_self z.im])
    (by linarith [neg_abs_le z.im])
  rw [exp_Hf] at hb
  unfold fz fz' Bd
  rw [norm_mul, Complex.norm_exp, hre]
  refine ⟨hb.1, ?_⟩
  have : ‖Complex.I * (Hf g θ : ℂ)‖ = |Hf g θ| := by simp
  rw [this, mul_comm]; exact hb.2

lemma Bd_continuous (g : G) : Continuous (Bd g) := by
  unfold Bd
  exact continuous_const.mul (continuous_const.add ((Qf_continuous _).inv₀
    (fun θ => (Qf_pos _ g.2 θ).ne')))

lemma Bd_integral (g : G) : ∫ θ in (0:ℝ)..(2 * Real.pi), Bd g θ = 8 * Real.pi := by
  unfold Bd
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add, angle_integral _ g.2]
  · simp; ring
  · exact intervalIntegrable_const
  · exact ((Qf_continuous _).inv₀ (fun θ => (Qf_pos _ g.2 θ).ne')).intervalIntegrable _ _

lemma fz_cont_theta (z : ℂ) (g : G) : Continuous (fz z g) := by
  have : Continuous (fun θ : ℝ => Hf g θ) :=
    Hf_continuous.comp (Continuous.prodMk continuous_const continuous_id)
  unfold fz; fun_prop

lemma fz'_cont_theta (z : ℂ) (g : G) : Continuous (fz' z g) := by
  have : Continuous (fun θ : ℝ => Hf g θ) :=
    Hf_continuous.comp (Continuous.prodMk continuous_const continuous_id)
  unfold fz'; fun_prop

lemma fz_hasDeriv (z : ℂ) (g : G) (θ : ℝ) :
    HasDerivAt (fun w => fz w g θ) (fz' z g θ) z := by
  unfold fz fz'
  have h1 : HasDerivAt (fun w : ℂ => (Complex.I * w - 1) * (Hf g θ : ℂ))
      (Complex.I * (Hf g θ : ℂ)) z := by
    have := (((hasDerivAt_id z).const_mul Complex.I).sub_const 1).mul_const (Hf g θ : ℂ)
    simpa using this
  exact h1.cexp

/-- The strip `|Im z| < 1/2`. -/
def strip : Set ℂ := {z | |z.im| < 1/2}

lemma strip_open : IsOpen strip :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

noncomputable def Phi (z : ℂ) (g : G) : ℂ := ∫ θ in (0:ℝ)..(2 * Real.pi), fz z g θ

noncomputable def Phi' (z : ℂ) (g : G) : ℂ := ∫ θ in (0:ℝ)..(2 * Real.pi), fz' z g θ

lemma Phi_hasDeriv (z : ℂ) (hz : z ∈ strip) (g : G) :
    HasDerivAt (fun w => Phi w g) (Phi' z g) z := by
  have hs : strip ∈ nhds z := strip_open.mem_nhds hz
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * Real.pi) (bound := Bd g)
    (F := fun w θ => fz w g θ) (F' := fun w θ => fz' w g θ) hs
    (Filter.Eventually.of_forall (fun w => (fz_cont_theta w g).aestronglyMeasurable))
    ((fz_cont_theta z g).intervalIntegrable _ _)
    (fz'_cont_theta z g).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun θ _ w hw => (fz_bound w (le_of_lt hw) g θ).2))
    ((Bd_continuous g).intervalIntegrable _ _)
    (Filter.Eventually.of_forall (fun θ _ w _ => fz_hasDeriv w g θ))
  exact this.2

lemma Phi_bound (z : ℂ) (hz : |z.im| ≤ 1/2) (g : G) : ‖Phi z g‖ ≤ 8 * Real.pi ∧
    ‖Phi' z g‖ ≤ 8 * Real.pi := by
  have h2 : (0:ℝ) ≤ 2 * Real.pi := by positivity
  constructor
  · rw [← Bd_integral g]
    exact intervalIntegral.norm_integral_le_of_norm_le h2
      (Filter.Eventually.of_forall (fun θ _ => (fz_bound z hz g θ).1))
      ((Bd_continuous g).intervalIntegrable _ _)
  · rw [← Bd_integral g]
    exact intervalIntegral.norm_integral_le_of_norm_le h2
      (Filter.Eventually.of_forall (fun θ _ => (fz_bound z hz g θ).2))
      ((Bd_continuous g).intervalIntegrable _ _)

lemma Phi_cont (z : ℂ) : Continuous (fun g => Phi z g) := by
  unfold Phi
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun g θ => fz z g θ) _ continuous_const
  unfold fz
  have := Hf_continuous
  fun_prop

lemma Phi'_cont (z : ℂ) : Continuous (fun g => Phi' z g) := by
  unfold Phi'
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun g θ => fz' z g θ) _ continuous_const
  unfold fz'
  have := Hf_continuous
  fun_prop

/-- The holomorphic extension of the spherical transform. -/
noncomputable def Tz (μ : Measure G) (h : G → ℝ) (z : ℂ) : ℂ :=
  ∫ g, (h g : ℂ) * ((2 * Real.pi)⁻¹ * Phi z g) ∂μ

lemma Tz_ofReal (μ : Measure G) (h : G → ℝ) (r : ℝ) :
    Tz μ h r = sphericalTransform μ h r := rfl

lemma Tz_hasDeriv (μ : Measure G) (h : G → ℝ) (hh : Integrable h μ) (z : ℂ) (hz : z ∈ strip) :
    Integrable (fun g => (h g : ℂ) * ((2 * Real.pi)⁻¹ * Phi z g)) μ ∧
    HasDerivAt (Tz μ h) (∫ g, (h g : ℂ) * ((2 * Real.pi)⁻¹ * Phi' z g) ∂μ) z := by
  have hs : strip ∈ nhds z := strip_open.mem_nhds hz
  have hmeas : ∀ w, AEStronglyMeasurable (fun g => (h g : ℂ) * ((2 * Real.pi)⁻¹ * Phi w g)) μ :=
    fun w => hh.ofReal.aestronglyMeasurable.mul
      ((continuous_const.mul (Phi_cont w)).aestronglyMeasurable)
  have hbint : Integrable (fun g => ‖h g‖ * ((2 * Real.pi)⁻¹ * (8 * Real.pi))) μ :=
    hh.norm.mul_const _
  have hboundF : ∀ w, |w.im| ≤ 1/2 → ∀ g,
      ‖(h g : ℂ) * ((2 * Real.pi)⁻¹ * Phi w g)‖ ≤ ‖h g‖ * ((2 * Real.pi)⁻¹ * (8 * Real.pi)) := by
    intro w hw g
    rw [norm_mul, norm_mul, Complex.norm_real]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (le_of_eq ?_) (Phi_bound w hw g).1
      (norm_nonneg _) (by positivity)) (norm_nonneg _)
    simp [abs_of_pos Real.pi_pos]
  have hboundF' : ∀ w, |w.im| ≤ 1/2 → ∀ g,
      ‖(h g : ℂ) * ((2 * Real.pi)⁻¹ * Phi' w g)‖ ≤ ‖h g‖ * ((2 * Real.pi)⁻¹ * (8 * Real.pi)) := by
    intro w hw g
    rw [norm_mul, norm_mul, Complex.norm_real]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (le_of_eq ?_) (Phi_bound w hw g).2
      (norm_nonneg _) (by positivity)) (norm_nonneg _)
    simp [abs_of_pos Real.pi_pos]
  have hint : Integrable (fun g => (h g : ℂ) * ((2 * Real.pi)⁻¹ * Phi z g)) μ :=
    hbint.mono' (hmeas z) (Filter.Eventually.of_forall (hboundF z (le_of_lt hz)))
  refine ⟨hint, ?_⟩
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun w g => (h g : ℂ) * ((2 * Real.pi)⁻¹ * Phi w g))
    (F' := fun w g => (h g : ℂ) * ((2 * Real.pi)⁻¹ * Phi' w g)) hs
    (Filter.Eventually.of_forall hmeas) hint
    (hh.ofReal.aestronglyMeasurable.mul
      ((continuous_const.mul (Phi'_cont z)).aestronglyMeasurable))
    (Filter.Eventually.of_forall (fun g w hw => hboundF' w (le_of_lt hw) g)) hbint
    (Filter.Eventually.of_forall (fun g w hw =>
      ((Phi_hasDeriv w hw g).const_mul _).const_mul _))
  exact this.2

lemma Tz_analytic (μ : Measure G) (h : G → ℝ) (hh : Integrable h μ) :
    AnalyticOnNhd ℂ (Tz μ h) strip :=
  DifferentiableOn.analyticOnNhd
    (fun z hz => ((Tz_hasDeriv μ h hh z hz).2.differentiableAt).differentiableWithinAt)
    strip_open

instance lcG : LocallyCompactSpace G := by
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  have : Topology.IsClosedEmbedding (fun g : G => (g : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine ⟨Topology.IsEmbedding.subtypeVal, ?_⟩
    have : IsClosed {A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1} :=
      isClosed_eq (Continuous.matrix_det continuous_id) continuous_const
    convert this using 1
    ext A
    exact ⟨fun ⟨g, hg⟩ => hg ▸ g.2, fun h => ⟨⟨A, h⟩, rfl⟩⟩
  exact this.locallyCompactSpace

lemma Phi_zero (g : G) : Phi 0 g = ((∫ θ in (0:ℝ)..(2 * Real.pi), Real.exp (-Hf g θ) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal]
  unfold Phi fz
  congr 1; ext θ
  rw [Complex.ofReal_exp]; congr 1; push_cast; ring

lemma Phi_zero_pos (g : G) : 0 < ∫ θ in (0:ℝ)..(2 * Real.pi), Real.exp (-Hf g θ) := by
  have : Continuous (fun θ : ℝ => Hf g θ) :=
    Hf_continuous.comp (Continuous.prodMk continuous_const continuous_id)
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((Real.continuous_exp.comp this.neg).intervalIntegrable _ _)
    (fun θ _ => Real.exp_pos _) (by positivity)

lemma Tz_zero_ne (μ : Measure G) [μ.IsHaarMeasure] (h : G → ℝ) (hh : Integrable h μ)
    (hpos : ∀ g, 0 < h g) : Tz μ h 0 ≠ 0 := by
  have hint := (Tz_hasDeriv μ h hh 0 (by simp [strip])).1
  set p : G → ℝ := fun g => h g * ((2 * Real.pi)⁻¹ * ∫ θ in (0:ℝ)..(2 * Real.pi),
    Real.exp (-Hf g θ)) with hp
  have hF : (fun g => (h g : ℂ) * ((2 * Real.pi)⁻¹ * Phi 0 g)) = fun g => ((p g : ℝ) : ℂ) := by
    ext g; rw [Phi_zero, hp]; push_cast; ring
  rw [hF] at hint
  have hT : Tz μ h 0 = ((∫ g, p g ∂μ : ℝ) : ℂ) := by
    unfold Tz; rw [hF, integral_complex_ofReal]
  have hpint : Integrable p μ := by
    have := hint.re; simpa using this
  have hppos : ∀ g, 0 < p g := fun g =>
    mul_pos (hpos g) (mul_pos (by positivity) (Phi_zero_pos g))
  have : 0 < ∫ g, p g ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun g => (hppos g).le) hpint]
    have hsupp : Function.support p = univ := by
      ext g; simp [(hppos g).ne']
    rw [hsupp]
    exact isOpen_univ.measure_pos μ ⟨1, trivial⟩
  rw [hT]
  exact_mod_cast this.ne'

end OMA.X434765

open OMA.X434765 OMA.S_mo_434765 MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_434765.main) := by
  intro H
  obtain ⟨ε₀, hε₀, C, _, hall⟩ := H Measure.haar inferInstance
  obtain ⟨h, _, hgt, hint, _, hcs, _⟩ := hall (ε₀ / 2) (by linarith) (by linarith)
  have hpos : ∀ g, 0 < h g := fun g =>
    lt_of_le_of_lt (Set.indicator_nonneg (fun _ _ => zero_le_one) g) (hgt g)
  obtain ⟨R, _, hR⟩ := hcs.exists_pos_le_norm
  have han := Tz_analytic Measure.haar h hint
  have hpre : IsPreconnected strip := by
    have : Convex ℝ strip := by
      have e : strip = {z : ℂ | z.im < 1/2} ∩ {z : ℂ | -(1/2) < z.im} := by
        ext z; simp [strip, abs_lt, and_comm]
      rw [e]
      exact (convex_halfSpace_lt Complex.imLm.isLinear _).inter
        (convex_halfSpace_gt Complex.imLm.isLinear _)
    exact this.isPreconnected
  have hz0 : ((R + 1 : ℝ) : ℂ) ∈ strip := by simp [strip]
  have hfreq : ∃ᶠ z in nhdsWithin ((R + 1 : ℝ) : ℂ) {((R + 1 : ℝ) : ℂ)}ᶜ, Tz Measure.haar h z = 0 := by
    have htend : Filter.Tendsto (fun t : ℝ => ((R + 1 + t : ℝ) : ℂ)) (nhdsWithin 0 {0}ᶜ)
        (nhdsWithin ((R + 1 : ℝ) : ℂ) {((R + 1 : ℝ) : ℂ)}ᶜ) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have : Filter.Tendsto (fun t : ℝ => ((R + 1 + t : ℝ) : ℂ)) (nhds 0)
            (nhds ((R + 1 + 0 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto 0
        simp only [add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [mem_compl_iff, mem_singleton_iff] at ht ⊢
        intro he
        apply ht
        have := Complex.ofReal_injective he
        linarith
    apply htend.frequently
    apply Filter.Eventually.frequently
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with t ht
    rw [Tz_ofReal]
    apply hR
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Real.norm_eq_abs]
    have : -1 < t := by linarith [neg_abs_le t]
    rw [abs_of_pos (by linarith)]
    linarith
  have hEq := han.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre hz0 hfreq
  have h0 : (0 : ℂ) ∈ strip := by simp [strip]
  exact Tz_zero_ne Measure.haar h hint hpos (hEq h0)

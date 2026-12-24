import OMAStatements.S_mo_361304
import Mathlib
-- Credit: @pankajarm

namespace OMA.X118W4B

open MeasureTheory

abbrev P2 := ℝ × ℝ

lemma ibp2 (h f : P2 → ℂ) (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (v : P2) :
    ∫ x, h x * fderiv ℝ (fun q => fderiv ℝ f q v) x v =
      ∫ x, fderiv ℝ (fun q => fderiv ℝ h q v) x v * f x := by
  have hf1 : ContDiff ℝ 1 (fun q => fderiv ℝ f q v) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hh1 : ContDiff ℝ 1 (fun q => fderiv ℝ h q v) :=
    (hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have cf2 : Continuous (fun x => fderiv ℝ (fun q => fderiv ℝ f q v) x v) :=
    (hf1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have ch2 : Continuous (fun x => fderiv ℝ (fun q => fderiv ℝ h q v) x v) :=
    (hh1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have cf1 := hf1.continuous
  have ch1 := hh1.continuous
  have sf1 : HasCompactSupport (fun q => fderiv ℝ f q v) := hc.fderiv_apply (𝕜 := ℝ) v
  have sf2 : HasCompactSupport (fun x => fderiv ℝ (fun q => fderiv ℝ f q v) x v) :=
    sf1.fderiv_apply (𝕜 := ℝ) v
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)]
  · have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun q => fderiv ℝ h q v) (g := f) (v := v) ?_ ?_ ?_ ?_ ?_
    · rw [this, neg_neg]
    · exact (ch2.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left
    · exact (ch1.mul (hf.continuous_fderiv (by norm_num) |>.clm_apply continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v).mul_left
    · exact (ch1.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left
    · intro x _; exact (hh1.differentiable (by norm_num)) x
    · intro x _; exact (hf.differentiable (by norm_num)) x
  · exact (ch1.mul cf1).integrable_of_hasCompactSupport sf1.mul_left
  · exact (hh.continuous.mul cf2).integrable_of_hasCompactSupport sf2.mul_left
  · exact (hh.continuous.mul cf1).integrable_of_hasCompactSupport sf1.mul_left
  · intro x _; exact (hh.differentiable (by norm_num)) x
  · intro x _; exact (hf1.differentiable (by norm_num)) x


lemma dir1 (G : P2 → ℂ) (x : P2) (hG : DifferentiableAt ℝ G x) (c : ℂ)
    (hc : HasDerivAt (fun t : ℝ => G (x.1 + t, x.2)) c 0) : fderiv ℝ G x (1, 0) = c := by
  rw [← hG.lineDeriv_eq_fderiv]
  unfold lineDeriv
  convert hc.deriv using 2
  funext t; congr 1; ext <;> simp

lemma dir2 (G : P2 → ℂ) (x : P2) (hG : DifferentiableAt ℝ G x) (c : ℂ)
    (hc : HasDerivAt (fun t : ℝ => G (x.1, x.2 + t)) c 0) : fderiv ℝ G x (0, 1) = c := by
  rw [← hG.lineDeriv_eq_fderiv]
  unfold lineDeriv
  convert hc.deriv using 2
  funext t; congr 1; ext <;> simp

noncomputable def Lε (ε : ℝ) (q : P2) : ℂ := (Real.log (q.1 ^ 2 + q.2 ^ 2 + ε ^ 2) : ℂ)

lemma Qpos {ε : ℝ} (hε : ε ≠ 0) (a b : ℝ) : 0 < a ^ 2 + b ^ 2 + ε ^ 2 := by positivity

lemma Lε_contDiff {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ 2 (Lε ε) := by
  have h1 : ContDiff ℝ 2 (fun q : P2 => Real.log (q.1 ^ 2 + q.2 ^ 2 + ε ^ 2)) :=
    (by fun_prop : ContDiff ℝ 2 (fun q : P2 => q.1 ^ 2 + q.2 ^ 2 + ε ^ 2)).log
      (fun q => (Qpos hε q.1 q.2).ne')
  exact Complex.ofRealCLM.contDiff.comp h1

lemma Lε_d1 {ε : ℝ} (hε : ε ≠ 0) :
    (fun q => fderiv ℝ (Lε ε) q (1, 0)) = fun q : P2 => ((2 * q.1 / (q.1 ^ 2 + q.2 ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
  funext q
  apply dir1 _ _ ((Lε_contDiff hε).differentiable (by norm_num) q)
  have h1 : HasDerivAt (fun t : ℝ => (q.1 + t) ^ 2 + q.2 ^ 2 + ε ^ 2) (2 * (q.1 + 0) ^ 1 * 1) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_add q.1).pow 2
    simpa using (this.add_const (q.2 ^ 2)).add_const (ε ^ 2)
  have h2 := (h1.log (by simpa using (Qpos hε q.1 q.2).ne')).ofReal_comp
  convert h2 using 2
  all_goals first | rfl | simp

lemma Lε_d2 {ε : ℝ} (hε : ε ≠ 0) :
    (fun q => fderiv ℝ (Lε ε) q (0, 1)) = fun q : P2 => ((2 * q.2 / (q.1 ^ 2 + q.2 ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
  funext q
  apply dir2 _ _ ((Lε_contDiff hε).differentiable (by norm_num) q)
  have h1 : HasDerivAt (fun t : ℝ => q.1 ^ 2 + (q.2 + t) ^ 2 + ε ^ 2) (2 * (q.2 + 0) ^ 1 * 1) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_add q.2).pow 2
    simpa using ((this.const_add (q.1 ^ 2)).add_const (ε ^ 2))
  have h2 := (h1.log (by simpa using (Qpos hε q.1 q.2).ne')).ofReal_comp
  convert h2 using 2
  all_goals first | rfl | simp


lemma lapl {ε : ℝ} (hε : ε ≠ 0) (x : P2) :
    fderiv ℝ (fun q => fderiv ℝ (Lε ε) q (1, 0)) x (1, 0) +
      fderiv ℝ (fun q => fderiv ℝ (Lε ε) q (0, 1)) x (0, 1) =
      ((4 * ε ^ 2 / (x.1 ^ 2 + x.2 ^ 2 + ε ^ 2) ^ 2 : ℝ) : ℂ) := by
  rw [Lε_d1 hε, Lε_d2 hε]
  have hQ := (Qpos hε x.1 x.2).ne'
  have D1 : DifferentiableAt ℝ (fun q : P2 => ((2 * q.1 / (q.1 ^ 2 + q.2 ^ 2 + ε ^ 2) : ℝ) : ℂ)) x := by
    have : DifferentiableAt ℝ (fun q : P2 => (2 * q.1 / (q.1 ^ 2 + q.2 ^ 2 + ε ^ 2) : ℝ)) x :=
      by fun_prop (disch := exact hQ)
    exact (Complex.ofRealCLM.differentiableAt).comp x this
  have D2 : DifferentiableAt ℝ (fun q : P2 => ((2 * q.2 / (q.1 ^ 2 + q.2 ^ 2 + ε ^ 2) : ℝ) : ℂ)) x := by
    have : DifferentiableAt ℝ (fun q : P2 => (2 * q.2 / (q.1 ^ 2 + q.2 ^ 2 + ε ^ 2) : ℝ)) x :=
      by fun_prop (disch := exact hQ)
    exact (Complex.ofRealCLM.differentiableAt).comp x this
  have h1 : HasDerivAt (fun t : ℝ => (x.1 + t) ^ 2 + x.2 ^ 2 + ε ^ 2) (2 * (x.1 + 0) ^ 1 * 1) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_add x.1).pow 2
    simpa using (this.add_const (x.2 ^ 2)).add_const (ε ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => x.1 ^ 2 + (x.2 + t) ^ 2 + ε ^ 2) (2 * (x.2 + 0) ^ 1 * 1) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_add x.2).pow 2
    simpa using ((this.const_add (x.1 ^ 2)).add_const (ε ^ 2))
  have n1 : HasDerivAt (fun t : ℝ => 2 * (x.1 + t)) (2 * 1) 0 :=
    ((hasDerivAt_id (0:ℝ)).const_add x.1).const_mul 2
  have n2 : HasDerivAt (fun t : ℝ => 2 * (x.2 + t)) (2 * 1) 0 :=
    ((hasDerivAt_id (0:ℝ)).const_add x.2).const_mul 2
  have k1 := (n1.div h1 (by simpa using hQ)).ofReal_comp
  have k2 := (n2.div h2 (by simpa using hQ)).ofReal_comp
  rw [dir1 _ _ D1 _ k1, dir2 _ _ D2 _ k2]
  push_cast
  simp only [add_zero, pow_one, mul_one]
  field_simp
  ring


lemma stepA {ε : ℝ} (hε : ε ≠ 0) (f : P2 → ℂ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∫ x, Lε ε x * ((1 / 4 : ℂ) * (fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) x (1, 0) +
        fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) x (0, 1))) =
      ∫ x, ((ε ^ 2 / (x.1 ^ 2 + x.2 ^ 2 + ε ^ 2) ^ 2 : ℝ) : ℂ) * f x := by
  have hL := Lε_contDiff hε
  have cont2 : ∀ v : P2, Continuous (fun x => fderiv ℝ (fun q => fderiv ℝ f q v) x v) := by
    intro v
    have hf1 : ContDiff ℝ 1 (fun q => fderiv ℝ f q v) :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact (hf1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have supp2 : ∀ v : P2, HasCompactSupport (fun x => fderiv ℝ (fun q => fderiv ℝ f q v) x v) :=
    fun v => (hc.fderiv_apply (𝕜 := ℝ) v).fderiv_apply (𝕜 := ℝ) v
  have i1 : ∀ v : P2, Integrable (fun x => Lε ε x * fderiv ℝ (fun q => fderiv ℝ f q v) x v) := fun v =>
    (hL.continuous.mul (cont2 v)).integrable_of_hasCompactSupport (supp2 v).mul_left
  have e1 : ∀ x, Lε ε x * ((1 / 4 : ℂ) * (fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) x (1, 0) +
        fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) x (0, 1))) =
      (1 / 4 : ℂ) * (Lε ε x * fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) x (1, 0) +
        Lε ε x * fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) x (0, 1)) := fun x => by ring
  simp_rw [e1]
  rw [integral_const_mul, integral_add (i1 _) (i1 _), ibp2 _ _ hL hf hc, ibp2 _ _ hL hf hc]
  have hL1 : ContDiff ℝ 1 (fun q => fderiv ℝ (Lε ε) q (1, 0)) :=
    (hL.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hL2 : ContDiff ℝ 1 (fun q => fderiv ℝ (Lε ε) q (0, 1)) :=
    (hL.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [← integral_add, ← integral_const_mul]
  · congr 1
    funext x
    rw [← add_mul, lapl hε x]
    push_cast
    ring
  · exact (((hL1.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
      hf.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (((hL2.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
      hf.continuous).integrable_of_hasCompactSupport hc.mul_left


lemma radial_half : ∫ r in Set.Ioi (0:ℝ), r * ((1 + r ^ 2) ^ 2)⁻¹ = 1 / 2 := by
  have hderiv : ∀ x ∈ Set.Ici (0:ℝ), HasDerivAt (fun r : ℝ => -(1 / 2) * (1 + r ^ 2)⁻¹)
      (x * ((1 + x ^ 2) ^ 2)⁻¹) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add 1)
    have h2 : HasDerivAt (fun r : ℝ => -(1 / 2) * (1 + r ^ 2)⁻¹)
        (-(1 / 2) * (-(2 * x) / (1 + x ^ 2) ^ 2)) x :=
      (h1.inv (by positivity)).const_mul (-(1 / 2 : ℝ))
    convert h2 using 1
    field_simp
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun x hx => by
      have : (0:ℝ) < x := hx
      positivity) (l := 0)]
  · norm_num
  · have : Filter.Tendsto (fun r : ℝ => (1 + r ^ 2)⁻¹) Filter.atTop (nhds 0) := by
      apply Filter.Tendsto.inv_tendsto_atTop
      apply Filter.tendsto_atTop_add_const_left
      exact Filter.tendsto_pow_atTop (by norm_num)
    simpa using this.const_mul (-(1 / 2 : ℝ))

lemma kernel_val : ∫ y : P2, ((1 + y.1 ^ 2 + y.2 ^ 2) ^ 2)⁻¹ = Real.pi := by
  rw [← integral_comp_polarCoord_symm]
  have e : ∀ p : P2, p.1 • ((1 + (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) ^ 2)⁻¹ =
      p.1 * ((1 + p.1 ^ 2) ^ 2)⁻¹ * (fun _ : ℝ => (1:ℝ)) p.2 := by
    intro p
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
    congr 3
    have := Real.cos_sq_add_sin_sq p.2
    linear_combination p.1 ^ 2 * this
  simp_rw [e]
  rw [show polarCoord.target = Set.Ioi (0:ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun r : ℝ => r * ((1 + r ^ 2) ^ 2)⁻¹)
    (fun _ : ℝ => (1:ℝ)), radial_half]
  simp only [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioo]
  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring


lemma kernel_int : Integrable (fun y : P2 => ((1 + y.1 ^ 2 + y.2 ^ 2) ^ 2)⁻¹) :=
  Integrable.of_integral_ne_zero (by rw [kernel_val]; exact Real.pi_ne_zero)

lemma rescale {ε : ℝ} (hε : 0 < ε) (f : P2 → ℂ) :
    ∫ x, ((ε ^ 2 / (x.1 ^ 2 + x.2 ^ 2 + ε ^ 2) ^ 2 : ℝ) : ℂ) * f x =
      ∫ y : P2, ((((1 + y.1 ^ 2 + y.2 ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) * f (ε • y) := by
  have h := Measure.integral_comp_smul (μ := (volume : Measure P2))
    (fun x : P2 => ((ε ^ 2 / (x.1 ^ 2 + x.2 ^ 2 + ε ^ 2) ^ 2 : ℝ) : ℂ) * f x) ε
  have hfr : Module.finrank ℝ P2 = 2 := by simp
  rw [hfr] at h
  have e : ∀ y : P2, ((((1 + y.1 ^ 2 + y.2 ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) * f (ε • y) =
      ((ε ^ 2 : ℝ) : ℂ) * ((((ε ^ 2 / ((ε • y).1 ^ 2 + (ε • y).2 ^ 2 + ε ^ 2) ^ 2 : ℝ) : ℂ)) * f (ε • y)) := by
    intro y
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have : (0:ℝ) < 1 + y.1 ^ 2 + y.2 ^ 2 := by positivity
    field_simp
    ring
  simp_rw [e]
  rw [integral_const_mul, h]
  rw [abs_of_pos (by positivity), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

lemma stepB (f : P2 → ℂ) (hcont : Continuous f) (hc : HasCompactSupport f) :
    Filter.Tendsto (fun n : ℕ => ∫ x, (((1 / ((n:ℝ) + 1)) ^ 2 /
        (x.1 ^ 2 + x.2 ^ 2 + (1 / ((n:ℝ) + 1)) ^ 2) ^ 2 : ℝ) : ℂ) * f x)
      Filter.atTop (nhds ((Real.pi : ℂ) * f (0, 0))) := by
  have hεpos : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n => by positivity
  simp_rw [rescale (hεpos _)]
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hc
  have hlim : (Real.pi : ℂ) * f (0, 0) =
      ∫ y : P2, ((((1 + y.1 ^ 2 + y.2 ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) * f (0, 0) := by
    rw [integral_mul_const, integral_complex_ofReal, kernel_val]
  rw [hlim]
  apply tendsto_integral_of_dominated_convergence (fun y : P2 => C * ((1 + y.1 ^ 2 + y.2 ^ 2) ^ 2)⁻¹)
  · intro n
    exact (((Complex.continuous_ofReal.comp (by fun_prop (disch := intro y; positivity) :
      Continuous (fun y : P2 => ((1 + y.1 ^ 2 + y.2 ^ 2) ^ 2)⁻¹))).mul
      (hcont.comp (continuous_const_smul _)))).aestronglyMeasurable
  · exact kernel_int.const_mul C
  · intro n
    refine Filter.Eventually.of_forall (fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
  · refine Filter.Eventually.of_forall (fun y => ?_)
    apply Filter.Tendsto.const_mul
    have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Filter.Tendsto (fun n : ℕ => (1 / ((n:ℝ) + 1)) • y) Filter.atTop (nhds ((0:ℝ) • y)) :=
      h0.smul_const y
    rw [zero_smul] at h1
    exact (hcont.tendsto _).comp h1


lemma ae_fst_ne : ∀ᵐ x : P2, x.1 ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have : {a : P2 | a.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by ext a; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

lemma log_bound {ε r : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 < r) :
    |Real.log (r + ε ^ 2)| ≤ |Real.log r| + Real.log (1 + r) := by
  have h1 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  by_cases h : 1 ≤ r + ε ^ 2
  · have h2 : 0 ≤ Real.log (r + ε ^ 2) := Real.log_nonneg h
    have h3 : Real.log (r + ε ^ 2) ≤ Real.log (1 + r) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [abs_of_nonneg h2]
    linarith [abs_nonneg (Real.log r)]
  · push Not at h
    have h2 : Real.log (r + ε ^ 2) < 0 := Real.log_neg (by positivity) h
    have h3 : Real.log r ≤ Real.log (r + ε ^ 2) := Real.log_le_log hr (by nlinarith)
    rw [abs_of_neg h2]
    linarith [neg_abs_le (Real.log r)]

lemma log_bound0 {a b : ℝ} (ha : a ≠ 0) :
    |Real.log (a ^ 2 + b ^ 2)| ≤ |Real.log (a ^ 2)| + Real.log (1 + (a ^ 2 + b ^ 2)) := by
  have hr : 0 < a ^ 2 + b ^ 2 := by positivity
  have h1 : 0 ≤ Real.log (1 + (a ^ 2 + b ^ 2)) := Real.log_nonneg (by linarith)
  by_cases h : 1 ≤ a ^ 2 + b ^ 2
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have := Real.log_le_log hr (show a ^ 2 + b ^ 2 ≤ 1 + (a ^ 2 + b ^ 2) by linarith)
    linarith [abs_nonneg (Real.log (a ^ 2))]
  · push Not at h
    rw [abs_of_neg (Real.log_neg hr h)]
    have := Real.log_le_log (by positivity) (show a ^ 2 ≤ a ^ 2 + b ^ 2 by nlinarith)
    linarith [neg_abs_le (Real.log (a ^ 2))]

lemma log_sq_integrableOn (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun t : ℝ => |Real.log (t ^ 2)|) (Set.Icc (-R) R) := by
  have h := (intervalIntegral.intervalIntegrable_log' (a := -R) (b := R))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at h
  have h2 : IntegrableOn (fun t : ℝ => 2 * ‖Real.log t‖) (Set.Icc (-R) R) := h.norm.const_mul 2
  refine IntegrableOn.congr_fun h2 (fun t _ => ?_) measurableSet_Icc
  simp only [Real.norm_eq_abs, Real.log_pow, Nat.cast_ofNat, abs_mul, abs_two]

lemma logr_mul_integrable (g : P2 → ℂ) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x : P2 => |Real.log (x.1 ^ 2 + x.2 ^ 2)| * ‖g x‖) := by
  obtain ⟨G0, hG0⟩ := hg.bounded_above_of_compact_support hc
  obtain ⟨R0, hR0⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R, hR⟩ : ∃ R, R = max R0 0 := ⟨_, rfl⟩
  have hRpos : 0 ≤ R := hR ▸ le_max_right _ _
  have hsub : tsupport g ⊆ Metric.closedBall 0 R :=
    hR0.trans (Metric.closedBall_subset_closedBall (hR ▸ le_max_left _ _))
  have hzero : ∀ x : P2, (x.1 ∉ Set.Icc (-R) R ∨ x.2 ∉ Set.Icc (-R) R) → g x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    have := hsub hxs
    rw [mem_closedBall_zero_iff, Prod.norm_def] at this
    have h1 : |x.1| ≤ R := le_trans (le_max_left _ _) this
    have h2 : |x.2| ≤ R := le_trans (le_max_right _ _) this
    rcases hx with hx | hx
    · exact hx (abs_le.mp h1)
    · exact hx (abs_le.mp h2)
  set F1 : ℝ → ℝ := Set.indicator (Set.Icc (-R) R) (fun t => G0 * |Real.log (t ^ 2)|) with hF1
  set F2 : ℝ → ℝ := Set.indicator (Set.Icc (-R) R) (fun _ => 1) with hF2
  have i1 : Integrable F1 := by
    have : IntegrableOn (fun t : ℝ => G0 * |Real.log (t ^ 2)|) (Set.Icc (-R) R) :=
      (log_sq_integrableOn R hRpos).const_mul G0
    exact IntegrableOn.integrable_indicator this measurableSet_Icc
  have i2 : Integrable F2 := by
    have : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Icc (-R) R) := integrableOn_const (by simp [Real.volume_Icc])
    exact IntegrableOn.integrable_indicator this measurableSet_Icc
  have i3 : Integrable (fun x : P2 => F1 x.1 * F2 x.2) := by
    rw [Measure.volume_eq_prod]; exact i1.mul_prod i2
  have i4 : Integrable (fun x : P2 => Real.log (1 + (x.1 ^ 2 + x.2 ^ 2)) * ‖g x‖) := by
    have hc1 : Continuous (fun x : P2 => Real.log (1 + (x.1 ^ 2 + x.2 ^ 2))) :=
      by fun_prop (disch := intro x; positivity)
    exact (hc1.mul hg.norm).integrable_of_hasCompactSupport hc.norm.mul_left
  refine (i3.add i4).mono' ?_ ?_
  · have m1 : Measurable (fun x : P2 => Real.log (x.1 ^ 2 + x.2 ^ 2)) :=
      Real.measurable_log.comp (by fun_prop)
    exact ((continuous_abs.measurable.comp m1).mul hg.norm.measurable).aestronglyMeasurable
  · filter_upwards [ae_fst_ne] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hb := log_bound0 (b := x.2) hx
    have hg0 : 0 ≤ ‖g x‖ := norm_nonneg _
    have key : |Real.log (x.1 ^ 2)| * ‖g x‖ ≤ F1 x.1 * F2 x.2 := by
      by_cases hin : x.1 ∈ Set.Icc (-R) R ∧ x.2 ∈ Set.Icc (-R) R
      · rw [hF1, hF2, Set.indicator_of_mem hin.1, Set.indicator_of_mem hin.2, mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_right (hG0 x) (abs_nonneg _)
      · rw [not_and_or] at hin
        rw [hzero x hin, norm_zero, mul_zero]
        have : 0 ≤ F1 x.1 := by
          rw [hF1]; apply Set.indicator_nonneg; intro t _
          exact mul_nonneg ((norm_nonneg _).trans (hG0 0)) (abs_nonneg _)
        have : 0 ≤ F2 x.2 := by rw [hF2]; apply Set.indicator_nonneg; intro t _; norm_num
        positivity
    calc |Real.log (x.1 ^ 2 + x.2 ^ 2)| * ‖g x‖
        ≤ (|Real.log (x.1 ^ 2)| + Real.log (1 + (x.1 ^ 2 + x.2 ^ 2))) * ‖g x‖ :=
          mul_le_mul_of_nonneg_right hb hg0
      _ = |Real.log (x.1 ^ 2)| * ‖g x‖ + Real.log (1 + (x.1 ^ 2 + x.2 ^ 2)) * ‖g x‖ := by ring
      _ ≤ _ := by simp only [Pi.add_apply]; linarith


lemma stepC (g : P2 → ℂ) (hg : Continuous g) (hc : HasCompactSupport g) :
    Filter.Tendsto (fun n : ℕ => ∫ x, Lε (1 / ((n:ℝ) + 1)) x * g x) Filter.atTop
      (nhds (∫ x : P2, (Real.log (x.1 ^ 2 + x.2 ^ 2) : ℂ) * g x)) := by
  have hεpos : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n => by positivity
  have hε1 : ∀ n : ℕ, 1 / ((n:ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply tendsto_integral_of_dominated_convergence
    (fun x : P2 => |Real.log (x.1 ^ 2 + x.2 ^ 2)| * ‖g x‖ + Real.log (1 + (x.1 ^ 2 + x.2 ^ 2)) * ‖g x‖)
  · intro n
    exact ((Lε_contDiff (hεpos n).ne').continuous.mul hg).aestronglyMeasurable
  · have hc1 : Continuous (fun x : P2 => Real.log (1 + (x.1 ^ 2 + x.2 ^ 2))) :=
      by fun_prop (disch := intro x; positivity)
    exact (logr_mul_integrable g hg hc).add
      ((hc1.mul hg.norm).integrable_of_hasCompactSupport hc.norm.mul_left)
  · intro n
    filter_upwards [ae_fst_ne] with x hx
    have hr : 0 < x.1 ^ 2 + x.2 ^ 2 := by positivity
    rw [norm_mul, Lε, Complex.norm_real, Real.norm_eq_abs, ← add_mul]
    exact mul_le_mul_of_nonneg_right (log_bound (hεpos n) (hε1 n) hr) (norm_nonneg _)
  · filter_upwards [ae_fst_ne] with x hx
    have hr : 0 < x.1 ^ 2 + x.2 ^ 2 := by positivity
    apply Filter.Tendsto.mul_const
    unfold Lε
    apply (Complex.continuous_ofReal.tendsto _).comp
    apply (Real.continuousAt_log hr.ne').tendsto.comp
    have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := (h0.pow 2).const_add (x.1 ^ 2 + x.2 ^ 2)
    simpa using this

theorem solves : ∀ f : ℝ × ℝ → ℂ, (∀ k : ℕ, ContDiff ℝ k f) → HasCompactSupport f →
    ∫ p : ℝ × ℝ, (Real.log (p.1 ^ 2 + p.2 ^ 2) : ℂ) *
      ((1 / 4 : ℂ) * (fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (1, 0) +
        fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (0, 1))) = (Real.pi : ℂ) * f (0, 0) := by
  intro f hf hc
  have hf2 : ContDiff ℝ 2 f := hf 2
  have cont2 : ∀ v : P2, Continuous (fun x => fderiv ℝ (fun q => fderiv ℝ f q v) x v) := by
    intro v
    have hf1 : ContDiff ℝ 1 (fun q => fderiv ℝ f q v) :=
      (hf2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact (hf1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have supp2 : ∀ v : P2, HasCompactSupport (fun x => fderiv ℝ (fun q => fderiv ℝ f q v) x v) :=
    fun v => (hc.fderiv_apply (𝕜 := ℝ) v).fderiv_apply (𝕜 := ℝ) v
  have hgc : Continuous (fun x : P2 => (1 / 4 : ℂ) * (fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) x (1, 0) +
        fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) x (0, 1))) :=
    continuous_const.mul ((cont2 _).add (cont2 _))
  have hgs : HasCompactSupport (fun x : P2 => (1 / 4 : ℂ) * (fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) x (1, 0) +
        fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) x (0, 1))) :=
    ((supp2 _).add (supp2 _)).mul_left
  have hC := stepC _ hgc hgs
  have hB := stepB f hf2.continuous hc
  have heq : (fun n : ℕ => ∫ x, Lε (1 / ((n:ℝ) + 1)) x * ((1 / 4 : ℂ) *
      (fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) x (1, 0) +
        fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) x (0, 1)))) =
      (fun n : ℕ => ∫ x, (((1 / ((n:ℝ) + 1)) ^ 2 /
        (x.1 ^ 2 + x.2 ^ 2 + (1 / ((n:ℝ) + 1)) ^ 2) ^ 2 : ℝ) : ℂ) * f x) := by
    funext n
    exact stepA (by positivity) f hf2 hc
  rw [heq] at hC
  exact tendsto_nhds_unique hC hB

end OMA.X118W4B

theorem OMA.solution : type_of% @OMA.S_mo_361304.main := OMA.X118W4B.solves

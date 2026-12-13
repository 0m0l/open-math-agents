import OMAStatements.S_mo_416500
/- References:
   Boby, Gaussian characterization by an identity for the moment generating function, 2022, https://mathoverflow.net/questions/416500
   Gérard Letac, Lutz Mattner, and Mauro Piccioni, The median of an exponential family and the normal law, 2018, https://arxiv.org/abs/1708.03789
   Jacques Deny, Sur l’équation de convolution μ = μ ∗ σ, 1960, http://www.numdam.org/article/SBCD_1959-1960__4__A5_0.pdf
   proofs/mo-271503.lean, the standard normal CDF as a density integral.
-/

-- Problem: mo-416500 (statement written in this run, statements/mo-416500.lean)
-- Credit: @julianibarz

open MeasureTheory ProbabilityTheory Set Real Filter
open OMA.S_mo_416500
open scoped ENNReal

namespace MO416500

private noncomputable def normalC : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

private lemma normalC_pos : 0 < normalC := by
  unfold normalC
  positivity

private lemma pdf_formula (x : ℝ) :
    gaussianPDFReal 0 1 x = normalC * exp (-(x ^ 2) / 2) := by
  simp [normalC, gaussianPDFReal]

private lemma phi_integral (x : ℝ) :
    Phi x = ∫ t in Iic x, gaussianPDFReal 0 1 t := by
  rw [Phi, cdf_eq_real, Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

private lemma phi_zero : Phi 0 = 1 / 2 := by
  let γ := gaussianReal 0 1
  have hneg : Measure.map (fun x : ℝ => -x) γ = γ := by
    simpa [γ] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hhalf : γ (Ici 0) = γ (Iic 0) := by
    have h := congrArg (fun ν : Measure ℝ => ν (Iic 0)) hneg
    rw [Measure.map_apply measurable_neg measurableSet_Iic] at h
    convert h using 2
    ext x
    simp
  have hz : γ ({0} : Set ℝ) = 0 := by
    change gaussianReal 0 1 ({0} : Set ℝ) = 0
    rw [gaussianReal_apply_eq_integral _ one_ne_zero]
    simp
  have hzero : γ (Ioi 0) = γ (Ici 0) := by
    have hsets : Ioi (0 : ℝ) ∪ {0} = Ici 0 := by
      ext x
      simp only [mem_union, mem_Ioi, mem_singleton_iff, mem_Ici]
      constructor
      · rintro (h | h) <;> linarith
      · intro h
        rcases lt_or_eq_of_le h with hh | hh
        · exact Or.inl hh
        · exact Or.inr hh.symm
    rw [← hsets, measure_union _ (measurableSet_singleton _), hz, add_zero]
    exact disjoint_left.mpr (by intro x hx he; exact (ne_of_gt hx) he)
  have hu : γ (Iic 0) + γ (Iic 0) = 1 := by
    have hright := hzero.trans hhalf
    calc
      _ = γ (Iic 0) + γ (Ioi 0) := congrArg (γ (Iic 0) + ·) hright.symm
      _ = 1 := by
        rw [← measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi,
          measure_univ]
  rw [Phi, cdf_eq_real]
  change (γ (Iic 0)).toReal = _
  have h := congrArg ENNReal.toReal hu
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h
  linarith

private lemma phi_sub_half (x : ℝ) :
    Phi x - 1 / 2 = normalC * ∫ t in (0 : ℝ)..x, exp (-(t ^ 2) / 2) := by
  rw [← phi_zero, phi_integral x, phi_integral 0]
  have hi := integrable_gaussianPDFReal 0 1
  rw [intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  simp_rw [pdf_formula]
  rw [intervalIntegral.integral_const_mul]

private lemma phi_kernel (a u : ℝ) (hu : u ≠ 0) :
    2 * Phi (a * u) - 1 =
      (2 * normalC) * (u * ∫ v in (0 : ℝ)..a, exp (-(v * u) ^ 2 / 2)) := by
  rw [show 2 * Phi (a * u) - 1 = 2 * (Phi (a * u) - 1 / 2) by ring, phi_sub_half]
  rw [intervalIntegral.integral_comp_mul_right
    (fun t : ℝ => exp (-(t ^ 2) / 2)) hu, zero_mul, smul_eq_mul]
  field_simp

private lemma phi_hasDerivAt (x : ℝ) :
    HasDerivAt Phi (normalC * exp (-(x ^ 2) / 2)) x := by
  have hC : Continuous (fun t : ℝ => exp (-(t ^ 2) / 2)) := by fun_prop
  have hEq : Phi = fun z => 1 / 2 + normalC * ∫ t in (0 : ℝ)..z, exp (-(t ^ 2) / 2) := by
    funext z
    linarith [phi_sub_half z]
  rw [hEq]
  exact ((intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable _ _)
    hC.stronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt).const_mul _).const_add _

private noncomputable def gauss (b u : ℝ) : ℝ := exp (-b * u ^ 2 / 2)

private lemma gauss_pos (b u : ℝ) : 0 < gauss b u := exp_pos _

private lemma gauss_deriv (b u : ℝ) : HasDerivAt (gauss b) ((-b * u) * gauss b u) u := by
  apply (((((hasDerivAt_id u).pow 2).const_mul (-b)).div_const 2).exp).congr_deriv
  change gauss b u * (-b * ((2 : ℝ) * u ^ (2 - 1) * 1) / 2) = -b * u * gauss b u
  norm_num
  ring

/-- A positive primitive of the signed normal CDF kernel, up to a constant factor. -/
private noncomputable def primitive (a u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..a, (a + v ^ 2)⁻¹ * gauss (a + v ^ 2) u

private lemma primitive_deriv (a u : ℝ) (ha : 0 < a) :
    HasDerivAt (primitive a)
      (-(2 * normalC)⁻¹ * (gauss a u * (2 * Phi (a * u) - 1))) u := by
  let ν := volume.restrict (Ioc (0 : ℝ) a)
  let F := fun (z v : ℝ) => (a + v ^ 2)⁻¹ * gauss (a + v ^ 2) z
  let D := fun (z v : ℝ) => -z * gauss (a + v ^ 2) z
  have cF (z : ℝ) : Continuous (F z) := by
    unfold F gauss
    fun_prop (disch := intro v; positivity)
  have cD (z : ℝ) : Continuous (D z) := by
    unfold D gauss
    fun_prop
  have hder (v z : ℝ) : HasDerivAt (fun z => F z v) (D z v) z := by
    apply ((gauss_deriv (a + v ^ 2) z).const_mul (a + v ^ 2)⁻¹).congr_deriv
    dsimp only [D]
    have hv : a + v ^ 2 ≠ 0 := by positivity
    field_simp
  have hBound : ∀ᵐ v ∂ν, ∀ z ∈ Metric.ball u 1, ‖D z v‖ ≤ ‖u‖ + 1 := by
    filter_upwards with v z hz
    have hz' : ‖z‖ ≤ ‖u‖ + 1 := by
      have hd : ‖z - u‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact (norm_le_norm_sub_add z u).trans (by linarith)
    rw [show D z v = -z * gauss (a + v ^ 2) z from rfl, norm_mul, norm_neg]
    have hg : ‖gauss (a + v ^ 2) z‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (gauss_pos _ _).le, gauss, exp_le_one_iff]
      have hz2 : 0 ≤ (a + v ^ 2) * z ^ 2 := by positivity
      linarith
    exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans hz'
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := F) (F' := D) (bound := fun _ => ‖u‖ + 1)
    (Metric.ball_mem_nhds u zero_lt_one)
    (Filter.Eventually.of_forall (fun z => (cF z).aestronglyMeasurable))
    ((cF u).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (cD u).aestronglyMeasurable hBound (integrable_const _)
    (Filter.Eventually.of_forall (fun v z _ => hder v z))).2
  simp_rw [ν, F, D, ← intervalIntegral.integral_of_le ha.le] at h
  apply h.congr_deriv
  have he (v : ℝ) : -u * gauss (a + v ^ 2) u =
      (-u * gauss a u) * exp (-(v * u) ^ 2 / 2) := by
    unfold gauss
    rw [show -(a + v ^ 2) * u ^ 2 / 2 =
      -a * u ^ 2 / 2 + -(v * u) ^ 2 / 2 by ring, exp_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  by_cases hu : u = 0
  · subst u
    norm_num [phi_zero]
  · rw [phi_kernel a u hu]
    have hc := normalC_pos.ne'
    field_simp

private lemma gauss_le_of_le {b d : ℝ} (h : b ≤ d) (u : ℝ) :
    gauss d u ≤ gauss b u := by
  unfold gauss
  apply exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg u)]

private lemma primitive_bounds {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (a * (a + a ^ 2)⁻¹) * gauss (a + a ^ 2) u ≤ primitive a u ∧
      primitive a u ≤ gauss a u := by
  unfold primitive
  let K := fun v : ℝ => (a + v ^ 2)⁻¹ * gauss (a + v ^ 2) u
  have hK : Continuous K := by
    unfold K gauss
    fun_prop (disch := intro; positivity)
  have hL : (∫ _ in (0 : ℝ)..a, (a + a ^ 2)⁻¹ * gauss (a + a ^ 2) u)
      ≤ ∫ v in (0 : ℝ)..a, K v := by
    apply intervalIntegral.integral_mono_on ha.le intervalIntegrable_const
      (hK.intervalIntegrable _ _)
    intro v hv
    have h1 : a + v ^ 2 ≤ a + a ^ 2 := by
      have hv' : 0 ≤ v ∧ v ≤ a := hv
      nlinarith [mul_nonneg (sub_nonneg.mpr hv'.2) (show 0 ≤ a + v by linarith)]
    exact mul_le_mul (inv_anti₀ (by positivity) h1) (gauss_le_of_le h1 u)
      (gauss_pos _ _).le (by positivity)
  have hU : (∫ v in (0 : ℝ)..a, K v)
      ≤ ∫ _ in (0 : ℝ)..a, a⁻¹ * gauss a u := by
    apply intervalIntegral.integral_mono_on ha.le (hK.intervalIntegrable _ _)
      intervalIntegrable_const
    intro v _
    have h1 : a ≤ a + v ^ 2 := le_add_of_nonneg_right (sq_nonneg v)
    exact mul_le_mul (inv_anti₀ ha h1) (gauss_le_of_le h1 u) (gauss_pos _ _).le
      (inv_nonneg.mpr ha.le)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc] at hL
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ ha.ne', one_mul] at hU
  exact ⟨hL, hU⟩

private lemma exp_gauss_eq (a t x : ℝ) :
    exp (a * x ^ 2 / 2) * gauss a (x - t) = exp (-a * t ^ 2 / 2) * exp ((a * t) * x) := by
  rw [gauss, ← exp_add, ← exp_add]
  congr 1
  ring

private lemma exp_bound {a s t x : ℝ} (ha : 0 < a) (ht : t ∈ Metric.ball s 1) :
    exp ((a * t) * x) ≤ exp ((a * (s - 1)) * x) + exp ((a * (s + 1)) * x) := by
  have hab : |t - s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  obtain ⟨hl, hu⟩ := abs_lt.mp hab
  by_cases hx : 0 ≤ x
  · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) ha.le) hx)).trans (le_add_of_nonneg_left (exp_pos _).le)
  · exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_right
      (mul_le_mul_of_nonneg_left (by linarith) ha.le) (le_of_not_ge hx))).trans
        (le_add_of_nonneg_right (exp_pos _).le)

private lemma phi_sign_bound (x : ℝ) : ‖2 * Phi x - 1‖ ≤ 1 := by
  have h0 : 0 ≤ Phi x := cdf_nonneg _ _
  have h1 : Phi x ≤ 1 := cdf_le_one _ _
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private lemma primitive_convolution_constant (a : ℝ) (ha : 0 < a) (μ : Measure ℝ)
    (hint : ∀ t : ℝ, Integrable (fun x => exp (t * x)) μ)
    (heq : ∀ t : ℝ, ∫ x, exp (t * x) ∂μ = 2 * ∫ x, exp (t * x) * Phi (a * x - t) ∂μ) :
    ∀ t : ℝ, (∫ x, exp (a * x ^ 2 / 2) * primitive a (x - t) ∂μ) =
      ∫ x, exp (a * x ^ 2 / 2) * primitive a x ∂μ := by
  let F := fun (t x : ℝ) => exp (a * x ^ 2 / 2) * primitive a (x - t)
  let D := fun (t x : ℝ) => (2 * normalC)⁻¹ *
    (exp (-a * t ^ 2 / 2) * (exp ((a * t) * x) * (2 * Phi (a * x - a * t) - 1)))
  have cP : Continuous (primitive a) :=
    continuous_iff_continuousAt.mpr (fun u => (primitive_deriv a u ha).continuousAt)
  have cPhi : Continuous Phi :=
    continuous_iff_continuousAt.mpr (fun u => (phi_hasDerivAt u).continuousAt)
  have cF (t : ℝ) : Continuous (F t) := by unfold F; fun_prop
  have cD (t : ℝ) : Continuous (D t) := by unfold D; fun_prop
  have bF (t x : ℝ) : ‖F t x‖ ≤ exp ((a * t) * x) := by
    rcases primitive_bounds ha (x - t) with ⟨hl, hu⟩
    have hp : 0 ≤ primitive a (x - t) := le_trans (mul_nonneg (by positivity) (gauss_pos _ _).le) hl
    rw [show ‖F t x‖ = exp (a * x ^ 2 / 2) * primitive a (x - t) by
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hp)]]
    have he : exp (-a * t ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by
      nlinarith [mul_nonneg ha.le (sq_nonneg t)])
    calc
      _ ≤ exp (a * x ^ 2 / 2) * gauss a (x - t) :=
        mul_le_mul_of_nonneg_left hu (exp_pos _).le
      _ = _ := exp_gauss_eq a t x
      _ ≤ exp ((a * t) * x) := mul_le_of_le_one_left (exp_pos _).le he
  have iF (t : ℝ) : Integrable (F t) μ :=
    (hint _).mono' (cF t).aestronglyMeasurable (Filter.Eventually.of_forall (bF t))
  have hD (t x : ℝ) : HasDerivAt (fun z => F z x) (D t x) t := by
    apply (((primitive_deriv a (x - t) ha).comp t
      ((hasDerivAt_id t).const_sub x)).const_mul _).congr_deriv
    dsimp only [D]
    rw [show a * x - a * t = a * (x - t) by ring]
    rw [show exp (-a * t ^ 2 / 2) *
      (exp (a * t * x) * (2 * Phi (a * (x - t)) - 1)) =
      (exp (-a * t ^ 2 / 2) * exp (a * t * x)) * (2 * Phi (a * (x - t)) - 1) by ring,
      ← exp_gauss_eq]
    ring
  have bD (t x : ℝ) : ‖D t x‖ ≤ (2 * normalC)⁻¹ * exp ((a * t) * x) := by
    have hc : 0 ≤ (2 * normalC)⁻¹ := by positivity [normalC_pos]
    have he : exp (-a * t ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by
      nlinarith [mul_nonneg ha.le (sq_nonneg t)])
    unfold D
    simp only [norm_mul, Real.norm_of_nonneg hc, Real.norm_of_nonneg (exp_pos _).le]
    gcongr
    calc
      _ ≤ 1 * (exp ((a * t) * x) * 1) := by
        gcongr
        exact phi_sign_bound _
      _ = _ := by ring
  have hder (t : ℝ) : HasDerivAt (fun z => ∫ x, F z x ∂μ) 0 t := by
    let B := fun x => (2 * normalC)⁻¹ *
      (exp ((a * (t - 1)) * x) + exp ((a * (t + 1)) * x))
    have hB : Integrable B μ := ((hint _).add (hint _)).const_mul _
    have hb : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball t 1, ‖D z x‖ ≤ B x := by
      filter_upwards with x z hz
      exact (bD z x).trans (mul_le_mul_of_nonneg_left (exp_bound ha hz) (by
        positivity [normalC_pos]))
    have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D) (bound := B) (Metric.ball_mem_nhds t zero_lt_one)
      (Filter.Eventually.of_forall (fun z => (cF z).aestronglyMeasurable))
      (iF t) (cD t).aestronglyMeasurable hb hB
      (Filter.Eventually.of_forall (fun x z _ => hD z x))).2
    apply h.congr_deriv
    have iPhi : Integrable (fun x => exp ((a * t) * x) * Phi (a * x - a * t)) μ := by
      refine (hint _).mul_bdd (by fun_prop) (c := 1) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (show 0 ≤ Phi (a * x - a * t) from cdf_nonneg _ _)]
      exact cdf_le_one _ _
    simp only [D, integral_const_mul]
    simp_rw [show ∀ x, exp ((a * t) * x) * (2 * Phi (a * x - a * t) - 1) =
      2 * (exp ((a * t) * x) * Phi (a * x - a * t)) - exp ((a * t) * x) by
        intro x; ring]
    rw [integral_sub (iPhi.const_mul _) (hint _), integral_const_mul, heq (a * t), sub_self,
      mul_zero, mul_zero]
  intro t
  simpa [F] using
    (is_const_of_deriv_eq_zero (fun z => (hder z).differentiableAt)
      (fun z => (hder z).deriv) 0 t).symm

private lemma weighted_hasDerivAt {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (μ : Measure ℝ) (hint : ∀ s : ℝ, Integrable (fun x => exp (s * x)) μ)
    {K D : ℝ → ℝ} (hder : ∀ u, HasDerivAt K (D u) u) (hD : Continuous D)
    (hKbound : ∀ u, ‖K u‖ ≤ gauss a u)
    (hDbound : ∀ u, ‖D u‖ ≤ C * (1 + |u|) * gauss a u) (t : ℝ) :
    HasDerivAt (fun z => ∫ x, exp (a * x ^ 2 / 2) * K (x - z) ∂μ)
      (∫ x, exp (a * x ^ 2 / 2) * -D (x - t) ∂μ) t := by
  let F := fun (z x : ℝ) => exp (a * x ^ 2 / 2) * K (x - z)
  let G := fun (z x : ℝ) => exp (a * x ^ 2 / 2) * -D (x - z)
  have hK : Continuous K :=
    continuous_iff_continuousAt.mpr fun u => (hder u).continuousAt
  have hF (z : ℝ) : Continuous (F z) := by unfold F; fun_prop
  have hG (z : ℝ) : Continuous (G z) := by unfold G; fun_prop
  have hExp (z : ℝ) : exp (-a * z ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by
    nlinarith [mul_nonneg ha.le (sq_nonneg z)])
  have iF : Integrable (F t) μ := by
    refine (hint (a * t)).mono' (hF t).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro x
    rw [show F t x = exp (a * x ^ 2 / 2) * K (x - t) from rfl, norm_mul,
      Real.norm_of_nonneg (exp_pos _).le]
    calc
      _ ≤ exp (a * x ^ 2 / 2) * gauss a (x - t) := by gcongr; apply hKbound
      _ = _ := exp_gauss_eq a t x
      _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le (hExp t)
  let J := fun x : ℝ => exp (a * (t - 1) * x) + exp (a * (t + 1) * x)
  let B := fun x : ℝ => C * (2 + |t|) * J x + C *
    (|x| * exp (a * (t - 1) * x) + |x| * exp (a * (t + 1) * x))
  have iWeight (s : ℝ) : Integrable (fun x => |x| * exp (s * x)) μ := by
    simpa using (integrable_pow_abs_mul_exp_of_integrable_exp_mul (X := id) (v := s)
      one_ne_zero (hint (s + 1)) (hint (s - 1)) 1)
  have iB : Integrable B μ :=
    (((hint _).add (hint _)).const_mul _).add (((iWeight _).add (iWeight _)).const_mul _)
  have hB : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball t 1, ‖G z x‖ ≤ B x := by
    filter_upwards with x z hz
    have hab : |z - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
    have hzx : |x - z| ≤ |x| + |t| + 1 := by
      have hzt : |z| ≤ |z - t| + |t| := by
        simpa using abs_add_le (z - t) t
      linarith [abs_sub x z]
    have j0 : 0 ≤ J x := by unfold J; positivity
    have he : exp (a * x ^ 2 / 2) * gauss a (x - z) ≤ exp (a * z * x) := by
      rw [exp_gauss_eq]
      exact mul_le_of_le_one_left (exp_pos _).le (hExp z)
    unfold G
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (exp_pos _).le]
    calc
      _ ≤ exp (a * x ^ 2 / 2) * (C * (1 + |x - z|) * gauss a (x - z)) := by
        gcongr
        apply hDbound
      _ = C * (1 + |x - z|) * (exp (a * x ^ 2 / 2) * gauss a (x - z)) := by ring
      _ ≤ C * (1 + |x - z|) * J x := mul_le_mul_of_nonneg_left
        (he.trans (exp_bound ha hz)) (by positivity)
      _ ≤ C * (2 + |t| + |x|) * J x := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC) j0
      _ = B x := by unfold B J; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := B) (Metric.ball_mem_nhds t zero_lt_one)
    (Filter.Eventually.of_forall (fun z => (hF z).aestronglyMeasurable)) iF
    (hG t).aestronglyMeasurable hB iB
    (Filter.Eventually.of_forall (fun x z _ => by
      exact (((hder (x - z)).comp z ((hasDerivAt_id z).const_sub x)).const_mul _).congr_deriv (by
        simp [G])))).2

private noncomputable def kernel (a u : ℝ) : ℝ := gauss a u * (2 * Phi (a * u) - 1)

private lemma kernel_hasDerivAt (a u : ℝ) :
    HasDerivAt (kernel a)
      (-a * u * kernel a u + (2 * a * normalC) * gauss (a + a ^ 2) u) u := by
  have hΦ := ((phi_hasDerivAt (a * u)).comp u ((hasDerivAt_id u).const_mul a))
  have hh := (gauss_deriv a u).mul ((hΦ.const_mul 2).sub_const 1)
  apply hh.congr_deriv
  simp only [Function.comp_apply]
  unfold kernel gauss
  rw [show -(a + a ^ 2) * u ^ 2 / 2 = -a * u ^ 2 / 2 + -(a * u) ^ 2 / 2 by ring,
    exp_add]
  ring

private lemma kernel_bound (a u : ℝ) : ‖kernel a u‖ ≤ gauss a u := by
  unfold kernel
  rw [norm_mul, Real.norm_of_nonneg (gauss_pos _ _).le]
  exact mul_le_of_le_one_right (gauss_pos _ _).le (phi_sign_bound _)

private lemma kernel_convolution_deriv_zero (a : ℝ) (ha : 0 < a) (μ : Measure ℝ)
    (hint : ∀ t : ℝ, Integrable (fun x => exp (t * x)) μ)
    (heq : ∀ t : ℝ, ∫ x, exp (t * x) ∂μ = 2 * ∫ x, exp (t * x) * Phi (a * x - t) ∂μ)
    (t : ℝ) :
    (∫ x, exp (a * x ^ 2 / 2) *
      -(-a * (x - t) * kernel a (x - t) + (2 * a * normalC) * gauss (a + a ^ 2) (x - t)) ∂μ) = 0 := by
  let D := fun u => -a * u * kernel a u + (2 * a * normalC) * gauss (a + a ^ 2) u
  have hC : 0 ≤ a + 2 * a * normalC := by positivity [normalC_pos]
  have cK : Continuous (kernel a) :=
    continuous_iff_continuousAt.mpr fun u => (kernel_hasDerivAt a u).continuousAt
  have cD : Continuous D := by unfold D gauss; fun_prop
  have bD (u : ℝ) : ‖D u‖ ≤ (a + 2 * a * normalC) * (1 + |u|) * gauss a u := by
    have hA : 0 ≤ 2 * a * normalC := by positivity [normalC_pos]
    have h1 := kernel_bound a u
    have h2 : gauss (a + a ^ 2) u ≤ gauss a u :=
      gauss_le_of_le (le_add_of_nonneg_right (sq_nonneg a)) u
    unfold D
    calc
      _ ≤ ‖-a * u * kernel a u‖ + ‖(2 * a * normalC) * gauss (a + a ^ 2) u‖ := norm_add_le _ _
      _ = a * |u| * ‖kernel a u‖ + (2 * a * normalC) * gauss (a + a ^ 2) u := by
        simp only [norm_mul, norm_neg, Real.norm_of_nonneg ha.le, Real.norm_eq_abs u,
          Real.norm_of_nonneg hA, Real.norm_of_nonneg (gauss_pos (a + a ^ 2) u).le]
      _ ≤ a * |u| * gauss a u + (2 * a * normalC) * gauss a u := by gcongr
      _ ≤ _ := by
        nlinarith [mul_nonneg (mul_nonneg hA (abs_nonneg u)) (gauss_pos a u).le,
          mul_nonneg ha.le (gauss_pos a u).le]
  have h := weighted_hasDerivAt ha hC μ hint (kernel_hasDerivAt a) cD (kernel_bound a) bD t
  have hf : (fun z => ∫ x, exp (a * x ^ 2 / 2) * kernel a (x - z) ∂μ) = fun _ => 0 := by
    funext z
    have cPhi : Continuous Phi :=
      continuous_iff_continuousAt.mpr fun u => (phi_hasDerivAt u).continuousAt
    have ip : Integrable (fun x => exp ((a * z) * x) * Phi (a * x - a * z)) μ := by
      refine (hint _).mul_bdd (by fun_prop) (c := 1) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (show 0 ≤ Phi (a * x - a * z) from cdf_nonneg _ _)]
      exact cdf_le_one _ _
    have hpoint (x : ℝ) : exp (a * x ^ 2 / 2) * kernel a (x - z) =
        exp (-a * z ^ 2 / 2) * (exp ((a * z) * x) * (2 * Phi (a * x - a * z) - 1)) := by
      unfold kernel
      rw [← mul_assoc, exp_gauss_eq, mul_assoc, show a * (x - z) = a * x - a * z by ring]
    simp_rw [hpoint]
    rw [integral_const_mul]
    simp_rw [show ∀ x, exp ((a * z) * x) * (2 * Phi (a * x - a * z) - 1) =
      2 * (exp ((a * z) * x) * Phi (a * x - a * z)) - exp ((a * z) * x) by
        intro x; ring]
    rw [integral_sub (ip.const_mul _) (hint _), integral_const_mul,
      heq (a * z), sub_self, mul_zero]
  rw [hf] at h
  exact h.unique (hasDerivAt_const t 0)

private lemma gauss_zero (b : ℝ) : gauss b 0 = 1 := by simp [gauss]

private lemma gauss_neg (b u : ℝ) : gauss b (-u) = gauss b u := by simp [gauss]

private lemma gauss_le_one {b : ℝ} (hb : 0 ≤ b) (u : ℝ) : gauss b u ≤ 1 := by
  unfold gauss
  apply exp_le_one_iff.mpr
  nlinarith [mul_nonneg hb (sq_nonneg u)]

private lemma gauss_integrable {b : ℝ} (hb : 0 < b) : Integrable (gauss b) := by
  convert integrable_exp_neg_mul_sq (show 0 < b / 2 by positivity) using 1
  ext u
  unfold gauss
  congr 1
  ring

private lemma abs_mul_gauss_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun u : ℝ => |u| * gauss b u) := by
  have h := (integrable_mul_exp_neg_mul_sq (show 0 < b / 2 by positivity)).norm
  convert h using 1
  ext u
  rw [norm_mul, Real.norm_eq_abs u, Real.norm_of_nonneg (exp_pos _).le, gauss]
  congr 2
  ring

private lemma gauss_atTop {b : ℝ} (hb : 0 < b) : Tendsto (gauss b) atTop (nhds 0) := by
  have hh := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop (n := 2) (by decide)).const_mul_atTop (show 0 < b / 2 by positivity))
  convert hh using 1
  ext u
  unfold gauss
  simp only [Function.comp_apply]
  congr 1
  ring

private lemma phi_reflect (u : ℝ) : Phi (-u) = 1 - Phi u := by
  have h (z : ℝ) : HasDerivAt (fun x => Phi (-x) + Phi x) 0 z := by
    apply (((phi_hasDerivAt (-z)).comp z ((hasDerivAt_id z).neg)).add
      (phi_hasDerivAt z)).congr_deriv
    simp
  have eq := is_const_of_deriv_eq_zero (fun z => (h z).differentiableAt)
    (fun z => (h z).deriv) 0 u
  norm_num [phi_zero] at eq
  linarith

private noncomputable def stepDensity (c u : ℝ) : ℝ := (c / 2) * (|u| * gauss c u)

private lemma step_nonneg {c : ℝ} (hc : 0 ≤ c) (u : ℝ) : 0 ≤ stepDensity c u := by
  unfold stepDensity
  exact mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (gauss_pos _ _).le)

private lemma step_integrable {c : ℝ} (hc : 0 < c) : Integrable (stepDensity c) :=
  (abs_mul_gauss_integrable hc).const_mul _

private lemma integral_even_split {f : ℝ → ℝ} (hf : Integrable f) :
    ∫ y, f y = (∫ y in Ioi (0 : ℝ), f y) + ∫ y in Ioi (0 : ℝ), f (-y) := by
  rw [integral_comp_neg_Ioi, neg_zero]
  simpa using (integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hf).symm

private lemma step_mass {c : ℝ} (hc : 0 < c) : ∫ y, stepDensity c y = 1 := by
  have hi := (abs_mul_gauss_integrable hc).const_mul (-c)
  have hi' : IntegrableOn (fun y => (-c * y) * gauss c y) (Ioi (0 : ℝ)) := by
    refine hi.integrableOn.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    have hy' : 0 ≤ y := le_of_lt (mem_Ioi.mp hy)
    simp only [abs_of_nonneg hy', mul_assoc]
  have hd := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun y _ => gauss_deriv c y) hi' (gauss_atTop hc)
  rw [gauss_zero] at hd
  have he : (∫ y in Ioi (0 : ℝ), (-c * y) * gauss c y) =
      (-2) * ∫ y in Ioi (0 : ℝ), stepDensity c y := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy' : 0 ≤ y := le_of_lt (mem_Ioi.mp hy)
    change -c * y * gauss c y = -2 * stepDensity c y
    rw [stepDensity, abs_of_nonneg hy']
    ring
  have hsym (y : ℝ) : stepDensity c (-y) = stepDensity c y := by
    simp [stepDensity, gauss_neg]
  rw [integral_even_split (step_integrable hc)]
  simp_rw [hsym]
  linarith

private lemma gauss_half (d m : ℝ) (hd : 0 < d) :
    (∫ y in Ioi (0 : ℝ), gauss (d ^ 2) (y - m)) = (d * normalC)⁻¹ * Phi (d * m) := by
  let v := (d⁻¹ ^ 2).toNNReal
  have hvR : (v : ℝ) = d⁻¹ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hv : v ≠ 0 := by
    intro hn
    have : (v : ℝ) = 0 := by exact_mod_cast hn
    rw [hvR] at this
    exact (pow_ne_zero _ (inv_ne_zero hd.ne')) this
  have hmap : Measure.map (fun y : ℝ => m - y / d) (gaussianReal 0 1) = gaussianReal m v := by
    rw [show (fun y : ℝ => m - y / d) = (fun z : ℝ => m - z) ∘ (fun y : ℝ => y / d) from rfl,
      ← Measure.map_map (by fun_prop : Measurable (fun z : ℝ => m - z))
        (by fun_prop : Measurable (fun y : ℝ => y / d)),
      gaussianReal_map_div_const, gaussianReal_map_const_sub]
    congr 1
    · ring
    · apply NNReal.eq
      push_cast
      rw [hvR]
      field_simp
  have hpre : (fun y : ℝ => m - y / d) ⁻¹' Ioi (0 : ℝ) = Iio (d * m) := by
    ext y
    simp only [mem_preimage, mem_Ioi, mem_Iio, sub_pos, div_lt_iff₀ hd]
    rw [mul_comm m d]
  have hprob : (gaussianReal m v).real (Ioi 0) = Phi (d * m) := by
    have hI : (gaussianReal 0 1) (Iio (d * m)) = (gaussianReal 0 1) (Iic (d * m)) := by
      have hAE : Iio (d * m) =ᵐ[gaussianReal 0 1] Iic (d * m) := by
        have hne : ∀ᵐ y ∂(gaussianReal 0 1), y ≠ d * m := by
          rw [ae_iff]
          change (gaussianReal 0 1) ({y | ¬ y ≠ d * m}) = 0
          rw [show {y : ℝ | ¬ y ≠ d * m} = {d * m} by ext y; simp,
            gaussianReal_apply_eq_integral _ one_ne_zero]
          simp
        filter_upwards [hne] with y hy
        apply propext
        change y < d * m ↔ y ≤ d * m
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hy⟩
      exact measure_congr hAE
    rw [← hmap, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ioi,
      hpre, hI, ← Measure.real, ← cdf_eq_real]
    rfl
  have hpdf (y : ℝ) :
      gaussianPDFReal m v y = (d * normalC) * gauss (d ^ 2) (y - m) := by
    rw [gaussianPDFReal, hvR, normalC, gauss]
    have hpos : 0 < 2 * Real.pi := by positivity
    rw [show 2 * Real.pi * d⁻¹ ^ 2 = (2 * Real.pi) * (d⁻¹) ^ 2 from rfl,
      Real.sqrt_mul hpos.le, Real.sqrt_sq (inv_nonneg.mpr hd.le)]
    congr 1
    · rw [mul_inv_rev, inv_inv]
    · congr 1
      field_simp
  have hreal := gaussianReal_apply_eq_integral m hv (Ioi (0 : ℝ))
  have hpos : 0 ≤ ∫ y in Ioi (0 : ℝ), gaussianPDFReal m v y :=
    integral_nonneg (gaussianPDFReal_nonneg _ _)
  rw [Measure.real, hreal, ENNReal.toReal_ofReal hpos, show (gaussianPDFReal m v) =
    fun y => (d * normalC) * gauss (d ^ 2) (y - m) from funext hpdf, integral_const_mul] at hprob
  have hc : d * normalC ≠ 0 := (mul_pos hd normalC_pos).ne'
  rw [← hprob]
  field_simp [hd.ne', normalC_pos.ne']

/-- Completing the square and integrating by parts gives the smoothing identity. -/
private lemma step_gauss_convolution {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ y, stepDensity (1 + a) y * gauss (a + a ^ 2) (u - y)) =
      gauss (a + a ^ 2) u / (1 + a) +
        a * u * kernel a u / (2 * (1 + a) * normalC) := by
  let b := a + a ^ 2
  let c := 1 + a
  have hb : 0 < b := by dsimp only [b]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  let F := fun (z y : ℝ) => gauss c y * gauss b (z - y)
  let D := fun (z y : ℝ) => (b * z - c ^ 2 * y) * F z y
  have hbc : b + c = c ^ 2 := by dsimp only [b, c]; ring
  have hs (z y : ℝ) : F z y = gauss a z * gauss (c ^ 2) (y - a * z / c) := by
    dsimp only [F, gauss]
    rw [← exp_add, ← exp_add]
    congr 1
    dsimp only [b, c]
    have h : 1 + a ≠ 0 := by positivity
    field_simp
    ring
  have he (z : ℝ) : (∫ y in Ioi (0 : ℝ), F z y) =
      gauss a z * ((c * normalC)⁻¹ * Phi (a * z)) := by
    simp_rw [hs]
    rw [integral_const_mul, gauss_half _ _ hc, mul_div_cancel₀ _ hc.ne']
  have fcap (z y : ℝ) : ‖F z y‖ ≤ gauss c y := by
    unfold F
    rw [Real.norm_of_nonneg (mul_nonneg (gauss_pos _ _).le (gauss_pos _ _).le)]
    exact mul_le_of_le_one_right (gauss_pos _ _).le (gauss_le_one hb.le _)
  have iF (z : ℝ) : Integrable (F z) :=
    (gauss_integrable hc).mono' (by unfold F gauss; fun_prop)
      (Filter.Eventually.of_forall (fcap z))
  have iYF (z : ℝ) : Integrable (fun y => y * F z y) :=
    (abs_mul_gauss_integrable hc).mono' (by unfold F gauss; fun_prop)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_eq_abs y]
        exact mul_le_mul_of_nonneg_left (fcap z y) (abs_nonneg _))
  have iD (z : ℝ) : Integrable (D z) := by
    refine ((iF z).const_mul (b * z)).sub ((iYF z).const_mul (c ^ 2)) |>.congr ?_
    filter_upwards with y
    dsimp only [D, Pi.sub_apply]
    ring
  have hD (z y : ℝ) : HasDerivAt (F z) (D z y) y := by
    have h := (gauss_deriv c y).mul ((gauss_deriv b (z - y)).comp y
      ((hasDerivAt_id y).const_sub z))
    apply h.congr_deriv
    dsimp only [D, F, Function.comp_apply]
    rw [← hbc]
    ring
  have fzero (z : ℝ) : Tendsto (F z) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (gauss_atTop hc)
    · intro y
      exact mul_nonneg (gauss_pos _ _).le (gauss_pos _ _).le
    · intro y
      exact le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using fcap z y)
  have lhs (z : ℝ) : (∫ y in Ioi (0 : ℝ), (c / 2) * (y * F z y)) =
      gauss b z / (2 * c) +
      (b * z / (2 * c)) * (gauss a z * ((c * normalC)⁻¹ * Phi (a * z))) := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun y _ => hD z y)
      (iD z).integrableOn (fzero z)
    have hd (y : ℝ) : D z y = b * z * F z y - c ^ 2 * (y * F z y) := by unfold D; ring
    simp_rw [hd] at h
    rw [integral_sub ((iF z).const_mul _).integrableOn ((iYF z).const_mul _).integrableOn,
      integral_const_mul, integral_const_mul, he] at h
    rw [show F z 0 = gauss b z by simp [F, gauss_zero], zero_sub] at h
    have hsol : (∫ y in Ioi (0 : ℝ), y * F z y) =
        (gauss b z + b * z * (gauss a z * ((c * normalC)⁻¹ * Phi (a * z)))) / c ^ 2 :=
      (eq_div_iff (pow_ne_zero _ hc.ne')).mpr (by nlinarith)
    rw [integral_const_mul, hsol]
    field_simp [hc.ne', normalC_pos.ne']
  have iJ : Integrable (fun y => stepDensity c y * gauss b (u - y)) :=
    (step_integrable hc).mul_bdd (by unfold gauss; fun_prop) (c := 1) (by
      filter_upwards with y
      exact (Real.norm_of_nonneg (gauss_pos _ _).le).trans_le (gauss_le_one hb.le _))
  change (∫ y, stepDensity c y * gauss b (u - y)) = _
  rw [integral_even_split iJ]
  have hpos : (∫ y in Ioi (0 : ℝ), stepDensity c y * gauss b (u - y)) =
      ∫ y in Ioi (0 : ℝ), (c / 2) * (y * F u y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy' : 0 ≤ y := le_of_lt (mem_Ioi.mp hy)
    change stepDensity c y * gauss b (u - y) = (c / 2) * (y * F u y)
    dsimp only [F]
    rw [stepDensity, abs_of_nonneg hy']
    ring
  have hneg : (∫ y in Ioi (0 : ℝ), stepDensity c (-y) * gauss b (u - -y)) =
      ∫ y in Ioi (0 : ℝ), (c / 2) * (y * F (-u) y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy' : 0 ≤ y := le_of_lt (mem_Ioi.mp hy)
    change stepDensity c (-y) * gauss b (u - -y) = (c / 2) * (y * F (-u) y)
    dsimp only [F]
    rw [stepDensity, abs_neg, abs_of_nonneg hy', gauss_neg,
      show -u - y = -(u - -y) by ring, gauss_neg]
    ring
  rw [hpos, hneg, lhs, lhs, gauss_neg, gauss_neg, show a * -u = -(a * u) by ring, phi_reflect]
  change _ = gauss b u / c + a * u * kernel a u / (2 * c * normalC)
  unfold kernel
  have h : b = a * c := by dsimp only [b, c]; ring
  rw [h]
  have hC := normalC_pos.ne'
  field_simp
  ring

/-- Gaussian convolution of the law weighted by the reciprocal of a Gaussian density. -/
private noncomputable def smoothed (a : ℝ) (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x, exp (a * x ^ 2 / 2) * gauss (a + a ^ 2) (x - t) ∂μ

private lemma weighted_integrable {a : ℝ} (ha : 0 < a) (μ : Measure ℝ)
    (hi : ∀ s : ℝ, Integrable (fun x => exp (s * x)) μ) (t : ℝ)
    {K : ℝ → ℝ} (hK : Continuous K) (hbound : ∀ u, ‖K u‖ ≤ gauss a u) :
    Integrable (fun x => exp (a * x ^ 2 / 2) * K (x - t)) μ := by
  refine (hi (a * t)).mono' (by fun_prop) (ae_of_all _ ?_)
  intro x
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  have he : exp (-a * t ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by
    nlinarith [mul_nonneg ha.le (sq_nonneg t)])
  calc
    _ ≤ exp (a * x ^ 2 / 2) * gauss a (x - t) :=
      mul_le_mul_of_nonneg_left (hbound _) (exp_pos _).le
    _ = _ := exp_gauss_eq a t x
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le he

private lemma gauss_norm_bound (a u : ℝ) : ‖gauss (a + a ^ 2) u‖ ≤ gauss a u := by
  rw [Real.norm_of_nonneg (gauss_pos _ _).le]
  exact gauss_le_of_le (le_add_of_nonneg_right (sq_nonneg a)) u

private lemma smoothed_integrable {a : ℝ} (ha : 0 < a) (μ : Measure ℝ)
    (hi : ∀ s : ℝ, Integrable (fun x => exp (s * x)) μ) (t : ℝ) :
    Integrable (fun x => exp (a * x ^ 2 / 2) * gauss (a + a ^ 2) (x - t)) μ :=
  weighted_integrable ha μ hi t (by unfold gauss; fun_prop) (gauss_norm_bound a)

private lemma smoothed_continuous {a : ℝ} (ha : 0 < a) (μ : Measure ℝ)
    (hi : ∀ s : ℝ, Integrable (fun x => exp (s * x)) μ) : Continuous (smoothed a μ) := by
  let b := a + a ^ 2
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have bd (u : ℝ) : ‖-b * u * gauss b u‖ ≤ b * (1 + |u|) * gauss a u := by
    rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg hb, Real.norm_eq_abs u]
    have h : ‖gauss b u‖ ≤ gauss a u := gauss_norm_bound a u
    calc
      _ ≤ b * |u| * gauss a u := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hb)
          (gauss_pos _ _).le
  have cD : Continuous (fun u => -b * u * gauss b u) := by unfold gauss; fun_prop
  exact continuous_iff_continuousAt.mpr fun t =>
    (weighted_hasDerivAt ha hb μ hi (gauss_deriv b) cD (gauss_norm_bound a) bd t).continuousAt

private lemma smoothed_nonneg (a : ℝ) (μ : Measure ℝ) (t : ℝ) : 0 ≤ smoothed a μ t :=
  integral_nonneg fun _ => mul_nonneg (exp_pos _).le (gauss_pos _ _).le

private lemma smoothed_bound {a : ℝ} (ha : 0 < a) (μ : Measure ℝ)
    (hi : ∀ s : ℝ, Integrable (fun x => exp (s * x)) μ)
    (heq : ∀ t : ℝ, ∫ x, exp (t * x) ∂μ = 2 * ∫ x, exp (t * x) * Phi (a * x - t) ∂μ) :
    ∃ B : ℝ, ∀ t : ℝ, smoothed a μ t ≤ B := by
  let c := a * (a + a ^ 2)⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  let H := fun (t x : ℝ) => exp (a * x ^ 2 / 2) * primitive a (x - t)
  have cP : Continuous (primitive a) :=
    continuous_iff_continuousAt.mpr fun u => (primitive_deriv a u ha).continuousAt
  have iH (t : ℝ) : Integrable (H t) μ := by
    apply weighted_integrable ha μ hi t cP
    intro u
    obtain ⟨hl, hu⟩ := primitive_bounds ha u
    have h0 : 0 ≤ primitive a u := (mul_pos hc (gauss_pos _ _)).le.trans hl
    simpa only [Real.norm_of_nonneg h0] using hu
  use (∫ x, H 0 x ∂μ) / c
  intro t
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm, smoothed, ← integral_const_mul]
  have hpt (x : ℝ) : c * (exp (a * x ^ 2 / 2) * gauss (a + a ^ 2) (x - t)) ≤ H t x := by
    rw [show c * (exp (a * x ^ 2 / 2) * gauss (a + a ^ 2) (x - t)) =
      exp (a * x ^ 2 / 2) * (c * gauss (a + a ^ 2) (x - t)) by ring]
    exact mul_le_mul_of_nonneg_left (primitive_bounds ha (x - t)).1 (exp_pos _).le
  exact (integral_mono ((smoothed_integrable ha μ hi t).const_mul _) (iH t) hpt).trans
    (by simpa [H] using (primitive_convolution_constant a ha μ hi heq t).le)

private lemma smoothed_harmonic {a : ℝ} (ha : 0 < a) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : ∀ s : ℝ, Integrable (fun x => exp (s * x)) μ)
    (heq : ∀ t : ℝ, ∫ x, exp (t * x) ∂μ = 2 * ∫ x, exp (t * x) * Phi (a * x - t) ∂μ)
    {B : ℝ} (hB : ∀ t, smoothed a μ t ≤ B) (t : ℝ) :
    (∫ y, stepDensity (1 + a) y * smoothed a μ (t + y)) = smoothed a μ t := by
  let b := a + a ^ 2
  let c := 1 + a
  have hc : 0 < c := by dsimp only [c]; positivity
  let T := fun p : ℝ × ℝ =>
    stepDensity c p.2 * (exp (a * p.1 ^ 2 / 2) * gauss b (p.1 - (t + p.2)))
  have hT0 (p : ℝ × ℝ) : 0 ≤ T p :=
    mul_nonneg (step_nonneg hc.le _) (mul_nonneg (exp_pos _).le (gauss_pos _ _).le)
  have hT (y : ℝ) : (∫ x, T (x, y) ∂μ) = stepDensity c y * smoothed a μ (t + y) := by
    dsimp only [T]
    rw [smoothed, integral_const_mul]
  have iT : Integrable T (μ.prod volume) := by
    apply (integrable_prod_iff' (by unfold T stepDensity gauss; fun_prop)).mpr
    constructor
    · filter_upwards with y
      change Integrable (fun x => stepDensity c y *
        (exp (a * x ^ 2 / 2) * gauss b (x - (t + y)))) μ
      exact (smoothed_integrable ha μ hi (t + y)).const_mul (stepDensity c y)
    · simp_rw [Real.norm_of_nonneg (hT0 _), hT]
      have hs := smoothed_continuous ha μ hi
      exact (step_integrable hc).mul_bdd (by fun_prop) (c := B) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (smoothed_nonneg _ _ _)]
        exact hB _)
  have iJ : Integrable (fun x => ∫ y, T (x, y)) μ := iT.integral_prod_left
  have hJ (x : ℝ) : (∫ y, T (x, y)) =
      exp (a * x ^ 2 / 2) * (gauss b (x - t) +
        (2 * c * normalC)⁻¹ *
          -(-a * (x - t) * kernel a (x - t) + (2 * a * normalC) * gauss b (x - t))) := by
    unfold T
    simp_rw [show ∀ y, stepDensity c y * (exp (a * x ^ 2 / 2) * gauss b (x - (t + y))) =
      exp (a * x ^ 2 / 2) * (stepDensity c y * gauss b ((x - t) - y)) by
        intro y
        rw [show x - (t + y) = x - t - y by ring]
        ring]
    rw [integral_const_mul, step_gauss_convolution ha]
    change exp (a * x ^ 2 / 2) * (gauss b (x - t) / c +
      a * (x - t) * kernel a (x - t) / (2 * c * normalC)) = _
    have hC := normalC_pos.ne'
    field_simp
    dsimp only [c]
    ring
  have hrw (x : ℝ) : (∫ y, T (x, y)) =
      exp (a * x ^ 2 / 2) * gauss b (x - t) +
        (2 * c * normalC)⁻¹ * (exp (a * x ^ 2 / 2) *
          -(-a * (x - t) * kernel a (x - t) + (2 * a * normalC) * gauss b (x - t))) := by
    rw [hJ]
    ring
  have iS := smoothed_integrable ha μ hi t
  have iD : Integrable (fun x => (2 * c * normalC)⁻¹ * (exp (a * x ^ 2 / 2) *
          -(-a * (x - t) * kernel a (x - t) + (2 * a * normalC) * gauss b (x - t)))) μ := by
    refine (iJ.sub iS).congr (ae_of_all _ ?_)
    intro x
    dsimp only [Pi.sub_apply]
    rw [hrw]
    ring
  calc
    _ = ∫ y, ∫ x, T (x, y) ∂μ := by
      change (∫ y, stepDensity c y * smoothed a μ (t + y)) = _
      simp_rw [hT]
    _ = ∫ x, (∫ y, T (x, y)) ∂μ :=
      (integral_prod_symm T iT).symm.trans (integral_prod T iT)
    _ = _ := by
      simp_rw [hrw]
      rw [integral_add iS iD, integral_const_mul, kernel_convolution_deriv_zero a ha μ hi heq,
        mul_zero, add_zero]
      rfl

private lemma gaussian_smoothed_constant {a : ℝ} (ha : 0 < a) (t : ℝ) :
    smoothed a (gaussianReal 0 (a⁻¹).toNNReal) t =
      smoothed a (gaussianReal 0 (a⁻¹).toNNReal) 0 := by
  let v := (a⁻¹).toNNReal
  have hvR : (v : ℝ) = a⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr ha.le)
  have hv : v ≠ 0 := by
    intro h
    have h' : (v : ℝ) = 0 := by exact_mod_cast h
    exact inv_ne_zero ha.ne' (hvR.symm.trans h')
  let C := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  have hpdf (x : ℝ) : gaussianPDFReal 0 v x = C * gauss a x := by
    unfold C gaussianPDFReal gauss
    rw [sub_zero, hvR]
    congr 2
    field_simp
  have hpt (z x : ℝ) :
      gaussianPDFReal 0 v x • (exp (a * x ^ 2 / 2) * gauss (a + a ^ 2) (x - z)) =
      C * gauss (a + a ^ 2) (x - z) := by
    rw [hpdf, smul_eq_mul, mul_assoc, ← mul_assoc (gauss a x), gauss, ← exp_add]
    rw [show -a * x ^ 2 / 2 + a * x ^ 2 / 2 = 0 by ring, exp_zero, one_mul]
  have hpt' (z : ℝ) : smoothed a (gaussianReal 0 v) z =
      C * ∫ x, gauss (a + a ^ 2) (x - z) := by
    rw [smoothed, integral_gaussianReal_eq_integral_smul hv]
    simp_rw [hpt]
    rw [integral_const_mul]
  rw [hpt', hpt']
  have he := (measurePreserving_add_right (volume : Measure ℝ) (-t)).integral_comp
    (MeasurableEquiv.addRight (-t)).measurableEmbedding (gauss (a + a ^ 2))
  simpa only [sub_zero, sub_eq_add_neg, neg_zero, add_zero] using congrArg (C * ·) he

private noncomputable def weight (a x : ℝ) : ℝ := (a - (a + a ^ 2)) * x ^ 2 / 2

private lemma weight_integrable {a : ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun x => exp (weight a x)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by unfold weight; fun_prop) (ae_of_all _ ?_)
  intro x
  rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
  unfold weight
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg x)]

private lemma weight_mgf {a : ℝ} (ha : 0 < a) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hconst : ∀ t, smoothed a μ t = smoothed a μ 0) :
    mgf id (μ.tilted (weight a)) = fun s => exp (s ^ 2 / (2 * (a + a ^ 2))) := by
  let b := a + a ^ 2
  have hb : 0 < b := by dsimp only [b]; positivity
  have hpt (s x : ℝ) :
      exp (weight a x + s * x) =
        exp (s ^ 2 / (2 * b)) * (exp (a * x ^ 2 / 2) * gauss b (x - s / b)) := by
    rw [gauss, ← exp_add, ← exp_add]
    congr 1
    unfold weight
    change (a - b) * x ^ 2 / 2 + s * x =
      s ^ 2 / (2 * b) + (a * x ^ 2 / 2 + -b * (x - s / b) ^ 2 / 2)
    field_simp
    ring
  have h0 : (∫ x, exp (weight a x) ∂μ) = smoothed a μ 0 := by
    have h := hpt 0
    simp only [zero_mul, add_zero, ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_div, exp_zero, one_mul, sub_zero] at h
    unfold smoothed
    simp_rw [sub_zero, h]
    rfl
  have hDen : 0 < smoothed a μ 0 := by
    rw [← h0, integral_pos_iff_support_of_nonneg (fun x => (exp_pos _).le)
      (weight_integrable μ)]
    have hs : Function.support (fun x => exp (weight a x)) = univ := by
      ext x
      simp [Function.mem_support, (exp_pos (weight a x)).ne']
    rw [hs, measure_univ]
    norm_num
  funext s
  unfold mgf
  rw [integral_exp_tilted, h0]
  simp only [Pi.add_apply, id_eq]
  simp_rw [hpt]
  rw [integral_const_mul]
  change exp (s ^ 2 / (2 * b)) * smoothed a μ (s / b) / smoothed a μ 0 = _
  rw [hconst, mul_div_cancel_right₀ _ hDen.ne']

private lemma smoothed_identifies_gaussian {a : ℝ} (ha : 0 < a) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hconst : ∀ t, smoothed a μ t = smoothed a μ 0) :
    μ = gaussianReal 0 (a⁻¹).toNNReal := by
  let γ := gaussianReal 0 (a⁻¹).toNNReal
  let ν := μ.tilted (weight a)
  let ξ := γ.tilted (weight a)
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (weight_integrable μ)
  have hξ : IsProbabilityMeasure ξ := isProbabilityMeasure_tilted (weight_integrable γ)
  have hm := weight_mgf ha μ hconst
  have hg := weight_mgf ha γ (gaussian_smoothed_constant ha)
  have hmgf : mgf id ν = mgf id ξ := hm.trans hg.symm
  have hEx : integrableExpSet id ν = univ := by
    ext s
    simp only [mem_univ, iff_true]
    change Integrable (fun x => exp (s * x)) ν
    by_contra hn
    have hz := integral_undef hn
    have hs := congrFun hm s
    change (∫ x, exp (s * x) ∂ν) = _ at hs
    rw [hz] at hs
    exact (exp_pos _).ne' hs.symm
  have h := eqOn_complexMGF_of_mgf hmgf
  have hνξ : ν = ξ := by
    apply Measure.ext_of_charFun
    funext s
    rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
    apply h
    simp [hEx]
  have hh := congrArg (fun ω : Measure ℝ => ω.tilted (-weight a)) hνξ
  exact (tilted_neg_same (weight_integrable μ)).symm.trans
    (hh.trans (tilted_neg_same (weight_integrable γ)))

/-- A bounded continuous function invariant under averaging against a positive density is constant.
Compare a translate with the original function and take a sequence approaching the supremum
of their difference. The averaging equation forces the same limit at every fixed translate
of the sequence. Telescoping along an arithmetic progression forces that supremum to be nonpositive. -/
private lemma bounded_harmonic_constant {q f : ℝ → ℝ} {B : ℝ}
    (hq : Continuous q) (hq0 : ∀ y, 0 ≤ q y)
    (hqpos : ∀ᵐ y ∂(volume : Measure ℝ), 0 < q y)
    (hqi : Integrable q) (hqm : ∫ y, q y = 1)
    (hf : Continuous f) (hB : ∀ y, |f y| ≤ B)
    (hh : ∀ t, (∫ y, q y * f (t + y)) = f t) : ∀ t, f t = f 0 := by
  let ν := volume.withDensity (fun y => ENNReal.ofReal (q y))
  have hqmeas : Measurable (fun y => ENNReal.ofReal (q y)) := hq.measurable.ennreal_ofReal
  have hν : IsProbabilityMeasure ν := by
    constructor
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hqi (ae_of_all _ hq0), hqm]
    norm_num
  have repr (F : ℝ → ℝ) : ∫ y, F y ∂ν = ∫ y, q y * F y := by
    dsimp only [ν]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hqmeas.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hq0 _), smul_eq_mul]
  have hfν (t : ℝ) : Integrable (fun y => f (t + y)) ν := by
    exact Integrable.of_bound (by fun_prop) B (ae_of_all _ (by
      intro y
      simpa only [Real.norm_eq_abs] using hB (t + y)))
  have hmean (t : ℝ) : ∫ y, f (t + y) ∂ν = f t := by
    rw [repr, hh]
  have hmono (d t : ℝ) : f (t + d) ≤ f t := by
    let g := fun z : ℝ => f (z + d) - f z
    let M := sSup (range g)
    have hg : Continuous g := by unfold g; fun_prop
    have hgB (z : ℝ) : |g z| ≤ 2 * B := by
      unfold g
      linarith [abs_sub (f (z + d)) (f z), hB (z + d), hB z]
    have hsup : BddAbove (range g) := ⟨2 * B, by
      rintro _ ⟨z, rfl⟩
      exact (le_abs_self _).trans (hgB z)⟩
    have hgM (z : ℝ) : g z ≤ M := le_csSup hsup (mem_range_self _)
    have hMB : M ≤ 2 * B := csSup_le (range_nonempty g) (by
      rintro _ ⟨z, rfl⟩
      exact (le_abs_self _).trans (hgB z))
    have hgmean (z : ℝ) : ∫ y, g (z + y) ∂ν = g z := by
      unfold g
      have he (y : ℝ) : z + y + d = z + d + y := by ring
      simp_rw [he]
      rw [integral_sub (hfν (z + d)) (hfν z), hmean, hmean]
    let r : NNReal := 1 / 2
    let e : ℕ → ℝ := fun n => (r ^ n : NNReal)
    have epos (n : ℕ) : 0 < e n := by
      have hr : 0 < r := by norm_num [r]
      have hp : 0 < r ^ n := pow_pos hr _
      exact_mod_cast hp
    have hx' (n : ℕ) : ∃ z, M - e n < g z := by
      obtain ⟨w, ⟨z, rfl⟩, hw⟩ := exists_lt_of_lt_csSup (range_nonempty g)
        (show M - e n < M by linarith [epos n])
      exact ⟨z, hw⟩
    choose x hx using hx'
    let D := fun (n : ℕ) (y : ℝ) => M - g (x n + y)
    have d0 (n : ℕ) (y : ℝ) : 0 ≤ D n y := sub_nonneg.mpr (hgM _)
    have dB (n : ℕ) (y : ℝ) : ‖D n y‖ ≤ 4 * B := by
      rw [Real.norm_of_nonneg (d0 n y)]
      unfold D
      linarith [neg_abs_le (g (x n + y)), hgB (x n + y)]
    have cD (n : ℕ) : Continuous (D n) := by unfold D; fun_prop
    have iD (n : ℕ) : Integrable (D n) ν :=
      Integrable.of_bound (cD n).aestronglyMeasurable _ (ae_of_all _ (dB n))
    have dmean (n : ℕ) (z : ℝ) : (∫ y, D n (y + z) ∂ν) = M - g (x n + z) := by
      have i : Integrable (fun y => g (x n + z + y)) ν :=
        Integrable.of_bound (by fun_prop) (2 * B) (ae_of_all _ fun y => hgB _)
      unfold D
      simp_rw [show ∀ y, x n + (y + z) = x n + z + y by intro y; ring]
      rw [integral_sub (integrable_const _) i, integral_const, hgmean]
      simp
    have de (n : ℕ) : (∫ y, D n y ∂ν) ≤ e n := by
      have h := dmean n 0
      simp only [add_zero] at h
      rw [h]
      linarith [hx n]
    have hmeas (n : ℕ) : Measurable (fun y => ENNReal.ofReal (D n y)) :=
      (cD n).measurable.ennreal_ofReal
    have hs (n : ℕ) := ofReal_integral_eq_lintegral_ofReal (iD n) (ae_of_all _ (d0 n))
    have hfinite : (∫⁻ y, ∑' n, ENNReal.ofReal (D n y) ∂ν) ≠ ⊤ := by
      rw [lintegral_tsum (fun n => (hmeas n).aemeasurable)]
      simp_rw [← hs]
      apply ne_of_lt
      calc
        _ ≤ ∑' n, ENNReal.ofReal (e n) :=
          ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (de n)
        _ < ⊤ := by
          change (∑' n, ENNReal.ofReal ((r ^ n : NNReal) : ℝ)) < ⊤
          simp only [ENNReal.ofReal_coe_nnreal]
          apply lt_top_iff_ne_top.mpr
          apply ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr
          simpa [r] using (summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
            (by norm_num) (by norm_num))
    have aeν : ∀ᵐ y ∂ν, Tendsto (fun n => D n y) atTop (nhds 0) := by
      filter_upwards [ae_lt_top (Measurable.tsum hmeas) hfinite] with y hy
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne)
      have heq (n : ℕ) : (ENNReal.ofReal (D n y)).toReal = D n y :=
        ENNReal.toReal_ofReal (d0 n y)
      change Tendsto (fun n => (ENNReal.ofReal (D n y)).toReal) atTop
        (nhds (ENNReal.toReal 0)) at h
      simpa only [heq, ENNReal.toReal_zero] using h
    have aevol : ∀ᵐ y ∂(volume : Measure ℝ), Tendsto (fun n => D n y) atTop (nhds 0) := by
      have h := (ae_withDensity_iff hqmeas).mp aeν
      filter_upwards [h, hqpos] with y hy hyq
      exact hy (ENNReal.ofReal_pos.mpr hyq).ne'
    have hgLim (z : ℝ) : Tendsto (fun n => g (x n + z)) atTop (nhds M) := by
      have haev : ∀ᵐ y ∂ν, Tendsto (fun n => D n (y + z)) atTop (nhds 0) := by
        exact (withDensity_absolutelyContinuous _ _).ae_le
          ((measurePreserving_add_right volume z).quasiMeasurePreserving.ae aevol)
      have h := tendsto_integral_of_dominated_convergence (μ := ν)
        (F := fun n y => D n (y + z)) (fun _ => 4 * B)
        (fun n => ((cD n).comp (continuous_id.add continuous_const)).aestronglyMeasurable)
        (integrable_const _) (fun n => ae_of_all _ fun y => dB n (y + z))
        (f := fun _ => 0) haev
      simp only [integral_zero] at h
      simp_rw [dmean] at h
      have hc : Tendsto (fun _ : ℕ => M) atTop (nhds M) := tendsto_const_nhds
      simpa using hc.sub h
    have hgSum (k : ℕ) :
        Tendsto (fun n => f (x n + (k : ℝ) * d) - f (x n)) atTop (nhds ((k : ℝ) * M)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        convert ih.add (hgLim ((k : ℝ) * d)) using 1
        · ext n
          have he : x n + ((k + 1 : ℕ) : ℝ) * d = (x n + (k : ℝ) * d) + d := by
            push_cast
            ring
          simp only [he, g]
          abel
        · push_cast
          ring
    have hMol (k : ℕ) : (k : ℝ) * M ≤ 2 * B :=
      le_of_tendsto (hgSum k) (Filter.Eventually.of_forall fun n => by
        linarith [abs_le.mp (hB (x n + (k : ℝ) * d)), abs_le.mp (hB (x n))])
    have hM0 : M ≤ 0 := by
      by_contra! hM
      obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / M)
      have hgt := (div_lt_iff₀ hM).mp hk
      exact (not_lt_of_ge (hMol k)) hgt
    exact sub_nonpos.mp ((hgM t).trans hM0)
  intro t
  exact le_antisymm (by simpa using hmono t 0) (by simpa using hmono (-t) t)

end MO416500

open MO416500

theorem OMA.solution : type_of% @OMA.S_mo_416500.main := by
  intro a ha μ hμ hi heq
  obtain ⟨B, hB⟩ := smoothed_bound ha μ hi heq
  have hc : 0 < 1 + a := by positivity
  have cQ : Continuous (stepDensity (1 + a)) := by
    unfold stepDensity gauss
    fun_prop
  have posQ : ∀ᵐ y ∂(volume : Measure ℝ), 0 < stepDensity (1 + a) y := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with y hy
    unfold stepDensity
    exact mul_pos (by positivity) (mul_pos (abs_pos.mpr hy) (gauss_pos _ _))
  have hconst := bounded_harmonic_constant cQ (step_nonneg hc.le) posQ
    (step_integrable hc) (step_mass hc) (smoothed_continuous ha μ hi)
    (fun t => by simpa only [abs_of_nonneg (smoothed_nonneg a μ t)] using hB t)
    (smoothed_harmonic ha μ hi heq hB)
  exact ⟨0, (a⁻¹).toNNReal, smoothed_identifies_gaussian ha μ hconst⟩

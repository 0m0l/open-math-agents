import OMAStatements.S_mo_125237

namespace OMA.P_mo_125237

open Filter MeasureTheory Complex OMA.S_mo_125237

/-! ## Section 1: Basic complex Gaussian definitions, algebra, and integrability -/

def aC (ε : ℝ) : ℂ := ⟨ε, -1⟩
def bC (ε : ℝ) : ℂ := ⟨ε, 1⟩

noncomputable def gfun (ε : ℝ) (s : ℝ) : ℂ :=
  Complex.exp (-(aC ε) * (s : ℂ) ^ 2)

noncomputable def cC (ε : ℝ) : ℂ :=
  ∫ s : ℝ, gfun ε s

noncomputable def J1 (ε : ℝ) : ℂ :=
  ∫ s in orderedSimplex 2, gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1))

noncomputable def K2C (ε : ℝ) : ℂ :=
  ∫ s in orderedSimplex 4,
    gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
      gfun ε (s 2) * starRingEnd ℂ (gfun ε (s 3))

noncomputable def M2C (ε : ℝ) : ℂ :=
  ∫ s in orderedSimplex 4,
    gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
      starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3)

noncomputable def M2 (ε : ℝ) : ℝ := (M2C ε).re

lemma aC_re (ε : ℝ) : (aC ε).re = ε := rfl
lemma aC_im (ε : ℝ) : (aC ε).im = -1 := rfl
lemma bC_re (ε : ℝ) : (bC ε).re = ε := rfl
lemma bC_im (ε : ℝ) : (bC ε).im = 1 := rfl

lemma conj_aC (ε : ℝ) : starRingEnd ℂ (aC ε) = bC ε := by
  apply Complex.ext <;> simp [aC, bC]

lemma conj_bC (ε : ℝ) : starRingEnd ℂ (bC ε) = aC ε := by
  apply Complex.ext <;> simp [aC, bC]

lemma aC_mul_bC (ε : ℝ) : aC ε * bC ε = ((ε ^ 2 + 1 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [aC, bC, sq]

lemma aC_add_bC (ε : ℝ) : aC ε + bC ε = ((2 * ε : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [aC, bC]; ring
  · simp [aC, bC]

lemma aC_ne_zero (ε : ℝ) : aC ε ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [aC] at this

lemma bC_ne_zero (ε : ℝ) : bC ε ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [bC] at this

lemma norm_aC (ε : ℝ) : ‖aC ε‖ = Real.sqrt (ε ^ 2 + 1) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [aC, sq]

lemma conj_gfun (ε s : ℝ) :
    starRingEnd ℂ (gfun ε s) = Complex.exp (-(bC ε) * (s : ℂ) ^ 2) := by
  simp only [gfun, ← Complex.exp_conj, map_mul, map_neg, map_pow, Complex.conj_ofReal, conj_aC]

lemma norm_gfun (ε s : ℝ) : ‖gfun ε s‖ = Real.exp (-ε * s ^ 2) := by
  rw [gfun, Complex.norm_exp]
  congr 1
  simp [aC, ← Complex.ofReal_pow]

lemma gfun_neg (ε s : ℝ) : gfun ε (-s) = gfun ε s := by
  simp [gfun]

lemma continuous_gfun (ε : ℝ) : Continuous (gfun ε) := by
  unfold gfun
  fun_prop

lemma gfun_quad_re (ε s₀ s₁ s₂ s₃ : ℝ) :
    (gfun ε s₀ * starRingEnd ℂ (gfun ε s₁) * gfun ε s₂ * starRingEnd ℂ (gfun ε s₃)).re =
      Real.exp (-ε * (s₀ ^ 2 + s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2)) *
        Real.cos ((s₀ ^ 2 - s₁ ^ 2) + (s₂ ^ 2 - s₃ ^ 2)) := by
  rw [gfun, conj_gfun, gfun, conj_gfun, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    Complex.exp_re]
  congr 1
  · congr 1
    simp [aC, bC, ← Complex.ofReal_pow]
    ring
  · congr 1
    simp [aC, bC, ← Complex.ofReal_pow]
    ring

lemma gfun_quadM_re (ε s₀ s₁ s₂ s₃ : ℝ) :
    (gfun ε s₀ * starRingEnd ℂ (gfun ε s₁) * starRingEnd ℂ (gfun ε s₂) * gfun ε s₃).re =
      Real.exp (-ε * (s₀ ^ 2 + s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2)) *
        Real.cos ((s₀ ^ 2 - s₁ ^ 2) - (s₂ ^ 2 - s₃ ^ 2)) := by
  rw [gfun, conj_gfun, conj_gfun, gfun, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    Complex.exp_re]
  congr 1
  · congr 1
    simp [aC, bC, ← Complex.ofReal_pow]
    ring
  · congr 1
    simp [aC, bC, ← Complex.ofReal_pow]
    ring

lemma integrable_gfun {ε : ℝ} (hε : 0 < ε) : Integrable (gfun ε) := by
  refine (integrable_exp_neg_mul_sq hε).mono' (continuous_gfun ε).aestronglyMeasurable ?_
  filter_upwards with s
  rw [norm_gfun]

lemma integrable_conj_gfun {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun s : ℝ => starRingEnd ℂ (gfun ε s)) := by
  refine (integrable_exp_neg_mul_sq hε).mono'
    (Complex.continuous_conj.comp (continuous_gfun ε)).aestronglyMeasurable ?_
  filter_upwards with s
  rw [Complex.norm_conj, norm_gfun]

lemma measurableSet_orderedSimplex (m : ℕ) : MeasurableSet (orderedSimplex m) := by
  have h : orderedSimplex m = ⋂ i : Fin m, ⋂ j : Fin m, ⋂ (_ : i < j), {s : Fin m → ℝ | s j < s i} := by
    ext s
    simp [orderedSimplex, StrictAnti]
  rw [h]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

lemma integrable_exp_neg_sum_sq {m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun s : Fin m → ℝ => Real.exp (-ε * ∑ i : Fin m, (s i) ^ 2)) := by
  have hfun : (fun s : Fin m → ℝ => Real.exp (-ε * ∑ i : Fin m, (s i) ^ 2)) =
      (fun s : Fin m → ℝ => ∏ i : Fin m, Real.exp (-ε * (s i) ^ 2)) := by
    ext s
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hfun]
  exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hε)

lemma integrable_gfun_fin {m : ℕ} {ε : ℝ} (hε : 0 < ε) (p : Fin m → Bool) :
    Integrable (fun s : Fin m → ℝ =>
      ∏ i : Fin m, if p i then gfun ε (s i) else starRingEnd ℂ (gfun ε (s i))) := by
  refine (integrable_exp_neg_sum_sq (m := m) hε).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    refine continuous_finsetProd _ fun i _ => ?_
    cases p i
    · exact (Complex.continuous_conj.comp (continuous_gfun ε)).comp (continuous_apply i)
    · exact (continuous_gfun ε).comp (continuous_apply i)
  · filter_upwards with s
    rw [norm_prod]
    have h1 : ∏ i : Fin m, ‖if p i then gfun ε (s i) else starRingEnd ℂ (gfun ε (s i))‖ =
        ∏ i : Fin m, Real.exp (-ε * (s i) ^ 2) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      cases p i <;> simp [norm_gfun]
    rw [h1, ← Real.exp_sum, ← Finset.mul_sum]

lemma cC_eq {ε : ℝ} (hε : 0 < ε) :
    cC ε = (↑Real.pi / aC ε) ^ (1 / 2 : ℂ) := by
  simpa [cC, gfun] using integral_gaussian_complex (b := aC ε) (by simpa [aC_re] using hε)

lemma cpow_half_sq {z : ℂ} (hz : z ≠ 0) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [Complex.cpow_def_of_ne_zero hz, sq, ← Complex.exp_add]
  have h : Complex.log z * (1 / 2 : ℂ) + Complex.log z * (1 / 2 : ℂ) = Complex.log z := by ring
  rw [h, Complex.exp_log hz]

lemma cpow_half_ne_zero {z : ℂ} (hz : z ≠ 0) : z ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hz]
  exact Complex.exp_ne_zero _

lemma cpow_half_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  have hne : z ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  rw [Complex.cpow_def_of_ne_zero hne, Complex.exp_re]
  have hlog : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
    simp [Complex.log_im]
    ring
  rw [hlog]
  have harg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hlt : -(Real.pi / 2) < z.arg / 2 ∧ z.arg / 2 < Real.pi / 2 := by
    rw [abs_lt] at harg
    constructor <;> linarith [Real.pi_pos]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hlt)

lemma continuousAt_cpow_half {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContinuousAt (fun w : ℂ => w ^ (1 / 2 : ℂ)) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hev : (fun w : ℂ => w ^ (1 / 2 : ℂ)) =ᶠ[nhds z]
      (fun w : ℂ => Complex.exp (Complex.log w * (1 / 2 : ℂ))) := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    exact Complex.cpow_def_of_ne_zero hw _
  have hcont : ContinuousAt (fun w : ℂ => Complex.exp (Complex.log w * (1 / 2 : ℂ))) z :=
    Complex.continuous_exp.continuousAt.comp
      (((Complex.hasDerivAt_log hz).continuousAt).mul continuousAt_const)
  exact hcont.congr hev.symm

lemma pi_div_cpow_half {z : ℂ} (hz : 0 < z.re) :
    (↑Real.pi / z) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) / z ^ (1 / 2 : ℂ) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hdiv_re : 0 < (↑Real.pi / z).re := by
    rw [Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos hpi hz) (Complex.normSq_pos.mpr hz0)
  have hdiv0 : (↑Real.pi / z : ℂ) ≠ 0 := by intro h; rw [h] at hdiv_re; simp at hdiv_re
  have hsq : ((↑Real.pi / z) ^ (1 / 2 : ℂ)) ^ 2 =
      ((Real.sqrt Real.pi : ℂ) / z ^ (1 / 2 : ℂ)) ^ 2 := by
    rw [cpow_half_sq hdiv0, div_pow, cpow_half_sq hz0, ← Complex.ofReal_pow, Real.sq_sqrt hpi.le]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hl : 0 < ((↑Real.pi / z) ^ (1 / 2 : ℂ)).re := cpow_half_re_pos hdiv_re
    have hr : 0 < ((Real.sqrt Real.pi : ℂ) / z ^ (1 / 2 : ℂ)).re := by
      rw [Complex.div_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
      exact div_pos (mul_pos (Real.sqrt_pos.mpr hpi) (cpow_half_re_pos hz))
        (Complex.normSq_pos.mpr (cpow_half_ne_zero hz0))
    have := congrArg Complex.re h
    simp only [Complex.neg_re] at this
    linarith

lemma norm_cC_sq {ε : ℝ} (hε : 0 < ε) :
    ‖cC ε‖ ^ 2 = Real.pi / Real.sqrt (ε ^ 2 + 1) := by
  rw [cC_eq hε, ← norm_pow]
  have ha : aC ε ≠ 0 := aC_ne_zero ε
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hdiv : (↑Real.pi / aC ε : ℂ) ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hpi.ne') ha
  rw [cpow_half_sq hdiv, norm_div, Complex.norm_real, Real.norm_of_nonneg hpi.le, norm_aC]

lemma hasDerivAt_clog_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hre : 0 < (f x).re) :
    HasDerivAt (fun t => Complex.log (f t)) (f' / f x) x := by
  have h1 : HasFDerivAt Complex.log (ContinuousLinearMap.toSpanSingleton ℂ (f x)⁻¹) (f x) :=
    (Complex.hasDerivAt_log (Or.inl hre)).hasFDerivAt
  have h3 := (h1.restrictScalars ℝ).comp_hasDerivAt x hf
  have hval : (ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (f x)⁻¹)) f' = f' / f x := by
    simp [div_eq_mul_inv]
  rwa [hval] at h3

lemma hasDerivAt_cpow_half {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hre : 0 < (f x).re) :
    HasDerivAt (fun t => (f t) ^ (1 / 2 : ℂ)) (f' / (2 * (f x) ^ (1 / 2 : ℂ))) x := by
  have hx0 : f x ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hev : (fun t => (f t) ^ (1 / 2 : ℂ)) =ᶠ[nhds x]
      (fun t => Complex.exp (Complex.log (f t) * (1 / 2 : ℂ))) := by
    have hcont : ContinuousAt f x := hf.continuousAt
    have hne : ∀ᶠ t in nhds x, f t ≠ 0 := hcont.eventually (isOpen_ne.mem_nhds hx0)
    filter_upwards [hne] with t ht
    exact Complex.cpow_def_of_ne_zero ht _
  have hlog : HasDerivAt (fun t => Complex.log (f t)) (f' / f x) x :=
    hasDerivAt_clog_comp hf hre
  have hmul : HasDerivAt (fun t => Complex.log (f t) * (1 / 2 : ℂ))
      ((f' / f x) * (1 / 2 : ℂ)) x := hlog.mul_const (1 / 2 : ℂ)
  have hexp : HasDerivAt (fun t => Complex.exp (Complex.log (f t) * (1 / 2 : ℂ)))
      (Complex.exp (Complex.log (f x) * (1 / 2 : ℂ)) * ((f' / f x) * (1 / 2 : ℂ))) x :=
    hmul.cexp
  have hval : Complex.exp (Complex.log (f x) * (1 / 2 : ℂ)) * ((f' / f x) * (1 / 2 : ℂ)) =
      f' / (2 * (f x) ^ (1 / 2 : ℂ)) := by
    rw [← Complex.cpow_def_of_ne_zero hx0]
    have hsq : (f x ^ (1 / 2 : ℂ)) ^ 2 = f x := cpow_half_sq hx0
    have hne : (f x) ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero hx0
    field_simp [hx0, hne]
    rw [hsq, mul_comm]
  rw [hval] at hexp
  exact hexp.congr_of_eventuallyEq hev

lemma integrable_sq_mul_exp_neg_mul_sq {r : ℝ} (hr : 0 < r) :
    Integrable (fun s : ℝ => s ^ 2 * Real.exp (-r * s ^ 2)) := by
  have hr2 : 0 < r / 2 := half_pos hr
  refine ((integrable_exp_neg_mul_sq hr2).const_mul (2 / r)).mono' (by fun_prop) ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hbound : (r / 2) * s ^ 2 ≤ Real.exp ((r / 2) * s ^ 2) := by
    linarith [Real.add_one_le_exp ((r / 2) * s ^ 2)]
  have hmul : s ^ 2 * Real.exp (-r * s ^ 2) =
      (2 / r) * (((r / 2) * s ^ 2) * Real.exp (-(r / 2) * s ^ 2)) * Real.exp (-(r / 2) * s ^ 2) := by
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
    have h1 : -(r / 2) * s ^ 2 + -(r / 2) * s ^ 2 = -r * s ^ 2 := by ring
    rw [h1]
    field_simp [hr.ne']
  have hle1 : ((r / 2) * s ^ 2) * Real.exp (-(r / 2) * s ^ 2) ≤ 1 := by
    calc
      ((r / 2) * s ^ 2) * Real.exp (-(r / 2) * s ^ 2)
        ≤ Real.exp ((r / 2) * s ^ 2) * Real.exp (-(r / 2) * s ^ 2) :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  calc
    s ^ 2 * Real.exp (-r * s ^ 2)
      = (2 / r) * (((r / 2) * s ^ 2) * Real.exp (-(r / 2) * s ^ 2)) * Real.exp (-(r / 2) * s ^ 2) := hmul
    _ ≤ (2 / r) * 1 * Real.exp (-(r / 2) * s ^ 2) := by
        gcongr
    _ = (2 / r) * Real.exp (-(r / 2) * s ^ 2) := by ring

lemma integral_sq_mul_cexp_Ioi {z : ℂ} (hz : 0 < z.re) :
    ∫ s in Set.Ioi (0 : ℝ), (s : ℂ) ^ 2 * Complex.exp (-z * (s : ℂ) ^ 2) =
      (Real.sqrt Real.pi : ℂ) / (4 * z * z ^ (1 / 2 : ℂ)) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  let F : ℝ → ℂ := fun s => -(s : ℂ) / (2 * z) * Complex.exp (-z * (s : ℂ) ^ 2)
  let F' : ℝ → ℂ := fun s =>
    (s : ℂ) ^ 2 * Complex.exp (-z * (s : ℂ) ^ 2) -
      (1 / (2 * z)) * Complex.exp (-z * (s : ℂ) ^ 2)
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' s) s := by
    intro s _
    have hs : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => -(t : ℂ) / (2 * z)) (-1 / (2 * z)) s := by
      simpa using (hs.neg).div_const (2 * z)
    have h2 : HasDerivAt (fun t : ℝ => -z * (t : ℂ) ^ 2) (-2 * z * (s : ℂ)) s := by
      have hsq : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (s : ℂ) ^ 1 * 1) s := hs.pow 2
      have hmul := hsq.const_mul (-z)
      have heq : -z * (2 * (s : ℂ) ^ 1 * 1) = -2 * z * (s : ℂ) := by ring
      rwa [heq] at hmul
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp (-z * (t : ℂ) ^ 2))
        (Complex.exp (-z * (s : ℂ) ^ 2) * (-2 * z * (s : ℂ))) s := h2.cexp
    have hprod := h1.mul h3
    have heq : (-1 / (2 * z)) * Complex.exp (-z * (s : ℂ) ^ 2) +
        (-(s : ℂ) / (2 * z)) * (Complex.exp (-z * (s : ℂ) ^ 2) * (-2 * z * (s : ℂ))) = F' s := by
      simp only [F']
      field_simp [hz0]
      ring
    rwa [heq] at hprod
  have hInt1 : IntegrableOn (fun s : ℝ => (s : ℂ) ^ 2 * Complex.exp (-z * (s : ℂ) ^ 2))
      (Set.Ioi 0) := by
    refine ((integrable_sq_mul_exp_neg_mul_sq hz).mono' (by fun_prop) ?_).integrableOn
    filter_upwards with s
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_exp]
    have hre : (-z * (s : ℂ) ^ 2).re = -z.re * s ^ 2 := by
      simp [← Complex.ofReal_pow]
    rw [hre]
  have hInt2 : IntegrableOn (fun s : ℝ => (1 / (2 * z)) * Complex.exp (-z * (s : ℂ) ^ 2))
      (Set.Ioi 0) := by
    refine (((integrable_exp_neg_mul_sq hz).const_mul ‖(1 : ℂ) / (2 * z)‖).mono' (by fun_prop) ?_).integrableOn
    filter_upwards with s
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z * (s : ℂ) ^ 2).re = -z.re * s ^ 2 := by
      simp [← Complex.ofReal_pow]
    rw [hre]
  have hIntF' : IntegrableOn F' (Set.Ioi 0) := hInt1.sub hInt2
  have hTendsto : Tendsto F atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ s : ℝ, 0 ≤ s →
        ‖F s‖ ≤ (1 / (2 * ‖z‖)) * (s * Real.exp (-z.re * s ^ 2)) := by
      intro s hs
      simp only [F, norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs,
        norm_ofNat, Complex.norm_exp]
      have hre : (-z * (s : ℂ) ^ 2).re = -z.re * s ^ 2 := by
        simp [← Complex.ofReal_pow]
      rw [hre]
      exact le_of_eq (by ring)
    have hzero : Tendsto (fun s : ℝ => (1 / (2 * ‖z‖)) * (s * Real.exp (-z.re * s ^ 2)))
        atTop (nhds 0) := by
      have hlin : Tendsto (fun s : ℝ => s * Real.exp (-z.re * s ^ 2)) atTop (nhds 0) := by
        have hdom : ∀ᶠ s : ℝ in atTop, ‖s * Real.exp (-z.re * s ^ 2)‖ ≤ 1 / (z.re * s) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hexp : z.re * s ^ 2 ≤ Real.exp (z.re * s ^ 2) := by
            linarith [Real.add_one_le_exp (z.re * s ^ 2)]
          have hinv : Real.exp (-z.re * s ^ 2) ≤ 1 / (z.re * s ^ 2) := by
            rw [neg_mul, Real.exp_neg, one_div]
            exact inv_anti₀ (by positivity) hexp
          calc
            s * Real.exp (-z.re * s ^ 2) ≤ s * (1 / (z.re * s ^ 2)) :=
              mul_le_mul_of_nonneg_left hinv hs.le
            _ = 1 / (z.re * s) := by field_simp [hs.ne', hz.ne']
        have h1 : Tendsto (fun s : ℝ => 1 / (z.re * s)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hz)
        exact squeeze_zero_norm' hdom h1
      simpa using hlin.const_mul (1 / (2 * ‖z‖))
    refine squeeze_zero' ?_ ?_ hzero
    · exact Filter.Eventually.of_forall fun s => norm_nonneg (F s)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      exact hnorm s hs
  have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hIntF' hTendsto
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hFTC
  have hsplit : ∫ s in Set.Ioi (0 : ℝ), F' s =
      (∫ s in Set.Ioi (0 : ℝ), (s : ℂ) ^ 2 * Complex.exp (-z * (s : ℂ) ^ 2)) -
        (1 / (2 * z)) * ∫ s in Set.Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ) ^ 2) := by
    rw [MeasureTheory.integral_sub hInt1 hInt2, MeasureTheory.integral_const_mul]
  rw [hFTC] at hsplit
  have hval : ∫ s in Set.Ioi (0 : ℝ), (s : ℂ) ^ 2 * Complex.exp (-z * (s : ℂ) ^ 2) =
      (1 / (2 * z)) * ∫ s in Set.Ioi (0 : ℝ), Complex.exp (-z * (s : ℂ) ^ 2) :=
    sub_eq_zero.mp hsplit.symm
  rw [hval, integral_gaussian_complex_Ioi hz, pi_div_cpow_half hz]
  field_simp [hz0, cpow_half_ne_zero hz0]
  ring

/-! ## Section 2: Hyperplane measure zero, `prodCosIntegral`, and 6-shuffle identity -/

lemma volume_hyperplane_zero {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    volume {x : Fin m → ℝ | x i = x j} = 0 := by
  let S : Submodule ℝ (Fin m → ℝ) :=
    { carrier := {x | x i = x j}
      add_mem' := fun {a b} ha hb => by
        show a i + b i = a j + b j
        rw [show a i = a j from ha, show b i = b j from hb]
      zero_mem' := rfl
      smul_mem' := fun c x hx => by
        show c * x i = c * x j
        rw [show x i = x j from hx] }
  have htop : S ≠ ⊤ := by
    intro h
    have hmem : (Pi.single i (1 : ℝ) : Fin m → ℝ) ∈ S := by rw [h]; trivial
    have heq : (Pi.single i (1 : ℝ) : Fin m → ℝ) i = (Pi.single i (1 : ℝ) : Fin m → ℝ) j := hmem
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at heq
  exact MeasureTheory.Measure.addHaar_submodule volume S htop

lemma volume_diag_zero : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  let S : Submodule ℝ (ℝ × ℝ) :=
    { carrier := {p | p.1 = p.2}
      add_mem' := fun {a b} ha hb => by
        show a.1 + b.1 = a.2 + b.2
        rw [show a.1 = a.2 from ha, show b.1 = b.2 from hb]
      zero_mem' := rfl
      smul_mem' := fun c p hp => by
        show c * p.1 = c * p.2
        rw [show p.1 = p.2 from hp] }
  have htop : S ≠ ⊤ := by
    intro h
    have hmem : ((1 : ℝ), (0 : ℝ)) ∈ S := by rw [h]; trivial
    have : (1 : ℝ) = 0 := hmem
    norm_num at this
  exact MeasureTheory.Measure.addHaar_submodule volume S htop

lemma K2C_re {ε : ℝ} (hε : 0 < ε) : (K2C ε).re = sumCosIntegral 2 ε := by
  unfold K2C sumCosIntegral
  have hInt : IntegrableOn (fun s : Fin 4 → ℝ =>
      gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        gfun ε (s 2) * starRingEnd ℂ (gfun ε (s 3))) (orderedSimplex 4) := by
    have h := integrable_gfun_fin (m := 4) hε ![true, false, true, false]
    refine (h.congr ?_).integrableOn
    filter_upwards with s
    simp [Fin.prod_univ_four, mul_assoc]
  rw [show (∫ s in orderedSimplex 4,
      gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        gfun ε (s 2) * starRingEnd ℂ (gfun ε (s 3))).re =
      ∫ s in orderedSimplex 4,
        (gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
          gfun ε (s 2) * starRingEnd ℂ (gfun ε (s 3))).re from
      (Complex.reCLM.integral_comp_comm hInt).symm]
  congr 1; ext s
  rw [gfun_quad_re]
  congr 1
  · congr 1; simp [Fin.sum_univ_four]
  · congr 1; simp [Fin.sum_univ_two]; ring

lemma prodCosIntegral_two_eq {ε : ℝ} (hε : 0 < ε) :
    prodCosIntegral 2 ε = (sumCosIntegral 2 ε + M2 ε) / 2 := by
  unfold prodCosIntegral sumCosIntegral M2 M2C
  have hpt : ∀ s : Fin 4 → ℝ,
      Real.exp (-ε * ∑ i : Fin 4, (s i) ^ 2) *
        ∏ k : Fin 2, Real.cos ((s ⟨2 * k.1, by omega⟩) ^ 2 - (s ⟨2 * k.1 + 1, by omega⟩) ^ 2) =
      (Real.exp (-ε * ∑ i : Fin 4, (s i) ^ 2) *
        Real.cos (∑ k : Fin 2, ((s ⟨2 * k.1, by omega⟩) ^ 2 - (s ⟨2 * k.1 + 1, by omega⟩) ^ 2)) +
      (gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3)).re) / 2 := by
    intro s
    have hsum : ∑ i : Fin 4, (s i) ^ 2 = s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 := by
      simp [Fin.sum_univ_four]
    have hprod : ∏ k : Fin 2, Real.cos ((s ⟨2 * k.1, by omega⟩) ^ 2 - (s ⟨2 * k.1 + 1, by omega⟩) ^ 2) =
        Real.cos (s 0 ^ 2 - s 1 ^ 2) * Real.cos (s 2 ^ 2 - s 3 ^ 2) := by
      simp [Fin.prod_univ_two]
    have hcsum : ∑ k : Fin 2, ((s ⟨2 * k.1, by omega⟩) ^ 2 - (s ⟨2 * k.1 + 1, by omega⟩) ^ 2) =
        (s 0 ^ 2 - s 1 ^ 2) + (s 2 ^ 2 - s 3 ^ 2) := by
      simp [Fin.sum_univ_two]; ring
    rw [hsum, hprod, hcsum, gfun_quadM_re,
      Real.cos_add (s 0 ^ 2 - s 1 ^ 2) (s 2 ^ 2 - s 3 ^ 2),
      Real.cos_sub (s 0 ^ 2 - s 1 ^ 2) (s 2 ^ 2 - s 3 ^ 2)]
    ring
  have h1 : IntegrableOn (fun s : Fin 4 → ℝ =>
      Real.exp (-ε * ∑ i : Fin 4, (s i) ^ 2) *
        Real.cos (∑ k : Fin 2, ((s ⟨2 * k.1, by omega⟩) ^ 2 - (s ⟨2 * k.1 + 1, by omega⟩) ^ 2)))
      (orderedSimplex 4) := by
    refine ((integrable_exp_neg_sum_sq (m := 4) hε).mono' ?_ ?_).integrableOn
    · fun_prop
    · filter_upwards with s
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have h2C : IntegrableOn (fun s : Fin 4 → ℝ =>
      gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3))
      (orderedSimplex 4) := by
    have h := integrable_gfun_fin (m := 4) hε ![true, false, false, true]
    refine (h.congr ?_).integrableOn
    filter_upwards with s
    simp [Fin.prod_univ_four, mul_assoc]
  have h2 : IntegrableOn (fun s : Fin 4 → ℝ =>
      (gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3)).re)
      (orderedSimplex 4) := Complex.reCLM.integrable_comp h2C
  have hre : (∫ s in orderedSimplex 4,
      gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3)).re =
      ∫ s in orderedSimplex 4,
        (gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
          starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3)).re := by
    simpa using (Complex.reCLM.integral_comp_comm h2C).symm
  rw [hre]
  calc
    ∫ s in orderedSimplex 4, Real.exp (-ε * ∑ i : Fin 4, (s i) ^ 2) *
        ∏ k : Fin 2, Real.cos ((s ⟨2 * k.1, by omega⟩) ^ 2 - (s ⟨2 * k.1 + 1, by omega⟩) ^ 2)
      = ∫ s in orderedSimplex 4,
          (Real.exp (-ε * ∑ i : Fin 4, (s i) ^ 2) *
            Real.cos (∑ k : Fin 2, ((s ⟨2 * k.1, by omega⟩) ^ 2 - (s ⟨2 * k.1 + 1, by omega⟩) ^ 2)) +
          (gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
            starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3)).re) / 2 := by
        congr 1; ext s; exact hpt s
    _ = ((∫ s in orderedSimplex 4, Real.exp (-ε * ∑ i : Fin 4, (s i) ^ 2) *
            Real.cos (∑ k : Fin 2, ((s ⟨2 * k.1, by omega⟩) ^ 2 - (s ⟨2 * k.1 + 1, by omega⟩) ^ 2))) +
          ∫ s in orderedSimplex 4,
            (gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
              starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3)).re) / 2 := by
        rw [integral_div, integral_add h1 h2]

/-! ### Measure-preserving maps on `Fin m → ℝ` -/

def permEquiv {m : ℕ} (σ : Equiv.Perm (Fin m)) : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
  MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)

lemma permEquiv_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) (i : Fin m) :
    permEquiv σ x i = x (σ i) := rfl

lemma mp_permEquiv {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (permEquiv σ) volume volume :=
  MeasureTheory.volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)

def fin4LoEquiv : {i : Fin 4 // i.1 < 2} ≃ Fin 2 where
  toFun i := ⟨i.1.1, i.2⟩
  invFun j := ⟨⟨j.1, by omega⟩, j.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

def fin4HiEquiv : {i : Fin 4 // ¬ i.1 < 2} ≃ Fin 2 where
  toFun i := ⟨i.1.1 - 2, by omega⟩
  invFun j := ⟨⟨j.1 + 2, by omega⟩, by dsimp; omega⟩
  left_inv := fun ⟨⟨i, hi⟩, h2⟩ => by
    apply Subtype.ext; apply Fin.ext; dsimp at h2 ⊢; omega
  right_inv := fun ⟨j, hj⟩ => by
    apply Fin.ext; dsimp; omega

noncomputable def eFin4To22 : (Fin 4 → ℝ) ≃ᵐ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 4 => ℝ) (fun i : Fin 4 => i.1 < 2)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.arrowCongr' fin4LoEquiv (MeasurableEquiv.refl ℝ))
      (MeasurableEquiv.arrowCongr' fin4HiEquiv (MeasurableEquiv.refl ℝ)))

lemma mp_eFin4To22 : MeasurePreserving eFin4To22 volume volume := by
  unfold eFin4To22
  refine (MeasurePreserving.prod ?_ ?_).comp
    (MeasureTheory.volume_preserving_piEquivPiSubtypeProd _ _)
  · exact MeasureTheory.volume_preserving_arrowCongr' _ _ (MeasurePreserving.id volume)
  · exact MeasureTheory.volume_preserving_arrowCongr' _ _ (MeasurePreserving.id volume)

lemma eFin4To22_fst (x : Fin 4 → ℝ) (i : Fin 2) :
    (eFin4To22 x).1 i = x ⟨i.1, by omega⟩ := rfl

lemma eFin4To22_snd (x : Fin 4 → ℝ) (j : Fin 2) :
    (eFin4To22 x).2 j = x ⟨j.1 + 2, by omega⟩ := rfl

lemma J1_mul_conj_eq_setIntegral (ε : ℝ) :
    J1 ε * starRingEnd ℂ (J1 ε) =
      ∫ x in {x : Fin 4 → ℝ | x 1 < x 0 ∧ x 3 < x 2},
        gfun ε (x 0) * starRingEnd ℂ (gfun ε (x 1)) *
          starRingEnd ℂ (gfun ε (x 2)) * gfun ε (x 3) := by
  have hconj : starRingEnd ℂ (J1 ε) =
      ∫ s in orderedSimplex 2, starRingEnd ℂ (gfun ε (s 0)) * gfun ε (s 1) := by
    unfold J1
    rw [← integral_conj]
    congr 1; ext s
    simp [mul_comm]
  rw [hconj, J1, ← MeasureTheory.setIntegral_prod_mul]
  change ∫ z in orderedSimplex 2 ×ˢ orderedSimplex 2,
      (gfun ε (z.1 0) * starRingEnd ℂ (gfun ε (z.1 1))) *
        (starRingEnd ℂ (gfun ε (z.2 0)) * gfun ε (z.2 1)) = _
  have hpre : eFin4To22 ⁻¹' (orderedSimplex 2 ×ˢ orderedSimplex 2) =
      {x : Fin 4 → ℝ | x 1 < x 0 ∧ x 3 < x 2} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, orderedSimplex, Set.mem_ofPred_eq, StrictAnti]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1 (show (0 : Fin 2) < 1 by decide), h2 (show (0 : Fin 2) < 1 by decide)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
      · fin_cases i <;> fin_cases j <;> simp_all [eFin4To22_fst]
      · fin_cases i <;> fin_cases j <;> simp_all [eFin4To22_snd]
  have hmp := mp_eFin4To22.setIntegral_preimage_emb eFin4To22.measurableEmbedding
    (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      (gfun ε (p.1 0) * starRingEnd ℂ (gfun ε (p.1 1))) *
        (starRingEnd ℂ (gfun ε (p.2 0)) * gfun ε (p.2 1)))
    (orderedSimplex 2 ×ˢ orderedSimplex 2)
  rw [hpre] at hmp
  rw [← hmp]
  congr 1; ext x
  simp [eFin4To22_fst, eFin4To22_snd, mul_assoc]

/-! ### The 6 shuffle permutations on `Fin 4` -/

def shufPerm (k : Fin 6) : Equiv.Perm (Fin 4) :=
  match k with
  | 0 => 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 1 3 * Equiv.swap 2 3
  | 3 => Equiv.swap 0 2 * Equiv.swap 0 1
  | 4 => Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2
  | 5 => Equiv.swap 0 2 * Equiv.swap 1 3

lemma shufPerm_lt (k : Fin 6) :
    shufPerm k 0 < shufPerm k 1 ∧ shufPerm k 2 < shufPerm k 3 := by
  fin_cases k <;> decide

lemma shufPerm_inj : Function.Injective shufPerm := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

lemma shufPerm_surj (σ : Equiv.Perm (Fin 4)) (h01 : σ 0 < σ 1) (h23 : σ 2 < σ 3) :
    ∃ k : Fin 6, shufPerm k = σ := by
  have hall : ∀ σ : Equiv.Perm (Fin 4), σ 0 < σ 1 → σ 2 < σ 3 → ∃ k : Fin 6, shufPerm k = σ := by
    decide
  exact hall σ h01 h23

def shufRegion (k : Fin 6) : Set (Fin 4 → ℝ) :=
  (permEquiv (shufPerm k).symm) ⁻¹' orderedSimplex 4

lemma measurableSet_shufRegion (k : Fin 6) : MeasurableSet (shufRegion k) :=
  (measurableSet_orderedSimplex 4).preimage (mp_permEquiv (shufPerm k).symm).measurable

lemma strictAnti_perm_unique {x : Fin 4 → ℝ} {σ τ : Equiv.Perm (Fin 4)}
    (hσ : StrictAnti (x ∘ σ.symm)) (hτ : StrictAnti (x ∘ τ.symm)) : σ = τ := by
  have hmono : StrictMono (τ ∘ σ.symm) := by
    intro i j hij
    have hlt : x (σ.symm j) < x (σ.symm i) := hσ hij
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have : σ.symm j = σ.symm i := τ.injective heq
      exact hij.ne (σ.symm.injective this).symm
    · have := hτ hgt
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      linarith
  have hid : (τ ∘ σ.symm : Fin 4 → Fin 4) = id := by
    have hge : ∀ i : Fin 4, i ≤ τ (σ.symm i) := by
      intro i
      induction i using Fin.induction with
      | zero => exact Fin.zero_le _
      | succ i ih =>
        have hlt : τ (σ.symm i.castSucc) < τ (σ.symm i.succ) := hmono (Fin.castSucc_lt_succ)
        exact Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt))
    have hle : ∀ i : Fin 4, τ (σ.symm i) ≤ i := by
      intro i
      by_contra hgt
      push Not at hgt
      have hsum : ∑ j : Fin 4, (j : ℕ) = ∑ j : Fin 4, ((τ (σ.symm j) : Fin 4) : ℕ) := by
        simpa [Function.comp] using (Equiv.sum_comp (σ.symm.trans τ) (fun j : Fin 4 => (j : ℕ))).symm
      have hlt_sum : ∑ j : Fin 4, (j : ℕ) < ∑ j : Fin 4, ((τ (σ.symm j) : Fin 4) : ℕ) :=
        Finset.sum_lt_sum (fun j _ => hge j) ⟨i, Finset.mem_univ i, hgt⟩
      omega
    ext i
    exact le_antisymm (hle i) (hge i)
  apply Equiv.ext
  intro i
  have := congrFun hid (σ i)
  simpa using this.symm

lemma shufRegion_pairwiseDisjoint :
    Pairwise (fun a b : Fin 6 => Disjoint (shufRegion a) (shufRegion b)) := by
  intro a b hab
  rw [Set.disjoint_left]
  intro x ha hb
  exact hab (shufPerm_inj (strictAnti_perm_unique ha hb))

lemma shufRegion_ae_eq :
    (⋃ k : Fin 6, shufRegion k : Set (Fin 4 → ℝ)) =ᵐ[volume]
      {x : Fin 4 → ℝ | x 1 < x 0 ∧ x 3 < x 2} := by
  have hsub : (⋃ k : Fin 6, shufRegion k) ⊆ {x : Fin 4 → ℝ | x 1 < x 0 ∧ x 3 < x 2} := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩
    have hanti : StrictAnti (x ∘ (shufPerm k).symm) := hk
    obtain ⟨h01, h23⟩ := shufPerm_lt k
    have h1 : x 1 < x 0 := by
      have := hanti h01
      simpa [Function.comp] using this
    have h2 : x 3 < x 2 := by
      have := hanti h23
      simpa [Function.comp] using this
    exact ⟨h1, h2⟩
  have hdiff : {x : Fin 4 → ℝ | x 1 < x 0 ∧ x 3 < x 2} \ (⋃ k : Fin 6, shufRegion k) ⊆
      ⋃ i : Fin 4, ⋃ j : Fin 4, ⋃ (_ : i ≠ j), {x : Fin 4 → ℝ | x i = x j} := by
    intro x ⟨⟨h01, h23⟩, hnot⟩
    by_contra hinj
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hinj
    have hxinj : Function.Injective x := by
      intro i j hij
      by_contra hne
      exact hinj i j hne hij
    let g : Fin 4 → ℝ := fun i => -x i
    let e := Tuple.sort g
    have hmono : Monotone (g ∘ e) := Tuple.monotone_sort g
    have hanti : StrictAnti (x ∘ e) := by
      intro i j hij
      have hle : -x (e i) ≤ -x (e j) := hmono hij.le
      have hne : x (e i) ≠ x (e j) := fun h => hij.ne (e.injective (hxinj h))
      change x (e j) < x (e i)
      exact lt_of_le_of_ne (by linarith) hne.symm
    have he01 : e.symm 0 < e.symm 1 := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact absurd (e.symm.injective heq) (by decide)
      · have := hanti hgt
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
        linarith
    have he23 : e.symm 2 < e.symm 3 := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact absurd (e.symm.injective heq) (by decide)
      · have := hanti hgt
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
        linarith
    obtain ⟨k, hk⟩ := shufPerm_surj e.symm he01 he23
    apply hnot
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    show StrictAnti (x ∘ (shufPerm k).symm)
    rw [hk, Equiv.symm_symm]
    exact hanti
  have hzero : volume ({x : Fin 4 → ℝ | x 1 < x 0 ∧ x 3 < x 2} \ (⋃ k : Fin 6, shufRegion k)) = 0 := by
    refine measure_mono_null hdiff ?_
    refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
    exact volume_hyperplane_zero hij
  exact Filter.EventuallyEq.symm (MeasureTheory.ae_eq_set.mpr ⟨hzero, by
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩)

lemma shuffle_identity {ε : ℝ} (hε : 0 < ε) :
    ‖J1 ε‖ ^ 2 = 2 * sumCosIntegral 2 ε + 4 * M2 ε := by
  let F : (Fin 4 → ℝ) → ℂ := fun x =>
    gfun ε (x 0) * starRingEnd ℂ (gfun ε (x 1)) *
      starRingEnd ℂ (gfun ε (x 2)) * gfun ε (x 3)
  have hF_int : Integrable F := by
    have h := integrable_gfun_fin (m := 4) hε ![true, false, false, true]
    refine h.congr ?_
    filter_upwards with x
    simp [F, Fin.prod_univ_four, mul_assoc]
  have hF_comp : ∀ k : Fin 6, Integrable (fun s : Fin 4 → ℝ => F (permEquiv (shufPerm k) s)) := by
    intro k
    exact ((mp_permEquiv (shufPerm k)).integrable_comp_emb (permEquiv (shufPerm k)).measurableEmbedding).mpr hF_int
  have hJ : J1 ε * starRingEnd ℂ (J1 ε) = ∫ x in ⋃ k : Fin 6, shufRegion k, F x := by
    rw [J1_mul_conj_eq_setIntegral ε]
    exact (MeasureTheory.setIntegral_congr_set shufRegion_ae_eq).symm
  have hUnion : ∫ x in ⋃ k : Fin 6, shufRegion k, F x =
      ∑ k : Fin 6, ∫ x in shufRegion k, F x :=
    MeasureTheory.integral_iUnion_fintype (μ := volume) (f := F)
      (s := shufRegion) measurableSet_shufRegion shufRegion_pairwiseDisjoint
      (fun _ => hF_int.integrableOn)
  have hTerm : ∀ k : Fin 6,
      ∫ x in shufRegion k, F x = ∫ s in orderedSimplex 4, F (permEquiv (shufPerm k) s) := by
    intro k
    have hmp := (mp_permEquiv (shufPerm k)).setIntegral_preimage_emb
      (permEquiv (shufPerm k)).measurableEmbedding F (shufRegion k)
    have hpre : (permEquiv (shufPerm k)) ⁻¹' shufRegion k = orderedSimplex 4 := by
      ext s
      simp only [Set.mem_preimage, shufRegion]
      have hcomp : permEquiv (shufPerm k).symm (permEquiv (shufPerm k) s) = s := by
        ext i; simp [permEquiv_apply]
      rw [hcomp]
    rw [hpre] at hmp
    exact hmp.symm
  have hNorm : ((‖J1 ε‖ ^ 2 : ℝ) : ℂ) = J1 ε * starRingEnd ℂ (J1 ε) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hSum : J1 ε * starRingEnd ℂ (J1 ε) =
      ∫ s in orderedSimplex 4, ∑ k : Fin 6, F (permEquiv (shufPerm k) s) := by
    rw [hJ, hUnion]
    simp_rw [hTerm]
    rw [← MeasureTheory.integral_finsetSum]
    intro k _
    exact (hF_comp k).integrableOn
  have hPointwise : ∀ s : Fin 4 → ℝ,
      (∑ k : Fin 6, F (permEquiv (shufPerm k) s)).re =
        2 * (gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
              gfun ε (s 2) * starRingEnd ℂ (gfun ε (s 3))).re +
        4 * (gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
              starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3)).re := by
    intro s
    have h0 : F (permEquiv (shufPerm 0) s) = gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3) := by
      simp [F, permEquiv_apply, shufPerm]
    have h1 : F (permEquiv (shufPerm 1) s) = gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3) := by
      have e0 : shufPerm 1 0 = 0 := by decide
      have e1 : shufPerm 1 1 = 2 := by decide
      have e2 : shufPerm 1 2 = 1 := by decide
      have e3 : shufPerm 1 3 = 3 := by decide
      simp only [F, permEquiv_apply, e0, e1, e2, e3]; ring
    have h2 : F (permEquiv (shufPerm 2) s) = gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        gfun ε (s 2) * starRingEnd ℂ (gfun ε (s 3)) := by
      have e0 : shufPerm 2 0 = 0 := by decide
      have e1 : shufPerm 2 1 = 3 := by decide
      have e2 : shufPerm 2 2 = 1 := by decide
      have e3 : shufPerm 2 3 = 2 := by decide
      simp only [F, permEquiv_apply, e0, e1, e2, e3]; ring
    have h3 : F (permEquiv (shufPerm 3) s) = starRingEnd ℂ (gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        gfun ε (s 2) * starRingEnd ℂ (gfun ε (s 3))) := by
      have e0 : shufPerm 3 0 = 1 := by decide
      have e1 : shufPerm 3 1 = 2 := by decide
      have e2 : shufPerm 3 2 = 0 := by decide
      have e3 : shufPerm 3 3 = 3 := by decide
      simp only [F, permEquiv_apply, e0, e1, e2, e3, map_mul, starRingEnd_self_apply]; ring
    have h4 : F (permEquiv (shufPerm 4) s) = starRingEnd ℂ (gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3)) := by
      have e0 : shufPerm 4 0 = 1 := by decide
      have e1 : shufPerm 4 1 = 3 := by decide
      have e2 : shufPerm 4 2 = 0 := by decide
      have e3 : shufPerm 4 3 = 2 := by decide
      simp only [F, permEquiv_apply, e0, e1, e2, e3, map_mul, starRingEnd_self_apply]; ring
    have h5 : F (permEquiv (shufPerm 5) s) = starRingEnd ℂ (gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3)) := by
      have e0 : shufPerm 5 0 = 2 := by decide
      have e1 : shufPerm 5 1 = 3 := by decide
      have e2 : shufPerm 5 2 = 0 := by decide
      have e3 : shufPerm 5 3 = 1 := by decide
      simp only [F, permEquiv_apply, e0, e1, e2, e3, map_mul, starRingEnd_self_apply]; ring
    rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
    simp only [Complex.add_re, Complex.conj_re]
    ring
  have hSumInt : IntegrableOn (fun s : Fin 4 → ℝ => ∑ k : Fin 6, F (permEquiv (shufPerm k) s))
      (orderedSimplex 4) :=
    (integrable_finsetSum _ fun k _ => hF_comp k).integrableOn
  have hKInt : IntegrableOn (fun s : Fin 4 → ℝ =>
      gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        gfun ε (s 2) * starRingEnd ℂ (gfun ε (s 3))) (orderedSimplex 4) := by
    have h := integrable_gfun_fin (m := 4) hε ![true, false, true, false]
    refine (h.congr ?_).integrableOn
    filter_upwards with s
    simp [Fin.prod_univ_four, mul_assoc]
  have hMInt : IntegrableOn (fun s : Fin 4 → ℝ =>
      gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3)) (orderedSimplex 4) := hF_int.integrableOn
  have hre := congrArg Complex.re (hNorm.trans hSum)
  simp only [Complex.ofReal_re] at hre
  rw [hre, show (∫ s in orderedSimplex 4, ∑ k : Fin 6, F (permEquiv (shufPerm k) s)).re =
      ∫ s in orderedSimplex 4, (∑ k : Fin 6, F (permEquiv (shufPerm k) s)).re from
      (Complex.reCLM.integral_comp_comm hSumInt).symm]
  simp_rw [hPointwise]
  have hKRe : IntegrableOn (fun s : Fin 4 → ℝ =>
      (gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        gfun ε (s 2) * starRingEnd ℂ (gfun ε (s 3))).re) (orderedSimplex 4) :=
    Complex.reCLM.integrable_comp hKInt
  have hMRe : IntegrableOn (fun s : Fin 4 → ℝ =>
      (gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3)).re) (orderedSimplex 4) :=
    Complex.reCLM.integrable_comp hMInt
  rw [integral_add (hKRe.const_mul 2) (hMRe.const_mul 4),
      integral_const_mul, integral_const_mul]
  have hKeq : (∫ s in orderedSimplex 4,
      (gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        gfun ε (s 2) * starRingEnd ℂ (gfun ε (s 3))).re) = sumCosIntegral 2 ε := by
    rw [← K2C_re hε, K2C]
    exact Complex.reCLM.integral_comp_comm hKInt
  have hMeq : (∫ s in orderedSimplex 4,
      (gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1)) *
        starRingEnd ℂ (gfun ε (s 2)) * gfun ε (s 3)).re) = M2 ε := by
    unfold M2 M2C
    exact Complex.reCLM.integral_comp_comm hMInt
  rw [hKeq, hMeq]

/-! ## Section 3: Exact value of `‖J1 ε‖ ^ 2` -/

lemma norm_J1_sq {ε : ℝ} (hε : 0 < ε) :
    ‖J1 ε‖ ^ 2 = Real.pi ^ 2 / (4 * (ε ^ 2 + 1)) := by
  let F2 : (Fin 2 → ℝ) → ℂ := fun s => gfun ε (s 0) * starRingEnd ℂ (gfun ε (s 1))
  have hF2_int : Integrable F2 := by
    have h := integrable_gfun_fin (m := 2) hε ![true, false]
    refine h.congr ?_
    filter_upwards with s
    simp [F2, Fin.prod_univ_two]
  have hswap : starRingEnd ℂ (J1 ε) =
      ∫ s in {s : Fin 2 → ℝ | s 0 < s 1}, F2 s := by
    have hconj : starRingEnd ℂ (J1 ε) =
        ∫ s in orderedSimplex 2, F2 (permEquiv (Equiv.swap 0 1) s) := by
      unfold J1
      rw [← integral_conj]
      congr 1; ext s
      simp [F2, permEquiv_apply, mul_comm]
    rw [hconj]
    have hmp := (mp_permEquiv (Equiv.swap 0 1)).setIntegral_preimage_emb
      (permEquiv (Equiv.swap 0 1)).measurableEmbedding F2 {s : Fin 2 → ℝ | s 0 < s 1}
    have hpre : (permEquiv (Equiv.swap 0 1)) ⁻¹' {s : Fin 2 → ℝ | s 0 < s 1} = orderedSimplex 2 := by
      ext s
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, permEquiv_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, orderedSimplex, StrictAnti]
      constructor
      · intro h i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      · intro h
        exact h (show (0 : Fin 2) < 1 by decide)
    rw [hpre] at hmp
    exact hmp
  have hdisj : Disjoint (orderedSimplex 2) {s : Fin 2 → ℝ | s 0 < s 1} := by
    rw [Set.disjoint_left]
    intro s h1 h2
    have h1' : s 1 < s 0 := h1 (show (0 : Fin 2) < 1 by decide)
    linarith [show s 0 < s 1 from h2]
  have hae : (orderedSimplex 2 ∪ {s : Fin 2 → ℝ | s 0 < s 1} : Set (Fin 2 → ℝ)) =ᵐ[volume]
      Set.univ := by
    refine MeasureTheory.ae_eq_set.mpr ⟨by simp, ?_⟩
    refine measure_mono_null ?_ (volume_hyperplane_zero (m := 2) (i := 0) (j := 1) (by decide))
    intro s ⟨_, hnot⟩
    simp only [Set.mem_union, orderedSimplex, Set.mem_ofPred_eq, not_or] at hnot
    rcases lt_trichotomy (s 0) (s 1) with hlt | heq | hgt
    · exact absurd hlt hnot.2
    · exact heq
    · exfalso
      apply hnot.1
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  have hsum : J1 ε + starRingEnd ℂ (J1 ε) = cC ε * starRingEnd ℂ (cC ε) := by
    rw [hswap, J1, ← MeasureTheory.setIntegral_union hdisj
      (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1))
      hF2_int.integrableOn hF2_int.integrableOn,
      MeasureTheory.setIntegral_congr_set hae, MeasureTheory.setIntegral_univ]
    have hmp := (MeasureTheory.volume_preserving_finTwoArrow ℝ).integral_comp
      (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
      (fun p : ℝ × ℝ => gfun ε p.1 * starRingEnd ℂ (gfun ε p.2))
    have hprod : ∫ p : ℝ × ℝ, gfun ε p.1 * starRingEnd ℂ (gfun ε p.2) =
        cC ε * starRingEnd ℂ (cC ε) := by
      rw [Measure.volume_eq_prod]
      have := MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (f := gfun ε) (g := fun s => starRingEnd ℂ (gfun ε s))
      rw [this, cC, ← integral_conj]
    rw [← hprod, ← hmp]
    rfl
  have hreal : starRingEnd ℂ (J1 ε) = J1 ε := by
    let negMap : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
      (MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.neg ℝ).trans
        (permEquiv (Equiv.swap 0 1))
    have hmp_neg : MeasurePreserving negMap volume volume := by
      refine (mp_permEquiv (Equiv.swap 0 1)).comp ?_
      exact MeasureTheory.volume_preserving_pi fun _ => Measure.measurePreserving_neg volume
    have hpre : negMap ⁻¹' orderedSimplex 2 = orderedSimplex 2 := by
      ext s
      simp only [Set.mem_preimage, orderedSimplex, Set.mem_ofPred_eq, StrictAnti]
      have h0 : negMap s 0 = -s 1 := rfl
      have h1 : negMap s 1 = -s 0 := rfl
      constructor
      · intro h i j hij
        have hlt := h (show (0 : Fin 2) < 1 by decide)
        rw [h0, h1] at hlt
        fin_cases i <;> fin_cases j <;> simp_all
      · intro h i j hij
        have hlt := h (show (0 : Fin 2) < 1 by decide)
        fin_cases i <;> fin_cases j <;> simp_all
    have hmp := hmp_neg.setIntegral_preimage_emb negMap.measurableEmbedding F2 (orderedSimplex 2)
    rw [hpre] at hmp
    rw [J1, ← integral_conj]
    rw [← hmp]
    congr 1; ext s
    have h0 : negMap s 0 = -s 1 := rfl
    have h1 : negMap s 1 = -s 0 := rfl
    simp [F2, h0, h1, gfun_neg, mul_comm]
  have hJre : J1 ε = ((‖cC ε‖ ^ 2 / 2 : ℝ) : ℂ) := by
    have h2 : (2 : ℂ) * J1 ε = ((‖cC ε‖ ^ 2 : ℝ) : ℂ) := by
      have : J1 ε + J1 ε = cC ε * starRingEnd ℂ (cC ε) := by
        simpa [hreal] using hsum
      rw [← two_mul] at this
      rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : J1 ε = ((‖cC ε‖ ^ 2 : ℝ) : ℂ) / 2 := by
      apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
      rw [h2]; ring
    simpa using this
  rw [hJre, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
    norm_cC_sq hε, div_pow, Real.sq_sqrt (by positivity)]
  have heps : ε ^ 2 + 1 ≠ 0 := by positivity
  field_simp [heps]
  ring

/-! ## Section 4: Closed form for `M2C ε`, `M2 ε`, and `M2 ε → 0` -/

noncomputable def Hfun (ε : ℝ) (s : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..s, starRingEnd ℂ (gfun ε t)

lemma continuous_Hfun (ε : ℝ) : Continuous (Hfun ε) := by
  unfold Hfun
  exact intervalIntegral.continuous_primitive
    (fun a b => (Complex.continuous_conj.comp (continuous_gfun ε)).intervalIntegrable a b) 0

lemma Hfun_neg (ε s : ℝ) : Hfun ε (-s) = -Hfun ε s := by
  unfold Hfun
  rw [intervalIntegral.integral_symm]
  congr 1
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s)
    (fun t => starRingEnd ℂ (gfun ε t))
  simp only [neg_zero] at hcomp
  rw [← hcomp]
  congr 1; ext t
  rw [gfun_neg]

lemma norm_Hfun_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ‖Hfun ε s‖ ≤ ∫ t : ℝ, Real.exp (-ε * t ^ 2) := by
  unfold Hfun
  calc
    ‖∫ t in (0 : ℝ)..s, starRingEnd ℂ (gfun ε t)‖
      ≤ |∫ t in (0 : ℝ)..s, ‖starRingEnd ℂ (gfun ε t)‖| :=
        intervalIntegral.norm_integral_le_abs_integral_norm
    _ = ∫ t in Set.uIoc 0 s, Real.exp (-ε * t ^ 2) := by
        have hpos : ∀ t : ℝ, ‖starRingEnd ℂ (gfun ε t)‖ = Real.exp (-ε * t ^ 2) := fun t => by
          rw [Complex.norm_conj, norm_gfun]
        simp_rw [hpos]
        rcases le_total 0 s with hs | hs
        · rw [Set.uIoc_of_le hs, intervalIntegral.integral_of_le hs,
            abs_of_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t _ => (Real.exp_pos _).le)]
        · rw [Set.uIoc_of_ge hs, intervalIntegral.integral_of_ge hs, abs_neg,
            abs_of_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t _ => (Real.exp_pos _).le)]
    _ ≤ ∫ t : ℝ, Real.exp (-ε * t ^ 2) :=
        MeasureTheory.setIntegral_le_integral (integrable_exp_neg_mul_sq hε)
          (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)

lemma Hfun_scale {ε s : ℝ} (hs : 0 < s) :
    Hfun ε s = (s : ℂ) * ∫ u in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (gfun ε (s * u)) := by
  unfold Hfun
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun t => starRingEnd ℂ (gfun ε t)) hs.ne'
  simp only [mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv] at hcomp
  rw [hcomp]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp [hsC]

/-- Symmetric triangle integral on `ℝ × ℝ`: for a symmetric integrable function `G`,
`∫_{p.2 < p.1} G p = (1/2) * ∫ p, G p`. -/
lemma integral_triangle_symm {G : ℝ × ℝ → ℂ} (hInt : Integrable G)
    (hsym : ∀ x y : ℝ, G (x, y) = G (y, x)) :
    ∫ p in {p : ℝ × ℝ | p.2 < p.1}, G p = (1 / 2 : ℂ) * ∫ p : ℝ × ℝ, G p := by
  have hswap : ∫ p in {p : ℝ × ℝ | p.2 < p.1}, G p =
      ∫ p in {p : ℝ × ℝ | p.1 < p.2}, G p := by
    have hmp := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).setIntegral_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding G {p : ℝ × ℝ | p.1 < p.2}
    have hpre : Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 < p.2} = {p : ℝ × ℝ | p.2 < p.1} := rfl
    rw [hpre] at hmp
    rw [Measure.volume_eq_prod, ← hmp]
    congr 1; ext ⟨x, y⟩
    exact hsym x y
  have hdisj : Disjoint {p : ℝ × ℝ | p.2 < p.1} {p : ℝ × ℝ | p.1 < p.2} := by
    rw [Set.disjoint_left]
    intro p h1 h2
    linarith [show p.2 < p.1 from h1, show p.1 < p.2 from h2]
  have hae : ({p : ℝ × ℝ | p.2 < p.1} ∪ {p : ℝ × ℝ | p.1 < p.2} : Set (ℝ × ℝ)) =ᵐ[volume]
      Set.univ := by
    refine MeasureTheory.ae_eq_set.mpr ⟨by simp, ?_⟩
    refine measure_mono_null ?_ volume_diag_zero
    intro p ⟨_, hnot⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
    show p.1 = p.2
    linarith [show p.1 ≤ p.2 from not_lt.mp hnot.1, show p.2 ≤ p.1 from not_lt.mp hnot.2]
  have h2 : (∫ p in {p : ℝ × ℝ | p.2 < p.1}, G p) + (∫ p in {p : ℝ × ℝ | p.2 < p.1}, G p) =
      ∫ p : ℝ × ℝ, G p := by
    conv_lhs => rhs; rw [hswap]
    rw [← MeasureTheory.setIntegral_union hdisj
      (measurableSet_lt measurable_fst measurable_snd) hInt.integrableOn hInt.integrableOn,
      MeasureTheory.setIntegral_congr_set hae, MeasureTheory.setIntegral_univ]
  have : (2 : ℂ) * ∫ p in {p : ℝ × ℝ | p.2 < p.1}, G p = ∫ p : ℝ × ℝ, G p := by
    rw [two_mul]; exact h2
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [this]; ring

lemma integral_inner_triangle {ε a b : ℝ} (hab : a < b) :
    ∫ q in {q : ℝ × ℝ | a < q.2 ∧ q.2 < q.1 ∧ q.1 < b},
      starRingEnd ℂ (gfun ε q.1) * starRingEnd ℂ (gfun ε q.2) =
    (Hfun ε b - Hfun ε a) ^ 2 / 2 := by
  let h : ℝ → ℂ := fun t => starRingEnd ℂ (gfun ε t)
  have hh_cont : Continuous h := Complex.continuous_conj.comp (continuous_gfun ε)
  let sqSet : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo a b
  let G : ℝ × ℝ → ℂ := sqSet.indicator (fun q => h q.1 * h q.2)
  have hG_int : Integrable G := by
    rw [integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)]
    exact (((hh_cont.comp continuous_fst).mul (hh_cont.comp continuous_snd)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hG_sym : ∀ x y : ℝ, G (x, y) = G (y, x) := by
    intro x y
    by_cases hxy : (x, y) ∈ sqSet
    · have hyx : (y, x) ∈ sqSet := ⟨hxy.2, hxy.1⟩
      simp [G, hxy, hyx, mul_comm]
    · have hyx : (y, x) ∉ sqSet := fun h => hxy ⟨h.2, h.1⟩
      simp [G, hxy, hyx]
  have htri := integral_triangle_symm hG_int hG_sym
  have hleft : ∫ q in {q : ℝ × ℝ | q.2 < q.1}, G q =
      ∫ q in {q : ℝ × ℝ | a < q.2 ∧ q.2 < q.1 ∧ q.1 < b}, h q.1 * h q.2 := by
    rw [MeasureTheory.setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    have hset : ({q : ℝ × ℝ | q.2 < q.1} ∩ sqSet) =
        {q : ℝ × ℝ | a < q.2 ∧ q.2 < q.1 ∧ q.1 < b} := by
      ext ⟨q1, q2⟩
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, sqSet, Set.mem_prod, Set.mem_Ioo]
      constructor
      · rintro ⟨h12, ⟨ha1, h1b⟩, ⟨ha2, h2b⟩⟩
        exact ⟨ha2, h12, h1b⟩
      · rintro ⟨ha2, h21, h1b⟩
        exact ⟨h21, ⟨ha2.trans h21, h1b⟩, ⟨ha2, h21.trans h1b⟩⟩
    rw [hset]
  have hright : ∫ q : ℝ × ℝ, G q = (Hfun ε b - Hfun ε a) ^ 2 := by
    rw [MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul, ← sq]
    congr 1
    rw [MeasureTheory.setIntegral_congr_set (MeasureTheory.Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))),
      ← intervalIntegral.integral_of_le hab.le]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := volume) 0 a)
      (hh_cont.intervalIntegrable (μ := volume) a b)
    exact eq_sub_of_add_eq' hadj
  rw [hleft, hright] at htri
  rw [htri]; ring

def pairPerm : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 1 2

/-- Coordinate equivalence `(Fin 4 → ℝ) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ))` sending
`s ↦ ((s 0, s 3), (s 1, s 2))`. -/
noncomputable def eFin4ToPairs : (Fin 4 → ℝ) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (permEquiv pairPerm).trans
    (eFin4To22.trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.finTwoArrow) (MeasurableEquiv.finTwoArrow)))

lemma mp_eFin4ToPairs : MeasurePreserving eFin4ToPairs volume volume := by
  unfold eFin4ToPairs
  refine (MeasurePreserving.prod
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)).comp
    (mp_eFin4To22.comp (mp_permEquiv _))

lemma eFin4ToPairs_apply (s : Fin 4 → ℝ) :
    eFin4ToPairs s = ((s 0, s 3), (s 1, s 2)) := by
  have h0 : pairPerm 0 = 0 := by decide
  have h1 : pairPerm 1 = 3 := by decide
  have h2 : pairPerm 2 = 1 := by decide
  have h3 : pairPerm 3 = 2 := by decide
  change (((permEquiv pairPerm s 0, permEquiv pairPerm s 1),
    (permEquiv pairPerm s 2, permEquiv pairPerm s 3))) = ((s 0, s 3), (s 1, s 2))
  simp [permEquiv_apply, h0, h1, h2, h3]

lemma M2C_eq_cC_mul_Ioi {ε : ℝ} (hε : 0 < ε) :
    M2C ε = cC ε * ∫ s in Set.Ioi (0 : ℝ), gfun ε s * Hfun ε s ^ 2 := by
  let S4 : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {pq | pq.1.2 < pq.1.1 ∧ pq.1.2 < pq.2.2 ∧ pq.2.2 < pq.2.1 ∧ pq.2.1 < pq.1.1}
  have hS4_meas : MeasurableSet S4 := by
    refine ((measurableSet_lt (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_fst)).inter ?_)
    refine ((measurableSet_lt (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)).inter ?_)
    exact (measurableSet_lt (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst))
  have hpre : eFin4ToPairs ⁻¹' S4 = orderedSimplex 4 := by
    ext s
    simp only [Set.mem_preimage, S4, Set.mem_ofPred_eq, eFin4ToPairs_apply, orderedSimplex,
      StrictAnti]
    constructor
    · rintro ⟨h30, h32, h21, h10⟩ i j hij
      fin_cases i <;> fin_cases j <;> simp_all <;> linarith
    · intro h
      exact ⟨h (show (0 : Fin 4) < 3 by decide), h (show (2 : Fin 4) < 3 by decide),
        h (show (1 : Fin 4) < 2 by decide), h (show (0 : Fin 4) < 1 by decide)⟩
  let Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun pq =>
    gfun ε pq.1.1 * gfun ε pq.1.2 * starRingEnd ℂ (gfun ε pq.2.1) * starRingEnd ℂ (gfun ε pq.2.2)
  have hΦ_int : Integrable Φ := by
    have h1 : Integrable (fun p : ℝ × ℝ => gfun ε p.1 * gfun ε p.2) :=
      (integrable_gfun hε).mul_prod (integrable_gfun hε)
    have h2 : Integrable (fun q : ℝ × ℝ => starRingEnd ℂ (gfun ε q.1) * starRingEnd ℂ (gfun ε q.2)) :=
      (integrable_conj_gfun hε).mul_prod (integrable_conj_gfun hε)
    have hprod := h1.mul_prod h2
    refine hprod.congr ?_
    filter_upwards with pq
    simp [Φ, mul_assoc]
  have hM1 : M2C ε = ∫ pq in S4, Φ pq := by
    have hmp := mp_eFin4ToPairs.setIntegral_preimage_emb eFin4ToPairs.measurableEmbedding Φ S4
    rw [hpre] at hmp
    rw [← hmp, M2C]
    congr 1; ext s
    simp [Φ, eFin4ToPairs_apply]
    ring
  have hFub : ∫ pq in S4, Φ pq =
      ∫ p in {p : ℝ × ℝ | p.2 < p.1},
        gfun ε p.1 * gfun ε p.2 * ((Hfun ε p.1 - Hfun ε p.2) ^ 2 / 2) := by
    rw [← MeasureTheory.integral_indicator hS4_meas, Measure.volume_eq_prod,
      MeasureTheory.integral_prod _ (hΦ_int.indicator hS4_meas)]
    rw [← MeasureTheory.integral_indicator (measurableSet_lt measurable_snd measurable_fst)]
    congr 1; ext p
    by_cases hp : p.2 < p.1
    · have hind : (fun q : ℝ × ℝ => S4.indicator Φ (p, q)) =
          ({q : ℝ × ℝ | p.2 < q.2 ∧ q.2 < q.1 ∧ q.1 < p.1}).indicator
            (fun q => (gfun ε p.1 * gfun ε p.2) *
              (starRingEnd ℂ (gfun ε q.1) * starRingEnd ℂ (gfun ε q.2))) := by
        ext q
        by_cases hq : p.2 < q.2 ∧ q.2 < q.1 ∧ q.1 < p.1
        · have hpq : (p, q) ∈ S4 := ⟨hp, hq⟩
          simp [hpq, hq, Φ, mul_assoc]
        · have hpq : (p, q) ∉ S4 := fun h => hq h.2
          simp [hpq, hq]
      rw [hind, Set.indicator_of_mem (show p ∈ {a : ℝ × ℝ | a.2 < a.1} from hp)]
      have hmeasQ : MeasurableSet {q : ℝ × ℝ | p.2 < q.2 ∧ q.2 < q.1 ∧ q.1 < p.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          ((measurableSet_lt measurable_snd measurable_fst).inter
            (measurableSet_lt measurable_fst measurable_const))
      rw [MeasureTheory.integral_indicator hmeasQ, MeasureTheory.integral_const_mul,
        integral_inner_triangle hp]
    · have hind : ∀ q : ℝ × ℝ, S4.indicator Φ (p, q) = 0 := fun q =>
        Set.indicator_of_notMem (fun h => hp h.1) _
      simp [hind, Set.indicator_of_notMem (show p ∉ {a : ℝ × ℝ | a.2 < a.1} from hp)]
  let C := ∫ t : ℝ, Real.exp (-ε * t ^ 2)
  have hH_int1 : Integrable (fun s : ℝ => gfun ε s * Hfun ε s) := by
    refine ((integrable_exp_neg_mul_sq hε).const_mul C).mono'
      ((continuous_gfun ε).mul (continuous_Hfun ε)).aestronglyMeasurable ?_
    filter_upwards with s
    rw [norm_mul, norm_gfun, mul_comm C]
    exact mul_le_mul_of_nonneg_left (norm_Hfun_le hε s) (Real.exp_pos _).le
  have hH_int2 : Integrable (fun s : ℝ => gfun ε s * Hfun ε s ^ 2) := by
    refine ((integrable_exp_neg_mul_sq hε).const_mul (C ^ 2)).mono'
      ((continuous_gfun ε).mul ((continuous_Hfun ε).pow 2)).aestronglyMeasurable ?_
    filter_upwards with s
    rw [norm_mul, norm_pow, norm_gfun, mul_comm (C ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_Hfun_le hε s) 2)
      (Real.exp_pos _).le
  have ha : Integrable (fun p : ℝ × ℝ => (gfun ε p.1 * Hfun ε p.1 ^ 2) * gfun ε p.2) :=
    hH_int2.mul_prod (integrable_gfun hε)
  have hb : Integrable (fun p : ℝ × ℝ => (gfun ε p.1 * Hfun ε p.1) * (gfun ε p.2 * Hfun ε p.2)) :=
    hH_int1.mul_prod hH_int1
  have hc : Integrable (fun p : ℝ × ℝ => gfun ε p.1 * (gfun ε p.2 * Hfun ε p.2 ^ 2)) :=
    (integrable_gfun hε).mul_prod hH_int2
  have hOuterInt : Integrable (fun p : ℝ × ℝ =>
      gfun ε p.1 * gfun ε p.2 * ((Hfun ε p.1 - Hfun ε p.2) ^ 2 / 2)) := by
    refine (((ha.sub (hb.const_mul 2)).add hc).div_const 2).congr ?_
    filter_upwards with p
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hOuterSym : ∀ x y : ℝ,
      gfun ε x * gfun ε y * ((Hfun ε x - Hfun ε y) ^ 2 / 2) =
      gfun ε y * gfun ε x * ((Hfun ε y - Hfun ε x) ^ 2 / 2) := by
    intro x y; ring
  rw [hM1, hFub, integral_triangle_symm hOuterInt hOuterSym]
  have hIntEq : ∫ p : ℝ × ℝ, gfun ε p.1 * gfun ε p.2 * ((Hfun ε p.1 - Hfun ε p.2) ^ 2 / 2) =
      ((∫ p : ℝ × ℝ, (gfun ε p.1 * Hfun ε p.1 ^ 2) * gfun ε p.2) -
        2 * (∫ p : ℝ × ℝ, (gfun ε p.1 * Hfun ε p.1) * (gfun ε p.2 * Hfun ε p.2)) +
        (∫ p : ℝ × ℝ, gfun ε p.1 * (gfun ε p.2 * Hfun ε p.2 ^ 2))) / 2 := by
    have hfun : (fun p : ℝ × ℝ => gfun ε p.1 * gfun ε p.2 * ((Hfun ε p.1 - Hfun ε p.2) ^ 2 / 2)) =
        (fun p : ℝ × ℝ => ((gfun ε p.1 * Hfun ε p.1 ^ 2) * gfun ε p.2 -
          2 * ((gfun ε p.1 * Hfun ε p.1) * (gfun ε p.2 * Hfun ε p.2)) +
          gfun ε p.1 * (gfun ε p.2 * Hfun ε p.2 ^ 2)) / 2) := by
      ext p; ring
    rw [hfun, integral_div]
    congr 1
    have hab' : Integrable (fun p : ℝ × ℝ =>
        (gfun ε p.1 * Hfun ε p.1 ^ 2) * gfun ε p.2 -
          2 * ((gfun ε p.1 * Hfun ε p.1) * (gfun ε p.2 * Hfun ε p.2))) :=
      ha.sub (hb.const_mul 2)
    rw [integral_add hab' hc, integral_sub ha (hb.const_mul 2), integral_const_mul]
  rw [hIntEq]
  have hpa : ∫ p : ℝ × ℝ, (gfun ε p.1 * Hfun ε p.1 ^ 2) * gfun ε p.2 =
      (∫ s : ℝ, gfun ε s * Hfun ε s ^ 2) * cC ε := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun s => gfun ε s * Hfun ε s ^ 2) (g := gfun ε)
  have hpb : ∫ p : ℝ × ℝ, (gfun ε p.1 * Hfun ε p.1) * (gfun ε p.2 * Hfun ε p.2) =
      (∫ s : ℝ, gfun ε s * Hfun ε s) * (∫ s : ℝ, gfun ε s * Hfun ε s) := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun s => gfun ε s * Hfun ε s) (g := fun s => gfun ε s * Hfun ε s)
  have hpc : ∫ p : ℝ × ℝ, gfun ε p.1 * (gfun ε p.2 * Hfun ε p.2 ^ 2) =
      cC ε * (∫ s : ℝ, gfun ε s * Hfun ε s ^ 2) := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := gfun ε) (g := fun s => gfun ε s * Hfun ε s ^ 2)
  rw [hpa, hpb, hpc]
  have hodd : ∫ s : ℝ, gfun ε s * Hfun ε s = 0 := by
    have hneg : ∫ s : ℝ, gfun ε (-s) * Hfun ε (-s) = ∫ s : ℝ, gfun ε s * Hfun ε s :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun s : ℝ => gfun ε s * Hfun ε s)
    have hflip : (fun s : ℝ => gfun ε (-s) * Hfun ε (-s)) = (fun s : ℝ => -(gfun ε s * Hfun ε s)) := by
      ext s; rw [gfun_neg, Hfun_neg, mul_neg]
    rw [hflip, integral_neg] at hneg
    have : (2 : ℂ) * ∫ s : ℝ, gfun ε s * Hfun ε s = 0 := by
      rw [two_mul]; exact add_eq_zero_iff_neg_eq.mpr hneg
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  rw [hodd, mul_zero, mul_zero, sub_zero]
  have heven : ∫ s : ℝ, gfun ε s * Hfun ε s ^ 2 =
      2 * ∫ s in Set.Ioi (0 : ℝ), gfun ε s * Hfun ε s ^ 2 := by
    have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hH_int2
    have hcomp : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := Set.compl_Ioi
    rw [hcomp] at hsplit
    have hIic : ∫ s in Set.Iic (0 : ℝ), gfun ε s * Hfun ε s ^ 2 =
        ∫ s in Set.Ioi (0 : ℝ), gfun ε s * Hfun ε s ^ 2 := by
      rw [MeasureTheory.integral_Iic_eq_integral_Iio]
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun s : ℝ => gfun ε s * Hfun ε s ^ 2) (Set.Ioi 0)
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
        ext s; simp
      rw [hpre] at hmp
      rw [← hmp]
      congr 1; ext s
      simp [gfun_neg, Hfun_neg]
    rw [hIic, ← two_mul] at hsplit
    exact hsplit.symm
  rw [heven]
  ring

lemma Ioi_gfun_Hfun_sq_eq {ε : ℝ} (hε : 0 < ε) :
    ∫ s in Set.Ioi (0 : ℝ), gfun ε s * Hfun ε s ^ 2 =
      ((Real.sqrt Real.pi : ℂ) / 4) *
        ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
          1 / ((aC ε + bC ε * ((v : ℂ) ^ 2 + (u : ℂ) ^ 2)) *
            (aC ε + bC ε * ((v : ℂ) ^ 2 + (u : ℂ) ^ 2)) ^ (1 / 2 : ℂ)) := by
  let Q : Set (ℝ × ℝ) := Set.Ioc 0 1 ×ˢ Set.Ioc 0 1
  let K : ℝ × (ℝ × ℝ) → ℂ := fun sp =>
    (sp.1 : ℂ) ^ 2 * Complex.exp (-(aC ε + bC ε * ((sp.2.1 : ℂ) ^ 2 + (sp.2.2 : ℂ) ^ 2)) * (sp.1 : ℂ) ^ 2)
  have hQ_fin : volume Q < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  have hK_int : Integrable K ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict Q)) := by
    have hdom : Integrable (fun sp : ℝ × (ℝ × ℝ) => sp.1 ^ 2 * Real.exp (-ε * sp.1 ^ 2))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict Q)) := by
      have h1 : Integrable (fun s : ℝ => s ^ 2 * Real.exp (-ε * s ^ 2))
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (integrable_sq_mul_exp_neg_mul_sq hε).integrableOn
      have h2 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (volume.restrict Q) :=
        integrableOn_const (hs := hQ_fin.ne)
      simpa using h1.mul_prod h2
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards with ⟨s, u, v⟩
    simp only [K, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_exp]
    have hre : (-(aC ε + bC ε * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) * (s : ℂ) ^ 2).re =
        -(ε * (1 + u ^ 2 + v ^ 2)) * s ^ 2 := by
      simp [aC, bC, ← Complex.ofReal_pow]
      ring
    rw [hre]
    gcongr
    nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg s]
  have hStep1 : ∫ s in Set.Ioi (0 : ℝ), gfun ε s * Hfun ε s ^ 2 =
      ∫ s in Set.Ioi (0 : ℝ), ∫ p in Q, K (s, p) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [Hfun_scale hs, mul_pow, ← mul_assoc,
      sq (∫ u in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (gfun ε (s * u))),
      Measure.volume_eq_prod, ← MeasureTheory.setIntegral_prod_mul, ← MeasureTheory.integral_const_mul]
    congr 1; ext ⟨u, v⟩
    rw [conj_gfun, conj_gfun]
    simp only [K, gfun]
    rw [← Complex.exp_add, mul_comm (Complex.exp (-aC ε * (s : ℂ) ^ 2)) ((s : ℂ) ^ 2), mul_assoc,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hStep1]
  have hFub : ∫ s in Set.Ioi (0 : ℝ), ∫ p in Q, K (s, p) =
      ∫ p in Q, ∫ s in Set.Ioi (0 : ℝ), K (s, p) :=
    MeasureTheory.integral_integral_swap hK_int
  rw [hFub]
  have hInner : ∀ p ∈ Q,
      ∫ s in Set.Ioi (0 : ℝ), K (s, p) =
        ((Real.sqrt Real.pi : ℂ) / 4) *
          (1 / ((aC ε + bC ε * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            (aC ε + bC ε * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) ^ (1 / 2 : ℂ))) := by
    intro p _
    have hre : 0 < (aC ε + bC ε * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)).re := by
      have : (aC ε + bC ε * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)).re =
          ε * (1 + p.1 ^ 2 + p.2 ^ 2) := by
        simp [aC, bC, ← Complex.ofReal_pow]; ring
      rw [this]
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have hz0 : aC ε + bC ε * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) ≠ 0 := by
      intro h; rw [h] at hre; simp at hre
    rw [show (∫ s in Set.Ioi (0 : ℝ), K (s, p)) =
        (Real.sqrt Real.pi : ℂ) /
          (4 * (aC ε + bC ε * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            (aC ε + bC ε * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) ^ (1 / 2 : ℂ)) from
        integral_sq_mul_cexp_Ioi hre]
    field_simp [hz0, cpow_half_ne_zero hz0]
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) hInner,
    MeasureTheory.integral_const_mul]
  congr 1
  have hIntQ : IntegrableOn (fun p : ℝ × ℝ =>
      1 / ((aC ε + bC ε * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        (aC ε + bC ε * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) ^ (1 / 2 : ℂ))) Q := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        1 / ((aC ε + bC ε * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          (aC ε + bC ε * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) ^ (1 / 2 : ℂ)))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
      intro p _
      have hre : 0 < (aC ε + bC ε * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)).re := by
        have : (aC ε + bC ε * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)).re =
            ε * (1 + p.1 ^ 2 + p.2 ^ 2) := by
          simp [aC, bC, ← Complex.ofReal_pow]; ring
        rw [this]; nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hz0 : aC ε + bC ε * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) ≠ 0 := by
        intro h; rw [h] at hre; simp at hre
      refine ContinuousAt.continuousWithinAt ?_
      refine continuousAt_const.div ?_ (mul_ne_zero hz0 (cpow_half_ne_zero hz0))
      have hf : ContinuousAt (fun q : ℝ × ℝ => aC ε + bC ε * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2)) p := by
        fun_prop
      exact hf.mul (ContinuousAt.comp (g := fun w : ℂ => w ^ (1 / 2 : ℂ))
        (continuousAt_cpow_half (Or.inl hre)) hf)
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hIntQ)]
  rw [← intervalIntegral.integral_of_le zero_le_one]
  congr 1; ext v
  rw [← intervalIntegral.integral_of_le zero_le_one]

/-! ### Exact evaluation of the 2D integral over `[0, 1] × [0, 1]` via FTC -/

lemma inner_u_integral {ε v : ℝ} (hε : 0 < ε) :
    ∫ u in (0 : ℝ)..1,
      1 / ((aC ε + bC ε * ((v : ℂ) ^ 2 + (u : ℂ) ^ 2)) *
        (aC ε + bC ε * ((v : ℂ) ^ 2 + (u : ℂ) ^ 2)) ^ (1 / 2 : ℂ)) =
    1 / ((aC ε + bC ε * (v : ℂ) ^ 2) *
      (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ)) := by
  let A : ℂ := aC ε + bC ε * (v : ℂ) ^ 2
  have hA_re : 0 < A.re := by
    have : A.re = ε * (1 + v ^ 2) := by simp [A, aC, bC, ← Complex.ofReal_pow]; ring
    rw [this]; nlinarith [sq_nonneg v]
  have hA0 : A ≠ 0 := by intro h; rw [h] at hA_re; simp at hA_re
  let F : ℝ → ℂ := fun u => (u : ℂ) / (A * (A + bC ε * (u : ℂ) ^ 2) ^ (1 / 2 : ℂ))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F
        (1 / ((aC ε + bC ε * ((v : ℂ) ^ 2 + (u : ℂ) ^ 2)) *
          (aC ε + bC ε * ((v : ℂ) ^ 2 + (u : ℂ) ^ 2)) ^ (1 / 2 : ℂ))) u := by
    intro u _
    have hre : 0 < (A + bC ε * (u : ℂ) ^ 2).re := by
      have : (A + bC ε * (u : ℂ) ^ 2).re = ε * (1 + v ^ 2 + u ^ 2) := by
        simp [A, aC, bC, ← Complex.ofReal_pow]; ring
      rw [this]; nlinarith [sq_nonneg v, sq_nonneg u]
    have hz0 : A + bC ε * (u : ℂ) ^ 2 ≠ 0 := by intro h; rw [h] at hre; simp at hre
    have hsq : ((A + bC ε * (u : ℂ) ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = A + bC ε * (u : ℂ) ^ 2 :=
      cpow_half_sq hz0
    have hr0 : (A + bC ε * (u : ℂ) ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero hz0
    have hu : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have hbase : HasDerivAt (fun t : ℝ => A + bC ε * (t : ℂ) ^ 2) (2 * bC ε * (u : ℂ)) u := by
      have h1 := ((hu.pow 2).const_mul (bC ε)).const_add A
      have heq : bC ε * (↑(2 : ℕ) * (u : ℂ) ^ (2 - 1) * 1) = 2 * bC ε * (u : ℂ) := by
        norm_num; ring
      rwa [heq] at h1
    have hroot := hasDerivAt_cpow_half hbase hre
    have hden := hroot.const_mul A
    have hdiv := hu.div hden (mul_ne_zero hA0 hr0)
    have hval : (1 * (A * (A + bC ε * (u : ℂ) ^ 2) ^ (1 / 2 : ℂ)) -
        (u : ℂ) * (A * (2 * bC ε * (u : ℂ) / (2 * (A + bC ε * (u : ℂ) ^ 2) ^ (1 / 2 : ℂ))))) /
          (A * (A + bC ε * (u : ℂ) ^ 2) ^ (1 / 2 : ℂ)) ^ 2 =
        1 / ((aC ε + bC ε * ((v : ℂ) ^ 2 + (u : ℂ) ^ 2)) *
          (aC ε + bC ε * ((v : ℂ) ^ 2 + (u : ℂ) ^ 2)) ^ (1 / 2 : ℂ)) := by
      have heq : aC ε + bC ε * ((v : ℂ) ^ 2 + (u : ℂ) ^ 2) = A + bC ε * (u : ℂ) ^ 2 := by
        simp [A]; ring
      rw [heq]
      field_simp [hA0, hz0, hr0]
      rw [hsq]
      ring
    rwa [hval] at hdiv
  have hint : IntervalIntegrable (fun u : ℝ =>
      1 / ((aC ε + bC ε * ((v : ℂ) ^ 2 + (u : ℂ) ^ 2)) *
        (aC ε + bC ε * ((v : ℂ) ^ 2 + (u : ℂ) ^ 2)) ^ (1 / 2 : ℂ))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    intro u _
    have hre : 0 < (aC ε + bC ε * ((v : ℂ) ^ 2 + (u : ℂ) ^ 2)).re := by
      have : (aC ε + bC ε * ((v : ℂ) ^ 2 + (u : ℂ) ^ 2)).re = ε * (1 + v ^ 2 + u ^ 2) := by
        simp [aC, bC, ← Complex.ofReal_pow]; ring
      rw [this]; nlinarith [sq_nonneg v, sq_nonneg u]
    have hz0 : aC ε + bC ε * ((v : ℂ) ^ 2 + (u : ℂ) ^ 2) ≠ 0 := by intro h; rw [h] at hre; simp at hre
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_const.div ?_ (mul_ne_zero hz0 (cpow_half_ne_zero hz0))
    have hf : ContinuousAt (fun t : ℝ => aC ε + bC ε * ((v : ℂ) ^ 2 + (t : ℂ) ^ 2)) u := by fun_prop
    exact hf.mul (ContinuousAt.comp (g := fun w : ℂ => w ^ (1 / 2 : ℂ))
      (continuousAt_cpow_half (Or.inl hre)) hf)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, Complex.ofReal_one, Complex.ofReal_zero, zero_div, sub_zero, one_pow, mul_one, A]
  congr 2
  ring

noncomputable def sFun (ε v : ℝ) : ℂ :=
  (aC ε) ^ (1 / 2 : ℂ) * (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ)

noncomputable def pFun (ε v : ℝ) : ℂ :=
  sFun ε v + Complex.I * bC ε * (v : ℂ)

noncomputable def qFun (ε v : ℝ) : ℂ :=
  sFun ε v - Complex.I * bC ε * (v : ℂ)

lemma sFun_sq {ε v : ℝ} (hε : 0 < ε) :
    (sFun ε v) ^ 2 = aC ε * (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) := by
  unfold sFun
  have hc_re : 0 < (aC ε + bC ε + bC ε * (v : ℂ) ^ 2).re := by
    have : (aC ε + bC ε + bC ε * (v : ℂ) ^ 2).re = ε * (2 + v ^ 2) := by
      simp [aC, bC, ← Complex.ofReal_pow]; ring
    rw [this]; nlinarith [sq_nonneg v]
  have hc0 : aC ε + bC ε + bC ε * (v : ℂ) ^ 2 ≠ 0 := by intro h; rw [h] at hc_re; simp at hc_re
  rw [mul_pow, cpow_half_sq (aC_ne_zero ε), cpow_half_sq hc0]

lemma sFun_re_gt {ε v : ℝ} (hε : 0 < ε) (hv : 0 ≤ v) :
    v < (sFun ε v).re := by
  have hc_re : 0 < (aC ε + bC ε + bC ε * (v : ℂ) ^ 2).re := by
    have : (aC ε + bC ε + bC ε * (v : ℂ) ^ 2).re = ε * (2 + v ^ 2) := by
      simp [aC, bC, ← Complex.ofReal_pow]; ring
    rw [this]; nlinarith [sq_nonneg v]
  have hc0 : aC ε + bC ε + bC ε * (v : ℂ) ^ 2 ≠ 0 := by intro h; rw [h] at hc_re; simp at hc_re
  set z₁ : ℂ := (aC ε) ^ (1 / 2 : ℂ)
  set z₂ : ℂ := (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ)
  have hz₁_re : 0 < z₁.re := cpow_half_re_pos (by simpa [aC_re] using hε)
  have hz₂_re : 0 < z₂.re := cpow_half_re_pos hc_re
  have hz₁_sq : z₁.re ^ 2 - z₁.im ^ 2 = ε := by
    have h := congrArg Complex.re (cpow_half_sq (aC_ne_zero ε))
    simpa [z₁, sq, aC] using h
  have hz₂_sq : z₂.re ^ 2 - z₂.im ^ 2 = ε * (2 + v ^ 2) := by
    have h := congrArg Complex.re (cpow_half_sq hc0)
    have hre : (aC ε + bC ε + bC ε * (v : ℂ) ^ 2).re = ε * (2 + v ^ 2) := by
      simp [aC, bC, ← Complex.ofReal_pow]; ring
    rw [hre] at h
    simpa [z₂, sq] using h
  have h1abs : |z₁.im| < z₁.re := by
    have : z₁.im ^ 2 < z₁.re ^ 2 := by linarith
    nlinarith [abs_nonneg z₁.im, sq_abs z₁.im]
  have h2abs : |z₂.im| < z₂.re := by
    have : z₂.im ^ 2 < z₂.re ^ 2 := by nlinarith [sq_nonneg v]
    nlinarith [abs_nonneg z₂.im, sq_abs z₂.im]
  have hs_pos : 0 < (sFun ε v).re := by
    have : (sFun ε v).re = z₁.re * z₂.re - z₁.im * z₂.im := by
      simp [sFun, z₁, z₂]
    rw [this]
    have hmul : z₁.im * z₂.im ≤ |z₁.im| * |z₂.im| := by
      rw [← abs_mul]; exact le_abs_self _
    have hstrict : |z₁.im| * |z₂.im| < z₁.re * z₂.re :=
      mul_lt_mul'' h1abs h2abs (abs_nonneg _) (abs_nonneg _)
    linarith
  have hsq_re : ((sFun ε v) ^ 2).re = v ^ 2 + ε ^ 2 * (2 + v ^ 2) := by
    rw [sFun_sq hε]
    simp [aC, bC, ← Complex.ofReal_pow]
    ring
  have hsq_expand : ((sFun ε v) ^ 2).re = (sFun ε v).re ^ 2 - (sFun ε v).im ^ 2 := by
    simp [sq]
  have : v ^ 2 < (sFun ε v).re ^ 2 := by
    nlinarith [sq_nonneg (sFun ε v).im, sq_nonneg v]
  nlinarith

lemma pFun_re_pos {ε v : ℝ} (hε : 0 < ε) (hv : 0 ≤ v) : 0 < (pFun ε v).re := by
  have h : (pFun ε v).re = (sFun ε v).re - v := by
    simp [pFun, bC]; ring
  rw [h]
  linarith [sFun_re_gt hε hv]

lemma qFun_re_pos {ε v : ℝ} (hε : 0 < ε) (hv : 0 ≤ v) : 0 < (qFun ε v).re := by
  have h : (qFun ε v).re = (sFun ε v).re + v := by
    simp [qFun, bC]
  rw [h]
  linarith [sFun_re_gt hε hv]

lemma outer_v_integral {ε : ℝ} (hε : 0 < ε) :
    ∫ v in (0 : ℝ)..1,
      1 / ((aC ε + bC ε * (v : ℂ) ^ 2) *
        (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ)) =
    (Complex.log (pFun ε 1) - Complex.log (qFun ε 1)) /
      (2 * Complex.I * bC ε * (aC ε) ^ (1 / 2 : ℂ)) := by
  let C0 : ℂ := 2 * Complex.I * bC ε * (aC ε) ^ (1 / 2 : ℂ)
  have hC0 : C0 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (bC_ne_zero ε))
      (cpow_half_ne_zero (aC_ne_zero ε))
  let L : ℝ → ℂ := fun v => (Complex.log (pFun ε v) - Complex.log (qFun ε v)) / C0
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt L
        (1 / ((aC ε + bC ε * (v : ℂ) ^ 2) *
          (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ))) v := by
    intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    have hv0 : 0 ≤ v := hv.1
    have hA_re : 0 < (aC ε + bC ε * (v : ℂ) ^ 2).re := by
      have : (aC ε + bC ε * (v : ℂ) ^ 2).re = ε * (1 + v ^ 2) := by
        simp [aC, bC, ← Complex.ofReal_pow]; ring
      rw [this]; nlinarith [sq_nonneg v]
    have hA0 : aC ε + bC ε * (v : ℂ) ^ 2 ≠ 0 := by intro h; rw [h] at hA_re; simp at hA_re
    have hc_re : 0 < (aC ε + bC ε + bC ε * (v : ℂ) ^ 2).re := by
      have : (aC ε + bC ε + bC ε * (v : ℂ) ^ 2).re = ε * (2 + v ^ 2) := by
        simp [aC, bC, ← Complex.ofReal_pow]; ring
      rw [this]; nlinarith [sq_nonneg v]
    have hc0 : aC ε + bC ε + bC ε * (v : ℂ) ^ 2 ≠ 0 := by intro h; rw [h] at hc_re; simp at hc_re
    have hr0 : (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero hc0
    have hre_p : 0 < (pFun ε v).re := pFun_re_pos hε hv0
    have hre_q : 0 < (qFun ε v).re := qFun_re_pos hε hv0
    have hp0 : pFun ε v ≠ 0 := by intro h; rw [h] at hre_p; simp at hre_p
    have hq0 : qFun ε v ≠ 0 := by intro h; rw [h] at hre_q; simp at hre_q
    have hv_d : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v := Complex.ofRealCLM.hasDerivAt
    have hc_d : HasDerivAt (fun t : ℝ => aC ε + bC ε + bC ε * (t : ℂ) ^ 2) (2 * bC ε * (v : ℂ)) v := by
      have h1 := ((hv_d.pow 2).const_mul (bC ε)).const_add (aC ε + bC ε)
      have heq : bC ε * (↑(2 : ℕ) * (v : ℂ) ^ (2 - 1) * 1) = 2 * bC ε * (v : ℂ) := by
        norm_num; ring
      rwa [heq] at h1
    have hroot_d := hasDerivAt_cpow_half hc_d hc_re
    have hs_d : HasDerivAt (sFun ε)
        ((aC ε) ^ (1 / 2 : ℂ) * (bC ε * (v : ℂ)) / (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ)) v := by
      have h1 := hroot_d.const_mul ((aC ε) ^ (1 / 2 : ℂ))
      have heq : (aC ε) ^ (1 / 2 : ℂ) * (2 * bC ε * (v : ℂ) /
            (2 * (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ))) =
          (aC ε) ^ (1 / 2 : ℂ) * (bC ε * (v : ℂ)) / (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ) := by
        field_simp [hr0]
      rwa [heq] at h1
    have hib_d : HasDerivAt (fun t : ℝ => Complex.I * bC ε * (t : ℂ)) (Complex.I * bC ε) v := by
      simpa using hv_d.const_mul (Complex.I * bC ε)
    have hp_d : HasDerivAt (pFun ε)
        ((aC ε) ^ (1 / 2 : ℂ) * (bC ε * (v : ℂ)) / (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ) +
          Complex.I * bC ε) v := hs_d.add hib_d
    have hq_d : HasDerivAt (qFun ε)
        ((aC ε) ^ (1 / 2 : ℂ) * (bC ε * (v : ℂ)) / (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ) -
          Complex.I * bC ε) v := hs_d.sub hib_d
    have hlogp := hasDerivAt_clog_comp hp_d hre_p
    have hlogq := hasDerivAt_clog_comp hq_d hre_q
    have hL := (hlogp.sub hlogq).div_const C0
    have hpq : pFun ε v * qFun ε v = (aC ε + bC ε) * (aC ε + bC ε * (v : ℂ) ^ 2) := by
      have h1 : pFun ε v * qFun ε v = (sFun ε v) ^ 2 + (bC ε) ^ 2 * (v : ℂ) ^ 2 := by
        simp only [pFun, qFun]
        linear_combination -(bC ε) ^ 2 * (v : ℂ) ^ 2 * Complex.I_sq
      rw [h1, sFun_sq hε]
      ring
    have hnum : ((aC ε) ^ (1 / 2 : ℂ) * (bC ε * (v : ℂ)) /
          (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ) + Complex.I * bC ε) * qFun ε v -
        ((aC ε) ^ (1 / 2 : ℂ) * (bC ε * (v : ℂ)) /
          (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ) - Complex.I * bC ε) * pFun ε v =
        C0 * (aC ε + bC ε) / (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ) := by
      simp only [pFun, qFun, sFun, C0]
      have hsqc : ((aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ)) ^ 2 =
          aC ε + bC ε + bC ε * (v : ℂ) ^ 2 := cpow_half_sq hc0
      field_simp [hr0]
      linear_combination 2 * Complex.I * bC ε * (aC ε) ^ (1 / 2 : ℂ) * hsqc
    have hval : (((aC ε) ^ (1 / 2 : ℂ) * (bC ε * (v : ℂ)) /
            (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ) + Complex.I * bC ε) / pFun ε v -
          ((aC ε) ^ (1 / 2 : ℂ) * (bC ε * (v : ℂ)) /
            (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ) - Complex.I * bC ε) / qFun ε v) / C0 =
        1 / ((aC ε + bC ε * (v : ℂ) ^ 2) *
          (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ)) := by
      have hstep : ((aC ε) ^ (1 / 2 : ℂ) * (bC ε * (v : ℂ)) /
              (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ) + Complex.I * bC ε) / pFun ε v -
            ((aC ε) ^ (1 / 2 : ℂ) * (bC ε * (v : ℂ)) /
              (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ) - Complex.I * bC ε) / qFun ε v =
          (((aC ε) ^ (1 / 2 : ℂ) * (bC ε * (v : ℂ)) /
              (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ) + Complex.I * bC ε) * qFun ε v -
            ((aC ε) ^ (1 / 2 : ℂ) * (bC ε * (v : ℂ)) /
              (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ) - Complex.I * bC ε) * pFun ε v) /
            (pFun ε v * qFun ε v) := by
        field_simp [hp0, hq0]
      rw [hstep, hnum, hpq]
      have hab0 : aC ε + bC ε ≠ 0 := by
        rw [aC_add_bC]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      field_simp [C0, hC0, hab0, hA0, hr0]
    rwa [hval] at hL
  have hint : IntervalIntegrable (fun v : ℝ =>
      1 / ((aC ε + bC ε * (v : ℂ) ^ 2) *
        (aC ε + bC ε + bC ε * (v : ℂ) ^ 2) ^ (1 / 2 : ℂ))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    intro v _
    have hA_re : 0 < (aC ε + bC ε * (v : ℂ) ^ 2).re := by
      have : (aC ε + bC ε * (v : ℂ) ^ 2).re = ε * (1 + v ^ 2) := by
        simp [aC, bC, ← Complex.ofReal_pow]; ring
      rw [this]; nlinarith [sq_nonneg v]
    have hA0 : aC ε + bC ε * (v : ℂ) ^ 2 ≠ 0 := by intro h; rw [h] at hA_re; simp at hA_re
    have hc_re : 0 < (aC ε + bC ε + bC ε * (v : ℂ) ^ 2).re := by
      have : (aC ε + bC ε + bC ε * (v : ℂ) ^ 2).re = ε * (2 + v ^ 2) := by
        simp [aC, bC, ← Complex.ofReal_pow]; ring
      rw [this]; nlinarith [sq_nonneg v]
    have hc0 : aC ε + bC ε + bC ε * (v : ℂ) ^ 2 ≠ 0 := by intro h; rw [h] at hc_re; simp at hc_re
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_const.div ?_ (mul_ne_zero hA0 (cpow_half_ne_zero hc0))
    have hf1 : ContinuousAt (fun t : ℝ => aC ε + bC ε * (t : ℂ) ^ 2) v := by fun_prop
    have hf2 : ContinuousAt (fun t : ℝ => aC ε + bC ε + bC ε * (t : ℂ) ^ 2) v := by fun_prop
    exact hf1.mul (ContinuousAt.comp (g := fun w : ℂ => w ^ (1 / 2 : ℂ))
      (continuousAt_cpow_half (Or.inl hc_re)) hf2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hL0 : L 0 = 0 := by
    simp [L, pFun, qFun]
  rw [hL0, sub_zero]

lemma M2_closed_form {ε : ℝ} (hε : 0 < ε) :
    M2 ε = -(Real.pi / (4 * (ε ^ 2 + 1))) * Complex.arg (qFun ε 1) := by
  have hM2C : M2C ε =
      ((Real.pi : ℂ) / (8 * Complex.I * ((ε ^ 2 + 1 : ℝ) : ℂ))) *
        (Complex.log (pFun ε 1) - Complex.log (qFun ε 1)) := by
    rw [M2C_eq_cC_mul_Ioi hε, Ioi_gfun_Hfun_sq_eq hε]
    simp_rw [inner_u_integral hε]
    rw [outer_v_integral hε, cC_eq hε, pi_div_cpow_half (by simpa [aC_re] using hε)]
    have ha0 : (aC ε) ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero (aC_ne_zero ε)
    have hsqa : ((aC ε) ^ (1 / 2 : ℂ)) ^ 2 = aC ε := cpow_half_sq (aC_ne_zero ε)
    have hsqpi : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    have hab : aC ε * bC ε = ((ε ^ 2 + 1 : ℝ) : ℂ) := aC_mul_bC ε
    rw [← hab]
    have hstep : (Real.sqrt Real.pi : ℂ) / (aC ε) ^ (1 / 2 : ℂ) *
        ((Real.sqrt Real.pi : ℂ) / 4 *
          ((Complex.log (pFun ε 1) - Complex.log (qFun ε 1)) /
            (2 * Complex.I * bC ε * (aC ε) ^ (1 / 2 : ℂ)))) =
        ((Real.sqrt Real.pi : ℂ) ^ 2 / (8 * Complex.I * (((aC ε) ^ (1 / 2 : ℂ)) ^ 2 * bC ε))) *
          (Complex.log (pFun ε 1) - Complex.log (qFun ε 1)) := by
      field_simp [ha0, bC_ne_zero ε, Complex.I_ne_zero]
      ring
    rw [hstep, hsqpi, hsqa]
  have hre : M2 ε = (Real.pi / (8 * (ε ^ 2 + 1))) *
      (Complex.arg (pFun ε 1) - Complex.arg (qFun ε 1)) := by
    unfold M2
    rw [hM2C]
    have hrew : (Real.pi : ℂ) / (8 * Complex.I * ((ε ^ 2 + 1 : ℝ) : ℂ)) =
        (((Real.pi / (8 * (ε ^ 2 + 1)) : ℝ) : ℂ)) * (-Complex.I) := by
      have heps0 : ((ε ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [Complex.I_ne_zero, heps0]
      simp [Complex.I_sq]
    rw [hrew, mul_assoc, Complex.re_ofReal_mul]
    congr 1
    simp [Complex.log_im]
  have hpq : pFun ε 1 * qFun ε 1 = ((4 * ε ^ 2 : ℝ) : ℂ) := by
    have h1 : pFun ε 1 * qFun ε 1 = (sFun ε 1) ^ 2 + (bC ε) ^ 2 := by
      simp only [pFun, qFun, Complex.ofReal_one, mul_one]
      linear_combination -(bC ε) ^ 2 * Complex.I_sq
    rw [h1, sFun_sq hε]
    simp only [Complex.ofReal_one, one_pow, mul_one]
    rw [show aC ε * (aC ε + bC ε + bC ε) + bC ε ^ 2 = (aC ε + bC ε) ^ 2 by ring, aC_add_bC]
    push_cast; ring
  have hq_re : 0 < (qFun ε 1).re := qFun_re_pos hε zero_le_one
  have hq0 : qFun ε 1 ≠ 0 := by intro h; rw [h] at hq_re; simp at hq_re
  have hq_nsq : 0 < Complex.normSq (qFun ε 1) := Complex.normSq_pos.mpr hq0
  have hp_eq : pFun ε 1 =
      (((4 * ε ^ 2 / Complex.normSq (qFun ε 1) : ℝ) : ℂ)) * starRingEnd ℂ (qFun ε 1) := by
    apply mul_right_cancel₀ hq0
    rw [hpq, mul_assoc, Complex.conj_mul']
    have hnsqC : (Complex.normSq (qFun ε 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_nsq.ne'
    rw [Complex.ofReal_div]
    field_simp [hnsqC]
    rw [Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hr_pos : 0 < 4 * ε ^ 2 / Complex.normSq (qFun ε 1) := div_pos (by positivity) hq_nsq
  have harg_ne_pi : Complex.arg (qFun ε 1) ≠ Real.pi := by
    have hlt : |Complex.arg (qFun ε 1)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq_re)
    rw [abs_lt] at hlt
    linarith [Real.pi_pos]
  have harg_p : Complex.arg (pFun ε 1) = -Complex.arg (qFun ε 1) := by
    rw [hp_eq, Complex.arg_real_mul _ hr_pos, Complex.arg_conj, if_neg harg_ne_pi]
  rw [hre, harg_p]
  have heps : ε ^ 2 + 1 ≠ 0 := by positivity
  field_simp [heps]
  ring

lemma negI_cpow_half_mul_I_cpow_half :
    (-Complex.I) ^ (1 / 2 : ℂ) * (Complex.I) ^ (1 / 2 : ℂ) = 1 := by
  have h1 : (-Complex.I) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have h2 : Complex.I ≠ 0 := Complex.I_ne_zero
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2, ← Complex.exp_add]
  have hlog : Complex.log (-Complex.I) + Complex.log Complex.I = 0 := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_I, Complex.arg_neg_I]
  have : Complex.log (-Complex.I) * (1 / 2 : ℂ) + Complex.log Complex.I * (1 / 2 : ℂ) = 0 := by
    rw [← add_mul, hlog, zero_mul]
  rw [this, Complex.exp_zero]

lemma tendsto_M2_zero :
    Tendsto M2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have ha_lim : Tendsto aC (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Complex.I)) := by
    have hcont : Continuous aC := by
      have : aC = fun ε : ℝ => (ε : ℂ) - Complex.I := by
        funext ε; apply Complex.ext <;> simp [aC]
      rw [this]; fun_prop
    have h0 : aC 0 = -Complex.I := by apply Complex.ext <;> simp [aC]
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hc_lim : Tendsto (fun ε : ℝ => aC ε + bC ε + bC ε * (1 : ℂ) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Complex.I) := by
    have hcont : Continuous (fun ε : ℝ => aC ε + bC ε + bC ε * (1 : ℂ) ^ 2) := by
      have : (fun ε : ℝ => aC ε + bC ε + bC ε * (1 : ℂ) ^ 2) = fun ε : ℝ => (3 * ε : ℂ) + Complex.I := by
        funext ε; apply Complex.ext
        · simp [aC, bC]; ring
        · simp [aC, bC]
      rw [this]; fun_prop
    have h0 : aC 0 + bC 0 + bC 0 * (1 : ℂ) ^ 2 = Complex.I := by
      apply Complex.ext <;> simp [aC, bC]
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hb_lim : Tendsto (fun ε : ℝ => Complex.I * bC ε * (1 : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 : ℂ)) := by
    have hcont : Continuous (fun ε : ℝ => Complex.I * bC ε * (1 : ℂ)) := by
      have : (fun ε : ℝ => Complex.I * bC ε * (1 : ℂ)) = fun ε : ℝ => Complex.I * (ε : ℂ) - 1 := by
        funext ε; apply Complex.ext <;> simp [bC]
      rw [this]; fun_prop
    have h0 : Complex.I * bC 0 * (1 : ℂ) = (-1 : ℂ) := by
      apply Complex.ext <;> simp [bC]
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hq_lim : Tendsto (fun ε : ℝ => qFun ε 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 : ℂ)) := by
    have ha_slit : (-Complex.I) ∈ Complex.slitPlane := Or.inr (by simp)
    have hc_slit : Complex.I ∈ Complex.slitPlane := Or.inr (by simp)
    have ha_root := (continuousAt_cpow_half ha_slit).tendsto.comp ha_lim
    have hc_root := (continuousAt_cpow_half hc_slit).tendsto.comp hc_lim
    have hs_lim : Tendsto (fun ε : ℝ => sFun ε 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℂ)) := by
      have hmul := ha_root.mul hc_root
      rw [negI_cpow_half_mul_I_cpow_half] at hmul
      exact hmul
    have hsub := hs_lim.sub hb_lim
    simpa [qFun, sub_neg_eq_add, one_add_one_eq_two] using hsub
  have harg_lim : Tendsto (fun ε : ℝ => Complex.arg (qFun ε 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h2_slit : (2 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
    have h := (Complex.continuousAt_arg h2_slit).tendsto.comp hq_lim
    have harg2 : Complex.arg (2 : ℂ) = 0 := by simp
    rw [harg2] at h
    exact h
  have hcoef_lim : Tendsto (fun ε : ℝ => -(Real.pi / (4 * (ε ^ 2 + 1))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(Real.pi / 4))) := by
    have hcont : ContinuousAt (fun ε : ℝ => -(Real.pi / (4 * (ε ^ 2 + 1)))) 0 := by
      refine ContinuousAt.neg ?_
      refine continuousAt_const.div ?_ (by norm_num)
      fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hcoef_lim.mul harg_lim
  simp only [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (M2_closed_form hε).symm

/-! ## Section 5: Limits of `sumCosIntegral 2` and `prodCosIntegral 2`, and disproof -/

lemma tendsto_sumCosIntegral_two :
    Tendsto (sumCosIntegral 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 8)) := by
  have h1 : Tendsto (fun ε : ℝ => Real.pi ^ 2 / (8 * (ε ^ 2 + 1)) - 2 * M2 ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 8)) := by
    have ha : Tendsto (fun ε : ℝ => Real.pi ^ 2 / (8 * (ε ^ 2 + 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 8)) := by
      have hcont : ContinuousAt (fun ε : ℝ => Real.pi ^ 2 / (8 * (ε ^ 2 + 1))) 0 := by
        refine continuousAt_const.div ?_ (by norm_num)
        fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hb : Tendsto (fun ε : ℝ => 2 * M2 ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using tendsto_M2_zero.const_mul 2
    simpa using ha.sub hb
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hsh := shuffle_identity hε
  have hj := norm_J1_sq hε
  have heps : ε ^ 2 + 1 ≠ 0 := by positivity
  have hhalf : Real.pi ^ 2 / (4 * (ε ^ 2 + 1)) = 2 * (Real.pi ^ 2 / (8 * (ε ^ 2 + 1))) := by
    field_simp [heps]; ring
  linarith

lemma tendsto_prodCosIntegral_two :
    Tendsto (prodCosIntegral 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 16)) := by
  have h1 : Tendsto (fun ε : ℝ => (sumCosIntegral 2 ε + M2 ε) / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 16)) := by
    have := (tendsto_sumCosIntegral_two.add tendsto_M2_zero).div_const 2
    convert this using 2
    ring
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (prodCosIntegral_two_eq hε).symm

end OMA.P_mo_125237

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_125237.main) := by
  intro h
  have heq : Real.pi ^ 2 / 16 = Real.pi ^ 2 / 8 :=
    h 2 (by norm_num) (Real.pi ^ 2 / 16) (Real.pi ^ 2 / 8)
      OMA.P_mo_125237.tendsto_prodCosIntegral_two
      OMA.P_mo_125237.tendsto_sumCosIntegral_two
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  linarith

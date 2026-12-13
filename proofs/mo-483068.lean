import OMAStatements.S_mo_483068
import Mathlib

-- Problem: mo-483068
-- Upstream: https://mathoverflow.net/questions/483068
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux483068

open MeasureTheory Set Real
open scoped FourierTransform ContDiff

/-- cosine transform -/
noncomputable def ct (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ v, f v * Real.cos (2 * π * v * t)

lemma ct_neg (f : ℝ → ℝ) (t : ℝ) : ct f (-t) = ct f t := by
  unfold ct; congr 1; ext v; rw [mul_neg, Real.cos_neg]

lemma integrable_mul_cos {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    Integrable (fun v => f v * Real.cos (2 * π * v * t)) := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul
    (by fun_prop : Continuous fun v : ℝ => Real.cos (2 * π * v * t)).aestronglyMeasurable)
    (ae_of_all _ fun v => ?_)
  rw [norm_mul]
  calc ‖f v‖ * ‖Real.cos (2 * π * v * t)‖ ≤ ‖f v‖ * 1 := by
        gcongr; exact Real.abs_cos_le_one _
    _ = _ := mul_one _

lemma integrable_mul_sin {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    Integrable (fun v => f v * Real.sin (2 * π * v * t)) := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul
    (by fun_prop : Continuous fun v : ℝ => Real.sin (2 * π * v * t)).aestronglyMeasurable)
    (ae_of_all _ fun v => ?_)
  rw [norm_mul]
  calc ‖f v‖ * ‖Real.sin (2 * π * v * t)‖ ≤ ‖f v‖ * 1 := by
        gcongr; exact Real.abs_sin_le_one _
    _ = _ := mul_one _

lemma fourier_eq_ct {f : ℝ → ℝ} (hf : Integrable f) (he : ∀ x, f (-x) = f x) (t : ℝ) :
    𝓕 (fun x => (f x : ℂ)) t = (ct f t : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h1 : ∀ v : ℝ, Complex.exp (↑(-2 * π * v * t) * Complex.I) • (f v : ℂ)
      = ((f v * Real.cos (2 * π * v * t) : ℝ) : ℂ)
        - ((f v * Real.sin (2 * π * v * t) : ℝ) : ℂ) * Complex.I := by
    intro v
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have : (-2 * π * v * t) = -(2 * π * v * t) := by ring
    rw [this, Real.cos_neg, Real.sin_neg]
    push_cast
    simp only [smul_eq_mul]
    ring
  simp_rw [h1]
  have hs : ∫ v, f v * Real.sin (2 * π * v * t) = 0 := by
    have := integral_neg_eq_self (fun v => f v * Real.sin (2 * π * v * t)) volume
    simp only [he, mul_neg, neg_mul, Real.sin_neg, integral_neg] at this
    linarith
  rw [integral_sub (integrable_mul_cos hf t).ofReal ((integrable_mul_sin hf t).ofReal.mul_const _),
    integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, hs]
  simp [ct]

lemma ct_ct {f : ℝ → ℝ} (hc : Continuous f) (hf : Integrable f) (he : ∀ x, f (-x) = f x)
    (hF : Integrable (𝓕 (fun x => (f x : ℂ)))) (x : ℝ) : ct (ct f) x = f x := by
  have h1 : 𝓕 (fun x => (f x : ℂ)) = fun t => (ct f t : ℂ) := funext (fourier_eq_ct hf he)
  have hi : Integrable (ct f) := by
    rw [h1] at hF; simpa using hF.re
  have h2 := (Complex.continuous_ofReal.comp hc).fourierInv_fourier_eq hf.ofReal hF
  have h3 : 𝓕⁻ (𝓕 (fun x => (f x : ℂ))) x = (f x : ℂ) := congrFun h2 x
  rw [Real.fourierInv_eq_fourier_neg] at h3
  rw [h1, fourier_eq_ct hi (ct_neg f), ct_neg] at h3
  exact_mod_cast h3

noncomputable def tri (x : ℝ) : ℝ := max (1 - |x|) 0
noncomputable def g (u : ℝ) : ℝ := (1 - Real.cos (2 * π * u)) / u ^ 2

lemma ct_tri {t : ℝ} (ht : t ≠ 0) : ct tri t = g t / (2 * π ^ 2) := by
  unfold ct
  have h0 : (fun v => tri v * Real.cos (2 * π * v * t))
      = fun v => (fun s => max (1 - s) 0 * Real.cos (2 * π * s * t)) |v| := by
    ext v
    simp only [tri]
    congr 1
    rcases abs_cases v with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    rw [show 2 * π * (-v) * t = -(2 * π * v * t) by ring, Real.cos_neg]
  rw [h0, integral_comp_abs (f := fun s => max (1 - s) 0 * Real.cos (2 * π * s * t))]
  have h1 : ∫ s in Ioi (0:ℝ), max (1 - s) 0 * Real.cos (2 * π * s * t)
      = ∫ s in Ioc (0:ℝ) 1, max (1 - s) 0 * Real.cos (2 * π * s * t) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro s hs
    have : 1 < s := by
      by_contra hcon
      exact hs.2 ⟨hs.1, not_lt.mp hcon⟩
    rw [max_eq_right (by linarith), zero_mul]
  have h2 : ∫ s in Ioc (0:ℝ) 1, max (1 - s) 0 * Real.cos (2 * π * s * t)
      = ∫ s in Ioc (0:ℝ) 1, (1 - s) * Real.cos (2 * π * s * t) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    simp only
    rw [max_eq_left (by linarith [hs.2])]
  have hd : ∀ s : ℝ, HasDerivAt (fun s => (1 - s) * (Real.sin (2 * π * s * t) / (2 * π * t))
      - Real.cos (2 * π * s * t) / (2 * π * t) ^ 2) ((1 - s) * Real.cos (2 * π * s * t)) s := by
    intro s
    have hl : HasDerivAt (fun s : ℝ => 2 * π * s * t) (2 * π * t) s := by
      have := ((hasDerivAt_id s).const_mul (2 * π)).mul_const t
      simpa using this
    have ha := ((hasDerivAt_id s).const_sub 1).mul (hl.sin.div_const (2 * π * t))
    have hb := hl.cos.div_const ((2 * π * t) ^ 2)
    refine (ha.sub hb).congr_deriv ?_
    have : π ≠ 0 := Real.pi_ne_zero
    simp only [id]
    field_simp
    ring
  have h3 : ∫ s in (0:ℝ)..1, (1 - s) * Real.cos (2 * π * s * t) = _ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((by fun_prop : Continuous fun s : ℝ => (1 - s) * Real.cos (2 * π * s * t)).intervalIntegrable _ _)
  rw [h1, h2, ← intervalIntegral.integral_of_le zero_le_one, h3]
  simp only [g]
  have : π ≠ 0 := Real.pi_ne_zero
  simp
  field_simp
  ring

lemma g_nonneg (u : ℝ) : 0 ≤ g u := div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (sq_nonneg _)

lemma g_le (u : ℝ) : g u ≤ (2 * π ^ 2 + 2) * (1 + u ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv]
  by_cases hu : u = 0
  · subst hu; simp [g]; positivity
  have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * π * u)
  have h2 := Real.neg_one_le_cos (2 * π * u)
  have h3 : 0 < u ^ 2 := by positivity
  unfold g
  rw [div_le_div_iff₀ h3 (by positivity)]
  nlinarith [sq_nonneg u, sq_nonneg π]

lemma measurable_g : Measurable g := by unfold g; fun_prop

lemma integrable_g : Integrable g := by
  refine (integrable_inv_one_add_sq.const_mul (2 * π ^ 2 + 2)).mono'
    measurable_g.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (g_nonneg u)]
  exact g_le u

lemma tri_integrable : Integrable tri := by
  have hc : Continuous tri := by unfold tri; fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  intro x hx
  unfold tri
  apply max_eq_right
  by_contra hcon
  exact hx (abs_le.mp (by linarith))

lemma integral_g : ∫ u, g u = 2 * π ^ 2 := by
  have hae : (fun t => g t / (2 * π ^ 2)) =ᵐ[volume] ct tri := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0:ℝ))] with t ht
    exact (ct_tri ht).symm
  have hint : Integrable (ct tri) := (integrable_g.div_const _).congr hae
  have hc : Continuous tri := by unfold tri; fun_prop
  have he : ∀ x, tri (-x) = tri x := fun x => by simp [tri]
  have hF : Integrable (𝓕 (fun x => (tri x : ℂ))) := by
    rw [funext (fourier_eq_ct tri_integrable he)]
    exact hint.ofReal
  have h := ct_ct hc tri_integrable he hF 0
  have h1 : ct (ct tri) 0 = ∫ t, g t / (2 * π ^ 2) := by
    unfold ct
    simp only [mul_zero, Real.cos_zero, mul_one]
    exact (integral_congr_ae hae).symm
  rw [h1, integral_div] at h
  have h2 : tri 0 = 1 := by simp [tri]
  rw [h2] at h
  have : (0:ℝ) < 2 * π ^ 2 := by positivity
  field_simp at h
  linarith

noncomputable def q (t x : ℝ) : ℝ := (1 - Real.cos (2 * π * t * x)) / x ^ 2

lemma q_nonneg (t x : ℝ) : 0 ≤ q t x :=
  div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (sq_nonneg _)

lemma q_eq {t : ℝ} (ht : t ≠ 0) (x : ℝ) : q t x = t ^ 2 * g (t * x) := by
  unfold q g
  by_cases hx : x = 0
  · subst hx; simp
  rw [show 2 * π * (t * x) = 2 * π * t * x by ring]
  field_simp

lemma integrable_q (t : ℝ) : Integrable (q t) := by
  by_cases ht : t = 0
  · subst ht
    have : q 0 = fun _ => 0 := by ext x; simp [q]
    rw [this]; exact integrable_zero _ _ _
  · rw [funext (q_eq ht)]
    exact (integrable_g.comp_mul_left' ht).const_mul _

lemma integral_q (t : ℝ) : ∫ x, q t x = 2 * π ^ 2 * |t| := by
  by_cases ht : t = 0
  · subst ht; simp [q]
  · simp_rw [q_eq ht]
    rw [integral_const_mul, Measure.integral_comp_mul_left, integral_g, smul_eq_mul, abs_inv,
      ← sq_abs t]
    have : |t| ≠ 0 := abs_ne_zero.mpr ht
    field_simp

open OMA.S_mo_483068 in
lemma key {φ : ℝ → ℝ} (hφ : Admissible φ) :
    Integrable (fun x => (1 - φ x) / x ^ 2) ∧
    ∫ x, (1 - φ x) / x ^ 2
      = 4 * π ^ 2 * ∫ t in Ioi (0:ℝ), t * (𝓕 (fun x => (φ x : ℂ)) t).re := by
  obtain ⟨hc, he, hsupp, hb, h0, hF, htF⟩ := hφ
  have hint : Integrable φ := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 1))
      (fun x hx => by by_contra h; exact hx (hsupp h)))
  have h1 : 𝓕 (fun x => (φ x : ℂ)) = fun t => (ct φ t : ℂ) := funext (fourier_eq_ct hint he)
  have hinv : ∀ x, φ x = ∫ t, ct φ t * Real.cos (2 * π * t * x) :=
    fun x => (ct_ct hc hint he hF x).symm
  have hFi : Integrable (ct φ) := by rw [h1] at hF; simpa using hF.re
  have htFi : Integrable (fun t => t * ct φ t) := by
    rw [h1] at htF; have := htF.re; simpa using this
  simp_rw [h1, Complex.ofReal_re]
  have hrep : ∀ x, (1 - φ x) / x ^ 2 = ∫ t, ct φ t * q t x := by
    intro x
    rw [show (1 - φ x) = (∫ t, ct φ t * Real.cos (2 * π * t * 0))
        - ∫ t, ct φ t * Real.cos (2 * π * t * x) by rw [← hinv, ← hinv, h0],
      ← integral_sub (integrable_mul_cos hFi 0) (integrable_mul_cos hFi x), ← integral_div]
    congr 1; ext t; simp [q]; ring
  have hprod : Integrable (Function.uncurry fun t x => ct φ t * q t x) (volume.prod volume) := by
    rw [integrable_prod_iff]
    · refine ⟨ae_of_all _ fun t => by simpa [Function.uncurry] using (integrable_q t).const_mul (ct φ t), ?_⟩
      have : (fun t => ∫ x, ‖ct φ t * q t x‖) = fun t => 2 * π ^ 2 * ‖t * ct φ t‖ := by
        ext t
        simp_rw [norm_mul, Real.norm_of_nonneg (q_nonneg t _)]
        rw [integral_const_mul, integral_q]; simp only [Real.norm_eq_abs]; ring
      simp only [Function.uncurry]; rw [this]; exact htFi.norm.const_mul _
    · exact hFi.aestronglyMeasurable.comp_fst.mul
        (by unfold q; fun_prop : Measurable (fun p : ℝ × ℝ => q p.1 p.2)).aestronglyMeasurable
  have hswap := integral_integral_swap hprod
  refine ⟨?_, ?_⟩
  · have := hprod.integral_prod_right
    simp only [Function.uncurry] at this
    rwa [← funext hrep] at this
  · simp_rw [hrep]
    rw [← hswap]
    simp_rw [integral_const_mul, integral_q]
    have habs : ∀ t, ct φ t = ct φ |t| := by
      intro t
      rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      rw [ct_neg]
    have : (fun t => ct φ t * (2 * π ^ 2 * |t|))
        = fun t => (fun s => 2 * π ^ 2 * (s * ct φ s)) |t| := by
      ext t; simp only; rw [← habs]; ring
    rw [this, integral_comp_abs (f := fun s => 2 * π ^ 2 * (s * ct φ s)), integral_const_mul]
    ring

open OMA.S_mo_483068 in
lemma half {φ : ℝ → ℝ} (hφ : Admissible φ) :
    ∫ x, (1 - φ x) / x ^ 2 = 2 * ∫ x in Ioi (0:ℝ), (1 - φ x) / x ^ 2 := by
  have he := hφ.2.1
  rw [← integral_comp_abs (f := fun x => (1 - φ x) / x ^ 2)]
  congr 1; ext x
  simp only [sq_abs]
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  rw [he]

lemma int_rpow {c : ℝ} (hc : 0 < c) : ∫ x in Ioi c, x ^ (-2 : ℝ) = c⁻¹ := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hc]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  ring

lemma rpow_eq {x : ℝ} (hx : 0 < x) : x ^ (-2 : ℝ) = 1 / x ^ 2 := by
  rw [Real.rpow_neg hx.le, Real.rpow_two, one_div]

open OMA.S_mo_483068 in
lemma part_a {φ : ℝ → ℝ} (hφ : Admissible φ) :
    1 / (2 * π ^ 2) ≤ ∫ t in Ioi (0 : ℝ), t * (𝓕 (fun x => (φ x : ℂ)) t).re := by
  obtain ⟨hi, heq⟩ := key hφ
  have hhalf := half hφ
  obtain ⟨hc, he, hsupp, hb, h0, hF, htF⟩ := hφ
  have hnn : ∀ x, 0 ≤ (1 - φ x) / x ^ 2 := fun x =>
    div_nonneg (by linarith [(abs_le.mp (hb x)).2]) (sq_nonneg _)
  have h1 : ∫ x in Ioi (1:ℝ), (1 - φ x) / x ^ 2 ≤ ∫ x in Ioi (0:ℝ), (1 - φ x) / x ^ 2 :=
    setIntegral_mono_set hi.integrableOn (ae_of_all _ hnn)
      (Ioi_subset_Ioi zero_le_one).eventuallyLE
  have h2 : ∫ x in Ioi (1:ℝ), (1 - φ x) / x ^ 2 = 1 := by
    have hone := int_rpow one_pos
    rw [inv_one] at hone
    refine Eq.trans ?_ hone
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx1 : (1:ℝ) < x := hx
    have : φ x = 0 := by
      by_contra h
      have := (hsupp h).2
      linarith
    simp only
    rw [this, rpow_eq (by linarith), sub_zero]
  have : (0:ℝ) < 2 * π ^ 2 := by positivity
  rw [div_le_iff₀ this]
  nlinarith

open OMA.S_mo_483068 in
lemma bump_admissible (f : ContDiffBump (0 : ℝ)) (h1 : f.rOut = 1) : Admissible f := by
  have hcs : HasCompactSupport (fun x => (f x : ℂ)) :=
    f.hasCompactSupport.comp_left Complex.ofReal_zero
  have hsm : ContDiff ℝ ∞ (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp f.contDiff
  let S : SchwartzMap ℝ ℂ := hcs.toSchwartzMap hsm
  let T : SchwartzMap ℝ ℂ := 𝓕 S
  have hS : 𝓕 (fun x => (f x : ℂ)) = ⇑T := rfl
  refine ⟨f.continuous, f.neg, ?_, fun x => abs_le.2 ⟨by linarith [f.nonneg (x := x)], f.le_one⟩,
    f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le), ?_, ?_⟩
  · rw [f.support_eq, h1, Real.ball_eq_Ioo]
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [hS]; exact T.integrable
  · rw [hS]
    have := T.integrable_pow_mul volume 1
    refine this.mono' ((Complex.continuous_ofReal.mul T.continuous).aestronglyMeasurable)
      (ae_of_all _ fun t => ?_)
    simp

open OMA.S_mo_483068 in
lemma part_b (ε : ℝ) (hε : 0 < ε) : ∃ φ : ℝ → ℝ, Admissible φ ∧
    ∫ t in Ioi (0 : ℝ), t * (𝓕 (fun x => (φ x : ℂ)) t).re < 1 / (2 * π ^ 2) + ε := by
  have hr0 : (0:ℝ) < (1 + ε)⁻¹ := by positivity
  have hr1 : (1 + ε)⁻¹ < (1:ℝ) := inv_lt_one_of_one_lt₀ (by linarith)
  let f : ContDiffBump (0 : ℝ) := ⟨(1 + ε)⁻¹, 1, hr0, hr1⟩
  have hadm : Admissible f := bump_admissible f rfl
  refine ⟨f, hadm, ?_⟩
  obtain ⟨hi, heq⟩ := key hadm
  have hhalf := half hadm
  have h1 : ∫ x in Ioi (0:ℝ), (1 - f x) / x ^ 2 = ∫ x in Ioi ((1 + ε)⁻¹), (1 - f x) / x ^ 2 := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi hr0.le)
    intro x hx
    have hx0 : (0:ℝ) < x := hx.1
    have hxr : x ≤ (1 + ε)⁻¹ := not_lt.mp hx.2
    have : f x = 1 := by
      apply f.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hx0]
      exact hxr
    rw [this]; simp
  have h2 : ∫ x in Ioi ((1 + ε)⁻¹), (1 - f x) / x ^ 2 ≤ ∫ x in Ioi ((1 + ε)⁻¹), x ^ (-2 : ℝ) := by
    apply setIntegral_mono_on hi.integrableOn (integrableOn_Ioi_rpow_of_lt (by norm_num) hr0)
      measurableSet_Ioi
    intro x hx
    have hx0 : (0:ℝ) < x := lt_trans hr0 hx
    rw [rpow_eq hx0]
    gcongr
    linarith [f.nonneg (x := x)]
  rw [int_rpow hr0, inv_inv] at h2
  have hpi : (1:ℝ) < 2 * π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpos : (0:ℝ) < 2 * π ^ 2 := by positivity
  have key2 : 4 * π ^ 2 * ∫ t in Ioi (0 : ℝ), t * (𝓕 (fun x => (f x : ℂ)) t).re ≤ 2 * (1 + ε) := by
    rw [← heq, hhalf, h1]; linarith
  generalize (∫ t in Ioi (0 : ℝ), t * (𝓕 (fun x => (f x : ℂ)) t).re) = I at key2 ⊢
  rw [← sub_pos]
  have : 1 / (2 * π ^ 2) + ε - I
      = (2 * (1 + ε) - 4 * π ^ 2 * I + 2 * ε * (2 * π ^ 2 - 1)) / (4 * π ^ 2) := by
    field_simp; ring
  rw [this]
  apply div_pos _ (by positivity)
  have := mul_pos hε (sub_pos.2 hpi)
  linarith

end OMA.Aux483068

theorem OMA.solution : type_of% @OMA.S_mo_483068.main :=
  ⟨fun _ hφ => OMA.Aux483068.part_a hφ, OMA.Aux483068.part_b⟩

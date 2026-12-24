import OMAStatements.S_mo_302853

namespace OMA.P_mo_302853

open OMA.S_mo_302853

noncomputable def alphaL (p : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ :=
  Complex.sin p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ - Complex.cos p.1 • ContinuousLinearMap.snd ℂ ℂ ℂ

@[simp] lemma alpha_apply (p v : ℂ × ℂ) :
    alphaL p v = Complex.sin p.1 * v.1 - Complex.cos p.1 * v.2 := rfl

lemma exists_eq_smul_of_mem_ker {𝕜 : Type*} [Field 𝕜] {a b : 𝕜} (hab : (a, b) ≠ 0)
    {u v : 𝕜 × 𝕜} (hu_ne : u ≠ 0) (hu : a * u.1 + b * u.2 = 0) (hv : a * v.1 + b * v.2 = 0) :
    ∃ c : 𝕜, v = c • u := by

  have hx : u.1 * v.2 - u.2 * v.1 = 0 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => hab (by rw [ha, hb]; rfl)
      exact (mul_eq_zero.mp (show b * (u.1 * v.2 - u.2 * v.1) = 0 by
        linear_combination u.1 * hv - v.1 * hu)).resolve_left hb
    · exact (mul_eq_zero.mp (show a * (u.1 * v.2 - u.2 * v.1) = 0 by
        linear_combination v.2 * hu - u.2 * hv)).resolve_left ha
  by_cases h1 : u.1 = 0
  · have h2 : u.2 ≠ 0 := fun h2 => hu_ne (Prod.ext h1 h2)
    have hv1 : v.1 = 0 := by
      rw [h1, zero_mul, zero_sub, neg_eq_zero] at hx
      exact (mul_eq_zero.mp hx).resolve_left h2
    refine ⟨v.2 / u.2, Prod.ext ?_ ?_⟩
    · simp [hv1, h1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
  · refine ⟨v.1 / u.1, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]
      field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      linear_combination hx

noncomputable def F (p : ℂ × ℂ) : ℂ :=
  Complex.exp p.2 * Complex.cos p.1

lemma differentiable_F : Differentiable ℂ F :=
  (Complex.differentiable_exp.comp differentiable_snd).mul
    (Complex.differentiable_cos.comp differentiable_fst)

lemma hasStrictFDerivAt_F (q : ℂ × ℂ) : HasStrictFDerivAt F (-Complex.exp q.2 • alphaL q) q := by
  have h := ((Complex.hasStrictDerivAt_exp q.2).comp_hasStrictFDerivAt q
    (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := q))).mul
      ((Complex.hasStrictDerivAt_cos q.1).comp_hasStrictFDerivAt q
        (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := q)))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v : ℂ × ℂ => ?_)
  simp only [_root_.smul_apply, alpha_apply, smul_eq_mul, _root_.add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply]
  ring

lemma two_mul_F_eq (q : ℂ × ℂ) :
    2 * F q = Complex.exp (q.2 + Complex.I * q.1) + Complex.exp (q.2 - Complex.I * q.1) := by
  rw [show q.2 + Complex.I * q.1 = q.2 + q.1 * Complex.I by ring,
    show q.2 - Complex.I * q.1 = q.2 + -q.1 * Complex.I by ring,
    Complex.exp_add, Complex.exp_add, F, Complex.cos]
  ring

lemma wv_coords (a b : ℂ) :
    (a + b) / 2 + Complex.I * ((a - b) / (2 * Complex.I)) = a ∧
      (a + b) / 2 - Complex.I * ((a - b) / (2 * Complex.I)) = b := by
  have h : Complex.I * ((a - b) / (2 * Complex.I)) = (a - b) / 2 := by
    rw [mul_div_assoc', mul_comm (2 : ℂ), mul_div_mul_left _ _ Complex.I_ne_zero]
  rw [h]
  constructor <;> ring

lemma hasDerivAt_F_comp {c : ℂ → ℂ × ℂ} {u v z : ℂ}
    (h1 : HasDerivAt (fun ζ => (c ζ).1) u z)
    (h2 : HasDerivAt (fun ζ => (c ζ).2) v z) :
    HasDerivAt (F ∘ c) (-Complex.exp (c z).2 * alpha (c z) (u, v)) z := by
  simpa [alpha] using (hasStrictFDerivAt_F (c z)).hasFDerivAt.comp_hasDerivAt z (h1.prodMk h2)

lemma toSpanSingleton_restrict_apply (a b : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ) b = a * b := by
  change b • a = a * b
  rw [smul_eq_mul, mul_comm]

lemma hasDerivWithinAt_F_comp_real {c : ℝ → ℂ × ℂ} {s : Set ℝ} {t : ℝ} {v : ℂ × ℂ}
    (hc : HasDerivWithinAt c v s t) :
    HasDerivWithinAt (F ∘ c) (-Complex.exp (c t).2 * alpha (c t) v) s t := by
  simpa [alpha] using
    ((hasStrictFDerivAt_F (c t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt t hc

lemma integral_curve_iff_F_const {γ : ℝ → ℂ × ℂ}
    (hdiff : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) :
    (∀ t ∈ Set.Icc 0 1, alpha (γ t) (derivWithin γ (Set.Icc 0 1) t) = 0) ↔
      ∀ t ∈ Set.Icc 0 1, F (γ t) = F (γ 0) := by
  have hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (F ∘ γ) (-Complex.exp (γ t).2 * alpha (γ t)
        (derivWithin γ (Set.Icc 0 1) t)) (Set.Icc 0 1) t := fun t ht =>
    hasDerivWithinAt_F_comp_real (hdiff.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  constructor
  · intro htan
    have hdiffF : DifferentiableOn ℝ (F ∘ γ) (Set.Icc 0 1) :=
      fun t ht => (hγ t ht).differentiableWithinAt
    have hfderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, fderivWithin ℝ (F ∘ γ) (Set.Icc 0 1) t = 0 := by
      intro t ht
      have h := hγ t ht
      rw [htan t ht, mul_zero] at h
      rw [h.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      ext
      simp
    intro t ht
    exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiffF hfderiv ht
      (Set.left_mem_Icc.mpr zero_le_one)
  · intro hF t ht
    have hd0 : HasDerivWithinAt (F ∘ γ) 0 (Set.Icc 0 1) t :=
      (hasDerivWithinAt_const t (Set.Icc 0 1) (F (γ 0))).congr hF (hF t ht)
    exact (mul_eq_zero.mp (((hγ t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)).symm.trans
      (hd0.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)))).resolve_left
      (neg_ne_zero.mpr (Complex.exp_ne_zero _))

lemma F_hasStrictDerivAt_comp {D : Set ℂ} {σ : ℂ → ℂ × ℂ}
    (hD : IsOpen D) (h0 : (0 : ℂ) ∈ D) (hσ : DifferentiableOn ℂ σ D) :
    HasStrictDerivAt (F ∘ σ) (-Complex.exp (σ 0).2 * alpha (σ 0) (deriv σ 0)) 0 := by
  have hσ0 : HasStrictDerivAt σ (deriv σ 0) 0 :=
    (hσ.analyticAt (hD.mem_nhds h0)).hasStrictDerivAt
  simpa [alpha] using (hasStrictFDerivAt_F (σ 0)).comp_hasStrictDerivAt 0 hσ0

lemma isFoliationChart_of_F_eq_snd {e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)} {V W : Set ℂ}
    (hV : IsOpen V) (hVc : IsConnected V) (hW : IsOpen W) (htarget : e.target = V ×ˢ W)
    (hdiff : DifferentiableOn ℂ e e.source) (hdiff_symm : DifferentiableOn ℂ e.symm e.target)
    (hF : ∀ q ∈ e.target, F (e.symm q) = q.2) : IsFoliationChart e V W := by
  refine ⟨hV, hVc, hW, htarget, hdiff, hdiff_symm, ?_⟩
  intro z hz w hw
  have hmem : ∀ ζ ∈ V, (ζ, w) ∈ e.target := fun ζ hζ => by
    rw [htarget]
    exact ⟨hζ, hw⟩
  have hslice_diff :=
    (hdiff_symm.differentiableAt (e.open_target.mem_nhds (hmem z hz))).comp z
      ((differentiableAt_id (𝕜 := ℂ) (x := z)).prodMk (differentiableAt_const w))
  have h1 : HasDerivAt (fun ζ => (e.symm (ζ, w)).1) (deriv (fun ζ => e.symm (ζ, w)) z).1 z :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z hslice_diff.hasDerivAt
  have h2 : HasDerivAt (fun ζ => (e.symm (ζ, w)).2) (deriv (fun ζ => e.symm (ζ, w)) z).2 z :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z hslice_diff.hasDerivAt
  have hconst : (fun ζ => F (e.symm (ζ, w))) =ᶠ[nhds z] fun _ => w := by
    filter_upwards [hV.mem_nhds hz] with ζ hζ
    exact hF (ζ, w) (hmem ζ hζ)
  have heq := (hasDerivAt_F_comp h1 h2).unique ((hasDerivAt_const z w).congr_of_eventuallyEq hconst)
  exact (mul_eq_zero.mp heq).resolve_left (neg_ne_zero.mpr (Complex.exp_ne_zero _))

lemma exists_chart (p₀ : ℂ × ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)) (V W : Set ℂ),
      IsFoliationChart e V W ∧ p₀ ∈ e.source ∧ e.source ⊆ Metric.ball p₀ ε ∧
      ∀ p ∈ e.source, (e p).2 = F p := by

  let w : ℂ × ℂ → ℂ := fun q => q.2 + Complex.I * q.1
  let v : ℂ × ℂ → ℂ := fun q => q.2 - Complex.I * q.1
  have hF2 : ∀ q, 2 * F q = Complex.exp (w q) + Complex.exp (v q) := two_mul_F_eq
  have hwv : ∀ q : ℂ × ℂ, ((w q - v q) / (2 * Complex.I), (w q + v q) / 2) = q := fun q => by
    have h := wv_coords (w q) (v q)
    rw [show (w q + v q) / 2 = q.2 by ring] at h ⊢
    refine Prod.ext ?_ rfl
    exact mul_left_cancel₀ Complex.I_ne_zero (add_left_cancel (h.1.trans (by ring)))
  have hw_R : ∀ a b : ℂ, (a + b) / 2 + Complex.I * ((a - b) / (2 * Complex.I)) = a :=
    fun a b => (wv_coords a b).1
  have hv_R : ∀ a b : ℂ, (a + b) / 2 - Complex.I * ((a - b) / (2 * Complex.I)) = b :=
    fun a b => (wv_coords a b).2

  let Φ : ℂ × ℂ → ℂ × ℂ := fun q => (w q, F q)
  let r : ℂ × ℂ → ℂ := fun z => (2 * z.2 - Complex.exp z.1) * Complex.exp (-v p₀)
  let Ψ : ℂ × ℂ → ℂ × ℂ := fun z =>
    ((z.1 - (v p₀ + Complex.log (r z))) / (2 * Complex.I), (z.1 + (v p₀ + Complex.log (r z))) / 2)
  have hΦd : Differentiable ℂ Φ :=
    (differentiable_snd.add (differentiable_fst.const_mul Complex.I)).prodMk differentiable_F
  have hr : Differentiable ℂ r := ((differentiable_snd.const_mul (2 : ℂ)).sub
    (Complex.differentiable_exp.comp differentiable_fst)).mul_const (Complex.exp (-v p₀))

  let O := {z : ℂ × ℂ | 0 < (r z).re}
  have hO : IsOpen O := isOpen_lt continuous_const (Complex.continuous_re.comp hr.continuous)
  have hslit : ∀ z ∈ O, r z ∈ Complex.slitPlane := fun z hz => Or.inl hz
  have hM : Differentiable ℂ (fun ab : ℂ × ℂ =>
      ((ab.1 - ab.2) / (2 * Complex.I), (ab.1 + ab.2) / 2)) := by
    fun_prop
  have hΨd : ∀ z ∈ O, DifferentiableAt ℂ Ψ z := fun z hz =>
    (hM _).comp z (f := fun z : ℂ × ℂ => (z.1, v p₀ + Complex.log (r z)))
      (differentiableAt_fst.prodMk ((differentiableAt_const _).add
        ((Complex.differentiableAt_log (hslit z hz)).comp z (hr z))))
  have hΨc : ContinuousOn Ψ O := fun z hz => (hΨd z hz).continuousAt.continuousWithinAt
  have hΦΨ : ∀ z ∈ O, Φ (Ψ z) = z := fun z hz => by
    have hne : r z ≠ 0 := Complex.slitPlane_ne_zero (hslit z hz)
    refine Prod.ext (hw_R _ _) (mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_)
    change 2 * F (Ψ z) = 2 * z.2
    rw [hF2]
    change Complex.exp ((z.1 + (v p₀ + Complex.log (r z))) / 2 + Complex.I *
        ((z.1 - (v p₀ + Complex.log (r z))) / (2 * Complex.I))) +
      Complex.exp ((z.1 + (v p₀ + Complex.log (r z))) / 2 - Complex.I *
        ((z.1 - (v p₀ + Complex.log (r z))) / (2 * Complex.I))) = _
    rw [hw_R, hv_R, Complex.exp_add, Complex.exp_log hne]
    have e : Complex.exp (v p₀) * Complex.exp (-v p₀) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    change _ + Complex.exp (v p₀) * ((2 * z.2 - Complex.exp z.1) * Complex.exp (-v p₀)) = _
    linear_combination (2 * z.2 - Complex.exp z.1) * e

  let strip := {q : ℂ × ℂ | -Real.pi < (v q - v p₀).im ∧ (v q - v p₀).im < Real.pi}
  have hstrip : IsOpen strip := by
    have hv : Continuous v := continuous_snd.sub (continuous_const.mul continuous_fst)
    have hc : Continuous fun q : ℂ × ℂ => (v q - v p₀).im :=
      Complex.continuous_im.comp (hv.sub continuous_const)
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hΨΦ : ∀ q ∈ strip, Ψ (Φ q) = q := fun q hq => by
    have h1 : r (Φ q) = Complex.exp (v q - v p₀) := by
      change (2 * F q - Complex.exp (w q)) * Complex.exp (-v p₀) = _
      rw [hF2 q, add_sub_cancel_left, sub_eq_add_neg, Complex.exp_add]
    change ((w q - (v p₀ + Complex.log (r (Φ q)))) / (2 * Complex.I),
      (w q + (v p₀ + Complex.log (r (Φ q)))) / 2) = q
    rw [h1, Complex.log_exp hq.1 hq.2.le, show v p₀ + (v q - v p₀) = v q by ring]
    exact hwv q

  have hr₀ : r (w p₀, F p₀) = 1 := by
    change (2 * F p₀ - Complex.exp (w p₀)) * Complex.exp (-v p₀) = 1
    rw [hF2, add_sub_cancel_left, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hΨ₀ : Ψ (w p₀, F p₀) = p₀ := by
    change ((w p₀ - (v p₀ + Complex.log (r (w p₀, F p₀)))) / (2 * Complex.I),
      (w p₀ + (v p₀ + Complex.log (r (w p₀, F p₀)))) / 2) = p₀
    rw [hr₀, Complex.log_one, add_zero]
    exact hwv p₀

  have hmem : (w p₀, F p₀) ∈ O ∩ Ψ ⁻¹' Metric.ball p₀ ε := by
    refine ⟨?_, ?_⟩
    · change 0 < (r (w p₀, F p₀)).re
      rw [hr₀, Complex.one_re]
      exact one_pos
    · rw [Set.mem_preimage, hΨ₀]
      exact Metric.mem_ball_self hε
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.isOpen_iff.mp (hΨc.isOpen_inter_preimage hO Metric.isOpen_ball) _ hmem
  set T := Metric.ball (w p₀) ρ ×ˢ Metric.ball (F p₀) ρ
  have hT : T ⊆ O ∩ Ψ ⁻¹' Metric.ball p₀ ε := fun z hz =>
    hball ((ball_prod_same _ _ _ : T = Metric.ball (w p₀, F p₀) ρ) ▸ hz)
  have hTo : IsOpen T := Metric.isOpen_ball.prod Metric.isOpen_ball
  let e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    { toFun := Φ
      invFun := Ψ
      source := Metric.ball p₀ ε ∩ Φ ⁻¹' T ∩ strip
      target := T
      map_source' := fun _ hq => hq.1.2
      map_target' := fun z hz => by
        refine ⟨⟨(hT hz).2, ?_⟩, ?_⟩
        · rw [Set.mem_preimage, hΦΨ z (hT hz).1]
          exact hz
        · have hv : v (Ψ z) - v p₀ = Complex.log (r z) := by
            change (z.1 + (v p₀ + Complex.log (r z))) / 2 - Complex.I *
              ((z.1 - (v p₀ + Complex.log (r z))) / (2 * Complex.I)) - v p₀ = _
            rw [hv_R]
            ring
          have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hT hz).1))
          change -Real.pi < (v (Ψ z) - v p₀).im ∧ (v (Ψ z) - v p₀).im < Real.pi
          rw [hv, Complex.log_im]
          exact ⟨(neg_lt_neg (half_lt_self Real.pi_pos)).trans ha.1,
            ha.2.trans (half_lt_self Real.pi_pos)⟩
      left_inv' := fun q hq => hΨΦ q hq.2
      right_inv' := fun z hz => hΦΨ z (hT hz).1
      open_source := (Metric.isOpen_ball.inter (hTo.preimage hΦd.continuous)).inter hstrip
      open_target := hTo
      continuousOn_toFun := hΦd.continuous.continuousOn
      continuousOn_invFun := hΨc.mono fun z hz => (hT hz).1 }
  refine ⟨e, _, _, isFoliationChart_of_F_eq_snd Metric.isOpen_ball
    ⟨Metric.nonempty_ball.mpr hρ, (convex_ball _ ρ).isPreconnected⟩ Metric.isOpen_ball rfl
    hΦd.differentiableOn (fun z hz => (hΨd z (hT hz).1).differentiableWithinAt)
    (fun z hz => congrArg Prod.snd (hΦΨ z (hT hz).1)), ⟨⟨Metric.mem_ball_self hε,
      Metric.mem_ball_self hρ, Metric.mem_ball_self hρ⟩, ?_⟩, fun p hp => hp.1.1, fun _ _ => rfl⟩
  change -Real.pi < (v p₀ - v p₀).im ∧ (v p₀ - v p₀).im < Real.pi
  rw [sub_self, Complex.zero_im]
  exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩

lemma exists_plaque_in_level_and_ball (p₀ : ℂ × ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Set (ℂ × ℂ), IsPlaque P ∧ p₀ ∈ P ∧ P ⊆ F ⁻¹' {F p₀} ∧ P ⊆ Metric.ball p₀ ε := by
  obtain ⟨e, V, W, hchart, hp₀, hsub, heq⟩ := exists_chart p₀ hε
  have hep₀ : e p₀ ∈ V ×ˢ W := hchart.2.2.2.1 ▸ e.map_source hp₀
  have hF₀ : F p₀ ∈ W := heq p₀ hp₀ ▸ hep₀.2
  have hmem : ∀ q ∈ V ×ˢ {F p₀}, q ∈ e.target := fun q hq => by
    rw [hchart.2.2.2.1]
    exact ⟨hq.1, by rw [Set.mem_singleton_iff.mp hq.2]; exact hF₀⟩
  refine ⟨e.symm '' (V ×ˢ {F p₀}), ⟨e, V, W, F p₀, hchart, hF₀, rfl⟩, ?_, ?_, ?_⟩
  · exact ⟨e p₀, ⟨hep₀.1, heq p₀ hp₀⟩, e.left_inv hp₀⟩
  · rintro p ⟨q, hq, rfl⟩
    have h1 := heq (e.symm q) (e.map_target (hmem q hq))
    rw [e.right_inv (hmem q hq)] at h1
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← h1]
    exact hq.2
  · rintro p ⟨q, hq, rfl⟩
    exact hsub (e.map_target (hmem q hq))

lemma alpha_ker_dim_one {p u v : ℂ × ℂ} (hu_ne : u ≠ 0)
    (hu : alpha p u = 0) (hv : alpha p v = 0) : ∃ c : ℂ, v = c • u := by
  have hab : (Complex.sin p.1, -Complex.cos p.1) ≠ 0 := fun h => by
    have hsc := Complex.sin_sq_add_cos_sq p.1
    have hs : Complex.sin p.1 = 0 := congrArg Prod.fst h
    have hc : Complex.cos p.1 = 0 := neg_eq_zero.mp (congrArg Prod.snd h)
    rw [hs, hc] at hsc
    norm_num at hsc
  rw [alpha] at hu hv
  exact exists_eq_smul_of_mem_ker hab hu_ne (by linear_combination hu) (by linear_combination hv)

lemma fderiv_chart_snd_eq_zero {e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)} {V W : Set ℂ}
    (hchart : IsFoliationChart e V W) {p : ℂ × ℂ} (hp : p ∈ e.source) {v : ℂ × ℂ}
    (hv : alpha p v = 0) : fderiv ℂ (fun q => (e q).2) p v = 0 := by
  obtain ⟨_, _, _, htarget, hdiff_e, hdiff_symm, htan⟩ := hchart
  have hep : e p ∈ V ×ˢ W := htarget ▸ e.map_source hp
  set z := (e p).1
  set w := (e p).2
  have hz : z ∈ V := hep.1
  have hw : w ∈ W := hep.2
  have hde : HasFDerivAt e (fderiv ℂ e p) p :=
    (hdiff_e.differentiableAt (e.open_source.mem_nhds hp)).hasFDerivAt
  have hdsymm : HasFDerivAt e.symm (fderiv ℂ e.symm (e p)) (e p) :=
    (hdiff_symm.differentiableAt (e.open_target.mem_nhds (e.map_source hp))).hasFDerivAt
  have hcomp : HasFDerivAt (e ∘ e.symm) ((fderiv ℂ e p).comp (fderiv ℂ e.symm (e p))) (e p) := by
    have hde' : HasFDerivAt e (fderiv ℂ e p) (e.symm (e p)) := by
      rwa [e.left_inv hp]
    exact hde'.comp (e p) hdsymm
  have hid : HasFDerivAt (e ∘ e.symm) (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (e p) := by
    apply (hasFDerivAt_id (e p)).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with q hq
    exact e.right_inv hq
  have hcomp_id : (fderiv ℂ e p).comp (fderiv ℂ e.symm (e p)) = ContinuousLinearMap.id ℂ (ℂ × ℂ) :=
    hcomp.unique hid
  set u := deriv (fun ζ => e.symm (ζ, w)) z
  have hu_eq : u = fderiv ℂ e.symm (e p) (1, 0) := by
    have hinj : HasDerivAt (fun ζ : ℂ => (ζ, w)) (1, 0) z :=
      (hasDerivAt_id z).prodMk (hasDerivAt_const z w)
    have hcomp_u : HasDerivAt (fun ζ => e.symm (ζ, w)) (fderiv ℂ e.symm (e p) (1, 0)) z :=
      hdsymm.comp_hasDerivAt z hinj
    exact hcomp_u.deriv
  have hfe_u : fderiv ℂ e p u = (1, 0) := by
    rw [hu_eq]
    have := ContinuousLinearMap.ext_iff.mp hcomp_id (1, 0)
    simpa using this
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hfe_u
    exact one_ne_zero (Prod.ext_iff.mp hfe_u).1.symm
  have hu_alpha : alpha p u = 0 := by
    have h := htan z hz w hw
    have hzw : (z, w) = e p := rfl
    rw [hzw, e.left_inv hp] at h
    exact h
  obtain ⟨c, rfl⟩ := alpha_ker_dim_one hu_ne hu_alpha hv
  have hfsnd : fderiv ℂ (fun q => (e q).2) p =
      (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ e p) :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp p hde).fderiv
  rw [hfsnd]
  simp only [ContinuousLinearMap.comp_apply, map_smul, hfe_u]
  simp

lemma exists_nhds_chart_snd_eq_of_F_eq {e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)} {V W : Set ℂ}
    (hchart : IsFoliationChart e V W) {p : ℂ × ℂ} (hp : p ∈ e.source) :
    ∃ N : Set (ℂ × ℂ), IsOpen N ∧ p ∈ N ∧ N ⊆ e.source ∧
      ∀ q ∈ N, F q = F p → (e q).2 = (e p).2 := by

  obtain ⟨ε, hε, hball_src⟩ := Metric.isOpen_iff.mp e.open_source p hp
  obtain ⟨e₀, V₀, W₀, hchart₀, hp_src₀, hsub₀, heq₀⟩ := exists_chart p hε
  set c := F p

  have hq_eq : ∀ q ∈ e₀.source, F q = c → q = e₀.symm ((e₀ q).1, c) ∧ (e₀ q).1 ∈ V₀ := by
    intro q hq hFq
    have h : e₀ q ∈ V₀ ×ˢ W₀ := hchart₀.2.2.2.1 ▸ e₀.map_source hq
    refine ⟨?_, h.1⟩
    rw [← hFq, ← heq₀ _ hq, Prod.mk.eta, e₀.left_inv hq]
  have hc : c ∈ W₀ := by
    have h : e₀ p ∈ V₀ ×ˢ W₀ := hchart₀.2.2.2.1 ▸ e₀.map_source hp_src₀
    have h2 := h.2
    rwa [heq₀ _ hp_src₀] at h2
  have hslice_tgt : ∀ z ∈ V₀, (z, c) ∈ e₀.target := fun z hz => by
    rw [hchart₀.2.2.2.1]
    exact ⟨hz, hc⟩
  have hslice_maps : ∀ z ∈ V₀, e₀.symm (z, c) ∈ e.source := fun z hz =>
    hball_src (hsub₀ (e₀.map_target (hslice_tgt z hz)))

  let ψ : ℂ → ℂ := fun z => (e (e₀.symm (z, c))).2
  have hψ : ∀ z ∈ V₀, HasDerivAt ψ 0 z := by
    intro z hz
    have hs1 :=
      (hchart₀.2.2.2.2.2.1.differentiableAt (e₀.open_target.mem_nhds (hslice_tgt z hz))).comp z
        ((differentiableAt_id (𝕜 := ℂ) (x := z)).prodMk (differentiableAt_const c))
    have hs2 := differentiableAt_snd.comp _
      (hchart.2.2.2.2.1.differentiableAt (e.open_source.mem_nhds (hslice_maps z hz)))
    have hd := hs2.hasFDerivAt.comp_hasDerivAt z hs1.hasDerivAt
    change HasDerivAt ψ
      (fderiv ℂ (fun q => (e q).2) (e₀.symm (z, c)) (deriv (fun ζ => e₀.symm (ζ, c)) z)) z at hd
    rwa [fderiv_chart_snd_eq_zero hchart (hslice_maps z hz) (hchart₀.2.2.2.2.2.2 z hz c hc)]
      at hd
  have hψ_const : ∀ z ∈ V₀, ∀ z' ∈ V₀, ψ z = ψ z' := fun z hz z' hz' =>
    hchart₀.1.is_const_of_deriv_eq_zero hchart₀.2.1.isPreconnected
      (fun z hz => (hψ z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hψ z hz).deriv) hz hz'
  refine ⟨e₀.source, e₀.open_source, hp_src₀, fun q hq => hball_src (hsub₀ hq), fun q hq hFq => ?_⟩
  obtain ⟨hq_eq', hq_V⟩ := hq_eq q hq hFq
  obtain ⟨hp_eq', hp_V⟩ := hq_eq p hp_src₀ rfl
  calc
    (e q).2 = ψ (e₀ q).1 := by conv_lhs => rw [hq_eq']
    _ = ψ (e₀ p).1 := hψ_const _ hq_V _ hp_V
    _ = (e p).2 := by conv_rhs => rw [hp_eq']

theorem leafTopology_eq :
    leafTopology = (inferInstance : TopologicalSpace (ℂ × ℂ)) ⊓ TopologicalSpace.induced F ⊥ := by
  have hnhds : ∀ p : ℂ × ℂ, @nhds _ ((inferInstance : TopologicalSpace (ℂ × ℂ)) ⊓
      TopologicalSpace.induced F ⊥) p = nhds p ⊓ Filter.principal (F ⁻¹' {F p}) := by
    intro p
    rw [nhds_inf, @nhds_induced ℂ (ℂ × ℂ) ⊥ F p, @nhds_discrete ℂ ⊥ (@DiscreteTopology.mk ℂ ⊥ rfl),
      Filter.comap_pure]
  refine le_antisymm ((le_iff_nhds _ _).mpr fun p => ?_) (le_generateFrom ?_)
  · rw [hnhds]
    refine le_inf (fun s hs => ?_) (Filter.le_principal_iff.mpr ?_)
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
      obtain ⟨P, hP, hpP, _, hPball⟩ := exists_plaque_in_level_and_ball p hε
      exact Filter.mem_of_superset (@IsOpen.mem_nhds _ leafTopology _ _
        (TopologicalSpace.isOpen_generateFrom_of_mem hP) hpP) (hPball.trans hball)
    · obtain ⟨P, hP, hpP, hPF, _⟩ := exists_plaque_in_level_and_ball p one_pos
      exact Filter.mem_of_superset (@IsOpen.mem_nhds _ leafTopology _ _
        (TopologicalSpace.isOpen_generateFrom_of_mem hP) hpP) hPF
  · rintro _ ⟨e, V, W, w, hchart, hw, rfl⟩
    refine (@isOpen_iff_mem_nhds (ℂ × ℂ) (inferInstance ⊓ TopologicalSpace.induced F ⊥) _).mpr ?_
    rintro p ⟨q, hq, rfl⟩
    rw [hnhds, Filter.mem_inf_principal]
    have hq_tgt : q ∈ e.target := by
      rw [hchart.2.2.2.1]
      exact ⟨hq.1, by rw [Set.mem_singleton_iff.mp hq.2]; exact hw⟩
    obtain ⟨N, hN, hpN, hNsrc, hNeq⟩ :=
      exists_nhds_chart_snd_eq_of_F_eq hchart (e.map_target hq_tgt)
    filter_upwards [hN.mem_nhds hpN] with r hr hrF
    have hr2 : (e r).2 = w := by
      rw [hNeq r hr hrF, e.right_inv hq_tgt]
      exact hq.2
    have hrt : e r ∈ V ×ˢ W := hchart.2.2.2.1 ▸ e.map_source (hNsrc hr)
    exact ⟨e r, ⟨hrt.1, hr2⟩, e.left_inv (hNsrc hr)⟩

theorem continuous_leafTopology_iff {X : Type*} [TopologicalSpace X] {f : X → ℂ × ℂ} :
    @Continuous X (ℂ × ℂ) _ leafTopology f ↔ Continuous f ∧ IsLocallyConstant (F ∘ f) := by
  rw [leafTopology_eq, continuous_inf_rng, continuous_induced_rng]
  exact and_congr_right'
    (@IsLocallyConstant.iff_continuous X ℂ _ ⊥ (@DiscreteTopology.mk ℂ ⊥ rfl) (F ∘ f)).symm

lemma isOpen_leafTopology_preimage_F (c : ℂ) :
    @IsOpen (ℂ × ℂ) leafTopology (F ⁻¹' {c}) :=
  @IsLocallyConstant.isOpen_fiber _ _ leafTopology _
    ((@continuous_leafTopology_iff (ℂ × ℂ) leafTopology id).mp (@continuous_id _ leafTopology)).2 c

lemma leaf_subset_level_set (p₀ : ℂ × ℂ) : leaf p₀ ⊆ F ⁻¹' {F p₀} :=
  fun _ hp => @IsLocallyConstant.apply_eq_of_isPreconnected _ _ leafTopology _
    ((@IsLocallyConstant.iff_isOpen_fiber _ _ leafTopology F).mpr isOpen_leafTopology_preimage_F)
    _ (@isPreconnected_connectedComponent _ leafTopology p₀) _ _ hp
    (@mem_connectedComponent _ leafTopology p₀)

lemma leafTopology_le_eucl : leafTopology ≤ (inferInstance : TopologicalSpace (ℂ × ℂ)) := by
  rw [leafTopology_eq]
  exact inf_le_left

lemma continuous_to_leafTopology_of_F_eq {X : Type*} [TopologicalSpace X]
    {γ : X → ℂ × ℂ} (hcont : Continuous γ) {c : ℂ} (hF : ∀ t, F (γ t) = c) :
    @Continuous X (ℂ × ℂ) _ leafTopology γ :=
  continuous_leafTopology_iff.mpr
    ⟨hcont, IsLocallyConstant.of_constant _ fun x y => by simp only [Function.comp_apply, hF]⟩

open Complex in

lemma F_deck (q : ℂ × ℂ) (m n : ℤ) :
    F (q.1 + Real.pi * (m - n), q.2 + Real.pi * I * (m + n)) = F q := by
  have ew : q.2 + Real.pi * I * (m + n) + I * (q.1 + Real.pi * (m - n)) =
      (q.2 + I * q.1) + m * (2 * Real.pi * I) := by ring
  have ev : q.2 + Real.pi * I * (m + n) - I * (q.1 + Real.pi * (m - n)) =
      (q.2 - I * q.1) + n * (2 * Real.pi * I) := by ring
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [two_mul_F_eq, two_mul_F_eq]
  dsimp only
  rw [ew, ev, Complex.exp_add (q.2 + I * q.1), Complex.exp_add (q.2 - I * q.1),
    exp_int_mul_two_pi_mul_I,
    exp_int_mul_two_pi_mul_I, mul_one, mul_one]

open Complex in

noncomputable instance deckAction (c : ℂ) : AddAction (ℤ × ℤ) {q : ℂ × ℂ // F q = c} where
  vadd g q := ⟨(q.1.1 + Real.pi * (g.1 - g.2), q.1.2 + Real.pi * I * (g.1 + g.2)),
    (F_deck q.1 g.1 g.2).trans q.2⟩
  zero_vadd q := by
    apply Subtype.ext
    change (q.1.1 + Real.pi * (((0 : ℤ) : ℂ) - ((0 : ℤ) : ℂ)),
      q.1.2 + Real.pi * I * (((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ))) = q.1
    simp
  add_vadd g h q := by
    apply Subtype.ext
    change (q.1.1 + Real.pi * (((g.1 + h.1 : ℤ) : ℂ) - ((g.2 + h.2 : ℤ) : ℂ)),
      q.1.2 + Real.pi * I * (((g.1 + h.1 : ℤ) : ℂ) + ((g.2 + h.2 : ℤ) : ℂ))) =
      (q.1.1 + Real.pi * (h.1 - h.2) + Real.pi * (g.1 - g.2),
        q.1.2 + Real.pi * I * (h.1 + h.2) + Real.pi * I * (g.1 + g.2))
    push_cast
    ext <;> ring

noncomputable def xHalf (t : ℝ) : ℂ :=
  (Real.pi / 2 : ℂ) * (1 - Complex.exp (4 * Real.pi * Complex.I * t))

noncomputable def xHalf' (t : ℝ) : ℂ :=
  (Real.pi / 2 : ℂ) * (-4 * Real.pi * Complex.I * Complex.exp (4 * Real.pi * Complex.I * t))

noncomputable def gammaX (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then xHalf t else -xHalf (1 - t)

lemma xHalf_zero : xHalf 0 = 0 := by
  simp [xHalf]

lemma xHalf_half : xHalf (1 / 2) = 0 := by
  unfold xHalf
  have harg : (4 : ℂ) * Real.pi * Complex.I * (1 / 2 : ℝ) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_two_pi_mul_I]
  ring

lemma hasDerivAt_xHalf (t : ℝ) : HasDerivAt xHalf (xHalf' t) t := by
  unfold xHalf xHalf'
  have hlin : HasDerivAt (fun s : ℝ => (4 : ℂ) * Real.pi * Complex.I * (s : ℂ))
      ((4 : ℂ) * Real.pi * Complex.I) t := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((4 : ℂ) * Real.pi * Complex.I)
    simpa [Complex.ofRealCLM_apply] using h
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((4 : ℂ) * Real.pi * Complex.I * (s : ℂ)))
      (Complex.exp ((4 : ℂ) * Real.pi * Complex.I * (t : ℂ)) * ((4 : ℂ) * Real.pi * Complex.I))
          t := by
    have h := ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
    rw [toSpanSingleton_restrict_apply] at h
    exact h
  have hsub := (hasDerivAt_const t (1 : ℂ)).sub hexp
  have hmul := hsub.const_mul (Real.pi / 2 : ℂ)
  have hder : (Real.pi / 2 : ℂ) *
      (0 - Complex.exp ((4 : ℂ) * Real.pi * Complex.I * (t : ℂ)) * ((4 : ℂ) * Real.pi * Complex.I))
          =
      (Real.pi / 2 : ℂ) * (-4 * Real.pi * Complex.I * Complex.exp (4 * Real.pi * Complex.I * t)) :=
          by
    ring
  rw [hder] at hmul
  exact hmul

lemma xHalf_sub_pi_div_two (t : ℝ) :
    xHalf t - (Real.pi / 2 : ℂ) =
      -(Real.pi / 2 : ℂ) * Complex.exp ((4 * Real.pi * t : ℝ) * Complex.I) := by
  unfold xHalf
  push_cast
  ring_nf

lemma cos_xHalf_ne_zero (t : ℝ) : Complex.cos (xHalf t) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h0
  have hdiff : xHalf t - (Real.pi / 2 : ℂ) = (k : ℂ) * Real.pi := by
    rw [hk]; ring
  have hnorm_lhs : ‖xHalf t - (Real.pi / 2 : ℂ)‖ = Real.pi / 2 := by
    rw [xHalf_sub_pi_div_two, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg]
    have hpi : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
    rw [show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hpi.le]
  have hnorm_rhs : ‖(k : ℂ) * Real.pi‖ = |(k : ℝ)| * Real.pi := by
    rw [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have heq : |(k : ℝ)| * Real.pi = Real.pi / 2 := by
    rw [← hnorm_rhs, ← hdiff, hnorm_lhs]
  have habs : |(k : ℝ)| = 1 / 2 :=
    mul_right_cancel₀ Real.pi_pos.ne' (heq.trans (by ring))
  have h2k : (2 * |k| : ℤ) = 1 := by
    have hcast : ((2 * |k| : ℤ) : ℝ) = (1 : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hcast
  omega

noncomputable def yLift (t : ℝ) : ℂ :=
  -Complex.isCoveringMap_exp.liftPath
    ⟨fun s : unitInterval => (⟨Complex.cos (xHalf s), cos_xHalf_ne_zero s⟩ : {z : ℂ // z ≠ 0}),
      ((Complex.continuous_cos.comp ((continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_xHalf t).continuousAt).comp continuous_subtype_val)).subtype_mk _)⟩
    0 (Subtype.ext (by simp [xHalf_zero])) (Set.projIcc 0 1 zero_le_one t)

lemma exp_neg_yLift {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Complex.exp (-yLift t) = Complex.cos (xHalf t) := by
  rw [yLift, neg_neg]
  refine (congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts _ _ _)
    (Set.projIcc (0 : ℝ) 1 zero_le_one t))).trans ?_
  simp [Set.projIcc_of_mem zero_le_one ht]

lemma F_xHalf_yLift {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : F (xHalf t, yLift t) = 1 := by
  simp only [F]
  rw [← exp_neg_yLift ht, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

lemma yLift_zero : yLift 0 = 0 := by
  rw [yLift, show Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 from Subtype.ext (by simp),
    IsCoveringMap.liftPath_zero, neg_zero]

noncomputable def gammaY (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then yLift t else yLift (1 - t)

noncomputable def Gamma (t : ℝ) : ℂ × ℂ :=
  (gammaX t, gammaY t)

lemma continuous_Gamma : Continuous Gamma := by
  have hx : Continuous xHalf := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_xHalf
      t).continuousAt
  have hy : Continuous yLift := by
    unfold yLift
    exact ((ContinuousMap.continuous _).comp continuous_projIcc).neg
  have hgx : Continuous gammaX := by
    unfold gammaX
    refine Continuous.if_le hx (hx.comp (continuous_const.sub continuous_id)).neg
      continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [this, xHalf_half, neg_zero]
  have hgy : Continuous gammaY := by
    unfold gammaY
    refine Continuous.if_le hy (hy.comp (continuous_const.sub continuous_id))
      continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [this]
  exact hgx.prodMk hgy

lemma F_Gamma_eq_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : F (Gamma t) = 1 := by
  unfold Gamma gammaX gammaY
  split_ifs
  · exact F_xHalf_yLift ht
  · have h := F_xHalf_yLift (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simp only [F, Complex.cos_neg] at h ⊢
    exact h

lemma Gamma_zero : Gamma 0 = (0, 0) := by
  simp [Gamma, gammaX, gammaY, xHalf_zero, yLift_zero]

lemma Gamma_one : Gamma 1 = (0, 0) := by
  have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
  simp only [Gamma, gammaX, gammaY, h1, ↓reduceIte, sub_self, xHalf_zero, neg_zero, yLift_zero]

lemma re_sub_gammaX_pos (t : ℝ) :
    0 < ((Real.pi / 2 : ℂ) - (-xHalf (1 - t))).re := by
  have h1 : (Real.pi / 2 : ℂ) - (-xHalf (1 - t)) =
      (Real.pi : ℂ) - (Real.pi / 2 : ℂ) * Complex.exp ((4 * Real.pi * (1 - t) : ℝ) * Complex.I) :=
        by
    rw [show (Real.pi / 2 : ℂ) - -xHalf (1 - t) = Real.pi + (xHalf (1 - t) - Real.pi / 2) by ring,
      xHalf_sub_pi_div_two]
    ring
  rw [h1]
  have hre : ((Real.pi : ℂ) - (Real.pi / 2 : ℂ) *
      Complex.exp ((4 * Real.pi * (1 - t) : ℝ) * Complex.I)).re =
      Real.pi - (Real.pi / 2) * Real.cos (4 * Real.pi * (1 - t)) := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rw [hre]
  have hcos_le : Real.pi / 2 * Real.cos (4 * Real.pi * (1 - t)) ≤ Real.pi / 2 * 1 :=
    mul_le_mul_of_nonneg_left (Real.cos_le_one _) (half_pos Real.pi_pos).le
  linarith [Real.pi_pos]

noncomputable def liftLoop (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then
    Complex.log (Real.pi / 2 : ℂ) + Complex.I * Real.pi + 4 * Real.pi * Complex.I * t
  else
    Complex.log ((Real.pi / 2 : ℂ) - (-xHalf (1 - t))) + 3 * Complex.I * Real.pi

lemma continuous_liftLoop : Continuous liftLoop := by
  unfold liftLoop
  have h1 : Continuous (fun t : ℝ =>
      Complex.log (Real.pi / 2 : ℂ) + Complex.I * Real.pi + 4 * Real.pi * Complex.I * t) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have h2 : Continuous (fun t : ℝ =>
      Complex.log ((Real.pi / 2 : ℂ) - (-xHalf (1 - t))) + 3 * Complex.I * Real.pi) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hre := re_sub_gammaX_pos t
    have hx : Continuous (fun s : ℝ => (Real.pi / 2 : ℂ) - (-xHalf (1 - s))) :=
      continuous_const.sub ((continuous_iff_continuousAt.mpr fun s =>
        (hasDerivAt_xHalf s).continuousAt).comp (continuous_const.sub continuous_id)).neg
    have hlog := ContinuousAt.comp (g := Complex.log)
      (f := fun s : ℝ => (Real.pi / 2 : ℂ) - (-xHalf (1 - s)))
      (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).continuousAt
      hx.continuousAt
    exact hlog.add continuous_const.continuousAt
  refine Continuous.if_le h1 h2 continuous_id continuous_const ?_
  intro t ht
  rw [ht]
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub, xHalf_half, neg_zero, sub_zero]
  push_cast
  ring

lemma exp_liftLoop (t : ℝ) : Complex.exp (liftLoop t) = gammaX t - Real.pi / 2 := by
  unfold liftLoop gammaX
  split_ifs with hle
  · rw [Complex.exp_add, Complex.exp_add]
    have hpi_ne : (Real.pi / 2 : ℂ) ≠ 0 := by
      have : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
      exact_mod_cast this.ne'
    rw [Complex.exp_log hpi_ne, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    unfold xHalf
    ring
  · have hre := re_sub_gammaX_pos t
    have hne : (Real.pi / 2 : ℂ) - (-xHalf (1 - t)) ≠ 0 := by
      intro h
      rw [h] at hre
      simp at hre
    rw [Complex.exp_add, Complex.exp_log hne]
    have h3 : Complex.exp (3 * Complex.I * Real.pi) = -1 := by
      have : (3 : ℂ) * Complex.I * Real.pi = 2 * Real.pi * Complex.I + Real.pi * Complex.I :=
          by ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I]
      ring
    rw [h3]
    ring

lemma liftLoop_zero_ne_one : liftLoop 0 ≠ liftLoop 1 := by
  intro h
  have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
  simp only [liftLoop, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, h1, sub_self, xHalf_zero,
    neg_zero, sub_zero, Complex.ofReal_zero, mul_zero, add_zero] at h
  have h2 : (2 : ℂ) * Complex.I * Real.pi = 0 := by linear_combination -h
  have hne : (2 : ℂ) * Complex.I * Real.pi ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr
        Real.pi_pos.ne')
  exact hne h2

noncomputable def levelBase : {q : ℂ × ℂ // F q = 1} := ⟨(0, 0), by simp [F]⟩

noncomputable def gammaLevel : Path levelBase levelBase where
  toFun t := ⟨Gamma t.1, F_Gamma_eq_one t.2⟩
  continuous_toFun := (continuous_Gamma.comp continuous_subtype_val).subtype_mk _
  source' := Subtype.ext Gamma_zero
  target' := Subtype.ext Gamma_one

lemma gammaLevel_not_homotopic_refl : ¬ gammaLevel.Homotopic (Path.refl levelBase) := by
  rintro ⟨H⟩
  have hne_pi2 : ∀ p : {q : ℂ × ℂ // F q = 1}, p.1.1 - Real.pi / 2 ≠ 0 := by
    intro p hp
    have hF1 : F p.1 = 1 := p.2
    have hcos0 : Complex.cos p.1.1 = 0 := by
      rw [sub_eq_zero.mp hp]
      simp [Complex.cos_pi_div_two]
    simp [F, hcos0] at hF1
  let proj : {q : ℂ × ℂ // F q = 1} → {z : ℂ // z ≠ 0} :=
    fun p => ⟨p.1.1 - Real.pi / 2, hne_pi2 p⟩
  have hproj_cont : Continuous proj :=
    ((continuous_fst.comp continuous_subtype_val).sub continuous_const).subtype_mk hne_pi2
  let projC : C({q : ℂ × ℂ // F q = 1}, {z : ℂ // z ≠ 0}) := ⟨proj, hproj_cont⟩
  let expCov : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have hcov : IsCoveringMap expCov := Complex.isCoveringMap_exp

  have hδ : Path.Homotopic.Quotient.mk (gammaLevel.map hproj_cont) =
      Path.Homotopic.Quotient.refl (proj levelBase) := by
    rw [← Path.Homotopic.Quotient.mk_refl]
    have h := Path.Homotopic.map ⟨H⟩ projC
    have hrefl : (Path.refl levelBase).map projC.continuous = Path.refl (proj levelBase) := by
      ext
      rfl
    rw [hrefl] at h
    exact Quotient.sound h

  have hbase : expCov (liftLoop 0) = proj levelBase := by
    apply Subtype.ext
    change Complex.exp (liftLoop 0) = (0 : ℂ) - Real.pi / 2
    rw [exp_liftLoop]
    simp [gammaX, xHalf_zero]
  let fL : C(unitInterval, ℂ) :=
    ⟨fun t => liftLoop t.1, continuous_liftLoop.comp continuous_subtype_val⟩
  have hΓ : expCov ∘ fL = gammaLevel.map hproj_cont := by
    funext t
    apply Subtype.ext
    change Complex.exp (liftLoop t.1) = (Gamma t.1).1 - Real.pi / 2
    rw [exp_liftLoop]
    rfl
  have h1 : (hcov.monodromy (.mk (gammaLevel.map hproj_cont)) ⟨liftLoop 0, hbase⟩).1 =
      liftLoop 1 :=
    (congr_fun (congr_arg DFunLike.coe ((hcov.eq_liftPath_iff'
      (γ := (gammaLevel.map hproj_cont : C(unitInterval, _))) (e := liftLoop 0)
      (by simpa using hbase.symm)).mpr ⟨hΓ, rfl⟩)) 1).symm
  rw [hδ, hcov.monodromy_refl] at h1
  exact liftLoop_zero_ne_one h1

lemma not_all_leaves_simply_connected :
    ¬ ∀ L : Set (ℂ × ℂ), IsLeaf L → IsSimplyConnectedLeaf L := by
  intro hall
  let _ : TopologicalSpace (leaf (0, 0)) := TopologicalSpace.induced Subtype.val leafTopology
  have : SimplyConnectedSpace (leaf (0, 0)) := hall (leaf (0, 0)) ⟨(0, 0), rfl⟩
  have hΓ : @Continuous unitInterval (ℂ × ℂ) _ leafTopology (fun t => Gamma t.1) :=
    continuous_to_leafTopology_of_F_eq (continuous_Gamma.comp continuous_subtype_val)
      fun t => F_Gamma_eq_one t.2

  have hmem : ∀ t : unitInterval, Gamma t.1 ∈ leaf (0, 0) := by
    let _ : TopologicalSpace (ℂ × ℂ) := leafTopology
    have hconn : IsPreconnected (Set.range fun t : unitInterval => Gamma t.1) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image _ hΓ.continuousOn
    exact fun t => hconn.subset_connectedComponent ⟨0, by simp [Gamma_zero]⟩ ⟨t, rfl⟩
  let base : leaf (0, 0) := ⟨(0, 0), @mem_connectedComponent _ leafTopology _⟩
  let γ : Path base base :=
    { toFun := fun t => ⟨Gamma t.1, hmem t⟩
      continuous_toFun := continuous_induced_rng.mpr hΓ
      source' := Subtype.ext Gamma_zero
      target' := Subtype.ext Gamma_one }

  have hval : Continuous (fun p : leaf (0, 0) => (p.1 : ℂ × ℂ)) :=
    continuous_iff_le_induced.mpr (induced_mono leafTopology_le_eucl)
  let ρ : C(leaf (0, 0), {q : ℂ × ℂ // F q = 1}) :=
    ⟨fun p => ⟨p.1, (leaf_subset_level_set (0, 0) p.2).trans (by simp [F])⟩, hval.subtype_mk _⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic γ (Path.refl base)
  exact gammaLevel_not_homotopic_refl (Path.Homotopic.map ⟨H⟩ ρ)

lemma exists_ball_of_compact_Icc {D : Set ℂ} (hD : IsOpen D) (h0 : (0 : ℂ) ∈ D)
    {Y : Type*} [TopologicalSpace Y] {f : ℝ × ℂ → Y} (hf : ContinuousOn f (Set.Icc 0 1 ×ˢ D))
    {S : Set Y} (hS : IsOpen S) (hf0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, f (t, 0) ∈ S) :
    ∃ r > 0, Metric.ball (0 : ℂ) r ⊆ D ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.ball (0 : ℂ) r, f (t, z) ∈ S := by
  obtain ⟨u, hu, hu_eq⟩ := continuousOn_iff'.mp hf S hS
  have hsub : Set.Icc (0 : ℝ) 1 ×ˢ {(0 : ℂ)} ⊆ u ∩ Set.univ ×ˢ D := by
    rintro ⟨t, z⟩ ⟨ht, rfl⟩
    have h : (t, (0 : ℂ)) ∈ f ⁻¹' S ∩ Set.Icc 0 1 ×ˢ D := ⟨hf0 t ht, ht, h0⟩
    rw [hu_eq] at h
    exact ⟨h.1, trivial, h0⟩
  obtain ⟨v, w, -, hw, hv, hw0, hvw⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (hu.inter (isOpen_univ.prod hD)) hsub
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hw 0 (hw0 rfl)
  refine ⟨r, hr, fun z hz => (hvw (show ((0 : ℝ), z) ∈ v ×ˢ w from
    ⟨hv (Set.left_mem_Icc.mpr zero_le_one), hball hz⟩)).2.2, ?_⟩
  intro t ht z hz
  have h : (t, z) ∈ u ∩ Set.univ ×ˢ D := hvw ⟨hv ht, hball hz⟩
  have h' : (t, z) ∈ u ∩ Set.Icc 0 1 ×ˢ D := ⟨h.1, ht, h.2.2⟩
  rw [← hu_eq] at h'
  exact h'.1

lemma eventually_eq_id_of_comp_eq {φ h : ℂ → ℂ} {d : ℂ} (hφ : HasStrictDerivAt φ d 0)
    (hd : d ≠ 0) (hh : ContinuousAt h 0) (hh0 : h 0 = 0)
    (heq : ∀ᶠ z in nhds 0, φ (h z) = φ z) : h =ᶠ[nhds 0] id := by
  have hequiv := hφ.hasStrictFDerivAt_equiv hd
  set e := hequiv.toOpenPartialHomeomorph φ
  have hsrc : e.source ∈ nhds (0 : ℂ) :=
    e.open_source.mem_nhds hequiv.mem_toOpenPartialHomeomorph_source
  have hhsrc : h ⁻¹' e.source ∈ nhds (0 : ℂ) := hh.preimage_mem_nhds (by rwa [hh0])
  filter_upwards [heq, hsrc, hhsrc] with z hz hzs hhz
  exact e.injOn hhz hzs hz

lemma holonomy_germ_unique {p₀ : ℂ × ℂ} {γ : ℝ → ℂ × ℂ} {D : Set ℂ} {σ : ℂ → ℂ × ℂ}
    (hσ : IsHolomorphicTransversal p₀ D σ)
    {W : Set ℂ} {H : ℝ × ℂ → ℂ × ℂ} {h : ℂ → ℂ}
    (hlift : IsHolonomyLift γ D σ W H h) : h =ᶠ[nhds 0] id := by
  obtain ⟨hD, h0D, hσ_diff, hσ0, htrans⟩ := hσ
  obtain ⟨hW, h0W, _, _, hh_cont, hh0, _, _, hH0, hH1, hH_diff, hH_tan⟩ := hlift
  refine eventually_eq_id_of_comp_eq (F_hasStrictDerivAt_comp hD h0D hσ_diff)
    (mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) (by rw [hσ0]; exact htrans))
    hh_cont hh0 ?_
  filter_upwards [hW.mem_nhds h0W] with z hzW
  change F (σ (h z)) = F (σ z)
  rw [← hH1 z hzW, ← hH0 z hzW]
  exact (integral_curve_iff_F_const (hH_diff z hzW)).mp (hH_tan z hzW) 1
    (Set.right_mem_Icc.mpr zero_le_one)

lemma isHolonomyLift_of_F_eq {γ : ℝ → ℂ × ℂ} {D : Set ℂ} {σ : ℂ → ℂ × ℂ} {r : ℝ} (hr : 0 < r)
    (hW : Metric.ball (0 : ℂ) r ⊆ D) {H : ℝ × ℂ → ℂ × ℂ}
    (hcont : ContinuousOn H (Set.Icc 0 1 ×ˢ Metric.ball 0 r))
    (hcd : ∀ z ∈ Metric.ball (0 : ℂ) r, ContDiffOn ℝ 1 (fun t => H (t, z)) (Set.Icc 0 1))
    (hF : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ t ∈ Set.Icc (0 : ℝ) 1, F (H (t, z)) = F (σ z))
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, H (t, 0) = γ t)
    (h0 : ∀ z ∈ Metric.ball (0 : ℂ) r, H (0, z) = σ z)
    (h1 : ∀ z ∈ Metric.ball (0 : ℂ) r, H (1, z) = σ z) :
    IsHolonomyLift γ D σ (Metric.ball 0 r) H id :=
  ⟨Metric.isOpen_ball, Metric.mem_ball_self hr, hW, hcont, continuous_id.continuousAt, rfl,
    fun z hz => hW hz, hγ, h0, h1, hcd, fun z hz => (integral_curve_iff_F_const (hcd z hz)).mpr
      fun t ht => by rw [hF z hz t ht, hF z hz 0 (Set.left_mem_Icc.mpr zero_le_one)]⟩

lemma exists_lift_id_of_transport {p₀ : ℂ × ℂ} {γ : ℝ → ℂ × ℂ}
    (hγ : IsIntegralLoop p₀ γ) {D : Set ℂ} {σ : ℂ → ℂ × ℂ}
    (hσ : IsHolomorphicTransversal p₀ D σ)
    {O : Set ((ℂ × ℂ) × (ℂ × ℂ))} (hO : IsOpen O) {R : (ℂ × ℂ) × (ℂ × ℂ) → ℂ × ℂ}
    (hR : ContDiffOn ℂ 1 R O)
    (hγO : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t, p₀) ∈ O)
    (hRγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, R (γ t, p₀) = γ t)
    (hR₀ : ∀ p, (p₀, p) ∈ O → R (p₀, p) = p)
    (hRF : ∀ q p, (q, p) ∈ O → F q = F p₀ → F (R (q, p)) = F p) :
    ∃ (W : Set ℂ) (H : ℝ × ℂ → ℂ × ℂ), IsHolonomyLift γ D σ W H id := by
  obtain ⟨hγ_diff, hγ0, hγ1, hγ_tan⟩ := hγ
  obtain ⟨hD, h0D, hσ_diff, hσ0, _⟩ := hσ
  have hFγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, F (γ t) = F p₀ := fun t ht => by
    rw [← hγ0]
    exact (integral_curve_iff_F_const hγ_diff).mp hγ_tan t ht
  have hc : ∀ {E : Set ℂ}, E ⊆ D →
      ContinuousOn (fun x : ℝ × ℂ => (γ x.1, σ x.2)) (Set.Icc 0 1 ×ˢ E) := fun hE =>
    (hγ_diff.continuousOn.comp continuous_fst.continuousOn Set.mapsTo_fst_prod).prodMk
      (hσ_diff.continuousOn.comp continuous_snd.continuousOn (Set.mapsTo_snd_prod.mono_right hE))
  obtain ⟨r, hr, hW, hcO⟩ := exists_ball_of_compact_Icc hD h0D (hc subset_rfl) hO
    fun t ht => by simpa only [hσ0] using hγO t ht
  have hR' : ∀ x ∈ O, ContDiffAt ℝ 1 R x := fun x hx =>
    (hR.contDiffAt (hO.mem_nhds hx)).restrict_scalars ℝ
  have hmem : ∀ z ∈ Metric.ball (0 : ℂ) r, (p₀, σ z) ∈ O := fun z hz => by
    simpa only [hγ0] using hcO 0 (Set.left_mem_Icc.mpr zero_le_one) z hz
  refine ⟨Metric.ball 0 r, fun x => R (γ x.1, σ x.2), isHolonomyLift_of_F_eq hr hW
    (hR.continuousOn.comp (hc hW) fun x hx => hcO x.1 hx.1 x.2 hx.2) ?_
    (fun z hz t ht => hRF _ _ (hcO t ht z hz) (hFγ t ht)) ?_ ?_ ?_⟩
  · exact fun z hz t ht => (hR' _ (hcO t ht z hz)).comp_contDiffWithinAt (g := R)
      (f := fun s => (γ s, σ z)) t ((hγ_diff.prodMk (contDiffOn_const (c := σ z))) t ht)
  · intro t ht
    simpa only [hσ0] using hRγ t ht
  · intro z hz
    simpa only [hγ0] using hR₀ _ (hmem z hz)
  · intro z hz
    simpa only [hγ1] using hR₀ _ (hmem z hz)

lemma exists_lift_id {p₀ : ℂ × ℂ} {γ : ℝ → ℂ × ℂ}
    (hγ : IsIntegralLoop p₀ γ) {D : Set ℂ} {σ : ℂ → ℂ × ℂ}
    (hσ : IsHolomorphicTransversal p₀ D σ) :
    ∃ (W : Set ℂ) (H : ℝ × ℂ → ℂ × ℂ), IsHolonomyLift γ D σ W H id := by
  have hFγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, F (γ t) = F p₀ := fun t ht => by
    rw [← hγ.2.1]
    exact (integral_curve_iff_F_const hγ.1).mp hγ.2.2.2 t ht

  let w : ℂ × ℂ → ℂ := fun q => q.2 + Complex.I * q.1
  let v : ℂ × ℂ → ℂ := fun q => q.2 - Complex.I * q.1
  have hwv : ∀ q : ℂ × ℂ, ((w q - v q) / (2 * Complex.I), (w q + v q) / 2) = q := fun q => by
    have h := wv_coords (w q) (v q)
    rw [show (w q + v q) / 2 = q.2 by ring] at h ⊢
    refine Prod.ext ?_ rfl
    exact mul_left_cancel₀ Complex.I_ne_zero (add_left_cancel (h.1.trans (by ring)))
  have hw_R : ∀ a b : ℂ, (a + b) / 2 + Complex.I * ((a - b) / (2 * Complex.I)) = a :=
    fun a b => (wv_coords a b).1
  have hv_R : ∀ a b : ℂ, (a + b) / 2 - Complex.I * ((a - b) / (2 * Complex.I)) = b :=
    fun a b => (wv_coords a b).2

  let W' : (ℂ × ℂ) × (ℂ × ℂ) → ℂ := fun x => w x.1 + w x.2 - w p₀
  let V : (ℂ × ℂ) × (ℂ × ℂ) → ℂ := fun x => v x.1 + v x.2 - v p₀
  let ρ : (ℂ × ℂ) × (ℂ × ℂ) → ℂ := fun x =>
    (2 * F x.2 - Complex.exp (W' x)) * Complex.exp (-V x)
  let R : (ℂ × ℂ) × (ℂ × ℂ) → ℂ × ℂ := fun x =>
    ((W' x - (V x + Complex.log (ρ x))) / (2 * Complex.I), (W' x + (V x + Complex.log (ρ x))) / 2)
  have hρ1 : ∀ x, 2 * F x.2 = Complex.exp (W' x) + Complex.exp (V x) → ρ x = 1 := fun x h => by
    change (2 * F x.2 - Complex.exp (W' x)) * Complex.exp (-V x) = 1
    rw [h, add_sub_cancel_left, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hR1 : ∀ x, 2 * F x.2 = Complex.exp (W' x) + Complex.exp (V x) →
      R x = ((W' x - V x) / (2 * Complex.I), (W' x + V x) / 2) := fun x h => by
    change ((W' x - (V x + Complex.log (ρ x))) / (2 * Complex.I),
      (W' x + (V x + Complex.log (ρ x))) / 2) = _
    rw [hρ1 x h, Complex.log_one, add_zero]

  have hFd : ContDiff ℂ 1 F :=
    (Complex.contDiff_exp.comp contDiff_snd).mul (Complex.contDiff_cos.comp contDiff_fst)
  have hw : ContDiff ℂ 1 w := contDiff_snd.add (contDiff_const.mul contDiff_fst)
  have hv : ContDiff ℂ 1 v := contDiff_snd.sub (contDiff_const.mul contDiff_fst)
  have hW' : ContDiff ℂ 1 W' :=
    ((hw.comp contDiff_fst).add (hw.comp contDiff_snd)).sub contDiff_const
  have hV : ContDiff ℂ 1 V :=
    ((hv.comp contDiff_fst).add (hv.comp contDiff_snd)).sub contDiff_const
  have hρ : ContDiff ℂ 1 ρ := ((contDiff_const.mul (hFd.comp contDiff_snd)).sub
    (Complex.contDiff_exp.comp hW')).mul (Complex.contDiff_exp.comp hV.neg)
  let O := ρ ⁻¹' Complex.slitPlane
  have hO : IsOpen O := Complex.isOpen_slitPlane.preimage hρ.continuous

  have hγF : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * F (γ t, p₀).2 = Complex.exp (W' (γ t, p₀)) + Complex.exp (V (γ t, p₀)) := by
    intro t ht
    change 2 * F p₀ = Complex.exp (w (γ t) + w p₀ - w p₀) + Complex.exp (v (γ t) + v p₀ - v p₀)
    rw [add_sub_cancel_right, add_sub_cancel_right, ← hFγ t ht]
    exact two_mul_F_eq (γ t)
  refine exists_lift_id_of_transport hγ hσ hO (R := R) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hl : ContDiffAt ℂ 1 (fun x => V x + Complex.log (ρ x)) x :=
      hV.contDiffAt.add ((Complex.contDiffAt_log hx).comp x hρ.contDiffAt)
    exact (((hW'.contDiffAt.sub hl).div_const _).prodMk
      ((hW'.contDiffAt.add hl).div_const _)).contDiffWithinAt
  · intro t ht
    change ρ (γ t, p₀) ∈ Complex.slitPlane
    rw [hρ1 _ (hγF t ht)]
    exact Complex.one_mem_slitPlane
  · intro t ht
    rw [hR1 _ (hγF t ht)]
    change ((w (γ t) + w p₀ - w p₀ - (v (γ t) + v p₀ - v p₀)) / (2 * Complex.I),
      (w (γ t) + w p₀ - w p₀ + (v (γ t) + v p₀ - v p₀)) / 2) = γ t
    rw [add_sub_cancel_right, add_sub_cancel_right]
    exact hwv (γ t)
  · intro p _
    have h : 2 * F (p₀, p).2 = Complex.exp (W' (p₀, p)) + Complex.exp (V (p₀, p)) := by
      change 2 * F p = Complex.exp (w p₀ + w p - w p₀) + Complex.exp (v p₀ + v p - v p₀)
      rw [add_sub_cancel_left, add_sub_cancel_left]
      exact two_mul_F_eq p
    rw [hR1 _ h]
    change ((w p₀ + w p - w p₀ - (v p₀ + v p - v p₀)) / (2 * Complex.I),
      (w p₀ + w p - w p₀ + (v p₀ + v p - v p₀)) / 2) = p
    rw [add_sub_cancel_left, add_sub_cancel_left]
    exact hwv p
  · intro q p hx _
    have hne : ρ (q, p) ≠ 0 := Complex.slitPlane_ne_zero hx
    apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
    rw [two_mul_F_eq, two_mul_F_eq p]
    change Complex.exp (((W' (q, p) + (V (q, p) + Complex.log (ρ (q, p)))) / 2 + Complex.I *
        ((W' (q, p) - (V (q, p) + Complex.log (ρ (q, p)))) / (2 * Complex.I)))) +
      Complex.exp ((W' (q, p) + (V (q, p) + Complex.log (ρ (q, p)))) / 2 - Complex.I *
        ((W' (q, p) - (V (q, p) + Complex.log (ρ (q, p)))) / (2 * Complex.I))) = _
    rw [hw_R, hv_R, Complex.exp_add, Complex.exp_log hne]
    change _ + Complex.exp (V (q, p)) * ((2 * F p - Complex.exp (W' (q, p))) *
      Complex.exp (-V (q, p))) = _
    have e : Complex.exp (V (q, p)) * Complex.exp (-V (q, p)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [← two_mul_F_eq p]
    linear_combination (2 * F p - Complex.exp (W' (q, p))) * e

lemma all_leaves_trivial_holonomy (p₀ : ℂ × ℂ) : HasTrivialHolonomyAt p₀ := by
  intro γ hγ D σ hσ
  refine ⟨?_, fun W H h hlift => holonomy_germ_unique hσ hlift⟩
  exact exists_lift_id hγ hσ

theorem exists_leaf_not_simplyConnected_and_trivial_holonomy :
    (∃ L : Set (ℂ × ℂ), IsLeaf L ∧ ¬ IsSimplyConnectedLeaf L) ∧
      ∀ L : Set (ℂ × ℂ), IsLeaf L → ¬ HasNonTrivialHolonomy L := by
  refine ⟨?_, fun L _ ⟨p₀, _, hnt⟩ => hnt (all_leaves_trivial_holonomy p₀)⟩
  by_contra h
  exact not_all_leaves_simply_connected fun L hL =>
    Classical.byContradiction fun hn => h ⟨L, hL, hn⟩

end OMA.P_mo_302853

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302853.main) := fun h =>
  let ⟨L, hL, hn⟩ := h OMA.P_mo_302853.not_all_leaves_simply_connected
  OMA.P_mo_302853.exists_leaf_not_simplyConnected_and_trivial_holonomy.2 L hL hn

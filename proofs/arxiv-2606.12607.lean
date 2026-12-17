import OMAStatements.S_arxiv_2606_12607

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace OMA.S_arxiv_2606_12607

lemma ae_norm_le' {β : Type*} [MeasurableSpace β] {ν : Measure β} (f : Linfty ν) :
    ∀ᵐ z ∂ν, ‖f z‖ ≤ ‖f‖ := by
  filter_upwards [ae_le_eLpNormEssSup (μ := ν) (f := f)] with z hz
  rw [← eLpNorm_exponent_top, ← Lp.enorm_def] at hz
  simpa using ENNReal.toReal_mono (by simp) hz

lemma norm_le_of_ae' {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    (f : Linfty ν) {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ z ∂ν, ‖f z‖ ≤ C) : ‖f‖ ≤ C := by
  have := Lp.norm_le_of_ae_bound hC h
  simpa using this

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

lemma rowIntegral_ae (f : Linfty (μ.prod μ)) : rowIntegral f =ᵐ[μ] row f := by
  unfold rowIntegral
  exact MemLp.coeFn_toLp _

lemma row_integrable (f : Linfty (μ.prod μ)) :
    ∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) μ := by
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_norm_le' f)] with x hx
  refine Integrable.of_bound (C := ‖f‖) ?_ hx
  exact ((Lp.stronglyMeasurable f).comp_measurable measurable_prodMk_left).aestronglyMeasurable

lemma rowIntegral_sub_norm (f g : Linfty (μ.prod μ)) :
    ‖rowIntegral f - rowIntegral g‖ ≤ ‖f - g‖ := by
  apply norm_le_of_ae' _ (norm_nonneg _)
  have h1 := Measure.ae_ae_of_ae_prod (ae_norm_le' (f - g))
  have h2 := Measure.ae_ae_of_ae_prod (Lp.coeFn_sub f g)
  filter_upwards [Lp.coeFn_sub (rowIntegral f) (rowIntegral g), rowIntegral_ae f,
    rowIntegral_ae g, h1, h2, row_integrable f, row_integrable g] with x hx hf hg h1 h2 hif hig
  rw [hx, Pi.sub_apply, hf, hg, row, row, ← integral_sub hif hig]
  have : ∀ᵐ y ∂μ, ‖f (x, y) - g (x, y)‖ ≤ ‖f - g‖ := by
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy2] at hy1; simpa using hy1
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const this

lemma rowIntegral_norm (f : Linfty (μ.prod μ)) : ‖rowIntegral f‖ ≤ ‖f‖ := by
  apply norm_le_of_ae' _ (norm_nonneg _)
  have h1 := Measure.ae_ae_of_ae_prod (ae_norm_le' f)
  filter_upwards [rowIntegral_ae f, h1] with x hf h1
  rw [hf, row]
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const h1

lemma interaction_ae (P : Coupling) (θ : Linfty μ) (a : Linfty (μ.prod μ)) :
    interaction P θ a =ᵐ[μ.prod μ] fun z => a z * P.phase (θ z.2 - θ z.1) := by
  unfold interaction
  exact MemLp.coeFn_toLp _

lemma targetWeights_ae (P : Coupling) (θ : Linfty μ) :
    targetWeights P θ =ᵐ[μ.prod μ] fun z => P.target (θ z.1, θ z.2) := by
  unfold targetWeights fastField
  exact MemLp.coeFn_toLp _

omit [IsProbabilityMeasure μ] in
lemma ae_fst' {q : α → Prop} (h : ∀ᵐ x ∂μ, q x) :
    ∀ᵐ z ∂(μ.prod μ), q z.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

omit [IsProbabilityMeasure μ] in
lemma ae_snd' {q : α → Prop} (h : ∀ᵐ x ∂μ, q x) :
    ∀ᵐ z ∂(μ.prod μ), q z.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

omit [IsProbabilityMeasure μ] in
lemma ae_diff (θ θ' : Linfty μ) : ∀ᵐ x ∂μ, |θ x - θ' x| ≤ ‖θ - θ'‖ := by
  filter_upwards [ae_norm_le' (θ - θ'), Lp.coeFn_sub θ θ'] with x h1 h2
  rw [h2] at h1; simpa using h1

lemma interaction_norm (P : Coupling) (θ : Linfty μ) (a : Linfty (μ.prod μ)) :
    ‖interaction P θ a‖ ≤ ‖a‖ * P.phaseBound := by
  apply norm_le_of_ae' _ (by positivity)
  filter_upwards [interaction_ae P θ a, ae_norm_le' a] with z h1 h2
  rw [h1, norm_mul]
  exact mul_le_mul h2 (P.phase_bounded _) (norm_nonneg _) (norm_nonneg _)

lemma interaction_sub (P : Coupling) (θ θ' : Linfty μ) (a a' : Linfty (μ.prod μ)) :
    ‖interaction P θ a - interaction P θ' a'‖ ≤
      ‖a - a'‖ * P.phaseBound + ‖a‖ * (P.phaseLip * (2 * ‖θ - θ'‖)) := by
  apply norm_le_of_ae' _ (by positivity)
  filter_upwards [Lp.coeFn_sub (interaction P θ a) (interaction P θ' a'),
    interaction_ae P θ a, interaction_ae P θ' a', ae_norm_le' a,
    ae_norm_le' (a - a'), Lp.coeFn_sub a a',
    ae_fst' (ae_diff θ θ'), ae_snd' (ae_diff θ θ')]
    with z hs h1 h2 ha hda hsa f1 f2
  rw [hs, Pi.sub_apply, h1, h2]
  rw [hsa, Pi.sub_apply] at hda
  have hL := P.phase_lipschitz.dist_le_mul (θ z.2 - θ z.1) (θ' z.2 - θ' z.1)
  have hB := P.phase_bounded (θ' z.2 - θ' z.1)
  have e : a z * P.phase (θ z.2 - θ z.1) - a' z * P.phase (θ' z.2 - θ' z.1)
      = (a z - a' z) * P.phase (θ' z.2 - θ' z.1)
        + a z * (P.phase (θ z.2 - θ z.1) - P.phase (θ' z.2 - θ' z.1)) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]; exact mul_le_mul hda hB (norm_nonneg _) (norm_nonneg _)
  · rw [norm_mul]
    refine mul_le_mul ha ?_ (norm_nonneg _) (norm_nonneg _)
    rw [← dist_eq_norm]
    refine hL.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Real.dist_eq]
    rw [abs_le] at f1 f2 ⊢
    constructor <;> linarith [f1.1, f1.2, f2.1, f2.2]

lemma targetWeights_sub (P : Coupling) (θ θ' : Linfty μ) :
    ‖targetWeights P θ - targetWeights P θ'‖ ≤ P.targetLip * ‖θ - θ'‖ := by
  apply norm_le_of_ae' _ (by positivity)
  filter_upwards [Lp.coeFn_sub (targetWeights P θ) (targetWeights P θ'),
    targetWeights_ae P θ, targetWeights_ae P θ', ae_fst' (ae_diff θ θ'),
    ae_snd' (ae_diff θ θ')] with z hs h1 h2 f1 f2
  rw [hs, Pi.sub_apply, h1, h2, ← dist_eq_norm]
  refine (P.target_lipschitz.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le f1 f2

lemma targetWeights_norm (P : Coupling) (θ : Linfty μ) :
    ‖targetWeights P θ‖ ≤ P.targetBound := by
  apply norm_le_of_ae' _ (by positivity)
  filter_upwards [targetWeights_ae P θ] with z h1
  rw [h1]; exact P.target_bounded _

lemma velocity_sub (P : Coupling) (ω ω' θ θ' : Linfty μ) (a a' : Linfty (μ.prod μ)) :
    ‖velocity P ω θ a - velocity P ω' θ' a'‖ ≤
      ‖ω - ω'‖ + (‖a - a'‖ * P.phaseBound + ‖a‖ * (P.phaseLip * (2 * ‖θ - θ'‖))) := by
  unfold velocity
  have e : ω + rowIntegral (interaction P θ a) - (ω' + rowIntegral (interaction P θ' a'))
    = (ω - ω') + (rowIntegral (interaction P θ a) - rowIntegral (interaction P θ' a')) := by abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    ((rowIntegral_sub_norm _ _).trans (interaction_sub P θ θ' a a')))

lemma velocity_norm (P : Coupling) (ω θ : Linfty μ) (a : Linfty (μ.prod μ)) :
    ‖velocity P ω θ a‖ ≤ ‖ω‖ + ‖a‖ * P.phaseBound := by
  unfold velocity
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    ((rowIntegral_norm _).trans (interaction_norm P θ a)))

lemma tw_continuous (P : Coupling) {θ : ℝ → Linfty μ} (hθ : Continuous θ) :
    Continuous fun s => targetWeights P (θ s) := by
  have : LipschitzWith P.targetLip (targetWeights (μ := μ) P) :=
    LipschitzWith.of_dist_le_mul fun u v => by
      rw [dist_eq_norm, dist_eq_norm]; exact targetWeights_sub P u v
  exact this.continuous.comp hθ

lemma vel_continuous (P : Coupling) (ω : Linfty μ) {θ : ℝ → Linfty μ}
    {a : ℝ → Linfty (μ.prod μ)} (hθ : Continuous θ) (ha : Continuous a) :
    Continuous fun s => velocity P ω (θ s) (a s) := by
  rw [continuous_iff_continuousAt]
  intro s0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let g : ℝ → ℝ := fun s => ‖ω - ω‖ + (‖a s - a s0‖ * P.phaseBound +
    ‖a s‖ * (P.phaseLip * (2 * ‖θ s - θ s0‖)))
  have hg : Continuous g := by fun_prop
  have hg0 : g s0 = 0 := by simp [g]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => velocity_sub P ω ω _ _ _ _) ?_
  rw [← hg0]; exact hg.tendsto s0

lemma kernel_integrable {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    IntegrableOn (fun r => ε⁻¹ * Real.exp (ε⁻¹ * (r - t))) (Iic t) := by
  have e : (fun r => ε⁻¹ * Real.exp (ε⁻¹ * (r - t))) =
      fun r => (ε⁻¹ * Real.exp (-(ε⁻¹ * t))) * Real.exp (ε⁻¹ * r) := by
    funext r; rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [e]
  exact (integrableOn_exp_mul_Iic (inv_pos.mpr hε) t).const_mul _

lemma kernel_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε lam W : ℝ} (hε : 0 < ε) (_hl : 0 ≤ lam) (hlε : ε * lam ≤ 1 / 2) (hW : 0 ≤ W)
    (t : ℝ) (g : ℝ → E) (hg : ∀ s ≤ t, ‖g s‖ ≤ W * Real.exp (-lam * s)) :
    ‖∫ s in Iic t, (ε⁻¹ * Real.exp (ε⁻¹ * (s - t))) • g s‖ ≤ 2 * W * Real.exp (-lam * t) := by
  set r := ε⁻¹ with hr
  have hrε : r * ε = 1 := by rw [hr]; field_simp
  have hr0 : 0 < r := inv_pos.mpr hε
  have h2 : 2 * lam ≤ r := by nlinarith
  have hc : 0 < r - lam := by linarith
  have e : (fun s => r * Real.exp (r * (s - t)) * (W * Real.exp (-lam * s))) =
      fun s => (r * W * Real.exp (-(r * t))) * Real.exp ((r - lam) * s) := by
    funext s
    have : Real.exp (r * (s - t)) * Real.exp (-lam * s)
        = Real.exp (-(r * t)) * Real.exp ((r - lam) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    linear_combination (r * W) * this
  have hint : IntegrableOn (fun s => r * Real.exp (r * (s - t)) * (W * Real.exp (-lam * s)))
      (Iic t) := by
    rw [e]; exact (integrableOn_exp_mul_Iic hc t).const_mul _
  refine (norm_integral_le_of_norm_le hint ?_).trans ?_
  · refine ae_restrict_of_forall_mem measurableSet_Iic fun s hs => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg s hs) (by positivity)
  · rw [e, integral_const_mul, integral_exp_mul_Iic hc]
    have : Real.exp (-(r * t)) * Real.exp ((r - lam) * t) = Real.exp (-lam * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [mul_div_assoc', div_le_iff₀ hc]
    have hE := Real.exp_pos (-lam * t)
    calc r * W * Real.exp (-(r * t)) * Real.exp ((r - lam) * t)
        = r * (W * Real.exp (-lam * t)) := by rw [← this]; ring
      _ ≤ 2 * (r - lam) * (W * Real.exp (-lam * t)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

lemma interval_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam W d t : ℝ} (_hl : 0 < lam) (hW : 0 ≤ W) (ht : t ≤ 0) (f : ℝ → E)
    (hf : ∀ s ∈ Icc t 0, ‖f s‖ ≤ d + lam / 2 * W * Real.exp (-lam * s)) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ d * (-t) + W / 2 * Real.exp (-lam * t) := by
  rw [intervalIntegral.integral_symm, norm_neg]
  have hcont : Continuous fun s : ℝ => d + lam / 2 * W * Real.exp (-lam * s) := by fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le ht ?_
    (hcont.intervalIntegrable _ _)).trans ?_
  · exact Eventually.of_forall fun s hs => hf s ⟨hs.1.le, hs.2⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => d * s - W / 2 * Real.exp (-lam * s))]
    · have := Real.exp_pos (-lam * t)
      simp only [mul_zero, Real.exp_zero, mul_one]
      linarith
    · intro s _
      have h1 := ((hasDerivAt_id s).const_mul (-lam)).exp.const_mul (W / 2)
      have h2 := ((hasDerivAt_id s).const_mul d).sub h1
      convert h2 using 1
      · funext x; simp
      · simp; ring
    · exact hcont.intervalIntegrable _ _

lemma theta_growth {P : Coupling} {ε : ℝ} {ω x : Linfty μ} {θ : ℝ → Linfty μ}
    {a : ℝ → Linfty (μ.prod μ)} (h : IsReducedPath P ε ω x θ a) (t : ℝ) (ht : t ≤ 0) :
    ‖θ t‖ ≤ ‖x‖ + (‖ω‖ + P.targetBound * P.phaseBound) * (-t) := by
  rw [h.2.2.2.2 t ht]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  have := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖ω‖ + P.targetBound * P.phaseBound) (a := 0) (b := t)
    (f := fun s => velocity P ω (θ s) (a s)) (fun s hs => by
      rw [Set.uIoc_of_ge ht] at hs
      refine (velocity_norm P ω _ _).trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_right (h.2.2.1 s hs.2) (by positivity))
  rw [sub_zero, abs_of_nonpos ht] at this
  exact this

lemma a_sub_eq {P : Coupling} {ε : ℝ} (hε : 0 < ε) {ω x ω' x' : Linfty μ} {θ θ' : ℝ → Linfty μ}
    {a a' : ℝ → Linfty (μ.prod μ)} (h : IsReducedPath P ε ω x θ a)
    (h' : IsReducedPath P ε ω' x' θ' a') (t : ℝ) (ht : t ≤ 0) :
    a' t - a t = ∫ s in Iic t, (ε⁻¹ * Real.exp (ε⁻¹ * (s - t))) •
      (targetWeights P (θ' s) - targetWeights P (θ s)) := by
  have hI : ∀ {θ : ℝ → Linfty μ}, Continuous θ → Integrable (fun s =>
      (ε⁻¹ * Real.exp (ε⁻¹ * (s - t))) • targetWeights P (θ s)) (volume.restrict (Iic t)) := by
    intro θ hθ
    refine Integrable.mono' ((kernel_integrable hε t).mul_const (P.targetBound : ℝ)) ?_ ?_
    · exact (Continuous.smul (by fun_prop : Continuous fun s : ℝ =>
        ε⁻¹ * Real.exp (ε⁻¹ * (s - t))) (tw_continuous P hθ)).aestronglyMeasurable
    · refine Eventually.of_forall fun s => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (targetWeights_norm P _) (by positivity)
  rw [h.2.2.2.1 t ht, h'.2.2.2.1 t ht, ← integral_sub (hI h'.1) (hI h.1)]
  simp_rw [smul_sub]

lemma theta_sub_eq {P : Coupling} {ε : ℝ} {ω x ω' x' : Linfty μ} {θ θ' : ℝ → Linfty μ}
    {a a' : ℝ → Linfty (μ.prod μ)} (h : IsReducedPath P ε ω x θ a)
    (h' : IsReducedPath P ε ω' x' θ' a') (t : ℝ) (ht : t ≤ 0) :
    θ' t - θ t = (x' - x) + ∫ s in (0 : ℝ)..t,
      (velocity P ω' (θ' s) (a' s) - velocity P ω (θ s) (a s)) := by
  rw [intervalIntegral.integral_sub ((vel_continuous P ω' h'.1 h'.2.1).intervalIntegrable _ _)
    ((vel_continuous P ω h.1 h.2.1).intervalIntegrable _ _), h.2.2.2.2 t ht, h'.2.2.2.2 t ht]
  abel

lemma stability {P : Coupling} {ε lam : ℝ} (hε : 0 < ε) (hl1 : 1 ≤ lam) (hlε : ε * lam ≤ 1 / 2)
    (hA : 2 * (2 * (P.phaseBound : ℝ) * P.targetLip + 2 * P.targetBound * P.phaseLip) ≤ lam)
    {ω x ω' x' : Linfty μ} {θ θ' : ℝ → Linfty μ}
    {a a' : ℝ → Linfty (μ.prod μ)} (h : IsReducedPath P ε ω x θ a)
    (h' : IsReducedPath P ε ω' x' θ' a') :
    ‖a' 0 - a 0‖ ≤ 4 * P.targetLip * (‖x' - x‖ + ‖ω' - ω‖) := by
  set δ := ‖x' - x‖ + ‖ω' - ω‖ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hexp : ∀ t ≤ (0 : ℝ), 1 + -t ≤ Real.exp (-lam * t) := by
    intro t ht
    have := Real.add_one_le_exp (-lam * t)
    nlinarith
  have step : ∀ W : ℝ, 0 ≤ W → (∀ s ≤ 0, ‖θ' s - θ s‖ ≤ W * Real.exp (-lam * s)) →
      (∀ s ≤ 0, ‖a' s - a s‖ ≤ 2 * (P.targetLip * W) * Real.exp (-lam * s)) ∧
      ∀ t ≤ 0, ‖θ' t - θ t‖ ≤ (δ + W / 2) * Real.exp (-lam * t) := by
    intro W hW hD
    have hE : ∀ s ≤ 0, ‖a' s - a s‖ ≤ 2 * (P.targetLip * W) * Real.exp (-lam * s) := by
      intro s hs
      rw [a_sub_eq hε h h' s hs]
      refine kernel_bound hε (by linarith) hlε (by positivity) s _ (fun r hr => ?_)
      refine (targetWeights_sub P _ _).trans ?_
      have := hD r (hr.trans hs)
      calc (P.targetLip : ℝ) * ‖θ' r - θ r‖ ≤ P.targetLip * (W * Real.exp (-lam * r)) :=
            mul_le_mul_of_nonneg_left this (NNReal.coe_nonneg _)
        _ = _ := by ring
    refine ⟨hE, fun t ht => ?_⟩
    rw [theta_sub_eq h h' t ht]
    refine (norm_add_le _ _).trans ?_
    have hI := interval_bound (lam := lam) (W := W) (d := ‖ω' - ω‖) (by linarith) hW ht
      (fun s => velocity P ω' (θ' s) (a' s) - velocity P ω (θ s) (a s)) (fun s hs => by
        refine (velocity_sub P _ _ _ _ _ _).trans ?_
        have hs0 : s ≤ 0 := hs.2
        set e := Real.exp (-lam * s)
        have he : 0 < e := Real.exp_pos _
        have e1 : ‖a' s - a s‖ * P.phaseBound ≤ 2 * (P.targetLip * W) * e * P.phaseBound :=
          mul_le_mul_of_nonneg_right (hE s hs0) (NNReal.coe_nonneg _)
        have e2 : ‖a' s‖ * (P.phaseLip * (2 * ‖θ' s - θ s‖)) ≤
            P.targetBound * (P.phaseLip * (2 * (W * e))) :=
          mul_le_mul (h'.2.2.1 s hs0) (mul_le_mul_of_nonneg_left (by linarith [hD s hs0])
            (NNReal.coe_nonneg _)) (by positivity) (NNReal.coe_nonneg _)
        have e3 : (2 * (P.phaseBound : ℝ) * P.targetLip + 2 * P.targetBound * P.phaseLip) * (W * e)
            ≤ lam / 2 * (W * e) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have e4 : 2 * (P.targetLip * W) * e * P.phaseBound +
            P.targetBound * (P.phaseLip * (2 * (W * e))) =
            (2 * (P.phaseBound : ℝ) * P.targetLip + 2 * P.targetBound * P.phaseLip) * (W * e) := by
          ring
        have e5 : lam / 2 * (W * e) = lam / 2 * W * e := by ring
        linarith)
    have he := hexp t ht
    have f1 : ‖ω' - ω‖ * (-t) ≤ δ * (-t) :=
      mul_le_mul_of_nonneg_right (by rw [hδ]; linarith [norm_nonneg (x' - x)]) (by linarith)
    have f2 : δ * (1 + -t) ≤ δ * Real.exp (-lam * t) := mul_le_mul_of_nonneg_left he hδ0
    have f3 : ‖x' - x‖ ≤ δ := by rw [hδ]; linarith [norm_nonneg (ω' - ω)]
    nlinarith
  -- a priori bound
  set R := ‖x'‖ + ‖x‖ + (‖ω'‖ + P.targetBound * P.phaseBound) +
    (‖ω‖ + P.targetBound * P.phaseBound) with hR
  have hR0 : 0 ≤ R := by positivity
  have h0 : ∀ s ≤ 0, ‖θ' s - θ s‖ ≤ R * Real.exp (-lam * s) := by
    intro s hs
    have g1 := theta_growth h' s hs
    have g2 := theta_growth h s hs
    have g3 := norm_sub_le (θ' s) (θ s)
    have he := hexp s hs
    have : R * (1 + -s) ≤ R * Real.exp (-lam * s) := mul_le_mul_of_nonneg_left he hR0
    have k1 : 0 ≤ (‖ω'‖ + P.targetBound * P.phaseBound) := by positivity
    have k2 : 0 ≤ (‖ω‖ + P.targetBound * P.phaseBound) := by positivity
    nlinarith [norm_nonneg x, norm_nonneg x']
  have hind : ∀ m : ℕ, ∀ s ≤ 0, ‖θ' s - θ s‖ ≤
      (2 * δ + R * (1 / 2) ^ m) * Real.exp (-lam * s) := by
    intro m
    induction m with
    | zero =>
      intro s hs
      refine (h0 s hs).trans (mul_le_mul_of_nonneg_right (by simp; linarith) (by positivity))
    | succ m ih =>
      intro s hs
      refine ((step _ (by positivity) ih).2 s hs).trans (le_of_eq ?_)
      ring
  have hfin : ∀ m : ℕ, ‖a' 0 - a 0‖ ≤ 2 * (P.targetLip * (2 * δ + R * (1 / 2) ^ m)) *
      Real.exp (-lam * 0) := fun m => (step _ (by positivity) (hind m)).1 0 le_rfl
  have ht : Tendsto (fun m : ℕ => 2 * (P.targetLip * (2 * δ + R * (1 / 2 : ℝ) ^ m)) *
      Real.exp (-lam * 0)) atTop
      (𝓝 (2 * (P.targetLip * (2 * δ + R * 0)) * Real.exp (-lam * 0))) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul R).const_add
      (2 * δ)).const_mul _ |>.const_mul 2).mul_const _
  have := ge_of_tendsto' ht hfin
  simp only [mul_zero, add_zero, Real.exp_zero, mul_one] at this
  linarith

end OMA.S_arxiv_2606_12607

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_12607.main := by
  open OMA.S_arxiv_2606_12607 in
  intro P _ ω x ωN xN _ _ hω hx
  set lam : ℝ := max 1 (2 * (2 * (P.phaseBound : ℝ) * P.targetLip +
    2 * P.targetBound * P.phaseLip)) with hlam
  have hl1 : 1 ≤ lam := le_max_left _ _
  have hA : 2 * (2 * (P.phaseBound : ℝ) * P.targetLip + 2 * P.targetBound * P.phaseLip) ≤ lam :=
    le_max_right _ _
  have hl0 : 0 < lam := by linarith
  refine ⟨1 / (2 * lam), by positivity, fun k _ => ⟨1, one_pos,
    fun ε hε θ a θN aN h hN => ?_⟩⟩
  refine ⟨velocity P ω x (a 0), ?_, by
    simp only [sub_self, norm_zero, one_mul]; exact pow_nonneg hε.1.le _⟩
  have hε0 : 0 < ε := hε.1
  have hlε : ε * lam ≤ 1 / 2 := by
    have := hε.2
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hs : ∀ n, ‖aN n 0 - a 0‖ ≤ 4 * P.targetLip * (‖xN n - x‖ + ‖ωN n - ω‖) :=
    fun n => stability hε0 hl1 hlε hA h (hN n).1
  rw [tendsto_iff_norm_sub_tendsto_zero] at hω hx ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    (velocity_sub P (ωN n) ω (xN n) x (aN n 0) (a 0)).trans
      (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right (hs n) (NNReal.coe_nonneg _))
        (mul_le_mul_of_nonneg_right ((hN n).1.2.2.1 0 le_rfl) (by positivity))))) ?_
  have := (hω.add ((((hx.add hω).const_mul (4 * (P.targetLip : ℝ))).mul_const
    (P.phaseBound : ℝ)).add ((hx.const_mul 2 |>.const_mul (P.phaseLip : ℝ)).const_mul
    (P.targetBound : ℝ))))
  simpa using this

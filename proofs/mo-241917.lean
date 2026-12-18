import OMAStatements.S_mo_241917

open OMA.S_mo_241917

namespace OMA.P_mo_241917

/-- A function `h : ℝ → ℝ → ℝ` is jointly continuous and continuously differentiable
in its second argument. -/
def IsC1InSecond (h : ℝ → ℝ → ℝ) : Prop :=
  Continuous (Function.uncurry h) ∧
  ∃ dh : ℝ → ℝ → ℝ, Continuous (Function.uncurry dh) ∧
    ∀ σ c : ℝ, HasDerivAt (fun c' => h σ c') (dh σ c) c

lemma isC1InSecond_const (k : ℝ) : IsC1InSecond (fun _ _ => k) :=
  ⟨continuous_const, fun _ _ => 0, continuous_const, fun _ c => hasDerivAt_const c k⟩

lemma isC1InSecond_of_fst (g : ℝ → ℝ) (hg : Continuous g) :
    IsC1InSecond (fun σ _ => g σ) :=
  ⟨hg.comp continuous_fst, fun _ _ => 0, continuous_const, fun σ c => hasDerivAt_const c (g σ)⟩

lemma isC1InSecond_of_snd (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) :
    IsC1InSecond (fun _ c => g c) := by
  refine ⟨hg.continuous.comp continuous_snd, fun _ c => deriv g c, ?_, fun _ c => ?_⟩
  · exact (hg.continuous_deriv le_rfl).comp continuous_snd
  · exact (hg.differentiable one_ne_zero c).hasDerivAt

lemma isC1InSecond_add {h₁ h₂ : ℝ → ℝ → ℝ}
    (hh₁ : IsC1InSecond h₁) (hh₂ : IsC1InSecond h₂) :
    IsC1InSecond (fun σ c => h₁ σ c + h₂ σ c) := by
  rcases hh₁ with ⟨hc₁, dh₁, hdc₁, hd₁⟩
  rcases hh₂ with ⟨hc₂, dh₂, hdc₂, hd₂⟩
  exact ⟨hc₁.add hc₂, fun σ c => dh₁ σ c + dh₂ σ c, hdc₁.add hdc₂,
    fun σ c => (hd₁ σ c).add (hd₂ σ c)⟩

lemma isC1InSecond_sub {h₁ h₂ : ℝ → ℝ → ℝ}
    (hh₁ : IsC1InSecond h₁) (hh₂ : IsC1InSecond h₂) :
    IsC1InSecond (fun σ c => h₁ σ c - h₂ σ c) := by
  rcases hh₁ with ⟨hc₁, dh₁, hdc₁, hd₁⟩
  rcases hh₂ with ⟨hc₂, dh₂, hdc₂, hd₂⟩
  exact ⟨hc₁.sub hc₂, fun σ c => dh₁ σ c - dh₂ σ c, hdc₁.sub hdc₂,
    fun σ c => (hd₁ σ c).sub (hd₂ σ c)⟩

lemma isC1InSecond_neg {h : ℝ → ℝ → ℝ} (hh : IsC1InSecond h) :
    IsC1InSecond (fun σ c => -h σ c) := by
  rcases hh with ⟨hc, dh, hdc, hd⟩
  exact ⟨hc.neg, fun σ c => -dh σ c, hdc.neg, fun σ c => (hd σ c).neg⟩

lemma isC1InSecond_mul {h₁ h₂ : ℝ → ℝ → ℝ}
    (hh₁ : IsC1InSecond h₁) (hh₂ : IsC1InSecond h₂) :
    IsC1InSecond (fun σ c => h₁ σ c * h₂ σ c) := by
  rcases hh₁ with ⟨hc₁, dh₁, hdc₁, hd₁⟩
  rcases hh₂ with ⟨hc₂, dh₂, hdc₂, hd₂⟩
  refine ⟨hc₁.mul hc₂, fun σ c => dh₁ σ c * h₂ σ c + h₁ σ c * dh₂ σ c,
    (hdc₁.mul hc₂).add (hc₁.mul hdc₂), fun σ c => (hd₁ σ c).mul (hd₂ σ c)⟩

lemma isC1InSecond_exp {h : ℝ → ℝ → ℝ} (hh : IsC1InSecond h) :
    IsC1InSecond (fun σ c => Real.exp (h σ c)) := by
  rcases hh with ⟨hc, dh, hdc, hd⟩
  refine ⟨Real.continuous_exp.comp hc, fun σ c => Real.exp (h σ c) * dh σ c,
    (Real.continuous_exp.comp hc).mul hdc, fun σ c => (hd σ c).exp⟩

lemma isC1InSecond_of_contDiff_shift1 {lam : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ 1 (Function.uncurry lam)) :
    IsC1InSecond (fun σ c => lam σ (c + σ)) := by
  refine ⟨hlam.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_fst)),
    fun σ c => fderiv ℝ (Function.uncurry lam) (σ, c + σ) (0, 1), ?_, fun σ c => ?_⟩
  · have hfd : Continuous (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry lam) (p.1, p.2 + p.1)) :=
      (hlam.continuous_fderiv one_ne_zero).comp (continuous_fst.prodMk (continuous_snd.add continuous_fst))
    exact hfd.clm_apply continuous_const
  · have h1 : HasFDerivAt (Function.uncurry lam) (fderiv ℝ (Function.uncurry lam) (σ, c + σ))
        (σ, c + σ) := (hlam.differentiable one_ne_zero (σ, c + σ)).hasFDerivAt
    have h2 : HasDerivAt (fun c' : ℝ => (σ, c' + σ)) (0, 1) c :=
      (hasDerivAt_const c σ).prodMk ((hasDerivAt_id c).add_const σ)
    exact h1.comp_hasDerivAt c h2

lemma isC1InSecond_of_contDiff_shift2 {lam : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ 1 (Function.uncurry lam)) :
    IsC1InSecond (fun σ c => lam (c + σ) σ) := by
  refine ⟨hlam.continuous.comp ((continuous_snd.add continuous_fst).prodMk continuous_fst),
    fun σ c => fderiv ℝ (Function.uncurry lam) (c + σ, σ) (1, 0), ?_, fun σ c => ?_⟩
  · have hfd : Continuous (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry lam) (p.2 + p.1, p.1)) :=
      (hlam.continuous_fderiv one_ne_zero).comp ((continuous_snd.add continuous_fst).prodMk continuous_fst)
    exact hfd.clm_apply continuous_const
  · have h1 : HasFDerivAt (Function.uncurry lam) (fderiv ℝ (Function.uncurry lam) (c + σ, σ))
        (c + σ, σ) := (hlam.differentiable one_ne_zero (c + σ, σ)).hasFDerivAt
    have h2 : HasDerivAt (fun c' : ℝ => (c' + σ, σ)) (1, 0) c :=
      ((hasDerivAt_id c).add_const σ).prodMk (hasDerivAt_const c σ)
    exact h1.comp_hasDerivAt c h2

lemma hasFDerivAt_comp_fst {f : ℝ → ℝ} {d x c : ℝ} (hf : HasDerivAt f d x) :
    HasFDerivAt (fun p : ℝ × ℝ => f p.1) (d • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, c) := by
  refine (hf.hasFDerivAt.comp (x, c) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro p
  simp [mul_comm]

lemma hasFDerivAt_comp_snd {f : ℝ → ℝ} {d x c : ℝ} (hf : HasDerivAt f d c) :
    HasFDerivAt (fun p : ℝ × ℝ => f p.2) (d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, c) := by
  refine (hf.hasFDerivAt.comp (x, c) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro p
  simp [mul_comm]

lemma continuous_intervalIntegral_param {h : ℝ → ℝ → ℝ}
    (hh : Continuous (Function.uncurry h)) :
    Continuous (fun p : ℝ × ℝ => ∫ σ in (0 : ℝ)..p.1, h σ p.2) := by
  have hswap : Continuous (Function.uncurry (fun c σ => h σ c)) :=
    hh.comp continuous_swap
  have hprim := intervalIntegral.continuous_parametric_primitive_of_continuous (a₀ := (0 : ℝ))
    (μ := MeasureTheory.volume) hswap
  exact hprim.comp continuous_swap

lemma hasDerivAt_intervalIntegral_snd {h dh : ℝ → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry h))
    (hdh_cont : Continuous (Function.uncurry dh))
    (hdh : ∀ σ c : ℝ, HasDerivAt (fun c' => h σ c') (dh σ c) c)
    (x c₀ : ℝ) :
    HasDerivAt (fun c => ∫ σ in (0 : ℝ)..x, h σ c) (∫ σ in (0 : ℝ)..x, dh σ c₀) c₀ := by
  let s : Set ℝ := Set.Icc (c₀ - 1) (c₀ + 1)
  have hs : s ∈ nhds c₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hK : IsCompact (Set.uIcc (0 : ℝ) x ×ˢ s) := isCompact_uIcc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hdh_cont.continuousOn
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun c σ => h σ c) (F' := fun c σ => dh σ c) (bound := fun _ => M)
    (a := (0 : ℝ)) (b := x) (x₀ := c₀) (s := s) (μ := MeasureTheory.volume)
    hs
    (Filter.Eventually.of_forall fun c =>
      (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    ((hcont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 x)
    ((hdh_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun σ hσ c hc =>
      hM (σ, c) ⟨Set.uIoc_subset_uIcc hσ, hc⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun σ _ c _ => hdh σ c)
  exact hres.2

lemma isC1InSecond_intervalIntegral {h : ℝ → ℝ → ℝ} (hh : IsC1InSecond h) :
    IsC1InSecond (fun x c => ∫ σ in (0 : ℝ)..x, h σ c) := by
  rcases hh with ⟨hcont, dh, hdh_cont, hdh⟩
  refine ⟨continuous_intervalIntegral_param hcont,
    fun x c => ∫ σ in (0 : ℝ)..x, dh σ c,
    continuous_intervalIntegral_param hdh_cont,
    fun x c => hasDerivAt_intervalIntegral_snd hcont hdh_cont hdh x c⟩

lemma hasFDerivAt_intervalIntegral_param {h : ℝ → ℝ → ℝ} (hh : IsC1InSecond h) (x₀ c₀ : ℝ) :
    ∃ D₂ : ℝ, HasFDerivAt (fun p : ℝ × ℝ => ∫ σ in (0 : ℝ)..p.1, h σ p.2)
      ((h x₀ c₀) • ContinuousLinearMap.fst ℝ ℝ ℝ + D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, c₀) := by
  rcases hh with ⟨hcont, dh, hdh_cont, hdh⟩
  refine ⟨∫ σ in (0 : ℝ)..x₀, dh σ c₀, ?_⟩
  set D₂ : ℝ := ∫ σ in (0 : ℝ)..x₀, dh σ c₀
  set L : ℝ × ℝ →L[ℝ] ℝ :=
    (h x₀ c₀) • ContinuousLinearMap.fst ℝ ℝ ℝ + D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hD₂ : HasDerivAt (fun c => ∫ σ in (0 : ℝ)..x₀, h σ c) D₂ c₀ :=
    hasDerivAt_intervalIntegral_snd hcont hdh_cont hdh x₀ c₀
  have hpart2 :
      (fun q : ℝ × ℝ => (∫ σ in (0 : ℝ)..x₀, h σ (c₀ + q.2)) - (∫ σ in (0 : ℝ)..x₀, h σ c₀) -
        D₂ * q.2) =o[nhds (0 : ℝ × ℝ)] (fun q : ℝ × ℝ => q) := by
    have hf : HasFDerivAt (fun p : ℝ × ℝ => ∫ σ in (0 : ℝ)..x₀, h σ p.2)
        (D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, c₀) :=
      hasFDerivAt_comp_snd hD₂
    have hf0 := hasFDerivAt_iff_isLittleO_nhds_zero.mp hf
    simpa [ContinuousLinearMap.smul_apply, smul_eq_mul] using hf0
  have hpart1 :
      (fun q : ℝ × ℝ => (∫ σ in (0 : ℝ)..(x₀ + q.1), h σ (c₀ + q.2)) -
        (∫ σ in (0 : ℝ)..x₀, h σ (c₀ + q.2)) - h x₀ c₀ * q.1)
        =o[nhds (0 : ℝ × ℝ)] (fun q : ℝ × ℝ => q) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont_at : ContinuousAt (Function.uncurry h) (x₀, c₀) := hcont.continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ_pos] with q hq
    have hq_norm : ‖q‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hq
    have hq1 : ‖q.1‖ < δ := lt_of_le_of_lt (norm_fst_le q) hq_norm
    have hq2 : ‖q.2‖ < δ := lt_of_le_of_lt (norm_snd_le q) hq_norm
    have hint1 : IntervalIntegrable (fun σ => h σ (c₀ + q.2)) MeasureTheory.volume 0 x₀ :=
      (hcont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 x₀
    have hint2 : IntervalIntegrable (fun σ => h σ (c₀ + q.2)) MeasureTheory.volume x₀ (x₀ + q.1) :=
      (hcont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable x₀ (x₀ + q.1)
    have hsplit :
        (∫ σ in (0 : ℝ)..(x₀ + q.1), h σ (c₀ + q.2)) - (∫ σ in (0 : ℝ)..x₀, h σ (c₀ + q.2)) =
          ∫ σ in x₀..(x₀ + q.1), h σ (c₀ + q.2) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      linarith
    have hconst : h x₀ c₀ * q.1 = ∫ _σ in x₀..(x₀ + q.1), h x₀ c₀ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hdiff :
        (∫ σ in (0 : ℝ)..(x₀ + q.1), h σ (c₀ + q.2)) - (∫ σ in (0 : ℝ)..x₀, h σ (c₀ + q.2)) -
          h x₀ c₀ * q.1 =
          ∫ σ in x₀..(x₀ + q.1), (h σ (c₀ + q.2) - h x₀ c₀) := by
      rw [hsplit, hconst, ← intervalIntegral.integral_sub hint2 intervalIntegrable_const]
    rw [hdiff]
    have hbound : ∀ σ ∈ Set.uIoc x₀ (x₀ + q.1), ‖h σ (c₀ + q.2) - h x₀ c₀‖ ≤ ε := by
      intro σ hσ
      have hσ_mem : σ ∈ Set.uIcc x₀ (x₀ + q.1) := Set.uIoc_subset_uIcc hσ
      have hσ_dist : ‖σ - x₀‖ ≤ ‖q.1‖ := by
        rw [Set.mem_uIcc] at hσ_mem
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rcases hσ_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
          linarith [neg_abs_le q.1, le_abs_self q.1]
      have hdist : dist (σ, c₀ + q.2) (x₀, c₀) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        constructor
        · rw [dist_eq_norm]
          exact lt_of_le_of_lt hσ_dist hq1
        · rw [dist_eq_norm]
          simpa using hq2
      have hlt := hδ hdist
      rw [dist_eq_norm] at hlt
      exact le_of_lt hlt
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have habs : |x₀ + q.1 - x₀| = ‖q.1‖ := by
      rw [add_sub_cancel_left, Real.norm_eq_abs]
    rw [habs] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_left (norm_fst_le q) (le_of_lt hε))
  have hsum := hpart1.add hpart2
  refine hsum.congr' (Filter.Eventually.of_forall fun q => ?_) (Filter.Eventually.of_forall fun _ => rfl)
  simp only [L, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    Prod.fst_add, Prod.snd_add]
  ring

lemma hasDerivAt_char_sector1 {g : ℝ → ℝ → ℝ} {a t D₁ D₂ : ℝ}
    (hg : HasFDerivAt (Function.uncurry g)
      (D₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, t - a)) :
    HasDerivAt (fun t' => g a (t' - a)) D₂ t ∧
    HasDerivAt (fun a' => g a' (t - a')) (D₁ - D₂) a := by
  constructor
  · have h1 : HasDerivAt (fun t' : ℝ => (a, t' - a)) (0, 1) t :=
      (hasDerivAt_const t a).prodMk ((hasDerivAt_id t).sub_const a)
    have h2 := hg.comp_hasDerivAt t h1
    simpa [Function.comp_def, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul] using h2
  · have h1 : HasDerivAt (fun a' : ℝ => (a', t - a')) (1, -1) a :=
      (hasDerivAt_id a).prodMk ((hasDerivAt_id a).const_sub t)
    have h2 := hg.comp_hasDerivAt a h1
    simpa [Function.comp_def, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, sub_eq_add_neg] using h2

lemma hasDerivAt_char_sector2 {g : ℝ → ℝ → ℝ} {a t D₁ D₂ : ℝ}
    (hg : HasFDerivAt (Function.uncurry g)
      (D₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, a - t)) :
    HasDerivAt (fun t' => g t' (a - t')) (D₁ - D₂) t ∧
    HasDerivAt (fun a' => g t (a' - t)) D₂ a := by
  constructor
  · have h1 : HasDerivAt (fun t' : ℝ => (t', a - t')) (1, -1) t :=
      (hasDerivAt_id t).prodMk ((hasDerivAt_id t).const_sub a)
    have h2 := hg.comp_hasDerivAt t h1
    simpa [Function.comp_def, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, sub_eq_add_neg] using h2
  · have h1 : HasDerivAt (fun a' : ℝ => (t, a' - t)) (0, 1) a :=
      (hasDerivAt_const a t).prodMk ((hasDerivAt_id a).sub_const t)
    have h2 := hg.comp_hasDerivAt a h1
    simpa [Function.comp_def, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul] using h2

lemma satisfiesPDE_sector1 {lam : ℝ → ℝ → ℝ} {η r : ℝ} {S0 I0 L0 : ℝ → ℝ}
    (hlam : ContDiff ℝ 1 (Function.uncurry lam))
    {a t : ℝ} (hat : a < t) :
    SatisfiesPDE lam η r (solS lam S0) (solI lam η r S0 I0 L0) (solL lam η r S0 I0 L0) a t := by
  set Φ : ℝ → ℝ → ℝ := fun x c => ∫ σ in (0 : ℝ)..x, lam σ (c + σ)
  set h_inner : ℝ → ℝ → ℝ := fun σ c => lam σ (c + σ)
  have hh_inner : IsC1InSecond h_inner := isC1InSecond_of_contDiff_shift1 hlam
  have hΦ_c1 : IsC1InSecond Φ := isC1InSecond_intervalIntegral hh_inner
  set h_outer : ℝ → ℝ → ℝ :=
    fun σ c => Real.exp ((η + r) * σ) * (1 - Real.exp (-Φ σ c))
  have hh_outer : IsC1InSecond h_outer := by
    refine isC1InSecond_mul (isC1InSecond_of_fst _ (by fun_prop)) ?_
    exact isC1InSecond_sub (isC1InSecond_const 1) (isC1InSecond_exp (isC1InSecond_neg hΦ_c1))
  set Ψ : ℝ → ℝ → ℝ := fun x c => ∫ σ in (0 : ℝ)..x, h_outer σ c
  obtain ⟨DΦ₂, hΦ_fderiv⟩ := hasFDerivAt_intervalIntegral_param hh_inner a (t - a)
  obtain ⟨DΨ₂, hΨ_fderiv⟩ := hasFDerivAt_intervalIntegral_param hh_outer a (t - a)
  set gS : ℝ → ℝ → ℝ := fun x c => Real.exp (-Φ x c)
  set gL : ℝ → ℝ → ℝ := fun x c => η * Real.exp (-(η + r) * x) * Ψ x c
  set gI : ℝ → ℝ → ℝ := fun x c => 1 - gS x c - gL x c
  have hlam_at : h_inner a (t - a) = lam a t := by
    simp [h_inner, sub_add_cancel]
  -- HasFDerivAt for gS at (a, t - a)
  have hgS_fderiv : HasFDerivAt (Function.uncurry gS)
      ((-lam a t * gS a (t - a)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-DΦ₂ * gS a (t - a)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, t - a) := by
    have h1 := (hΦ_fderiv.neg).exp
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p
    simp [gS, hlam_at]
    ring
  -- HasFDerivAt for gL at (a, t - a)
  have hexp_fderiv : HasFDerivAt (fun p : ℝ × ℝ => η * Real.exp (-(η + r) * p.1))
      ((-(η + r) * (η * Real.exp (-(η + r) * a))) • ContinuousLinearMap.fst ℝ ℝ ℝ) (a, t - a) := by
    have h1 : HasDerivAt (fun x : ℝ => η * Real.exp (-(η + r) * x))
        (-(η + r) * (η * Real.exp (-(η + r) * a))) a := by
      have hd : HasDerivAt (fun x : ℝ => -(η + r) * x) (-(η + r)) a := by
        simpa using (hasDerivAt_id a).const_mul (-(η + r))
      have hd2 := hd.exp.const_mul η
      have hval : η * (Real.exp (-(η + r) * a) * -(η + r)) =
          -(η + r) * (η * Real.exp (-(η + r) * a)) := by ring
      rwa [hval] at hd2
    exact hasFDerivAt_comp_fst h1
  set DL₁ : ℝ := -(η + r) * gL a (t - a) + η * (1 - gS a (t - a))
  set DL₂ : ℝ := η * Real.exp (-(η + r) * a) * DΨ₂
  have hgL_fderiv : HasFDerivAt (Function.uncurry gL)
      (DL₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + DL₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, t - a) := by
    have h1 := hexp_fderiv.mul hΨ_fderiv
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p
    simp [DL₁, DL₂, gL, gS, h_outer]
    have hexp_cancel : Real.exp ((-r - η) * a) * Real.exp ((η + r) * a) = 1 := by
      rw [← Real.exp_add]
      have h0 : (-r - η) * a + (η + r) * a = 0 := by ring
      rw [h0, Real.exp_zero]
    linear_combination η * (1 - Real.exp (-Φ a (t - a))) * p.1 * hexp_cancel
  -- HasFDerivAt for gI at (a, t - a)
  have hgI_fderiv : HasFDerivAt (Function.uncurry gI)
      ((-(-lam a t * gS a (t - a)) - DL₁) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(-DΦ₂ * gS a (t - a)) - DL₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, t - a) := by
    have h1 := ((hasFDerivAt_const (1 : ℝ) (a, t - a)).sub hgS_fderiv).sub hgL_fderiv
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p
    simp
    ring
  -- Convert to partial derivatives in t and a
  obtain ⟨hSt_g, hSa_g⟩ := hasDerivAt_char_sector1 hgS_fderiv
  obtain ⟨hLt_g, hLa_g⟩ := hasDerivAt_char_sector1 hgL_fderiv
  obtain ⟨hIt_g, hIa_g⟩ := hasDerivAt_char_sector1 hgI_fderiv
  -- Transfer from gS, gL, gI to solS, solL, solI using local equality on a < t
  have hev_t : ∀ᶠ t' in nhds t, a ≤ t' := by
    filter_upwards [Ioi_mem_nhds hat] with t' ht'
    exact le_of_lt ht'
  have hev_a : ∀ᶠ a' in nhds a, a' ≤ t := by
    filter_upwards [Iio_mem_nhds hat] with a' ha'
    exact le_of_lt ha'
  have hSt : HasDerivAt (fun t' => solS lam S0 a t') (-DΦ₂ * gS a (t - a)) t :=
    hSt_g.congr_of_eventuallyEq (hev_t.mono fun t' ht' => by simp [solS, ht', gS, Φ])
  have hSa : HasDerivAt (fun a' => solS lam S0 a' t)
      (-lam a t * gS a (t - a) - -DΦ₂ * gS a (t - a)) a :=
    hSa_g.congr_of_eventuallyEq (hev_a.mono fun a' ha' => by simp [solS, ha', gS, Φ])
  have hLt : HasDerivAt (fun t' => solL lam η r S0 I0 L0 a t') DL₂ t :=
    hLt_g.congr_of_eventuallyEq (hev_t.mono fun t' ht' => by simp [solL, ht', gL, Ψ, h_outer, Φ])
  have hLa : HasDerivAt (fun a' => solL lam η r S0 I0 L0 a' t) (DL₁ - DL₂) a :=
    hLa_g.congr_of_eventuallyEq (hev_a.mono fun a' ha' => by simp [solL, ha', gL, Ψ, h_outer, Φ])
  have hIt : HasDerivAt (fun t' => solI lam η r S0 I0 L0 a t')
      (-(-DΦ₂ * gS a (t - a)) - DL₂) t :=
    hIt_g.congr_of_eventuallyEq (hev_t.mono fun t' ht' => by
      simp [solI, solS, solL, ht', gI, gS, gL, Ψ, h_outer, Φ])
  have hIa : HasDerivAt (fun a' => solI lam η r S0 I0 L0 a' t)
      ((-(-lam a t * gS a (t - a)) - DL₁) - (-(-DΦ₂ * gS a (t - a)) - DL₂)) a :=
    hIa_g.congr_of_eventuallyEq (hev_a.mono fun a' ha' => by
      simp [solI, solS, solL, ha', gI, gS, gL, Ψ, h_outer, Φ])
  have hSval : solS lam S0 a t = gS a (t - a) := by simp [solS, le_of_lt hat, gS, Φ]
  have hLval : solL lam η r S0 I0 L0 a t = gL a (t - a) := by
    simp [solL, le_of_lt hat, gL, Ψ, h_outer, Φ]
  have hIval : solI lam η r S0 I0 L0 a t = 1 - gS a (t - a) - gL a (t - a) := by
    simp [solI, le_of_lt hat, hSval, hLval]
  refine ⟨hSt.differentiableAt, hSa.differentiableAt, hIt.differentiableAt, hIa.differentiableAt,
    hLt.differentiableAt, hLa.differentiableAt, ?_, ?_, ?_⟩
  · rw [hSt.deriv, hSa.deriv, hSval]
    ring
  · rw [hIt.deriv, hIa.deriv, hSval, hIval, hLval]
    dsimp only [DL₁]
    ring
  · rw [hLt.deriv, hLa.deriv, hIval, hLval]
    dsimp only [DL₁]
    ring

lemma satisfiesPDE_sector2 {lam : ℝ → ℝ → ℝ} {η r : ℝ} {S0 I0 L0 : ℝ → ℝ}
    (hlam : ContDiff ℝ 1 (Function.uncurry lam))
    (hS0 : ContDiff ℝ 1 S0) (hI0 : ContDiff ℝ 1 I0) (hL0 : ContDiff ℝ 1 L0)
    {a t : ℝ} (hta : t < a) :
    SatisfiesPDE lam η r (solS lam S0) (solI lam η r S0 I0 L0) (solL lam η r S0 I0 L0) a t := by
  set Φ : ℝ → ℝ → ℝ := fun x c => ∫ σ in (0 : ℝ)..x, lam (c + σ) σ
  set h_inner : ℝ → ℝ → ℝ := fun σ c => lam (c + σ) σ
  have hh_inner : IsC1InSecond h_inner := isC1InSecond_of_contDiff_shift2 hlam
  have hΦ_c1 : IsC1InSecond Φ := isC1InSecond_intervalIntegral hh_inner
  set C0 : ℝ → ℝ := fun c => S0 c + I0 c + L0 c
  have hC0 : ContDiff ℝ 1 C0 := (hS0.add hI0).add hL0
  set h_outer : ℝ → ℝ → ℝ :=
    fun σ c => Real.exp ((η + r) * σ) * (C0 c - S0 c * Real.exp (-Φ σ c))
  have hh_outer : IsC1InSecond h_outer := by
    refine isC1InSecond_mul (isC1InSecond_of_fst _ (by fun_prop)) ?_
    exact isC1InSecond_sub (isC1InSecond_of_snd C0 hC0)
      (isC1InSecond_mul (isC1InSecond_of_snd S0 hS0) (isC1InSecond_exp (isC1InSecond_neg hΦ_c1)))
  set Ψ : ℝ → ℝ → ℝ := fun x c => ∫ σ in (0 : ℝ)..x, h_outer σ c
  obtain ⟨DΦ₂, hΦ_fderiv⟩ := hasFDerivAt_intervalIntegral_param hh_inner t (a - t)
  obtain ⟨DΨ₂, hΨ_fderiv⟩ := hasFDerivAt_intervalIntegral_param hh_outer t (a - t)
  set gS : ℝ → ℝ → ℝ := fun x c => S0 c * Real.exp (-Φ x c)
  set gL : ℝ → ℝ → ℝ := fun x c => Real.exp (-(η + r) * x) * (L0 c + η * Ψ x c)
  set gI : ℝ → ℝ → ℝ := fun x c => C0 c - gS x c - gL x c
  have hlam_at : h_inner t (a - t) = lam a t := by
    simp [h_inner, sub_add_cancel]
  -- Helper: HasFDerivAt for functions of c = p.2 only
  have hS0_fd : HasFDerivAt (fun p : ℝ × ℝ => S0 p.2)
      ((deriv S0 (a - t)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, a - t) :=
    hasFDerivAt_comp_snd (hS0.differentiable one_ne_zero (a - t)).hasDerivAt
  have hL0_fd : HasFDerivAt (fun p : ℝ × ℝ => L0 p.2)
      ((deriv L0 (a - t)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, a - t) :=
    hasFDerivAt_comp_snd (hL0.differentiable one_ne_zero (a - t)).hasDerivAt
  have hC0_fd : HasFDerivAt (fun p : ℝ × ℝ => C0 p.2)
      ((deriv C0 (a - t)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, a - t) :=
    hasFDerivAt_comp_snd (hC0.differentiable one_ne_zero (a - t)).hasDerivAt
  -- HasFDerivAt for gS at (t, a - t)
  set DS₂ : ℝ := deriv S0 (a - t) * Real.exp (-Φ t (a - t)) + S0 (a - t) * (-DΦ₂ * Real.exp (-Φ t (a - t)))
  have hgS_fderiv : HasFDerivAt (Function.uncurry gS)
      ((-lam a t * gS t (a - t)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        DS₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, a - t) := by
    have h1 := hS0_fd.mul (hΦ_fderiv.neg).exp
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p
    simp [DS₂, gS, hlam_at]
    ring
  -- HasFDerivAt for gL at (t, a - t)
  have hexp_fderiv : HasFDerivAt (fun p : ℝ × ℝ => Real.exp (-(η + r) * p.1))
      ((-(η + r) * Real.exp (-(η + r) * t)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (t, a - t) := by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(η + r) * x))
        (-(η + r) * Real.exp (-(η + r) * t)) t := by
      have hd : HasDerivAt (fun x : ℝ => -(η + r) * x) (-(η + r)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(η + r))
      convert hd.exp using 1
      ring
    exact hasFDerivAt_comp_fst h1
  set DL₁ : ℝ := -(η + r) * gL t (a - t) + η * (C0 (a - t) - gS t (a - t))
  set DL₂ : ℝ := Real.exp (-(η + r) * t) * (deriv L0 (a - t) + η * DΨ₂)
  have hgL_fderiv : HasFDerivAt (Function.uncurry gL)
      (DL₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + DL₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, a - t) := by
    have hinner := hL0_fd.add (hΨ_fderiv.const_mul η)
    have h1 := hexp_fderiv.mul hinner
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p
    simp [DL₁, DL₂, gL, gS, h_outer]
    have hexp_cancel : Real.exp ((-r - η) * t) * Real.exp ((η + r) * t) = 1 := by
      rw [← Real.exp_add]
      have h0 : (-r - η) * t + (η + r) * t = 0 := by ring
      rw [h0, Real.exp_zero]
    linear_combination η * (C0 (a - t) - S0 (a - t) * Real.exp (-Φ t (a - t))) * p.1 * hexp_cancel
  -- HasFDerivAt for gI at (t, a - t)
  set DI₂ : ℝ := deriv C0 (a - t) - DS₂ - DL₂
  have hgI_fderiv : HasFDerivAt (Function.uncurry gI)
      ((-(-lam a t * gS t (a - t)) - DL₁) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        DI₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, a - t) := by
    have h1 := (hC0_fd.sub hgS_fderiv).sub hgL_fderiv
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p
    simp [DI₂]
    ring
  -- Convert to partial derivatives in t and a
  obtain ⟨hSt_g, hSa_g⟩ := hasDerivAt_char_sector2 hgS_fderiv
  obtain ⟨hLt_g, hLa_g⟩ := hasDerivAt_char_sector2 hgL_fderiv
  obtain ⟨hIt_g, hIa_g⟩ := hasDerivAt_char_sector2 hgI_fderiv
  -- Transfer from gS, gL, gI to solS, solL, solI using local equality on t < a
  have hev_t : ∀ᶠ t' in nhds t, ¬ a ≤ t' := by
    filter_upwards [Iio_mem_nhds hta] with t' ht'
    exact not_le.mpr ht'
  have hev_a : ∀ᶠ a' in nhds a, ¬ a' ≤ t := by
    filter_upwards [Ioi_mem_nhds hta] with a' ha'
    exact not_le.mpr ha'
  have hSt : HasDerivAt (fun t' => solS lam S0 a t') (-lam a t * gS t (a - t) - DS₂) t :=
    hSt_g.congr_of_eventuallyEq (hev_t.mono fun t' ht' => by simp [solS, ht', gS, Φ])
  have hSa : HasDerivAt (fun a' => solS lam S0 a' t) DS₂ a :=
    hSa_g.congr_of_eventuallyEq (hev_a.mono fun a' ha' => by simp [solS, ha', gS, Φ])
  have hLt : HasDerivAt (fun t' => solL lam η r S0 I0 L0 a t') (DL₁ - DL₂) t :=
    hLt_g.congr_of_eventuallyEq (hev_t.mono fun t' ht' => by
      simp [solL, ht', gL, Ψ, h_outer, Φ, C0])
  have hLa : HasDerivAt (fun a' => solL lam η r S0 I0 L0 a' t) DL₂ a :=
    hLa_g.congr_of_eventuallyEq (hev_a.mono fun a' ha' => by
      simp [solL, ha', gL, Ψ, h_outer, Φ, C0])
  have hIt : HasDerivAt (fun t' => solI lam η r S0 I0 L0 a t')
      ((-(-lam a t * gS t (a - t)) - DL₁) - DI₂) t :=
    hIt_g.congr_of_eventuallyEq (hev_t.mono fun t' ht' => by
      simp [solI, solS, solL, ht', gI, gS, gL, Ψ, h_outer, Φ, C0])
  have hIa : HasDerivAt (fun a' => solI lam η r S0 I0 L0 a' t) DI₂ a :=
    hIa_g.congr_of_eventuallyEq (hev_a.mono fun a' ha' => by
      simp [solI, solS, solL, ha', gI, gS, gL, Ψ, h_outer, Φ, C0])
  have hnot : ¬ a ≤ t := not_le.mpr hta
  have hSval : solS lam S0 a t = gS t (a - t) := by simp [solS, hnot, gS, Φ]
  have hLval : solL lam η r S0 I0 L0 a t = gL t (a - t) := by
    simp [solL, hnot, gL, Ψ, h_outer, Φ, C0]
  have hIval : solI lam η r S0 I0 L0 a t = C0 (a - t) - gS t (a - t) - gL t (a - t) := by
    simp [solI, hnot, hSval, hLval, C0]
  refine ⟨hSt.differentiableAt, hSa.differentiableAt, hIt.differentiableAt, hIa.differentiableAt,
    hLt.differentiableAt, hLa.differentiableAt, ?_, ?_, ?_⟩
  · rw [hSt.deriv, hSa.deriv, hSval]
    ring
  · rw [hIt.deriv, hIa.deriv, hSval, hIval, hLval]
    dsimp only [DL₁]
    ring
  · rw [hLt.deriv, hLa.deriv, hIval, hLval]
    dsimp only [DL₁]
    ring

lemma eq_of_hasDerivAt_zero_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) :
    f b = f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hcont hderiv
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    have hnum : f b - f a = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hba
    linarith

lemma hasDerivAt_diag_of_differentiableAt {F : ℝ → ℝ → ℝ} {a t : ℝ}
    (hdiff : DifferentiableAt ℝ (Function.uncurry F) (a, t)) :
    HasDerivAt (fun σ => F (a + (σ - a)) (t + (σ - a)))
      (deriv (fun t' => F a t') t + deriv (fun a' => F a' t) a) a := by
  set L := fderiv ℝ (Function.uncurry F) (a, t)
  have h1 : HasDerivAt (fun a' => F a' t) (L (1, 0)) a := by
    simpa [Function.comp_def] using
      hdiff.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a t))
  have h2 : HasDerivAt (fun t' => F a t') (L (0, 1)) t := by
    simpa [Function.comp_def] using
      hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))
  have hγ : HasDerivAt (fun σ : ℝ => (a + (σ - a), t + (σ - a))) (1, 1) a := by
    have hA : HasDerivAt (fun σ : ℝ => a + (σ - a)) 1 a := by
      simpa using ((hasDerivAt_id a).sub_const a).const_add a
    have hT : HasDerivAt (fun σ : ℝ => t + (σ - a)) 1 a := by
      simpa using ((hasDerivAt_id a).sub_const a).const_add t
    exact hA.prodMk hT
  have hcomp : HasDerivAt (fun σ => F (a + (σ - a)) (t + (σ - a))) (L (1, 1)) a := by
    have hfd : HasFDerivAt (Function.uncurry F) L (a + (a - a), t + (a - a)) := by
      simpa using hdiff.hasFDerivAt
    have h := hfd.comp_hasDerivAt a hγ
    simpa [Function.comp_def] using h
  have hL : L (1, 1) = deriv (fun t' => F a t') t + deriv (fun a' => F a' t) a := by
    rw [h1.deriv, h2.deriv]
    have hpair : ((1 : ℝ), (1 : ℝ)) = (0, 1) + (1, 0) := by ext <;> norm_num
    rw [hpair, map_add]
  rwa [hL] at hcomp

lemma ode_uniqueness {s i l r_lam : ℝ → ℝ} {η r A : ℝ} (hA : 0 ≤ A)
    (hrlam : Continuous r_lam)
    (hs_cont : ContinuousOn s (Set.Icc 0 A))
    (hi_cont : ContinuousOn i (Set.Icc 0 A))
    (hl_cont : ContinuousOn l (Set.Icc 0 A))
    (hs_deriv : ∀ σ ∈ Set.Ioo 0 A, HasDerivAt s (-r_lam σ * s σ) σ)
    (hi_deriv : ∀ σ ∈ Set.Ioo 0 A, HasDerivAt i (r_lam σ * s σ - η * i σ + r * l σ) σ)
    (hl_deriv : ∀ σ ∈ Set.Ioo 0 A, HasDerivAt l (η * i σ - r * l σ) σ) :
    s A = s 0 * Real.exp (-∫ τ in (0 : ℝ)..A, r_lam τ) ∧
    l A = Real.exp (-(η + r) * A) *
      (l 0 + η * ∫ σ in (0 : ℝ)..A,
        Real.exp ((η + r) * σ) *
          ((s 0 + i 0 + l 0) - s 0 * Real.exp (-∫ τ in (0 : ℝ)..σ, r_lam τ))) ∧
    i A = (s 0 + i 0 + l 0) - s A - l A := by
  set Λ : ℝ → ℝ := fun σ => ∫ τ in (0 : ℝ)..σ, r_lam τ
  have hΛ_deriv : ∀ σ : ℝ, HasDerivAt Λ (r_lam σ) σ := fun σ =>
    intervalIntegral.integral_hasDerivAt_right (hrlam.intervalIntegrable 0 σ)
      (hrlam.stronglyMeasurableAtFilter _ _) hrlam.continuousAt
  have hΛ_cont : Continuous Λ := continuous_iff_continuousAt.mpr fun σ => (hΛ_deriv σ).continuousAt
  -- Step 1: solve for s on [0, A]
  have hs_sol : ∀ σ ∈ Set.Icc 0 A, s σ = s 0 * Real.exp (-Λ σ) := by
    intro σ hσ
    set u : ℝ → ℝ := fun τ => s τ * Real.exp (Λ τ)
    have hu_cont : ContinuousOn u (Set.Icc 0 σ) :=
      (hs_cont.mono (Set.Icc_subset_Icc_right hσ.2)).mul
        (Real.continuous_exp.comp hΛ_cont).continuousOn
    have hu_deriv : ∀ τ ∈ Set.Ioo 0 σ, HasDerivAt u 0 τ := by
      intro τ hτ
      have hτA : τ ∈ Set.Ioo 0 A := ⟨hτ.1, lt_of_lt_of_le hτ.2 hσ.2⟩
      have hmul := (hs_deriv τ hτA).mul (hΛ_deriv τ).exp
      have hzero : (-r_lam τ * s τ) * Real.exp (Λ τ) + s τ * (Real.exp (Λ τ) * r_lam τ) = 0 := by
        ring
      rw [hzero] at hmul
      exact hmul
    have heq := eq_of_hasDerivAt_zero_Ioo hσ.1 hu_cont hu_deriv
    have h0 : u 0 = s 0 := by simp [u, Λ]
    rw [h0] at heq
    dsimp only [u] at heq
    calc s σ = s σ * Real.exp (Λ σ) * Real.exp (-Λ σ) := by
            rw [mul_assoc, ← Real.exp_add]; simp
      _ = s 0 * Real.exp (-Λ σ) := by rw [heq]
  -- Step 2: conservation law s + i + l = const on [0, A]
  have hcons : ∀ σ ∈ Set.Icc 0 A, s σ + i σ + l σ = s 0 + i 0 + l 0 := by
    intro σ hσ
    set v : ℝ → ℝ := fun τ => s τ + i τ + l τ
    have hv_cont : ContinuousOn v (Set.Icc 0 σ) :=
      ((hs_cont.mono (Set.Icc_subset_Icc_right hσ.2)).add
        (hi_cont.mono (Set.Icc_subset_Icc_right hσ.2))).add
        (hl_cont.mono (Set.Icc_subset_Icc_right hσ.2))
    have hv_deriv : ∀ τ ∈ Set.Ioo 0 σ, HasDerivAt v 0 τ := by
      intro τ hτ
      have hτA : τ ∈ Set.Ioo 0 A := ⟨hτ.1, lt_of_lt_of_le hτ.2 hσ.2⟩
      have hsum := ((hs_deriv τ hτA).add (hi_deriv τ hτA)).add (hl_deriv τ hτA)
      have hzero :
          -r_lam τ * s τ + (r_lam τ * s τ - η * i τ + r * l τ) + (η * i τ - r * l τ) = 0 := by
        ring
      rw [hzero] at hsum
      exact hsum
    exact eq_of_hasDerivAt_zero_Ioo hσ.1 hv_cont hv_deriv
  -- Step 3: solve for l at A
  set f_int : ℝ → ℝ :=
    fun σ => Real.exp ((η + r) * σ) * ((s 0 + i 0 + l 0) - s 0 * Real.exp (-Λ σ))
  have hf_cont : Continuous f_int := by
    dsimp only [f_int]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp hΛ_cont.neg)))
  set F : ℝ → ℝ := fun σ => ∫ τ in (0 : ℝ)..σ, f_int τ
  have hF_deriv : ∀ σ : ℝ, HasDerivAt F (f_int σ) σ := fun σ =>
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 σ)
      (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun σ => (hF_deriv σ).continuousAt
  set w : ℝ → ℝ := fun σ => l σ * Real.exp ((η + r) * σ) - η * F σ
  have hw_cont : ContinuousOn w (Set.Icc 0 A) :=
    (hl_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).sub
      (continuous_const.mul hF_cont).continuousOn
  have hw_deriv : ∀ σ ∈ Set.Ioo 0 A, HasDerivAt w 0 σ := by
    intro σ hσ
    have hσ_cc : σ ∈ Set.Icc 0 A := ⟨le_of_lt hσ.1, le_of_lt hσ.2⟩
    have hexp_d : HasDerivAt (fun τ => Real.exp ((η + r) * τ))
        (Real.exp ((η + r) * σ) * (η + r)) σ := by
      have hd : HasDerivAt (fun τ => (η + r) * τ) (η + r) σ := by
        simpa using (hasDerivAt_id σ).const_mul (η + r)
      exact hd.exp
    have hmul := (hl_deriv σ hσ).mul hexp_d
    have hsub := hmul.sub ((hF_deriv σ).const_mul η)
    have hi_eq : i σ = (s 0 + i 0 + l 0) - s σ - l σ := by
      linarith [hcons σ hσ_cc]
    have hzero :
        (η * i σ - r * l σ) * Real.exp ((η + r) * σ) +
          l σ * (Real.exp ((η + r) * σ) * (η + r)) - η * f_int σ = 0 := by
      rw [hi_eq, hs_sol σ hσ_cc]
      dsimp only [f_int]
      ring
    rw [hzero] at hsub
    exact hsub
  have hw_eq := eq_of_hasDerivAt_zero_Ioo hA hw_cont hw_deriv
  have hw0 : w 0 = l 0 := by simp [w, F]
  rw [hw0] at hw_eq
  have hlA : l A = Real.exp (-(η + r) * A) * (l 0 + η * F A) := by
    have hl_mul : l A * Real.exp ((η + r) * A) = l 0 + η * F A := by
      dsimp only [w] at hw_eq
      linarith
    calc l A = Real.exp (-(η + r) * A) * (l A * Real.exp ((η + r) * A)) := by
            have h1 : Real.exp (-(η + r) * A) * Real.exp ((η + r) * A) = 1 := by
              rw [← Real.exp_add]
              have h0 : -(η + r) * A + (η + r) * A = 0 := by ring
              rw [h0, Real.exp_zero]
            linear_combination -l A * h1
      _ = Real.exp (-(η + r) * A) * (l 0 + η * F A) := by rw [hl_mul]
  refine ⟨hs_sol A ⟨hA, le_rfl⟩, hlA, ?_⟩
  linarith [hcons A ⟨hA, le_rfl⟩]

end OMA.P_mo_241917

theorem OMA.solution : type_of% @OMA.S_mo_241917.main := by
  intro lam η r S0 I0 L0 hlam hS0 hI0 hL0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Boundary data at a = 0, 0 ≤ t
    intro t ht
    simp [solS, solI, solL, ht]
  · -- 2. Initial data at t = 0, 0 < a
    intro a ha
    have hnot : ¬ a ≤ 0 := not_le.mpr ha
    simp [solS, solI, solL, hnot]
    ring
  · -- 3. Classical PDE on 0 < a, 0 < t, a ≠ t
    intro a t _ _ hne
    rcases lt_or_gt_of_ne hne with hat | hta
    · exact OMA.P_mo_241917.satisfiesPDE_sector1 hlam hat
    · exact OMA.P_mo_241917.satisfiesPDE_sector2 hlam hS0 hI0 hL0 hta
  · -- 4. Uniqueness on 0 ≤ a < t
    intro S I L hS_cont hI_cont hL_cont hbc hpde a t ha hat
    set c : ℝ := t - a
    have hc : 0 < c := sub_pos.mpr hat
    have hmap_cont : Continuous (fun σ : ℝ => (σ, c + σ)) :=
      continuous_id.prodMk (continuous_const.add continuous_id)
    have hmaps : Set.MapsTo (fun σ : ℝ => (σ, c + σ)) (Set.Icc 0 a)
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} := by
      intro σ hσ
      exact ⟨hσ.1, by linarith⟩
    have hS_c : ContinuousOn (fun σ => S σ (c + σ)) (Set.Icc 0 a) :=
      hS_cont.comp hmap_cont.continuousOn hmaps
    have hI_c : ContinuousOn (fun σ => I σ (c + σ)) (Set.Icc 0 a) :=
      hI_cont.comp hmap_cont.continuousOn hmaps
    have hL_c : ContinuousOn (fun σ => L σ (c + σ)) (Set.Icc 0 a) :=
      hL_cont.comp hmap_cont.continuousOn hmaps
    have hrlam : Continuous (fun σ => lam σ (c + σ)) := hlam.continuous.comp hmap_cont
    have hderivs : ∀ σ ∈ Set.Ioo 0 a,
        HasDerivAt (fun τ => S τ (c + τ)) (-lam σ (c + σ) * S σ (c + σ)) σ ∧
        HasDerivAt (fun τ => I τ (c + τ))
          (lam σ (c + σ) * S σ (c + σ) - η * I σ (c + σ) + r * L σ (c + σ)) σ ∧
        HasDerivAt (fun τ => L τ (c + τ)) (η * I σ (c + σ) - r * L σ (c + σ)) σ := by
      intro σ hσ
      obtain ⟨hSd, hId, hLd, hP⟩ := hpde σ (c + σ) hσ.1 (by linarith)
      obtain ⟨_, _, _, _, _, _, hEqS, hEqI, hEqL⟩ := hP
      have h1 := OMA.P_mo_241917.hasDerivAt_diag_of_differentiableAt hSd
      have h2 := OMA.P_mo_241917.hasDerivAt_diag_of_differentiableAt hId
      have h3 := OMA.P_mo_241917.hasDerivAt_diag_of_differentiableAt hLd
      rw [hEqS] at h1
      rw [hEqI] at h2
      rw [hEqL] at h3
      refine ⟨?_, ?_, ?_⟩
      · convert h1 using 1; ext τ; congr 1 <;> ring
      · convert h2 using 1; ext τ; congr 1 <;> ring
      · convert h3 using 1; ext τ; congr 1 <;> ring
    obtain ⟨hSa, hLa, hIa⟩ := OMA.P_mo_241917.ode_uniqueness ha hrlam hS_c hI_c hL_c
      (fun σ hσ => (hderivs σ hσ).1) (fun σ hσ => (hderivs σ hσ).2.1)
      (fun σ hσ => (hderivs σ hσ).2.2)
    obtain ⟨hS0c, hI0c, hL0c⟩ := hbc c (le_of_lt hc)
    have hca : c + a = t := sub_add_cancel t a
    simp only [hca, add_zero, hS0c, hI0c, hL0c] at hSa hLa hIa
    have hle : a ≤ t := le_of_lt hat
    have hS_eq : S a t = solS lam S0 a t := by
      simpa [solS, hle, c] using hSa
    have hL_eq : L a t = solL lam η r S0 I0 L0 a t := by
      simpa [solL, hle, c, mul_assoc, mul_left_comm, mul_comm] using hLa
    have hI_eq : I a t = solI lam η r S0 I0 L0 a t := by
      rw [hIa, hS_eq, hL_eq]
      simp [solI, hle]
    exact ⟨hS_eq, hI_eq, hL_eq⟩
  · -- 5. Uniqueness on 0 ≤ t < a
    intro S I L hS_cont hI_cont hL_cont hic hpde a t ht hta
    set c : ℝ := a - t
    have hc : 0 < c := sub_pos.mpr hta
    have hmap_cont : Continuous (fun σ : ℝ => (c + σ, σ)) :=
      (continuous_const.add continuous_id).prodMk continuous_id
    have hmaps : Set.MapsTo (fun σ : ℝ => (c + σ, σ)) (Set.Icc 0 t)
        {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} := by
      intro σ hσ
      exact ⟨hσ.1, by linarith⟩
    have hS_c : ContinuousOn (fun σ => S (c + σ) σ) (Set.Icc 0 t) :=
      hS_cont.comp hmap_cont.continuousOn hmaps
    have hI_c : ContinuousOn (fun σ => I (c + σ) σ) (Set.Icc 0 t) :=
      hI_cont.comp hmap_cont.continuousOn hmaps
    have hL_c : ContinuousOn (fun σ => L (c + σ) σ) (Set.Icc 0 t) :=
      hL_cont.comp hmap_cont.continuousOn hmaps
    have hrlam : Continuous (fun σ => lam (c + σ) σ) := hlam.continuous.comp hmap_cont
    have hderivs : ∀ σ ∈ Set.Ioo 0 t,
        HasDerivAt (fun τ => S (c + τ) τ) (-lam (c + σ) σ * S (c + σ) σ) σ ∧
        HasDerivAt (fun τ => I (c + τ) τ)
          (lam (c + σ) σ * S (c + σ) σ - η * I (c + σ) σ + r * L (c + σ) σ) σ ∧
        HasDerivAt (fun τ => L (c + τ) τ) (η * I (c + σ) σ - r * L (c + σ) σ) σ := by
      intro σ hσ
      obtain ⟨hSd, hId, hLd, hP⟩ := hpde (c + σ) σ hσ.1 (by linarith)
      obtain ⟨_, _, _, _, _, _, hEqS, hEqI, hEqL⟩ := hP
      have h1 := OMA.P_mo_241917.hasDerivAt_diag_of_differentiableAt hSd
      have h2 := OMA.P_mo_241917.hasDerivAt_diag_of_differentiableAt hId
      have h3 := OMA.P_mo_241917.hasDerivAt_diag_of_differentiableAt hLd
      rw [hEqS] at h1
      rw [hEqI] at h2
      rw [hEqL] at h3
      have hshift : ∀ (G : ℝ → ℝ → ℝ) (v : ℝ),
          HasDerivAt (fun τ => G (c + σ + (τ - (c + σ))) (σ + (τ - (c + σ)))) v (c + σ) →
          HasDerivAt (fun τ => G (c + τ) τ) v σ := by
        intro G v hG
        have hcomp := hG.comp σ ((hasDerivAt_id σ).const_add c)
        simpa [Function.comp_def, add_sub_cancel_left] using hcomp
      exact ⟨hshift S _ h1, hshift I _ h2, hshift L _ h3⟩
    obtain ⟨hSt, hLt, hIt⟩ := OMA.P_mo_241917.ode_uniqueness ht hrlam hS_c hI_c hL_c
      (fun σ hσ => (hderivs σ hσ).1) (fun σ hσ => (hderivs σ hσ).2.1)
      (fun σ hσ => (hderivs σ hσ).2.2)
    obtain ⟨hS0c, hI0c, hL0c⟩ := hic c hc
    have hct : c + t = a := sub_add_cancel a t
    simp only [hct, add_zero, hS0c, hI0c, hL0c] at hSt hLt hIt
    have hnot : ¬ a ≤ t := not_le.mpr hta
    have hS_eq : S a t = solS lam S0 a t := by
      simpa [solS, hnot, c] using hSt
    have hL_eq : L a t = solL lam η r S0 I0 L0 a t := by
      simpa [solL, hnot, c] using hLt
    have hI_eq : I a t = solI lam η r S0 I0 L0 a t := by
      rw [hIt, hS_eq, hL_eq]
      simp [solI, hnot, c]
    exact ⟨hS_eq, hI_eq, hL_eq⟩

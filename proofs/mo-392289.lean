import OMAStatements.S_mo_392289

/-!
# Unboundedness of the singular logarithmic Hilbert-type operator on H^s(ℝ)

For `m ≥ 1` and `s > 0`, we refute boundedness of the singular convolution operator
`T_m` on `H^s(ℝ)` by testing on a dilated bump function `f_a(x) = φ(x / a)` supported
in `[a, 2a]` (`a ≥ 1`), paired against a dilated bump `χ_a(x) = χ(x / a)` supported in
`[-2a, -a]`. On `[-2a, -a]`, `T_m f_a(x)` avoids the singularity at `0`, equals a
constant-sign integral of magnitude `≳ (log (2a))^m`, whereas `‖f_a‖_{H^s} = O(√a)`
and duality with `besselPotential (-s)` bounds `|∫ χ_a T_m f_a| ≤ √a · ‖χ‖_{L²} · ‖T_m f_a‖_{H^s}`.
Dividing by `a` gives `(log (2a))^m = O(1)` as `a → ∞`, contradiction.
-/

namespace OMA.P_mo_392289

open MeasureTheory TemperedDistribution FourierTransform
open scoped SchwartzMap Topology

noncomputable def scaleCLE (a : ℝ) (ha : 0 < a) : ℝ ≃L[ℝ] ℝ where
  toFun x := a⁻¹ * x
  invFun x := a * x
  map_add' x y := mul_add a⁻¹ x y
  map_smul' c x := by simp [smul_eq_mul]; ring
  left_inv x := by simp [ha.ne']
  right_inv x := by simp [ha.ne']
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

noncomputable def conjSchwartz (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) ψ

@[simp]
lemma conjSchwartz_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    conjSchwartz ψ x = starRingEnd ℂ (ψ x) := rfl

lemma hasTemperateGrowth_besselWeight (r : ℝ) :
    Function.HasTemperateGrowth (fun x : ℝ => (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ r)

lemma smulLeftCLM_bessel_apply (r : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => (((1 + ‖y‖ ^ 2) ^ r : ℝ) : ℂ)) ψ x =
      (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ) * ψ x := by
  dsimp only [SchwartzMap.smulLeftCLM]
  rw [dif_pos (hasTemperateGrowth_besselWeight r)]
  rfl

lemma lp_toTemperedDistribution_sub (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ((f - g : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) = (f : 𝓢'(ℝ, ℂ)) - (g : 𝓢'(ℝ, ℂ)) := by
  ext ψ
  simp only [sub_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
  have hint_f : Integrable (fun x => ψ x * f x) volume :=
    (ψ.memLp 2 volume).integrable_mul (Lp.memLp f)
  have hint_g : Integrable (fun x => ψ x * g x) volume :=
    (ψ.memLp 2 volume).integrable_mul (Lp.memLp g)
  calc
    ∫ x, ψ x * (f - g : Lp ℂ 2 volume) x
        = ∫ x, (ψ x * f x - ψ x * g x) := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub f g] with x hx
          rw [hx, Pi.sub_apply, mul_sub]
    _ = (∫ x, ψ x * f x) - ∫ x, ψ x * g x := integral_sub hint_f hint_g

lemma lp_toTemperedDistribution_injective :
    Function.Injective (Lp.toTemperedDistribution : Lp ℂ 2 (volume : Measure ℝ) → 𝓢'(ℝ, ℂ)) := by
  suffices hzero : ∀ u : Lp ℂ 2 (volume : Measure ℝ), (u : 𝓢'(ℝ, ℂ)) = 0 → u = 0 by
    intro f g hfg
    have hdiff : ((f - g : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) = 0 := by
      rw [lp_toTemperedDistribution_sub, hfg, sub_self]
    exact sub_eq_zero.mp (hzero (f - g) hdiff)
  intro u hu
  have hinner : ∀ ψ : 𝓢(ℝ, ℂ), inner ℂ (SchwartzMap.toLpCLM ℝ ℂ 2 volume ψ) u = 0 := by
    intro ψ
    rw [L2.inner_def]
    have h_ae : (fun a => inner ℂ ((SchwartzMap.toLpCLM ℝ ℂ 2 volume ψ) a) (u a)) =ᵐ[volume]
        fun a => (conjSchwartz ψ) a * u a := by
      have hfn : ((SchwartzMap.toLpCLM ℝ ℂ 2 volume ψ : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] ⇑ψ := by
        simpa [SchwartzMap.toLpCLM_apply] using SchwartzMap.coeFn_toLp ψ 2 volume
      filter_upwards [hfn] with a ha
      rw [ha, RCLike.inner_apply, conjSchwartz_apply, mul_comm]
    rw [integral_congr_ae h_ae]
    have h_eval := congrArg (fun T : 𝓢'(ℝ, ℂ) => T (conjSchwartz ψ)) hu
    simpa [Lp.toTemperedDistribution_apply] using h_eval
  let F : Lp ℂ 2 (volume : Measure ℝ) → ℂ := fun x => inner ℂ x u
  have hF_cont : Continuous F := continuous_id.inner continuous_const
  have h_dense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have h_all : ∀ x : Lp ℂ 2 (volume : Measure ℝ), F x = 0 := by
    have hsub : Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) ⊆ F ⁻¹' ({0} : Set ℂ) := by
      rintro _ ⟨ψ, rfl⟩
      exact hinner ψ
    have hcl := (isClosed_singleton.preimage hF_cont).closure_subset_iff.mpr hsub
    rw [h_dense.closure_eq] at hcl
    intro x
    exact hcl (Set.mem_univ x)
  have hself : inner ℂ u u = 0 := h_all u
  have hsq_real : ‖u‖ ^ 2 = 0 := by
    have h := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u)
    rw [hself] at h
    norm_cast at h
    exact h.symm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_real)

lemma schwartz_toTempered_eq_toLp (f : 𝓢(ℝ, ℂ)) :
    (f : 𝓢'(ℝ, ℂ)) = ((f.toLp 2 (volume : Measure ℝ) : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) := by
  ext g
  rw [SchwartzMap.coe_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp f 2 volume] with x hx
  rw [hx]

lemma besselPotential_apply_schwartz (r : ℝ) (T : 𝓢'(ℝ, ℂ)) (ψ : 𝓢(ℝ, ℂ)) :
    besselPotential ℝ ℂ r T ψ =
      T (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) (𝓕⁻ ψ))) := by
  change (𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ
      (fun x : ℝ => (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) (𝓕 T))) ψ = _
  rw [fourierInv_apply]
  change (𝓕 T)
      (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) (𝓕⁻ ψ)) = _
  rw [TemperedDistribution.fourier_apply]

lemma schwartz_integral_fourierInv_mul_eq (ψ h : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, ψ x * (𝓕⁻ h) x = ∫ ξ : ℝ, (𝓕⁻ ψ) ξ * h ξ := by
  have heq := SchwartzMap.integral_fourier_mul_eq (𝓕⁻ ψ) (𝓕⁻ h)
  simpa [fourier_fourierInv_eq] using heq

lemma besselPotential_schwartz_eq (s : ℝ) (f : 𝓢(ℝ, ℂ)) :
    let μ : ℝ → ℂ := fun ξ => (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
    let w : 𝓢(ℝ, ℂ) := 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ μ (𝓕 f))
    besselPotential ℝ ℂ s (f : 𝓢'(ℝ, ℂ)) = (w : 𝓢'(ℝ, ℂ)) := by
  intro μ w
  ext ψ
  rw [besselPotential_apply_schwartz s (f : 𝓢'(ℝ, ℂ)) ψ]
  rw [SchwartzMap.coe_apply, SchwartzMap.coe_apply]
  simp only [smul_eq_mul]
  rw [SchwartzMap.integral_fourier_mul_eq]
  have h_comm : ∫ ξ : ℝ, (SchwartzMap.smulLeftCLM ℂ μ (𝓕⁻ ψ)) ξ * (𝓕 f) ξ =
      ∫ ξ : ℝ, (𝓕⁻ ψ) ξ * (SchwartzMap.smulLeftCLM ℂ μ (𝓕 f)) ξ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only [μ]
    rw [smulLeftCLM_bessel_apply, smulLeftCLM_bessel_apply]
    ring
  rw [h_comm, ← schwartz_integral_fourierInv_mul_eq ψ (SchwartzMap.smulLeftCLM ℂ μ (𝓕 f))]

lemma pow_ge_self (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : 1 ≤ t) : t ≤ t ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 1 ≤ t ^ (k + 1) := le_trans ht ih
    rw [pow_succ]
    exact le_mul_of_one_le_left (by linarith) hk

lemma schwartz_integrable_norm_sq (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ => ‖f x‖ ^ 2) volume := by
  have h := Complex.reCLM.integrable_comp
    ((f.memLp 2 volume).integrable_mul ((conjSchwartz f).memLp 2 volume))
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  change (f x * starRingEnd ℂ (f x)).re = ‖f x‖ ^ 2
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma lp_toLp_norm_sq (f : 𝓢(ℝ, ℂ)) :
    ‖f.toLp 2 (volume : Measure ℝ)‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have h1 := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f.toLp 2 (volume : Measure ℝ)))
  rw [L2.inner_def] at h1
  have h_ae : (fun x : ℝ => inner ℂ ((f.toLp 2 (volume : Measure ℝ)) x)
      ((f.toLp 2 (volume : Measure ℝ)) x)) =ᵐ[volume] fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [SchwartzMap.coeFn_toLp f 2 volume] with x hx
    rw [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [integral_congr_ae h_ae] at h1
  have hint : Integrable (fun x : ℝ => ‖f x‖ ^ 2) volume := schwartz_integrable_norm_sq f
  have h_re : (∫ x : ℝ, ((‖f x‖ ^ 2 : ℝ) : ℂ)).re = ∫ x : ℝ, ‖f x‖ ^ 2 := by
    change Complex.reCLM (∫ x : ℝ, Complex.ofRealCLM (‖f x‖ ^ 2)) = ∫ x : ℝ, ‖f x‖ ^ 2
    rw [← Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint)]
    rfl
  rw [h_re] at h1
  norm_cast at h1
  exact h1.symm

lemma fourier_scale_apply (φ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 0 < a) (ξ : ℝ) :
    (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE a ha) φ)) ξ =
      (a : ℂ) * (𝓕 φ) (a * ξ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, SchwartzMap.fourier_coe, Real.fourier_eq]
  have h := Measure.integral_comp_mul_left
    (fun u : ℝ => Real.fourierChar (-inner ℝ u (a * ξ)) • φ u) a⁻¹
  rw [inv_inv, abs_of_pos ha, Complex.real_smul] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, scaleCLE,
    ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk]
  have h_inner : inner ℝ (a⁻¹ * x) (a * ξ) = inner ℝ x ξ := by
    change (a * ξ) * (a⁻¹ * x) = ξ * x
    field_simp [ha.ne']
  rw [h_inner]
  rfl

noncomputable def bumpPhi : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

noncomputable def bumpChi : ContDiffBump (-3 / 2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

noncomputable def phiSchwartz : 𝓢(ℝ, ℂ) :=
  (bumpPhi.hasCompactSupport.comp_left rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bumpPhi.contDiff)

noncomputable def chiSchwartz : 𝓢(ℝ, ℂ) :=
  (bumpChi.hasCompactSupport.comp_left rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bumpChi.contDiff)

lemma phiSchwartz_apply (x : ℝ) : phiSchwartz x = (bumpPhi x : ℂ) := rfl

lemma chiSchwartz_apply (x : ℝ) : chiSchwartz x = (bumpChi x : ℂ) := rfl

lemma phiSchwartz_supp (x : ℝ) (hx : phiSchwartz x ≠ 0) : x ∈ Set.Ioo (1 : ℝ) 2 := by
  have hx' : bumpPhi x ≠ 0 := fun h0 => hx (by simp [phiSchwartz_apply, h0])
  have hsupp : x ∈ Function.support bumpPhi := hx'
  rw [bumpPhi.support_eq] at hsupp
  have hr : bumpPhi.rOut = 1 / 2 := rfl
  rw [hr, Metric.mem_ball, Real.dist_eq, abs_lt] at hsupp
  exact ⟨by linarith, by linarith⟩

lemma chiSchwartz_supp (x : ℝ) (hx : chiSchwartz x ≠ 0) : x ∈ Set.Ioo (-2 : ℝ) (-1) := by
  have hx' : bumpChi x ≠ 0 := fun h0 => hx (by simp [chiSchwartz_apply, h0])
  have hsupp : x ∈ Function.support bumpChi := hx'
  rw [bumpChi.support_eq] at hsupp
  have hr : bumpChi.rOut = 1 / 2 := rfl
  rw [hr, Metric.mem_ball, Real.dist_eq, abs_lt] at hsupp
  exact ⟨by linarith, by linarith⟩

lemma integral_bumpPhi_pos : 0 < ∫ x : ℝ, bumpPhi x := by
  have hint_b : Integrable (fun x => bumpPhi x) volume :=
    bumpPhi.continuous.integrable_of_hasCompactSupport bumpPhi.hasCompactSupport
  have h_le1 : ∫ x in Set.Icc (5 / 4 : ℝ) (7 / 4), bumpPhi x ≤ ∫ x : ℝ, bumpPhi x :=
    setIntegral_le_integral hint_b (Filter.Eventually.of_forall fun _ => bumpPhi.nonneg)
  have h_le2 : ∫ x in Set.Icc (5 / 4 : ℝ) (7 / 4), (1 : ℝ) ≤
      ∫ x in Set.Icc (5 / 4 : ℝ) (7 / 4), bumpPhi x := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint_b.integrableOn measurableSet_Icc fun x hx => ?_
    have hcb : x ∈ Metric.closedBall (3 / 2 : ℝ) (1 / 4) := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [bumpPhi.one_of_mem_closedBall hcb]
  have h_area : ∫ x in Set.Icc (5 / 4 : ℝ) (7 / 4), (1 : ℝ) = 1 / 2 := by
    simp; norm_num
  linarith

lemma integral_bumpChi_pos : 0 < ∫ x : ℝ, bumpChi x := by
  have hint_c : Integrable (fun x => bumpChi x) volume :=
    bumpChi.continuous.integrable_of_hasCompactSupport bumpChi.hasCompactSupport
  have h_le1 : ∫ x in Set.Icc (-7 / 4 : ℝ) (-5 / 4), bumpChi x ≤ ∫ x : ℝ, bumpChi x :=
    setIntegral_le_integral hint_c (Filter.Eventually.of_forall fun _ => bumpChi.nonneg)
  have h_le2 : ∫ x in Set.Icc (-7 / 4 : ℝ) (-5 / 4), (1 : ℝ) ≤
      ∫ x in Set.Icc (-7 / 4 : ℝ) (-5 / 4), bumpChi x := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint_c.integrableOn measurableSet_Icc fun x hx => ?_
    have hcb : x ∈ Metric.closedBall (-3 / 2 : ℝ) (1 / 4) := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [bumpChi.one_of_mem_closedBall hcb]
  have h_area : ∫ x in Set.Icc (-7 / 4 : ℝ) (-5 / 4), (1 : ℝ) = 1 / 2 := by
    simp; norm_num
  linarith

lemma bessel_fs_sq_bound (s a : ℝ) (hs : 0 < s) (ha : 1 ≤ a) (f_s : Lp ℂ 2 (volume : Measure ℝ))
    (hfs_eq : besselPotential ℝ ℂ s
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE a (by linarith)) phiSchwartz :
          𝓢(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) = (f_s : 𝓢'(ℝ, ℂ))) :
    ‖f_s‖ ^ 2 ≤ a *
      ∫ η : ℝ, ‖(SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ => (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        (𝓕 phiSchwartz)) η‖ ^ 2 := by
  have ha_pos : 0 < a := by linarith
  let fa := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE a ha_pos) phiSchwartz
  let μ_pos : ℝ → ℂ := fun ξ => (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  let wa : 𝓢(ℝ, ℂ) := 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ μ_pos (𝓕 fa))
  have hfs_wa : f_s = wa.toLp 2 (volume : Measure ℝ) := by
    apply lp_toTemperedDistribution_injective
    rw [← schwartz_toTempered_eq_toLp wa, ← hfs_eq]
    exact besselPotential_schwartz_eq s fa
  rw [hfs_wa, lp_toLp_norm_sq wa, ← SchwartzMap.integral_norm_sq_fourier wa]
  have hwa_ft : 𝓕 wa = SchwartzMap.smulLeftCLM ℂ μ_pos (𝓕 fa) := fourier_fourierInv_eq _
  rw [hwa_ft]
  have h_integrand : (fun ξ : ℝ => ‖(SchwartzMap.smulLeftCLM ℂ μ_pos (𝓕 fa)) ξ‖ ^ 2) =
      fun ξ => a ^ 2 * ((1 + ξ ^ 2) ^ s * ‖(𝓕 phiSchwartz) (a * ξ)‖ ^ 2) := by
    ext ξ
    dsimp only [μ_pos]
    rw [smulLeftCLM_bessel_apply, fourier_scale_apply phiSchwartz a ha_pos ξ]
    rw [norm_mul, norm_mul]
    have h_pos1 : 0 ≤ 1 + ‖ξ‖ ^ 2 := by positivity
    have h_norm_μ : ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)‖ = (1 + ξ ^ 2) ^ (s / 2) := by
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have h_norm_a : ‖(a : ℂ)‖ = a := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos]
    rw [h_norm_μ, h_norm_a]
    have h_sq_rpow : ((1 + ξ ^ 2) ^ (s / 2)) ^ 2 = (1 + ξ ^ 2) ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [mul_pow, mul_pow, h_sq_rpow]
    ring
  rw [h_integrand, integral_const_mul]
  have h_sub := Measure.integral_comp_mul_left
    (fun η : ℝ => (1 + (a⁻¹ * η) ^ 2) ^ s * ‖(𝓕 phiSchwartz) η‖ ^ 2) a
  rw [abs_of_pos (inv_pos.mpr ha_pos), smul_eq_mul] at h_sub
  have h_eq_var : (∫ ξ : ℝ, (1 + ξ ^ 2) ^ s * ‖(𝓕 phiSchwartz) (a * ξ)‖ ^ 2) =
      a⁻¹ * ∫ η : ℝ, (1 + (a⁻¹ * η) ^ 2) ^ s * ‖(𝓕 phiSchwartz) η‖ ^ 2 := by
    simpa [← mul_assoc, inv_mul_cancel₀ ha_pos.ne'] using h_sub
  rw [h_eq_var]
  have h_pointwise : ∀ η : ℝ,
      (1 + (a⁻¹ * η) ^ 2) ^ s * ‖(𝓕 phiSchwartz) η‖ ^ 2 ≤
        ‖(SchwartzMap.smulLeftCLM ℂ μ_pos (𝓕 phiSchwartz)) η‖ ^ 2 := by
    intro η
    dsimp only [μ_pos]
    rw [smulLeftCLM_bessel_apply, norm_mul]
    have h_norm_μ : ‖(((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)‖ = (1 + η ^ 2) ^ (s / 2) := by
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    rw [h_norm_μ, mul_pow ((1 + η ^ 2) ^ (s / 2)), ← Real.rpow_natCast ((1 + η ^ 2) ^ (s / 2)),
      ← Real.rpow_mul (by positivity)]
    have hs_eq : s / 2 * ((2 : ℕ) : ℝ) = s := by norm_num
    rw [hs_eq]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine Real.rpow_le_rpow (by positivity) ?_ hs.le
    have hinv : (a⁻¹) ^ 2 ≤ 1 := by
      have : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
      nlinarith [inv_nonneg.mpr ha_pos.le]
    have h_mul : (a⁻¹ * η) ^ 2 = (a⁻¹) ^ 2 * η ^ 2 := by ring
    rw [h_mul]
    nlinarith [sq_nonneg η]
  have hint_R : Integrable (fun η : ℝ => ‖(SchwartzMap.smulLeftCLM ℂ μ_pos (𝓕 phiSchwartz)) η‖ ^ 2) volume :=
    schwartz_integrable_norm_sq (SchwartzMap.smulLeftCLM ℂ μ_pos (𝓕 phiSchwartz))
  have hint_L : Integrable (fun η : ℝ => (1 + (a⁻¹ * η) ^ 2) ^ s * ‖(𝓕 phiSchwartz) η‖ ^ 2) volume := by
    refine hint_R.mono' (Measurable.aestronglyMeasurable (by measurability)) ?_
    filter_upwards with η
    rw [Real.norm_of_nonneg (by positivity)]
    exact h_pointwise η
  have h_int_le := integral_mono hint_L hint_R h_pointwise
  calc
    a ^ 2 * (a⁻¹ * ∫ η : ℝ, (1 + (a⁻¹ * η) ^ 2) ^ s * ‖(𝓕 phiSchwartz) η‖ ^ 2)
        = a * ∫ η : ℝ, (1 + (a⁻¹ * η) ^ 2) ^ s * ‖(𝓕 phiSchwartz) η‖ ^ 2 := by
          field_simp [ha_pos.ne']
    _ ≤ a * ∫ η : ℝ, ‖(SchwartzMap.smulLeftCLM ℂ μ_pos (𝓕 phiSchwartz)) η‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h_int_le ha_pos.le

lemma bessel_pairing_upper (s a : ℝ) (hs : 0 < s) (ha : 1 ≤ a) (g g_s : Lp ℂ 2 (volume : Measure ℝ))
    (hgs_eq : besselPotential ℝ ℂ s (g : 𝓢'(ℝ, ℂ)) = (g_s : 𝓢'(ℝ, ℂ))) :
    let χa := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE a (by linarith)) chiSchwartz
    ‖∫ x : ℝ, χa x * g x‖ ≤ Real.sqrt (a * ∫ x : ℝ, ‖chiSchwartz x‖ ^ 2) * ‖g_s‖ := by
  have ha_pos : 0 < a := by linarith
  intro χa
  let μ_neg : ℝ → ℂ := fun ξ => (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)
  let ua : 𝓢(ℝ, ℂ) := 𝓕 (SchwartzMap.smulLeftCLM ℂ μ_neg (𝓕⁻ χa))
  have h_pair_eq : ∫ x : ℝ, χa x * g x = ∫ x : ℝ, ua x * g_s x := by
    have h1 : (g : 𝓢'(ℝ, ℂ)) = besselPotential ℝ ℂ (-s) (g_s : 𝓢'(ℝ, ℂ)) :=
      ((besselPotential_neg_apply_eq_iff s (g_s : 𝓢'(ℝ, ℂ)) (g : 𝓢'(ℝ, ℂ))).mpr hgs_eq).symm
    have h_eval := congrArg (fun T : 𝓢'(ℝ, ℂ) => T χa) h1
    rw [Lp.toTemperedDistribution_apply] at h_eval
    rw [besselPotential_apply_schwartz (-s) (g_s : 𝓢'(ℝ, ℂ)) χa] at h_eval
    have hneg_eq : (-s) / 2 = -s / 2 := by ring
    simpa [Lp.toTemperedDistribution_apply, ua, μ_neg, hneg_eq] using h_eval
  have hua_L2 : ∫ x : ℝ, ‖ua x‖ ^ 2 ≤ a * ∫ x : ℝ, ‖chiSchwartz x‖ ^ 2 := by
    have hsq : ∫ x : ℝ, ‖ua x‖ ^ 2 = ∫ ξ : ℝ, ‖(𝓕⁻ ua) ξ‖ ^ 2 := by
      have h := SchwartzMap.integral_norm_sq_fourier (𝓕⁻ ua)
      rw [fourier_fourierInv_eq] at h
      exact h
    rw [hsq]
    have hua_inv : 𝓕⁻ ua = SchwartzMap.smulLeftCLM ℂ μ_neg (𝓕⁻ χa) := fourierInv_fourier_eq _
    rw [hua_inv]
    have hint_R : Integrable (fun ξ : ℝ => ‖(𝓕⁻ χa) ξ‖ ^ 2) volume :=
      schwartz_integrable_norm_sq (𝓕⁻ χa)
    have hint_L : Integrable (fun ξ : ℝ => ‖(SchwartzMap.smulLeftCLM ℂ μ_neg (𝓕⁻ χa)) ξ‖ ^ 2) volume :=
      schwartz_integrable_norm_sq (SchwartzMap.smulLeftCLM ℂ μ_neg (𝓕⁻ χa))
    have h_pt : ∀ ξ : ℝ, ‖(SchwartzMap.smulLeftCLM ℂ μ_neg (𝓕⁻ χa)) ξ‖ ^ 2 ≤ ‖(𝓕⁻ χa) ξ‖ ^ 2 := by
      intro ξ
      dsimp only [μ_neg]
      rw [smulLeftCLM_bessel_apply, norm_mul, mul_pow]
      have h_norm_μ : ‖(((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)‖ ≤ 1 := by
        simp only [Complex.norm_real, Real.norm_eq_abs]
        have h1 : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
        have h_rpow : (1 + ‖ξ‖ ^ 2) ^ (-s / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
        rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact h_rpow
      have h_sq : ‖(((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)]
      simpa using mul_le_mul_of_nonneg_right h_sq (sq_nonneg _)
    have h_le1 := integral_mono hint_L hint_R h_pt
    have h_norm_χa : ∫ ξ : ℝ, ‖(𝓕⁻ χa) ξ‖ ^ 2 = ∫ x : ℝ, ‖χa x‖ ^ 2 := by
      have h := SchwartzMap.integral_norm_sq_fourier (𝓕⁻ χa)
      rw [fourier_fourierInv_eq] at h
      exact h.symm
    rw [h_norm_χa] at h_le1
    have h_scale := Measure.integral_comp_mul_left (fun u : ℝ => ‖chiSchwartz u‖ ^ 2) a⁻¹
    rw [inv_inv, abs_of_pos ha_pos, smul_eq_mul] at h_scale
    have h_eq_χa : (∫ x : ℝ, ‖χa x‖ ^ 2) = a * ∫ u : ℝ, ‖chiSchwartz u‖ ^ 2 := by
      simpa [χa, scaleCLE] using h_scale
    linarith
  rw [h_pair_eq]
  let ua_conj := conjSchwartz ua
  let ua_Lp : Lp ℂ 2 (volume : Measure ℝ) := ua_conj.toLp 2 volume
  have h_in : inner ℂ ua_Lp g_s = ∫ x : ℝ, ua x * g_s x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp ua_conj 2 volume] with x hx
    rw [hx, RCLike.inner_apply, conjSchwartz_apply]
    simp [mul_comm]
  rw [← h_in]
  refine (norm_inner_le_norm ua_Lp g_s).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h_norm_ua : ‖ua_Lp‖ ^ 2 = ∫ x : ℝ, ‖ua x‖ ^ 2 := by
    rw [lp_toLp_norm_sq ua_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [ua_conj]
  rw [← Real.sqrt_sq (norm_nonneg ua_Lp), h_norm_ua]
  exact Real.sqrt_le_sqrt hua_L2

lemma tmIntegral_lower (m : ℕ) (a : ℝ) (ha : 1 ≤ a) (g : Lp ℂ 2 (volume : Measure ℝ))
    (hg_tend : ∀ᵐ x ∂volume, Filter.Tendsto
      (OMA.S_mo_392289.tmIntegral m
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE a (by linarith)) phiSchwartz) x)
      (𝓝[>] 0) (𝓝 (g x))) :
    let χa := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE a (by linarith)) chiSchwartz
    a * (Real.log (2 * a)) ^ m * ((∫ u : ℝ, bumpPhi u) * (∫ u : ℝ, bumpChi u) / 4) ≤
      ‖∫ x : ℝ, χa x * g x‖ := by
  have ha_pos : 0 < a := by linarith
  intro χa
  let fa := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE a ha_pos) phiSchwartz
  have h_fa_re : ∀ z : ℝ, fa z = (bumpPhi (a⁻¹ * z) : ℂ) := fun _ => rfl
  have h_χa_re : ∀ x : ℝ, χa x = (bumpChi (a⁻¹ * x) : ℂ) := fun _ => rfl
  have h_supp_y : ∀ x ∈ Set.Icc (-2 * a) (-a), ∀ y : ℝ,
      fa (x - y) ≠ 0 → y ∈ Set.Icc (-4 * a) (-2 * a) := by
    intro x hx y hy
    have hmem := phiSchwartz_supp (a⁻¹ * (x - y)) hy
    have hxz1 : a < x - y := by
      have h1 := mul_lt_mul_of_pos_left hmem.1 ha_pos
      rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul, mul_one] at h1
      exact h1
    have hxz2 : x - y < 2 * a := by
      have h2 := mul_lt_mul_of_pos_left hmem.2 ha_pos
      rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul] at h2
      linarith
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint_pv : ∀ x ∈ Set.Icc (-2 * a) (-a),
      Integrable (fun y : ℝ => fa (x - y) * OMA.S_mo_392289.pvKernel m y) volume := by
    intro x hx
    let F := fun y : ℝ => fa (x - y) * OMA.S_mo_392289.pvKernel m y
    have hcont : ContinuousOn F (Set.Icc (-4 * a) (-2 * a)) := by
      change ContinuousOn (fun y : ℝ => fa (x - y) * (((Real.log |y|) ^ m / y : ℝ) : ℂ))
        (Set.Icc (-4 * a) (-2 * a))
      refine ContinuousOn.mul ?_ ?_
      · exact (fa.continuous.comp (continuous_const.sub continuous_id)).continuousOn
      · refine Complex.continuous_ofReal.comp_continuousOn ?_
        refine ContinuousOn.div ?_ continuousOn_id fun y hy => by linarith [hy.2]
        refine ContinuousOn.pow ?_ m
        refine Real.continuousOn_log.comp continuous_abs.continuousOn fun y hy => ?_
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, abs_ne_zero]
        linarith [hy.2]
    have h_ind : F = (Set.Icc (-4 * a) (-2 * a)).indicator F := by
      ext y
      by_cases hy : y ∈ Set.Icc (-4 * a) (-2 * a)
      · rw [Set.indicator_of_mem hy]
      · simp only [Set.indicator_of_notMem hy]
        have hfa0 : fa (x - y) = 0 := by
          by_contra hne
          exact hy (h_supp_y x hx y hne)
        simp [F, hfa0]
    change Integrable F volume
    rw [h_ind]
    exact (integrable_indicator_iff measurableSet_Icc).mpr hcont.integrableOn_Icc
  have h_exact_conv : ∀ x ∈ Set.Icc (-2 * a) (-a), ∀ ε ∈ Set.Ioc (0 : ℝ) a,
      OMA.S_mo_392289.tmIntegral m fa x ε = ∫ y : ℝ, fa (x - y) * OMA.S_mo_392289.pvKernel m y := by
    intro x hx ε hε
    unfold OMA.S_mo_392289.tmIntegral
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [Set.mem_ofPred_eq, not_le] at hy
    have hfa0 : fa (x - y) = 0 := by
      by_contra hne
      have hy_mem := h_supp_y x hx y hne
      have hy_abs : 2 * a ≤ |y| := by
        rw [abs_of_neg (by linarith [hy_mem.2])]; linarith [hy_mem.2]
      linarith [hε.2]
    simp [hfa0]
  have hg_ae : ∀ᵐ x ∂volume, x ∈ Set.Icc (-2 * a) (-a) →
      g x = ∫ y : ℝ, fa (x - y) * OMA.S_mo_392289.pvKernel m y := by
    filter_upwards [hg_tend] with x hx_tend hx_mem
    have h_const : Filter.Tendsto (OMA.S_mo_392289.tmIntegral m fa x) (𝓝[>] 0)
        (𝓝 (∫ y : ℝ, fa (x - y) * OMA.S_mo_392289.pvKernel m y)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ha_pos] with ε hε
      exact (h_exact_conv x hx_mem ε ⟨hε.1, hε.2.le⟩).symm
    exact tendsto_nhds_unique hx_tend h_const
  have h_point_bound : ∀ x ∈ Set.Icc (-2 * a) (-a),
      (Real.log (2 * a)) ^ m * (∫ u : ℝ, bumpPhi u) / 4 ≤
        -(∫ y : ℝ, fa (x - y) * OMA.S_mo_392289.pvKernel m y).re := by
    intro x hx
    have hint_x := hint_pv x hx
    have h_re_eq : (fun y : ℝ => Complex.reCLM (fa (x - y) * OMA.S_mo_392289.pvKernel m y)) =
        fun y : ℝ => bumpPhi (a⁻¹ * (x - y)) * ((Real.log |y|) ^ m / y) := by
      ext y
      change ((bumpPhi (a⁻¹ * (x - y)) : ℂ) * (((Real.log |y|) ^ m / y : ℝ) : ℂ)).re =
        bumpPhi (a⁻¹ * (x - y)) * ((Real.log |y|) ^ m / y)
      norm_cast
    have h_re_int : (∫ y : ℝ, fa (x - y) * OMA.S_mo_392289.pvKernel m y).re =
        ∫ y : ℝ, bumpPhi (a⁻¹ * (x - y)) * ((Real.log |y|) ^ m / y) := by
      rw [← h_re_eq]
      exact (Complex.reCLM.integral_comp_comm hint_x).symm
    rw [h_re_int, ← integral_neg]
    have hint_re : Integrable (fun y : ℝ => -(bumpPhi (a⁻¹ * (x - y)) * ((Real.log |y|) ^ m / y))) volume := by
      refine (Complex.reCLM.integrable_comp hint_x).neg.congr (Filter.Eventually.of_forall fun y => ?_)
      change -(Complex.reCLM (fa (x - y) * OMA.S_mo_392289.pvKernel m y)) = _
      rw [congrFun h_re_eq y]
    have hint_phi : Integrable (fun y : ℝ => ((Real.log (2 * a)) ^ m / (4 * a)) * bumpPhi (a⁻¹ * (x - y))) volume := by
      have h0 : Integrable (fun y : ℝ => bumpPhi (a⁻¹ * y)) volume := by
        have hb : Integrable (fun y : ℝ => bumpPhi y) volume :=
          bumpPhi.continuous.integrable_of_hasCompactSupport bumpPhi.hasCompactSupport
        exact hb.comp_mul_left' (inv_ne_zero ha_pos.ne')
      have h1 : Integrable (fun y : ℝ => bumpPhi (a⁻¹ * (x - y))) volume := by
        have := h0.comp_sub_left x
        simpa using this
      exact h1.const_mul _
    have h_pt : ∀ y : ℝ, ((Real.log (2 * a)) ^ m / (4 * a)) * bumpPhi (a⁻¹ * (x - y)) ≤
        -(bumpPhi (a⁻¹ * (x - y)) * ((Real.log |y|) ^ m / y)) := by
      intro y
      by_cases hy : y ∈ Set.Icc (-4 * a) (-2 * a)
      · have hy_abs : 2 * a ≤ |y| := by
          rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]
        have hlog : Real.log (2 * a) ≤ Real.log |y| :=
          Real.log_le_log (by linarith) hy_abs
        have hlog_nn : 0 ≤ Real.log (2 * a) := Real.log_nonneg (by linarith)
        have hpow : (Real.log (2 * a)) ^ m ≤ (Real.log |y|) ^ m :=
          pow_le_pow_left₀ hlog_nn hlog m
        have hy_neg_le : -y ≤ 4 * a := by linarith [hy.1]
        have hy_neg_pos : 0 < -y := by linarith [hy.2]
        have h_div : (Real.log (2 * a)) ^ m / (4 * a) ≤ (Real.log |y|) ^ m / (-y) := by
          calc
            (Real.log (2 * a)) ^ m / (4 * a)
                ≤ (Real.log |y|) ^ m / (4 * a) :=
                  div_le_div_of_nonneg_right hpow (by linarith)
            _ ≤ (Real.log |y|) ^ m / (-y) :=
                  div_le_div_of_nonneg_left (pow_nonneg (hlog_nn.trans hlog) m) hy_neg_pos hy_neg_le
        have h_rhs : -(bumpPhi (a⁻¹ * (x - y)) * ((Real.log |y|) ^ m / y)) =
            ((Real.log |y|) ^ m / (-y)) * bumpPhi (a⁻¹ * (x - y)) := by
          ring
        rw [h_rhs]
        exact mul_le_mul_of_nonneg_right h_div bumpPhi.nonneg
      · have h0 : bumpPhi (a⁻¹ * (x - y)) = 0 := by
          by_contra hne
          have hfa_ne : fa (x - y) ≠ 0 := by simp [fa, phiSchwartz_apply, scaleCLE, hne]
          exact hy (h_supp_y x hx y hfa_ne)
        simp [h0]
    have h_mono := integral_mono hint_phi hint_re h_pt
    have h_scale_phi : ∫ y : ℝ, bumpPhi (a⁻¹ * (x - y)) = a * ∫ u : ℝ, bumpPhi u := by
      have hs1 : ∫ y : ℝ, bumpPhi (a⁻¹ * (x - y)) = ∫ z : ℝ, bumpPhi (a⁻¹ * z) := by
        have h := integral_sub_left_eq_self (fun z => bumpPhi (a⁻¹ * z)) volume x
        simpa using h
      rw [hs1]
      have hs2 := Measure.integral_comp_mul_left (fun u : ℝ => bumpPhi u) a⁻¹
      rw [inv_inv, abs_of_pos ha_pos, smul_eq_mul] at hs2
      exact hs2
    rw [integral_const_mul, h_scale_phi] at h_mono
    have h_simp : (Real.log (2 * a)) ^ m / (4 * a) * (a * ∫ u : ℝ, bumpPhi u) =
        (Real.log (2 * a)) ^ m * (∫ u : ℝ, bumpPhi u) / 4 := by
      field_simp [ha_pos.ne']
    linarith
  -- Now integrate against χa
  have hχa_supp : ∀ x : ℝ, χa x ≠ 0 → x ∈ Set.Icc (-2 * a) (-a) := by
    intro x hx
    have hmem := chiSchwartz_supp (a⁻¹ * x) hx
    have hx1 : -2 * a < x := by
      have h1 := mul_lt_mul_of_pos_left hmem.1 ha_pos
      rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul] at h1
      linarith
    have hx2 : x < -a := by
      have h2 := mul_lt_mul_of_pos_left hmem.2 ha_pos
      rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul] at h2
      linarith
    exact ⟨hx1.le, hx2.le⟩
  have hint_prod : Integrable (fun x : ℝ => χa x * g x) volume :=
    (χa.memLp 2 volume).integrable_mul (Lp.memLp g)
  have h_re_pair : -(∫ x : ℝ, χa x * g x).re =
      ∫ x : ℝ, -(χa x * g x).re := by
    have h := (Complex.reCLM.integral_comp_comm hint_prod).symm
    simp only [Complex.reCLM_apply] at h
    rw [h, ← integral_neg]
  have hint_re_pair : Integrable (fun x : ℝ => -(χa x * g x).re) volume :=
    (Complex.reCLM.integrable_comp hint_prod).neg
  have h_ae_prod : (fun x : ℝ => -(χa x * g x).re) =ᵐ[volume]
      fun x : ℝ => bumpChi (a⁻¹ * x) * -(∫ y : ℝ, fa (x - y) * OMA.S_mo_392289.pvKernel m y).re := by
    filter_upwards [hg_ae] with x hxg
    by_cases hx : x ∈ Set.Icc (-2 * a) (-a)
    · rw [hxg hx, h_χa_re x]
      simp [Complex.mul_re]
    · have hc0 : bumpChi (a⁻¹ * x) = 0 := by
        by_contra hne
        have hχne : χa x ≠ 0 := by simp [χa, chiSchwartz_apply, scaleCLE, hne]
        exact hx (hχa_supp x hχne)
      simp [h_χa_re x, hc0]
  let C0 : ℝ := (Real.log (2 * a)) ^ m * (∫ u : ℝ, bumpPhi u) / 4
  have hint_chi : Integrable (fun x : ℝ => bumpChi (a⁻¹ * x) * C0) volume := by
    have hb : Integrable (fun x : ℝ => bumpChi x) volume :=
      bumpChi.continuous.integrable_of_hasCompactSupport bumpChi.hasCompactSupport
    exact (hb.comp_mul_left' (inv_ne_zero ha_pos.ne')).mul_const C0
  have h_mono2 : ∫ x : ℝ, bumpChi (a⁻¹ * x) * C0 ≤ ∫ x : ℝ, -(χa x * g x).re := by
    rw [integral_congr_ae h_ae_prod]
    refine integral_mono hint_chi (hint_re_pair.congr h_ae_prod) fun x => ?_
    by_cases hx : x ∈ Set.Icc (-2 * a) (-a)
    · exact mul_le_mul_of_nonneg_left (h_point_bound x hx) bumpChi.nonneg
    · have hc0 : bumpChi (a⁻¹ * x) = 0 := by
        by_contra hne
        have hχne : χa x ≠ 0 := by simp [χa, chiSchwartz_apply, scaleCLE, hne]
        exact hx (hχa_supp x hχne)
      simp [hc0]
  have h_scale_chi : ∫ x : ℝ, bumpChi (a⁻¹ * x) = a * ∫ u : ℝ, bumpChi u := by
    have h := Measure.integral_comp_mul_left (fun u : ℝ => bumpChi u) a⁻¹
    rw [inv_inv, abs_of_pos ha_pos, smul_eq_mul] at h
    exact h
  rw [integral_mul_const, h_scale_chi] at h_mono2
  have h_abs : -(∫ x : ℝ, χa x * g x).re ≤ ‖∫ x : ℝ, χa x * g x‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have h_eq_lhs : a * (Real.log (2 * a)) ^ m * ((∫ u : ℝ, bumpPhi u) * (∫ u : ℝ, bumpChi u) / 4) =
      (a * ∫ u : ℝ, bumpChi u) * C0 := by
    dsimp [C0]; ring
  linarith

end OMA.P_mo_392289

open OMA.P_mo_392289 MeasureTheory TemperedDistribution FourierTransform
open scoped SchwartzMap Topology

theorem OMA.solution : type_of% @OMA.S_mo_392289.main := by
  intro m s hm hs ⟨C, hC⟩
  let K_φ : ℝ := ∫ η : ℝ,
    ‖(SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ => (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
      (𝓕 phiSchwartz)) η‖ ^ 2
  let K_χ : ℝ := ∫ x : ℝ, ‖chiSchwartz x‖ ^ 2
  let M_const : ℝ := |C| * Real.sqrt K_χ * Real.sqrt K_φ
  have h_asymp : ∀ a : ℝ, 1 ≤ a →
      (Real.log (2 * a)) ^ m * ((∫ u : ℝ, bumpPhi u) * (∫ u : ℝ, bumpChi u) / 4) ≤ M_const := by
    intro a ha
    have ha_pos : 0 < a := by linarith
    let fa := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE a ha_pos) phiSchwartz
    let χa := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE a ha_pos) chiSchwartz
    obtain ⟨g, g_s, f_s, hg_tend, hgs_eq, hfs_eq, hnorm_le⟩ := hC fa
    have hfs_sq := bessel_fs_sq_bound s a hs ha f_s hfs_eq
    have h_cs := bessel_pairing_upper s a hs ha g g_s hgs_eq
    have h_lower := tmIntegral_lower m a ha g hg_tend
    have h_upper : ‖∫ x : ℝ, χa x * g x‖ ≤ a * M_const := by
      have hgs_bound : ‖g_s‖ ≤ |C| * Real.sqrt (a * K_φ) := by
        calc
          ‖g_s‖ ≤ C * ‖f_s‖ := hnorm_le
          _ ≤ |C| * ‖f_s‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
          _ ≤ |C| * Real.sqrt (a * K_φ) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
              rw [← Real.sqrt_sq (norm_nonneg f_s)]
              exact Real.sqrt_le_sqrt hfs_sq
      calc
        ‖∫ x : ℝ, χa x * g x‖ ≤ Real.sqrt (a * K_χ) * ‖g_s‖ := h_cs
        _ ≤ Real.sqrt (a * K_χ) * (|C| * Real.sqrt (a * K_φ)) :=
            mul_le_mul_of_nonneg_left hgs_bound (Real.sqrt_nonneg _)
        _ = (Real.sqrt a * Real.sqrt a) * M_const := by
            rw [Real.sqrt_mul ha_pos.le, Real.sqrt_mul ha_pos.le]; dsimp [M_const]; ring
        _ = a * M_const := by rw [Real.mul_self_sqrt ha_pos.le]
    nlinarith [h_lower, h_upper]
  let c : ℝ := (∫ u : ℝ, bumpPhi u) * (∫ u : ℝ, bumpChi u) / 4
  have hc : 0 < c := div_pos (mul_pos integral_bumpPhi_pos integral_bumpChi_pos) (by norm_num)
  let L : ℝ := max 1 (M_const / c + 1)
  let A : ℝ := max 1 (Real.exp L / 2)
  have hA1 : 1 ≤ A := le_max_left 1 (Real.exp L / 2)
  have h_exp_le : Real.exp L ≤ 2 * A := by
    have := le_max_right (1 : ℝ) (Real.exp L / 2)
    change Real.exp L / 2 ≤ A at this
    linarith
  have h_log_big : L ≤ Real.log (2 * A) := by
    rw [← Real.log_exp L]
    exact Real.log_le_log (Real.exp_pos L) h_exp_le
  have h1_le : 1 ≤ Real.log (2 * A) := le_trans (le_max_left _ _) h_log_big
  have h2_le : M_const / c + 1 ≤ Real.log (2 * A) := le_trans (le_max_right _ _) h_log_big
  have h_pow_big : M_const / c + 1 ≤ (Real.log (2 * A)) ^ m :=
    h2_le.trans (pow_ge_self m hm _ h1_le)
  have h_mul_big : M_const + c ≤ (Real.log (2 * A)) ^ m * c := by
    have := mul_le_mul_of_nonneg_right h_pow_big hc.le
    have h_eq : (M_const / c + 1) * c = M_const + c := by field_simp [hc.ne']
    linarith
  have h_asymp_A := h_asymp A hA1
  change (Real.log (2 * A)) ^ m * c ≤ M_const at h_asymp_A
  linarith

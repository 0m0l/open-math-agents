import OMAStatements.S_mo_393220

-- Problem: Is there an analogue of transportation-cost inequality under a weighted Log-Sobolev Inequality?
-- Upstream: formal-conjectures statements/mo-393220.lean:0 (declaration OMA.S_mo_393220.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
Disproof. Take the uniform probability measure on [0,1] and the smooth positive
weight G(x) = exp(2 M x), so B(x) = exp(M x). The weighted log-Sobolev inequality
holds with constant M. The uniform law on [0,1/M] has relative entropy log M,
while the transport cost with the metric frozen at the first point is at least 1/200.
For M = 2^20 the transport inequality fails.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace MO393220

noncomputable def U : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure U := ⟨by simp [U]⟩

noncomputable def B (M x : ℝ) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp (M * x)) (Real.exp_ne_zero _))

lemma B_apply (M x v : ℝ) : B M x v = Real.exp (M * x) * v := rfl

lemma B_symm_apply (M x v : ℝ) : (B M x).symm v = Real.exp (-(M * x)) * v := by
  rw [ContinuousLinearEquiv.symm_apply_eq, B_apply, ← mul_assoc, ← Real.exp_add]
  simp

lemma key_le (M : ℝ) (hM : 0 < M) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) {x y : ℝ}
    (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) :
    2 * M * (f x - f y) ^ 2 ≤ ∫ t in (0:ℝ)..1, (Real.exp (M * t) * deriv f t) ^ 2 := by
  have hd : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hc1 : Continuous fun t => (Real.exp (M * t) * deriv f t) ^ 2 := by fun_prop
  have hc2 : Continuous fun t => Real.exp (-(2 * M * t)) := by fun_prop
  have h1 : ∫ t in y..x, deriv f t = f x - f y :=
    intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (hf.differentiable one_ne_zero).differentiableAt)
      (hd.intervalIntegrable _ _)
  have h2 : ∫ t in y..x, Real.exp (-(2 * M * t)) ≤ 1 / (2 * M) := by
    have : ∫ t in y..x, Real.exp (-(2 * M * t))
        = -(1 / (2 * M)) * Real.exp (-(2 * M * x)) - -(1 / (2 * M)) * Real.exp (-(2 * M * y)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -(1 / (2 * M)) * Real.exp (-(2 * M * t)))
      · intro t _
        have h : HasDerivAt (fun t => -(2 * M * t)) (-(2 * M * 1)) t :=
          ((hasDerivAt_id t).const_mul (2 * M)).neg
        have h' := h.exp.const_mul (-(1 / (2 * M)))
        refine h'.congr_deriv ?_
        have hM' : M ≠ 0 := hM.ne'
        field_simp
      · exact hc2.intervalIntegrable _ _
    rw [this]
    have h3 : Real.exp (-(2 * M * y)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hM.le hy]
    have h4 := Real.exp_pos (-(2 * M * x))
    have h5 : 0 < 1 / (2 * M) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h5.le, mul_pos h5 h4]
  have h3 : ∫ t in y..x, (Real.exp (M * t) * deriv f t) ^ 2
      ≤ ∫ t in (0:ℝ)..1, (Real.exp (M * t) * deriv f t) ^ 2 := by
    apply intervalIntegral.integral_mono_interval hy hyx hx
    · exact Eventually.of_forall fun t => by positivity
    · exact hc1.intervalIntegrable _ _
  set s : ℝ := 2 * M * (f x - f y) with hs
  have h4 : ∫ t in y..x, 2 * s * deriv f t
      ≤ ∫ t in y..x, ((Real.exp (M * t) * deriv f t) ^ 2 + s ^ 2 * Real.exp (-(2 * M * t))) := by
    apply intervalIntegral.integral_mono_on hyx
    · exact (hd.const_mul _).intervalIntegrable _ _
    · exact (hc1.add (hc2.const_mul _)).intervalIntegrable _ _
    · intro t _
      have e1 : Real.exp (-(2 * M * t)) = Real.exp (-(M * t)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e2 : Real.exp (M * t) * Real.exp (-(M * t)) = 1 := by
        rw [← Real.exp_add]; simp
      rw [e1]
      have := sq_nonneg (Real.exp (M * t) * deriv f t - s * Real.exp (-(M * t)))
      have e3 : (Real.exp (M * t) * deriv f t - s * Real.exp (-(M * t))) ^ 2
        = (Real.exp (M * t) * deriv f t) ^ 2 + s ^ 2 * Real.exp (-(M * t)) ^ 2
          - 2 * s * deriv f t * (Real.exp (M * t) * Real.exp (-(M * t))) := by ring
      rw [e3, e2] at this
      linarith
  rw [intervalIntegral.integral_const_mul, h1, intervalIntegral.integral_add
    (hc1.intervalIntegrable _ _) ((hc2.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at h4
  have h5 : s ^ 2 * ∫ t in y..x, Real.exp (-(2 * M * t)) ≤ s ^ 2 * (1 / (2 * M)) :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have h6 : s ^ 2 * (1 / (2 * M)) = 2 * M * (f x - f y) ^ 2 := by
    rw [hs]; field_simp
  have h7 : 2 * s * (f x - f y) = 2 * (2 * M * (f x - f y) ^ 2) := by rw [hs]; ring
  linarith

lemma key (M : ℝ) (hM : 0 < M) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    2 * M * (f x - f y) ^ 2 ≤ ∫ t in (0:ℝ)..1, (Real.exp (M * t) * deriv f t) ^ 2 := by
  rcases le_total y x with h | h
  · exact key_le M hM f hf hy.1 h hx.2
  · have := key_le M hM f hf hx.1 h hy.2
    rwa [show (f x - f y) ^ 2 = (f y - f x) ^ 2 by ring]

lemma klFun_le (t : ℝ) (ht : 0 ≤ t) : InformationTheory.klFun t ≤ (t - 1) ^ 2 := by
  unfold InformationTheory.klFun
  rcases ht.eq_or_lt with h | h
  · subst h; norm_num
  · nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) h.le]

lemma integral_U (g : ℝ → ℝ) : ∫ x, g x ∂U = ∫ t in (0:ℝ)..1, g t := by
  rw [U, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

lemma integrable_U {g : ℝ → ℝ} (hg : Continuous g) : Integrable g U :=
  hg.continuousOn.integrableOn_compact isCompact_Icc

lemma exists_one (f : ℝ → ℝ) (hf : Continuous f) (h : (∫ x, f x ^ 2 ∂U) = 1) :
    ∃ c ∈ Icc (0:ℝ) 1, f c ^ 2 = 1 := by
  have hc : ContinuousOn (fun x => f x ^ 2) (Icc (0:ℝ) 1) := (hf.pow 2).continuousOn
  have hne : (Icc (0:ℝ) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨a, ha, hamin⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨b, hb, hbmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  have hi := integrable_U (hf.pow 2)
  have hae : ∀ᵐ x ∂U, x ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have h1 : f a ^ 2 ≤ 1 := by
    have : ∫ x, f a ^ 2 ∂U ≤ ∫ x, f x ^ 2 ∂U :=
      integral_mono_ae (integrable_const _) hi (hae.mono fun x hx => hamin hx)
    simpa [h] using this
  have h2 : 1 ≤ f b ^ 2 := by
    have : ∫ x, f x ^ 2 ∂U ≤ ∫ x, f b ^ 2 ∂U :=
      integral_mono_ae hi (integrable_const _) (hae.mono fun x hx => hbmax hx)
    simpa [h] using this
  exact isPreconnected_Icc.intermediate_value ha hb hc ⟨h1, h2⟩

lemma smooth_lsi (M : ℝ) (hM : 0 < M) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (h : (∫ x, f x ^ 2 ∂U) = 1) :
    (∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (f x ^ 2)) ∂U) ≤
      ENNReal.ofReal (2 / M) *
        ∫⁻ x, ENNReal.ofReal (‖B M x (gradient f x)‖ ^ 2) ∂U := by
  have hd : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hc1 : Continuous fun t => (Real.exp (M * t) * deriv f t) ^ 2 := by fun_prop
  have hfc := hf.continuous
  set I : ℝ := ∫ t in (0:ℝ)..1, (Real.exp (M * t) * deriv f t) ^ 2 with hI
  have hR : ∫⁻ x, ENNReal.ofReal (‖B M x (gradient f x)‖ ^ 2) ∂U = ENNReal.ofReal I := by
    rw [hI, ← integral_U, ofReal_integral_eq_lintegral_ofReal (integrable_U hc1)
      (Eventually.of_forall fun t => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [B_apply, gradient_eq_deriv', Real.norm_eq_abs, sq_abs]
  rw [hR, ← ENNReal.ofReal_mul (by positivity)]
  obtain ⟨c, hc, hc1'⟩ := exists_one f hfc h
  have hpt : ∀ x ∈ Icc (0:ℝ) 1,
      InformationTheory.klFun (f x ^ 2) ≤ (I / M) * (f x ^ 2 + 1) := by
    intro x hx
    have k := key M hM f hf hx hc
    rw [← hI] at k
    have k1 : (f x - f c) ^ 2 ≤ I / (2 * M) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc InformationTheory.klFun (f x ^ 2) ≤ (f x ^ 2 - 1) ^ 2 := klFun_le _ (sq_nonneg _)
      _ = (f x - f c) ^ 2 * (f x + f c) ^ 2 := by rw [← hc1']; ring
      _ ≤ I / (2 * M) * (2 * (f x ^ 2 + 1)) := by
          apply mul_le_mul k1 _ (sq_nonneg _) ((sq_nonneg _).trans k1)
          rw [← hc1']; nlinarith [sq_nonneg (f x - f c)]
      _ = (I / M) * (f x ^ 2 + 1) := by field_simp
  have hint : Integrable (fun x => (I / M) * (f x ^ 2 + 1)) U :=
    integrable_U (by fun_prop)
  have hI0 : 0 ≤ I := by
    rw [hI]; exact intervalIntegral.integral_nonneg zero_le_one fun t _ => by positivity
  calc (∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (f x ^ 2)) ∂U)
      ≤ ∫⁻ x, ENNReal.ofReal ((I / M) * (f x ^ 2 + 1)) ∂U := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))]
          with x hx
        exact ENNReal.ofReal_le_ofReal (hpt x hx)
    _ = ENNReal.ofReal (∫ x, (I / M) * (f x ^ 2 + 1) ∂U) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x => by positivity)).symm
    _ = ENNReal.ofReal (2 / M * I) := by
        congr 1
        have hsq : Integrable (fun x => f x ^ 2) U := integrable_U (hfc.pow 2)
        rw [integral_const_mul, integral_add hsq (integrable_const _), h]
        simp
        ring

lemma lsi (M : ℝ) (hM : 0 < M) : OMA.S_mo_393220.weightedLSI U (B M) M := by
  intro h hm h0 hi h1 f hf _ hf1 hlim
  have hk : Continuous fun t : ℝ => ENNReal.ofReal (InformationTheory.klFun t) :=
    ENNReal.continuous_ofReal.comp InformationTheory.continuous_klFun
  calc (∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (h x)) ∂U)
      = ∫⁻ x, liminf (fun n => ENNReal.ofReal (InformationTheory.klFun (f n x ^ 2))) atTop ∂U := by
        apply lintegral_congr_ae
        filter_upwards [hlim] with x hx
        exact ((hk.tendsto _).comp hx).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (f n x ^ 2)) ∂U) atTop := by
        apply lintegral_liminf_le
        intro n
        exact (hk.comp ((hf n).continuous.pow 2)).measurable
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun n => smooth_lsi M hM (f n) (hf n) (hf1 n))

/-- The uniform law on the short interval [0,1/M]. -/
noncomputable def R (M : ℝ) : Measure ℝ :=
  U.withDensity ((Icc (0:ℝ) (1 / M)).indicator fun _ => ENNReal.ofReal M)

lemma U_short (M : ℝ) (hM : 1 ≤ M) : U (Icc (0:ℝ) (1 / M)) = ENNReal.ofReal (1 / M) := by
  have : 1 / M ≤ 1 := by rw [div_le_one (by linarith)]; exact hM
  rw [U, Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 (Icc_subset_Icc_right this),
    Real.volume_Icc, sub_zero]

lemma R_prob (M : ℝ) (hM : 1 ≤ M) : IsProbabilityMeasure (R M) := by
  have h0 : 0 < M := by linarith
  constructor
  rw [R, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_Icc, setLIntegral_const, U_short M hM,
    ← ENNReal.ofReal_mul h0.le, mul_one_div_cancel h0.ne', ENNReal.ofReal_one]

lemma R_compl (M : ℝ) : R M (Icc (0:ℝ) (1 / M))ᶜ = 0 := by
  rw [R, withDensity_apply _ measurableSet_Icc.compl, lintegral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc]
  simp

lemma kl_le (M : ℝ) (hM : 1 ≤ M) :
    InformationTheory.klDiv (R M) U ≤ ENNReal.ofReal (Real.log M + 1) := by
  have h0 : 0 < M := by linarith
  have := R_prob M hM
  have hmeas : Measurable ((Icc (0:ℝ) (1 / M)).indicator fun _ => ENNReal.ofReal M) :=
    measurable_const.indicator measurableSet_Icc
  have hac : R M ≪ U := withDensity_absolutelyContinuous _ _
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac]
  calc ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun ((R M).rnDeriv U x).toReal) ∂U
      ≤ ∫⁻ x, ((Icc (0:ℝ) (1 / M)).indicator (fun _ => ENNReal.ofReal (M * Real.log M)) x + 1) ∂U := by
        apply lintegral_mono_ae
        filter_upwards [Measure.rnDeriv_withDensity U hmeas] with x hx
        rw [R, hx]
        by_cases hxI : x ∈ Icc (0:ℝ) (1 / M)
        · rw [indicator_of_mem hxI, indicator_of_mem hxI, ENNReal.toReal_ofReal h0.le,
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one]
          apply ENNReal.ofReal_le_ofReal
          unfold InformationTheory.klFun
          linarith
        · rw [indicator_of_notMem hxI, indicator_of_notMem hxI]
          simp [InformationTheory.klFun]
    _ = ENNReal.ofReal (Real.log M + 1) := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator measurableSet_Icc,
          setLIntegral_const, U_short M hM, ← ENNReal.ofReal_mul (by positivity),
          lintegral_const, measure_univ, one_mul, ENNReal.ofReal_add hlog zero_le_one,
          ENNReal.ofReal_one]
        congr 2
        field_simp

lemma cost_ge (M : ℝ) (hM : 10 ≤ M) :
    ENNReal.ofReal (1 / 200) ≤ OMA.S_mo_393220.cost (B M) (R M) U := by
  have h0 : 0 < M := by linarith
  unfold OMA.S_mo_393220.cost
  refine le_iInf fun γ => le_iInf fun h1 => le_iInf fun h2 => ?_
  have hae : ∀ᵐ z ∂γ, z.1 ∈ Icc (0:ℝ) (1 / M) := by
    have := R_compl M
    rw [← h1, Measure.map_apply measurable_fst measurableSet_Icc.compl] at this
    exact this
  have hhalf : γ (Prod.snd ⁻¹' Icc (1/2 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
    rw [← Measure.map_apply measurable_snd measurableSet_Icc, h2, U,
      Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.2 (Icc_subset_Icc_left (by norm_num)), Real.volume_Icc]
    norm_num
  calc ENNReal.ofReal (1 / 200)
      = ∫⁻ z, (Prod.snd ⁻¹' Icc (1/2 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (1 / 100)) z ∂γ := by
        rw [lintegral_indicator (measurable_snd measurableSet_Icc), setLIntegral_const, hhalf,
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [hae] with z hz
        by_cases hz2 : z ∈ Prod.snd ⁻¹' Icc (1/2 : ℝ) 1
        · rw [indicator_of_mem hz2]
          apply ENNReal.ofReal_le_ofReal
          rw [B_symm_apply, Real.norm_eq_abs, sq_abs, mul_pow]
          have hz2' : 1 / 2 ≤ z.2 := hz2.1
          have hM1 : 1 / M ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hM
          have a1 : (2 / 5 : ℝ) ^ 2 ≤ (z.1 - z.2) ^ 2 := by
            nlinarith [hz.2]
          have a2 : M * z.1 ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hz.2 h0.le
            rwa [mul_one_div_cancel h0.ne'] at this
          have a3 : (1 / 3 : ℝ) ≤ Real.exp (-(M * z.1)) := by
            have b1 : Real.exp (-1) ≤ Real.exp (-(M * z.1)) := Real.exp_le_exp.2 (by linarith)
            have b2 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
              rw [Real.exp_neg, ← one_div]
              exact one_div_le_one_div_of_le (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by norm_num))
            linarith
          have a4 : (1 / 3 : ℝ) ^ 2 ≤ Real.exp (-(M * z.1)) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) a3 2
          calc (1 / 100 : ℝ) ≤ (1 / 3) ^ 2 * (2 / 5) ^ 2 := by norm_num
            _ ≤ _ := mul_le_mul a4 a1 (by positivity) (by positivity)
        · rw [indicator_of_notMem hz2]
          exact bot_le

end MO393220

open MO393220 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393220.main) := by
  intro H
  have hM : (1:ℝ) ≤ 2 ^ 20 := by norm_num
  have h := H ℝ U inferInstance Measure.restrict_le_self.absolutelyContinuous (B (2 ^ 20))
    (fun v => by
      simp only [B_apply]
      fun_prop)
    (fun x v w => by
      simp only [B_apply, RCLike.inner_apply, conj_trivial]
      ring)
    (2 ^ 20) (by norm_num) (lsi _ (by norm_num)) (R (2 ^ 20)) (R_prob _ hM)
    ((withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous)
  have h1 : ENNReal.ofReal ((2:ℝ) ^ 20 / 2) * ENNReal.ofReal (1 / 200)
      ≤ ENNReal.ofReal (Real.log (2 ^ 20) + 1) :=
    (mul_le_mul_right (cost_ge _ (by norm_num)) _).trans (h.trans (kl_le _ hM))
  rw [← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff
    (by have := Real.log_nonneg hM; linarith), Real.log_pow] at h1
  have h2 := Real.log_two_lt_d9
  norm_num at h1
  linarith

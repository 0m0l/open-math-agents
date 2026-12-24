import OMAStatements.S_mo_413149
import Mathlib

namespace OMA.P297

open MeasureTheory Set
open scoped NNReal ENNReal

theorem gron {n : ℕ} {v u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lv Lu : ℝ≥0}
    (hv : LipschitzWith Lv v) (hu : LipschitzWith Lu u)
    {p q : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hp : OMA.S_mo_413149.IsFlow p v) (hq : OMA.S_mo_413149.IsFlow q (v + u))
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    ‖q t x - p t x‖ ≤ Real.exp (((Lv + Lu : ℝ≥0) : ℝ) * t) * ∫ r in (0:ℝ)..t, ‖u (p r x)‖ := by
  set L : ℝ := ((Lv + Lu : ℝ≥0) : ℝ) with hL
  have hL0 : 0 ≤ L := NNReal.coe_nonneg _
  have hLsum : L = (Lv : ℝ) + Lu := by rw [hL]; push_cast; rfl
  have hcont : Continuous (fun r => ‖u (p r x)‖) :=
    (hu.continuous.comp (hp.1.comp (continuous_id.prodMk continuous_const))).norm
  set g : ℝ → ℝ := fun s => ∫ r in (0:ℝ)..s, ‖u (p r x)‖ with hg
  have key : ∀ δ : ℝ, 0 < δ →
      ‖q t x - p t x‖ ≤ Real.exp (L * t) * g t + δ * Real.exp ((L + 1) * t) := by
    intro δ hδ
    have hD : ∀ s, HasDerivAt (fun s => q s x - p s x)
        ((v + u) (q s x) - v (p s x)) s := fun s => (hq.2.2 s x).sub (hp.2.2 s x)
    have hB : ∀ s, HasDerivAt (fun s => Real.exp (L * s) * g s + δ * Real.exp ((L + 1) * s))
        (L * Real.exp (L * s) * g s + Real.exp (L * s) * ‖u (p s x)‖ +
          δ * ((L + 1) * Real.exp ((L + 1) * s))) s := by
      intro s
      have h1 := ((hasDerivAt_id s).const_mul L).exp
      have h2 := (hcont.integral_hasStrictDerivAt 0 s).hasDerivAt
      have h3 := ((hasDerivAt_id s).const_mul (L + 1)).exp
      refine HasDerivAt.congr_deriv ((h1.mul h2).add (h3.const_mul δ)) ?_
      simp only [id]
      ring
    have := image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (a := 0) (b := t)
      (f := fun s => q s x - p s x)
      (fun s _ => (hD s).continuousAt.continuousWithinAt) (fun s _ => (hD s).hasDerivWithinAt)
      (B := fun s => Real.exp (L * s) * g s + δ * Real.exp ((L + 1) * s)) ?_
      (fun s _ => (hB s).continuousAt.continuousWithinAt) (fun s _ => (hB s).hasDerivWithinAt) ?_
      (x := t) ⟨ht, le_rfl⟩
    · exact this
    · simp [hq.2.1, hp.2.1, hg]
      positivity
    · intro s hs heq
      have hs0 : 0 ≤ s := hs.1
      have h1 : 1 ≤ Real.exp (L * s) := Real.one_le_exp (mul_nonneg hL0 hs0)
      have hb : ‖(v + u) (q s x) - v (p s x)‖ ≤ L * ‖q s x - p s x‖ + ‖u (p s x)‖ := by
        have e : (v + u) (q s x) - v (p s x) =
            (v (q s x) - v (p s x)) + (u (q s x) - u (p s x)) + u (p s x) := by
          simp only [Pi.add_apply]; abel
        rw [e]
        calc _ ≤ ‖v (q s x) - v (p s x)‖ + ‖u (q s x) - u (p s x)‖ + ‖u (p s x)‖ :=
              norm_add₃_le
          _ ≤ Lv * ‖q s x - p s x‖ + Lu * ‖q s x - p s x‖ + ‖u (p s x)‖ := by
              gcongr
              · exact hv.norm_sub_le _ _
              · exact hu.norm_sub_le _ _
          _ = _ := by rw [hLsum]; ring
      rw [heq] at hb
      refine hb.trans_lt ?_
      have hu0 : 0 ≤ ‖u (p s x)‖ := norm_nonneg _
      have he : 0 < Real.exp ((L + 1) * s) := Real.exp_pos _
      nlinarith [mul_le_mul_of_nonneg_right h1 hu0]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hE := Real.exp_pos ((L + 1) * t)
  have := key (ε / Real.exp ((L + 1) * t)) (div_pos hε hE)
  rwa [div_mul_cancel₀ _ hE.ne'] at this

end OMA.P297

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_413149.main := by
  intro n μ _ hμ _ Lv Lu B t ht C
  refine ⟨?_, ?_⟩
  · intro v u hv hu p q hp hq hinv
    have hpc : ∀ r, Continuous (p r) := fun r => hp.1.comp (continuous_const.prodMk continuous_id)
    have hqc : ∀ r, Continuous (q r) := fun r => hq.1.comp (continuous_const.prodMk continuous_id)
    have hmeas : Measurable (fun x => (q t x, p t x)) :=
      ((hqc t).prodMk (hpc t)).measurable
    have key : OMA.S_mo_413149.wassersteinOne (μ.map (q t)) μ ≤
        C * ∫⁻ x, ENNReal.ofReal ‖u x‖ ∂μ := by
      have hcpl : (μ.map (fun x => (q t x, p t x))).map Prod.fst = μ.map (q t) ∧
          (μ.map (fun x => (q t x, p t x))).map Prod.snd = μ := by
        constructor
        · rw [Measure.map_map measurable_fst hmeas]; rfl
        · rw [Measure.map_map measurable_snd hmeas]
          exact hinv t ⟨ht, le_rfl⟩
      refine (iInf_le _ ⟨_, hcpl⟩).trans ?_
      simp only
      rw [lintegral_map continuous_edist.measurable hmeas]
      set L : ℝ := ((Lv + Lu : NNReal) : ℝ)
      have hcont2 : Continuous (fun z : (EuclideanSpace ℝ (Fin n)) × ℝ =>
          ENNReal.ofReal ‖u (p z.2 z.1)‖) :=
        ENNReal.continuous_ofReal.comp (continuous_norm.comp
          (hu.continuous.comp (hp.1.comp continuous_swap)))
      calc ∫⁻ x, edist (q t x) (p t x) ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (L * t)) *
              ∫⁻ r in Ioc 0 t, ENNReal.ofReal ‖u (p r x)‖ ∂volume ∂μ := by
            apply lintegral_mono
            intro x
            show edist (q t x) (p t x) ≤ ENNReal.ofReal (Real.exp (L * t)) *
              ∫⁻ r in Ioc 0 t, ENNReal.ofReal ‖u (p r x)‖
            rw [edist_dist, dist_eq_norm]
            have hcont : Continuous (fun r => ‖u (p r x)‖) :=
              (hu.continuous.comp (hp.1.comp (continuous_id.prodMk continuous_const))).norm
            rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Ioc)
              (Filter.Eventually.of_forall fun _ => norm_nonneg _),
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← intervalIntegral.integral_of_le ht]
            exact ENNReal.ofReal_le_ofReal (OMA.P297.gron hv hu hp hq x ht)
        _ = ENNReal.ofReal (Real.exp (L * t)) *
              ∫⁻ r in Ioc 0 t, ∫⁻ x, ENNReal.ofReal ‖u (p r x)‖ ∂μ ∂volume := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            exact lintegral_lintegral_swap hcont2.measurable.aemeasurable
        _ = ENNReal.ofReal (Real.exp (L * t)) *
              ∫⁻ r in Ioc 0 t, ∫⁻ y, ENNReal.ofReal ‖u y‖ ∂μ ∂volume := by
            congr 1
            refine setLIntegral_congr_fun measurableSet_Ioc (fun r hr => ?_)
            have := lintegral_map (μ := μ) (f := fun y => ENNReal.ofReal ‖u y‖)
              (ENNReal.continuous_ofReal.comp (continuous_norm.comp hu.continuous)).measurable
              (hpc r).measurable
            rw [hinv r ⟨hr.1.le, hr.2⟩] at this
            exact this.symm
        _ = C * ∫⁻ x, ENNReal.ofReal ‖u x‖ ∂μ := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
              Real.volume_Ioc, sub_zero]
            show _ = ENNReal.ofReal (t * Real.exp (L * t)) * _
            rw [ENNReal.ofReal_mul ht]
            ring
    refine ⟨key, ?_⟩
    intro ω hω hB
    refine key.trans ?_
    rw [mul_assoc]
    gcongr
    calc ∫⁻ x, ENNReal.ofReal ‖u x‖ ∂μ
        ≤ ∫⁻ x, (tsupport u).indicator (fun _ => (B : ENNReal)) x ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
          by_cases hxs : x ∈ tsupport u
          · rw [indicator_of_mem hxs]
            exact (ENNReal.ofReal_le_ofReal (hB x hx)).trans (by simp)
          · rw [image_eq_zero_of_notMem_tsupport hxs]; simp
      _ = B * μ (tsupport u) := lintegral_indicator_const (isClosed_tsupport u).measurableSet _
      _ ≤ B * μ ω := by gcongr
  · intro ε hε
    by_cases hCB : C * (B : ENNReal) = 0
    · exact ⟨1, one_pos, fun ω _ _ => by rw [hCB, zero_mul]; exact hε⟩
    have hCBt : C * (B : ENNReal) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
    have hμeq : volume.withDensity (μ.rnDeriv volume) = μ := Measure.withDensity_rnDeriv_eq μ volume hμ
    have hfin : ∫⁻ x, μ.rnDeriv volume x ∂volume ≠ ⊤ := by
      have := congrArg (fun m => m univ) hμeq
      simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
      rw [this]; simp
    obtain ⟨δ, hδ, hδs⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
      (ENNReal.div_pos hε.ne' hCBt).ne'
    refine ⟨δ, hδ, fun ω hωm hω => ?_⟩
    have h1 := hδs ω hω
    rw [← withDensity_apply _ hωm, hμeq] at h1
    exact ENNReal.mul_lt_of_lt_div' h1

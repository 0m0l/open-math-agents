import OMAStatements.S_mo_230285

open OMA.S_mo_230285 MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

private def w (x : R3) : ℝ := (1 + ‖x‖ ^ ((3 : ℝ) / 2))⁻¹

private theorem wpos (x : R3) : 0 < w x := by
  unfold w
  positivity

private theorem wmeas : Measurable w := by
  unfold w
  fun_prop

private def G : Submodule ℂ (L2R3 × L1R3) where
  carrier := {p | ∀ᵐ x ∂(volume : Measure R3), p.2 x = w x • p.1 x}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ (2 : ℝ≥0∞) (volume : Measure R3),
      Lp.coeFn_zero ℂ (1 : ℝ≥0∞) (volume : Measure R3)] with x h₂ h₁
    simp [h₁, h₂]
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, Lp.coeFn_add a.1 b.1, Lp.coeFn_add a.2 b.2] with x ha hb h₁ h₂
    change (a.2 + b.2) x = w x • (a.1 + b.1) x
    rw [h₁, h₂, Pi.add_apply, Pi.add_apply, ha, hb, smul_add]
  smul_mem' c a ha := by
    filter_upwards [ha, Lp.coeFn_smul c a.1, Lp.coeFn_smul c a.2] with x ha h₁ h₂
    change (c • a.2) x = w x • (c • a.1) x
    rw [h₁, h₂, Pi.smul_apply, Pi.smul_apply, ha, smul_comm]

private theorem Gclosed : IsClosed (G : Set (L2R3 × L1R3)) := by
  apply IsSeqClosed.isClosed
  intro u p hu hlim
  obtain ⟨n, hn, hnlim⟩ := (tendstoInMeasure_of_tendsto_Lp (continuous_fst.continuousAt.tendsto.comp hlim)).exists_seq_tendsto_ae
  obtain ⟨m, hm, hmlim⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((continuous_snd.continuousAt.tendsto.comp hlim).comp hn.tendsto_atTop)).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂(volume : Measure R3), ∀ k, (u k).2 x = w x • (u k).1 x :=
    ae_all_iff.mpr hu
  filter_upwards [hnlim, hmlim, hall] with x hx hy hh
  exact tendsto_nhds_unique hy ((tendsto_const_nhds.smul (hx.comp hm.tendsto_atTop)).congr
    (fun k => (hh (n (m k))).symm))

private theorem weightbound (t : ℝ) (ht : 0 ≤ t) :
    (1 + t ^ 2) ^ ((3 : ℝ) / 4) ≤ 2 * (1 + t ^ ((3 : ℝ) / 2)) := by
  have htwo : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  by_cases h : t ≤ 1
  · have h' : 1 + t ^ 2 ≤ 2 := by nlinarith
    have hh := Real.rpow_le_rpow (show 0 ≤ 1 + t ^ 2 by positivity) h' (by norm_num : 0 ≤ (3 : ℝ) / 4)
    have := Real.rpow_nonneg ht ((3 : ℝ) / 2)
    linarith
  · have h' : 1 + t ^ 2 ≤ 2 * t ^ 2 := by nlinarith
    calc
      (1 + t ^ 2) ^ ((3 : ℝ) / 4) ≤ (2 * t ^ 2) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) h' (by norm_num)
      _ = (2 : ℝ) ^ ((3 : ℝ) / 4) * t ^ ((3 : ℝ) / 2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul ht]
        norm_num
      _ ≤ 2 * (1 + t ^ ((3 : ℝ) / 2)) := by
        have := Real.rpow_nonneg ht ((3 : ℝ) / 2)
        nlinarith

private theorem weighted (s : ℝ) (hs : 0 < s) (f : L2R3)
    (hf : MemLp (fun x : R3 => (1 + ‖x‖ ^ 2) ^ (s / 2) • f x) 2 volume) :
    MemLp (fun x : R3 => w x • f x) 1 volume := by
  have ha : MemLp (fun x : R3 => (1 + ‖x‖ ^ 2) ^ (-(s + 3 / 2) / 2)) 2 volume := by
    have hc : Continuous (fun x : R3 => (1 + ‖x‖ ^ 2) ^ (-(s + 3 / 2) / 2)) :=
      Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
    apply (integrable_norm_rpow_iff hc.aestronglyMeasurable (by norm_num) (by norm_num)).mp
    have hi : Integrable (fun x : R3 => (1 + ‖x‖ ^ 2) ^ (-(2*s+3) / 2)) volume := by
      apply integrable_rpow_neg_one_add_norm_sq
      simp
      linarith
    apply hi.congr
    filter_upwards with x
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
    rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hb : MemLp (fun x : R3 => (1 + ‖x‖ ^ 2) ^ (-(s + 3 / 2) / 2) •
      ((1 + ‖x‖ ^ 2) ^ (s / 2) • f x)) 1 volume := hf.smul ha
  apply hb.of_le_mul (c := 2) (wmeas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
  filter_upwards with x
  change ‖w x • f x‖ ≤ 2 * ‖(1 + ‖x‖ ^ 2) ^ (-(s + 3 / 2) / 2) •
    ((1 + ‖x‖ ^ 2) ^ (s / 2) • f x)‖
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (wpos x)]
  rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _), ← mul_assoc,
    mul_assoc (2 : ℝ), ← mul_assoc ((1 + ‖x‖ ^ 2) ^ (-(s + 3 / 2) / 2)),
    ← Real.rpow_add (by positivity)]
  have he : -(s + 3 / 2) / 2 + s / 2 = -((3 : ℝ) / 4) := by ring
  rw [he, Real.rpow_neg (by positivity)]
  unfold w
  have hh := weightbound ‖x‖ (norm_nonneg x)
  have hi : (1 + ‖x‖ ^ ((3 : ℝ) / 2))⁻¹ ≤
      2 * ((1 + ‖x‖ ^ 2) ^ ((3 : ℝ) / 4))⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hi (norm_nonneg (f x))]

theorem OMA.solution : type_of% @OMA.S_mo_230285.main := by
  letI : CompleteSpace G := Gclosed.completeSpace_coe
  let F := Lp.fourierTransformₗᵢ R3 ℂ
  let i : G →L[ℂ] L2R3 :=
    F.symm.toLinearIsometry.toContinuousLinearMap.comp ((ContinuousLinearMap.fst ℂ L2R3 L1R3).comp G.subtypeL)
  have hinj : Function.Injective i := by
    intro a b h
    have h₁ : a.val.1 = b.val.1 := F.symm.injective h
    apply Subtype.ext
    apply Prod.ext h₁
    apply Lp.ext
    filter_upwards [a.property, b.property] with x ha hb
    rw [ha, hb, h₁]
  refine ⟨G, inferInstance, inferInstance, inferInstance, i, hinj, ?_, ?_, ?_⟩
  · intro a
    have he : FourierTransform.fourier (i a) = a.val.1 := F.apply_symm_apply _
    unfold SatisfiesStar
    rw [he]
    apply ((memLp_one_iff_integrable.mp (Lp.memLp a.val.2)).norm).congr
    filter_upwards [a.property] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos (wpos x)]
    simp [w, div_eq_mul_inv, mul_comm]
  · intro s hs f hf
    have h := weighted s hs (F f) hf
    let g := h.toLp _
    have hg : (F f, g) ∈ G := h.coeFn_toLp
    exact ⟨⟨(F f, g), hg⟩, F.symm_apply_apply f⟩
  · let j₂ := Lp.toTemperedDistributionCLM ℂ (volume : Measure R3) 2
    let j₁ := Lp.toTemperedDistributionCLM ℂ (volume : Measure R3) 1
    have h₂ : Function.Injective j₂ := LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
    have h₁ : Function.Injective j₁ := LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
    let e : TemperedDistribution R3 ℂ →L[ℂ] (SchwartzMap R3 ℂ → ℂ) :=
      ContinuousLinearMap.pi (fun a => PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ a)
    have he : Function.Injective e := by
      intro a b h
      ext t
      exact congrFun h t
    refine ⟨SchwartzMap R3 ℂ → ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, e.comp (j₂.comp i), e.comp j₁, he.comp (h₂.comp hinj),
      he.comp h₁, ?_⟩
    intro x g h
    change e (j₂ (i x)) = e (j₁ g)
    apply congrArg e
    ext a
    simp only [ContinuousLinearMap.comp_apply, j₂, j₁, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [h] with y hy
    rw [hy]

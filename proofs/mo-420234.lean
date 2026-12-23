import OMAStatements.S_mo_420234

open OMA.S_mo_420234 Set Function Real ENNReal
open Filter MeasureTheory
open scoped Topology

noncomputable def generatorSin (a : ℝ) : Tests :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => sin (a * x), Real.continuous_sin.comp (continuous_const.mul continuous_id)⟩
    2 (by
      intro x y
      change dist (sin (a * x)) (sin (a * y)) ≤ 2
      rw [dist_eq_norm]
      apply (norm_sub_le _ _).trans
      rw [norm_eq_abs, norm_eq_abs]
      linarith [abs_sin_le_one (a * x), abs_sin_le_one (a * y)])

noncomputable def generatorCos (a : ℝ) : Tests :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => cos (a * x), Real.continuous_cos.comp (continuous_const.mul continuous_id)⟩
    2 (by
      intro x y
      change dist (cos (a * x)) (cos (a * y)) ≤ 2
      rw [dist_eq_norm]
      apply (norm_sub_le _ _).trans
      rw [norm_eq_abs, norm_eq_abs]
      linarith [abs_cos_le_one (a * x), abs_cos_le_one (a * y)])

lemma generatorSin_hasValue (a : ℝ) :
    IsGeneratorValue translation (generatorSin a) (a • generatorCos a) := by
  have hs : HasDerivAt (fun t : ℝ => sin (a * t)) a 0 := by
    simpa [comp_def] using (hasDerivAt_sin (a * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul a)
  have hc : HasDerivAt (fun t : ℝ => cos (a * t)) 0 0 := by
    simpa [comp_def] using (hasDerivAt_cos (a * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul a)
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ (by intro x hx; exact ne_of_gt hx)
  have hs' : Tendsto (fun t : ℝ => t⁻¹ * sin (a * t)) (𝓝[>] 0) (𝓝 a) := by
    refine (hs.tendsto_slope.mono_left hsub).congr (fun t => ?_)
    rw [slope_def_field]
    simp [div_eq_mul_inv, mul_comm]
  have hc' : Tendsto (fun t : ℝ => t⁻¹ * (cos (a * t) - 1)) (𝓝[>] 0) (𝓝 0) := by
    refine (hc.tendsto_slope.mono_left hsub).congr (fun t => ?_)
    rw [slope_def_field]
    simp [div_eq_mul_inv, mul_comm]
  have h := (hc'.smul (tendsto_const_nhds (x := generatorSin a))).add
    (hs'.smul (tendsto_const_nhds (x := generatorCos a)))
  rw [zero_smul, zero_add] at h
  refine h.congr (fun t => ?_)
  ext x
  change (t⁻¹ * (cos (a * t) - 1)) * sin (a * x) +
    (t⁻¹ * sin (a * t)) * cos (a * x) =
    t⁻¹ * (sin (a * (x + t)) - sin (a * x))
  rw [mul_add, sin_add]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_420234.main := by
  constructor
  · intro E _ _ P D A h μ
    refine ⟨μ.toLinearMap.comp A, fun _ => rfl, ?_, ?_⟩
    · intro f
      have hf := μ.continuous.continuousAt.tendsto.comp (h f)
      simpa [comp_def, map_smul, map_sub, smul_eq_mul, div_eq_mul_inv, mul_comm] using hf
    · intro f
      exact (μ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))
  constructor
  · intro f g h
    have hc : Continuous (fun k : Tests => k 0) := by
      apply LipschitzWith.continuous (K := 1)
      intro u v
      rw [coe_one, one_mul, edist_dist, edist_dist]
      exact ofReal_le_ofReal (BoundedContinuousFunction.dist_coe_le_dist 0)
    have ht := hc.continuousAt.tendsto.comp h
    simpa [comp_def, integral_dirac, translation, smul_eq_mul, div_eq_mul_inv, mul_comm] using ht
  · rintro ⟨νp, νm, hp, hm, h⟩
    let a : ℝ := νp.real univ + νm.real univ + 1
    have hb (ν : Measure ℝ) [IsFiniteMeasure ν] :
        ‖∫ x, generatorSin a x ∂ν‖ ≤ ν.real univ := by
      have hbound : ∀ᵐ x ∂ν, ‖generatorSin a x‖ ≤ 1 := by
        filter_upwards with x
        change ‖sin (a * x)‖ ≤ 1
        rw [norm_eq_abs]
        exact abs_sin_le_one _
      simpa only [one_mul] using norm_integral_le_of_norm_le_const hbound
    have hh := h _ _ (generatorSin_hasValue a)
    change a * cos (a * 0) = _ at hh
    simp only [mul_zero, cos_zero, mul_one] at hh
    have hn := (norm_sub_le (∫ x, generatorSin a x ∂νp) (∫ x, generatorSin a x ∂νm)).trans
      (add_le_add (hb νp) (hb νm))
    rw [← hh, norm_eq_abs] at hn
    have ha := le_abs_self a
    dsimp [a] at ha hn
    linarith

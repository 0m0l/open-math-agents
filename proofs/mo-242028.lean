import OMAStatements.S_mo_242028

/-! Disjoint translates of a compactly supported solenoidal field on the plane
have constant positive field norm, and their graphs converge weakly to zero. -/

open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
open OMA.S_mo_242028

noncomputable section

namespace SolenoidalCounterexample

private abbrev Plane := E 2
private abbrev domain : Set Plane := univ

private def axis (i : Fin 2) : Plane := PiLp.single 2 i 1

private def rotation : Plane →L[ℝ] Plane :=
  (innerSL ℝ (axis 0)).smulRight (axis 1) - (innerSL ℝ (axis 1)).smulRight (axis 0)

private lemma rotation_trace :
    LinearMap.trace ℝ Plane rotation.toLinearMap = 0 := by
  simp [rotation, axis, EuclideanSpace.inner_single_left]

private lemma rotation_orthogonal (x : Plane) : ⟪x, rotation x⟫_ℝ = 0 := by
  simp only [rotation, sub_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm x (axis 1), real_inner_comm x (axis 0)]
  ring

private def radialCutoff (x : Plane) : ℝ := Real.smoothTransition (1 - ‖x‖ ^ 2)

private def field (x : Plane) : Plane := radialCutoff x • rotation x

private lemma field_smooth : ContDiff ℝ ∞ field :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))).smul
    rotation.contDiff

private lemma field_support : tsupport field ⊆ Metric.closedBall 0 1 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra h
  have hxnorm : 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using h
  have hc : radialCutoff x = 0 := by
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
  exact hx (by simp [field, hc])

private lemma field_compact : HasCompactSupport field :=
  (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset (isClosed_tsupport _) field_support

private lemma field_nonzero : field ≠ 0 := by
  intro h
  let x := (1 / 2 : ℝ) • axis 0
  have hnorm : ‖x‖ = 1 / 2 := by norm_num [x, norm_smul, axis, PiLp.norm_single]
  have hrad : radialCutoff x ≠ 0 := by
    rw [radialCutoff, hnorm, Ne, Real.smoothTransition.zero_iff_nonpos]
    norm_num
  have hr : rotation x ≠ 0 := by
    intro hr
    have he := congrArg (fun y : Plane => y (1 : Fin 2)) hr
    norm_num [x, axis, rotation, EuclideanSpace.inner_single_left, PiLp.single_apply] at he
  exact (smul_ne_zero hrad hr) (congrFun h x)

private lemma field_divergence (x : Plane) :
    LinearMap.trace ℝ Plane (fderiv ℝ field x).toLinearMap = 0 := by
  let q : Plane → ℝ := fun y => 1 - ‖y‖ ^ 2
  let D : Plane →L[ℝ] ℝ := -((2 : ℕ) • innerSL ℝ x)
  have hq : HasFDerivAt q D x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (1 : ℝ)
  have hc := ((Real.smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ENat) ≠ 0))
    (q x)).hasDerivAt.comp_hasFDerivAt x hq
  have hf := hc.smul rotation.hasFDerivAt
  change HasFDerivAt field _ x at hf
  rw [hf.fderiv]
  simp [D, rotation_trace, rotation_orthogonal]

private def translateCenter (m : ℕ) : Plane := (3 * (m : ℝ)) • axis 0

private def translated (m : ℕ) (x : Plane) : Plane := field (x - translateCenter m)

private lemma translated_smooth (m : ℕ) : ContDiff ℝ ∞ (translated m) :=
  field_smooth.comp (contDiff_id.sub contDiff_const)

private lemma translated_fderiv (m : ℕ) (x : Plane) :
    fderiv ℝ (translated m) x = fderiv ℝ field (x - translateCenter m) :=
  fderiv_comp_sub (translateCenter m)

private lemma translated_support (m : ℕ) :
    tsupport (translated m) ⊆ Metric.closedBall (translateCenter m) 1 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have h : x - translateCenter m ∈ tsupport field := subset_tsupport _ hx
  simpa [Metric.mem_closedBall, dist_eq_norm] using field_support h

private lemma translated_compact (m : ℕ) : HasCompactSupport (translated m) :=
  (isCompact_closedBall (translateCenter m) 1).of_isClosed_subset
    (isClosed_tsupport _) (translated_support m)

private lemma translated_test (m : ℕ) : IsTestField domain (translated m) := by
  refine ⟨translated_smooth m, translated_compact m, subset_univ _, fun x => ?_⟩
  rw [translated_fderiv]
  exact field_divergence _

private lemma balls_disjoint {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (Metric.closedBall (translateCenter m) 1) (Metric.closedBall (translateCenter n) 1) := by
  apply Metric.closedBall_disjoint_closedBall
  have hdist : dist (translateCenter m) (translateCenter n) = |3 * (m : ℝ) - 3 * (n : ℝ)| := by
    rw [dist_eq_norm, translateCenter, translateCenter, ← sub_smul, norm_smul, Real.norm_eq_abs]
    simp [axis, PiLp.norm_single]
  rw [hdist]
  rcases lt_or_gt_of_ne hmn with h | h
  · have h' : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
    have ha : 3 * (m : ℝ) - 3 * (n : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos ha]
    linarith
  · have h' : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h
    have ha : 0 ≤ 3 * (m : ℝ) - 3 * (n : ℝ) := by linarith
    rw [abs_of_nonneg ha]
    linarith

private abbrev planeMeasure : Measure Plane := volume.restrict domain

private lemma translation_preserves (a : Plane) :
    MeasurePreserving (fun x => x - a) planeMeasure planeMeasure := by
  simpa only [planeMeasure, Measure.restrict_univ, sub_eq_add_neg] using
    measurePreserving_add_right (volume : Measure Plane) (-a)

-- adapted from `hrhs` in proofs/mo-173367.lean
private lemma norm_translation {F : Type*} [NormedAddCommGroup F]
    {f : Plane → F} (hf : MemLp f 2 planeMeasure) (a : Plane)
    (hfa : MemLp (fun x => f (x - a)) 2 planeMeasure) :
    ‖hfa.toLp _‖ = ‖hf.toLp _‖ := by
  have hinv := eLpNorm_comp_measurePreserving (p := 2) hf.aestronglyMeasurable
    (translation_preserves a)
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact congrArg ENNReal.toReal hinv

private lemma field_memLp : MemLp field 2 planeMeasure :=
  field_smooth.continuous.memLp_of_hasCompactSupport field_compact

private lemma derivative_memLp : MemLp (fderiv ℝ field) 2 planeMeasure :=
  (field_smooth.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
    (field_compact.fderiv ℝ)

private lemma translated_memLp (m : ℕ) : MemLp (translated m) 2 planeMeasure :=
  field_memLp.comp_measurePreserving (translation_preserves (translateCenter m))

private lemma translated_derivative_memLp (m : ℕ) :
    MemLp (fun x => fderiv ℝ field (x - translateCenter m)) 2 planeMeasure :=
  derivative_memLp.comp_measurePreserving (translation_preserves (translateCenter m))

private def fields (m : ℕ) : FieldL2 domain := (translated_memLp m).toLp _

private def derivatives (m : ℕ) : DerivativeL2 domain := (translated_derivative_memLp m).toLp _

private lemma derivatives_rep (m : ℕ) :
    derivatives m =ᵐ[planeMeasure] fderiv ℝ (translated m) :=
  (translated_derivative_memLp m).coeFn_toLp.trans
    (Eventually.of_forall fun x => (translated_fderiv m x).symm)

private lemma graph_mem (m : ℕ) : (fields m, derivatives m) ∈ testGraphs domain :=
  ⟨translated m, translated_test m, (translated_memLp m).coeFn_toLp, derivatives_rep m⟩

private def graphSequence (m : ℕ) : V domain := by
  have hH : fields m ∈ H domain :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span
      (Set.mem_image_of_mem Prod.fst (graph_mem m)))
  exact ⟨(⟨fields m, hH⟩, derivatives m),
    Submodule.le_topologicalClosure _ (Submodule.subset_span (graph_mem m))⟩

private lemma fields_norm (m : ℕ) : ‖fields m‖ = ‖field_memLp.toLp field‖ :=
  norm_translation field_memLp (translateCenter m) (translated_memLp m)

private lemma derivatives_norm (m : ℕ) :
    ‖derivatives m‖ = ‖derivative_memLp.toLp (fderiv ℝ field)‖ :=
  norm_translation derivative_memLp (translateCenter m) (translated_derivative_memLp m)

private lemma field_norm_pos : 0 < ‖field_memLp.toLp field‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hz : field =ᵐ[planeMeasure] (0 : Plane → Plane) :=
    field_memLp.coeFn_toLp.symm.trans (h ▸ Lp.coeFn_zero Plane 2 planeMeasure)
  have hz' : field =ᵐ[volume] (0 : Plane → Plane) := by
    simpa only [planeMeasure, Measure.restrict_univ] using hz
  exact field_nonzero (Measure.eq_of_ae_eq hz' field_smooth.continuous
    (continuous_const : Continuous (fun _ : Plane => (0 : Plane))))

private lemma lp_norm_sq {F : Type*} [NormedAddCommGroup F] (f : Lp F 2 planeMeasure) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂planeMeasure := by
  have hf := Lp.aestronglyMeasurable f
  rw [Lp.norm_def, toReal_eLpNorm hf,
    lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private lemma norm_sq_sum_of_pairwise_zero {F : Type*} [NormedAddCommGroup F]
    (s : Finset ℕ) (a : ℕ → F) (ha : Pairwise fun i j => a i = 0 ∨ a j = 0) :
    ‖∑ i ∈ s, a i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  by_cases h : ∃ i ∈ s, a i ≠ 0
  · obtain ⟨i, hi, hne⟩ := h
    have hz : ∀ j, j ≠ i → a j = 0 := fun j hji => (ha hji).resolve_right hne
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => hz j hji),
      Finset.sum_eq_single_of_mem i hi (fun j _ hji => by simp [hz j hji])]
  · push Not at h
    have hz : ∑ i ∈ s, a i = 0 := Finset.sum_eq_zero h
    rw [hz, Finset.sum_eq_zero (fun i hi => by simp [h i hi])]
    simp

private lemma lp_norm_sq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℕ → Lp F 2 planeMeasure)
    (hu : ∀ᵐ x ∂planeMeasure, Pairwise fun i j => u i x = 0 ∨ u j x = 0)
    (s : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ i ∈ s, c i • u i‖ ^ 2 = ∑ i ∈ s, ‖c i • u i‖ ^ 2 := by
  let w : ℕ → Lp F 2 planeMeasure := fun i => c i • u i
  change ‖∑ i ∈ s, w i‖ ^ 2 = ∑ i ∈ s, ‖w i‖ ^ 2
  simp_rw [lp_norm_sq]
  rw [← integral_finsetSum s (fun i _ =>
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (w i))).mp (Lp.memLp (w i)))]
  refine integral_congr_ae ?_
  have hsmul : ∀ᵐ x ∂planeMeasure, ∀ i, w i x = c i • u i x :=
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (u i))
  filter_upwards [Lp.coeFn_fun_finsetSum s w, hu, hsmul] with x hx hzero hsmulx
  rw [hx]
  refine norm_sq_sum_of_pairwise_zero s _ (fun i j hij => ?_)
  rcases hzero hij with hi | hj
  · exact Or.inl (by simp [hsmulx i, hi])
  · exact Or.inr (by simp [hsmulx j, hj])

private lemma ae_pairwise_zero {F : Type*} [NormedAddCommGroup F]
    (u : ℕ → Lp F 2 planeMeasure) (g : ℕ → Plane → F)
    (hrep : ∀ i, u i =ᵐ[planeMeasure] g i)
    (hsupp : ∀ i, tsupport (g i) ⊆ Metric.closedBall (translateCenter i) 1) :
    ∀ᵐ x ∂planeMeasure, Pairwise fun i j => u i x = 0 ∨ u j x = 0 := by
  filter_upwards [ae_all_iff.mpr hrep] with x hx
  intro i j hij
  by_contra! hn
  have hi : x ∈ Function.support (g i) := by
    rw [Function.mem_support, ← hx i]
    exact hn.1
  have hj : x ∈ Function.support (g j) := by
    rw [Function.mem_support, ← hx j]
    exact hn.2
  exact Set.disjoint_left.mp (balls_disjoint hij)
    (hsupp i (subset_tsupport _ hi)) (hsupp j (subset_tsupport _ hj))

private def fieldProjection : V domain →ₗ[ℝ] FieldL2 domain :=
  (H domain).subtype.comp ((LinearMap.fst ℝ _ _).comp (V domain).subtype)

private def derivativeProjection : V domain →ₗ[ℝ] DerivativeL2 domain :=
  (LinearMap.snd ℝ _ _).comp (V domain).subtype

set_option maxHeartbeats 1600000 in
private lemma graph_sum_norm_sq_le (s : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ i ∈ s, c i • graphSequence i‖ ^ 2 ≤
      (∑ i ∈ s, c i ^ 2) * (‖field_memLp.toLp field‖ ^ 2 +
        ‖derivative_memLp.toLp (fderiv ℝ field)‖ ^ 2) := by
  have hfields := ae_pairwise_zero fields translated
    (fun i => (translated_memLp i).coeFn_toLp) translated_support
  have hderivatives := ae_pairwise_zero derivatives (fun i => fderiv ℝ (translated i))
    derivatives_rep (fun i => (tsupport_fderiv_subset ℝ).trans (translated_support i))
  let z := ∑ i ∈ s, c i • graphSequence i
  have hfield_projection (i : ℕ) : fieldProjection (graphSequence i) = fields i := rfl
  have hderivative_projection (i : ℕ) :
      derivativeProjection (graphSequence i) = derivatives i := rfl
  have hf : ‖fieldProjection z‖ ^ 2 = (∑ i ∈ s, c i ^ 2) * ‖field_memLp.toLp field‖ ^ 2 := by
    simp only [z, map_sum, map_smul, hfield_projection]
    rw [lp_norm_sq_sum fields hfields]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, fields_norm, Finset.sum_mul]
  have hd : ‖derivativeProjection z‖ ^ 2 =
      (∑ i ∈ s, c i ^ 2) * ‖derivative_memLp.toLp (fderiv ℝ field)‖ ^ 2 := by
    simp only [z, map_sum, map_smul, hderivative_projection]
    rw [lp_norm_sq_sum derivatives hderivatives]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, derivatives_norm, Finset.sum_mul]
  change (max ‖fieldProjection z‖ ‖derivativeProjection z‖) ^ 2 ≤ _
  rw [mul_add]
  rcases le_total ‖fieldProjection z‖ ‖derivativeProjection z‖ with h | h
  · rw [max_eq_right h, hd]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h, hf]
    exact le_add_of_nonneg_right (by positivity)

private lemma weakly_null_of_sum_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (v : ℕ → X) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ (s : Finset ℕ) (c : ℕ → ℝ),
      ‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ (∑ i ∈ s, c i ^ 2) * C)
    (ℓ : X →L[ℝ] ℝ) : Tendsto (fun m => ℓ (v m)) atTop (𝓝 (ℓ 0)) := by
  obtain ⟨M, _, hM⟩ := ℓ.bound
  let c (m : ℕ) := ℓ (v m)
  have hsum : Summable (fun i => c i ^ 2) := by
    refine summable_of_sum_le (c := M ^ 2 * C) (fun i => sq_nonneg (c i)) (fun s => ?_)
    let A := ∑ i ∈ s, c i ^ 2
    have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => sq_nonneg (c i))
    change A ≤ M ^ 2 * C
    by_cases hpos : 0 < A
    · let z := ∑ i ∈ s, c i • v i
      have hz : ℓ z = A := by
        simp only [z, A, map_sum, map_smul, smul_eq_mul, pow_two, c]
      have hbound := hM z
      rw [hz, Real.norm_eq_abs, abs_of_nonneg hA] at hbound
      have hgraph : ‖z‖ ^ 2 ≤ A * C := hv s c
      refine le_of_mul_le_mul_right ?_ hpos
      calc
        A * A = A ^ 2 := (pow_two A).symm
        _ ≤ (M * ‖z‖) ^ 2 := pow_le_pow_left₀ hA hbound 2
        _ = M ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ _
        _ ≤ M ^ 2 * (A * C) := mul_le_mul_of_nonneg_left hgraph (sq_nonneg M)
        _ = M ^ 2 * C * A := by ring
    · exact (le_of_not_gt hpos).trans (mul_nonneg (sq_nonneg _) hC)
  rw [map_zero]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, c]
    using h

private lemma graph_weakly_null (ℓ : V domain →L[ℝ] ℝ) :
    Tendsto (fun m => ℓ (graphSequence m)) atTop (𝓝 (ℓ 0)) :=
  @weakly_null_of_sum_bound (V domain) _ (Submodule.normedSpace (V domain))
    graphSequence _ (by positivity) graph_sum_norm_sq_le ℓ

end SolenoidalCounterexample

open SolenoidalCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242028.main) := by
  intro h
  obtain ⟨s, _, hs⟩ := h 2 domain 2 isOpen_univ le_rfl (by simp [HasContDiffFrontier])
    graphSequence 0 graph_weakly_null
  change Tendsto (fun m => (graphSequence (s m)).1.1) atTop (𝓝 (0 : H domain)) at hs
  have hn := (continuous_norm.tendsto (0 : H domain)).comp hs
  change Tendsto (fun m => ‖fields (s m)‖) atTop (𝓝 ‖(0 : H domain)‖) at hn
  simp only [norm_zero, fields_norm] at hn
  exact field_norm_pos.ne' (tendsto_nhds_unique tendsto_const_nhds hn)

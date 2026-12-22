import OMAStatements.S_mo_445563

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace unitInterval Manifold


namespace MinimizerSensitivityProof

open OMA.S_mo_445563

section

theorem deficit (t m : ℝ) :
    energy t (shift t) + (m - shift t)^2 / 2 ≤ energy t m := by
  by_cases ht : t ≤ 0
  · by_cases hm : m ≤ 0
    · simp only [energy, shift, if_pos ht, max_eq_right ht, max_eq_right hm]
      nlinarith
    · simp only [energy, shift, if_pos ht, max_eq_right ht, max_eq_left (le_of_not_ge hm)]
      nlinarith [sq_nonneg m]
  · have hp : 0 ≤ t / 2 := by linarith
    by_cases hm : m ≤ 0
    · simp only [energy, shift, if_neg ht, max_eq_left hp, max_eq_right hm]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge ht) hm, sq_nonneg t]
    · simp only [energy, shift, if_neg ht, max_eq_left hp, max_eq_left (le_of_not_ge hm)]
      nlinarith [sq_nonneg (m - t / 2)]

theorem shift_not_differentiable : ¬ DifferentiableAt ℝ shift 0 := by
  intro hd
  have hl : HasDerivWithinAt shift 1 (Set.Iic 0) 0 := by
    apply (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
    · intro x hx
      exact if_pos hx
    · exact if_pos le_rfl
  have hr : HasDerivWithinAt shift (1 / 2) (Set.Ici 0) 0 := by
    apply ((hasDerivAt_id (0 : ℝ)).div_const 2).hasDerivWithinAt.congr
    · intro x hx
      change 0 ≤ x at hx
      rcases hx.eq_or_lt with rfl | hx
      · simp [shift]
      · exact if_neg (not_le.mpr hx)
    · simp [shift]
  have h₁ := hl.derivWithin (uniqueDiffWithinAt_Iic 0)
  have h₂ := hr.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [hd.derivWithin (uniqueDiffWithinAt_Iic 0)] at h₁
  rw [hd.derivWithin (uniqueDiffWithinAt_Ici 0)] at h₂
  linarith

end

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem mean_translate (u e : H) (he : ‖e‖ = 1) (s : ℝ) :
    meanShift u e (u + s • e) = s := by
  simp [meanShift, real_inner_smul_right, he]

theorem loss_translate (u e : H) (he : ‖e‖ = 1) (t s : ℝ) :
    loss u e t (u + s • e) = energy t s := by
  simp [loss, energy, mean_translate u e he, norm_smul, he, Real.norm_eq_abs, sq_abs]

theorem loss_deficit (u e : H) (he : ‖e‖ = 1) (t : ℝ) (x : H) :
    loss u e t (u + shift t • e) + ‖x - (u + shift t • e)‖^2 / 2 ≤ loss u e t x := by
  have h := deficit t (meanShift u e x)
  rw [loss_translate u e he, ← sub_sub]
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm e (x - u), norm_smul, he]
  simp only [Real.norm_eq_abs, mul_one, sq_abs]
  change energy t (shift t) + (‖x-u‖^2 - 2 * (shift t * meanShift u e x) + (shift t)^2) / 2 ≤ _
  unfold energy at h ⊢
  unfold loss
  nlinarith only [h]

theorem pos_sq_jensen {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (x y : ℝ) :
    (max (a*x + b*y) 0)^2 ≤ a*(max x 0)^2 + b*(max y 0)^2 := by
  have hm : max (a*x+b*y) 0 ≤ a*max x 0+b*max y 0 := by
    apply max_le
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · positivity
  have hj := (convexOn_pow (𝕜 := ℝ) 2).2
    (show max x 0 ∈ Set.Ici 0 from le_max_right x 0)
    (show max y 0 ∈ Set.Ici 0 from le_max_right y 0) ha hb hab
  exact (pow_le_pow_left₀ (le_max_right _ _) hm 2).trans hj

theorem loss_strong (u e : H) (t : ℝ) (S : Set H) (hS : Convex ℝ S) :
    StrongConvexOn S 1 (loss u e t) := by
  apply strongConvexOn_iff_convex.mpr
  refine ⟨hS, ?_⟩
  intro x hx y hy a b ha hb hab
  have hm : meanShift u e (a • x + b • y) = a * meanShift u e x + b * meanShift u e y := by
    simp only [meanShift, inner_sub_right, inner_add_right, real_inner_smul_right]
    nlinarith only [congrArg (fun k : ℝ => k * ⟪e,u⟫_ℝ) hab]
  have hj := pos_sq_jensen ha hb hab (meanShift u e x) (meanShift u e y)
  simp only [loss, hm, norm_sub_sq_real, inner_add_left, real_inner_smul_left, smul_eq_mul]
  nlinarith only [hj, congrArg (fun k : ℝ => k * ‖u‖^2) hab]

theorem minimizer_not_differentiable (u e : H) (he : ‖e‖ = 1) :
    ¬ DifferentiableAt ℝ (fun t : ℝ => u + shift t • e) 0 := by
  intro hd
  have hm := ((innerSL ℝ e).differentiableAt.comp 0 (hd.sub_const u))
  apply shift_not_differentiable
  have hfun : (fun t : ℝ => (innerSL ℝ e) ((u + shift t • e) - u)) = shift :=
    funext fun t => mean_translate u e he (shift t)
  rw [← hfun]
  exact hm

end

section

theorem quantiles_convex : Convex ℝ quantiles := by
  rintro x ⟨f,hf,hx⟩ y ⟨g,hg,hy⟩ a b ha hb _
  refine ⟨fun z => a * f z + b * g z, ?_, ?_⟩
  · intro i hi j hj hij
    exact add_le_add (mul_le_mul_of_nonneg_left (hf hi hj hij) ha)
      (mul_le_mul_of_nonneg_left (hg hi hj hij) hb)
  · filter_upwards [Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x,
      Lp.coeFn_smul b y, hx, hy] with i h hs ht hu hv
    change (a • x + b • y) i = a * f i + b * g i
    change (a • x + b • y) i = (a • x) i + (b • y) i at h
    change (a • x) i = a * x i at hs
    change (b • y) i = b * y i at ht
    rw [h, hs, ht, hu, hv]

theorem unit_memLp : MemLp (fun z : I => (z : ℝ)) 2 volume :=
  MemLp.of_bound continuous_subtype_val.aestronglyMeasurable 1 <|
    Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg x.2.1] using x.2.2

theorem norm_oneQ : ‖oneQ‖ = 1 := by simp [oneQ, Lp.norm_const]

theorem translate_ae (s : ℝ) : ⇑(uniformQ + s • oneQ) =ᵐ[volume] fun z : I => (z : ℝ) + s := by
  filter_upwards [Lp.coeFn_add uniformQ (s • oneQ), Lp.coeFn_smul s oneQ,
    unit_memLp.coeFn_toLp, Lp.coeFn_const (p := 2) (μ := (volume : Measure I)) (c := (1 : ℝ))]
    with z h hs hu he
  change (uniformQ + s • oneQ) z = uniformQ z + (s • oneQ) z at h
  change (s • oneQ) z = s * oneQ z at hs
  change uniformQ z = (z : ℝ) at hu
  change oneQ z = 1 at he
  rw [h, hs, hu, he, mul_one]

theorem translate_density (s : ℝ) : uniformQ + s • oneQ ∈ densityQuantiles := by
  refine ⟨⟨_, ?_, translate_ae s⟩, ?_⟩
  · intro i _ j _ hij
    exact add_le_add_left (show (i : ℝ) ≤ j from hij) s
  · unfold law
    rw [Measure.map_congr (translate_ae s)]
    change (volume : Measure I).map ((fun y : ℝ => y+s) ∘ ((↑) : I → ℝ)) ≪ volume
    have hadd : Measurable (fun y : ℝ => y+s) := measurable_id.add_const s
    rw [← Measure.map_map hadd measurable_subtype_coe,
      unitInterval.measurePreserving_coe.map_eq]
    have h := Measure.map_mono (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Set.Icc 0 1))
      hadd
    apply Measure.absolutelyContinuous_of_le
    simpa [(measurePreserving_add_right (volume : Measure ℝ) s).map_eq] using h

end

section

theorem posSq_hasDeriv (z : ℝ) :
    HasDerivAt (fun x : ℝ => (max x 0)^2) (2 * max z 0) z := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [max_eq_right hy.le]
  · simp only [max_self, mul_zero]
    have hl : HasDerivWithinAt (fun x : ℝ => (max x 0)^2) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      · intro x hx
        simp [max_eq_right (show x ≤ 0 from hx)]
      · simp
    have hr : HasDerivWithinAt (fun x : ℝ => (max x 0)^2) 0 (Ici 0) 0 := by
      have hp : HasDerivAt (fun x : ℝ => x^2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      apply hp.hasDerivWithinAt.congr
      · intro x hx
        simp [max_eq_left (show 0 ≤ x from hx)]
      · simp
    simpa [Iic_union_Ici] using hl.union hr
  · rw [max_eq_left h.le]
    have hp : HasDerivAt (fun x : ℝ => x^2) (2*z) z := by simpa using hasDerivAt_pow 2 z
    apply hp.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    simp [max_eq_left hy.le]

theorem posSq_C1 : ContDiff ℝ 1 (fun x : ℝ => (max x 0)^2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z => (posSq_hasDeriv z).differentiableAt, ?_⟩
  have h : deriv (fun x : ℝ => (max x 0)^2) = (fun z => 2 * max z 0) :=
    funext fun z => (posSq_hasDeriv z).deriv
  rw [h]
  exact continuous_const.mul (continuous_id.max continuous_const)

theorem loss_C1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u e : H) :
    ContDiff ℝ 1 (fun v : ℝ × H => loss u e v.1 v.2) := by
  have hshift : ContDiff ℝ 1 (fun v : ℝ × H => v.2-u) := contDiff_snd.sub contDiff_const
  have hm : ContDiff ℝ 1 (fun v : ℝ × H => meanShift u e v.2) :=
    (innerSL ℝ e).contDiff.comp hshift
  exact (((hshift.norm_sq ℝ).add (posSq_C1.comp hm)).div_const 2).sub (contDiff_fst.mul hm)

end

section

variable {M N P E : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem minimum_of_stationary (c : OpenPartialHomeomorph N E) (f : N → ℝ)
    {z : E} (hz : z ∈ c.target) (hf : HasFDerivAt (f ∘ c.symm) (0 : E →L[ℝ] ℝ) z)
    (hc : ConvexPaths c f (c.symm z)) (y : N) : f (c.symm z) ≤ f y := by
  obtain ⟨g,h0,h1,hcont,hd,hconv⟩ := hc y
  have hcz : (c ∘ g) 0 = z := by simp [Function.comp_apply, h0, c.right_inv hz]
  have hchain := (hf.comp_hasDerivAt_of_eq 0 hd.hasDerivAt hcz.symm)
  have hsource : ∀ᶠ t in 𝓝 0, g t ∈ c.source :=
    hcont (c.open_source.mem_nhds (h0 ▸ c.map_target hz))
  have heq : f ∘ g =ᶠ[𝓝 0] (f ∘ c.symm) ∘ (c ∘ g) := by
    filter_upwards [hsource] with t ht
    simp [Function.comp_apply, c.left_inv ht]
  have hf0 : HasDerivAt (f ∘ g) 0 0 := by
    exact (show HasDerivAt ((f ∘ c.symm) ∘ (c ∘ g)) 0 0 from by simpa using hchain).congr_of_eventuallyEq heq
  have hs := hconv.le_slope_of_hasDerivAt (x := (0 : ℝ)) (y := 1)
    (by simp) (by simp) zero_lt_one hf0
  simpa [slope_def_field, Function.comp_def, h0, h1, sub_nonneg] using hs

theorem chart_sensitivity (p : OpenPartialHomeomorph M P) (c : OpenPartialHomeomorph N E)
    (F : M → N → ℝ) (best : M → N) (a : M) (ha : a ∈ p.source) (hx : best a ∈ c.source)
    (hbest : ∀ a x, (∀ y, F a x ≤ F a y) ↔ x = best a)
    (hpath : ∀ b ∈ p.target, ∀ z ∈ c.target, ConvexPaths c (F (p.symm b)) (c.symm z))
    (hsmooth : ∀ b ∈ p.target, ∀ z ∈ c.target, DifferentiableAt ℝ ((F (p.symm b)) ∘ c.symm) z)
    (J : P × E →L[ℝ] (E →L[ℝ] ℝ))
    (hJ : HasStrictFDerivAt (station p c F) J (p a, c (best a)))
    (hinv : (J ∘L .inr ℝ P E).IsInvertible) :
    ContinuousAt best a ∧ HasStrictFDerivAt (c ∘ best ∘ p.symm)
      (-(J ∘L .inr ℝ P E).inverse ∘L (J ∘L .inl ℝ P E)) (p a) := by
  let sol := hJ.implicitFunctionOfProdDomain hinv
  have hz : station p c F (p a, c (best a)) = 0 := by
    unfold station
    apply IsLocalMin.fderiv_eq_zero
    apply Eventually.of_forall
    intro z
    change F (p.symm (p a)) (c.symm (c (best a))) ≤ F (p.symm (p a)) (c.symm z)
    rw [p.left_inv ha, c.left_inv hx]
    exact (hbest a _).mpr rfl _
  have ht : Tendsto sol (𝓝 (p a)) (𝓝 (c (best a))) := hJ.tendsto_implicitFunctionOfProdDomain hinv
  have hzF := hJ.eventually_apply_implicitFunctionOfProdDomain hinv
  have localBest : ∀ᶠ b in 𝓝 (p a), best (p.symm b) = c.symm (sol b) ∧ sol b ∈ c.target := by
    filter_upwards [p.open_target.mem_nhds (p.map_source ha), ht (c.open_target.mem_nhds (c.map_source hx)), hzF]
      with b hb hsol hzero
    refine ⟨Eq.symm ((hbest _ _).1 ?_), hsol⟩
    apply minimum_of_stationary c _ hsol _ (hpath b hb _ hsol)
    have hd := (hsmooth b hb _ hsol).hasFDerivAt
    have hz' : station p c F (b, sol b) = 0 := hzero.trans hz
    rwa [show fderiv ℝ ((F (p.symm b)) ∘ c.symm) (sol b) = 0 from hz'] at hd
  constructor
  · apply (p.symm.continuousAt_iff_continuousAt_comp_right ha).mpr
    rw [p.symm_symm]
    change Tendsto (best ∘ p.symm) (𝓝 (p a)) (𝓝 (best (p.symm (p a))))
    rw [p.left_inv ha]
    have hc' := (c.continuousAt_symm (c.map_source hx)).tendsto.comp ht
    rw [c.left_inv hx] at hc'
    exact hc'.congr' (localBest.mono fun _ h => h.1.symm)
  · apply (hJ.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).congr_of_eventuallyEq
    filter_upwards [localBest] with b hb
    change sol b = c (best (p.symm b))
    rw [hb.1, c.right_inv hb.2]

end

section

theorem tangent_sensitivity {P E M N : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace M] [ChartedSpace P M] [TopologicalSpace N] [ChartedSpace E N]
    (F : M → N → ℝ) (best : M → N) (a : M)
    (hbest : ∀ b x, (∀ y, F b x ≤ F b y) ↔ x = best b)
    (hpath : ∀ b ∈ (chartAt P a).target, ∀ z ∈ (chartAt E (best a)).target,
      ConvexPaths (chartAt E (best a)) (F ((chartAt P a).symm b)) ((chartAt E (best a)).symm z))
    (hsmooth : ∀ b ∈ (chartAt P a).target, ∀ z ∈ (chartAt E (best a)).target,
      DifferentiableAt ℝ (F ((chartAt P a).symm b) ∘ (chartAt E (best a)).symm) z)
    (J : P × E →L[ℝ] (E →L[ℝ] ℝ))
    (hJ : HasStrictFDerivAt (station (chartAt P a) (chartAt E (best a)) F) J
      (chartAt P a a, chartAt E (best a) (best a)))
    (hinv : (J ∘L .inr ℝ P E).IsInvertible) :
    HasMFDerivAt 𝓘(ℝ,P) 𝓘(ℝ,E) best a
      (-(J ∘L .inr ℝ P E).inverse ∘L (J ∘L .inl ℝ P E)) := by
  have h := chart_sensitivity (chartAt P a) (chartAt E (best a)) F best a
    (mem_chart_source _ _) (mem_chart_source _ _) hbest hpath hsmooth J hJ hinv
  exact ⟨h.1,h.2.hasFDerivAt.hasFDerivWithinAt⟩

end

section

theorem station_C2 {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : P × E → ℝ) (v : P × E)
    (h : ContDiffAt ℝ 2 f v) :
    ContDiffAt ℝ 1 (fun w : P × E => fderiv ℝ (fun y => f (w.1,y)) w.2) v := by
  let g := fun (w : P × E) (y : E) => f (w.1,y)
  have hc : ContDiffAt ℝ 2 (Function.uncurry g) (v,v.2) :=
    h.comp _ ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  exact hc.fderiv (g := Prod.snd) contDiffAt_snd (by norm_num)

theorem raise_at_critical {V D H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {v : V} {G : V → D →L[ℝ] H} {G' : V →L[ℝ] (D →L[ℝ] H)}
    {s : V → D} {J : V →L[ℝ] D}
    (hG : HasStrictFDerivAt G G' v) (hJ : HasStrictFDerivAt s J v) (hzero : s v = 0) :
    HasStrictFDerivAt (fun w => G w (s w)) ((G v).comp J) v := by
  simpa [hzero] using hG.clm_apply hJ

theorem tangent_C2 {P E M N : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace M] [ChartedSpace P M] [TopologicalSpace N] [ChartedSpace E N]
    (F : M → N → ℝ) (best : M → N) (a : M)
    (hbest : ∀ b x, (∀ y, F b x ≤ F b y) ↔ x = best b)
    (hpath : ∀ b ∈ (chartAt P a).target, ∀ z ∈ (chartAt E (best a)).target,
      ConvexPaths (chartAt E (best a)) (F ((chartAt P a).symm b)) ((chartAt E (best a)).symm z))
    (hsmooth : ∀ b ∈ (chartAt P a).target, ∀ z ∈ (chartAt E (best a)).target,
      DifferentiableAt ℝ (F ((chartAt P a).symm b) ∘ (chartAt E (best a)).symm) z)
    (hf : ContDiffAt ℝ 2
      (fun v : P × E => F ((chartAt P a).symm v.1) ((chartAt E (best a)).symm v.2))
      (chartAt P a a, chartAt E (best a) (best a)))
    (J : P × E →L[ℝ] (E →L[ℝ] ℝ))
    (hJ : J = fderiv ℝ (station (chartAt P a) (chartAt E (best a)) F)
      (chartAt P a a, chartAt E (best a) (best a)))
    (hinv : (J ∘L .inr ℝ P E).IsInvertible) :
    HasMFDerivAt 𝓘(ℝ,P) 𝓘(ℝ,E) best a
      (-(J ∘L .inr ℝ P E).inverse ∘L (J ∘L .inl ℝ P E)) := by
  apply tangent_sensitivity F best a hbest hpath hsmooth J _ hinv
  rw [hJ]
  exact (station_C2 _ _ hf).hasStrictFDerivAt (by simp)

end

section

theorem distance_zero (t : ℝ) : dist (optimal t) (optimal 0) = |shift t| := by
  simp [optimal, show shift 0 = 0 by simp [shift], dist_eq_norm, norm_smul, norm_oneQ]

theorem no_metric_speed :
    ¬ ∃ v : ℝ, Tendsto (fun t : ℝ => dist (optimal t) (optimal 0) / |t|) (𝓝[≠] 0) (𝓝 v) := by
  rintro ⟨v,h⟩
  have hl : Tendsto (fun t : ℝ => dist (optimal t) (optimal 0) / |t|) (𝓝[<] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t < 0 at ht
    simp [distance_zero, shift, ht.le, ne_of_lt ht]
  have hr : Tendsto (fun t : ℝ => dist (optimal t) (optimal 0) / |t|) (𝓝[>] 0) (𝓝 (1/2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    simp [distance_zero, shift, not_le.mpr ht, abs_of_pos ht, abs_of_pos (half_pos ht)]
    field_simp
  have h₁ := tendsto_nhds_unique hl (h.mono_left (nhdsLT_le_nhdsNE 0))
  have h₂ := tendsto_nhds_unique hr (h.mono_left (nhdsGT_le_nhdsNE 0))
  linarith

theorem optimal_iff (t : ℝ) (x : QuantileSpace) (hx : x ∈ densityQuantiles) :
    (∀ y ∈ densityQuantiles, loss uniformQ oneQ t x ≤ loss uniformQ oneQ t y) ↔ x = optimal t := by
  constructor
  · intro h
    have h₁ := loss_deficit uniformQ oneQ norm_oneQ t x
    have h₂ := h _ (translate_density (shift t))
    have h₃ : ‖x - optimal t‖ = 0 := by
      change loss uniformQ oneQ t (optimal t) + ‖x - optimal t‖ ^2 /2 ≤ _ at h₁
      change loss uniformQ oneQ t x ≤ loss uniformQ oneQ t (optimal t) at h₂
      nlinarith only [h₁,h₂,sq_nonneg ‖x-optimal t‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp h₃)
  · rintro rfl y _
    have h := loss_deficit uniformQ oneQ norm_oneQ t y
    change loss uniformQ oneQ t (optimal t) + ‖y - optimal t‖^2 /2 ≤ _ at h
    linarith [sq_nonneg ‖y-optimal t‖]

end

section

theorem interpolant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) {r : ℝ} (hr : 0 ≤ r)
    (h₀ : dist z x = r * dist y x) (h₁ : dist z y = (1-r) * dist y x) :
    z = (1-r) • x + r • y := by
  simp only [dist_eq_norm] at h₀ h₁
  have h := norm_sub_sq_real (z-x) (y-x)
  rw [sub_sub_sub_cancel_right, h₁,h₀] at h
  have hnorm : ‖(z-x) - r • (y-x)‖^2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, h₀]
    nlinarith only [congrArg (fun a : ℝ => r*a) h]
  have he : (z-x) - r • (y-x) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  calc z = x + ((z-x) - r • (y-x)) + r • (y-x) := by abel
       _ = (1-r) • x + r • y := by rw [he]; module

theorem geodesic_inequality (t r : ℝ) (hr : r ∈ Icc 0 1) {x y : QuantileSpace}
    (hx : x ∈ quantiles) (hy : y ∈ quantiles) (z : QuantileSpace)
    (h₀ : dist z x = r * dist y x) (h₁ : dist z y = (1-r) * dist y x) :
    loss uniformQ oneQ t z ≤ (1-r)*loss uniformQ oneQ t x + r*loss uniformQ oneQ t y -
      r*(1-r)*dist x y ^2 / 2 := by
  rw [interpolant x y z hr.1 h₀ h₁]
  have h := (loss_strong uniformQ oneQ t quantiles quantiles_convex).2 hx hy
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  simp only [smul_eq_mul] at h
  rw [dist_eq_norm]
  linarith only [h]

end

section

theorem hessian_invertible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (B : H →L[ℝ] (H →L[ℝ] ℝ)) (hB : IsCoercive B) :
    B.IsInvertible := by
  refine ⟨hB.continuousLinearEquivOfBilin.trans (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv, ?_⟩
  ext v w
  exact hB.continuousLinearEquivOfBilin_apply v w

theorem scalar_case :
    ContDiff ℝ 1 (fun v : ℝ × ℝ => energy v.1 v.2) ∧
    (∀ t : ℝ, StrongConvexOn Set.univ 1 (energy t)) ∧
    (∀ t x : ℝ, (∀ y, energy t x ≤ energy t y) ↔ x = shift t) ∧
    ¬ DifferentiableAt ℝ shift 0 := by
  have ident (t x : ℝ) : loss (0 : ℝ) 1 t x = energy t x := by
    simp [loss, energy, meanShift, Real.norm_eq_abs, sq_abs]
  refine ⟨?_,?_,?_,shift_not_differentiable⟩
  · simpa only [ident] using loss_C1 (0 : ℝ) 1
  · intro t
    have heq : loss (0 : ℝ) 1 t = energy t := funext (ident t)
    rw [← heq]
    exact loss_strong _ _ _ _ convex_univ
  · intro t x
    constructor
    · intro h
      have h₁ := h (shift t)
      have h₂ := deficit t x
      nlinarith only [h₁,h₂,sq_nonneg (x - shift t)]
    · rintro rfl y
      linarith [deficit t y, sq_nonneg (y-shift t)]

end

end MinimizerSensitivityProof

open OMA.S_mo_445563 MinimizerSensitivityProof in
theorem OMA.solution : type_of% @OMA.S_mo_445563.main := by
  exact ⟨@tangent_C2, @raise_at_critical, @hessian_invertible, scalar_case, loss_C1 uniformQ oneQ,
    fun t => loss_strong uniformQ oneQ t quantiles quantiles_convex, @geodesic_inequality,
    fun t => translate_density (shift t), optimal_iff,
    minimizer_not_differentiable uniformQ oneQ norm_oneQ, no_metric_speed⟩

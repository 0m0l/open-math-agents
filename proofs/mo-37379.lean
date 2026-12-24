import OMAStatements.S_mo_37379
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic

open OMA.S_mo_37379 Set unitInterval

private noncomputable def realSlopeNormal (r : ℝ) : Ambient 2 := ![-(r : ℂ), 1]

private def vertical : Ambient 2 := ![1, 0]

private def arrangement : Set (Ambient 2) := Set.range realSlopeNormal ∪ {vertical}

private theorem eval_slope (r : ℝ) (z : Ambient 2) :
    evaluate (realSlopeNormal r) z = z 1 - (r : ℂ) * z 0 := by
  simp [evaluate, realSlopeNormal, Fin.sum_univ_two, sub_eq_add_neg, add_comm]

private theorem eval_vertical (z : Ambient 2) : evaluate vertical z = z 0 := by
  simp [evaluate, vertical, Fin.sum_univ_two]

private theorem vertical_mem : vertical ∈ arrangement := Or.inr rfl

private theorem slope_mem (r : ℝ) : realSlopeNormal r ∈ arrangement := Or.inl ⟨r, rfl⟩

private theorem normal_nonzero (a : Ambient 2) (ha : a ∈ arrangement) : a ≠ 0 := by
  rcases ha with ⟨r, rfl⟩ | h
  · intro h
    have eq := congrFun h 1
    simp [realSlopeNormal] at eq
  · have eq : a = vertical := h
    subst a
    intro h
    have eq := congrFun h 0
    simp [vertical] at eq

private theorem infinite_hyperplanes : (hyperplane '' arrangement).Infinite := by
  have hinj : Function.Injective (fun r => hyperplane (realSlopeNormal r)) := by
    intro r s h
    change hyperplane (realSlopeNormal r) = hyperplane (realSlopeNormal s) at h
    let w : Ambient 2 := ![1, (r : ℂ)]
    have hm : w ∈ hyperplane (realSlopeNormal r) := by
      change evaluate (realSlopeNormal r) w = 0
      simp [eval_slope, w]
    rw [h] at hm
    change evaluate (realSlopeNormal s) w = 0 at hm
    rw [eval_slope] at hm
    have eq : (r : ℂ) - (s : ℂ) = 0 := by simpa [w] using hm
    exact_mod_cast sub_eq_zero.mp eq
  have hsub : Set.range (fun r => hyperplane (realSlopeNormal r)) ⊆ hyperplane '' arrangement := by
    rintro _ ⟨r, rfl⟩
    exact ⟨realSlopeNormal r, slope_mem r, rfl⟩
  exact (Set.infinite_range_of_injective hinj).mono hsub

private abbrev U := complement arrangement

private theorem complement_iff (z : Ambient 2) :
    z ∈ U ↔ z 0 ≠ 0 ∧ (z 1 / z 0).im ≠ 0 := by
  constructor
  · intro h
    have hz : z 0 ≠ 0 := by simpa [eval_vertical] using h vertical vertical_mem
    refine ⟨hz, ?_⟩
    intro him
    let r := (z 1 / z 0).re
    have hdiv : z 1 / z 0 = (r : ℂ) := Complex.ext rfl (by simpa using him)
    have heq := (div_eq_iff hz).mp hdiv
    exact h (realSlopeNormal r) (slope_mem r) (by rw [eval_slope, heq, sub_self])
  · rintro ⟨hz, him⟩ a ha
    rcases ha with ⟨r, rfl⟩ | h
    · intro heq
      rw [eval_slope, sub_eq_zero] at heq
      have hdiv : z 1 / z 0 = (r : ℂ) := (div_eq_iff hz).mpr heq
      exact him (by rw [hdiv]; simp)
    · have eq : a = vertical := h
      simpa [eq, eval_vertical] using hz

private theorem open_complement : IsOpen U := by
  let s : Set (Ambient 2) := {z | z 0 ≠ 0}
  have hs : IsOpen s := isOpen_ne_fun (continuous_apply 0) continuous_const
  have hc : ContinuousOn (fun z : Ambient 2 => (z 1 / z 0).im) s :=
    Complex.continuous_im.comp_continuousOn
      ((continuous_apply 1).continuousOn.div (continuous_apply 0).continuousOn (fun _ hz => hz))
  have ho := hc.isOpen_inter_preimage hs (isOpen_ne (x := (0 : ℝ)))
  convert ho using 1
  ext z
  exact complement_iff z

private noncomputable def proj : C(U, Punctured) :=
  ⟨fun z => ⟨z.val 0, (complement_iff z.val |>.mp z.property).1⟩,
    ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _⟩

private noncomputable def ratio : C(U, ℂ) :=
  ⟨fun z => z.val 1 / z.val 0,
    ((continuous_apply 1).comp continuous_subtype_val).div
      ((continuous_apply 0).comp continuous_subtype_val)
      fun z => (complement_iff z.val |>.mp z.property).1⟩

private theorem ratio_ne (x : U) : (ratio x).im ≠ 0 :=
  (complement_iff x.val |>.mp x.property).2

private noncomputable def chart (z : Punctured) (w : ℂ) (hw : w.im ≠ 0) : U :=
  ⟨![z.val, z.val * w], (complement_iff _).mpr
    ⟨z.property, by
      change ((z.val * w) / z.val).im ≠ 0
      rw [mul_comm z.val, mul_div_cancel_right₀ _ z.property]
      exact hw⟩⟩

private theorem chart_continuous {X : Type} [TopologicalSpace X] (z : X → Punctured)
    (w : X → ℂ) (h : ∀ x, (w x).im ≠ 0) (hz : Continuous z) (hw : Continuous w) :
    Continuous fun x => chart (z x) (w x) (h x) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_subtype_val.comp hz
  · exact (continuous_subtype_val.comp hz).mul hw

private theorem chart_ratio (z : Punctured) (w : ℂ) (h : w.im ≠ 0) :
    ratio (chart z w h) = w := by
  change z.val * w / z.val = w
  rw [mul_comm z.val, mul_div_cancel_right₀ _ z.property]

private theorem chart_proj_ratio (x : U) : chart (proj x) (ratio x) (ratio_ne x) = x := by
  apply Subtype.ext
  funext i
  fin_cases i
  · rfl
  · change x.val 0 * (x.val 1 / x.val 0) = x.val 1
    exact (mul_comm _ _).trans (div_mul_cancel₀ _ (proj x).property)

private def halfPlaneCenter (b : Bool) : ℂ := if b then Complex.I else -Complex.I

private def region (b : Bool) (w : ℂ) : Prop :=
  if b then 0 < w.im else w.im < 0

private theorem center_region (b : Bool) : region b (halfPlaneCenter b) := by
  cases b <;> norm_num [region, halfPlaneCenter]

private theorem region_ne {b : Bool} {w : ℂ} (h : region b w) : w.im ≠ 0 := by
  cases b
  · exact ne_of_lt h
  · exact ne_of_gt h

private theorem region_overlap {b c : Bool} {w : ℂ} (hb : region b w) (hc : region c w) :
    b = c := by
  cases b <;> cases c <;> simp_all [region] <;> linarith

private noncomputable def sectionAt (b : Bool) : C(Punctured, U) :=
  ⟨fun z => chart z (halfPlaneCenter b) (region_ne (center_region b)),
    chart_continuous id _ (fun _ => region_ne (center_region b)) continuous_id continuous_const⟩

private noncomputable abbrev base (b : Bool) : U := sectionAt b unitPoint

private theorem proj_section (b : Bool) (z : Punctured) : proj (sectionAt b z) = z :=
  Subtype.ext rfl

private theorem ratio_base (b : Bool) : ratio (base b) = halfPlaneCenter b :=
  chart_ratio unitPoint _ (region_ne (center_region b))

private noncomputable def blend (t : I) (u v : ℂ) : ℂ :=
  ((1 - (t : ℝ) : ℝ) : ℂ) * u + ((t : ℝ) : ℂ) * v

private theorem blend_zero (u v : ℂ) : blend 0 u v = u := by
  simp [blend]

private theorem blend_one (u v : ℂ) : blend 1 u v = v := by
  simp [blend]

private theorem blend_same (t : I) (u : ℂ) : blend t u u = u := by
  simp only [blend, Complex.ofReal_sub, Complex.ofReal_one]
  ring

private theorem blend_region {b : Bool} {u v : ℂ} (hu : region b u) (hv : region b v)
    (t : I) : region b (blend t u v) := by
  have h₀ := t.property.1
  have h₁ := t.property.2
  have him : (blend t u v).im = (1 - (t : ℝ)) * u.im + (t : ℝ) * v.im := by
    simp [blend, Complex.add_im, Complex.mul_im]
  cases b <;> simp only [region, Bool.false_eq_true, if_false, if_true] at * <;> rw [him]
  · by_cases ht : (t : ℝ) = 0
    · simpa [ht] using hu
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hu.le)
        (mul_neg_of_pos_of_neg (lt_of_le_of_ne h₀ (Ne.symm ht)) hv)
  · by_cases ht : (t : ℝ) = 0
    · simpa [ht] using hu
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hu.le)
        (mul_pos (lt_of_le_of_ne h₀ (Ne.symm ht)) hv)

private theorem continuous_blend {X : Type} [TopologicalSpace X] {t : X → I}
    {u v : X → ℂ} (ht : Continuous t) (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x => blend (t x) (u x) (v x) := by
  unfold blend
  fun_prop

private theorem path_stays {b : Bool} {x y : U} (p : Path x y)
    (hx : region b (ratio x)) (t : I) : region b (ratio (p t)) := by
  let f (s : I) : ℝ := (ratio (p s)).im
  have hcont : Continuous f := Complex.continuous_im.comp (ratio.continuous.comp p.continuous)
  have hord := (isPreconnected_range hcont).ordConnected
  have h0m : f 0 ∈ Set.range f := ⟨0, rfl⟩
  have htm : f t ∈ Set.range f := ⟨t, rfl⟩
  have hn : (0 : ℝ) ∉ Set.range f := by
    rintro ⟨s, hs⟩
    exact ratio_ne (p s) hs
  have h0 : region b (ratio (p 0)) := by simpa using hx
  cases b
  · change f 0 < 0 at h0
    change f t < 0
    by_contra! ht
    exact hn (hord.out h0m htm ⟨h0.le, ht⟩)
  · change 0 < f 0 at h0
    change 0 < f t
    by_contra! ht
    exact hn (hord.out htm h0m ⟨ht, h0.le⟩)

private theorem component_representatives (x : U) : ∃! b, Joined (base b) x := by
  have hr : ∃ b, region b (ratio x) := by
    rcases lt_or_gt_of_ne (ratio_ne x) with hl | hg
    · exact ⟨false, hl⟩
    · exact ⟨true, hg⟩
  obtain ⟨b, hb⟩ := hr
  have hp : PathConnectedSpace Punctured :=
    (unitsHomeomorphNeZero (G₀ := ℂ)).surjective.pathConnectedSpace
      (unitsHomeomorphNeZero (G₀ := ℂ)).continuous
  let p := PathConnectedSpace.somePath unitPoint (proj x)
  let w (t : I) := blend t (halfPlaneCenter b) (ratio x)
  let hw (t : I) := region_ne (blend_region (center_region b) hb t)
  refine ⟨b, ⟨{
    toFun := fun t => chart (p t) (w t) (hw t)
    continuous_toFun := chart_continuous _ _ _ p.continuous
      (continuous_blend continuous_id continuous_const continuous_const)
    source' := ?_
    target' := ?_ }⟩, ?_⟩
  · change chart (p 0) (blend 0 (halfPlaneCenter b) (ratio x)) _ = _
    simp only [p.source, blend_zero]
    rfl
  · change chart (p 1) (blend 1 (halfPlaneCenter b) (ratio x)) _ = _
    simp only [p.target, blend_one, chart_proj_ratio]
  · rintro c ⟨q⟩
    have hc : region c (ratio (base c)) := by rw [ratio_base]; exact center_region c
    have ht := path_stays q hc 1
    exact region_overlap (by simpa only [q.target] using ht) hb


private theorem mapped_loop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (h : f x = y) (p : Path x x) :
    FundamentalGroup.mapOfEq f h (Path.Homotopic.Quotient.mk p) =
      Path.Homotopic.Quotient.mk ((p.map f.continuous).cast h.symm h.symm) := by
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map]
  rfl

private noncomputable def sectionFG (b : Bool) :
    FundamentalGroup Punctured unitPoint →* FundamentalGroup U (base b) :=
  FundamentalGroup.mapOfEq (sectionAt b) rfl

private theorem section_surj (b : Bool) : Function.Surjective (sectionFG b) := by
  intro g
  refine Quotient.inductionOn g ?_
  intro α
  let β : Path unitPoint unitPoint :=
    (α.map proj.continuous).cast (proj_section b unitPoint).symm
      (proj_section b unitPoint).symm
  refine ⟨Path.Homotopic.Quotient.mk β, ?_⟩
  rw [sectionFG, mapped_loop]
  let γ : Path (base b) (base b) := (β.map (sectionAt b).continuous).cast rfl rfl
  change Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk α
  apply Quotient.sound
  have h₀ : region b (ratio (base b)) := by rw [ratio_base]; exact center_region b
  let w (q : I × I) := blend q.1 (halfPlaneCenter b) (ratio (α q.2))
  let hw (q : I × I) := region_ne
    (blend_region (center_region b) (path_stays α h₀ q.2) q.1)
  let H (q : I × I) : U := chart (proj (α q.2)) (w q) (hw q)
  have hH : Continuous H :=
    chart_continuous _ _ _ (proj.continuous.comp (α.continuous.comp continuous_snd))
      (continuous_blend continuous_fst continuous_const
        (ratio.continuous.comp (α.continuous.comp continuous_snd)))
  refine ⟨{
    toHomotopy := {
      toContinuousMap := ⟨H, hH⟩
      map_zero_left := ?_
      map_one_left := ?_ }
    prop' := ?_ }⟩
  · intro t
    change chart (proj (α t)) (blend 0 (halfPlaneCenter b) (ratio (α t))) _ = γ t
    simp only [blend_zero]
    rfl
  · intro t
    change chart (proj (α t)) (blend 1 (halfPlaneCenter b) (ratio (α t))) _ = α t
    simp only [blend_one, chart_proj_ratio]
  · intro t s hs
    have hs' : s = 0 ∨ s = 1 := hs
    have e : α s = base b := hs'.elim (fun h => h ▸ α.source) (fun h => h ▸ α.target)
    change H (t, s) = γ s
    have e' : γ s = base b := hs'.elim (fun h => h ▸ γ.source) (fun h => h ▸ γ.target)
    rw [e']
    change chart (proj (α s)) (blend t (halfPlaneCenter b) (ratio (α s))) _ = _
    simp only [e, ratio_base, blend_same]
    exact congrArg (sectionAt b) (proj_section b unitPoint)

private theorem normalize_on_section (a : arrangement) (b : Bool) (z : Punctured) :
    normalized a (base b) (sectionAt b z) = z := by
  apply Subtype.ext
  change evaluate a.val (sectionAt b z).val / evaluate a.val (base b).val = z.val
  have he : evaluate a.val (sectionAt b z).val =
      z.val * evaluate a.val (base b).val := by
    simp only [evaluate, Fin.sum_univ_two, sectionAt, base, chart, ContinuousMap.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, unitPoint]
    ring
  rw [he, mul_div_cancel_right₀ _ ((base b).property _ a.property)]

private theorem section_period (a : arrangement) (b : Bool)
    (g : FundamentalGroup Punctured unitPoint) :
    logClass base a b (Additive.ofMul (sectionFG b g)) = loopIncrement (Additive.ofMul g) := by
  refine Quotient.inductionOn g ?_
  intro p
  change loopIncrement (Additive.ofMul
    (FundamentalGroup.mapOfEq (y := unitPoint) (normalized a (base b))
         (Subtype.ext (div_self ((base b).property a.val a.property)))
         (sectionFG b (Path.Homotopic.Quotient.mk p)))) = _
  rw [sectionFG, mapped_loop, mapped_loop]
  congr 2
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  exact normalize_on_section a b (p t)

private noncomputable def deckStep : Deck :=
  ⟨2 * (Real.pi : ℂ) * Complex.I, AddSubgroup.mem_zmultiples _⟩

private theorem deckStep_ne : deckStep.val ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem increment_bij : Function.Bijective incrementHom :=
  ⟨Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_injective liftPoint,
    Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_surjective liftPoint⟩

private noncomputable def deckEquiv :
    FundamentalGroup Punctured unitPoint ≃* (Multiplicative Deck)ᵐᵒᵖ :=
  MulEquiv.ofBijective incrementHom increment_bij

private noncomputable def generator : FundamentalGroup Punctured unitPoint :=
  deckEquiv.symm (MulOpposite.op (Multiplicative.ofAdd deckStep))

private theorem increment_generator : loopIncrement (Additive.ofMul generator) = deckStep.val := by
  change ((deckEquiv generator).unop.toAdd : Deck).val = _
  rw [generator, deckEquiv.apply_symm_apply]
  rfl

private theorem generator_powers (g : FundamentalGroup Punctured unitPoint) :
    ∃ k : ℤ, generator ^ k = g := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((deckEquiv g).unop.toAdd : Deck).property
  refine ⟨k, deckEquiv.injective ?_⟩
  rw [map_zpow, generator, deckEquiv.apply_symm_apply]
  apply MulOpposite.unop_injective
  change Multiplicative.ofAdd (k • deckStep) = _
  apply congrArg Multiplicative.ofAdd
  apply Subtype.ext
  exact hk

private noncomputable def sample (b : Bool) : Additive (FundamentalGroup U (base b)) :=
  Additive.ofMul (sectionFG b generator)

private noncomputable def sampleValues : FirstCohomology base →ₗ[ℂ] (Bool → ℂ) where
  toFun χ b := χ b (sample b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem sample_injective : Function.Injective sampleValues := by
  intro χ ψ h
  funext b
  apply AddMonoidHom.ext
  intro g
  obtain ⟨p, hp⟩ := section_surj b g.toMul
  obtain ⟨k, rfl⟩ := generator_powers p
  have hg : g = k • sample b := by
    change g.toMul = (sectionFG b generator) ^ k
    rw [← map_zpow, hp]
  rw [hg, map_zsmul, map_zsmul]
  exact congrArg (k • ·) (congrFun h b)

private noncomputable def difference : FirstCohomology base →ₗ[ℂ] ℂ where
  toFun χ := sampleValues χ true - sampleValues χ false
  map_add' χ ψ := by
    simp only [map_add, Pi.add_apply]
    abel
  map_smul' c χ := by
    simp [map_smul, mul_sub]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37379.main) := by
  intro h
  have hfinite : Module.Finite ℂ (FirstCohomology base) :=
    Module.Finite.of_injective sampleValues sample_injective
  have hspan := h 2 arrangement normal_nonzero infinite_hyperplanes open_complement
    Bool base component_representatives hfinite
  have hz : Submodule.span ℂ (Set.range (logClass base)) ≤ LinearMap.ker difference := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change logClass base a true (sample true) - logClass base a false (sample false) = 0
    rw [sample, sample, section_period, section_period, sub_self]
  let χ : FirstCohomology base := fun b =>
    if b then logClass base ⟨vertical, vertical_mem⟩ b else 0
  have hχ : χ ∈ LinearMap.ker difference := hz (by rw [hspan]; exact Submodule.mem_top)
  change χ true (sample true) - χ false (sample false) = 0 at hχ
  simp only [χ, if_true, Bool.false_eq_true, if_false, AddMonoidHom.zero_apply, sub_zero] at hχ
  rw [sample, section_period, increment_generator] at hχ
  exact deckStep_ne hχ



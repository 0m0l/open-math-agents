import OMAStatements.S_mo_509638

-- Problem: Isotopy to achieve finite intersections
-- Upstream: formal-conjectures statements/mo-509638.lean:0 (declaration OMA.S_mo_509638.main)
-- Credit: @magician-blue

namespace OMA.FiniteIntersections

open Set Topology
open scoped unitInterval Manifold

universe u v

structure AmbientMotion (Space : Type u) [TopologicalSpace Space] where
  total : (I × Space) ≃ₜ (I × Space)
  time : ∀ t x, (total (t, x)).1 = t
  zero : ∀ x, total (0, x) = (0, x)

namespace AmbientMotion

variable {Space : Type u} [TopologicalSpace Space]

def atTime (motion : AmbientMotion Space) (time : I) (point : Space) : Space :=
  (motion.total (time, point)).2

theorem total_apply (motion : AmbientMotion Space) (time : I) (point : Space) :
    motion.total (time, point) = (time, motion.atTime time point) :=
  Prod.ext (motion.time _ _) rfl

theorem continuous_atTime (motion : AmbientMotion Space) (time : I) :
    Continuous (motion.atTime time) :=
  continuous_snd.comp (motion.total.continuous.comp (continuous_const.prodMk continuous_id))

def slice (motion : AmbientMotion Space) (time : I) : Space ≃ₜ Space where
  toFun := motion.atTime time
  invFun := fun point => (motion.total.symm (time, point)).2
  left_inv := by
    intro point
    change (motion.total.symm (time, motion.atTime time point)).2 = point
    rw [← motion.total_apply, motion.total.symm_apply_apply]
  right_inv := by
    intro point
    have htime := motion.time (motion.total.symm (time, point)).1
      (motion.total.symm (time, point)).2
    rw [Prod.mk.eta, motion.total.apply_symm_apply] at htime
    change time = (motion.total.symm (time, point)).1 at htime
    change (motion.total (time, (motion.total.symm (time, point)).2)).2 = point
    have hpair : (time, (motion.total.symm (time, point)).2) = motion.total.symm (time, point) :=
      Prod.ext htime rfl
    rw [hpair, motion.total.apply_symm_apply]
  continuous_toFun := motion.continuous_atTime time
  continuous_invFun := continuous_snd.comp
    (motion.total.symm.continuous.comp (continuous_const.prodMk continuous_id))

def refl : AmbientMotion Space where
  total := Homeomorph.refl _
  time := fun _ _ => rfl
  zero := fun _ => rfl

def trans (first second : AmbientMotion Space) : AmbientMotion Space where
  total := first.total.trans second.total
  time := by
    intro time point
    change (second.total (first.total (time, point))).1 = time
    rw [first.total_apply, second.time]
  zero := by
    intro point
    change second.total (first.total (0, point)) = (0, point)
    rw [first.zero, second.zero]

theorem trans_atTime (first second : AmbientMotion Space) (time : I) (point : Space) :
    (first.trans second).atTime time point = second.atTime time (first.atTime time point) :=
  congrArg (fun pair => (second.total pair).2) (first.total_apply time point)

def pullback {Other : Type v} [TopologicalSpace Other] (changeChart : Space ≃ₜ Other)
    (motion : AmbientMotion Other) : AmbientMotion Space where
  total := ((Homeomorph.refl I).prodCongr changeChart).trans
      (motion.total.trans ((Homeomorph.refl I).prodCongr changeChart.symm))
  time := fun time point => motion.time time (changeChart point)
  zero := by
    intro point
    change ((motion.total (0, changeChart point)).1,
      changeChart.symm (motion.total (0, changeChart point)).2) = (0, point)
    rw [motion.zero, changeChart.symm_apply_apply]

theorem pullback_atTime {Other : Type v} [TopologicalSpace Other]
    (changeChart : Space ≃ₜ Other) (motion : AmbientMotion Other) (time : I) (point : Space) :
    (pullback changeChart motion).atTime time point =
      changeChart.symm (motion.atTime time (changeChart point)) := rfl

end AmbientMotion

-- Source: https://github.com/LeanPool/lean-pool/blob/HEAD/LeanPool/ExoticFourSphere/GeometricTopology/AmbientIsotopy/CompactSupport.lean#L30
private theorem extendClosedHomeomorph {Small : Type u} {Large : Type v}
    [TopologicalSpace Small] [TopologicalSpace Large] {embed : Small → Large}
    (hembed : IsClosedEmbedding embed) {support : Set Large} (hopen : IsOpen support)
    (hsub : support ⊆ range embed) (orig : Small ≃ₜ Small)
    (hfixed : ∀ point, embed point ∉ support → orig point = point) :
    ∃ ext : Large ≃ₜ Large, (∀ point, ext (embed point) = embed (orig point)) ∧
      ∀ point ∉ support, ext point = point := by
  classical
  let equiv := hembed.toIsEmbedding.toHomeomorph
  let extend (map : Small ≃ₜ Small) (point : Large) : Large :=
    if hmem : point ∈ range embed then embed (map (equiv.symm ⟨point, hmem⟩)) else point
  have on_range (map : Small ≃ₜ Small) (point : Small) :
      extend map (embed point) = embed (map point) := by
    simp only [extend, dif_pos (mem_range_self point)]
    change embed (map (equiv.symm (equiv point))) = _
    rw [equiv.symm_apply_apply]
  have off_range (map : Small ≃ₜ Small) {point : Large} (hout : point ∉ range embed) :
      extend map point = point := dif_neg hout
  have off_support (map : Small ≃ₜ Small)
      (hmap : ∀ point, embed point ∉ support → map point = point)
      (point : Large) (hout : point ∉ support) : extend map point = point := by
    by_cases hmem : point ∈ range embed
    · obtain ⟨point, rfl⟩ := hmem
      rw [on_range, hmap _ hout]
    · exact off_range _ hmem
  have hcont (map : Small ≃ₜ Small)
      (hmap : ∀ point, embed point ∉ support → map point = point) :
      Continuous (extend map) := by
    have hcontRange : ContinuousOn (extend map) (range embed) := by
      rw [continuousOn_iff_continuous_domRestrict]
      apply (hembed.continuous.comp (map.continuous.comp equiv.symm.continuous)).congr
      intro point
      change embed (map (equiv.symm point)) = extend map point.val
      simp only [extend, dif_pos point.property]
    have hcontCompl : ContinuousOn (extend map) supportᶜ :=
      continuous_id.continuousOn.congr (off_support map hmap)
    have hcover : range embed ∪ supportᶜ = univ := eq_univ_of_forall (fun point => by
      by_cases hmem : point ∈ support
      · exact Or.inl (hsub hmem)
      · exact Or.inr hmem)
    apply continuousOn_univ.mp
    rw [← hcover]
    exact hcontRange.union_of_isClosed hcontCompl hembed.isClosed_range hopen.isClosed_compl
  have hinv : ∀ point, embed point ∉ support → orig.symm point = point :=
    fun point hout => orig.symm_apply_eq.mpr (hfixed point hout).symm
  have hcancel (first second : Small ≃ₜ Small) (heq : ∀ point, second (first point) = point)
      (point : Large) : extend second (extend first point) = point := by
    by_cases hmem : point ∈ range embed
    · obtain ⟨point, rfl⟩ := hmem
      rw [on_range, on_range, heq]
    · rw [off_range _ hmem, off_range _ hmem]
  let ext : Large ≃ₜ Large := {
    toFun := extend orig
    invFun := extend orig.symm
    left_inv := hcancel orig orig.symm orig.symm_apply_apply
    right_inv := hcancel orig.symm orig orig.apply_symm_apply
    continuous_toFun := hcont orig hfixed
    continuous_invFun := hcont orig.symm hinv }
  exact ⟨ext, on_range orig, off_support orig hfixed⟩

theorem AmbientMotion.extend_closed {Small : Type u} {Large : Type v}
    [TopologicalSpace Small] [TopologicalSpace Large] {embed : Small → Large}
    (hembed : IsClosedEmbedding embed) {support : Set Large} (hopen : IsOpen support)
    (hsub : support ⊆ range embed) (orig : AmbientMotion Small)
    (hfixed : ∀ time point, embed point ∉ support → orig.atTime time point = point) :
    ∃ ext : AmbientMotion Large,
      (∀ time point, ext.atTime time (embed point) = embed (orig.atTime time point)) ∧
      ∀ time point, point ∉ support → ext.atTime time point = point := by
  let lifted (pair : I × Small) : I × Large := (pair.1, embed pair.2)
  have hlifted : IsClosedEmbedding lifted := (Homeomorph.refl I).isClosedEmbedding.prodMap hembed
  have hsupport : Prod.snd ⁻¹' support ⊆ range lifted := by
    rintro ⟨time, point⟩ hmem
    obtain ⟨preimage, rfl⟩ := hsub hmem
    exact ⟨(time, preimage), rfl⟩
  obtain ⟨ext, hinside, houtside⟩ := extendClosedHomeomorph hlifted
    (hopen.preimage continuous_snd) hsupport orig.total (by
      rintro ⟨time, point⟩ hout
      rw [orig.total_apply, hfixed time point hout])
  have hinside' (time : I) (point : Small) :
      ext (time, embed point) = (time, embed (orig.atTime time point)) := by
    change ext (lifted (time, point)) = _
    rw [hinside, orig.total_apply]
  let extended : AmbientMotion Large := {
    total := ext
    time := by
      intro time point
      by_cases hmem : point ∈ range embed
      · obtain ⟨point, rfl⟩ := hmem
        rw [hinside']
      · rw [houtside _ (fun hm => hmem (hsub hm))]
    zero := by
      intro point
      by_cases hmem : point ∈ range embed
      · obtain ⟨point, rfl⟩ := hmem
        change ext (lifted (0, point)) = _
        rw [hinside, orig.zero]
      · exact houtside _ (fun hm => hmem (hsub hm)) }
  exact ⟨extended, fun time point => congrArg Prod.snd (hinside' time point),
    fun time point hout => congrArg Prod.snd (houtside (time, point) hout)⟩

section Alexander

open Filter Metric

variable {Plane : Type u} [NormedAddCommGroup Plane] [NormedSpace ℝ Plane]

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/TauCeti/Topology/Homotopy/Isotopy/Alexander.lean#L38
private noncomputable def shrinkMap (map : Plane ≃ₜ Plane) (point : I × Plane) : Plane :=
  if point.1 = 0 then point.2 else (point.1 : ℝ) • map ((point.1 : ℝ)⁻¹ • point.2)

private theorem shrinkMap_inverse (map : Plane ≃ₜ Plane) (time : I) (point : Plane) :
    shrinkMap map.symm (time, shrinkMap map (time, point)) = point := by
  by_cases htime : time = 0
  · simp [shrinkMap, htime]
  · have hreal : (time : ℝ) ≠ 0 := fun h => htime (Subtype.ext h)
    simp [shrinkMap, htime, hreal]

private theorem norm_shrinkMap_sub_le (map : Plane ≃ₜ Plane) {bound : ℝ}
    (hbound : ∀ point, ‖map point - point‖ ≤ bound) (point : I × Plane) :
    ‖shrinkMap map point - point.2‖ ≤ (point.1 : ℝ) * bound := by
  by_cases htime : point.1 = 0
  · simp [shrinkMap, htime]
  · have hreal : (point.1 : ℝ) ≠ 0 := fun h => htime (Subtype.ext h)
    have heq : (point.1 : ℝ) • map ((point.1 : ℝ)⁻¹ • point.2) - point.2 =
        (point.1 : ℝ) • (map ((point.1 : ℝ)⁻¹ • point.2) - (point.1 : ℝ)⁻¹ • point.2) := by
      rw [smul_sub, smul_inv_smul₀ hreal]
    rw [shrinkMap, if_neg htime, heq, norm_smul_of_nonneg point.1.property.1]
    exact mul_le_mul_of_nonneg_left (hbound _) point.1.property.1

private theorem continuous_shrinkMap (map : Plane ≃ₜ Plane) {bound : ℝ}
    (hbound : ∀ point, ‖map point - point‖ ≤ bound) : Continuous (shrinkMap map) := by
  refine continuous_iff_continuousAt.mpr fun point => ?_
  have htime : ContinuousAt (fun pair : I × Plane => (pair.1 : ℝ)) point := by fun_prop
  by_cases hzero : point.1 = 0
  · have hlim : Tendsto (fun pair : I × Plane => shrinkMap map pair - pair.2) (𝓝 point) (𝓝 0) :=
      squeeze_zero_norm (norm_shrinkMap_sub_le map hbound) (by
        simpa [hzero] using htime.tendsto.mul_const bound)
    have hvalue : shrinkMap map point = point.2 := by simp [shrinkMap, hzero]
    rw [ContinuousAt, hvalue]
    simpa only [sub_add_cancel, zero_add] using hlim.add (continuous_snd.tendsto point)
  · have hreal : (point.1 : ℝ) ≠ 0 := fun h => hzero (Subtype.ext h)
    have hformula : ContinuousAt (fun pair : I × Plane =>
        (pair.1 : ℝ) • map ((pair.1 : ℝ)⁻¹ • pair.2)) point :=
      htime.smul (map.continuous.continuousAt.comp ((htime.inv₀ hreal).smul continuousAt_snd))
    apply hformula.congr
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hzero] with pair hpair
    have hne : pair.1 ≠ 0 := hpair
    simp [shrinkMap, hne]

private theorem shrinkMap_fixed (map : Plane ≃ₜ Plane)
    (hfix : ∀ point : Plane, 1 ≤ ‖point‖ → map point = point)
    (time : I) {point : Plane} (hpoint : (time : ℝ) ≤ ‖point‖) :
    shrinkMap map (time, point) = point := by
  by_cases hzero : time = 0
  · simp [shrinkMap, hzero]
  · have hreal : (time : ℝ) ≠ 0 := fun h => hzero (Subtype.ext h)
    simp only [shrinkMap, hzero, if_false]
    rw [hfix, smul_inv_smul₀ hreal]
    rwa [norm_smul, norm_inv, Real.norm_of_nonneg time.property.1, inv_mul_eq_div,
      le_div_iff₀ (lt_of_le_of_ne time.property.1 hreal.symm), one_mul]

theorem alexander_closedBall [ProperSpace Plane]
    (map : closedBall (0 : Plane) 1 ≃ₜ closedBall (0 : Plane) 1)
    (hfix : ∀ point : closedBall (0 : Plane) 1, ‖(point : Plane)‖ = 1 → map point = point) :
    ∃ motion : AmbientMotion (closedBall (0 : Plane) 1),
      (∀ point, motion.atTime 1 point = map point) ∧
      ∀ time (point : closedBall (0 : Plane) 1), ‖(point : Plane)‖ = 1 →
        motion.atTime time point = point := by
  obtain ⟨extend, hinside, houtside⟩ := extendClosedHomeomorph
    (isClosed_closedBall (x := (0 : Plane)) (ε := 1)).isClosedEmbedding_subtypeVal
    isOpen_ball (show ball (0 : Plane) 1 ⊆ range Subtype.val by
      intro point hpoint
      exact ⟨⟨point, ball_subset_closedBall hpoint⟩, rfl⟩) map (by
      intro point hout
      apply hfix point
      exact le_antisymm (mem_closedBall_zero_iff.1 point.property)
        (le_of_not_gt fun h => hout (mem_ball_zero_iff.2 h)))
  have hfixed : ∀ point : Plane, 1 ≤ ‖point‖ → extend point = point :=
    fun point hpoint => houtside point fun h => not_lt_of_ge hpoint (mem_ball_zero_iff.1 h)
  have hfixedInv : ∀ point : Plane, 1 ≤ ‖point‖ → extend.symm point = point :=
    fun point hpoint => extend.symm_apply_eq.mpr (hfixed point hpoint).symm
  have hbound : ∀ point : Plane, ‖extend point - point‖ ≤ 2 := by
    intro point
    by_cases hpoint : point ∈ closedBall (0 : Plane) 1
    · let element : closedBall (0 : Plane) 1 := ⟨point, hpoint⟩
      change ‖extend (element : Plane) - (element : Plane)‖ ≤ 2
      rw [hinside]
      exact (norm_sub_le _ _).trans (by
        linarith [mem_closedBall_zero_iff.1 (map element).property, mem_closedBall_zero_iff.1 hpoint])
    · rw [houtside point fun h => hpoint (ball_subset_closedBall h), sub_self, norm_zero]
      norm_num
  have hboundInv : ∀ point : Plane, ‖extend.symm point - point‖ ≤ 2 := fun point => by
    simpa only [extend.apply_symm_apply, norm_sub_rev] using hbound (extend.symm point)
  have hmap (forward backward : Plane ≃ₜ Plane) (hinv : backward = forward.symm)
      (hback : ∀ point : Plane, 1 ≤ ‖point‖ → backward point = point)
      (time : I) (point : closedBall (0 : Plane) 1) :
      shrinkMap forward (time, point) ∈ closedBall (0 : Plane) 1 := by
    by_contra hout
    have hnorm : 1 ≤ ‖shrinkMap forward (time, point)‖ :=
      le_of_not_ge fun h => hout (mem_closedBall_zero_iff.2 h)
    have hpoint := shrinkMap_fixed backward hback time (time.property.2.trans hnorm)
    rw [hinv, shrinkMap_inverse] at hpoint
    exact hout (hpoint ▸ point.property)
  let forward (pair : I × closedBall (0 : Plane) 1) : I × closedBall (0 : Plane) 1 :=
    (pair.1, ⟨shrinkMap extend (pair.1, pair.2), hmap extend extend.symm rfl hfixedInv _ _⟩)
  let backward (pair : I × closedBall (0 : Plane) 1) : I × closedBall (0 : Plane) 1 :=
    (pair.1, ⟨shrinkMap extend.symm (pair.1, pair.2),
      hmap extend.symm extend extend.symm_symm.symm hfixed _ _⟩)
  have harg : Continuous (fun pair : I × closedBall (0 : Plane) 1 => (pair.1, (pair.2 : Plane))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let motion : AmbientMotion (closedBall (0 : Plane) 1) := {
    total := {
      toFun := forward
      invFun := backward
      left_inv := fun pair => Prod.ext rfl (Subtype.ext (shrinkMap_inverse extend _ _))
      right_inv := fun pair => Prod.ext rfl (Subtype.ext (shrinkMap_inverse extend.symm _ _))
      continuous_toFun := continuous_fst.prodMk
        (((continuous_shrinkMap extend hbound).comp harg).subtype_mk _)
      continuous_invFun := continuous_fst.prodMk
        (((continuous_shrinkMap extend.symm hboundInv).comp harg).subtype_mk _) }
    time := fun _ _ => rfl
    zero := fun point => Prod.ext rfl (Subtype.ext (by simp [forward, shrinkMap])) }
  refine ⟨motion, ?_, ?_⟩
  · intro point
    apply Subtype.ext
    change shrinkMap extend (1, (point : Plane)) = (map point : Plane)
    simpa [shrinkMap] using hinside point
  · intro time point hpoint
    exact Subtype.ext (shrinkMap_fixed extend hfixed time (time.property.2.trans_eq hpoint.symm))

end Alexander

theorem exists_complex_chart {Surface : Type u} [TopologicalSpace Surface]
    [ChartedSpace (EuclideanHalfSpace 2) Surface] (point : Surface)
    (hpoint : point ∈ (𝓡∂ 2).interior Surface) :
    ∃ chart : OpenPartialHomeomorph Surface ℂ, point ∈ chart.source := by
  let base := extChartAt (𝓡∂ 2) point
  let domain := base.source ∩ base ⁻¹' interior base.target
  let chart : OpenPartialHomeomorph Surface (EuclideanSpace ℝ (Fin 2)) := {
    toFun := base
    invFun := base.symm
    source := domain
    target := interior base.target
    map_source' := fun _ h => h.2
    map_target' := fun _ h => ⟨base.map_target (interior_subset h),
      by rwa [mem_preimage, base.right_inv (interior_subset h)]⟩
    left_inv' := fun _ h => base.left_inv h.1
    right_inv' := fun _ h => base.right_inv (interior_subset h)
    open_source := (continuousOn_extChartAt point).isOpen_inter_preimage
      (isOpen_extChartAt_source point) isOpen_interior
    open_target := isOpen_interior
    continuousOn_toFun := (continuousOn_extChartAt point).mono inter_subset_left
    continuousOn_invFun := (continuousOn_extChartAt_symm point).mono interior_subset }
  let plane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  refine ⟨chart.transHomeomorph plane.symm.toHomeomorph, ?_⟩
  change point ∈ domain
  exact ⟨mem_extChartAt_source point, ModelWithCorners.isInteriorPoint_iff.1 hpoint⟩

theorem finite_inter_of_discrete_after_changeChart {Space : Type u} {Other : Type v}
    [TopologicalSpace Space] [TopologicalSpace Other] [T2Space Other]
    (leftCurve rightCurve : C(UnitAddCircle, Space)) (chart : Space ≃ₜ Other)
    (straighten perturb : AmbientMotion Other)
    (hdiscrete : IsDiscrete ((chart '' range leftCurve) ∩
      (perturb.atTime 1 '' (straighten.atTime 1 '' (chart '' range rightCurve))))) :
    ∃ motion : (I × Space) ≃ₜ (I × Space),
      (∀ time point, (motion (time, point)).1 = time) ∧
      (∀ point, motion (0, point) = (0, point)) ∧
      (range leftCurve ∩ range (fun point : UnitAddCircle => (motion (1, rightCurve point)).2)).Finite := by
  let motion := AmbientMotion.pullback chart (straighten.trans perturb)
  refine ⟨motion.total, motion.time, motion.zero, ?_⟩
  have hleft := (isCompact_range leftCurve.continuous).image chart.continuous
  have hright := (((isCompact_range rightCurve.continuous).image chart.continuous).image
    (straighten.continuous_atTime 1)).image (perturb.continuous_atTime 1)
  have hfin := (hleft.inter_right hright.isClosed).finite hdiscrete
  change (range leftCurve ∩ range (fun point => motion.atTime 1 (rightCurve point))).Finite
  apply hfin.preimage chart.injective.injOn |>.subset
  rintro point ⟨hleft, ⟨param, hparam⟩⟩
  refine ⟨⟨point, hleft, rfl⟩, ?_⟩
  rw [← hparam]
  change chart (motion.atTime 1 (rightCurve param)) ∈ _
  rw [show motion.atTime 1 (rightCurve param) =
      chart.symm (perturb.atTime 1 (straighten.atTime 1 (chart (rightCurve param)))) by
    rw [AmbientMotion.pullback_atTime, AmbientMotion.trans_atTime]]
  rw [chart.apply_symm_apply]
  exact mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_range_self _)))

theorem AmbientMotion.glue_family {Space : Type u} {Patch : Type v} {Index : Type*}
    [TopologicalSpace Space] [TopologicalSpace Patch] [Finite Index]
    (embed : Index → Patch → Space) (support : Index → Set Space)
    (hembed : ∀ index, IsClosedEmbedding (embed index))
    (hopen : ∀ index, IsOpen (support index))
    (hsub : ∀ index, support index ⊆ range (embed index))
    (hdisj : Pairwise fun index other => Disjoint (support index) (range (embed other)))
    (localMotion : Index → AmbientMotion Patch)
    (hfixed : ∀ index time point, embed index point ∉ support index →
      (localMotion index).atTime time point = point) :
    ∃ motion : AmbientMotion Space,
      (∀ index time point,
        motion.atTime time (embed index point) = embed index ((localMotion index).atTime time point)) ∧
      ∀ time point, (∀ index, point ∉ support index) → motion.atTime time point = point := by
  classical
  let : Fintype Index := Fintype.ofFinite Index
  choose globalMotion hinside houtside using fun index =>
    (localMotion index).extend_closed (hembed index) (hopen index) (hsub index) (hfixed index)
  have glue (indices : Finset Index) : ∃ motion : AmbientMotion Space,
      (∀ index ∈ indices, ∀ time point,
        motion.atTime time (embed index point) = embed index ((localMotion index).atTime time point)) ∧
      ∀ time point, (∀ index ∈ indices, point ∉ support index) → motion.atTime time point = point := by
    induction indices using Finset.induction_on with
    | empty => exact ⟨AmbientMotion.refl, by simp, fun _ _ _ => rfl⟩
    | @insert index indices hfresh ih =>
      obtain ⟨motion, hmotion, hfix⟩ := ih
      refine ⟨motion.trans (globalMotion index), ?_, ?_⟩
      · intro other hother time point
        rw [trans_atTime]
        rcases Finset.mem_insert.1 hother with rfl | hold
        · rw [hfix time _ ?_, hinside]
          intro prior hprior hpt
          have hne : prior ≠ other := fun heq => hfresh (heq ▸ hprior)
          exact disjoint_left.1 (hdisj hne) hpt (mem_range_self _)
        · rw [hmotion other hold, houtside]
          intro hpt
          have hne : index ≠ other := fun heq => hfresh (heq.symm ▸ hold)
          exact disjoint_left.1 (hdisj hne) hpt (mem_range_self _)
      · intro time point hpoint
        rw [trans_atTime, hfix time point, houtside]
        · exact hpoint index (Finset.mem_insert_self _ _)
        · exact fun other hother => hpoint other (Finset.mem_insert_of_mem hother)
  obtain ⟨motion, hmotion, hfix⟩ := glue Finset.univ
  exact ⟨motion, fun index => hmotion index (Finset.mem_univ _),
    fun time point hout => hfix time point (fun index _ => hout index)⟩

theorem finite_inter_of_patches {Space : Type u} {Patch : Type v} {Index : Type*}
    [TopologicalSpace Space] [TopologicalSpace Patch] [Finite Index]
    (mark trace : Set Space) (embed : Index → Patch → Space) (support : Index → Set Space)
    (hembed : ∀ index, IsClosedEmbedding (embed index))
    (hopen : ∀ index, IsOpen (support index))
    (hsub : ∀ index, support index ⊆ range (embed index))
    (hdisj : Pairwise fun index other => Disjoint (support index) (range (embed other)))
    (hcover : trace ⊆ ⋃ index, range (embed index))
    (hlocal : ∀ index, ∃ motion : AmbientMotion Patch,
      (∀ time point, embed index point ∉ support index → motion.atTime time point = point) ∧
      (mark ∩ (embed index ∘ motion.atTime 1) '' (embed index ⁻¹' trace)).Finite) :
    ∃ motion : AmbientMotion Space, (mark ∩ motion.atTime 1 '' trace).Finite := by
  choose localMotion hfixed hfinite using hlocal
  obtain ⟨motion, hmotion, _⟩ := AmbientMotion.glue_family embed support hembed hopen hsub
    hdisj localMotion hfixed
  refine ⟨motion, (finite_iUnion hfinite).subset ?_⟩
  rintro point ⟨hmark, before, hbefore, rfl⟩
  obtain ⟨index, inPatch, rfl⟩ := mem_iUnion.1 (hcover hbefore)
  exact mem_iUnion.2 ⟨index, hmark, inPatch, hbefore, (hmotion index 1 inPatch).symm⟩

theorem finite_inter_of_sequential_repair {Space : Type u} {Parameters : Type v} {Index : Type*}
    [TopologicalSpace Space] [Finite Index] (mark : Set Space) (curve : Parameters → Space)
    (whole movable : Index → Set Parameters) (hcover : (⋃ index, whole index) = univ)
    (hdisj : Pairwise fun index other => Disjoint (movable index) (whole other))
    (hlocal : ∀ index (before : AmbientMotion Space),
      EqOn (before.atTime 1 ∘ curve) curve (whole index) →
      ∃ repair : AmbientMotion Space,
        (∀ point ∉ movable index, repair.atTime 1 (before.atTime 1 (curve point)) =
          before.atTime 1 (curve point)) ∧
        (mark ∩ (repair.atTime 1 ∘ before.atTime 1 ∘ curve) '' whole index).Finite) :
    ∃ motion : AmbientMotion Space, (mark ∩ range (motion.atTime 1 ∘ curve)).Finite := by
  classical
  let _ := Fintype.ofFinite Index
  have build (done : Finset Index) : ∃ motion : AmbientMotion Space,
      (∀ index ∈ done, (mark ∩ (motion.atTime 1 ∘ curve) '' whole index).Finite) ∧
      (∀ point, (∀ index ∈ done, point ∉ movable index) →
        motion.atTime 1 (curve point) = curve point) := by
    induction done using Finset.induction_on with
    | empty => exact ⟨AmbientMotion.refl, by simp, fun _ _ => rfl⟩
    | @insert index done hfresh ih =>
      obtain ⟨before, hfinite, hfixed⟩ := ih
      have hstill : EqOn (before.atTime 1 ∘ curve) curve (whole index) :=
        fun point hpoint => hfixed point fun other hother hmov =>
          disjoint_left.1 (hdisj fun heq : other = index => hfresh (heq ▸ hother)) hmov hpoint
      obtain ⟨repair, hrepair, hclean⟩ := hlocal index before hstill
      refine ⟨before.trans repair, ?_, ?_⟩
      · intro other hother
        rcases Finset.mem_insert.1 hother with rfl | hold
        · simpa only [Function.comp_apply, AmbientMotion.trans_atTime] using hclean
        · have heq : EqOn ((before.trans repair).atTime 1 ∘ curve)
              (before.atTime 1 ∘ curve) (whole other) := by
            intro point hpoint
            rw [Function.comp_apply, Function.comp_apply, AmbientMotion.trans_atTime]
            exact hrepair point fun hmov =>
              disjoint_left.1 (hdisj fun heq : index = other => hfresh (heq.symm ▸ hold)) hmov hpoint
          rw [heq.image_eq]
          exact hfinite other hold
      · intro point hpoint
        rw [AmbientMotion.trans_atTime, hrepair point (hpoint _ (Finset.mem_insert_self _ _))]
        exact hfixed point fun other hother => hpoint other (Finset.mem_insert_of_mem hother)
  obtain ⟨motion, hfinite, _⟩ := build Finset.univ
  refine ⟨motion, (finite_iUnion fun index => hfinite index (Finset.mem_univ _)).subset ?_⟩
  rintro point ⟨hmark, before, rfl⟩
  have hmem : before ∈ ⋃ index, whole index := hcover ▸ mem_univ before
  obtain ⟨index, hindex⟩ := mem_iUnion.1 hmem
  exact mem_iUnion.2 ⟨index, hmark, ⟨before, hindex, rfl⟩⟩

def FiniteJoined {Space : Type u} [TopologicalSpace Space]
    (mark : Set Space) (start finish : Space) : Prop :=
  ∃ path : Path start finish, (mark ∩ range path).Finite

theorem FiniteJoined.refl {Space : Type u} [TopologicalSpace Space]
    (mark : Set Space) (point : Space) : FiniteJoined mark point point := by
  refine ⟨Path.refl point, ?_⟩
  rw [Path.refl_range]
  exact (finite_singleton point).subset inter_subset_right

theorem FiniteJoined.symm {Space : Type u} [TopologicalSpace Space]
    {mark : Set Space} {start finish : Space} (hpath : FiniteJoined mark start finish) :
    FiniteJoined mark finish start := by
  obtain ⟨path, hfin⟩ := hpath
  exact ⟨path.symm, by rwa [Path.symm_range]⟩

theorem FiniteJoined.trans {Space : Type u} [TopologicalSpace Space]
    {mark : Set Space} {start middle finish : Space}
    (hstart : FiniteJoined mark start middle) (hfinish : FiniteJoined mark middle finish) :
    FiniteJoined mark start finish := by
  obtain ⟨first, hfirst⟩ := hstart
  obtain ⟨second, hsecond⟩ := hfinish
  refine ⟨first.trans second, ?_⟩
  simpa only [Path.trans_range, inter_union_distrib_left] using hfirst.union hsecond

theorem finiteJoined_of_local {Space : Type u} [TopologicalSpace Space] [PreconnectedSpace Space]
    (mark : Set Space) (hlocal : ∀ point, ∃ neigh : Set Space, IsOpen neigh ∧ point ∈ neigh ∧
      ∀ other ∈ neigh, FiniteJoined mark point other) (start finish : Space) :
    FiniteJoined mark start finish := by
  let reached : Set Space := {point | FiniteJoined mark start point}
  have hopen : IsOpen reached := isOpen_iff_mem_nhds.2 fun point hpoint => by
    obtain ⟨neigh, hneigh, hmem, hjoined⟩ := hlocal point
    exact Filter.mem_of_superset (hneigh.mem_nhds hmem) (fun other hother =>
      FiniteJoined.trans hpoint (hjoined other hother))
  have hclosed : IsClosed reached := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun point hpoint => by
    obtain ⟨neigh, hneigh, hmem, hjoined⟩ := hlocal point
    exact Filter.mem_of_superset (hneigh.mem_nhds hmem) (fun other hother hreach =>
      hpoint (FiniteJoined.trans hreach (hjoined other hother).symm)))
  have hall := (show IsClopen reached from ⟨hclosed, hopen⟩).eq_univ
    ⟨start, FiniteJoined.refl mark start⟩
  exact show finish ∈ reached by rw [hall]; exact mem_univ finish

end OMA.FiniteIntersections


noncomputable section

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/Defs.lean#L81
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology unitInterval Graph
universe u v w

noncomputable def componentsIn {S : Type u} [TopologicalSpace S] (F : Set S) : Set (Set S) :=
  (connectedComponentIn F) '' F

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/TopologyStatements.lean#L80
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology
universe u

def IsJordanSplit {S : Type u} [TopologicalSpace S] (F A B : Set S) : Prop :=
  A ≠ B ∧ componentsIn (univ \ F) = {A, B} ∧ frontier A = F ∧ frontier B = F

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/PlaneLog.lean#L30
namespace PaperLib.GraphMinor.Surface

open Set Topology Complex


universe u

/-- The function `f` has a continuous logarithm on the set `X`. -/
def HasLogOn {T : Type u} [TopologicalSpace T] (X : Set T) (f : T → ℂ) : Prop :=
  ∃ g : T → ℂ, ContinuousOn g X ∧ ∀ x ∈ X, f x = exp (g x)

section Basic

variable {T : Type u} [TopologicalSpace T] {X Y : Set T} {f f₁ f₂ : T → ℂ}

theorem HasLogOn.mono (h : HasLogOn Y f) (hX : X ⊆ Y) : HasLogOn X f := by
  obtain ⟨g, hg, hf⟩ := h
  exact ⟨g, hg.mono hX, fun x hx => hf x (hX hx)⟩

theorem HasLogOn.congr (h : HasLogOn X f₁) (hf : ∀ x ∈ X, f₂ x = f₁ x) : HasLogOn X f₂ := by
  obtain ⟨g, hg, hf'⟩ := h
  exact ⟨g, hg, fun x hx => (hf x hx).trans (hf' x hx)⟩

theorem HasLogOn.mul (h₁ : HasLogOn X f₁) (h₂ : HasLogOn X f₂) :
    HasLogOn X fun x => f₁ x * f₂ x := by
  obtain ⟨g₁, hg₁, hf₁⟩ := h₁
  obtain ⟨g₂, hg₂, hf₂⟩ := h₂
  exact ⟨fun x => g₁ x + g₂ x, hg₁.add hg₂, fun x hx => by
    simp only [hf₁ x hx, hf₂ x hx, exp_add]⟩

theorem HasLogOn.inv (h : HasLogOn X f) : HasLogOn X fun x => (f x)⁻¹ := by
  obtain ⟨g, hg, hf⟩ := h
  exact ⟨fun x => - g x, hg.neg, fun x hx => by
    simp only [hf x hx, exp_neg]⟩

theorem HasLogOn.div (h₁ : HasLogOn X f₁) (h₂ : HasLogOn X f₂) :
    HasLogOn X fun x => f₁ x / f₂ x := by
  simpa [div_eq_mul_inv] using h₁.mul h₂.inv

theorem hasLogOn_const {c : ℂ} (hc : c ≠ 0) : HasLogOn X fun _ => c :=
  ⟨fun _ => log c, continuousOn_const, fun _ _ => (exp_log hc).symm⟩

/-- A function with values in the slit plane has a logarithm: the principal one. -/
theorem hasLogOn_of_slitPlane (hf : ContinuousOn f X) (h : ∀ x ∈ X, f x ∈ slitPlane) :
    HasLogOn X f :=
  ⟨fun x => log (f x), hf.clog h, fun x hx => (exp_log (slitPlane_ne_zero (h x hx))).symm⟩

/-- A continuous function on a preconnected set with values in $2 \pi i \mathbb{Z}$ is constant. -/
theorem eq_of_exp_eq_one {g : T → ℂ} (hX : IsPreconnected X) (hg : ContinuousOn g X)
    (h : ∀ x ∈ X, exp (g x) = 1) {x y : T} (hx : x ∈ X) (hy : y ∈ X) : g x = g y := by
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hint : ∀ x ∈ X, ∃ n : ℤ, g x = n * (2 * Real.pi * I) := fun x hx =>
    Complex.exp_eq_one_iff.mp (h x hx)
  have hre : ContinuousOn (fun x => (g x / (2 * Real.pi * I)).re) X :=
    Complex.continuous_re.comp_continuousOn (hg.div_const _)
  have himg : (fun x => (g x / (2 * Real.pi * I)).re) '' X ⊆ range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hint x hx
    refine ⟨n, ?_⟩
    change _ = (g x / (2 * Real.pi * I)).re
    rw [hn, mul_div_assoc, div_self hpi, mul_one]
    simp
  have htd : IsTotallyDisconnected (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.isTotallyDisconnected_range.mpr inferInstance
  have hsub := htd _ himg (hX.image _ hre)
  have heq := hsub (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  obtain ⟨n, hn⟩ := hint x hx
  obtain ⟨k, hk⟩ := hint y hy
  have hdiv : ∀ n : ℤ, ((n : ℂ) * (2 * Real.pi * I) / (2 * Real.pi * I)).re = n := fun n => by
    rw [mul_div_assoc, div_self hpi, mul_one]
    simp
  have heq' : (g x / (2 * Real.pi * I)).re = (g y / (2 * Real.pi * I)).re := heq
  rw [hn, hk, hdiv, hdiv, Int.cast_inj] at heq'
  have heq := heq'
  rw [hn, hk, heq]

theorem hasLogOn_iff_subtype {K : Set T} {f : T → ℂ} :
    HasLogOn K f ↔ ∃ g : C(K, ℂ), ∀ x : K, f x = exp (g x) := by
  classical
  constructor
  · rintro ⟨g, hg, hf⟩
    exact ⟨⟨K.domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩, fun x => hf x x.2⟩
  · rintro ⟨g, hf⟩
    refine ⟨fun x => if h : x ∈ K then g ⟨x, h⟩ else 0, ?_, fun x hx => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      convert g.continuous using 1
      ext x
      simp [Set.domRestrict, x.2]
    · simp only [hx, dite_true]
      exact hf ⟨x, hx⟩

end Basic

section Homotopy

/-- A homotopy of nonvanishing functions that starts at the constant `1` has a continuous
logarithm that starts at `0`. Route: the homotopy lifting property of the covering
`Complex.isCoveringMap_exp`. -/
theorem exists_log_of_homotopy {A : Type u} [TopologicalSpace A] (H : C(unitInterval × A, ℂ))
    (h0 : ∀ a, H (0, a) = 1) (hne : ∀ p, H p ≠ 0) :
    ∃ g : C(unitInterval × A, ℂ), (∀ p, exp (g p) = H p) ∧ ∀ a, g (0, a) = 0 := by
  let H' : C(unitInterval × A, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨H p, hne p⟩, by fun_prop⟩
  have hH0 : ∀ a, H' (0, a) = (fun z : ℂ => (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0}))
      ((ContinuousMap.const A (0 : ℂ)) a) := by
    intro a
    apply Subtype.ext
    simp [H', h0]
  let G := isCoveringMap_exp.liftHomotopy H' (ContinuousMap.const A (0 : ℂ)) hH0
  refine ⟨G, fun p => ?_, fun a => ?_⟩
  · have := congr_fun (isCoveringMap_exp.liftHomotopy_lifts H' (ContinuousMap.const A (0 : ℂ)) hH0)
        p
    exact congr_arg Subtype.val this
  · exact isCoveringMap_exp.liftHomotopy_zero H' (ContinuousMap.const A (0 : ℂ)) hH0 a

variable {T : Type u} [TopologicalSpace T]

/-- If `H` is a homotopy of nonvanishing functions on `K` from the constant `1` to `f`, then `f`
has a logarithm on `K`. -/
theorem hasLogOn_of_homotopy {K : Set T} (H : unitInterval → T → ℂ)
    (hc : ContinuousOn (fun p : unitInterval × T => H p.1 p.2) (univ ×ˢ K))
    (h0 : ∀ x ∈ K, H 0 x = 1) (hne : ∀ t, ∀ x ∈ K, H t x ≠ 0) :
    HasLogOn K (H 1) := by
  rw [hasLogOn_iff_subtype]
  let H' : C(unitInterval × K, ℂ) := ⟨fun p => H p.1 p.2.1, by
    have : Continuous (fun p : unitInterval × K => ((p.1, p.2.1) : unitInterval × T)) := by fun_prop
    exact hc.comp_continuous this fun p => ⟨mem_univ _, p.2.2⟩⟩
  obtain ⟨g, hg, -⟩ := exists_log_of_homotopy H' (fun a => h0 a a.2)
    (fun p => hne p.1 p.2 p.2.2)
  exact ⟨⟨fun x => g (1, x), by fun_prop⟩, fun x => (hg (1, x)).symm⟩

/-- A nonvanishing continuous function on a real vector space has a logarithm: contract the space
to the origin. -/
theorem hasLogOn_univ_of_ne_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : Continuous f) (hne : ∀ x, f x ≠ 0) : HasLogOn univ f := by
  have h := hasLogOn_of_homotopy (K := (univ : Set E))
    (fun t x => f ((t : ℝ) • x) / f 0)
    (by apply Continuous.continuousOn; fun_prop)
    (fun x _ => by simp [hne 0]) (fun t x _ => div_ne_zero (hne _) (hne 0))
  have h2 := h.mul (hasLogOn_const (hne 0))
  refine h2.congr fun x _ => ?_
  simp [hne 0]

/-- A logarithm of `f ∘ g` on a compact set `K`, with `g` injective on `K`, gives a logarithm of `f`
on the image of `K`. -/
theorem hasLogOn_image {T' : Type*} [TopologicalSpace T'] [T2Space T'] {K : Set T}
    (hK : IsCompact K)
    {g : T → T'} (hg : ContinuousOn g K) (hinj : InjOn g K) {f : T' → ℂ}
    (h : HasLogOn K fun x => f (g x)) : HasLogOn (g '' K) f := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e₀ : K ≃ g '' K := Equiv.Set.imageOfInjOn g K hinj
  have he₀ : Continuous e₀ :=
    (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _
  let e : K ≃ₜ g '' K := he₀.homeoOfEquivCompactToT2
  obtain ⟨l, hl⟩ := hasLogOn_iff_subtype.mp h
  rw [hasLogOn_iff_subtype]
  refine ⟨⟨fun y => l (e.symm y), by fun_prop⟩, fun y => ?_⟩
  have h1 := hl (e.symm y)
  have h2 : g (e.symm y).1 = y.1 := congr_arg Subtype.val (e.apply_symm_apply y)
  rw [← h2]
  exact h1

end Homotopy

section Circle

/-- The function $(z - a)^m$ has no logarithm on a circle around `a`, unless `m = 0`. Going once
around the circle would change the logarithm by $2 \pi i m$. -/
theorem eq_zero_of_hasLogOn_sphere {a : ℂ} {R : ℝ} (hR : 0 < R) {m : ℤ}
    (h : HasLogOn (Metric.sphere a R) fun z => (z - a) ^ m) : m = 0 := by
  obtain ⟨g, hg, hf⟩ := h
  let c : ℝ → ℂ := fun t => a + R * exp (t * I)
  have hc : Continuous c := by fun_prop
  have hmem : ∀ t, c t ∈ Metric.sphere a R := fun t => by
    simp only [Metric.mem_sphere, dist_eq_norm, c, add_sub_cancel_left, norm_mul, norm_real,
      norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  let k : ℝ → ℂ := fun t => g (c t) - m * (t * I) - m * log R
  have hk : Continuous k := by
    have : Continuous fun t => g (c t) := hg.comp_continuous hc hmem
    exact (this.sub (continuous_const.mul (continuous_ofReal.mul continuous_const))).sub
      continuous_const
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hexp : ∀ t ∈ (univ : Set ℝ), exp (k t) = 1 := by
    intro t _
    have h1 : (c t - a) ^ m = _ := hf (c t) (hmem t)
    have h2 : c t - a = R * exp (t * I) := by simp [c]
    rw [h2, mul_zpow] at h1
    have h3 : exp (m * (t * I)) = exp (t * I) ^ m := exp_int_mul _ _
    have h4 : exp (m * log R) = (R : ℂ) ^ m := by rw [exp_int_mul, exp_log hR']
    simp only [k]
    rw [exp_sub, exp_sub, ← h1, h3, h4]
    have h5 : exp (t * I) ≠ 0 := exp_ne_zero _
    have h6 : (R : ℂ) ^ m ≠ 0 := zpow_ne_zero _ hR'
    have h7 : exp (t * I) ^ m ≠ 0 := zpow_ne_zero _ h5
    field_simp
  have heq := eq_of_exp_eq_one isPreconnected_univ hk.continuousOn hexp
    (mem_univ (2 * Real.pi)) (mem_univ 0)
  have hc2 : c (2 * Real.pi) = c 0 := by
    simp only [c]
    push_cast
    rw [exp_two_pi_mul_I]
    simp
  simp only [k, hc2] at heq
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have : (m : ℂ) * (2 * Real.pi * I) = 0 := by
    push_cast at heq
    linear_combination -heq
  have hm : (m : ℂ) = 0 := (mul_eq_zero.mp this).resolve_right hpi
  exact_mod_cast hm

end Circle

end PaperLib.GraphMinor.Surface

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/PlaneSeparation.lean#L33
namespace PaperLib.GraphMinor.Surface

open Set Topology Complex Metric


/-- A component of the complement of a closed set is open. -/
theorem isOpen_component {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    IsOpen (connectedComponentIn Kᶜ a) :=
  hK.isOpen_compl.connectedComponentIn

/-- A component of the complement of a closed set has its frontier in the set. -/
theorem frontier_component_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    frontier (connectedComponentIn Kᶜ a) ⊆ K := by
  intro x hx
  by_contra hxK
  have hU := isOpen_component hK a
  rw [hU.frontier_eq] at hx
  have hV := isOpen_component hK x
  have hxV : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn hxK
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hx.1 _ hV hxV
  have h1 := connectedComponentIn_eq hyU
  have h2 := connectedComponentIn_eq hyV
  exact hx.2 (by rw [h1, ← h2]; exact hxV)

/-- The closure of a component lies in the component and the closed set. -/
theorem closure_component_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    closure (connectedComponentIn Kᶜ a) ⊆ connectedComponentIn Kᶜ a ∪ K := by
  intro x hx
  by_cases h : x ∈ connectedComponentIn Kᶜ a
  · exact Or.inl h
  · refine Or.inr (frontier_component_subset hK a ⟨hx, fun hi => h ?_⟩)
    exact interior_subset hi

/-- If `a, b` lie in one component of the complement of `K`, then $(z - a)/(z - b)$ has a
logarithm on `K`: move `b` to `a` along a path in the complement. -/
theorem hasLogOn_div_of_same_component {K : Set ℂ} (hK : IsClosed K) {a b : ℂ} (ha : a ∉ K)
    (hb : b ∈ connectedComponentIn Kᶜ a) :
    HasLogOn K fun z => (z - b) / (z - a) := by
  have hU := isOpen_component hK a
  have hconn : IsPathConnected (connectedComponentIn Kᶜ a) :=
    (hU.isConnected_iff_isPathConnected).mp (isConnected_connectedComponentIn_iff.mpr ha)
  obtain ⟨γ, hγ⟩ := hconn.joinedIn a (mem_connectedComponentIn ha) b hb
  have hγK : ∀ t, γ t ∉ K := fun t h => connectedComponentIn_subset _ _ (hγ t) h
  have hne : ∀ z ∈ K, z - a ≠ 0 := fun z hz h => ha (by rwa [sub_eq_zero.mp h] at hz)
  have h := hasLogOn_of_homotopy (K := K) (fun t z => (z - γ t) / (z - a))
    (by
      apply ContinuousOn.div
      · exact (continuous_snd.continuousOn).sub
          (γ.continuous.comp continuous_fst).continuousOn
      · exact (continuous_snd.continuousOn).sub continuousOn_const
      · rintro ⟨t, z⟩ ⟨-, hz⟩
        exact hne z hz)
    (fun z hz => by
      simp only [γ.source]
      exact div_self (hne z hz))
    (fun t z hz => div_ne_zero (fun h => hγK t (by rwa [sub_eq_zero.mp h] at hz)) (hne z hz))
  simpa using h

/-- **The obstruction.** Let `U` be a bounded open set containing `a`. Let `h` be continuous and
without zeros on the closure of `U`. If $(z - a)^m / h(z)$ has a logarithm on the frontier of `U`,
then `m = 0`. Extend the logarithm to the plane by the Tietze theorem. Then $h$ times the
exponential of the extension, on `U`, and $(z - a)^m$, off `U`, paste to a function without zeros
on the plane. It has a logarithm, which contradicts `eq_zero_of_hasLogOn_sphere` on a big circle
around `a`. -/
theorem eq_zero_of_hasLogOn_frontier {U : Set ℂ} {a : ℂ} {m : ℤ} {h : ℂ → ℂ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : a ∈ U)
    (hh : ContinuousOn h (closure U)) (hne : ∀ z ∈ closure U, h z ≠ 0)
    (hlog : HasLogOn (frontier U) fun z => (z - a) ^ m / h z) : m = 0 := by
  classical
  obtain ⟨g₀, hg₀⟩ := hasLogOn_iff_subtype.mp hlog
  obtain ⟨G, hG⟩ := g₀.exists_restrict_eq isClosed_frontier
  have hGeq : ∀ z (hz : z ∈ frontier U), G z = g₀ ⟨z, hz⟩ := fun z hz => by
    rw [← hG]; rfl
  let F : ℂ → ℂ := fun z => if z ∈ U then h z * exp (G z) else (z - a) ^ m
  have haU : ∀ z ∈ closure Uᶜ, z - a ≠ 0 := by
    intro z hz hza
    rw [closure_compl] at hz
    apply hz
    rw [hU.interior_eq, sub_eq_zero.mp hza]
    exact ha
  have hF : Continuous F := by
    refine continuous_if ?_ ?_ ?_
    · intro z hz
      have hz' : z ∈ frontier U := hz
      have h1 := hg₀ ⟨z, hz'⟩
      have h2 : z ∈ closure U := hz'.1
      rw [hGeq z hz']
      change _ = (z - a) ^ m
      have h3 : (z - a) ^ m / h z = exp (g₀ ⟨z, hz'⟩) := h1
      rw [← h3]
      field_simp [hne z h2]
    · exact hh.mul (G.continuous.comp continuous_id |>.cexp).continuousOn
    · refine ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m ?_
      intro z hz
      exact Or.inl (haU z hz)
  have hFne : ∀ z, F z ≠ 0 := by
    intro z
    by_cases hz : z ∈ U
    · simp only [F, hz, ite_true]
      exact mul_ne_zero (hne z (subset_closure hz)) (exp_ne_zero _)
    · simp only [F, hz, ite_false]
      exact zpow_ne_zero _ (haU z (subset_closure hz))
  obtain ⟨R, hR⟩ := hb.subset_ball a
  have hRpos : 0 < R := by
    have := hR ha
    exact pos_of_mem_ball this
  refine eq_zero_of_hasLogOn_sphere (a := a) hRpos ?_
  refine ((hasLogOn_univ_of_ne_zero hF hFne).mono (subset_univ _)).congr fun z hz => ?_
  have hzU : z ∉ U := fun h' => by
    have h1 := hR h'
    rw [mem_ball] at h1
    rw [mem_sphere] at hz
    linarith
  simp [F, hzU]

/-- The complement of a closed disc around the origin is preconnected: it is the image of a
product of an interval and a line under polar coordinates. -/
theorem isPreconnected_compl_closedBall (R : ℝ) (hR : 0 ≤ R) :
    IsPreconnected (closedBall (0 : ℂ) R)ᶜ := by
  have h : (closedBall (0 : ℂ) R)ᶜ =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (Ioi R ×ˢ univ) := by
    ext z
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, mem_image, mem_prod,
      mem_Ioi, mem_univ, and_true, Prod.exists]
    constructor
    · intro hz
      exact ⟨‖z‖, arg z, hz, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨r, θ, hr, rfl⟩
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (hR.trans_lt hr)]
      exact hr
  rw [h]
  refine ((isPreconnected_Ioi).prod isPreconnected_univ).image _ ?_
  apply Continuous.continuousOn
  fun_prop

/-- At most one component of the complement of a compact set is unbounded. -/
theorem component_bounded_or {K : Set ℂ} (hK : IsCompact K) {a b : ℂ} (ha : a ∉ K) (hb : b ∉ K)
    (hab : connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) :
    Bornology.IsBounded (connectedComponentIn Kᶜ a) ∨
      Bornology.IsBounded (connectedComponentIn Kᶜ b) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨R', hR'pos, hR'⟩ : ∃ R' : ℝ, 0 ≤ R' ∧ K ⊆ closedBall (0 : ℂ) R' :=
    ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have hE := isPreconnected_compl_closedBall R' hR'pos
  have hEK : (closedBall (0 : ℂ) R')ᶜ ⊆ Kᶜ := compl_subset_compl.mpr hR'
  by_contra hcon
  push Not at hcon
  have key : ∀ c, c ∉ K → ¬ Bornology.IsBounded (connectedComponentIn Kᶜ c) →
      (closedBall (0 : ℂ) R')ᶜ ⊆ connectedComponentIn Kᶜ c := by
    intro c hc hunb
    have : ∃ x ∈ connectedComponentIn Kᶜ c, x ∈ (closedBall (0 : ℂ) R')ᶜ := by
      by_contra hno
      push Not at hno
      exact hunb ((isBounded_closedBall (x := (0 : ℂ)) (r := R')).subset fun x hx => by
        simpa using hno x hx)
    obtain ⟨x, hxc, hxE⟩ := this
    have h1 := hE.subset_connectedComponentIn hxE hEK
    rw [← connectedComponentIn_eq hxc] at h1
    exact h1
  have h1 := key a ha hcon.1
  have h2 := key b hb hcon.2
  obtain ⟨y, hy⟩ : ((closedBall (0 : ℂ) R')ᶜ).Nonempty := by
    refine ⟨((R' + 1 : ℝ) : ℂ), ?_⟩
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, norm_real, Real.norm_eq_abs,
      not_le]
    rw [abs_of_pos (by linarith)]
    linarith
  exact hab ((connectedComponentIn_eq (h1 hy)).trans (connectedComponentIn_eq (h2 hy)).symm)

/-- `b` does not lie in the closure of the component of `a`, when `b` lies in another component. -/
theorem notMem_closure_component {K : Set ℂ} (hK : IsClosed K) {a b : ℂ} (hb : b ∉ K)
    (hab : connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) :
    b ∉ closure (connectedComponentIn Kᶜ a) := by
  intro h
  rcases closure_component_subset hK a h with h | h
  · exact hab (connectedComponentIn_eq h)
  · exact hb h

/-- Eilenberg's criterion, the hard direction: if $(z - a)/(z - b)$ has a logarithm on the compact
set `K`, then `a` and `b` lie in the same component of the complement of `K`. -/
theorem component_eq_of_hasLogOn {K : Set ℂ} (hK : IsCompact K) {a b : ℂ} (ha : a ∉ K)
    (hb : b ∉ K) (hlog : HasLogOn K fun z => (z - a) / (z - b)) :
    connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b := by
  by_contra hab
  have main : ∀ {a b : ℂ}, a ∉ K → b ∉ K →
      connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b →
      Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      HasLogOn K (fun z => (z - a) / (z - b)) → False := by
    intro a b ha hb hab hbd hlog
    have hne : ∀ z ∈ closure (connectedComponentIn Kᶜ a), z - b ≠ 0 := fun z hz h => by
      rw [sub_eq_zero] at h
      exact notMem_closure_component hK.isClosed hb hab (h ▸ hz)
    have := eq_zero_of_hasLogOn_frontier (m := 1) (isOpen_component hK.isClosed a) hbd
      (mem_connectedComponentIn ha)
      (h := fun z => z - b) (continuousOn_id.sub continuousOn_const) hne
      ((hlog.mono (frontier_component_subset hK.isClosed a)).congr fun z _ => by simp)
    exact one_ne_zero this
  rcases component_bounded_or hK ha hb hab with h | h
  · exact main ha hb hab h hlog
  · refine main hb ha (Ne.symm hab) h (hlog.inv.congr fun z _ => ?_)
    rw [inv_div]

/-- A preconnected set that meets a set and its complement meets the frontier of the set. -/
theorem inter_frontier_nonempty_of_isPreconnected {T : Type*} [TopologicalSpace T] {C U : Set T}
    (hC : IsPreconnected C) (hin : (C ∩ U).Nonempty) (hout : (C ∩ Uᶜ).Nonempty) :
    (C ∩ frontier U).Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  obtain ⟨x, hxC, hxU⟩ := hin
  obtain ⟨y, hyC, hyU⟩ := hout
  have hin' : x ∈ interior U := by
    by_contra h
    have : x ∈ C ∩ frontier U := ⟨hxC, subset_closure hxU, h⟩
    rw [hcon] at this
    exact this
  have hout' : y ∉ closure U := fun h => by
    have : y ∈ C ∩ frontier U := ⟨hyC, h, fun h' => hyU (interior_subset h')⟩
    rw [hcon] at this
    exact this
  have hdisj : Disjoint (interior U) (closure U)ᶜ :=
    Set.disjoint_left.mpr fun z hz hz' => hz' (subset_closure (interior_subset hz))
  have hsub : C ⊆ interior U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases h : z ∈ interior U
    · exact Or.inl h
    · refine Or.inr fun h' => ?_
      have : z ∈ C ∩ frontier U := ⟨hz, h', h⟩
      rw [hcon] at this
      exact this
  have := hC.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl hdisj hsub
    ⟨x, hxC, hin'⟩ hyC
  exact hout' (subset_closure (interior_subset this))

end PaperLib.GraphMinor.Surface

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L393
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem isCompact_of_oArc (φ : Circle ≃ₜ F) : IsCompact F := by
  have : CompactSpace F := φ.compactSpace
  exact isCompact_iff_compactSpace.mpr this

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L547
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem componentsIn_eq_pair {T : Type u} [TopologicalSpace T] {X U V : Set T} (hU : IsOpen U)
    (hV : IsOpen V) (hUc : IsPreconnected U) (hVc : IsPreconnected V) (hUn : U.Nonempty)
    (hVn : V.Nonempty) (hdisj : Disjoint U V) (hX : X = U ∪ V) :
    componentsIn X = {U, V} := by
  have key : ∀ {U V : Set T}, IsOpen U → IsOpen V → IsPreconnected U → Disjoint U V →
      ∀ x ∈ U, connectedComponentIn (U ∪ V) x = U := by
    intro U V hU hV hUc hdisj x hx
    refine Subset.antisymm ?_ (hUc.subset_connectedComponentIn hx subset_union_left)
    have hC := isPreconnected_connectedComponentIn (F := U ∪ V) (x := x)
    have hsub := connectedComponentIn_subset (U ∪ V) x
    have := hC.subset_left_of_subset_union hU hV hdisj hsub
      ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩
    exact this
  subst hX
  ext C
  simp only [componentsIn, mem_image, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl (key hU hV hUc hdisj x hx)
    · right
      rw [union_comm]
      exact key hV hU hVc hdisj.symm x hx
  · rintro (rfl | rfl)
    · obtain ⟨x, hx⟩ := hUn
      exact ⟨x, Or.inl hx, key hU hV hUc hdisj x hx⟩
    · obtain ⟨x, hx⟩ := hVn
      refine ⟨x, Or.inr hx, ?_⟩
      rw [union_comm]
      exact key hV hU hVc hdisj.symm x hx

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L331
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

noncomputable def upperArc (φ : Circle ≃ₜ F) : C(unitInterval, ℂ) :=
  ⟨fun t => (φ (Circle.exp (Real.pi * t))).1, by fun_prop⟩

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L380
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem upperArc_zero_ne_one (φ : Circle ≃ₜ F) : upperArc φ 0 ≠ upperArc φ 1 := by
  intro h
  have h1 : Circle.exp (Real.pi * ((0 : unitInterval) : ℝ)) = Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) :=
    φ.injective (Subtype.ext h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
  simp only [Icc.coe_zero, mul_zero, Icc.coe_one, mul_one] at hm
  have hpi := Real.pi_pos
  have h2 : (2 * m + 1 : ℝ) = 0 := by
    have : Real.pi * (2 * m + 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hpi.ne'
  have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L428
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

private theorem div_sub_continuousOn {K : Set ℂ} {a b : ℂ} (hb : b ∉ K) :
    ContinuousOn (fun z => (z - a) / (z - b)) K := by
  refine (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_
  intro z hz h
  exact hb (by rwa [sub_eq_zero.mp h] at hz)

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L335
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

noncomputable def lowerArc (φ : Circle ≃ₜ F) : C(unitInterval, ℂ) :=
  ⟨fun t => (φ (Circle.exp (-(Real.pi * t)))).1, by fun_prop⟩

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L338
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem lowerArc_zero (φ : Circle ≃ₜ F) : lowerArc φ 0 = upperArc φ 0 := by
  change (φ (Circle.exp (-(Real.pi * ((0 : unitInterval) : ℝ))))).1 =
      (φ (Circle.exp (Real.pi * ((0 : unitInterval) : ℝ)))).1
  simp

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L306
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

private theorem semicircle_inter {s t : unitInterval} (h : Circle.exp (Real.pi * s) =
    Circle.exp (-(Real.pi * t))) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hpi := Real.pi_pos
  have hs := s.2
  have ht := t.2
  have hst : (s : ℝ) + t = 2 * m := by
    have : Real.pi * ((s : ℝ) + t) = Real.pi * (2 * m) := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  have hm0 : (0 : ℝ) ≤ m := by linarith [hs.1, ht.1]
  have hm1 : (m : ℝ) ≤ 1 := by linarith [hs.2, ht.2]
  have hm0' : 0 ≤ m := by exact_mod_cast hm0
  have hm1' : m ≤ 1 := by exact_mod_cast hm1
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · left
    simp only [Int.cast_zero, mul_zero] at hst
    exact ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [ht.1, hs.1]),
      Subtype.ext (show (t : ℝ) = 0 by linarith [ht.1, hs.1])⟩
  · right
    simp only [Int.cast_one, mul_one] at hst
    exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith [ht.2, hs.2]),
      Subtype.ext (show (t : ℝ) = 1 by linarith [ht.2, hs.2])⟩

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L343
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem lowerArc_one (φ : Circle ≃ₜ F) : lowerArc φ 1 = upperArc φ 1 := by
  have h3 : Circle.exp (-(Real.pi * ((1 : unitInterval) : ℝ))) = Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) :=
    Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩
  change (φ (Circle.exp (-(Real.pi * ((1 : unitInterval) : ℝ))))).1 =
      (φ (Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)))).1
  rw [h3]

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L364
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem range_upper_inter_lower (φ : Circle ≃ₜ F) :
    range (upperArc φ) ∩ range (lowerArc φ) = {upperArc φ 0, upperArc φ 1} := by
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    have h : Circle.exp (Real.pi * s) = Circle.exp (-(Real.pi * t)) :=
      φ.injective (Subtype.ext ht.symm)
    rcases semicircle_inter h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have h1 := lowerArc_zero φ
    have h2 := lowerArc_one φ
    rintro (rfl | rfl)
    · exact ⟨⟨0, rfl⟩, ⟨0, h1⟩⟩
    · exact ⟨⟨1, rfl⟩, ⟨1, h2⟩⟩

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L443
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

private theorem exponent_eq_zero (hF : IsClosed F) {a b c : ℂ} (hb : b ∉ F) (hc : c ∉ F)
    (ha : a ∉ F) (hbdd : Bornology.IsBounded (connectedComponentIn Fᶜ a))
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b)
    (hac : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c) {m₁ m₂ : ℤ}
    (hlog : HasLogOn F fun z => ((z - a) / (z - c)) ^ m₁ * ((z - b) / (z - c)) ^ m₂) : m₁ = 0 := by
  have hbU := notMem_closure_component hF hb hab
  have hcU := notMem_closure_component hF hc hac
  have hbne : ∀ z ∈ closure (connectedComponentIn Fᶜ a), z - b ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    exact hbU (h ▸ hz)
  have hcne : ∀ z ∈ closure (connectedComponentIn Fᶜ a), z - c ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    exact hcU (h ▸ hz)
  refine eq_zero_of_hasLogOn_frontier (isOpen_component hF a) hbdd (mem_connectedComponentIn ha)
    (h := fun z => (z - c) ^ m₁ * (z - b) ^ (-m₂) * (z - c) ^ m₂) ?_ ?_
    ((hlog.mono (frontier_component_subset hF a)).congr fun z hz => ?_)
  · refine ((ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m₁
      fun z hz => Or.inl (hcne z hz)).mul (ContinuousOn.zpow₀
      (continuousOn_id.sub continuousOn_const) (-m₂) fun z hz => Or.inl (hbne z hz))).mul
      (ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m₂
      fun z hz => Or.inl (hcne z hz))
  · intro z hz
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (hcne z hz)) (zpow_ne_zero _ (hbne z hz)))
      (zpow_ne_zero _ (hcne z hz))
  · have hzcl : z ∈ closure (connectedComponentIn Fᶜ a) := by
      exact (frontier_subset_closure hz)
    have h1 := hcne z hzcl
    have h2 := hbne z hzcl
    rw [div_zpow, div_zpow, zpow_neg]
    have h3 := zpow_ne_zero m₁ h1
    have h4 := zpow_ne_zero m₂ h1
    have h5 := zpow_ne_zero m₂ h2
    field_simp

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L162
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u

theorem hasLogOn_union {T : Type u} [TopologicalSpace T] {A B : Set T} (hA : IsClosed A)
    (hB : IsClosed B) {f gA gB : T → ℂ} (hgA : ContinuousOn gA A) (hgB : ContinuousOn gB B)
    (hfA : ∀ x ∈ A, f x = exp (gA x)) (hfB : ∀ x ∈ B, f x = exp (gB x))
    (hag : ∀ x ∈ A ∩ B, gA x = gB x) : HasLogOn (A ∪ B) f := by
  classical
  let g : T → ℂ := fun x => if x ∈ A then gA x else gB x
  have h1 : ContinuousOn g A := hgA.congr fun x hx => by simp [g, hx]
  have h2 : ContinuousOn g B := hgB.congr fun x hx => by
    by_cases h : x ∈ A
    · simp only [g, h, ite_true]
      exact hag x ⟨h, hx⟩
    · simp [g, h]
  refine ⟨g, h1.union_of_isClosed h2 hA hB, ?_⟩
  rintro x (hx | hx)
  · simp only [g, hx, ite_true]
    exact hfA x hx
  · by_cases h : x ∈ A
    · simp only [g, h, ite_true]
      exact hfA x h
    · simp only [g, h, ite_false]
      exact hfB x hx

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L187
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u

theorem exists_zpow_mul_zpow_hasLogOn {T : Type u} [TopologicalSpace T] {A B : Set T}
    (hA : IsClosed A) (hB : IsClosed B) {p q : T} (hp : p ∈ A ∩ B) (hq : q ∈ A ∩ B)
    (hinter : A ∩ B = {p, q}) {f₁ f₂ : T → ℂ}
    (h1A : HasLogOn A f₁) (h1B : HasLogOn B f₁) (h2A : HasLogOn A f₂) (h2B : HasLogOn B f₂) :
    ∃ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ HasLogOn (A ∪ B) fun x => f₁ x ^ m₁ * f₂ x ^ m₂ := by
  obtain ⟨g1A, c1A, e1A⟩ := h1A
  obtain ⟨g1B, c1B, e1B⟩ := h1B
  obtain ⟨g2A, c2A, e2A⟩ := h2A
  obtain ⟨g2B, c2B, e2B⟩ := h2B
  have hint : ∀ {f gA gB : T → ℂ}, (∀ x ∈ A, f x = exp (gA x)) → (∀ x ∈ B, f x = exp (gB x)) →
      ∀ x ∈ A ∩ B, ∃ n : ℤ, gA x - gB x = n * (2 * Real.pi * I) := by
    intro f gA gB hA hB x hx
    refine Complex.exp_eq_one_iff.mp ?_
    rw [exp_sub, ← hA x hx.1, ← hB x hx.2]
    have : exp (gB x) ≠ 0 := exp_ne_zero _
    rw [← hB x hx.2] at this
    exact div_self this
  obtain ⟨n1p, h1p⟩ := hint e1A e1B p hp
  obtain ⟨n1q, h1q⟩ := hint e1A e1B q hq
  obtain ⟨n2p, h2p⟩ := hint e2A e2B p hp
  obtain ⟨n2q, h2q⟩ := hint e2A e2B q hq
  -- The obstructions of the two functions.
  set n₁ := n1q - n1p
  set n₂ := n2q - n2p
  obtain ⟨m₁, m₂, hm, hzero⟩ : ∃ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ m₁ * n₁ + m₂ * n₂ = 0 := by
    by_cases h : n₁ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
    · exact ⟨n₂, -n₁, Or.inr (neg_ne_zero.mpr h), by ring⟩
  let c : ℂ := ((m₁ * n1p + m₂ * n2p : ℤ) : ℂ) * (2 * Real.pi * I)
  have hexpc : exp c = 1 := Complex.exp_eq_one_iff.mpr ⟨_, rfl⟩
  have hzero' : (m₁ : ℂ) * ((n1q : ℂ) - n1p) + (m₂ : ℂ) * ((n2q : ℂ) - n2p) = 0 := by
    have : ((m₁ * n₁ + m₂ * n₂ : ℤ) : ℂ) = 0 := by rw [hzero]; simp
    simpa [n₁, n₂] using this
  refine ⟨m₁, m₂, hm, ?_⟩
  refine hasLogOn_union (gA := fun x => (m₁ : ℂ) * g1A x + (m₂ : ℂ) * g2A x)
    (gB := fun x => (m₁ : ℂ) * g1B x + (m₂ : ℂ) * g2B x + c) hA hB
    ((continuousOn_const.mul c1A).add (continuousOn_const.mul c2A))
    (((continuousOn_const.mul c1B).add (continuousOn_const.mul c2B)).add continuousOn_const)
    (fun x hx => by
      simp only [e1A x hx, e2A x hx, exp_add, exp_int_mul])
    (fun x hx => by
      simp only [e1B x hx, e2B x hx, exp_add, exp_int_mul, hexpc, mul_one]) ?_
  rw [hinter]
  rintro x (rfl | rfl)
  · simp only [c]
    push_cast
    linear_combination (m₁ : ℂ) * h1p + (m₂ : ℂ) * h2p
  · simp only [c]
    push_cast
    linear_combination (m₁ : ℂ) * h1q + (m₂ : ℂ) * h2q +
      (2 * Real.pi * I) * hzero'

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L240
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u

theorem circle_mem_slitPlane {z : Circle} (hz : (z : ℂ) ≠ -1) : (z : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 : normSq (z : ℂ) = 1 := Circle.normSq_coe z
  rw [normSq_apply, h2] at h3
  have h4 : (z : ℂ).re = -1 := by nlinarith
  exact hz (Complex.ext (by simp [h4]) (by simp [h2]))

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L252
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u

theorem hasLogOn_diff_point {T : Type u} [TopologicalSpace T] {F : Set T} (φ : Circle ≃ₜ F)
    {f : T → ℂ} (hf : ContinuousOn f F) (hne : ∀ x ∈ F, f x ≠ 0) {x : T} (hx : x ∈ F) :
    HasLogOn (F \ {x}) f := by
  set w : Circle := φ.symm ⟨x, hx⟩ * Circle.exp Real.pi with hw
  let u : ℝ → ℂ := fun t => f (φ (w * Circle.exp t) : T)
  have hu : Continuous u := hf.comp_continuous (by fun_prop) fun t => (φ _).2
  obtain ⟨l, hl, hul⟩ := hasLogOn_univ_of_ne_zero hu fun t => hne _ (φ _).2
  have hlc : Continuous l := continuousOn_univ.mp hl
  let c : (F \ {x} : Set T) → Circle := fun y => φ.symm ⟨y.1, y.2.1⟩ * w⁻¹
  have hc : Continuous c := by fun_prop
  have hsl : ∀ y, ((c y : Circle) : ℂ) ∈ slitPlane := by
    intro y
    refine circle_mem_slitPlane fun h => y.2.2 ?_
    have h1 : c y = Circle.exp Real.pi := by
      apply Circle.ext
      rw [h, Circle.coe_exp, exp_pi_mul_I]
    have h2 : φ.symm ⟨y.1, y.2.1⟩ = φ.symm ⟨x, hx⟩ := by
      have h3 : φ.symm ⟨y.1, y.2.1⟩ = c y * w := by simp [c]
      rw [h3, h1, hw, mul_comm, mul_assoc]
      have h4 : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
        rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
      rw [h4, mul_one]
    have h5 := φ.symm.injective h2
    exact congr_arg Subtype.val h5
  rw [hasLogOn_iff_subtype]
  refine ⟨⟨fun y => l (arg (c y)), ?_⟩, fun y => ?_⟩
  · refine hlc.comp (continuous_iff_continuousAt.mpr fun y => ?_)
    have hcc : Continuous fun y => ((c y : Circle) : ℂ) := by fun_prop
    exact ContinuousAt.comp (f := fun y => ((c y : Circle) : ℂ)) (g := arg)
      (continuousAt_arg (hsl y)) hcc.continuousAt
  · have h1 := hul (arg (c y)) (mem_univ _)
    have h2 : w * Circle.exp (arg (c y)) = φ.symm ⟨y.1, y.2.1⟩ := by
      rw [Circle.exp_arg]
      simp [c]
    simp only [u, h2, Homeomorph.apply_symm_apply] at h1
    exact h1



end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L399
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

private theorem hasLogOn_semicircles (φ : Circle ≃ₜ F) {f : ℂ → ℂ} (hf : ContinuousOn f F)
    (hne : ∀ x ∈ F, f x ≠ 0) :
    HasLogOn (range (upperArc φ)) f ∧ HasLogOn (range (lowerArc φ)) f := by
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm0 : m ≠ 0 := fun h => by
    have := congr_arg Subtype.val h
    norm_num [m] at this
  have hm1 : m ≠ 1 := fun h => by
    have := congr_arg Subtype.val h
    norm_num [m] at this
  constructor
  · refine (hasLogOn_diff_point φ hf hne (x := lowerArc φ m) (φ _).2).mono ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨(φ _).2, fun h => ?_⟩
    have h' : Circle.exp (Real.pi * t) = Circle.exp (-(Real.pi * m)) :=
      φ.injective (Subtype.ext h)
    rcases semicircle_inter h' with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hm0 h2
    · exact hm1 h2
  · refine (hasLogOn_diff_point φ hf hne (x := upperArc φ m) (φ _).2).mono ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨(φ _).2, fun h => ?_⟩
    have h' : Circle.exp (Real.pi * m) = Circle.exp (-(Real.pi * t)) :=
      (φ.injective (Subtype.ext h)).symm
    rcases semicircle_inter h' with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact hm0 h2
    · exact hm1 h2

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L292
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

private theorem exists_semicircle (w : Circle) :
    ∃ t : unitInterval, w = Circle.exp (Real.pi * t) ∨ w = Circle.exp (-(Real.pi * t)) := by
  have hpi := Real.pi_pos
  have hdiv : ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ Real.pi → θ / Real.pi ∈ unitInterval := fun h0 h1 =>
    ⟨div_nonneg h0 hpi.le, (div_le_one hpi).mpr h1⟩
  rcases le_total 0 (arg (w : ℂ)) with h | h
  · refine ⟨⟨_, hdiv h (arg_le_pi _)⟩, Or.inl ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hpi.ne', Circle.exp_arg]
  · refine ⟨⟨_, hdiv (neg_nonneg.mpr h) (by linarith [neg_pi_lt_arg (w : ℂ)])⟩, Or.inr ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hpi.ne', neg_neg, Circle.exp_arg]

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L350
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem range_upper_union_lower (φ : Circle ≃ₜ F) :
    range (upperArc φ) ∪ range (lowerArc φ) = F := by
  ext x
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact (φ _).2
  · intro hx
    obtain ⟨t, ht | ht⟩ := exists_semicircle (φ.symm ⟨x, hx⟩)
    · refine Or.inl ⟨t, ?_⟩
      change (φ (Circle.exp (Real.pi * t))).1 = x
      rw [← ht]; simp
    · refine Or.inr ⟨t, ?_⟩
      change (φ (Circle.exp (-(Real.pi * t)))).1 = x
      rw [← ht]; simp

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L434
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

private theorem div_sub_ne_zero {K : Set ℂ} {a b : ℂ} (ha : a ∉ K) (hb : b ∉ K) :
    ∀ z ∈ K, (z - a) / (z - b) ≠ 0 := by
  intro z hz
  refine div_ne_zero (fun h => ha ?_) (fun h => hb ?_)
  · rwa [sub_eq_zero.mp h] at hz
  · rwa [sub_eq_zero.mp h] at hz

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L479
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem component_eq_or_eq (φ : Circle ≃ₜ F) {a b c : ℂ} (ha : a ∉ F) (hb : b ∉ F) (hc : c ∉ F)
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b)
    (hac : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c)
    (hbc : connectedComponentIn Fᶜ b ≠ connectedComponentIn Fᶜ c) : False := by
  have hcomp := isCompact_of_oArc φ
  have hF := hcomp.isClosed
  have main : ∀ {a b c : ℂ}, a ∉ F → b ∉ F → c ∉ F →
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b →
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c →
      connectedComponentIn Fᶜ b ≠ connectedComponentIn Fᶜ c →
      Bornology.IsBounded (connectedComponentIn Fᶜ a) →
      Bornology.IsBounded (connectedComponentIn Fᶜ b) → False := by
    intro a b c ha hb hc hab hac hbc hba hbb
    obtain ⟨h1A, h1B⟩ := hasLogOn_semicircles φ (div_sub_continuousOn (a := a) hc)
      (div_sub_ne_zero ha hc)
    obtain ⟨h2A, h2B⟩ := hasLogOn_semicircles φ (div_sub_continuousOn (a := b) hc)
      (div_sub_ne_zero hb hc)
    have hA : IsClosed (range (upperArc φ)) := (isCompact_range (upperArc φ).continuous).isClosed
    have hB : IsClosed (range (lowerArc φ)) := (isCompact_range (lowerArc φ).continuous).isClosed
    have hinter := range_upper_inter_lower φ
    have hp : upperArc φ 0 ∈ range (upperArc φ) ∩ range (lowerArc φ) := by rw [hinter]; simp
    have hq : upperArc φ 1 ∈ range (upperArc φ) ∩ range (lowerArc φ) := by rw [hinter]; simp
    obtain ⟨m₁, m₂, hm, hlog⟩ := exists_zpow_mul_zpow_hasLogOn hA hB hp hq hinter h1A h1B h2A h2B
    rw [range_upper_union_lower] at hlog
    rcases hm with hm | hm
    · exact hm (exponent_eq_zero hF hb hc ha hba hab hac hlog)
    · refine hm (exponent_eq_zero (m₂ := m₁) hF ha hc hb hbb hab.symm hbc ?_)
      exact hlog.congr fun z _ => mul_comm _ _
  rcases component_bounded_or hcomp ha hb hab with h1 | h1
  · rcases component_bounded_or hcomp hb hc hbc with h2 | h2
    · exact main ha hb hc hab hac hbc h1 h2
    · exact main ha hc hb hac hab hbc.symm h1 h2
  · rcases component_bounded_or hcomp ha hc hac with h2 | h2
    · exact main ha hb hc hab hac hbc h2 h1
    · exact main hb hc ha hbc hab.symm hac.symm h1 h2

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L58
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u

theorem hasLogOn_sub_sphere {p q : ℂ} {ρ : ℝ} (hpq : ρ < ‖p - q‖) (hρ : 0 < ρ) :
    HasLogOn (sphere p ρ) fun z => z - q := by
  have hne : p - q ≠ 0 := norm_pos_iff.mp (hρ.trans hpq)
  have h : HasLogOn (sphere p ρ) fun z => (z - q) / (p - q) := by
    refine hasLogOn_of_slitPlane (by fun_prop) fun z hz => ?_
    rw [mem_sphere, dist_eq_norm] at hz
    have h1 : (z - q) / (p - q) = 1 + (z - p) / (p - q) := by field_simp; ring
    rw [h1]
    have h2 : ‖(z - p) / (p - q)‖ < 1 := by
      rw [norm_div, hz, div_lt_one (hρ.trans hpq)]
      exact hpq
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have h3 := abs_lt.mp ((abs_re_le_norm _).trans_lt h2)
    simp only [add_re, one_re]
    linarith [h3.1]
  refine (h.mul (hasLogOn_const hne)).congr fun z _ => ?_
  field_simp

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L45
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u

theorem hasLogOn_compl_range (α : C(unitInterval, ℂ)) :
    HasLogOn (range α)ᶜ fun z => (z - α 1) / (z - α 0) := by
  have hne : ∀ t, ∀ z ∈ (range α)ᶜ, z - α t ≠ 0 := fun t z hz h =>
    hz ⟨t, (sub_eq_zero.mp h).symm⟩
  refine hasLogOn_of_homotopy (K := (range α)ᶜ) (fun t z => (z - α t) / (z - α 0)) ?_
    (fun z hz => div_self (hne 0 z hz)) (fun t z hz => div_ne_zero (hne t z hz) (hne 0 z hz))
  apply ContinuousOn.div
  · exact continuous_snd.continuousOn.sub (α.continuous.comp continuous_fst).continuousOn
  · exact continuous_snd.continuousOn.sub continuousOn_const
  · rintro ⟨t, z⟩ ⟨-, hz⟩
    exact hne 0 z hz

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L78
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u

theorem not_isPreconnected_compl_union {α β : C(unitInterval, ℂ)} {p q : ℂ} (hα0 : α 0 = p) (hα1 : α 1 = q)
    (hβ0 : β 0 = p) (hβ1 : β 1 = q) (hpq : p ≠ q) (hinter : range α ∩ range β = {p, q}) :
    ¬ IsPreconnected (range α ∪ range β)ᶜ := by
  classical
  intro hconn
  have hAc : IsClosed (range α) := (isCompact_range α.continuous).isClosed
  have hBc : IsClosed (range β) := (isCompact_range β.continuous).isClosed
  obtain ⟨gA, hgA, hfA⟩ := hasLogOn_compl_range α
  obtain ⟨gB, hgB, hfB⟩ := hasLogOn_compl_range β
  simp only [hα0, hα1] at hfA
  simp only [hβ0, hβ1] at hfB
  have hbdd : Bornology.IsBounded (range α ∪ range β) :=
    (isCompact_range α.continuous).isBounded.union (isCompact_range β.continuous).isBounded
  obtain ⟨z₀, hz₀⟩ : ((range α ∪ range β)ᶜ).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    rw [hemp] at hbdd
    exact NormedSpace.unbounded_univ ℝ ℂ hbdd
  have hsplit : ∀ {z}, z ∈ (range α ∪ range β)ᶜ → z ∈ (range α)ᶜ ∧ z ∈ (range β)ᶜ := fun hz =>
    ⟨fun h => hz (Or.inl h), fun h => hz (Or.inr h)⟩
  have hratio : ∀ z ∈ (range α ∪ range β)ᶜ, exp (gA z) = exp (gB z) := fun z hz => by
    rw [← hfA z (hsplit hz).1, ← hfB z (hsplit hz).2]
  set c := gA z₀ - gB z₀ with hc
  have hexpc : exp c = 1 := by
    rw [hc, exp_sub, hratio z₀ hz₀, div_self (exp_ne_zero _)]
  have hUo : IsOpen (range α ∪ range β)ᶜ := (hAc.union hBc).isOpen_compl
  have hdiff : ∀ z ∈ (range α ∪ range β)ᶜ, gA z = gB z + c := by
    intro z hz
    have hcontA : ContinuousOn gA (range α ∪ range β)ᶜ := hgA.mono fun w hw => (hsplit hw).1
    have hcontB : ContinuousOn gB (range α ∪ range β)ᶜ := hgB.mono fun w hw => (hsplit hw).2
    have h := eq_of_exp_eq_one (g := fun w => gA w - gB w) hconn (hcontA.sub hcontB)
      (fun w hw => by simp only [exp_sub, hratio w hw]; exact div_self (exp_ne_zero _)) hz hz₀
    rw [hc]
    linear_combination h
  let L : ℂ → ℂ := fun z => if z ∈ range α then gB z + c else gA z
  set ρ := ‖p - q‖ / 2 with hρdef
  have hpqpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have hρ : 0 < ρ := by positivity
  have hρlt : ρ < ‖p - q‖ := by rw [hρdef]; linarith
  have hnotp : ∀ z ∈ sphere p ρ, z ≠ p := fun z hz h => by
    rw [mem_sphere, h, dist_self] at hz
    exact hρ.ne hz
  have hnotq : ∀ z ∈ sphere p ρ, z ≠ q := fun z hz h => by
    rw [mem_sphere, h, dist_eq_norm, norm_sub_rev] at hz
    exact hρlt.ne hz.symm
  have hLA : ∀ z ∈ (range α)ᶜ, L =ᶠ[𝓝 z] gA := fun z hz => by
    filter_upwards [hAc.isOpen_compl.mem_nhds hz] with w hw
    have hw' : w ∉ range α := hw
    simp only [L, hw', ite_false]
  have hLB : ∀ z ∈ (range β)ᶜ, L =ᶠ[𝓝 z] fun w => gB w + c := fun z hz => by
    filter_upwards [hBc.isOpen_compl.mem_nhds hz] with w hw
    by_cases h : w ∈ range α
    · simp only [L, h, ite_true]
    · simp only [L, h, ite_false]
      exact hdiff w fun h' => h'.elim h hw
  have hnotB : ∀ z ∈ sphere p ρ, z ∈ range α → z ∈ (range β)ᶜ := fun z hz hza hzb => by
    have : z ∈ ({p, q} : Set ℂ) := hinter ▸ ⟨hza, hzb⟩
    rcases this with h | h
    · exact hnotp z hz h
    · exact hnotq z hz h
  have hLcont : ContinuousOn L (sphere p ρ) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases hza : z ∈ range α
    · have hzb := hnotB z hz hza
      exact (((hgB.continuousAt (hBc.isOpen_compl.mem_nhds hzb)).add continuousAt_const)).congr
        (hLB z hzb).symm
    · exact (hgA.continuousAt (hAc.isOpen_compl.mem_nhds hza)).congr (hLA z hza).symm
  have hlogr : HasLogOn (sphere p ρ) fun z => (z - q) / (z - p) := by
    refine ⟨L, hLcont, fun z hz => ?_⟩
    by_cases hza : z ∈ range α
    · simp only [L, hza, ite_true]
      rw [exp_add, hexpc, mul_one]
      exact hfB z (hnotB z hz hza)
    · simp only [L, hza, ite_false]
      exact hfA z hza
  have hfinal : HasLogOn (sphere p ρ) fun z => (z - p) ^ (1 : ℤ) := by
    refine ((hasLogOn_sub_sphere hρlt hρ).div hlogr).congr fun z hz => ?_
    have h1 : z - p ≠ 0 := sub_ne_zero.mpr (hnotp z hz)
    have h2 : z - q ≠ 0 := sub_ne_zero.mpr (hnotq z hz)
    field_simp
  exact one_ne_zero (eq_zero_of_hasLogOn_sphere hρ hfinal)

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L519
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem subset_frontier_component (φ : Circle ≃ₜ F) {a b : ℂ} (ha : a ∉ F) (hb : b ∉ F)
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b) :
    F ⊆ frontier (connectedComponentIn Fᶜ a) := by
  intro x hx
  by_contra hxU
  have hF := (isCompact_of_oArc φ).isClosed
  set U := connectedComponentIn Fᶜ a with hUdef
  have hUo : IsOpen U := isOpen_component hF a
  have hsub : frontier U ⊆ F := frontier_component_subset hF a
  have hK : IsCompact (frontier U) := (isCompact_of_oArc φ).of_isClosed_subset isClosed_frontier
      hsub
  have haU : a ∈ U := mem_connectedComponentIn ha
  have hbU : b ∉ U := fun h => hab (connectedComponentIn_eq h)
  have hlog : HasLogOn (frontier U) fun z => (z - a) / (z - b) :=
    (hasLogOn_diff_point φ (div_sub_continuousOn hb) (div_sub_ne_zero ha hb) hx).mono
      fun y hy => ⟨hsub hy, fun h => hxU (h ▸ hy)⟩
  have haK : a ∉ frontier U := fun h => ha (hsub h)
  have hbK : b ∉ frontier U := fun h => hb (hsub h)
  have heq := component_eq_of_hasLogOn hK haK hbK hlog
  have hbC : b ∈ connectedComponentIn (frontier U)ᶜ a := by
    rw [heq]; exact mem_connectedComponentIn hbK
  have hC := isPreconnected_connectedComponentIn (F := (frontier U)ᶜ) (x := a)
  obtain ⟨y, hy1, hy2⟩ := inter_frontier_nonempty_of_isPreconnected hC
    ⟨a, mem_connectedComponentIn haK, haU⟩ ⟨b, hbC, hbU⟩
  exact connectedComponentIn_subset _ _ hy1 hy2

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean#L578
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem jordan_complex (φ : Circle ≃ₜ F) :
    ∃ A B, IsJordanSplit F A B ∧ Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B := by
  have hcomp := isCompact_of_oArc φ
  have hF := hcomp.isClosed
  have hnotconn : ¬ IsPreconnected Fᶜ := by
    have h := not_isPreconnected_compl_union (α := upperArc φ) (β := lowerArc φ) rfl rfl
      (lowerArc_zero φ) (lowerArc_one φ) (upperArc_zero_ne_one φ) (range_upper_inter_lower φ)
    rwa [range_upper_union_lower] at h
  -- Two points in different components.
  have hne : ∃ a b, a ∉ F ∧ b ∉ F ∧ connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b := by
    by_contra hcon
    push Not at hcon
    apply hnotconn
    by_cases hemp : (Fᶜ).Nonempty
    · obtain ⟨x, hx⟩ := hemp
      have : Fᶜ = connectedComponentIn Fᶜ x := by
        refine Subset.antisymm (fun y hy => ?_) (connectedComponentIn_subset _ _)
        rw [hcon x y hx hy]
        exact mem_connectedComponentIn hy
      rw [this]
      exact isPreconnected_connectedComponentIn
    · rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp]
      exact isPreconnected_empty
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := hne
  -- Choose `a` in a bounded component.
  obtain ⟨a, b, ha, hb, hab, hbdd⟩ : ∃ a b, a ∉ F ∧ b ∉ F ∧
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b ∧
      Bornology.IsBounded (connectedComponentIn Fᶜ a) := by
    rcases component_bounded_or hcomp ha₀ hb₀ hab₀ with h | h
    · exact ⟨a₀, b₀, ha₀, hb₀, hab₀, h⟩
    · exact ⟨b₀, a₀, hb₀, ha₀, hab₀.symm, h⟩
  have hcover : ∀ c, c ∉ F → c ∈ connectedComponentIn Fᶜ a ∨ c ∈ connectedComponentIn Fᶜ b := by
    intro c hc
    by_contra hcon
    push Not at hcon
    refine component_eq_or_eq φ ha hb hc hab (fun h => hcon.1 ?_) (fun h => hcon.2 ?_)
    · rw [h]; exact mem_connectedComponentIn hc
    · rw [h]; exact mem_connectedComponentIn hc
  have hunion : Fᶜ = connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b := by
    refine Subset.antisymm (fun c hc => hcover c hc) (union_subset ?_ ?_) <;>
      exact connectedComponentIn_subset _ _
  have hdisj : Disjoint (connectedComponentIn Fᶜ a) (connectedComponentIn Fᶜ b) := by
    refine Set.disjoint_left.mpr fun x hxa hxb => hab ?_
    rw [connectedComponentIn_eq hxa, connectedComponentIn_eq hxb]
  refine ⟨_, _, ⟨hab, ?_, ?_, ?_⟩, hbdd, ?_⟩
  · rw [← compl_eq_univ_sdiff]
    exact componentsIn_eq_pair (isOpen_component hF a) (isOpen_component hF b)
      isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn
      ⟨a, mem_connectedComponentIn ha⟩ ⟨b, mem_connectedComponentIn hb⟩ hdisj hunion
  · exact Subset.antisymm (frontier_component_subset hF a) (subset_frontier_component φ ha hb hab)
  · exact Subset.antisymm (frontier_component_subset hF b)
      (subset_frontier_component φ hb ha hab.symm)
  · intro hbddb
    have huniv : (univ : Set ℂ) = F ∪ (connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b) := by
      rw [← hunion, union_compl_self]
    have : Bornology.IsBounded (univ : Set ℂ) := by
      rw [huniv]
      exact hcomp.isBounded.union (hbdd.union hbddb)
    exact NormedSpace.unbounded_univ ℝ ℂ this



end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/InvarianceOfDomain.lean#L40
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric Complex
universe u v

theorem hasLogOn_closedBall {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall c r)) (hne : ∀ z ∈ closedBall c r, f z ≠ 0) :
    HasLogOn (closedBall c r) f := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hmem : ∀ (t : unitInterval), ∀ z ∈ closedBall c r, c + (t : ℝ) • (z - c) ∈ closedBall c r := by
    intro t z hz
    have := (convex_closedBall c r).add_smul_sub_mem hc hz t.2
    exact this
  have h := hasLogOn_of_homotopy (K := closedBall c r)
    (fun t z => f (c + (t : ℝ) • (z - c)) / f c) ?_ (fun z _ => by simp [hne c hc])
    (fun t z hz => div_ne_zero (hne _ (hmem t z hz)) (hne c hc))
  · refine (h.mul (hasLogOn_const (hne c hc))).congr fun z _ => ?_
    simp [hne c hc]
  · refine ContinuousOn.div_const (hf.comp (by fun_prop) ?_) _
    rintro ⟨t, z⟩ ⟨-, hz⟩
    exact hmem t z hz

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/InvarianceOfDomain.lean#L58
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric Complex
universe u v

theorem component_eq_of_image_closedBall {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {g : ℂ → ℂ}
    (hg : ContinuousOn g (closedBall c r)) (hinj : InjOn g (closedBall c r)) {a b : ℂ}
    (ha : a ∉ g '' closedBall c r) (hb : b ∉ g '' closedBall c r) :
    connectedComponentIn (g '' closedBall c r)ᶜ a = connectedComponentIn (g '' closedBall c r)ᶜ b :=
        by
  have hcomp : IsCompact (g '' closedBall c r) := (isCompact_closedBall c r).image_of_continuousOn
      hg
  refine component_eq_of_hasLogOn hcomp ha hb ?_
  have hsne : ∀ z ∈ closedBall c r, g z - a ≠ 0 ∧ g z - b ≠ 0 := fun z hz =>
    ⟨fun h => ha ⟨z, hz, sub_eq_zero.mp h⟩, fun h => hb ⟨z, hz, sub_eq_zero.mp h⟩⟩
  refine hasLogOn_image (isCompact_closedBall c r) hg hinj (hasLogOn_closedBall hr ?_ ?_)
  · exact (hg.sub continuousOn_const).div (hg.sub continuousOn_const) fun z hz => (hsne z hz).2
  · exact fun z hz => div_ne_zero (hsne z hz).1 (hsne z hz).2

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/InvarianceOfDomain.lean#L74
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric Complex
universe u v

theorem isOpen_image_of_injOn {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : ContinuousOn g U)
    (hinj : InjOn g U) : IsOpen (g '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  have hgB : ContinuousOn g (closedBall p r) := hg.mono hball
  have hiB : InjOn g (closedBall p r) := hinj.mono hball
  have hK : IsCompact (g '' closedBall p r) := (isCompact_closedBall p r).image_of_continuousOn hgB
  -- The image `J` of the circle, as an `O`-arc.
  let c : Circle → ℂ := fun w => p + r * (w : ℂ)
  have hcm : ∀ w, c w ∈ sphere p r := fun w => by
    simp [c, abs_of_pos hr, Circle.norm_coe]
  have hcB : ∀ w, c w ∈ closedBall p r := fun w => sphere_subset_closedBall (hcm w)
  have hcsurj : ∀ z ∈ sphere p r, ∃ w, c w = z := by
    intro z hz
    have hz' : ‖z - p‖ = r := by simpa [dist_eq_norm] using hz
    have hne : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hn : ‖(z - p) / r‖ = 1 := by
      rw [norm_div, hz', norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']
    refine ⟨⟨(z - p) / r, mem_sphere_zero_iff_norm.mpr hn⟩, ?_⟩
    change p + r * ((z - p) / r) = z
    field_simp
    ring
  have hccont : Continuous c := by fun_prop
  have hcinj : Function.Injective c := by
    intro x y hxy
    have hne : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have : (x : ℂ) = y := mul_left_cancel₀ hne (add_left_cancel hxy)
    exact Circle.ext this
  let γ : Circle → ℂ := fun w => g (c w)
  have hγc : Continuous γ := hgB.comp_continuous hccont hcB
  have hγi : Function.Injective γ := fun x y hxy => hcinj (hiB (hcB x) (hcB y) hxy)
  have hemb := hγc.isClosedEmbedding hγi
  obtain ⟨A, B, ⟨hne, hcomp, hAf, hBf⟩, hAb, hBb⟩ :=
    jordan_complex (F := range γ) hemb.isEmbedding.toHomeomorph
  have hJc : IsClosed (range γ) := hemb.isClosed_range
  have hset : (univ : Set ℂ) \ range γ = (range γ)ᶜ := (compl_eq_univ_sdiff _).symm
  rw [hset] at hcomp
  have hAmem : A ∈ componentsIn (range γ)ᶜ := by rw [hcomp]; simp
  have hBmem : B ∈ componentsIn (range γ)ᶜ := by rw [hcomp]; simp
  obtain ⟨xa, hxa, rfl⟩ := hAmem
  obtain ⟨xb, hxb, rfl⟩ := hBmem
  set A := connectedComponentIn (range γ)ᶜ xa with hAdef
  set B := connectedComponentIn (range γ)ᶜ xb with hBdef
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun y h1 h2 => hne (by
    rw [hAdef, hBdef, connectedComponentIn_eq h1, connectedComponentIn_eq h2])
  have hcover : ∀ y, y ∉ range γ → y ∈ A ∨ y ∈ B := by
    intro y hy
    have h1 : connectedComponentIn (range γ)ᶜ y ∈ ({A, B} : Set (Set ℂ)) :=
      hcomp ▸ mem_image_of_mem _ hy
    rcases h1 with h1 | h1
    · exact Or.inl (h1 ▸ mem_connectedComponentIn hy)
    · exact Or.inr (h1 ▸ mem_connectedComponentIn hy)
  have hJsub : range γ ⊆ g '' closedBall p r := by
    rintro _ ⟨w, rfl⟩
    exact ⟨_, hcB w, rfl⟩
  -- The complement `W` of the image of the closed disc lies in `B`.
  set W := (g '' closedBall p r)ᶜ with hW
  have hWsub : W ⊆ (range γ)ᶜ := compl_subset_compl.mpr hJsub
  have hWpre : IsPreconnected W := by
    by_cases hemp : W.Nonempty
    · obtain ⟨y, hy⟩ := hemp
      have : W = connectedComponentIn W y := by
        refine Subset.antisymm (fun z hz => ?_) (connectedComponentIn_subset _ _)
        rw [hW, component_eq_of_image_closedBall hr.le hgB hiB hy hz]
        exact mem_connectedComponentIn hz
      rw [this]
      exact isPreconnected_connectedComponentIn
    · rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp]
      exact isPreconnected_empty
  have hWbdd : ¬ Bornology.IsBounded W := fun h => by
    have : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← union_compl_self (g '' closedBall p r)]
      exact hK.isBounded.union h
    exact NormedSpace.unbounded_univ ℝ ℂ this
  have hAo : IsOpen A := isOpen_component hJc xa
  have hBo : IsOpen B := isOpen_component hJc xb
  have hWB : W ⊆ B := by
    have hsub : W ⊆ A ∪ B := fun y hy => hcover y (hWsub hy)
    by_cases hcase : (W ∩ A).Nonempty
    · have := hWpre.subset_left_of_subset_union hAo hBo hdisj hsub hcase
      exact absurd (hAb.subset this) hWbdd
    · have hWne : W.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        exact hWbdd (hemp ▸ Bornology.isBounded_empty)
      obtain ⟨y, hy⟩ := hWne
      refine hWpre.subset_right_of_subset_union hAo hBo hdisj hsub ⟨y, hy, ?_⟩
      exact (hcover y (hWsub hy)).resolve_left fun h => hcase ⟨y, hy, h⟩
  -- The image of the open disc is `A`.
  have hball2 : ∀ z ∈ ball p r, g z ∉ range γ := by
    rintro z hz ⟨w, hw⟩
    have h1 := hiB (hcB w) (ball_subset_closedBall hz) hw
    have h2 := hcm w
    rw [h1, mem_sphere] at h2
    rw [mem_ball] at hz
    exact hz.ne h2
  have hgball : IsPreconnected (g '' ball p r) :=
    (convex_ball p r).isPreconnected.image _ (hgB.mono ball_subset_closedBall)
  have hgsub : g '' ball p r ⊆ A ∪ B := by
    rintro _ ⟨z, hz, rfl⟩
    exact hcover _ (hball2 z hz)
  have hcl : ∀ z ∈ closedBall p r, z ∈ ball p r ∨ z ∈ sphere p r := by
    intro z hz
    rcases lt_or_eq_of_le (mem_closedBall.mp hz) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hAsub : A ⊆ g '' ball p r := by
    intro y hy
    have hyJ : y ∉ range γ := connectedComponentIn_subset _ _ hy
    have hyW : y ∉ W := fun h => Set.disjoint_left.mp hdisj hy (hWB h)
    obtain ⟨z, hz, rfl⟩ : y ∈ g '' closedBall p r := by simpa [hW] using hyW
    rcases hcl z hz with h | h
    · exact ⟨z, h, rfl⟩
    · obtain ⟨w, rfl⟩ := hcsurj z h
      exact absurd ⟨w, rfl⟩ hyJ
  have hgA : g '' ball p r ⊆ A := by
    have hnA : A.Nonempty := ⟨xa, mem_connectedComponentIn hxa⟩
    obtain ⟨y, hy⟩ := hnA
    obtain ⟨z, hz, rfl⟩ := hAsub hy
    exact hgball.subset_left_of_subset_union hAo hBo hdisj hgsub ⟨_, ⟨z, hz, rfl⟩, hy⟩
  have hAeq : A = g '' ball p r := Subset.antisymm hAsub hgA
  refine Filter.mem_of_superset (hAo.mem_nhds (hgA ⟨p, mem_ball_self hr, rfl⟩)) ?_
  rw [hAeq]
  exact image_mono (ball_subset_closedBall.trans hball)

end PaperLib.GraphMinor.Surface
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/ArcInPath.lean#L37
namespace PaperLib.GraphMinor.Surface

open Set Topology


variable {X : Type*} [TopologicalSpace X]

/-- The closed set `T` contains the ends of `[0, 1]`, and `γ` agrees at the two ends of each gap. -/
def IsAdmissible (γ : unitInterval → X) (T : Set unitInterval) : Prop :=
  IsClosed T ∧ (0 : unitInterval) ∈ T ∧ (1 : unitInterval) ∈ T ∧
    ∀ a ∈ T, ∀ b ∈ T, a < b → Ioo a b ∩ T = ∅ → γ a = γ b

/-- The intersection of a chain of admissible sets is admissible. -/
private theorem isAdmissible_sInter [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) {c : Set (Set unitInterval)}
    (hc : ∀ T ∈ c, IsAdmissible γ T) (hchain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    IsAdmissible γ (⋂₀ c) := by
  refine ⟨isClosed_sInter fun T hT => (hc T hT).1, fun T hT => (hc T hT).2.1,
    fun T hT => (hc T hT).2.2.1, fun a ha b hb hab hgap => ?_⟩
  by_contra hne'
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hne'
  have hUn : γ ⁻¹' U ∈ 𝓝[>] a := mem_nhdsWithin_of_mem_nhds (hγ.continuousAt.preimage_mem_nhds
    (hU.mem_nhds haU))
  have hVn : γ ⁻¹' V ∈ 𝓝[<] b := mem_nhdsWithin_of_mem_nhds (hγ.continuousAt.preimage_mem_nhds
    (hV.mem_nhds hbV))
  obtain ⟨a', ha', hUsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hab).mp hUn
  obtain ⟨b', hb', hVsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hab).mp hVn
  -- Choose points `p ≤ q` strictly inside the gap, near `a` and near `b`.
  have ha'' : a < a' := ha'
  have hb'' : b' < b := hb'
  obtain ⟨p, hp⟩ := exists_between (lt_min ha'' hab)
  have hpa' : p < a' := lt_of_lt_of_le hp.2 (min_le_left _ _)
  have hpb : p < b := lt_of_lt_of_le hp.2 (min_le_right _ _)
  obtain ⟨q, hq⟩ := exists_between (max_lt hb'' hpb)
  have hqb' : b' < q := lt_of_le_of_lt (le_max_left _ _) hq.1
  have hpq : p < q := lt_of_le_of_lt (le_max_right _ _) hq.1
  -- One member of the chain misses `[p, q]`.
  have hmiss : ∃ T ∈ c, Icc p q ∩ T = ∅ := by
    by_contra hall
    push Not at hall
    have hcomp : IsCompact (Icc p q) := isCompact_Icc
    have hnon := hcomp.inter_iInter_nonempty (fun T : c => T.1) (fun T => (hc T.1 T.2).1) ?_
    · obtain ⟨z, hz1, hz2⟩ := hnon
      have hz : z ∈ ⋂₀ c := mem_sInter.mpr fun T hT => mem_iInter.mp hz2 ⟨T, hT⟩
      have hzgap : z ∈ Ioo a b := ⟨lt_of_lt_of_le hp.1 hz1.1, lt_of_le_of_lt hz1.2 hq.2⟩
      have : z ∈ Ioo a b ∩ ⋂₀ c := ⟨hzgap, hz⟩
      rw [hgap] at this
      exact this
    · intro s
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨T, hT⟩ := hne
        obtain ⟨z, hz⟩ := hall T hT
        exact ⟨z, hz.1, by simp⟩
      | insert T s hTs ih =>
        obtain ⟨z, hz1, hz2⟩ := ih
        by_cases hs : s = ∅
        · subst hs
          obtain ⟨z', hz'⟩ := hall T.1 T.2
          exact ⟨z', hz'.1, by simpa using hz'.2⟩
        · -- The smallest set in `s ∪ {T}` lies in all of them.
          have hmin : ∃ T' ∈ c, (T' ⊆ T.1) ∧ ∀ W ∈ s, T' ⊆ W.1 := by
            have : ∀ s : Finset c, ∃ T' ∈ c, (T' ⊆ T.1) ∧ ∀ W ∈ s, T' ⊆ W.1 := by
              intro s
              induction s using Finset.induction_on with
              | empty => exact ⟨T.1, T.2, Subset.rfl, by simp⟩
              | insert W s _ ih =>
                obtain ⟨T', hT', h1, h2⟩ := ih
                rcases hchain.total hT' W.2 with h | h
                · refine ⟨T', hT', h1, ?_⟩
                  intro W' hW'
                  rcases Finset.mem_insert.mp hW' with rfl | hW'
                  · exact h
                  · exact h2 W' hW'
                · refine ⟨W.1, W.2, h.trans h1, ?_⟩
                  intro W' hW'
                  rcases Finset.mem_insert.mp hW' with rfl | hW'
                  · exact Subset.rfl
                  · exact h.trans (h2 W' hW')
            exact this s
          obtain ⟨T', hT', h1, h2⟩ := hmin
          obtain ⟨z', hz'⟩ := hall T' hT'
          refine ⟨z', hz'.1, ?_⟩
          simp only [Finset.set_biInter_insert]
          refine ⟨h1 hz'.2, ?_⟩
          simp only [mem_iInter]
          exact fun W hW => h2 W hW hz'.2
  obtain ⟨T, hT, hmissT⟩ := hmiss
  have haT : a ∈ T := mem_sInter.mp ha T hT
  have hbT : b ∈ T := mem_sInter.mp hb T hT
  have hTc : IsClosed T := (hc T hT).1
  -- The last point of `T` below `p` and the first point of `T` above `q`.
  have hL : IsCompact (T ∩ Iic p) := hTc.isCompact.inter_right isClosed_Iic
  have hR : IsCompact (T ∩ Ici q) := hTc.isCompact.inter_right isClosed_Ici
  obtain ⟨l, hl, hlmax⟩ := hL.exists_isGreatest ⟨a, haT, hp.1.le⟩
  obtain ⟨r, hr, hrmin⟩ := hR.exists_isLeast ⟨b, hbT, hq.2.le⟩
  have hal : a ≤ l := hlmax ⟨haT, hp.1.le⟩
  have hrb : r ≤ b := hrmin ⟨hbT, hq.2.le⟩
  have hlr : l < r := lt_of_le_of_lt hl.2 (lt_of_lt_of_le hpq hr.2)
  have hgapT : Ioo l r ∩ T = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hz1, hzT⟩
    rcases le_total z p with h | h
    · exact absurd (hlmax ⟨hzT, h⟩) (not_le.mpr hz1.1)
    · rcases le_total z q with h' | h'
      · have : z ∈ Icc p q ∩ T := ⟨⟨h, h'⟩, hzT⟩
        rw [hmissT] at this
        exact this
      · exact absurd (hrmin ⟨hzT, h'⟩) (not_le.mpr hz1.2)
  have heq := (hc T hT).2.2.2 l hl.1 r hr.1 hlr hgapT
  have hlU : γ l ∈ U := by
    rcases eq_or_lt_of_le hal with h | h
    · rw [← h]; exact haU
    · exact hUsub ⟨h, lt_of_le_of_lt hl.2 hpa'⟩
  have hrV : γ r ∈ V := by
    rcases eq_or_lt_of_le hrb with h | h
    · rw [h]; exact hbV
    · exact hVsub ⟨lt_of_lt_of_le hqb' hr.2, h⟩
  exact Set.disjoint_left.mp hUV hlU (heq ▸ hrV)

/-- There is a minimal admissible set. -/
theorem exists_minimal_admissible [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) :
    ∃ T, Minimal (IsAdmissible γ) T := by
  have hS : IsAdmissible γ (univ : Set unitInterval) :=
    ⟨isClosed_univ, mem_univ _, mem_univ _, fun a _ b _ hab h => by
      obtain ⟨z, hz⟩ := exists_between hab
      have : z ∈ Ioo a b ∩ univ := ⟨hz, mem_univ _⟩
      rw [h] at this
      exact absurd this (notMem_empty z)⟩
  obtain ⟨T, -, hT⟩ := zorn_superset_nonempty {T | IsAdmissible γ T}
    (fun c hc hchain hne => ⟨⋂₀ c, isAdmissible_sInter hγ hc hchain hne,
      fun T hT => sInter_subset_of_mem hT⟩) univ hS
  exact ⟨T, hT⟩

/-- A monotone continuous surjection of `[0, 1]` that is strictly increasing on a given dense-in-
itself order `Z`, and that closes every interval free of `Z`. This is where Cantor's isomorphism
theorem enters. -/
private theorem exists_collapse (Z : Set unitInterval) (hne : Z.Nonempty)
    (hdense : ∀ y ∈ Z, ∀ y' ∈ Z, y < y' → ∃ z ∈ Z, y < z ∧ z < y')
    (hmax : ∀ y ∈ Z, ∃ z ∈ Z, y < z) (hmin : ∀ y ∈ Z, ∃ z ∈ Z, z < y) :
    ∃ c : unitInterval → unitInterval, Monotone c ∧ Continuous c ∧ Dense (c '' Z) ∧ c 0 = 0 ∧ c 1 = 1 ∧
      (∀ y ∈ Z, ∀ y' ∈ Z, y < y' → c y < c y') ∧
      (∀ s t : unitInterval, s < t → Ioc s t ∩ Z = ∅ → c s = c t) := by
  obtain ⟨S, hScount, hSdense⟩ := TopologicalSpace.exists_countable_dense Z
  -- Between two points of `Z` lies a point of `S`.
  have hbetween : ∀ y y' : Z, y < y' → ∃ d ∈ S, y < d ∧ d < y' := by
    intro y y' hyy
    obtain ⟨z, hz, h1, h2⟩ := hdense y.1 y.2 y'.1 y'.2 hyy
    have hopen : IsOpen {w : Z | y < w ∧ w < y'} :=
      isOpen_Ioo.preimage continuous_subtype_val
    obtain ⟨d, hd1, hd2⟩ := hSdense.inter_open_nonempty _ hopen ⟨⟨z, hz⟩, h1, h2⟩
    exact ⟨d, hd2, hd1.1, hd1.2⟩
  let D := S
  have : Countable D := hScount.to_subtype
  have hDne : Nonempty D := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨z, hz, hyz⟩ := hmax y hy
    obtain ⟨d, hd, -⟩ := hbetween ⟨y, hy⟩ ⟨z, hz⟩ hyz
    exact ⟨⟨d, hd⟩⟩
  have : DenselyOrdered D := ⟨fun a b hab => by
    obtain ⟨d, hd, h1, h2⟩ := hbetween a.1 b.1 hab
    exact ⟨⟨d, hd⟩, h1, h2⟩⟩
  have : NoMaxOrder D := ⟨fun a => by
    obtain ⟨z, hz, h⟩ := hmax a.1.1 a.1.2
    obtain ⟨d, hd, h1, -⟩ := hbetween a.1 ⟨z, hz⟩ h
    exact ⟨⟨d, hd⟩, h1⟩⟩
  have : NoMinOrder D := ⟨fun a => by
    obtain ⟨z, hz, h⟩ := hmin a.1.1 a.1.2
    obtain ⟨d, hd, -, h2⟩ := hbetween ⟨z, hz⟩ a.1 h
    exact ⟨⟨d, hd⟩, h2⟩⟩
  let E := Ioo (0 : ℚ) 1
  have : Countable E := Subtype.countable
  have hEne : Nonempty E := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have : DenselyOrdered E := ⟨fun a b hab => by
    obtain ⟨q, h1, h2⟩ := exists_between (show (a : ℚ) < b from hab)
    exact ⟨⟨q, a.2.1.trans h1, h2.trans b.2.2⟩, h1, h2⟩⟩
  have : NoMaxOrder E := ⟨fun a => by
    obtain ⟨q, h1, h2⟩ := exists_between a.2.2
    exact ⟨⟨q, a.2.1.trans h1, h2⟩, h1⟩⟩
  have : NoMinOrder E := ⟨fun a => by
    obtain ⟨q, h1, h2⟩ := exists_between a.2.1
    exact ⟨⟨q, h1, h2.trans a.2.2⟩, h2⟩⟩
  obtain ⟨e⟩ : Nonempty (D ≃o E) := Order.iso_of_countable_dense D E
  -- The real value attached to a point of `D`.
  let v : D → ℝ := fun d => ((e d : ℚ) : ℝ)
  have hv0 : ∀ d, 0 ≤ v d := fun d => by
    have := (e d).2.1
    simp only [v]
    exact_mod_cast this.le
  have hv1 : ∀ d, v d ≤ 1 := fun d => by
    have := (e d).2.2
    simp only [v]
    exact_mod_cast this.le
  have hvmono : ∀ {a b : D}, a ≤ b → v a ≤ v b := fun {a b} h => by
    have : (e a : ℚ) ≤ e b := e.monotone h
    simp only [v]
    exact_mod_cast this
  have hvstrict : ∀ {a b : D}, a < b → v a < v b := fun {a b} h => by
    have : (e a : ℚ) < e b := e.strictMono h
    simp only [v]
    exact_mod_cast this
  let W : unitInterval → Set ℝ := fun t => insert 0 (v '' {d : D | ((d : Z) : unitInterval) ≤ t})
  have hWbdd : ∀ t, BddAbove (W t) := fun t => ⟨1, by
    rintro x (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact hv1 d⟩
  have hWne : ∀ t, (W t).Nonempty := fun t => ⟨0, mem_insert _ _⟩
  let r : unitInterval → ℝ := fun t => sSup (W t)
  have hr0 : ∀ t, 0 ≤ r t := fun t => le_csSup (hWbdd t) (mem_insert _ _)
  have hr1 : ∀ t, r t ≤ 1 := fun t => csSup_le (hWne t) (by
    rintro x (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact hv1 d)
  let c : unitInterval → unitInterval := fun t => ⟨r t, hr0 t, hr1 t⟩
  have hcmono : Monotone c := by
    intro s t hst
    refine csSup_le_csSup (hWbdd t) (hWne s) ?_
    rintro x (rfl | ⟨d, hd, rfl⟩)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨d, le_trans hd hst, rfl⟩
  have hcD : ∀ d : D, r ((d : Z) : unitInterval) = v d := by
    intro d
    refine le_antisymm (csSup_le (hWne _) ?_) (le_csSup (hWbdd _)
        (mem_insert_of_mem _ ⟨d, le_refl ((d : Z) : unitInterval), rfl⟩))
    rintro x (rfl | ⟨d', hd', rfl⟩)
    · exact hv0 d
    · exact hvmono hd'
  have hdenseimg : Dense (c '' Z) := by
    refine dense_of_exists_between fun a b hab => ?_
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt a.2.1 h1
    have hq1 : (q : ℝ) < 1 := lt_of_lt_of_le h2 b.2.2
    have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
    have hq1' : q < (1 : ℚ) := by exact_mod_cast hq1
    let d : D := e.symm ⟨q, hq0', hq1'⟩
    have hdv : v d = q := by simp [v, d]
    refine ⟨c ((d : Z) : unitInterval), ⟨_, (d : Z).2, rfl⟩, ?_, ?_⟩
    · change (a : ℝ) < r _
      rw [hcD, hdv]
      exact h1
    · change r _ < (b : ℝ)
      rw [hcD, hdv]
      exact h2
  have hcc : Continuous c := hcmono.continuous_of_denseRange
    (hdenseimg.mono (image_subset_range c Z))
  have hsurj : Function.Surjective c := by
    have hcl : IsClosed (range c) := (isCompact_range hcc).isClosed
    have : range c = univ :=
      (hdenseimg.mono (image_subset_range c Z)).closure_eq ▸ hcl.closure_eq.symm
    exact range_eq_univ.mp this
  refine ⟨c, hcmono, hcc, hdenseimg, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hsurj 0
    have h := hcmono (unitInterval.nonneg' (t := t))
    rw [ht] at h
    exact le_antisymm h unitInterval.nonneg'
  · obtain ⟨t, ht⟩ := hsurj 1
    have h := hcmono (unitInterval.le_one' (t := t))
    rw [ht] at h
    exact le_antisymm unitInterval.le_one' h
  · intro y hy y' hy' hyy
    obtain ⟨d₁, hd₁, h1, h2⟩ := hbetween ⟨y, hy⟩ ⟨y', hy'⟩ hyy
    obtain ⟨d₂, hd₂, h3, h4⟩ := hbetween d₁ ⟨y', hy'⟩ h2
    have h5 : c y ≤ c (d₁ : unitInterval) := hcmono (le_of_lt h1)
    have h6 : c (d₂ : unitInterval) ≤ c y' := hcmono (le_of_lt h4)
    have h7 : c (d₁ : unitInterval) < c (d₂ : unitInterval) := by
      change r _ < r _
      rw [hcD ⟨d₁, hd₁⟩, hcD ⟨d₂, hd₂⟩]
      exact hvstrict h3
    exact lt_of_le_of_lt h5 (lt_of_lt_of_le h7 h6)
  · intro s t hst hgap
    refine Subtype.ext ?_
    change sSup (W s) = sSup (W t)
    have : W s = W t := by
      refine congrArg (insert 0) (congrArg _ ?_)
      ext d
      constructor
      · exact fun h => le_trans h hst.le
      · intro h
        by_contra hd
        have hm : ((d : Z) : unitInterval) ∈ Ioc s t ∩ Z := ⟨⟨not_le.mp hd, h⟩, (d : Z).2⟩
        rw [hgap] at hm
        exact hm
    rw [this]

section Minimal

variable [T2Space X] {γ : unitInterval → X} {T : Set unitInterval}

omit [TopologicalSpace X] [T2Space X] in
/-- In a minimal admissible set, equal values of `γ` leave no point of the set between them. -/
private theorem Ioo_inter_eq_empty (hT : Minimal (IsAdmissible γ) T) {s t : unitInterval} (hs : s ∈ T)
    (ht : t ∈ T) (_hst : s < t) (heq : γ s = γ t) : Ioo s t ∩ T = ∅ := by
  have hadm : IsAdmissible γ (T \ Ioo s t) := by
    refine ⟨hT.1.1.sdiff isOpen_Ioo, ⟨hT.1.2.1, fun h =>
        absurd h.1 (unitInterval.nonneg' (t := s)).not_gt⟩,
      ⟨hT.1.2.2.1, fun h => absurd h.2 (unitInterval.le_one' (t := t)).not_gt⟩, ?_⟩
    rintro a ⟨haT, ha⟩ b ⟨hbT, hb⟩ hab hgap
    by_cases hempty : Ioo a b ∩ T = ∅
    · exact hT.1.2.2.2 a haT b hbT hab hempty
    obtain ⟨z, hz, hzT⟩ := nonempty_iff_ne_empty.mpr hempty
    have hzin : z ∈ Ioo s t := by
      by_contra hn
      have : z ∈ Ioo a b ∩ (T \ Ioo s t) := ⟨hz, hzT, hn⟩
      rw [hgap] at this
      exact this
    have has : a ≤ s := by
      by_contra hc
      exact ha ⟨not_le.mp hc, hz.1.trans hzin.2⟩
    have htb : t ≤ b := by
      by_contra hc
      exact hb ⟨hzin.1.trans hz.2, not_le.mp hc⟩
    have hab' : a = s := by
      by_contra hne
      have : s ∈ Ioo a b ∩ (T \ Ioo s t) :=
        ⟨⟨lt_of_le_of_ne has hne, hzin.1.trans hz.2⟩, hs, fun h => lt_irrefl _ h.1⟩
      rw [hgap] at this
      exact this
    have hbb : b = t := by
      by_contra hne
      have : t ∈ Ioo a b ∩ (T \ Ioo s t) :=
        ⟨⟨hz.1.trans hzin.2, lt_of_le_of_ne htb (Ne.symm hne)⟩, ht, fun h => lt_irrefl _ h.2⟩
      rw [hgap] at this
      exact this
    rw [hab', hbb]
    exact heq
  have hsub : T ⊆ T \ Ioo s t := hT.2 hadm sdiff_subset
  rw [eq_empty_iff_forall_notMem]
  rintro z ⟨hz, hzT⟩
  exact (hsub hzT).2 hz

/-- `t` is the right end of a gap of `T`. -/
private def IsRightEnd (T : Set unitInterval) (t : unitInterval) : Prop := ∃ a ∈ T, a < t ∧ Ioo a t ∩ T = ∅

/-- Between two points of `T` with different values lies a point of `T` that is no right end, with
a third value. -/
private theorem exists_between_of_ne (hγ : Continuous γ) (hT : Minimal (IsAdmissible γ) T)
    {s t : unitInterval} (hs : s ∈ T) (ht : t ∈ T) (hst : s < t) (hne : γ s ≠ γ t) :
    ∃ z ∈ T, s < z ∧ z < t ∧ ¬ IsRightEnd T z ∧ γ z ≠ γ s ∧ γ z ≠ γ t := by
  have hTc := hT.1.1
  have hA : IsCompact (T ∩ Icc s t ∩ γ ⁻¹' {γ s}) :=
    (hTc.inter isClosed_Icc).isCompact.inter_right (isClosed_singleton.preimage hγ)
  obtain ⟨a, ha, hamax⟩ := hA.exists_isGreatest ⟨s, ⟨hs, le_rfl, hst.le⟩, rfl⟩
  have hB : IsCompact (T ∩ Icc a t ∩ γ ⁻¹' {γ t}) :=
    (hTc.inter isClosed_Icc).isCompact.inter_right (isClosed_singleton.preimage hγ)
  obtain ⟨b, hb, hbmin⟩ := hB.exists_isLeast ⟨t, ⟨ht, ha.1.2.2, le_rfl⟩, rfl⟩
  have hγa : γ a = γ s := ha.2
  have hγb : γ b = γ t := hb.2
  have hab : a < b := lt_of_le_of_ne hb.1.2.1 fun h => hne (by rw [← hγa, h, hγb])
  have hgapne : Ioo a b ∩ T ≠ ∅ := fun h => hne
      (by rw [← hγa, ← hγb]; exact hT.1.2.2.2 a ha.1.1 b hb.1.1 hab h)
  obtain ⟨p, hp, hpT⟩ := nonempty_iff_ne_empty.mpr hgapne
  have hsa : s ≤ a := ha.1.2.1
  have hbt : b ≤ t := hb.1.2.2
  have hps : γ p ≠ γ s := fun h =>
    absurd (hamax ⟨⟨hpT, hsa.trans hp.1.le, hp.2.le.trans hbt⟩, h⟩) (not_le.mpr hp.1)
  have hpt : γ p ≠ γ t := fun h =>
    absurd (hbmin ⟨⟨hpT, hp.1.le, hp.2.le.trans hbt⟩, h⟩) (not_le.mpr hp.2)
  by_cases hre : IsRightEnd T p
  · obtain ⟨q, hqT, hqp, hgap⟩ := hre
    have hγq : γ q = γ p := hT.1.2.2.2 q hqT p hpT hqp hgap
    have haq : a ≤ q := by
      by_contra hc
      have : a ∈ Ioo q p ∩ T := ⟨⟨not_le.mp hc, hp.1⟩, ha.1.1⟩
      rw [hgap] at this
      exact this
    have haq' : a < q := lt_of_le_of_ne haq fun h => hps (by rw [← hγq, ← h, hγa])
    refine ⟨q, hqT, lt_of_le_of_lt hsa haq', hqp.trans (hp.2.trans_le hbt), ?_, hγq ▸ hps, hγq ▸
        hpt⟩
    rintro ⟨q', hq'T, hq'q, hgap'⟩
    have hγq' : γ q' = γ q := hT.1.2.2.2 q' hq'T q hqT hq'q hgap'
    have := Ioo_inter_eq_empty hT hq'T hpT (hq'q.trans hqp) (hγq'.trans hγq)
    have hm : q ∈ Ioo q' p ∩ T := ⟨⟨hq'q, hqp⟩, hqT⟩
    rw [this] at hm
    exact hm
  · exact ⟨p, hpT, lt_of_le_of_lt hsa hp.1, hp.2.trans_le hbt, hre, hps, hpt⟩

/-- The points of `T` that survive the collapse. -/
private def coreSet (T : Set unitInterval) (γ : unitInterval → X) : Set unitInterval :=
  {t | t ∈ T ∧ ¬ IsRightEnd T t ∧ γ t ≠ γ 0 ∧ γ t ≠ γ 1}

private theorem exists_core_between (hγ : Continuous γ) (hT : Minimal (IsAdmissible γ) T)
    (h01 : γ 0 ≠ γ 1) {s t : unitInterval} (hs : s ∈ T) (ht : t ∈ T) (hst : s < t) (hne : γ s ≠ γ t) :
    ∃ z ∈ coreSet T γ, s < z ∧ z < t ∧ γ z ≠ γ s := by
  have hTc := hT.1.1
  have h0T := hT.1.2.1
  have h1T := hT.1.2.2.1
  have hA : IsCompact (T ∩ γ ⁻¹' {γ 0}) := hTc.isCompact.inter_right
      (isClosed_singleton.preimage hγ)
  have hB : IsCompact (T ∩ γ ⁻¹' {γ 1}) := hTc.isCompact.inter_right
      (isClosed_singleton.preimage hγ)
  obtain ⟨a, ha, hamax⟩ := hA.exists_isGreatest ⟨0, h0T, rfl⟩
  obtain ⟨b, hb, hbmin⟩ := hB.exists_isLeast ⟨1, h1T, rfl⟩
  have hγa : γ a = γ 0 := ha.2
  have hγb : γ b = γ 1 := hb.2
  have h01lt : (0 : unitInterval) < 1 := zero_lt_one
  have hend0 : ∀ z ∈ T, z < a → z = 0 := by
    intro z hz hza
    by_contra h0
    have hzpos : 0 < z := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0)
    have := Ioo_inter_eq_empty hT h0T ha.1 (hzpos.trans hza) hγa.symm
    have hm : z ∈ Ioo 0 a ∩ T := ⟨⟨hzpos, hza⟩, hz⟩
    rw [this] at hm
    exact hm
  have hend1 : ∀ z ∈ T, b < z → z = 1 := by
    intro z hz hbz
    by_contra h1
    have hzlt : z < 1 := lt_of_le_of_ne unitInterval.le_one' h1
    have := Ioo_inter_eq_empty hT hb.1 h1T (hbz.trans hzlt) hγb
    have hm : z ∈ Ioo b 1 ∩ T := ⟨⟨hbz, hzlt⟩, hz⟩
    rw [this] at hm
    exact hm
  have hab : a < b := by
    rcases lt_trichotomy a b with h | h | h
    · exact h
    · exact absurd (by rw [← hγa, h, hγb]) h01
    · exact absurd (by rw [← hγb, hend0 b hb.1 h]) h01.symm
  have hsb : s < b := by
    by_contra hc
    rw [not_lt] at hc
    have ht1 : t = 1 := hend1 t ht (lt_of_le_of_lt hc hst)
    rcases eq_or_lt_of_le hc with h | h
    · exact hne (by rw [← h, hγb, ht1])
    · have hs1 := hend1 s hs h
      rw [hs1, ht1] at hst
      exact lt_irrefl _ hst
  have hat : a < t := by
    by_contra hc
    rw [not_lt] at hc
    have hs0 : s = 0 := hend0 s hs (lt_of_lt_of_le hst hc)
    rcases eq_or_lt_of_le hc with h | h
    · exact hne (by rw [h, hγa, hs0])
    · have ht0 := hend0 t ht h
      rw [ht0, hs0] at hst
      exact lt_irrefl _ hst
  set s₁ := max s a with hs₁
  set t₁ := min t b with ht₁
  have hs₁T : s₁ ∈ T := by
    rcases max_choice s a with h | h <;> rw [hs₁, h]
    · exact hs
    · exact ha.1
  have ht₁T : t₁ ∈ T := by
    rcases min_choice t b with h | h <;> rw [ht₁, h]
    · exact ht
    · exact hb.1
  have hst₁ : s₁ < t₁ := max_lt (lt_min hst hsb) (lt_min hat hab)
  have hne₁ : γ s₁ ≠ γ t₁ := by
    intro h
    rcases max_choice s a with h1 | h1 <;> rcases min_choice t b with h2 | h2 <;>
      rw [hs₁, ht₁, h1, h2] at h
    · exact hne h
    · exact absurd (hbmin ⟨hs, h.trans hγb⟩) (not_le.mpr hsb)
    · exact absurd (hamax ⟨ht, (h.symm.trans hγa)⟩) (not_le.mpr hat)
    · exact h01 (by rw [← hγa, h, hγb])
  obtain ⟨z, hzT, h1, h2, hre, h3, h4⟩ := exists_between_of_ne hγ hT hs₁T ht₁T hst₁ hne₁
  have hza : a < z := lt_of_le_of_lt (le_max_right _ _) h1
  have hzb : z < b := lt_of_lt_of_le h2 (min_le_right _ _)
  have hz0 : γ z ≠ γ 0 := fun h => absurd (hamax ⟨hzT, h⟩) (not_le.mpr hza)
  have hz1 : γ z ≠ γ 1 := fun h => absurd (hbmin ⟨hzT, h⟩) (not_le.mpr hzb)
  refine ⟨z, ⟨hzT, hre, hz0, hz1⟩, lt_of_le_of_lt (le_max_left _ _) h1,
    lt_of_lt_of_le h2 (min_le_left _ _), ?_⟩
  intro h
  rcases max_choice s a with h' | h'
  · rw [hs₁, h'] at h3
    exact h3 h
  · -- Here `s ≤ a`, and `γ z = γ s` puts `a` strictly between `s` and `z` unless `s = a`.
    rw [hs₁, h'] at h3
    have hsa : s ≤ a := max_eq_right_iff.mp h'
    rcases eq_or_lt_of_le hsa with he | hl
    · exact h3 (by rw [h, he])
    · have := Ioo_inter_eq_empty hT hs hzT (hl.trans hza) h.symm
      have hm : a ∈ Ioo s z ∩ T := ⟨⟨hl, hza⟩, ha.1⟩
      rw [this] at hm
      exact hm

end Minimal

/-- **Arcs in paths.** A path with different ends in a Hausdorff space contains an injective path
with the same ends. -/
theorem exists_arc_of_path [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) (h01 : γ 0 ≠ γ 1) :
    ∃ e : unitInterval → X, Continuous e ∧ Function.Injective e ∧ e 0 = γ 0 ∧ e 1 = γ 1 ∧
      range e ⊆ range γ := by
  classical
  obtain ⟨T, hT⟩ := exists_minimal_admissible hγ
  have h0T := hT.1.2.1
  have h1T := hT.1.2.2.1
  have h01lt : (0 : unitInterval) < 1 := zero_lt_one
  have hZsub : coreSet T γ ⊆ T := fun _ h => h.1
  have hcore := fun {s t : unitInterval} => @exists_core_between X _ _ γ T hγ hT h01 s t
  have hdist : ∀ y ∈ coreSet T γ, ∀ y' ∈ coreSet T γ, y < y' → γ y ≠ γ y' := by
    intro y hy y' hy' hyy heq
    exact hy'.2.1 ⟨y, hy.1, hyy, Ioo_inter_eq_empty hT hy.1 hy'.1 hyy heq⟩
  obtain ⟨c, hcm, hcc, hcd, hc0, hc1, hcs, hcgap⟩ := exists_collapse (coreSet T γ)
    (by
      obtain ⟨z, hz, -⟩ := hcore h0T h1T h01lt h01
      exact ⟨z, hz⟩)
    (fun y hy y' hy' hyy => by
      obtain ⟨z, hz, h1, h2, -⟩ := hcore hy.1 hy'.1 hyy (hdist y hy y' hy' hyy)
      exact ⟨z, hz, h1, h2⟩)
    (fun y hy => by
      have hy1 : y < 1 := lt_of_le_of_ne unitInterval.le_one' fun h => hy.2.2.2 (by rw [h])
      obtain ⟨z, hz, h1, -⟩ := hcore hy.1 h1T hy1 hy.2.2.2
      exact ⟨z, hz, h1⟩)
    (fun y hy => by
      have hy0 : 0 < y := lt_of_le_of_ne unitInterval.nonneg' fun h => hy.2.2.1 (by rw [← h])
      obtain ⟨z, hz, -, h2, -⟩ := hcore h0T hy.1 hy0 (Ne.symm hy.2.2.1)
      exact ⟨z, hz, h2⟩)
  have hTcl : IsClosed T := hT.1.1
  have hcT : c '' T = univ := by
    have h1 : IsClosed (c '' T) := (hTcl.isCompact.image hcc).isClosed
    have h2 : closure (c '' coreSet T γ) ⊆ c '' T :=
      h1.closure_subset_iff.mpr (image_mono hZsub)
    rw [hcd.closure_eq] at h2
    exact univ_subset_iff.mp h2
  -- Equal images under `c` force equal values of `γ`.
  have hlt : ∀ s ∈ T, ∀ t ∈ T, s < t → γ s ≠ γ t → c s < c t := by
    intro s hs t ht hst hne
    obtain ⟨z, hz, h1, h2, h3⟩ := hcore hs ht hst hne
    obtain ⟨z', hz', h4, h5, -⟩ := hcore hs hz.1 h1 (Ne.symm h3)
    exact lt_of_le_of_lt (hcm h4.le) (lt_of_lt_of_le (hcs z' hz' z hz h5) (hcm h2.le))
  have hfib : ∀ s ∈ T, ∀ t ∈ T, c s = c t → γ s = γ t := by
    intro s hs t ht h
    rcases lt_trichotomy s t with hst | rfl | hst
    · by_contra hne
      exact absurd h (hlt s hs t ht hst hne).ne
    · rfl
    · by_contra hne
      exact absurd h (hlt t ht s hs hst (Ne.symm hne)).ne'
  let cT : T → unitInterval := fun t => c t
  have hcTc : Continuous cT := hcc.comp continuous_subtype_val
  have hcTs : Function.Surjective cT := fun r => by
    have : r ∈ c '' T := hcT ▸ mem_univ r
    obtain ⟨t, ht, rfl⟩ := this
    exact ⟨⟨t, ht⟩, rfl⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTcl.isCompact
  have hq : IsQuotientMap cT := hcTc.isClosedMap.isQuotientMap hcTc hcTs
  let e : unitInterval → X := fun r => γ (Classical.choose (hcTs r)).1
  have hee : ∀ t : T, e (cT t) = γ t := fun t =>
    hfib _ (Classical.choose (hcTs (cT t))).2 _ t.2 (Classical.choose_spec (hcTs (cT t)))
  have hecont : Continuous e := by
    rw [hq.continuous_iff]
    have : e ∘ cT = fun t : T => γ t := funext hee
    rw [this]
    exact hγ.comp continuous_subtype_val
  refine ⟨e, hecont, ?_, ?_, ?_, ?_⟩
  · intro r r' h
    obtain ⟨s, rfl⟩ := hcTs r
    obtain ⟨t, rfl⟩ := hcTs r'
    rw [hee, hee] at h
    have key : ∀ s t : unitInterval, s ∈ T → t ∈ T → s < t → γ s = γ t → c s = c t := by
      intro s t hs ht hst heq
      refine hcgap s t hst ?_
      have hgap := Ioo_inter_eq_empty hT hs ht hst heq
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hz1, hz2⟩
      rcases eq_or_lt_of_le hz1.2 with he | hl
      · exact (he ▸ hz2).2.1 ⟨s, hs, hst, hgap⟩
      · have : z ∈ Ioo s t ∩ T := ⟨⟨hz1.1, hl⟩, hz2.1⟩
        rw [hgap] at this
        exact this
    rcases lt_trichotomy s.1 t.1 with hst | hst | hst
    · exact key _ _ s.2 t.2 hst h
    · exact congrArg cT (Subtype.ext hst)
    · exact (key _ _ t.2 s.2 hst h.symm).symm
  · have := hee ⟨0, h0T⟩
    simpa [cT, hc0] using this
  · have := hee ⟨1, h1T⟩
    simpa [cT, hc1] using this
  · rintro _ ⟨r, rfl⟩
    exact ⟨_, rfl⟩

end PaperLib.GraphMinor.Surface

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/Crossing.lean#L34
namespace PaperLib.GraphMinor.Surface

open Set Topology Metric Complex

universe u

/-- Two logarithms on closed sets with a preconnected intersection differ by a constant there, so
they paste to a logarithm on the union. -/
theorem HasLogOn.union_of_isPreconnected {T : Type u} [TopologicalSpace T] {A B : Set T}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : IsPreconnected (A ∩ B)) {f : T → ℂ}
    (h₁ : HasLogOn A f) (h₂ : HasLogOn B f) : HasLogOn (A ∪ B) f := by
  obtain ⟨gA, cA, eA⟩ := h₁
  obtain ⟨gB, cB, eB⟩ := h₂
  by_cases hne : (A ∩ B).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let c := gA x₀ - gB x₀
    have hexp : ∀ x ∈ A ∩ B, exp (gA x - gB x) = 1 := fun x hx => by
      rw [exp_sub, ← eA x hx.1, ← eB x hx.2]
      have : exp (gB x) ≠ 0 := exp_ne_zero _
      rw [← eB x hx.2] at this
      exact div_self this
    have hc : exp c = 1 := hexp x₀ hx₀
    refine hasLogOn_union (gA := gA) (gB := fun x => gB x + c) hA hB cA
      (cB.add continuousOn_const) eA (fun x hx => ?_) fun x hx => ?_
    · simp only [exp_add, hc, mul_one]
      exact eB x hx
    · have := eq_of_exp_eq_one (g := fun x => gA x - gB x) hAB
        ((cA.mono inter_subset_left).sub (cB.mono inter_subset_right)) hexp hx hx₀
      simp only [c]
      linear_combination this
  · exact hasLogOn_union hA hB cA cB eA eB fun x hx => absurd ⟨x, hx⟩ hne

/-- **Janiszewski's theorem.** If the compact sets `K₁, K₂` have a preconnected intersection and
neither of them separates `a` from `b`, then their union does not separate `a` from `b`. -/
theorem janiszewski {K₁ K₂ : Set ℂ} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hK : IsPreconnected (K₁ ∩ K₂)) {a b : ℂ} (ha : a ∉ K₁ ∪ K₂) (hb : b ∉ K₁ ∪ K₂)
    (hab₁ : b ∈ connectedComponentIn K₁ᶜ a) (hab₂ : b ∈ connectedComponentIn K₂ᶜ a) :
    b ∈ connectedComponentIn (K₁ ∪ K₂)ᶜ a := by
  have l₁ := hasLogOn_div_of_same_component h₁.isClosed (fun h => ha (Or.inl h)) hab₁
  have l₂ := hasLogOn_div_of_same_component h₂.isClosed (fun h => ha (Or.inr h)) hab₂
  have l := (l₁.union_of_isPreconnected h₁.isClosed h₂.isClosed hK (h₂ := l₂)).inv
  have heq := component_eq_of_hasLogOn (h₁.union h₂) ha hb (l.congr fun z _ => by rw [inv_div])
  rw [heq]
  exact mem_connectedComponentIn hb
end PaperLib.GraphMinor.Surface

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanDomain.lean#L32
namespace PaperLib.GraphMinor.Surface

open Set Topology Metric Complex

/-- The points of an `O`-arc at parameter `θ` from the point at parameter `t`. -/
noncomputable def arcPoint {F : Set ℂ} (φ : Circle ≃ₜ F) (t : Circle) (θ : ℝ) : ℂ :=
  (φ (t * Circle.exp θ)).1

theorem continuous_arcPoint {F : Set ℂ} (φ : Circle ≃ₜ F) :
    Continuous fun p : Circle × ℝ => arcPoint φ p.1 p.2 := by
  unfold arcPoint
  have : Continuous fun p : Circle × ℝ => p.1 * Circle.exp p.2 := by
    exact continuous_fst.mul (Circle.exp.continuous.comp continuous_snd)
  exact continuous_subtype_val.comp (φ.continuous.comp this)

/-- Every point of the circle is `t * exp θ` with `θ` in `[-η, 2π - η)`. -/
theorem exists_angle_near (t s : Circle) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ Real.pi) :
    ∃ θ : ℝ, -η ≤ θ ∧ θ ≤ 2 * Real.pi - η ∧ s = t * Circle.exp θ := by
  set a := (t⁻¹ * s) with ha
  have hrep : t⁻¹ * s = Circle.exp (Complex.arg (a : ℂ)) := (Circle.exp_arg a).symm
  have hs : s = t * Circle.exp (Complex.arg (a : ℂ)) := by
    rw [← hrep]
    group
  by_cases h : -η ≤ Complex.arg (a : ℂ)
  · refine ⟨Complex.arg (a : ℂ), h, ?_, hs⟩
    linarith [Complex.arg_le_pi (a : ℂ)]
  · rw [not_le] at h
    refine ⟨Complex.arg (a : ℂ) + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg (a : ℂ)],
      by linarith, ?_⟩
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    exact hs

/-- Near parameters give near points of the arc, uniformly. Far parameters give far points. -/
theorem exists_arc_constants {F : Set ℂ} (φ : Circle ≃ₜ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ρ : ℝ, 0 < η ∧ η < Real.pi ∧ 0 < ρ ∧
      (∀ t θ, |θ| ≤ η → dist (arcPoint φ t θ) (arcPoint φ t 0) < ε) ∧
      (∀ t θ, θ ∈ Icc η (2 * Real.pi - η) → ρ ≤ dist (arcPoint φ t θ) (arcPoint φ t 0)) := by
  have hunif : UniformContinuous fun s : Circle => (φ s).1 :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp φ.continuous)
  obtain ⟨η₀, hη₀, hη⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  set η := min (η₀ / 2) 1 with hηdef
  have hηpos : 0 < η := lt_min (by positivity) one_pos
  have hηpi : η < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi])
  have hηle : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hcomp : IsCompact ((univ : Set Circle) ×ˢ Icc η (2 * Real.pi - η)) :=
    isCompact_univ.prod isCompact_Icc
  have hne : ((univ : Set Circle) ×ˢ Icc η (2 * Real.pi - η)).Nonempty :=
    ⟨(1, η), mem_univ _, by constructor <;> linarith [Real.two_le_pi]⟩
  let G : Circle × ℝ → ℝ := fun p => dist (arcPoint φ p.1 p.2) (arcPoint φ p.1 0)
  have hG : Continuous G := by
    have h1 := continuous_arcPoint φ
    have h2 : Continuous fun p : Circle × ℝ => arcPoint φ p.1 0 :=
      h1.comp (continuous_fst.prodMk continuous_const)
    exact h1.dist h2
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne hG.continuousOn
  have hpos : 0 < G p := by
    rw [dist_pos]
    intro heq
    have hinj := φ.injective (Subtype.ext heq)
    have h1 : Circle.exp p.2 = 1 := by
      have : p.1 * Circle.exp p.2 = p.1 * Circle.exp 0 := hinj
      simpa using this
    have hθ := hp.2
    have h2 : Circle.exp p.2 = Circle.exp 0 := by simpa using h1
    rw [Circle.exp_eq_exp] at h2
    obtain ⟨m, hm⟩ := h2
    have hle : ((m : ℝ)) * (2 * Real.pi) = p.2 := by linarith
    have hm0 : (0 : ℝ) < m := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hθ.1, Real.pi_pos]
    have hm1 : (m : ℝ) < 1 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hθ.2, Real.pi_pos]
    have h3 : 0 < m := by exact_mod_cast hm0
    have h4 : m < 1 := by exact_mod_cast hm1
    omega
  refine ⟨η, G p, hηpos, hηpi, hpos, fun t θ hθ => ?_, fun t θ hθ => ?_⟩
  · refine hη ?_
    have : dist (t * Circle.exp θ) (t * Circle.exp 0) ≤ |θ| := by
      rw [Circle.exp_zero, mul_one]
      change dist ((t * Circle.exp θ : Circle) : ℂ) (t : ℂ) ≤ |θ|
      have h1 : ((t * Circle.exp θ : Circle) : ℂ) - (t : ℂ) = t * (exp (I * θ) - 1) := by
        rw [Circle.coe_mul, Circle.coe_exp]
        ring_nf
      rw [dist_eq_norm, h1, norm_mul, Circle.norm_coe, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    exact lt_of_le_of_lt this (lt_of_le_of_lt hθ hηle)
  · exact isMinOn_iff.mp hmin (t, θ) ⟨mem_univ t, hθ⟩

/-- **Uniform local connectivity.** Nearby points in one component of the complement of an `O`-arc
are joined in the complement by a small connected set. -/
theorem exists_small_connector {F : Set ℂ} (φ : Circle ≃ₜ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℂ, x ∉ F → y ∉ F → y ∈ connectedComponentIn Fᶜ x → dist x y < δ →
      ∃ C : Set ℂ, IsPathConnected C ∧ C ⊆ Fᶜ ∧ x ∈ C ∧ y ∈ C ∧ C ⊆ ball x ε := by
  obtain ⟨η, ρ, hη, hηπ, hρ, hnear, hfar⟩ := exists_arc_constants φ (half_pos hε)
  refine ⟨min ρ (ε / 2), lt_min hρ (half_pos hε), fun x y hx hy hxy hdist => ?_⟩
  have hδρ : dist x y < ρ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hδε : dist x y < ε / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
  by_cases hseg : Disjoint (segment ℝ x y) F
  · refine ⟨segment ℝ x y, (convex_segment x y).isPathConnected ⟨x, left_mem_segment ℝ x y⟩, ?_,
      left_mem_segment ℝ x y, right_mem_segment ℝ x y, ?_⟩
    · exact fun z hz hzF => Set.disjoint_left.mp hseg hz hzF
    · refine (convex_ball x ε).segment_subset (mem_ball_self hε) ?_
      rw [mem_ball']
      linarith
  obtain ⟨u, huseg, huF⟩ := not_disjoint_iff.mp hseg
  have hFc : IsCompact F := isCompact_of_oArc φ
  let t : Circle := φ.symm ⟨u, huF⟩
  have hut : arcPoint φ t 0 = u := by
    simp [arcPoint, t]
  have hthetac : Continuous fun θ : ℝ => arcPoint φ t θ :=
    (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  set A := (fun θ : ℝ => arcPoint φ t θ) '' Icc (-η) η with hA
  set A' := (fun θ : ℝ => arcPoint φ t θ) '' Icc η (2 * Real.pi - η) with hA'
  have hAc : IsCompact A := isCompact_Icc.image hthetac
  have hA'c : IsCompact A' := isCompact_Icc.image hthetac
  have hcover : F = A ∪ A' := by
    ext z
    constructor
    · intro hz
      obtain ⟨θ, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨z, hz⟩) η hη.le hηπ.le
      have hzθ : arcPoint φ t θ = z := by
        simp [arcPoint, ← h3]
      by_cases hθ : θ ≤ η
      · exact Or.inl ⟨θ, ⟨h1, hθ⟩, hzθ⟩
      · exact Or.inr ⟨θ, ⟨(not_le.mp hθ).le, h2⟩, hzθ⟩
    · rintro (⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩) <;> exact (φ _).2
  have hAball : A ⊆ ball u (ε / 2) := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [mem_ball, ← hut]
    exact hnear t θ (abs_le.mpr hθ)
  have hA'far : ∀ z ∈ A', ρ ≤ dist z u := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [← hut]
    exact hfar t θ hθ
  have hxu : dist x u ≤ dist x y := by
    have h := (convex_closedBall x (dist x y)).segment_subset
      (mem_closedBall_self dist_nonneg) (mem_closedBall'.mpr le_rfl) huseg
    exact mem_closedBall'.mp h
  have hyu : dist y u ≤ dist x y := by
    have h := (convex_closedBall y (dist x y)).segment_subset
      (mem_closedBall.mpr le_rfl) (mem_closedBall_self dist_nonneg) huseg
    exact mem_closedBall'.mp h
  have hsegball : segment ℝ x y ⊆ ball u (dist x y + (min ρ (ε / 2) - dist x y) / 2) := by
    have hgap : 0 < min ρ (ε / 2) - dist x y := by linarith
    refine (convex_ball _ _).segment_subset ?_ ?_ <;> rw [mem_ball] <;> linarith
  have hsegmin : ∀ w ∈ segment ℝ x y, dist w u < min ρ (ε / 2) := by
    intro w hw
    have := mem_ball.mp (hsegball hw)
    linarith
  set E := sphere u (ε / 2) with hE
  have hEc : IsCompact E := isCompact_sphere u _
  set K := A' ∪ E with hK
  have hKc : IsCompact K := hA'c.union hEc
  have hsegK : segment ℝ x y ⊆ Kᶜ := by
    rintro w hw (h | h)
    · linarith [hA'far w h, hsegmin w hw, min_le_left ρ (ε / 2)]
    · have h' : dist w u = ε / 2 := h
      linarith [hsegmin w hw, min_le_right ρ (ε / 2)]
  have hxseg := left_mem_segment ℝ x y
  have hyseg := right_mem_segment ℝ x y
  have hyK : y ∈ connectedComponentIn Kᶜ x :=
    (convex_segment x y).isPreconnected.subset_connectedComponentIn hxseg hsegK hyseg
  obtain ⟨l₂, hl₂c, hl₂⟩ := hasLogOn_div_of_same_component hKc.isClosed (hsegK hxseg) hyK
  obtain ⟨l₁, hl₁c, hl₁⟩ := hasLogOn_div_of_same_component hFc.isClosed hx hxy
  have hA'F : A' ⊆ F := by rw [hcover]; exact subset_union_right
  have hAF : A ⊆ F := by rw [hcover]; exact subset_union_left
  have hA'pre : IsPreconnected A' := isPreconnected_Icc.image _ hthetac.continuousOn
  have hexp : ∀ z ∈ A', exp (l₂ z - l₁ z) = 1 := by
    intro z hz
    have h1 := hl₁ z (hA'F hz)
    have h2 := hl₂ z (Or.inl hz)
    rw [exp_sub, ← h1, ← h2]
    refine div_self ?_
    rw [h1]
    exact exp_ne_zero _
  have hdiff : ContinuousOn (fun z => l₂ z - l₁ z) A' :=
    (hl₂c.mono subset_union_left).sub (hl₁c.mono hA'F)
  have hp : arcPoint φ t η ∈ A' := ⟨η, ⟨le_rfl, by linarith⟩, rfl⟩
  set k := l₂ (arcPoint φ t η) - l₁ (arcPoint φ t η) with hk
  have hkexp : exp k = 1 := hexp _ hp
  have hlogU : HasLogOn (A ∪ K) fun z => (z - y) / (z - x) := by
    refine hasLogOn_union (gA := fun z => l₁ z + k) (gB := l₂) hAc.isClosed hKc.isClosed
      ((hl₁c.mono hAF).add continuousOn_const) hl₂c (fun z hz => ?_) hl₂ ?_
    · rw [exp_add, hkexp, mul_one]
      exact hl₁ z (hAF hz)
    · rintro z ⟨hzA, hzK⟩
      have hzA' : z ∈ A' := by
        rcases hzK with h | h
        · exact h
        · have h' : dist z u = ε / 2 := h
          exact absurd (mem_ball.mp (hAball hzA)) (by linarith)
      have := eq_of_exp_eq_one hA'pre hdiff hexp hzA' hp
      linear_combination -this
  have hUc : IsCompact (A ∪ K) := hAc.union hKc
  have hset : A ∪ K = F ∪ E := by rw [hK, ← union_assoc, ← hcover]
  rw [hset] at hlogU hUc
  have hxU : x ∉ F ∪ E := fun h => h.elim hx fun h' => hsegK hxseg (Or.inr h')
  have hyU : y ∉ F ∪ E := fun h => h.elim hy fun h' => hsegK hyseg (Or.inr h')
  have hcomp := component_eq_of_hasLogOn hUc hxU hyU
    (hlogU.inv.congr fun z _ => by rw [inv_div])
  have hyin : y ∈ connectedComponentIn (F ∪ E)ᶜ x := hcomp ▸ mem_connectedComponentIn hyU
  have hxin : x ∈ connectedComponentIn (F ∪ E)ᶜ x := mem_connectedComponentIn hxU
  refine ⟨connectedComponentIn (F ∪ E)ᶜ x,
    (isOpen_component hUc.isClosed x).isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hxU), ?_, hxin, hyin, ?_⟩
  · exact fun z hz hzF => connectedComponentIn_subset _ _ hz (Or.inl hzF)
  · intro z hz
    have hball : z ∈ ball u (ε / 2) := by
      by_contra hout
      obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := ball u (ε / 2))
        (isPreconnected_connectedComponentIn (F := (F ∪ E)ᶜ) (x := x))
        ⟨x, hxin, by rw [mem_ball]; linarith⟩ ⟨z, hz, hout⟩
      exact connectedComponentIn_subset _ _ hw1 (Or.inr (frontier_ball_subset_sphere hw2))
    rw [mem_ball] at hball ⊢
    have := dist_triangle z u x
    rw [dist_comm u x] at this
    linarith


/-- A sequence of paths, each starting where the last one ends, that tends to a point `L` joins to
a single path ending at `L`. -/
theorem exists_path_of_tendsto {p : ℕ → unitInterval → ℂ} (hp : ∀ n, Continuous (p n))
    (hlink : ∀ n, p n 1 = p (n + 1) 0) {L : ℂ} {r : ℕ → ℝ}
        (hr : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hclose : ∀ n t, dist (p n t) L ≤ r n) :
    ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = p 0 0 ∧ γ 1 = L ∧ ∀ t, t ≠ 1 → ∃ n s, γ t = p n s := by
  classical
  let p' : ℕ → ℝ → ℂ := fun n s => p n (projIcc 0 1 zero_le_one s)
  have hp'c : ∀ n, Continuous (p' n) := fun n => (hp n).comp continuous_projIcc
  have hp'0 : ∀ n, p' n 0 = p n 0 := fun n => by
    simp only [p', projIcc_left]
    rfl
  have hp'1 : ∀ n, p' n 1 = p n 1 := fun n => by
    simp only [p', projIcc_right]
    rfl
  let Γ : ℝ → ℂ := fun s => p' ⌊s⌋₊ (s - ⌊s⌋₊)
  have hstep : ∀ n : ℕ, ContinuousOn Γ (Icc (n : ℝ) (n + 1)) := by
    intro n
    have hc : ContinuousOn (fun s : ℝ => p' n (s - n)) (Icc (n : ℝ) (n + 1)) :=
      ((hp'c n).comp (continuous_id.sub continuous_const)).continuousOn
    refine hc.congr fun s hs => ?_
    rcases eq_or_lt_of_le hs.2 with h | h
    · have hfl : ⌊s⌋₊ = n + 1 := by
        rw [h]
        exact_mod_cast Nat.floor_natCast (R := ℝ) (n + 1)
      simp only [Γ, hfl]
      rw [h]
      push_cast
      rw [show (n : ℝ) + 1 - (n + 1) = 0 by ring, show (n : ℝ) + 1 - n = 1 by ring, hp'0, hp'1,
        hlink]
    · have hfl : ⌊s⌋₊ = n := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hs.1)).mpr ⟨hs.1, h⟩
      simp only [Γ, hfl]
  have hIic : ∀ N : ℕ, ContinuousOn Γ (Iic (N : ℝ)) := by
    intro N
    induction N with
    | zero =>
      have hc : ContinuousOn Γ (Iic (0 : ℝ)) :=
        (continuousOn_const (c := p 0 0)).congr fun s hs => by
          have hs' : s ≤ 0 := hs
          simp only [Γ, Nat.floor_of_nonpos hs', Nat.cast_zero, sub_zero, p']
          rw [projIcc_of_le_left _ hs']
          rfl
      simpa using hc
    | succ N ih =>
      have heq : Iic ((N + 1 : ℕ) : ℝ) = Iic (N : ℝ) ∪ Icc (N : ℝ) (N + 1) := by
        push_cast
        exact (Iic_union_Icc_eq_Iic (by linarith)).symm
      rw [heq]
      exact ih.union_of_isClosed (hstep N) isClosed_Iic isClosed_Icc
  have hΓ : Continuous Γ := by
    rw [continuous_iff_continuousAt]
    intro s
    obtain ⟨N, hN⟩ := exists_nat_gt s
    exact (hIic N).continuousAt (Iic_mem_nhds hN)
  have hΓclose : ∀ s, dist (Γ s) L ≤ r ⌊s⌋₊ := fun s => hclose _ _
  let γ : unitInterval → ℂ := fun t => if (t : ℝ) < 1 then Γ ((t : ℝ) / (1 - t)) else L
  have hγlt : ∀ t : unitInterval, (t : ℝ) < 1 → γ t = Γ ((t : ℝ) / (1 - t)) := fun t ht => by
    simp only [γ, ht, ite_true]
  have hγ1 : γ 1 = L := by
    simp [γ]
  refine ⟨γ, ?_, ?_, hγ1, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : (t : ℝ) < 1
    · have hev : ∀ᶠ u : unitInterval in 𝓝 t, γ u = Γ ((u : ℝ) / (1 - u)) := by
        have : IsOpen {u : unitInterval | (u : ℝ) < 1} := isOpen_lt continuous_subtype_val continuous_const
        filter_upwards [this.mem_nhds ht] with u hu using hγlt u hu
      refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hev)
      have h1 : ContinuousAt (fun u : unitInterval => (u : ℝ) / (1 - u)) t :=
        continuous_subtype_val.continuousAt.div (continuous_const.sub
            continuous_subtype_val).continuousAt
          (by linarith)
      exact hΓ.continuousAt.comp h1
    · have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      subst ht1
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hr).2 ε hε)
      have hNpos : (0 : ℝ) < N + 1 := by positivity
      refine ⟨1 / (N + 1), by positivity, fun u hu => ?_⟩
      rw [hγ1]
      by_cases hu1 : (u : ℝ) < 1
      · rw [hγlt u hu1]
        have hd : 1 - (u : ℝ) < 1 / (N + 1) := by
          have h2 : dist (u : ℝ) 1 < 1 / (N + 1) := hu
          rw [Real.dist_eq, abs_lt] at h2
          linarith [h2.1]
        have hpos : 0 < 1 - (u : ℝ) := by linarith
        have hs : (N : ℝ) ≤ (u : ℝ) / (1 - u) := by
          rw [le_div_iff₀ hpos]
          rw [lt_div_iff₀ hNpos] at hd
          nlinarith
        have hfl : N ≤ ⌊(u : ℝ) / (1 - u)⌋₊ := Nat.le_floor hs
        exact lt_of_le_of_lt (hΓclose _) (hN _ hfl)
      · have hu' : u = 1 := Subtype.ext (le_antisymm u.2.2 (not_lt.mp hu1))
        rw [hu', hγ1, dist_self]
        exact hε
  · rw [hγlt 0 (by simp)]
    simp only [Γ, Icc.coe_zero, zero_div, Nat.floor_zero, Nat.cast_zero, sub_zero, hp'0]
  · intro t ht
    have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
    exact ⟨_, _, hγlt t ht1⟩

/-- Each point of an `O`-arc is a limit of points of each component of the complement. -/
theorem subset_closure_component {F : Set ℂ} (φ : Circle ≃ₜ F) {x : ℂ} (hx : x ∉ F) :
    F ⊆ closure (connectedComponentIn Fᶜ x) := by
  obtain ⟨A, B, ⟨-, hcomp, hAf, hBf⟩, -, -⟩ := jordan_complex φ
  rw [← compl_eq_univ_sdiff] at hcomp
  have hx' : connectedComponentIn Fᶜ x ∈ componentsIn Fᶜ := mem_image_of_mem _ hx
  rw [hcomp] at hx'
  rcases hx' with h | h
  · rw [h]
    exact hAf.symm.subset.trans frontier_subset_closure
  · rw [mem_singleton_iff.mp h]
    exact hBf.symm.subset.trans frontier_subset_closure

/-- **Accessibility.** Every point of an `O`-arc is the end of a path that otherwise stays in a
given component of the complement. -/
theorem exists_path_to_boundary {F : Set ℂ} (φ : Circle ≃ₜ F) {x p : ℂ} (hx : x ∉ F) (hp : p ∈ F) :
    ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = x ∧ γ 1 = p ∧
      ∀ t, t ≠ 1 → γ t ∈ connectedComponentIn Fᶜ x := by
  classical
  set U := connectedComponentIn Fᶜ x with hU
  have hFc := (isCompact_of_oArc φ).isClosed
  have hε : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  choose δ hδ hconn using fun n => exists_small_connector φ (hε n)
  let η : ℕ → ℝ := fun n => min (δ n / 2) ((1 / 2) ^ n)
  have hη : ∀ n, 0 < η n := fun n => lt_min (half_pos (hδ n)) (hε n)
  let e : ℕ → ℝ := fun n => Nat.casesOn n (η 0) fun k => min (η k) (η (k + 1))
  have he : ∀ n, 0 < e n := by
    intro n
    cases n with
    | zero => exact hη 0
    | succ k => exact lt_min (hη k) (hη (k + 1))
  have heη : ∀ n, e n ≤ η n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have heη' : ∀ n, e (n + 1) ≤ η n := fun n => min_le_left _ _
  have hclosure := subset_closure_component φ hx hp
  choose y hyU hyd using fun n => Metric.mem_closure_iff.mp hclosure (e n) (he n)
  have hUeq : ∀ n, connectedComponentIn Fᶜ (y n) = U := fun n =>
      (connectedComponentIn_eq (hyU n)).symm
  have hyF : ∀ n, y n ∉ F := fun n => connectedComponentIn_subset _ _ (hyU n)
  have hdist : ∀ n, dist (y n) (y (n + 1)) < δ n := by
    intro n
    have h1 := hyd n
    have h2 := hyd (n + 1)
    have h3 := dist_triangle_right (y n) (y (n + 1)) p
    have h4 : η n ≤ δ n / 2 := min_le_left _ _
    rw [dist_comm p] at h1 h2
    linarith [heη n, heη' n]
  have hstep : ∀ n, ∃ q : Path (y n) (y (n + 1)), (∀ t, q t ∈ U) ∧ ∀ t, dist (q t) p ≤
      2 * (1 / 2) ^ n := by
    intro n
    obtain ⟨C, hC, hCF, h1, h2, h3⟩ := hconn n (y n) (y (n + 1)) (hyF n) (hyF (n + 1))
      (by rw [hUeq]; exact hyU (n + 1)) (hdist n)
    obtain ⟨q, hq⟩ := hC.joinedIn _ h1 _ h2
    refine ⟨q, fun t => ?_, fun t => ?_⟩
    · rw [← hUeq n]
      exact hC.isConnected.isPreconnected.subset_connectedComponentIn h1 hCF (hq t)
    · have h4 : dist (q t) (y n) < (1 / 2) ^ n := h3 (hq t)
      have h5 := hyd n
      have h6 : η n ≤ (1 / 2) ^ n := min_le_right _ _
      have h7 := dist_triangle (q t) (y n) p
      rw [dist_comm p] at h5
      linarith [heη n]
  choose q hqU hqd using hstep
  have hxy : y 0 ∈ U := hyU 0
  have hUopen : IsOpen U := isOpen_component hFc x
  have hUpath : IsPathConnected U :=
    hUopen.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hx)
  obtain ⟨q₀, hq₀⟩ := hUpath.joinedIn x (mem_connectedComponentIn hx) _ hxy
  obtain ⟨B, hB⟩ := (isCompact_range q₀.continuous).isBounded.subset_closedBall p
  let P : ℕ → unitInterval → ℂ := fun n => Nat.casesOn n q₀ fun k => q k
  let r : ℕ → ℝ := fun n => Nat.casesOn n B fun k => 2 * (1 / 2) ^ k
  have hr : Filter.Tendsto r Filter.atTop (𝓝 0) := by
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 : ℝ)
    rw [mul_zero] at h
    exact h
  have hPc : ∀ n, Continuous (P n) := by
    intro n
    cases n with
    | zero => exact q₀.continuous
    | succ k => exact (q k).continuous
  have hlink : ∀ n, P n 1 = P (n + 1) 0 := by
    intro n
    cases n with
    | zero => exact q₀.target.trans (q 0).source.symm
    | succ k => exact (q k).target.trans (q (k + 1)).source.symm
  have hclose : ∀ n t, dist (P n t) p ≤ r n := by
    intro n t
    cases n with
    | zero => exact mem_closedBall.mp (hB ⟨t, rfl⟩)
    | succ k => exact hqd k t
  obtain ⟨γ, hγc, hγ0, hγ1, hγU⟩ := exists_path_of_tendsto hPc hlink hr hclose
  refine ⟨γ, hγc, hγ0.trans q₀.source, hγ1, fun t ht => ?_⟩
  obtain ⟨n, s, hs⟩ := hγU t ht
  rw [hs]
  cases n with
  | zero => exact hq₀ s
  | succ k => exact hqU k s

/-- **Cross-cuts.** Two different points of an `O`-arc are joined by an arc whose other points lie
in a given component of the complement. -/
theorem exists_crossCut {F : Set ℂ} (φ : Circle ≃ₜ F) {x p q : ℂ} (hx : x ∉ F) (hp : p ∈ F)
    (hq : q ∈ F) (hpq : p ≠ q) :
    ∃ e : unitInterval → ℂ, Continuous e ∧ Function.Injective e ∧ e 0 = p ∧ e 1 = q ∧
      ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ connectedComponentIn Fᶜ x := by
  obtain ⟨γ₁, hc₁, h1₀, h1₁, h1U⟩ := exists_path_to_boundary φ hx hp
  obtain ⟨γ₂, hc₂, h2₀, h2₁, h2U⟩ := exists_path_to_boundary φ hx hq
  let P₁ : Path x p := ⟨⟨γ₁, hc₁⟩, h1₀, h1₁⟩
  let P₂ : Path x q := ⟨⟨γ₂, hc₂⟩, h2₀, h2₁⟩
  let P : Path p q := P₁.symm.trans P₂
  obtain ⟨e, hec, hei, he0, he1, her⟩ := exists_arc_of_path P.continuous
    (by rw [P.source, P.target]; exact hpq)
  rw [P.source] at he0
  rw [P.target] at he1
  refine ⟨e, hec, hei, he0, he1, fun t ht0 ht1 => ?_⟩
  have htmem : e t ∈ range P := her ⟨t, rfl⟩
  have hrange : range P = range P₁.symm ∪ range P₂ := Path.trans_range _ _
  have hne0 : e t ≠ p := fun h => ht0 (hei (h.trans he0.symm))
  have hne1 : e t ≠ q := fun h => ht1 (hei (h.trans he1.symm))
  rw [hrange] at htmem
  rcases htmem with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hs' : γ₁ (unitInterval.symm s) = e t := hs
    by_cases h : unitInterval.symm s = 1
    · rw [h, h1₁] at hs'
      exact absurd hs'.symm hne0
    · rw [← hs']
      exact h1U _ h
  · have hs' : γ₂ s = e t := hs
    by_cases h : s = 1
    · rw [h, h2₁] at hs'
      exact absurd hs'.symm hne1
    · rw [← hs']
      exact h2U _ h

end PaperLib.GraphMinor.Surface

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/CrossCut.lean#L23
namespace PaperLib.GraphMinor.Surface

open Set Topology Metric

/-- The bounded part of the complement of `F`. -/
def inner (F : Set ℂ) : Set ℂ := {z | z ∉ F ∧ Bornology.IsBounded (connectedComponentIn Fᶜ z)}

/-- The unbounded part of the complement of `F`. -/
def outer (F : Set ℂ) : Set ℂ := {z | z ∉ F ∧ ¬ Bornology.IsBounded (connectedComponentIn Fᶜ z)}

/-- The facts of the Jordan curve theorem in terms of `inner` and `outer`, gathered for use in this
file. `isJordanParts` proves them for every `O`-arc. -/
structure IsJordanParts (F : Set ℂ) : Prop where
  isOpen_inner : IsOpen (inner F)
  isOpen_outer : IsOpen (outer F)
  isConnected_inner : IsConnected (inner F)
  isConnected_outer : IsConnected (outer F)
  isBounded_inner : Bornology.IsBounded (inner F)
  not_isBounded_outer : ¬ Bornology.IsBounded (outer F)
  disjoint : Disjoint (inner F) (outer F)
  union_eq : inner F ∪ outer F = Fᶜ
  frontier_inner : frontier (inner F) = F
  frontier_outer : frontier (outer F) = F
  isCompact : IsCompact F

/-- The Jordan curve theorem in terms of `inner` and `outer`. -/
theorem isJordanParts {F : Set ℂ} (φ : Circle ≃ₜ F) : IsJordanParts F := by
  obtain ⟨A, B, ⟨hne, hcomp, hAf, hBf⟩, hAb, hBb⟩ := jordan_complex φ
  rw [← compl_eq_univ_sdiff] at hcomp
  have hFc := isCompact_of_oArc φ
  have hAmem : A ∈ componentsIn Fᶜ := by rw [hcomp]; simp
  have hBmem : B ∈ componentsIn Fᶜ := by rw [hcomp]; simp
  obtain ⟨a, ha, rfl⟩ := hAmem
  obtain ⟨b, hb, rfl⟩ := hBmem
  have hsplit : ∀ z, z ∉ F → connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ a ∨
      connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ b := by
    intro z hz
    have : connectedComponentIn Fᶜ z ∈ componentsIn Fᶜ := mem_image_of_mem _ hz
    rw [hcomp] at this
    exact this
  have hinner : inner F = connectedComponentIn Fᶜ a := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      rcases hsplit z hz with h | h
      · exact h ▸ mem_connectedComponentIn hz
      · exact absurd (h ▸ hzb) hBb
    · intro hz
      have hzF : z ∉ F := connectedComponentIn_subset _ _ hz
      exact ⟨hzF, by rw [← connectedComponentIn_eq hz]; exact hAb⟩
  have houter : outer F = connectedComponentIn Fᶜ b := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      rcases hsplit z hz with h | h
      · exact absurd (h ▸ hAb) hzb
      · exact h ▸ mem_connectedComponentIn hz
    · intro hz
      have hzF : z ∉ F := connectedComponentIn_subset _ _ hz
      exact ⟨hzF, by rw [← connectedComponentIn_eq hz]; exact hBb⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFc⟩
  · rw [hinner]; exact isOpen_component hFc.isClosed a
  · rw [houter]; exact isOpen_component hFc.isClosed b
  · rw [hinner]; exact isConnected_connectedComponentIn_iff.mpr ha
  · rw [houter]; exact isConnected_connectedComponentIn_iff.mpr hb
  · rw [hinner]; exact hAb
  · rw [houter]; exact hBb
  · exact Set.disjoint_left.mpr fun z h1 h2 => h2.2 h1.2
  · ext z
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      by_cases hb' : Bornology.IsBounded (connectedComponentIn Fᶜ z)
      · exact Or.inl ⟨hz, hb'⟩
      · exact Or.inr ⟨hz, hb'⟩
  · rw [hinner]; exact hAf
  · rw [houter]; exact hBf

namespace IsJordanParts

variable {F : Set ℂ}

theorem inner_subset_compl (_h : IsJordanParts F) : inner F ⊆ Fᶜ := fun _ hz => hz.1

theorem outer_subset_compl (_h : IsJordanParts F) : outer F ⊆ Fᶜ := fun _ hz => hz.1

theorem closure_inner (h : IsJordanParts F) : closure (inner F) = inner F ∪ F := by
  rw [closure_eq_self_union_frontier, h.frontier_inner]

theorem closure_outer (h : IsJordanParts F) : closure (outer F) = outer F ∪ F := by
  rw [closure_eq_self_union_frontier, h.frontier_outer]

theorem isCompact_closure_inner (h : IsJordanParts F) : IsCompact (inner F ∪ F) :=
  h.closure_inner ▸ h.isBounded_inner.isCompact_closure

/-- A preconnected set that misses `F` and meets `outer F` lies in `outer F`. -/
theorem subset_outer (h : IsJordanParts F) {C : Set ℂ} (hC : IsPreconnected C) (hF : Disjoint C F)
    (hne : (C ∩ outer F).Nonempty) : C ⊆ outer F := by
  have hsub : C ⊆ inner F ∪ outer F := by
    rw [h.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hF hz hzF
  have := hC.subset_right_of_subset_union h.isOpen_inner h.isOpen_outer h.disjoint hsub hne
  exact this

/-- A preconnected set that misses `F` and meets `inner F` lies in `inner F`. -/
theorem subset_inner (h : IsJordanParts F) {C : Set ℂ} (hC : IsPreconnected C) (hF : Disjoint C F)
    (hne : (C ∩ inner F).Nonempty) : C ⊆ inner F := by
  have hsub : C ⊆ inner F ∪ outer F := by
    rw [h.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hF hz hzF
  exact hC.subset_left_of_subset_union h.isOpen_inner h.isOpen_outer h.disjoint hsub hne

/-- A point of `F'` that is no point of `F`, and a limit of `outer F`, lies in `outer F`. -/
theorem mem_outer_of_mem_closure (h : IsJordanParts F) {z : ℂ} (hz : z ∈ closure (outer F))
    (hzF : z ∉ F) : z ∈ outer F := by
  rw [h.closure_outer] at hz
  exact hz.resolve_right hzF

end IsJordanParts

/-- The data of a theta curve: three arcs with common ends `p, q`, the arc `c` inside `F`. -/
structure IsTheta (F F₁ F₂ A₁ A₂ c : Set ℂ) (p q : ℂ) : Prop where
  parts : IsJordanParts F
  parts₁ : IsJordanParts F₁
  parts₂ : IsJordanParts F₂
  eq : F = A₁ ∪ A₂
  eq₁ : F₁ = A₁ ∪ c
  eq₂ : F₂ = A₂ ∪ c
  meet : A₁ ∩ A₂ ⊆ {p, q}
  ends : p ∈ c ∧ q ∈ c
  inside : c \ {p, q} ⊆ inner F
  ends₁ : p ∈ F ∧ q ∈ F
  conn : IsPreconnected c
  ne₁ : (A₁ \ {p, q}).Nonempty
  ne₂ : (A₂ \ {p, q}).Nonempty

namespace IsTheta

variable {F F₁ F₂ A₁ A₂ c : Set ℂ} {p q : ℂ}

/-- The theta curve with the two sides exchanged. -/
theorem symm (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : IsTheta F F₂ F₁ A₂ A₁ c p q where
  parts := h.parts
  parts₁ := h.parts₂
  parts₂ := h.parts₁
  eq := by rw [h.eq, union_comm]
  eq₁ := h.eq₂
  eq₂ := h.eq₁
  meet := by rw [inter_comm]; exact h.meet
  ends := h.ends
  inside := h.inside
  ends₁ := h.ends₁
  conn := h.conn
  ne₁ := h.ne₂
  ne₂ := h.ne₁

theorem c_disjoint_outer (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint c (outer F) := by
  refine Set.disjoint_left.mpr fun z hz hzo => ?_
  by_cases hpq : z ∈ ({p, q} : Set ℂ)
  · rcases hpq with rfl | hpq
    · exact hzo.1 h.ends₁.1
    · rw [mem_singleton_iff.mp hpq] at hzo
      exact hzo.1 h.ends₁.2
  · exact Set.disjoint_left.mp h.parts.disjoint (h.inside ⟨hz, hpq⟩) hzo

theorem outer_subset₁ (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : outer F ⊆ outer F₁ := by
  have hdisj : Disjoint (outer F) F₁ := by
    rw [h.eq₁, Set.disjoint_union_right]
    refine ⟨Set.disjoint_left.mpr fun z hz hzA => hz.1 ?_, h.c_disjoint_outer.symm⟩
    rw [h.eq]
    exact Or.inl hzA
  have hsub : outer F ⊆ inner F₁ ∪ outer F₁ := by
    rw [h.parts₁.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hdisj hz hzF
  by_contra hcon
  have hin : outer F ⊆ inner F₁ := by
    refine h.parts.isConnected_outer.isPreconnected.subset_left_of_subset_union
      h.parts₁.isOpen_inner h.parts₁.isOpen_outer h.parts₁.disjoint hsub ?_
    obtain ⟨z, hz, hzn⟩ := not_subset.mp hcon
    exact ⟨z, hz, (hsub hz).resolve_right hzn⟩
  exact h.parts.not_isBounded_outer (h.parts₁.isBounded_inner.subset hin)

/-- The open arc on the other side lies outside `F₁`. -/
theorem open_arc_subset_outer (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : A₂ \ {p, q} ⊆ outer F₁ := by
  rintro z ⟨hzA, hz⟩
  have hzF : z ∈ F := by rw [h.eq]; exact Or.inr hzA
  have hcl : z ∈ closure (outer F) := h.parts.frontier_outer.symm ▸ hzF |> frontier_subset_closure
  refine h.parts₁.mem_outer_of_mem_closure (closure_mono h.outer_subset₁ hcl) ?_
  rw [h.eq₁]
  rintro (h1 | h1)
  · exact hz (h.meet ⟨h1, hzA⟩)
  · exact (Set.disjoint_left.mp h.parts.disjoint (h.inside ⟨h1, hz⟩)) (by
      exact absurd hzF ((h.inside ⟨h1, hz⟩).1))

theorem inner_disjoint_F (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint (inner F₁) F := by
  refine Set.disjoint_left.mpr fun z hz hzF => ?_
  rw [h.eq] at hzF
  have hzF₁ : z ∉ F₁ := hz.1
  rcases hzF with hzA | hzA
  · exact hzF₁ (h.eq₁ ▸ Or.inl hzA)
  · by_cases hpq : z ∈ ({p, q} : Set ℂ)
    · rcases hpq with rfl | hpq
      · exact hzF₁ (h.eq₁ ▸ Or.inr h.ends.1)
      · rw [mem_singleton_iff.mp hpq] at hzF₁
        exact hzF₁ (h.eq₁ ▸ Or.inr h.ends.2)
    · exact Set.disjoint_left.mp h.parts₁.disjoint hz (h.open_arc_subset_outer ⟨hzA, hpq⟩)

/-- Each part lies in `inner F`. -/
theorem inner_subset₁ (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : inner F₁ ⊆ inner F := by
  intro z hz
  have hzF : z ∉ F := fun hzF => Set.disjoint_left.mp h.inner_disjoint_F hz hzF
  have hzU : z ∈ inner F ∪ outer F := by rw [h.parts.union_eq]; exact hzF
  refine hzU.resolve_right fun hzo => ?_
  exact Set.disjoint_left.mp h.parts₁.disjoint hz (h.outer_subset₁ hzo)

/-- The two parts are disjoint. -/
theorem disjoint_inner (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint (inner F₁) (inner F₂) := by
  have hsub : inner F₁ ⊆ outer F₂ := by
    obtain ⟨a, ha⟩ := h.ne₁
    have haA : a ∈ A₁ := ha.1
    have hao : a ∈ outer F₂ := h.symm.open_arc_subset_outer ha
    have hfr : a ∈ frontier (inner F₁) := by
      rw [h.parts₁.frontier_inner, h.eq₁]
      exact Or.inl haA
    have hcl : a ∈ closure (inner F₁) := frontier_subset_closure hfr
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hcl _ h.parts₂.isOpen_outer hao
    refine h.parts₂.subset_outer h.parts₁.isConnected_inner.isPreconnected ?_ ⟨z, hz2, hz1⟩
    refine Set.disjoint_left.mpr fun w hw hwF => ?_
    rw [h.eq₂] at hwF
    rcases hwF with hwA | hwc
    · exact Set.disjoint_left.mp h.inner_disjoint_F hw (h.eq ▸ Or.inr hwA)
    · exact hw.1 (h.eq₁ ▸ Or.inr hwc)
  exact Set.disjoint_left.mpr fun z h1 h2 =>
    Set.disjoint_left.mp h.parts₂.disjoint h2 (hsub h1)

theorem inter_eq (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : F₁ ∩ F₂ = c := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    rw [h.eq₁] at h1
    rw [h.eq₂] at h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rcases h.meet ⟨h1, h2⟩ with rfl | h3
        · exact h.ends.1
        · rw [mem_singleton_iff.mp h3]
          exact h.ends.2
      · exact h2
    · exact h1
  · intro hz
    exact ⟨h.eq₁ ▸ Or.inr hz, h.eq₂ ▸ Or.inr hz⟩

/-- **Theta curve lemma.** `inner F` minus the cross-cut is the union of the two parts. -/
theorem inner_sdiff (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : inner F \ c = inner F₁ ∪ inner F₂ := by
  ext z
  constructor
  · rintro ⟨hz, hzc⟩
    have hzF : z ∉ F := hz.1
    have hz1 : z ∉ F₁ := by
      rw [h.eq₁]
      rintro (h1 | h1)
      · exact hzF (h.eq ▸ Or.inl h1)
      · exact hzc h1
    have hz2 : z ∉ F₂ := by
      rw [h.eq₂]
      rintro (h1 | h1)
      · exact hzF (h.eq ▸ Or.inr h1)
      · exact hzc h1
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have hzo1 : z ∈ outer F₁ :=
      (show z ∈ inner F₁ ∪ outer F₁ by rw [h.parts₁.union_eq]; exact hz1).resolve_left hcon.1
    have hzo2 : z ∈ outer F₂ :=
      (show z ∈ inner F₂ ∪ outer F₂ by rw [h.parts₂.union_eq]; exact hz2).resolve_left hcon.2
    obtain ⟨w, hw⟩ := h.parts.isConnected_outer.nonempty
    have hw1 := h.outer_subset₁ hw
    have hw2 := h.symm.outer_subset₁ hw
    have hcomp : ∀ {G : Set ℂ}, IsJordanParts G → z ∈ outer G → w ∈ outer G →
        w ∈ connectedComponentIn Gᶜ z := fun hG hz' hw' =>
      hG.isConnected_outer.isPreconnected.subset_connectedComponentIn hz' hG.outer_subset_compl hw'
    have hK : IsPreconnected (F₁ ∩ F₂) := by rw [h.inter_eq]; exact h.conn
    have hunion : F ⊆ F₁ ∪ F₂ := by
      rw [h.eq, h.eq₁, h.eq₂]
      exact union_subset_union subset_union_left subset_union_left
    have hmain := janiszewski h.parts₁.isCompact h.parts₂.isCompact hK
      (fun hh => hh.elim hz1 hz2) (fun hh => hh.elim hw1.1 hw2.1)
      (hcomp h.parts₁ hzo1 hw1) (hcomp h.parts₂ hzo2 hw2)
    have hC : IsPreconnected (connectedComponentIn (F₁ ∪ F₂)ᶜ z) :=
      isPreconnected_connectedComponentIn
    have hdisj : Disjoint (connectedComponentIn (F₁ ∪ F₂)ᶜ z) F :=
      Set.disjoint_left.mpr fun y hy hyF => connectedComponentIn_subset _ _ hy (hunion hyF)
    have hout := h.parts.subset_outer hC hdisj ⟨w, hmain, hw⟩
    exact Set.disjoint_left.mp h.parts.disjoint hz
      (hout (mem_connectedComponentIn fun hh => hh.elim hz1 hz2))
  · rintro (hz | hz)
    · exact ⟨h.inner_subset₁ hz, fun hc => hz.1 (h.eq₁ ▸ Or.inr hc)⟩
    · exact ⟨h.symm.inner_subset₁ hz, fun hc => hz.1 (h.eq₂ ▸ Or.inr hc)⟩

end IsTheta


/-- `e` is an injective path. -/
def IsArcMap {X : Type*} [TopologicalSpace X] (e : unitInterval → X) : Prop :=
  Continuous e ∧ Function.Injective e

/-- The range of an injective path `a` and the range of an injective path `b` with the same ends,
meeting only in the ends, form an `O`-arc. The upper half of the circle goes to `a` and the lower
half to `b`, with the parameter read off the real part. -/
theorem oArc_of_two_arcs {X : Type*} [TopologicalSpace X] [T2Space X] {a b : unitInterval → X}
    (ha : IsArcMap a) (hb : IsArcMap b) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h01 : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    Nonempty (Circle ≃ₜ (range a ∪ range b : Set X)) := by
  classical
  have hbd : ∀ w : Circle, |(w : ℂ).re| ≤ 1 := fun w => by
    have := Complex.abs_re_le_norm (w : ℂ)
    rwa [Circle.norm_coe] at this
  let τ : Circle → unitInterval := fun w => ⟨(1 - (w : ℂ).re) / 2, by
    have := abs_le.mp (hbd w)
    constructor <;> linarith [this.1, this.2]⟩
  have hτ : Continuous τ := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun w : Circle => (w : ℂ) := continuous_subtype_val
    exact ((continuous_const.sub (Complex.continuous_re.comp this)).div_const 2)
  let g : Circle → X := fun w => if 0 ≤ (w : ℂ).im then a (τ w) else b (τ w)
  have him : Continuous fun w : Circle => (w : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hsq : ∀ w : Circle, (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := fun w => by
    have h := Complex.sq_norm (w : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linarith
  have hτ0 : ∀ w : Circle, (w : ℂ).im = 0 → τ w = 0 ∨ τ w = 1 := by
    intro w hw
    have h := hsq w
    rw [hw] at h
    have hfac : ((w : ℂ).re - 1) * ((w : ℂ).re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h1
    · left
      refine Subtype.ext ?_
      change (1 - (w : ℂ).re) / 2 = 0
      rw [sub_eq_zero.mp h1]
      norm_num
    · right
      refine Subtype.ext ?_
      change (1 - (w : ℂ).re) / 2 = 1
      rw [eq_neg_of_add_eq_zero_left h1]
      norm_num
  have hg : Continuous g := by
    refine Continuous.if_le (ha.1.comp hτ) (hb.1.comp hτ) continuous_const him ?_
    intro w hw
    rcases hτ0 w hw.symm with h | h
    · simp only [h, h0]
    · simp only [h, h1]
  have hre : ∀ {w w' : Circle}, τ w = τ w' → (w : ℂ).re = (w' : ℂ).re := fun {w w'} h => by
    have : (1 - (w : ℂ).re) / 2 = (1 - (w' : ℂ).re) / 2 := congrArg Subtype.val h
    linarith
  have hsame : ∀ {w w' : Circle}, τ w = τ w' → 0 ≤ (w : ℂ).im → 0 ≤ (w' : ℂ).im → w = w' := by
    intro w w' h h1 h2
    have h3 := hre h
    have h4 := hsq w
    have h5 := hsq w'
    rw [h3] at h4
    have h6 : (w : ℂ).im = (w' : ℂ).im := by nlinarith [mul_self_nonneg ((w : ℂ).im - (w' : ℂ).im)]
    exact Circle.ext (Complex.ext h3 h6)
  have hsameneg : ∀ {w w' : Circle}, τ w = τ w' → (w : ℂ).im < 0 → (w' : ℂ).im < 0 → w = w' := by
    intro w w' h h1 h2
    have h3 := hre h
    have h4 := hsq w
    have h5 := hsq w'
    rw [h3] at h4
    have h6 : (w : ℂ).im = (w' : ℂ).im := by nlinarith [mul_self_nonneg ((w : ℂ).im - (w' : ℂ).im)]
    exact Circle.ext (Complex.ext h3 h6)
  -- The two points with parameter `0` and `1` lie on the real axis.
  have him0 : ∀ {w : Circle}, τ w = 0 ∨ τ w = 1 → (w : ℂ).im = 0 := by
    intro w h
    have h4 := hsq w
    have hre1 : (w : ℂ).re = 1 ∨ (w : ℂ).re = -1 := by
      rcases h with h | h
      · left
        have : (1 - (w : ℂ).re) / 2 = 0 := congrArg Subtype.val h
        linarith
      · right
        have : (1 - (w : ℂ).re) / 2 = 1 := congrArg Subtype.val h
        linarith
    rcases hre1 with h1 | h1 <;> rw [h1] at h4 <;> nlinarith [mul_self_nonneg (w : ℂ).im]
  have hmixed : ∀ {w w' : Circle}, 0 ≤ (w : ℂ).im → (w' : ℂ).im < 0 → a (τ w) = b (τ w') → False :=
      by
    intro w w' h1 h2 h
    rcases h01 _ _ h with ⟨_, h3⟩ | ⟨_, h3⟩
    · exact absurd (him0 (Or.inl h3)) h2.ne
    · exact absurd (him0 (Or.inr h3)) h2.ne
  have hgi : Function.Injective g := by
    intro w w' h
    simp only [g] at h
    by_cases h1 : 0 ≤ (w : ℂ).im <;> by_cases h2 : 0 ≤ (w' : ℂ).im
    · simp only [h1, h2, ite_true] at h
      exact hsame (ha.2 h) h1 h2
    · simp only [h1, h2, ite_true, ite_false] at h
      exact (hmixed h1 (not_le.mp h2) h).elim
    · simp only [h1, h2, ite_true, ite_false] at h
      exact (hmixed h2 (not_le.mp h1) h.symm).elim
    · simp only [h1, h2, ite_false] at h
      exact hsameneg (hb.2 h) (not_le.mp h1) (not_le.mp h2)
  have hrange : range g = range a ∪ range b := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      by_cases h1 : 0 ≤ (w : ℂ).im
      · left
        simp only [g, h1, ite_true]
        exact ⟨_, rfl⟩
      · right
        simp only [g, h1, ite_false]
        exact ⟨_, rfl⟩
    · have hpt : ∀ t : unitInterval, ∃ w : Circle, τ w = t ∧ 0 ≤ (w : ℂ).im ∧
          ∃ w' : Circle, τ w' = t ∧ (w' : ℂ).im ≤ 0 := by
        intro t
        have ht0 := t.2.1
        have ht1 := t.2.2
        set x : ℝ := 1 - 2 * t with hx
        have hx2 : 0 ≤ 1 - x * x := by rw [hx]; nlinarith
        set y := Real.sqrt (1 - x * x) with hy
        have hy2 : y * y = 1 - x * x := Real.mul_self_sqrt hx2
        have hnorm : ∀ s : ℝ, s * s = y * y → ‖(⟨x, s⟩ : ℂ)‖ = 1 := by
          intro s hs
          have h := Complex.sq_norm (⟨x, s⟩ : ℂ)
          rw [Complex.normSq_mk, hs, hy2] at h
          have h3 : ‖(⟨x, s⟩ : ℂ)‖ ^ 2 = 1 ^ 2 := by rw [h]; ring
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h3
        have hτt : ∀ (s : ℝ) (hs : ‖(⟨x, s⟩ : ℂ)‖ = 1),
            τ ⟨⟨x, s⟩, mem_sphere_zero_iff_norm.mpr hs⟩ = t := by
          intro s hs
          refine Subtype.ext ?_
          change (1 - x) / 2 = t
          rw [hx]
          ring
        refine ⟨⟨⟨x, y⟩, mem_sphere_zero_iff_norm.mpr (hnorm y rfl)⟩, hτt y (hnorm y rfl),
          Real.sqrt_nonneg _, ⟨⟨x, -y⟩, mem_sphere_zero_iff_norm.mpr (hnorm (-y) (by ring))⟩,
          hτt (-y) (hnorm (-y) (by ring)), ?_⟩
        change -y ≤ 0
        linarith [Real.sqrt_nonneg (1 - x * x)]
      rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · obtain ⟨w, hw, h1, -⟩ := hpt t
        exact ⟨w, by simp only [g, h1, ite_true, hw]⟩
      · obtain ⟨-, -, -, w, hw, hle⟩ := hpt t
        rcases eq_or_lt_of_le hle with h2 | h2
        · refine ⟨w, ?_⟩
          simp only [g, h2, le_refl, ite_true, hw]
          rcases hτ0 w h2 with h3 | h3
          · rw [← hw, h3, h0]
          · rw [← hw, h3, h1]
        · exact ⟨w, by simp only [g, not_le.mpr h2, ite_false, hw]⟩
  have hemb := (hg.isClosedEmbedding hgi).isEmbedding
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩

/-- Two different points of an `O`-arc cut it into two arcs that meet only in the ends. -/
theorem exists_two_arcs {F : Set ℂ} (φ : Circle ≃ₜ F) {p q : ℂ} (hp : p ∈ F) (hq : q ∈ F)
    (hpq : p ≠ q) : ∃ a b : unitInterval → ℂ, IsArcMap a ∧ IsArcMap b ∧ a 0 = p ∧ a 1 = q ∧ b 0 = p ∧ b 1 = q ∧
      range a ∪ range b = F ∧ (∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) := by
  have hpi := Real.pi_pos
  let t : Circle := φ.symm ⟨p, hp⟩
  let P : ℝ → ℂ := fun r => arcPoint φ t r
  have hPc : Continuous P := (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  have hP0 : P 0 = p := by simp [P, arcPoint, t]
  have hP2 : P (2 * Real.pi) = p := by simp [P, arcPoint, t, Circle.exp_two_pi]
  have hexp : ∀ z (hz : z ∈ F), ∃ r, 0 ≤ r ∧ r ≤ 2 * Real.pi ∧ P r = z := by
    intro z hz
    obtain ⟨r, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨z, hz⟩) 0 le_rfl hpi.le
    refine ⟨r, by simpa using h1, by simpa using h2, ?_⟩
    simp [P, arcPoint, ← h3]
  have hPinj : ∀ r r', 0 ≤ r → r ≤ 2 * Real.pi → 0 ≤ r' → r' ≤ 2 * Real.pi → P r = P r' →
      r = r' ∨ (r = 0 ∧ r' = 2 * Real.pi) ∨ (r = 2 * Real.pi ∧ r' = 0) := by
    intro r r' h1 h2 h3 h4 h
    have h5 : t * Circle.exp r = t * Circle.exp r' := φ.injective (Subtype.ext h)
    have h6 := mul_left_cancel h5
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h6
    have hle : (m : ℝ) * (2 * Real.pi) = r - r' := by linarith
    have hm1 : (m : ℝ) ≤ 1 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hm2 : (-1 : ℝ) ≤ m := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hm3 : m ≤ 1 := by exact_mod_cast hm1
    have hm4 : -1 ≤ m := by exact_mod_cast hm2
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · right; left
      push_cast at hle
      constructor <;> nlinarith
    · left
      push_cast at hle
      linarith
    · right; right
      push_cast at hle
      constructor <;> nlinarith
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := hexp q hq
  have hθpos : 0 < θ := lt_of_le_of_ne hθ0 fun h => hpq (by rw [← hP0, h, hθ])
  have hθlt : θ < 2 * Real.pi := lt_of_le_of_ne hθ1 fun h => hpq (by rw [← hP2, ← h, hθ])
  have hgap : 0 < 2 * Real.pi - θ := by linarith
  let a : unitInterval → ℂ := fun s => P (θ * s)
  let b : unitInterval → ℂ := fun s => P (2 * Real.pi - (2 * Real.pi - θ) * s)
  have hs0 : ∀ s : unitInterval, 0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 := fun s => ⟨s.2.1, s.2.2⟩
  have hab : ∀ s : unitInterval, 0 ≤ θ * s ∧ θ * s ≤ θ := fun s =>
    ⟨mul_nonneg hθ0 (hs0 s).1, by nlinarith [(hs0 s).2]⟩
  have hbb : ∀ s : unitInterval, θ ≤ 2 * Real.pi - (2 * Real.pi - θ) * s ∧
      2 * Real.pi - (2 * Real.pi - θ) * s ≤ 2 * Real.pi := fun s => by
    constructor <;> nlinarith [(hs0 s).1, (hs0 s).2]
  have hac : IsArcMap a := by
    refine ⟨hPc.comp (continuous_const.mul continuous_subtype_val), fun s s' h => ?_⟩
    rcases hPinj _ _ (hab s).1 (by linarith [(hab s).2])
        (hab s').1 (by linarith [(hab s').2]) h with
      h1 | ⟨-, h1⟩ | ⟨h1, -⟩
    · exact Subtype.ext (mul_left_cancel₀ hθpos.ne' h1)
    · linarith [(hab s').2]
    · linarith [(hab s).2]
  have hbc : IsArcMap b := by
    refine ⟨hPc.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val)),
      fun s s' h => ?_⟩
    rcases hPinj _ _ (by linarith [(hbb s).1]) (hbb s).2 (by linarith [(hbb s').1])
        (hbb s').2 h with
      h1 | ⟨h1, -⟩ | ⟨-, h1⟩
    · refine Subtype.ext (mul_left_cancel₀ hgap.ne' ?_)
      linarith
    · linarith [(hbb s).1]
    · linarith [(hbb s').1]
  refine ⟨a, b, hac, hbc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [a, Icc.coe_zero, mul_zero, hP0]
  · simp only [a, Icc.coe_one, mul_one, hθ]
  · simp only [b, Icc.coe_zero, mul_zero, sub_zero, hP2]
  · simp only [b, Icc.coe_one, mul_one, sub_sub_cancel, hθ]
  · ext z
    constructor
    · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> exact (φ _).2
    · intro hz
      obtain ⟨r, h1, h2, rfl⟩ := hexp z hz
      by_cases hr : r ≤ θ
      · left
        refine ⟨⟨r / θ, div_nonneg h1 hθ0, (div_le_one hθpos).mpr hr⟩, ?_⟩
        simp only [a]
        rw [mul_div_cancel₀ _ hθpos.ne']
      · right
        rw [not_le] at hr
        refine ⟨⟨(2 * Real.pi - r) / (2 * Real.pi - θ), div_nonneg (by linarith) hgap.le,
          (div_le_one hgap).mpr (by linarith)⟩, ?_⟩
        simp only [b]
        rw [mul_div_cancel₀ _ hgap.ne']
        congr 1
        ring
  · intro s s' h
    rcases hPinj _ _ (hab s).1 (by linarith [(hab s).2]) (by linarith [(hbb s').1])
        (hbb s').2 h with
      h1 | ⟨h1, h2⟩ | ⟨h1, -⟩
    · right
      have h2 := (hab s).2
      have h3 := (hbb s').1
      have h4 : θ * s = θ := by linarith
      have h5 : (2 * Real.pi - θ) * s' = 2 * Real.pi - θ := by linarith
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · exact mul_left_cancel₀ hθpos.ne' (h4.trans (mul_one θ).symm)
      · exact mul_left_cancel₀ hgap.ne' (h5.trans (mul_one _).symm)
    · left
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · exact mul_left_cancel₀ hθpos.ne' (h1.trans (mul_zero θ).symm)
      · refine mul_left_cancel₀ hgap.ne' ?_
        change (2 * Real.pi - θ) * (s' : ℝ) = (2 * Real.pi - θ) * 0
        linarith
    · linarith [(hab s).2]

end PaperLib.GraphMinor.Surface

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/CutTree.lean#L21
namespace PaperLib.GraphMinor.Surface

open Set Topology Metric


/-- The closed domain of `F`. -/
def closedInner (F : Set ℂ) : Set ℂ := inner F ∪ F

/-- `e` is a cross-cut of `F` with ends the ends of the two arcs `a` and `b` of `F`. -/
structure IsCut (F : Set ℂ) (a b e : unitInterval → ℂ) : Prop where
  arc_a : IsArcMap a
  arc_b : IsArcMap b
  arc_e : IsArcMap e
  a_zero : a 0 = e 0
  a_one : a 1 = e 1
  b_zero : b 0 = e 0
  b_one : b 1 = e 1
  ne : e 0 ≠ e 1
  union : range a ∪ range b = F
  meet : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)
  inside : ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ inner F

/-- The `O`-arc formed by the arc `a` and the cross-cut `e`. -/
def side (a e : unitInterval → ℂ) : Set ℂ := range a ∪ range e

namespace IsCut

variable {F : Set ℂ} {a b e : unitInterval → ℂ}

/-- The cut with its two sides exchanged. -/
theorem symm (h : IsCut F a b e) : IsCut F b a e where
  arc_a := h.arc_b
  arc_b := h.arc_a
  arc_e := h.arc_e
  a_zero := h.b_zero
  a_one := h.b_one
  b_zero := h.a_zero
  b_one := h.a_one
  ne := h.ne
  union := by rw [union_comm]; exact h.union
  meet := fun s t hst => (h.meet t s hst.symm).imp And.symm And.symm
  inside := h.inside

theorem e_notMem (h : IsCut F a b e) {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) : e t ∉ F :=
  (h.inside t h0 h1).1

theorem a_mem (h : IsCut F a b e) (s : unitInterval) : a s ∈ F := h.union ▸ Or.inl ⟨s, rfl⟩

theorem b_mem (h : IsCut F a b e) (s : unitInterval) : b s ∈ F := h.union ▸ Or.inr ⟨s, rfl⟩

/-- The arc `a` meets the cross-cut only in their ends. -/
theorem a_eq_e (h : IsCut F a b e) (s t : unitInterval) (hst : a s = e t) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  by_cases h0 : t = 0
  · left
    refine ⟨h.arc_a.2 ?_, h0⟩
    rw [hst, h0, h.a_zero]
  · by_cases h1 : t = 1
    · right
      refine ⟨h.arc_a.2 ?_, h1⟩
      rw [hst, h1, h.a_one]
    · exact absurd (hst ▸ h.a_mem s) (h.e_notMem h0 h1)

/-- The side of a cut is an `O`-arc. -/
theorem oArc_side (h : IsCut F a b e) : Nonempty (Circle ≃ₜ side a e) :=
  oArc_of_two_arcs h.arc_a h.arc_e h.a_zero h.a_one h.a_eq_e

/-- A cut is a theta curve. -/
theorem isTheta (h : IsCut F a b e) (hF : IsJordanParts F) :
    IsTheta F (side a e) (side b e) (range a) (range b) (range e) (e 0) (e 1) := by
  obtain ⟨φ₁⟩ := h.oArc_side
  obtain ⟨φ₂⟩ := h.symm.oArc_side
  have hmid : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 0 ∧
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 1 := by
    constructor <;> intro hh <;> have := congrArg Subtype.val hh <;> norm_num at this
  have hcase : ∀ {c : unitInterval → ℂ}, IsArcMap c → c 0 = e 0 → c 1 = e 1 →
      (range c \ {e 0, e 1}).Nonempty := by
    intro c hc h0 h1
    refine ⟨c ⟨1 / 2, by norm_num, by norm_num⟩, ⟨_, rfl⟩, ?_⟩
    rintro (hh | hh)
    · exact hmid.1 (hc.2 (hh.trans h0.symm))
    · exact hmid.2 (hc.2 (mem_singleton_iff.mp hh |>.trans h1.symm))
  refine ⟨hF, isJordanParts φ₁, isJordanParts φ₂, h.union.symm, rfl, rfl, ?_, ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩,
      ?_,
    ⟨h.a_zero ▸ h.a_mem 0, h.a_one ▸ h.a_mem 1⟩, ?_, hcase h.arc_a h.a_zero h.a_one,
    hcase h.arc_b h.b_zero h.b_one⟩
  · rintro _ ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    rcases h.meet s t ht.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl h.a_zero
    · exact Or.inr h.a_one
  · rintro _ ⟨⟨t, rfl⟩, hn⟩
    refine h.inside t (fun h0 => hn (Or.inl (by rw [h0]))) fun h1 => hn (Or.inr (by rw [h1]; rfl))
  · exact isPreconnected_range h.arc_e.1

end IsCut

/-- A cross-cut of `F` gives a cut. -/
theorem exists_isCut {F : Set ℂ} (φ : Circle ≃ₜ F) {e : unitInterval → ℂ} (he : IsArcMap e) (hne : e 0 ≠ e 1)
    (h0 : e 0 ∈ F) (h1 : e 1 ∈ F) (hin : ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ inner F) :
    ∃ a b, IsCut F a b e := by
  obtain ⟨a, b, ha, hb, ha0, ha1, hb0, hb1, hu, hm⟩ := exists_two_arcs φ h0 h1 hne
  exact ⟨a, b, ha, hb, he, ha0, ha1, hb0, hb1, hne, hu, hm, hin⟩

/-- A finite binary tree of cuts from `F`, with leaves satisfying `P`. -/
inductive CutTree (P : Set ℂ → Prop) : Set ℂ → Prop
  | leaf {F : Set ℂ} : P (inner F) → CutTree P F
  | node {F : Set ℂ} {a b e : unitInterval → ℂ} : IsCut F a b e → CutTree P (side a e) →
      CutTree P (side b e) → CutTree P F

/-- The inner domains of a tree lie in the inner domain of the root. -/
theorem IsCut.inner_side_subset {F : Set ℂ} {a b e : unitInterval → ℂ} (h : IsCut F a b e)
    (hF : IsJordanParts F) : inner (side a e) ⊆ inner F ∧ inner (side b e) ⊆ inner F :=
  ⟨(h.isTheta hF).inner_subset₁, (h.isTheta hF).symm.inner_subset₁⟩

/-- An antitone property of the root can be added to the leaves of a tree. -/
theorem CutTree.strengthen {P Q : Set ℂ → Prop} (hQ : ∀ {U V}, U ⊆ V → Q V → Q U) {F : Set ℂ}
    (ht : CutTree P F) (hF : Nonempty (Circle ≃ₜ F)) (hq : Q (inner F)) :
    CutTree (fun U => Q U ∧ P U) F := by
  induction ht with
  | leaf h => exact .leaf ⟨hq, h⟩
  | @node F a b e hc _ _ ih₁ ih₂ =>
    obtain ⟨φ⟩ := hF
    have hsub := hc.inner_side_subset (isJordanParts φ)
    exact .node hc (ih₁ hc.oArc_side (hQ hsub.1 hq)) (ih₂ hc.symm.oArc_side (hQ hsub.2 hq))

/-- Trees compose: from each leaf of a tree for `Q` grow a tree for `P`, and keep `Q` if it is
antitone. -/
theorem CutTree.bind {P Q : Set ℂ → Prop} (hQ : ∀ {U V}, U ⊆ V → Q V → Q U) {F : Set ℂ}
    (ht : CutTree Q F) (hF : Nonempty (Circle ≃ₜ F))
    (hnext : ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → CutTree P G) :
    CutTree (fun U => Q U ∧ P U) F := by
  induction ht with
  | leaf h => exact (hnext _ hF).strengthen hQ hF h
  | @node F a b e hc _ _ ih₁ ih₂ =>
    exact .node hc (ih₁ hc.oArc_side) (ih₂ hc.symm.oArc_side)

/-- The leaves of a tree may be weakened. -/
theorem CutTree.map {P Q : Set ℂ → Prop} {F : Set ℂ} (ht : CutTree P F)
    (hF : Nonempty (Circle ≃ₜ F))
    (h : ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → P (inner G) → Q (inner G)) : CutTree Q F := by
  induction ht with
  | leaf hp => exact .leaf (h _ hF hp)
  | @node F a b e hc _ _ ih₁ ih₂ =>
    exact .node hc (ih₁ hc.oArc_side) (ih₂ hc.symm.oArc_side)

end PaperLib.GraphMinor.Surface

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/MeshLine.lean#L31
namespace PaperLib.GraphMinor.Surface

open Set Topology Metric Complex


/-- Near points of an `O`-arc are joined by a small connected subset of the arc. -/
theorem exists_small_arc {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ F, ∀ v ∈ F, dist u v < δ →
      ∃ A ⊆ F, IsPreconnected A ∧ u ∈ A ∧ v ∈ A ∧ A ⊆ ball u ρ := by
  obtain ⟨η, δ, hη, hηπ, hδ, hnear, hfar⟩ := exists_arc_constants φ hρ
  refine ⟨δ, hδ, fun u hu v hv huv => ?_⟩
  let t : Circle := φ.symm ⟨u, hu⟩
  have hut : arcPoint φ t 0 = u := by simp [arcPoint, t]
  obtain ⟨θ, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨v, hv⟩) η hη.le hηπ.le
  have hvθ : arcPoint φ t θ = v := by simp [arcPoint, ← h3]
  have hθ : θ ≤ η := by
    by_contra hc
    have := hfar t θ ⟨(not_le.mp hc).le, h2⟩
    rw [hvθ, hut, dist_comm] at this
    linarith
  have hthetac : Continuous fun θ : ℝ => arcPoint φ t θ :=
    (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  refine ⟨(fun θ : ℝ => arcPoint φ t θ) '' Icc (-η) η, ?_,
      isPreconnected_Icc.image _ hthetac.continuousOn,
    ⟨0, ⟨by linarith, hη.le⟩, hut⟩, ⟨θ, ⟨h1, hθ⟩, hvθ⟩, ?_⟩
  · rintro _ ⟨r, -, rfl⟩
    exact (φ _).2
  · rintro _ ⟨r, hr, rfl⟩
    rw [mem_ball, ← hut]
    exact hnear t r (abs_le.mpr hr)

/-- A point of a bounded open set of reals lies in an interval of the set with ends outside it. -/
theorem exists_interval_of_mem {V : Set ℝ} (hV : IsOpen V) (hb : Bornology.IsBounded V) {r : ℝ}
    (hr : r ∈ V) : ∃ a b, r ∈ Ioo a b ∧ Ioo a b ⊆ V ∧ a ∉ V ∧ b ∉ V := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hout : ∀ x, R < |x| → x ∉ V := fun x hx hxV => by
    have := hR hxV
    rw [mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  have hA : IsClosed (Vᶜ ∩ Iic r) := hV.isClosed_compl.inter isClosed_Iic
  have hB : IsClosed (Vᶜ ∩ Ici r) := hV.isClosed_compl.inter isClosed_Ici
  have hRabs : |r| ≤ R := by
    have := hR hr
    rwa [mem_closedBall, Real.dist_eq, sub_zero] at this
  have hRnn : 0 ≤ R := (abs_nonneg r).trans hRabs
  have hneA : (Vᶜ ∩ Iic r).Nonempty := by
    refine ⟨-R - 1, hout _ ?_, ?_⟩
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · have := (abs_le.mp hRabs).1
      change -R - 1 ≤ r
      linarith
  have hneB : (Vᶜ ∩ Ici r).Nonempty := by
    refine ⟨R + 1, hout _ ?_, ?_⟩
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · have := (abs_le.mp hRabs).2
      change r ≤ R + 1
      linarith
  have hbddA : BddAbove (Vᶜ ∩ Iic r) := ⟨r, fun _ h => h.2⟩
  have hbddB : BddBelow (Vᶜ ∩ Ici r) := ⟨r, fun _ h => h.2⟩
  have ha := hA.csSup_mem hneA hbddA
  have hb' := hB.csInf_mem hneB hbddB
  set a := sSup (Vᶜ ∩ Iic r)
  set b := sInf (Vᶜ ∩ Ici r)
  have har : a < r := lt_of_le_of_ne ha.2 fun h => ha.1 (h ▸ hr)
  have hrb : r < b := lt_of_le_of_ne hb'.2 fun h => hb'.1 (h.symm ▸ hr)
  refine ⟨a, b, ⟨har, hrb⟩, fun x hx => ?_, ha.1, hb'.1⟩
  by_contra hn
  rcases le_total x r with h | h
  · exact absurd (le_csSup hbddA ⟨hn, h⟩) (not_le.mpr hx.1)
  · exact absurd (csInf_le hbddB ⟨hn, h⟩) (not_le.mpr hx.2)

/-- Two such intervals through a point are equal. -/
theorem interval_unique {V : Set ℝ} {a b c d : ℝ} (h1 : Ioo a b ⊆ V) (h2 : Ioo c d ⊆ V) (ha : a ∉ V)
    (hb : b ∉ V) (hc : c ∉ V) (hd : d ∉ V) {r : ℝ} (hr : r ∈ Ioo a b) (hr' : r ∈ Ioo c d) :
    a = c ∧ b = d := by
  have hac : a = c := by
    rcases lt_trichotomy a c with h | h | h
    · exact absurd (h1 ⟨h, hr'.1.trans hr.2⟩) hc
    · exact h
    · exact absurd (h2 ⟨h, hr.1.trans hr'.2⟩) ha
  have hbd : b = d := by
    rcases lt_trichotomy b d with h | h | h
    · exact absurd (h2 ⟨hr'.1.trans hr.2, h⟩) hb
    · exact h
    · exact absurd (h1 ⟨hr.1.trans hr'.2, h⟩) hd
  exact ⟨hac, hbd⟩

private theorem exp_sub_eq_one {w u v : ℂ} (h1 : w = exp u) (h2 : w = exp v) : exp (u - v) = 1 := by
  rw [exp_sub, ← h1, ← h2]
  exact div_self (h1 ▸ exp_ne_zero u)

/-- Different elements of a coset of `2πiℤ` are at least `2π` apart. -/
private theorem two_pi_le_norm {u : ℂ} (h : exp u = 1) (hne : u ≠ 0) : 2 * Real.pi ≤ ‖u‖ := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne (by simpa using hk)
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : 1 ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast this
  rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  nlinarith [Real.pi_pos]

/-- A connected subset of `inner F` that avoids the long segments of a line cannot reach far on
both sides of the line. See the module docstring for the proof. -/
theorem no_cross {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ δ : ℝ} (hρ : 0 < ρ) (hδρ : δ ≤ ρ)
    (hsmall : ∀ u ∈ F, ∀ v ∈ F, dist u v < δ →
      ∃ A ⊆ F, IsPreconnected A ∧ u ∈ A ∧ v ∈ A ∧ A ⊆ ball u ρ)
    {ι : ℝ → ℂ} (hι : Isometry ι) {ℓ : ℂ → ℝ} (hℓ : Continuous ℓ) {t : ℝ}
    (hline : ∀ z, ℓ z = t → z ∈ range ι) (hℓι : ∀ r, ℓ (ι r) = t)
    (hlip : ∀ z r, |ℓ z - t| ≤ dist z (ι r)) {G : Set ℂ} (hG : IsPreconnected G)
    (hGW : G ⊆ inner F)
    (hlong : ∀ a b, Ioo a b ⊆ ι ⁻¹' inner F → ι a ∉ inner F → ι b ∉ inner F → δ ≤ b - a →
      ∀ r ∈ Ioo a b, ι r ∉ G)
    {y₁ y₂ : ℂ} (hy₁ : y₁ ∈ G) (hy₂ : y₂ ∈ G) (h1 : ℓ y₁ < t - ρ) (h2 : t + ρ < ℓ y₂) : False := by
  classical
  have J := isJordanParts φ
  set W := inner F with hW
  have hWo : IsOpen W := J.isOpen_inner
  have hιc := hι.continuous
  have hιi := hι.injective
  obtain ⟨R, hR⟩ := J.isCompact_closure_inner.isBounded.subset_ball 0
  have hRW : ∀ z ∈ W, ‖z‖ < R := fun z hz => mem_ball_zero_iff.mp (hR (Or.inl hz))
  have hRF : ∀ z ∈ F, ‖z‖ < R := fun z hz => mem_ball_zero_iff.mp (hR (Or.inr hz))
  have hdistι : ∀ r s, dist (ι r) (ι s) = |r - s| := fun r s => by
    rw [hι.dist_eq, Real.dist_eq]
  have hnorm_le : ∀ r, ‖ι r‖ ≤ ‖ι 0‖ + |r| := fun r => by
    have h := norm_sub_norm_le (ι r) (ι 0)
    rw [← dist_eq_norm, hdistι, sub_zero] at h
    linarith
  have hnorm_ge : ∀ r, |r| ≤ ‖ι r‖ + ‖ι 0‖ := fun r => by
    have h := norm_sub_le (ι r) (ι 0)
    rw [← dist_eq_norm, hdistι, sub_zero] at h
    exact h
  have hR0 : 0 ≤ R := by
    obtain ⟨z, hz⟩ := J.isConnected_inner.nonempty
    exact (norm_nonneg z).trans (hRW z hz).le
  set N := R + ‖ι 0‖ + 1 with hN
  have hNpos : 0 < N := by positivity
  set R' := ‖ι 0‖ + N + R with hR'
  set V := ι ⁻¹' W with hV
  have hVo : IsOpen V := hWo.preimage hιc
  have hVb : Bornology.IsBounded V := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := N)).subset fun r hr => ?_
    have h3 := hRW _ hr
    have h4 := hnorm_ge r
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    linarith
  let Z : Set ℝ := {r | r ∈ V ∧ ∃ a b, r ∈ Ioo a b ∧ Ioo a b ⊆ V ∧ a ∉ V ∧ b ∉ V ∧ δ ≤ b - a}
  let E : Set ℝ := Vᶜ ∪ Z
  have hEc : IsClosed E := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro r hr
    have hrV : r ∈ V := by
      by_contra hn
      exact hr (Or.inl hn)
    have hrZ : r ∉ Z := fun h => hr (Or.inr h)
    obtain ⟨a, b, hab, hsub, ha, hb⟩ := exists_interval_of_mem hVo hVb hrV
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hab) fun r' hr' hE => ?_
    rcases hE with hE | ⟨hr'V, c, d, hcd, hsub', hc, hd, hl⟩
    · exact hE (hsub hr')
    · obtain ⟨rfl, rfl⟩ := interval_unique hsub hsub' ha hb hc hd hr' hcd
      exact hrZ ⟨hrV, _, _, hab, hsub, ha, hb, hl⟩
  set Q := Icc (-N) N with hQ
  set P := E ∩ Q with hP
  have hPc : IsCompact P := isCompact_Icc.inter_left hEc
  set B := closedBall (0 : ℂ) R' with hB
  set K := (Wᶜ ∩ B) ∪ ι '' P with hK
  have hKc : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) R').inter_left hWo.isClosed_compl).union (hPc.image hιc)
  have hGK : G ⊆ Kᶜ := by
    rintro z hz (h | ⟨r, hr, rfl⟩)
    · exact h.1 (hGW hz)
    · rcases hr.1 with h | ⟨hrV, a, b, hab, hsub, ha, hb, hl⟩
      · exact h (hGW hz)
      · exact hlong a b hsub ha hb hl r hab hz
  have hcomp : y₂ ∈ connectedComponentIn Kᶜ y₁ := hG.subset_connectedComponentIn hy₁ hGK hy₂
  obtain ⟨l, hlc, hl⟩ := hasLogOn_div_of_same_component hKc.isClosed (hGK hy₁) hcomp
  let f : ℂ → ℂ := fun z => (z - y₂) / (z - y₁)
  have hy₁L : ∀ r, ι r ≠ y₁ := fun r h => by
    have := hℓι r
    rw [h] at this
    linarith
  have hy₂L : ∀ r, ι r ≠ y₂ := fun r h => by
    have := hℓι r
    rw [h] at this
    linarith
  have hfι : HasLogOn (univ : Set ℝ) fun r => f (ι r) := by
    refine hasLogOn_univ_of_ne_zero ?_ fun r => ?_
    · exact (hιc.sub continuous_const).div (hιc.sub continuous_const)
        fun r => sub_ne_zero.mpr (hy₁L r)
    · exact div_ne_zero (sub_ne_zero.mpr (hy₂L r)) (sub_ne_zero.mpr (hy₁L r))
  set I := ι '' Q with hI
  have hIc : IsCompact I := isCompact_Icc.image hιc
  obtain ⟨g, hgc, hg⟩ : HasLogOn I f :=
    hasLogOn_image isCompact_Icc hιc.continuousOn hιi.injOn (hfι.mono (subset_univ _))
  have hPK : ∀ r ∈ P, ι r ∈ K := fun r hr => Or.inr ⟨r, hr, rfl⟩
  have hPI : ∀ r ∈ P, ι r ∈ I := fun r hr => ⟨r, hr.2, rfl⟩
  let n : ℝ → ℂ := fun r => l (ι r) - g (ι r)
  have hnc : ContinuousOn n P := by
    refine ContinuousOn.sub ?_ ?_
    · exact hlc.comp hιc.continuousOn hPK
    · exact hgc.comp hιc.continuousOn hPI
  have hnexp : ∀ r ∈ P, exp (n r) = 1 := fun r hr => exp_sub_eq_one (hl _ (hPK r hr))
      (hg _ (hPI r hr))
  have hstart : -N ∈ P := by
    refine ⟨Or.inl fun h => ?_, ⟨le_rfl, by linarith⟩⟩
    have h3 := hRW _ h
    have h4 := hnorm_ge (-N)
    rw [abs_neg, abs_of_pos hNpos] at h4
    linarith
  set n₀ := n (-N) with hn₀
  have hconst : ∀ r ∈ P, n r = n₀ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r₂, hr₂, hne⟩ := hcon
    let d : ℝ → ℝ := fun r => ‖n r - n₀‖
    have hdc : ContinuousOn d P := (hnc.sub continuousOn_const).norm
    have hP₁ : IsClosed (P ∩ d ⁻¹' Iic 0) := hdc.preimage_isClosed_of_isClosed hPc.isClosed
        isClosed_Iic
    have hP₂ : IsClosed (P ∩ d ⁻¹' Ici (2 * Real.pi)) :=
      hdc.preimage_isClosed_of_isClosed hPc.isClosed isClosed_Ici
    have hcase : ∀ r ∈ P, r ∈ d ⁻¹' Iic 0 ∨ r ∈ d ⁻¹' Ici (2 * Real.pi) := by
      intro r hr
      by_cases h : n r = n₀
      · left
        change ‖n r - n₀‖ ≤ 0
        rw [h, sub_self, norm_zero]
      · right
        refine two_pi_le_norm ?_ (sub_ne_zero.mpr h)
        rw [exp_sub, hnexp r hr, hnexp _ hstart, div_one]
    have hd₀ : (-N) ∈ d ⁻¹' Iic 0 := by
      change ‖n (-N) - n₀‖ ≤ 0
      rw [← hn₀, sub_self, norm_zero]
    have hd₂ : r₂ ∈ d ⁻¹' Ici (2 * Real.pi) := by
      refine (hcase r₂ hr₂).resolve_left fun h => hne ?_
      have : ‖n r₂ - n₀‖ ≤ 0 := h
      exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
    have hdisj : ∀ r, r ∈ d ⁻¹' Iic 0 → r ∈ d ⁻¹' Ici (2 * Real.pi) → False := by
      intro r h1' h2'
      have h3 : d r ≤ 0 := h1'
      have h4 : 2 * Real.pi ≤ d r := h2'
      linarith [Real.pi_pos]
    obtain ⟨u, hu, humax⟩ := ((hPc.of_isClosed_subset hP₁ inter_subset_left).inter_right
      (isClosed_Iic (a := r₂))).exists_isGreatest ⟨-N, ⟨hstart, hd₀⟩, hr₂.2.1⟩
    obtain ⟨v, hv, hvmin⟩ := ((hPc.of_isClosed_subset hP₂ inter_subset_left).inter_right
      (isClosed_Ici (a := u))).exists_isLeast ⟨r₂, ⟨hr₂, hd₂⟩, hu.2⟩
    have huv : u < v := lt_of_le_of_ne hv.2 fun h => hdisj u hu.1.2 (h ▸ hv.1.2)
    have hgapP : ∀ r ∈ Ioo u v, r ∉ P := by
      intro r hr hrP
      rcases hcase r hrP with h | h
      · exact absurd (humax ⟨⟨hrP, h⟩, (hr.2.le.trans (hvmin ⟨⟨hr₂, hd₂⟩, hu.2⟩))⟩)
            (not_le.mpr hr.1)
      · exact absurd (hvmin ⟨⟨hrP, h⟩, hr.1.le⟩) (not_le.mpr hr.2)
    have huQ : u ∈ Q := hu.1.1.2
    have hvQ : v ∈ Q := hv.1.1.2
    have hgapV : ∀ r ∈ Ioo u v, r ∈ V ∧ r ∉ Z := by
      intro r hr
      have hrQ : r ∈ Q := ⟨huQ.1.trans hr.1.le, hr.2.le.trans hvQ.2⟩
      have hrE : r ∉ E := fun h => hgapP r hr ⟨h, hrQ⟩
      constructor
      · by_contra hn
        exact hrE (Or.inl hn)
      · exact fun h => hrE (Or.inr h)
    have hsub : Ioo u v ⊆ V := fun r hr => (hgapV r hr).1
    have huV : u ∉ V := by
      intro huV
      rcases hu.1.1.1 with h | ⟨-, c, e, hce, hs, hc, he, hl⟩
      · exact h huV
      · obtain ⟨r, hr⟩ := exists_between (lt_min huv hce.2)
        have hrIoo : r ∈ Ioo u v := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
        have hrce : r ∈ Ioo c e := ⟨hce.1.trans hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
        exact (hgapV r hrIoo).2 ⟨hs hrce, c, e, hrce, hs, hc, he, hl⟩
    have hvV : v ∉ V := by
      intro hvV
      rcases hv.1.1.1 with h | ⟨-, c, e, hce, hs, hc, he, hl⟩
      · exact h hvV
      · obtain ⟨r, hr⟩ := exists_between (max_lt huv hce.1)
        have hrIoo : r ∈ Ioo u v := ⟨lt_of_le_of_lt (le_max_left _ _) hr.1, hr.2⟩
        have hrce : r ∈ Ioo c e := ⟨lt_of_le_of_lt (le_max_right _ _) hr.1, hr.2.trans hce.2⟩
        exact (hgapV r hrIoo).2 ⟨hs hrce, c, e, hrce, hs, hc, he, hl⟩
    have hshort : v - u < δ := by
      by_contra hc
      rw [not_lt] at hc
      obtain ⟨r, hr⟩ := exists_between huv
      exact (hgapV r hr).2 ⟨hsub hr, u, v, hr, hsub, huV, hvV, hc⟩
    -- The ends of the short segment lie on `F`.
    have hend : ∀ x ∈ Icc u v, x ∉ V → ι x ∈ F := by
      intro x hx hxV
      have h3 : ι x ∈ closure (ι '' Ioo u v) := by
        have h4 : x ∈ closure (Ioo u v) := by rw [closure_Ioo huv.ne]; exact hx
        exact image_closure_subset_closure_image hιc ⟨x, h4, rfl⟩
      have h5 : ι '' Ioo u v ⊆ W := by
        rintro _ ⟨r, hr, rfl⟩
        exact hsub hr
      have h6 := closure_mono h5 h3
      rw [hW, J.closure_inner] at h6
      exact h6.resolve_left hxV
    have huF := hend u ⟨le_rfl, huv.le⟩ huV
    have hvF := hend v ⟨huv.le, le_rfl⟩ hvV
    have hduv : dist (ι u) (ι v) < δ := by
      rw [hdistι, abs_sub_comm, abs_of_pos (by linarith)]
      exact hshort
    obtain ⟨A, hAF, hApre, huA, hvA, hAball⟩ := hsmall _ huF _ hvF hduv
    set D := closedBall (ι u) ρ with hD
    have hyD : ∀ y, ρ < |ℓ y - t| → y ∉ D := by
      intro y hy hyD
      have h3 := hlip y u
      have h4 : dist y (ι u) ≤ ρ := hyD
      linarith
    have hy₁D : y₁ ∉ D := hyD _ (by rw [abs_of_neg (by linarith)]; linarith)
    have hy₂D : y₂ ∉ D := hyD _ (by rw [abs_of_pos (by linarith)]; linarith)
    obtain ⟨lD, hlDc, hlD⟩ := hasLogOn_closedBall (f := f) hρ.le
      (ContinuousOn.div (continuousOn_id.sub continuousOn_const)
        (continuousOn_id.sub continuousOn_const) fun z hz => sub_ne_zero.mpr fun e => hy₁D (e ▸ hz))
      (fun z hz => div_ne_zero (sub_ne_zero.mpr fun e => hy₂D (e ▸ hz))
        (sub_ne_zero.mpr fun e => hy₁D (e ▸ hz)))
    have hAD : A ⊆ D := fun z hz => ball_subset_closedBall (hAball hz)
    have hFK : ∀ z ∈ F, z ∈ K := fun z hz => Or.inl ⟨hz |> fun hz' hzW => hzW.1 hz', by
      refine mem_closedBall_zero_iff.mpr ?_
      have := hRF z hz
      have h0 := norm_nonneg (ι 0)
      linarith⟩
    have hAK : A ⊆ K := fun z hz => hFK z (hAF hz)
    have hval1 : l (ι v) - lD (ι v) = l (ι u) - lD (ι u) :=
      eq_of_exp_eq_one hApre ((hlc.mono hAK).sub (hlDc.mono hAD))
        (fun z hz => exp_sub_eq_one (hl z (hAK hz)) (hlD z (hAD hz))) hvA huA
    let S := ι '' Icc u v
    have hSpre : IsPreconnected S := isPreconnected_Icc.image _ hιc.continuousOn
    have hSI : S ⊆ I := by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, ⟨huQ.1.trans hr.1, hr.2.trans hvQ.2⟩, rfl⟩
    have hSD : S ⊆ D := by
      rintro _ ⟨r, hr, rfl⟩
      rw [hD, mem_closedBall, hdistι, abs_of_nonneg (by linarith [hr.1])]
      linarith [hr.2]
    have hval2 : g (ι v) - lD (ι v) = g (ι u) - lD (ι u) :=
      eq_of_exp_eq_one hSpre ((hgc.mono hSI).sub (hlDc.mono hSD))
        (fun z hz => exp_sub_eq_one (hg z (hSI hz)) (hlD z (hSD hz)))
        ⟨v, ⟨huv.le, le_rfl⟩, rfl⟩ ⟨u, ⟨le_rfl, huv.le⟩, rfl⟩
    have hnuv : n v = n u := by
      simp only [n]
      linear_combination hval1 - hval2
    have hdv : d v = d u := by simp only [d, hnuv]
    exact hdisj u hu.1.2 (by
      have : d u ∈ Ici (2 * Real.pi) := hdv ▸ hv.1.2
      exact this)
  -- The two logarithms paste.
  have hlog : HasLogOn (K ∪ I) f := by
    refine hasLogOn_union (gA := l) (gB := fun z => g z + n₀) hKc.isClosed hIc.isClosed hlc
      (hgc.add continuousOn_const) hl (fun z hz => ?_) ?_
    · rw [exp_add, show exp n₀ = 1 from hnexp _ hstart, mul_one]
      exact hg z hz
    · rintro _ ⟨hzK, r, hrQ, rfl⟩
      have hrP : r ∈ P := by
        refine ⟨?_, hrQ⟩
        rcases hzK with h | ⟨r', hr', he⟩
        · exact Or.inl h.1
        · rw [← hιi he]
          exact hr'.1
      have := hconst r hrP
      simp only [n] at this
      linear_combination this
  have hUc : IsCompact (K ∪ I) := hKc.union hIc
  have hy₁U : y₁ ∉ K ∪ I := by
    rintro (h | ⟨r, -, h⟩)
    · exact hGK hy₁ h
    · exact hy₁L r h
  have hy₂U : y₂ ∉ K ∪ I := by
    rintro (h | ⟨r, -, h⟩)
    · exact hGK hy₂ h
    · exact hy₂L r h
  have heq := component_eq_of_hasLogOn hUc hy₁U hy₂U (hlog.inv.congr fun z _ =>
      by simp only [f, inv_div])
  have hin₂ : y₂ ∈ connectedComponentIn (K ∪ I)ᶜ y₁ := heq ▸ mem_connectedComponentIn hy₂U
  have hin₁ : y₁ ∈ connectedComponentIn (K ∪ I)ᶜ y₁ := mem_connectedComponentIn hy₁U
  have hCpre : IsPreconnected (connectedComponentIn (K ∪ I)ᶜ y₁) :=
      isPreconnected_connectedComponentIn
  have hsph : ∀ z, ‖z‖ = R → z ∈ K := fun z hz => Or.inl ⟨fun hzW => (hRW z hzW).ne hz, by
    refine mem_closedBall_zero_iff.mpr ?_
    rw [hz]
    linarith [norm_nonneg (ι 0)]⟩
  have hCball : ∀ z ∈ connectedComponentIn (K ∪ I)ᶜ y₁, ‖z‖ < R := by
    intro z hz
    by_contra hc
    obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := ball (0 : ℂ) R) hCpre
      ⟨y₁, hin₁, mem_ball_zero_iff.mpr (hRW _ (hGW hy₁))⟩
      ⟨z, hz, fun h => hc (mem_ball_zero_iff.mp h)⟩
    have hwn : ‖w‖ = R := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw2)
    exact connectedComponentIn_subset _ _ hw1 (Or.inl (hsph w hwn))
  obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := {z | ℓ z < t}) hCpre
    ⟨y₁, hin₁, show ℓ y₁ < t by linarith⟩ ⟨y₂, hin₂, fun h => by
      have : ℓ y₂ < t := h
      linarith⟩
  have hwt : ℓ w = t := frontier_lt_subset_eq hℓ continuous_const hw2
  obtain ⟨r, rfl⟩ := hline w hwt
  have hrN : |r| ≤ N := by
    have h3 := hCball _ hw1
    have h4 := hnorm_ge r
    linarith
  exact connectedComponentIn_subset _ _ hw1 (Or.inr ⟨r, abs_le.mp hrN, rfl⟩)

end PaperLib.GraphMinor.Surface

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/Mesh.lean#L21
namespace PaperLib.GraphMinor.Surface

open Set Topology Metric Complex


/-- Disjoint segments of a line that lie inside `G` or outside it can be cut one after the other. -/
theorem tree_segments {ι : ℝ → ℂ} (hι : Isometry ι) (L : List (ℝ × ℝ)) :
    ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → (∀ x ∈ L, x.1 < x.2) →
      L.Pairwise (fun x y => Disjoint (Ioo x.1 x.2) (Ioo y.1 y.2)) →
      (∀ x ∈ L, ι x.1 ∉ inner G ∧ ι x.2 ∉ inner G) →
      (∀ x ∈ L, ι '' Ioo x.1 x.2 ⊆ inner G ∨ Disjoint (ι '' Ioo x.1 x.2) (inner G)) →
      CutTree (fun U => ∀ x ∈ L, Disjoint (ι '' Ioo x.1 x.2) U) G := by
  induction L with
  | nil =>
    intro G _ _ _ _ _
    exact .leaf (by simp)
  | cons x L ih =>
    intro G hG hlt hpair hend hside
    obtain ⟨φ⟩ := id hG
    have J := isJordanParts φ
    have hanti : ∀ {U V : Set ℂ}, U ⊆ V → Disjoint (ι '' Ioo x.1 x.2) V →
        Disjoint (ι '' Ioo x.1 x.2) U := fun h hd => hd.mono_right h
    have hmap : ∀ {H : Set ℂ}, Nonempty (Circle ≃ₜ H) →
        CutTree (fun U => Disjoint (ι '' Ioo x.1 x.2) U ∧ ∀ y ∈ L, Disjoint (ι '' Ioo y.1 y.2) U) H
            →
        CutTree (fun U => ∀ y ∈ x :: L, Disjoint (ι '' Ioo y.1 y.2) U) H := fun hH t =>
      t.map hH fun H' _ hp y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hp.1
        · exact hp.2 y hy
    have hxlt := hlt x (List.mem_cons_self)
    have hrest : ∀ y ∈ L, y ∈ x :: L := fun y hy => List.mem_cons_of_mem _ hy
    obtain ⟨hpx, hpL⟩ := List.pairwise_cons.mp hpair
    rcases hside x List.mem_cons_self with hin | hout
    · -- Cut along the segment.
      let e : unitInterval → ℂ := fun s => ι (x.1 + (x.2 - x.1) * s)
      have hgap : 0 < x.2 - x.1 := by linarith [hxlt]
      have hec : Continuous e := hι.continuous.comp (by fun_prop)
      have hei : Function.Injective e := fun s s' h => by
        have h1 := hι.injective h
        exact Subtype.ext (mul_left_cancel₀ hgap.ne' (add_left_cancel h1))
      have he0 : e 0 = ι x.1 := by simp [e]
      have he1 : e 1 = ι x.2 := by simp [e]
      have hmemIcc : ∀ s : unitInterval, x.1 + (x.2 - x.1) * s ∈ Icc x.1 x.2 := fun s => by
        have h0 : 0 ≤ (s : ℝ) := s.2.1
        have h1 : (s : ℝ) ≤ 1 := s.2.2
        constructor <;> nlinarith
      have hrange : range e = ι '' Icc x.1 x.2 := by
        ext z
        constructor
        · rintro ⟨s, rfl⟩
          exact ⟨_, hmemIcc s, rfl⟩
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨(r - x.1) / (x.2 - x.1), div_nonneg (by linarith [hr.1]) hgap.le,
            (div_le_one hgap).mpr (by linarith [hr.2])⟩, ?_⟩
          simp only [e]
          rw [mul_div_cancel₀ _ hgap.ne']
          congr 1
          ring
      have hend' : ∀ r ∈ Icc x.1 x.2, ι r ∉ inner G → ι r ∈ G := by
        intro r hr hrn
        have h3 : ι r ∈ closure (ι '' Ioo x.1 x.2) := by
          have h4 : r ∈ closure (Ioo x.1 x.2) := by rw [closure_Ioo hxlt.ne]; exact hr
          exact image_closure_subset_closure_image hι.continuous ⟨r, h4, rfl⟩
        have h6 := closure_mono hin h3
        rw [J.closure_inner] at h6
        exact h6.resolve_left hrn
      have hx12 := hend x List.mem_cons_self
      have h0G : e 0 ∈ G := he0 ▸ hend' _ ⟨le_rfl, hxlt.le⟩ hx12.1
      have h1G : e 1 ∈ G := he1 ▸ hend' _ ⟨hxlt.le, le_rfl⟩ hx12.2
      have hne : e 0 ≠ e 1 := fun h => by
        have := hei h
        exact absurd (congrArg Subtype.val this) (by simp)
      have hinside : ∀ s, s ≠ 0 → s ≠ 1 → e s ∈ inner G := by
        intro s h0 h1
        have h0' : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h => h0 (Subtype.ext h.symm)
        have h1' : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h => h1 (Subtype.ext h)
        refine hin ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> nlinarith
      obtain ⟨a, b, hc⟩ := exists_isCut φ ⟨hec, hei⟩ hne h0G h1G hinside
      have hT := hc.isTheta J
      have hsplit : ∀ y ∈ L, ι '' Ioo y.1 y.2 ⊆ inner G →
          ι '' Ioo y.1 y.2 ⊆ inner (side a e) ∨ ι '' Ioo y.1 y.2 ⊆ inner (side b e) := by
        intro y hy hyin
        have hdisj : Disjoint (ι '' Ioo y.1 y.2) (range e) := by
          rw [hrange]
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', he⟩
          have hrr : r' = r := hι.injective he
          subst hrr
          rcases eq_or_lt_of_le hr'.1 with h | h
          · exact hx12.1 (h ▸ hyin ⟨_, hr, rfl⟩)
          · rcases eq_or_lt_of_le hr'.2 with h' | h'
            · exact hx12.2 (h' ▸ hyin ⟨_, hr, rfl⟩)
            · exact Set.disjoint_left.mp (hpx y hy) ⟨h, h'⟩ hr
        have hsub : ι '' Ioo y.1 y.2 ⊆ inner (side a e) ∪ inner (side b e) := by
          rw [← hT.inner_sdiff]
          exact fun z hz => ⟨hyin hz, Set.disjoint_left.mp hdisj hz⟩
        have hpre : IsPreconnected (ι '' Ioo y.1 y.2) :=
          isPreconnected_Ioo.image _ hι.continuous.continuousOn
        have hJa := hT.parts₁
        have hJb := hT.parts₂
        by_cases hemp : (ι '' Ioo y.1 y.2 ∩ inner (side a e)).Nonempty
        · exact Or.inl (hpre.subset_left_of_subset_union hJa.isOpen_inner hJb.isOpen_inner
            hT.disjoint_inner hsub hemp)
        · right
          intro z hz
          exact (hsub hz).resolve_left fun hz' => hemp ⟨z, hz, hz'⟩
      have hchild : ∀ {c : unitInterval → ℂ} {d : unitInterval → ℂ}, IsCut G c d e →
          (∀ y ∈ L, ι '' Ioo y.1 y.2 ⊆ inner G → ι '' Ioo y.1 y.2 ⊆ inner (side c e) ∨
            ι '' Ioo y.1 y.2 ⊆ inner (side d e)) →
          (Disjoint (inner (side c e)) (inner (side d e))) →
          CutTree (fun U => ∀ y ∈ x :: L, Disjoint (ι '' Ioo y.1 y.2) U) (side c e) := by
        intro c d hcd hsp hdj
        have hsub' := (hcd.inner_side_subset J).1
        have hoa := hcd.oArc_side
        have ht := ih (side c e) hoa (fun y hy => hlt y (hrest y hy)) hpL
          (fun y hy => ⟨fun h => (hend y (hrest y hy)).1 (hsub' h),
            fun h => (hend y (hrest y hy)).2 (hsub' h)⟩)
          (fun y hy => by
            rcases hside y (hrest y hy) with h | h
            · rcases hsp y hy h with h' | h'
              · exact Or.inl h'
              · right
                exact (Set.disjoint_of_subset_left h' hdj.symm)
            · exact Or.inr (h.mono_right hsub'))
        refine hmap hoa (ht.strengthen hanti hoa ?_)
        refine Set.disjoint_left.mpr fun z hz hzin => ?_
        have hzr : z ∈ range e := by
          rw [hrange]
          obtain ⟨r, hr, rfl⟩ := hz
          exact ⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩
        exact hzin.1 (Or.inr hzr)
      refine .node hc (hchild hc hsplit hT.disjoint_inner)
        (hchild hc.symm (fun y hy h => (hsplit y hy h).symm) hT.disjoint_inner.symm)
    · have ht := ih G hG (fun y hy => hlt y (hrest y hy)) hpL (fun y hy => hend y (hrest y hy))
        (fun y hy => hside y (hrest y hy))
      exact hmap hG (ht.strengthen hanti hG hout)

/-- Cutting along the long segments of a line leaves pieces on one side of it, up to a margin. -/
theorem line_tree {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ : ℝ} (hρ : 0 < ρ) {ι : ℝ → ℂ} (hι : Isometry ι)
    {ℓ : ℂ → ℝ} (hℓ : Continuous ℓ) {t : ℝ} (hline : ∀ z, ℓ z = t → z ∈ range ι)
    (hℓι : ∀ r, ℓ (ι r) = t) (hlip : ∀ z r, |ℓ z - t| ≤ dist z (ι r)) :
    CutTree (fun U => ∀ y₁ ∈ U, ∀ y₂ ∈ U, ℓ y₁ < t - ρ → ℓ y₂ ≤ t + ρ) F := by
  classical
  have J := isJordanParts φ
  obtain ⟨δ₀, hδ₀, hsmall⟩ := exists_small_arc φ hρ
  set δ := min δ₀ ρ with hδ
  have hδpos : 0 < δ := lt_min hδ₀ hρ
  set V := ι ⁻¹' inner F with hV
  have hVb : Bornology.IsBounded V := by
    obtain ⟨R, hR⟩ := J.isBounded_inner.subset_ball 0
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R + ‖ι 0‖)).subset fun r hr => ?_
    have h3 : ‖ι r‖ < R := mem_ball_zero_iff.mp (hR hr)
    have h4 := norm_sub_le (ι r) (ι 0)
    rw [← dist_eq_norm, hι.dist_eq, Real.dist_eq, sub_zero] at h4
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    linarith
  obtain ⟨N, hN⟩ := hVb.subset_closedBall 0
  let C : Set (ℝ × ℝ) := {x | Ioo x.1 x.2 ⊆ V ∧ x.1 ∉ V ∧ x.2 ∉ V ∧ δ ≤ x.2 - x.1}
  let κ : ℝ × ℝ → ℤ := fun x => ⌊2 * x.1 / δ⌋ + 1
  have hpoint : ∀ x ∈ C, (κ x : ℝ) * δ / 2 ∈ Ioo x.1 x.2 := by
    intro x hx
    have h1 := Int.floor_le (2 * x.1 / δ)
    have h2 := Int.lt_floor_add_one (2 * x.1 / δ)
    have h3 : (⌊2 * x.1 / δ⌋ : ℝ) * δ ≤ 2 * x.1 := by
      rwa [le_div_iff₀ hδpos] at h1
    have h4 : 2 * x.1 < ((⌊2 * x.1 / δ⌋ : ℝ) + 1) * δ := by
      rwa [div_lt_iff₀ hδpos] at h2
    have h5 := hx.2.2.2
    simp only [κ]
    push_cast
    constructor <;> nlinarith
  have hfin : C.Finite := by
    set K : ℤ := ⌈2 * N / δ⌉ + 1 with hK
    refine Set.Finite.of_injOn (f := κ) (t := Icc (-K) K) ?_ ?_ (Set.finite_Icc _ _)
    · intro x hx
      have h1 : (κ x : ℝ) * δ / 2 ∈ V := hx.1 (hpoint x hx)
      have h2 := hN h1
      rw [mem_closedBall, Real.dist_eq, sub_zero] at h2
      have h3 := abs_le.mp h2
      have h4 := Int.le_ceil (2 * N / δ)
      have h5 : 2 * N ≤ (⌈2 * N / δ⌉ : ℝ) * δ := by rwa [div_le_iff₀ hδpos] at h4
      have h6 : (κ x : ℝ) ≤ K := by
        have : (κ x : ℝ) * δ ≤ (K : ℝ) * δ := by
          rw [hK]
          push_cast
          nlinarith [h3.2]
        exact le_of_mul_le_mul_right this hδpos
      have h7 : (-K : ℝ) ≤ κ x := by
        have : (-(K : ℝ)) * δ ≤ (κ x : ℝ) * δ := by
          rw [hK]
          push_cast
          nlinarith [h3.1]
        exact le_of_mul_le_mul_right this hδpos
      exact ⟨by exact_mod_cast h7, by exact_mod_cast h6⟩
    · intro x hx y hy hxy
      have hp := hpoint x hx
      have hp' := hpoint y hy
      rw [show (κ x : ℝ) = κ y by rw [hxy]] at hp
      obtain ⟨h1, h2⟩ := interval_unique hx.1 hy.1 hx.2.1 hx.2.2.1 hy.2.1 hy.2.2.1 hp hp'
      exact Prod.ext h1 h2
  let L : List (ℝ × ℝ) := hfin.toFinset.toList
  have hL : ∀ x, x ∈ L ↔ x ∈ C := fun x => by simp [L]
  have hlt : ∀ x ∈ L, x.1 < x.2 := fun x hx => by
    have := ((hL x).mp hx).2.2.2
    linarith
  have hpair : L.Pairwise (fun x y => Disjoint (Ioo x.1 x.2) (Ioo y.1 y.2)) := by
    refine (hfin.toFinset.nodup_toList).imp_of_mem ?_
    intro x y hx hy hne
    have hx' := (hL x).mp hx
    have hy' := (hL y).mp hy
    refine Set.disjoint_left.mpr fun r h1 h2 => hne ?_
    obtain ⟨h3, h4⟩ := interval_unique hx'.1 hy'.1 hx'.2.1 hx'.2.2.1 hy'.2.1 hy'.2.2.1 h1 h2
    exact Prod.ext h3 h4
  have ht := tree_segments hι L F ⟨φ⟩ hlt hpair
    (fun x hx => ⟨((hL x).mp hx).2.1, ((hL x).mp hx).2.2.1⟩)
    (fun x hx => Or.inl (image_subset_iff.mpr ((hL x).mp hx).1))
  have hanti : ∀ {U W : Set ℂ}, U ⊆ W → W ⊆ inner F → U ⊆ inner F := fun h h' => h.trans h'
  refine (ht.strengthen hanti ⟨φ⟩ Subset.rfl).map ⟨φ⟩ fun G hG hp y₁ hy₁ y₂ hy₂ h1 => ?_
  obtain ⟨ψ⟩ := hG
  by_contra hc
  rw [not_le] at hc
  refine no_cross φ hρ (min_le_right _ _) (fun u hu v hv huv => hsmall u hu v hv
    (lt_of_lt_of_le huv (min_le_left _ _))) hι hℓ hline hℓι hlip
    (isJordanParts ψ).isConnected_inner.isPreconnected hp.1 ?_ hy₁ hy₂ h1 hc
  intro a b hsub ha hb hl r hr hrG
  have hx : (a, b) ∈ L := (hL _).mpr ⟨hsub, ha, hb, hl⟩
  exact Set.disjoint_left.mp (hp.2 _ hx) ⟨r, hr, rfl⟩ hrG

/-- The two kinds of lines of the grid. -/
private def lineMap (b : Bool) (t r : ℝ) : ℂ := if b then ⟨t, r⟩ else ⟨r, t⟩

private def lineCoord (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

private theorem isometry_lineMap (b : Bool) (t : ℝ) : Isometry (lineMap b t) := by
  refine Isometry.of_dist_eq fun r s => ?_
  cases b
  · simp only [lineMap, Bool.false_eq_true, ite_false]
    exact Complex.dist_of_im_eq (z := ⟨r, t⟩) (w := ⟨s, t⟩) rfl
  · simp only [lineMap, ite_true]
    exact Complex.dist_of_re_eq (z := ⟨t, r⟩) (w := ⟨t, s⟩) rfl

private theorem lineCoord_lip (b : Bool) (t : ℝ) (z : ℂ) (r : ℝ) :
    |lineCoord b z - t| ≤ dist z (lineMap b t r) := by
  rw [dist_eq_norm]
  cases b
  · simpa [lineCoord, lineMap] using Complex.abs_im_le_norm (z - ⟨r, t⟩)
  · simpa [lineCoord, lineMap] using Complex.abs_re_le_norm (z - ⟨t, r⟩)

private theorem tree_lines (ρ : ℝ) (hρ : 0 < ρ) (Ls : List (Bool × ℝ)) :
    ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → CutTree (fun U => ∀ p ∈ Ls, ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      lineCoord p.1 y₁ < p.2 - ρ → lineCoord p.1 y₂ ≤ p.2 + ρ) G := by
  induction Ls with
  | nil =>
    intro G _
    exact .leaf (by simp)
  | cons p Ls ih =>
    intro G hG
    obtain ⟨φ⟩ := id hG
    have hc : Continuous (lineCoord p.1) := by
      cases hb : p.1
      · exact Complex.continuous_im
      · exact Complex.continuous_re
    have ht := line_tree (t := p.2) φ hρ (isometry_lineMap p.1 p.2) hc
      (fun z hz => by
        cases hb : p.1
        · simp only [hb, lineCoord, Bool.false_eq_true, ite_false] at hz
          refine ⟨z.re, ?_⟩
          simp only [lineMap, Bool.false_eq_true, ite_false]
          exact Complex.ext rfl hz.symm
        · simp only [hb, lineCoord, ite_true] at hz
          refine ⟨z.im, ?_⟩
          simp only [lineMap, ite_true]
          exact Complex.ext hz.symm rfl)
      (fun r => by
        cases hb : p.1 <;> simp [lineCoord, lineMap])
      (lineCoord_lip p.1 p.2)
    have hbound := ht.bind (P := fun U => ∀ p ∈ Ls, ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      lineCoord p.1 y₁ < p.2 - ρ → lineCoord p.1 y₂ ≤ p.2 + ρ)
      (fun h hq y₁ h1 y₂ h2 => hq y₁ (h h1) y₂ (h h2)) hG ih
    refine hbound.map hG fun H _ hp q hq => ?_
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.1
    · exact hp.2 q hq

/-- **Small pieces.** Every Jordan domain can be cut into pieces of diameter below `ε` by a finite
tree of cuts. -/
theorem cutTree_small {F : Set ℂ} (hF : Nonempty (Circle ≃ₜ F)) {ε : ℝ} (hε : 0 < ε) :
    CutTree (fun U => ∀ x ∈ U, ∀ y ∈ U, dist x y < ε) F := by
  classical
  obtain ⟨φ⟩ := id hF
  have J := isJordanParts φ
  obtain ⟨R, hR⟩ := J.isBounded_inner.subset_ball 0
  set η := ε / 8 with hη
  have hηpos : 0 < η := by positivity
  set K : ℤ := ⌈R / η⌉ + 3 with hK
  let Ls : List (Bool × ℝ) := (Finset.Icc (-K) K).toList.flatMap fun k =>
    [(true, (k : ℝ) * η), (false, (k : ℝ) * η)]
  have hLs : ∀ (b : Bool) (k : ℤ), k ∈ Icc (-K) K → (b, (k : ℝ) * η) ∈ Ls := by
    intro b k hk
    refine List.mem_flatMap.mpr ⟨k, by simpa using hk, ?_⟩
    cases b <;> simp
  have ht := tree_lines η hηpos Ls F hF
  refine ((ht.strengthen (Q := fun U => U ⊆ inner F) (fun h h' => h.trans h') hF
    Subset.rfl)).map hF fun G _ hp x hx y hy => ?_
  -- In each direction the two points are close.
  have hclose : ∀ (b : Bool) (x y : ℂ), x ∈ inner G → y ∈ inner G →
      lineCoord b y - lineCoord b x ≤ 3 * η := by
    intro b x y hx hy
    by_contra hc
    rw [not_le] at hc
    set A := lineCoord b x with hA
    have hxn : ‖x‖ < R := mem_ball_zero_iff.mp (hR (hp.1 hx))
    have hAabs : |A| < R := by
      refine lt_of_le_of_lt ?_ hxn
      cases b
      · exact Complex.abs_im_le_norm x
      · exact Complex.abs_re_le_norm x
    set k : ℤ := ⌊(A + η) / η⌋ + 1 with hkdef
    have h1 := Int.floor_le ((A + η) / η)
    have h2 := Int.lt_floor_add_one ((A + η) / η)
    have h3 : (⌊(A + η) / η⌋ : ℝ) * η ≤ A + η := by rwa [le_div_iff₀ hηpos] at h1
    have h4 : A + η < ((⌊(A + η) / η⌋ : ℝ) + 1) * η := by rwa [div_lt_iff₀ hηpos] at h2
    have hkc : (k : ℝ) = (⌊(A + η) / η⌋ : ℝ) + 1 := by rw [hkdef]; push_cast; ring
    have h5 : A + η < (k : ℝ) * η := by rw [hkc]; exact h4
    have h6 : (k : ℝ) * η ≤ A + 2 * η := by rw [hkc]; nlinarith
    have hRK := Int.le_ceil (R / η)
    have hRK' : R ≤ (⌈R / η⌉ : ℝ) * η := by rwa [div_le_iff₀ hηpos] at hRK
    have hKη : (K : ℝ) * η = (⌈R / η⌉ : ℝ) * η + 3 * η := by rw [hK]; push_cast; ring
    have hAb := abs_lt.mp hAabs
    have hkU : k ≤ K := by
      have : (k : ℝ) * η ≤ (K : ℝ) * η := by rw [hKη]; linarith [hAb.2]
      exact_mod_cast le_of_mul_le_mul_right this hηpos
    have hkL : -K ≤ k := by
      have : (-(K : ℝ)) * η ≤ (k : ℝ) * η := by
        have : (-(K : ℝ)) * η = -((K : ℝ) * η) := by ring
        rw [this, hKη]
        linarith [hAb.1]
      exact_mod_cast le_of_mul_le_mul_right this hηpos
    have hkey := hp.2 (b, (k : ℝ) * η) (hLs b k ⟨hkL, hkU⟩) x hx y hy (by simp only; linarith)
    simp only at hkey
    linarith
  have hre : |x.re - y.re| ≤ 3 * η := abs_le.mpr ⟨by
    have := hclose true x y hx hy
    simp only [lineCoord, ite_true] at this
    linarith, by
    have := hclose true y x hy hx
    simp only [lineCoord, ite_true] at this
    linarith⟩
  have him : |x.im - y.im| ≤ 3 * η := abs_le.mpr ⟨by
    have := hclose false x y hx hy
    simp only [lineCoord, Bool.false_eq_true, ite_false] at this
    linarith, by
    have := hclose false y x hy hx
    simp only [lineCoord, Bool.false_eq_true, ite_false] at this
    linarith⟩
  rw [dist_eq_norm]
  have hn := Complex.norm_le_abs_re_add_abs_im (x - y)
  simp only [Complex.sub_re, Complex.sub_im] at hn
  rw [hη] at hre him
  linarith

end PaperLib.GraphMinor.Surface

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/DomainPair.lean#L22
namespace PaperLib.GraphMinor.Surface

open Set Topology Metric


/-- `h` and `k` are inverse homeomorphisms between `F` and `F'`. -/
def BdMatch (F F' : Set ℂ) (h k : ℂ → ℂ) : Prop :=
  MapsTo h F F' ∧ MapsTo k F' F ∧ LeftInvOn k h F ∧ RightInvOn k h F' ∧
    ContinuousOn h F ∧ ContinuousOn k F'

theorem BdMatch.symm {F F' : Set ℂ} {h k : ℂ → ℂ} (m : BdMatch F F' h k) : BdMatch F' F k h :=
  ⟨m.2.1, m.1, m.2.2.2.1, m.2.2.1, m.2.2.2.2.2, m.2.2.2.2.1⟩

theorem BdMatch.congr {F F' : Set ℂ} {h k h' k' : ℂ → ℂ} (m : BdMatch F F' h k) (e : EqOn h' h F)
    (e' : EqOn k' k F') : BdMatch F F' h' k' := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := m
  refine ⟨fun x hx => e hx ▸ m1 hx, fun x hx => e' hx ▸ m2 hx, ?_, ?_, m5.congr e, m6.congr e'⟩
  · intro x hx
    show k' (h' x) = x
    rw [e hx, e' (m1 hx)]
    exact m3 hx
  · intro x hx
    show h' (k' x) = x
    rw [e' hx, e (m2 hx)]
    exact m4 hx

/-- An injective path has a continuous inverse on its range. -/
theorem IsArcMap.exists_inv {e : unitInterval → ℂ} (he : IsArcMap e) :
    ∃ ι : ℂ → unitInterval, (∀ t, ι (e t) = t) ∧ ContinuousOn ι (range e) := by
  classical
  have hemb := (he.1.isClosedEmbedding he.2).isEmbedding
  let E := hemb.toHomeomorph
  refine ⟨fun z => if hz : z ∈ range e then E.symm ⟨z, hz⟩ else 0, fun t => ?_, ?_⟩
  · have hm : e t ∈ range e := ⟨t, rfl⟩
    simp only [hm, dite_true]
    exact E.symm_apply_apply t
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (range e).domRestrict (fun z => if hz : z ∈ range e then E.symm ⟨z, hz⟩ else 0) =
        fun z : range e => E.symm z := by
      ext z
      simp [Set.domRestrict, z.2]
    rw [this]
    exact E.symm.continuous

/-- Two arcs with values prescribed along them give a homeomorphism of their unions. -/
theorem bdMatch_of_arcs {c e c' e' : unitInterval → ℂ} (hc : IsArcMap c) (he : IsArcMap e) (hc' : IsArcMap c')
    (he' : IsArcMap e') {h k : ℂ → ℂ} (h1 : ∀ s, h (c s) = c' s) (h2 : ∀ s, h (e s) = e' s)
    (k1 : ∀ s, k (c' s) = c s) (k2 : ∀ s, k (e' s) = e s) :
    BdMatch (range c ∪ range e) (range c' ∪ range e') h k := by
  have hclosed : ∀ {d : unitInterval → ℂ}, IsArcMap d → IsClosed (range d) := fun hd =>
    (isCompact_range hd.1).isClosed
  have hcont : ∀ {d d' : unitInterval → ℂ} {f : ℂ → ℂ}, IsArcMap d → IsArcMap d' → (∀ s, f (d s) = d' s) →
      ContinuousOn f (range d) := by
    intro d d' f hd hd' hf
    obtain ⟨ι, hι, hιc⟩ := hd.exists_inv
    refine (hd'.1.comp_continuousOn hιc).congr ?_
    rintro _ ⟨s, rfl⟩
    change f (d s) = d' (ι (d s))
    rw [hι, hf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl ⟨s, (h1 s).symm⟩
    · exact Or.inr ⟨s, (h2 s).symm⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl ⟨s, (k1 s).symm⟩
    · exact Or.inr ⟨s, (k2 s).symm⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · show k (h (c s)) = c s
      rw [h1, k1]
    · show k (h (e s)) = e s
      rw [h2, k2]
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · show h (k (c' s)) = c' s
      rw [k1, h1]
    · show h (k (e' s)) = e' s
      rw [k2, h2]
  · exact (hcont hc hc' h1).union_of_isClosed (hcont he he' h2) (hclosed hc) (hclosed he)
  · exact (hcont hc' hc k1).union_of_isClosed (hcont he' he k2) (hclosed hc') (hclosed he')

/-- The state of the construction, for fixed outer curves and boundary maps. -/
structure IsPairing (F₀ F₀' : Set ℂ) (h₀ k₀ : ℂ → ℂ) (S : Set (Set ℂ × Set ℂ)) (h k : ℂ → ℂ) :
    Prop where
  fin : S.Finite
  oarc : ∀ q ∈ S, Nonempty (Circle ≃ₜ q.1)
  oarc' : ∀ q ∈ S, Nonempty (Circle ≃ₜ q.2)
  bd : ∀ q ∈ S, BdMatch q.1 q.2 h k
  cov : ⋃ q ∈ S, closedInner q.1 = closedInner F₀
  cov' : ⋃ q ∈ S, closedInner q.2 = closedInner F₀'
  meet : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → closedInner q.1 ∩ closedInner q'.1 ⊆ q.1 ∩ q'.1
  meet' : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → closedInner q.2 ∩ closedInner q'.2 ⊆ q.2 ∩ q'.2
  top : ∀ q ∈ S, closedInner q.1 ∩ F₀ ⊆ q.1
  top' : ∀ q ∈ S, closedInner q.2 ∩ F₀' ⊆ q.2
  ext : EqOn h h₀ F₀
  ext' : EqOn k k₀ F₀'

variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ} {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}

/-- The state seen from the other side. -/
theorem IsPairing.swap (P : IsPairing F₀ F₀' h₀ k₀ S h k) :
    IsPairing F₀' F₀ k₀ h₀ (Prod.swap '' S) k h := by
  refine ⟨P.fin.image _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, P.ext', P.ext⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact P.oarc' q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact P.oarc q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact (P.bd q hq).symm
  · rw [biUnion_image]
    exact P.cov'
  · rw [biUnion_image]
    exact P.cov
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    exact P.meet' q hq q' hq' fun e => hne (e ▸ rfl)
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    exact P.meet q hq q' hq' fun e => hne (e ▸ rfl)
  · rintro _ ⟨q, hq, rfl⟩
    exact P.top' q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact P.top q hq

/-- The closed domain of a side of a cut lies in the closed domain, and the sides fill it. -/
theorem IsCut.closedInner_facts {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e)
    (J : IsJordanParts F) :
    closedInner (side a e) ∪ closedInner (side b e) = closedInner F ∧
    closedInner (side a e) ⊆ closedInner F ∧ closedInner (side b e) ⊆ closedInner F ∧
    closedInner (side a e) ∩ closedInner (side b e) ⊆ range e ∧
    closedInner (side a e) ∩ F ⊆ range a ∧ closedInner (side b e) ∩ F ⊆ range b := by
  have T := c.isTheta J
  have hrange : range e ⊆ closedInner F := by
    rintro _ ⟨t, rfl⟩
    by_cases h0 : t = 0
    · exact Or.inr (by rw [h0, ← c.a_zero]; exact c.a_mem 0)
    · by_cases h1 : t = 1
      · exact Or.inr (by rw [h1, ← c.a_one]; exact c.a_mem 1)
      · exact Or.inl (c.inside t h0 h1)
  have hsub : ∀ {d : unitInterval → ℂ}, (range d ⊆ F) → inner (side d e) ⊆ inner F →
      closedInner (side d e) ⊆ closedInner F := by
    intro d hd hin z hz
    rcases hz with hz | hz | hz
    · exact Or.inl (hin hz)
    · exact Or.inr (hd hz)
    · exact hrange hz
  have ha : range a ⊆ F := by rintro _ ⟨s, rfl⟩; exact c.a_mem s
  have hb : range b ⊆ F := by rintro _ ⟨s, rfl⟩; exact c.b_mem s
  have h1 := hsub ha T.inner_subset₁
  have h2 := hsub hb T.symm.inner_subset₁
  have hnotF : ∀ {d : unitInterval → ℂ} {z : ℂ}, z ∈ closedInner (side d e) → z ∈ F → z ∉ inner (side d e) →
      z ∈ range d ∨ z ∈ range e := fun hz _ hn => hz.resolve_left hn
  refine ⟨?_, h1, h2, ?_, ?_, ?_⟩
  · refine Subset.antisymm (union_subset h1 h2) ?_
    intro z hz
    by_cases hze : z ∈ range e
    · exact Or.inl (Or.inr (Or.inr hze))
    rcases hz with hz | hz
    · have hmem : z ∈ inner F \ range e := ⟨hz, hze⟩
      rw [T.inner_sdiff] at hmem
      rcases hmem with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')
    · rw [← c.union] at hz
      rcases hz with h' | h'
      · exact Or.inl (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inl h'))
  · rintro z ⟨hz1, hz2⟩
    rcases hz1 with hz1 | hz1 | hz1
    · rcases hz2 with hz2 | hz2 | hz2
      · exact absurd hz2 (Set.disjoint_left.mp T.disjoint_inner hz1)
      · exact absurd (hb hz2) (Set.disjoint_left.mp T.inner_disjoint_F hz1)
      · exact absurd (Or.inr hz2) hz1.1
    · rcases hz2 with hz2 | hz2 | hz2
      · exact absurd (ha hz1) (Set.disjoint_left.mp T.symm.inner_disjoint_F hz2)
      · rcases c.meet _ _ (show a (Classical.choose hz1) = b (Classical.choose hz2) by
          rw [Classical.choose_spec hz1, Classical.choose_spec hz2]) with ⟨h3, -⟩ | ⟨h3, -⟩
        · refine ⟨0, ?_⟩
          rw [← c.a_zero, ← h3, Classical.choose_spec hz1]
        · refine ⟨1, ?_⟩
          rw [← c.a_one, ← h3, Classical.choose_spec hz1]
      · exact hz2
    · exact hz1
  · rintro z ⟨hz1, hzF⟩
    rcases hz1 with hz1 | hz1 | hz1
    · exact absurd hzF (Set.disjoint_left.mp T.inner_disjoint_F hz1)
    · exact hz1
    · obtain ⟨t, rfl⟩ := hz1
      by_cases h0 : t = 0
      · exact ⟨0, by rw [h0, c.a_zero]⟩
      · by_cases h3 : t = 1
        · exact ⟨1, by rw [h3, c.a_one]⟩
        · exact absurd hzF (c.e_notMem h0 h3)
  · rintro z ⟨hz1, hzF⟩
    rcases hz1 with hz1 | hz1 | hz1
    · exact absurd hzF (Set.disjoint_left.mp T.symm.inner_disjoint_F hz1)
    · exact hz1
    · obtain ⟨t, rfl⟩ := hz1
      by_cases h0 : t = 0
      · exact ⟨0, by rw [h0, c.b_zero]⟩
      · by_cases h3 : t = 1
        · exact ⟨1, by rw [h3, c.b_one]⟩
        · exact absurd hzF (c.e_notMem h0 h3)

/-- The side of a cut meets an outside set only on the side. -/
theorem IsCut.meet_side {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) (J : IsJordanParts F)
    {G : Set ℂ} (hG : closedInner F ∩ closedInner G ⊆ F ∩ G) :
    closedInner (side a e) ∩ closedInner G ⊆ side a e ∩ G := by
  obtain ⟨-, h1, -, -, h5, -⟩ := c.closedInner_facts J
  rintro z ⟨hz1, hz2⟩
  have hz := hG ⟨h1 hz1, hz2⟩
  exact ⟨Or.inl (h5 ⟨hz1, hz.1⟩), hz.2⟩

theorem IsCut.meet_sides {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) (J : IsJordanParts F) :
    closedInner (side a e) ∩ closedInner (side b e) ⊆ side a e ∩ side b e := by
  obtain ⟨-, -, -, h4, -, -⟩ := c.closedInner_facts J
  exact fun z hz => ⟨Or.inr (h4 hz), Or.inr (h4 hz)⟩

theorem IsCut.mem_range_of_mem {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) {z : ℂ} (hz : z ∈ F)
    (he : z ∈ range e) : z = e 0 ∨ z = e 1 := by
  obtain ⟨t, rfl⟩ := he
  by_cases h0 : t = 0
  · left
    rw [h0]
  · by_cases h1 : t = 1
    · right
      rw [h1]
    · exact absurd hz (c.e_notMem h0 h1)

/-- The cut of one pair of a state, in terms of the maps. -/
theorem IsPairing.cut (P : IsPairing F₀ F₀' h₀ k₀ S h k) {F F' : Set ℂ} (hq : (F, F') ∈ S)
    {a b e : unitInterval → ℂ} (c : IsCut F a b e) :
    ∃ (e' : unitInterval → ℂ) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀
      (insert (side a e, side (h ∘ a) e') (insert (side b e, side (h ∘ b) e') (S \ {(F, F')})))
      h' k' ∧
      closedInner (side (h ∘ a) e') ⊆ closedInner F' ∧ closedInner (side (h ∘ b) e') ⊆
          closedInner F' ∧
      (side a e, side (h ∘ a) e') ≠ (side b e, side (h ∘ b) e') ∧
      (side a e, side (h ∘ a) e') ∉ S \ {(F, F')} ∧ (side b e, side (h ∘ b) e') ∉ S \ {(F, F')} :=
          by
  classical
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := P.bd _ hq
  obtain ⟨φ⟩ := P.oarc _ hq
  obtain ⟨φ'⟩ := P.oarc' _ hq
  simp only at m1 m2 m3 m4 m5 m6 φ φ'
  have J := isJordanParts φ
  have J' := isJordanParts φ'
  have harc : ∀ {d : unitInterval → ℂ}, IsArcMap d → (∀ s, d s ∈ F) → IsArcMap (h ∘ d) := by
    intro d hd hmem
    refine ⟨m5.comp_continuous hd.1 hmem, fun s s' he => hd.2 ?_⟩
    have := congrArg k he
    simp only [Function.comp] at this
    rwa [m3 (hmem s), m3 (hmem s')] at this
  have hae : ∀ s, a s ∈ F := c.a_mem
  have hbe : ∀ s, b s ∈ F := c.b_mem
  have he0 : e 0 ∈ F := c.a_zero ▸ hae 0
  have he1 : e 1 ∈ F := c.a_one ▸ hae 1
  have hne' : h (e 0) ≠ h (e 1) := fun he => c.ne (by
    have := congrArg k he
    rwa [m3 he0, m3 he1] at this)
  obtain ⟨x', hx'⟩ := J'.isConnected_inner.nonempty
  have hx'F : x' ∉ F' := hx'.1
  obtain ⟨e', he'c, he'i, he'0, he'1, he'in⟩ := exists_crossCut φ' hx'F (m1 he0) (m1 he1) hne'
  have he'inner : ∀ t, t ≠ 0 → t ≠ 1 → e' t ∈ inner F' := fun t h0 h1 =>
    J'.subset_inner isPreconnected_connectedComponentIn
      (Set.disjoint_left.mpr fun z hz hzF => connectedComponentIn_subset F'ᶜ x' hz hzF)
      ⟨x', mem_connectedComponentIn hx'F, hx'⟩ (he'in t h0 h1)
  have he'arc : IsArcMap e' := ⟨he'c, he'i⟩
  have c' : IsCut F' (h ∘ a) (h ∘ b) e' := by
    refine ⟨harc c.arc_a hae, harc c.arc_b hbe, he'arc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, he'inner⟩
    · simp only [Function.comp, c.a_zero, he'0]
    · simp only [Function.comp, c.a_one, he'1]
    · simp only [Function.comp, c.b_zero, he'0]
    · simp only [Function.comp, c.b_one, he'1]
    · rw [he'0, he'1]
      exact hne'
    · ext w
      constructor
      · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
        · exact m1 (hae s)
        · exact m1 (hbe s)
      · intro hw
        have hkw : k w ∈ F := m2 hw
        rw [← c.union] at hkw
        rcases hkw with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact Or.inl ⟨s, by simp only [Function.comp, hs]; exact m4 hw⟩
        · exact Or.inr ⟨s, by simp only [Function.comp, hs]; exact m4 hw⟩
    · intro s t hst
      refine c.meet s t ?_
      have := congrArg k hst
      simp only [Function.comp] at this
      rwa [m3 (hae s), m3 (hbe t)] at this
  obtain ⟨ι, hι, -⟩ := c.arc_e.exists_inv
  obtain ⟨ι', hι', -⟩ := he'arc.exists_inv
  let H : ℂ → ℂ := fun z => if z ∈ range e then e' (ι z) else h z
  let K : ℂ → ℂ := fun w => if w ∈ range e' then e (ι' w) else k w
  have Hrange : ∀ t, H (e t) = e' t := fun t => by
    have : e t ∈ range e := ⟨t, rfl⟩
    simp only [H, this, ite_true, hι]
  have Krange : ∀ t, K (e' t) = e t := fun t => by
    have : e' t ∈ range e' := ⟨t, rfl⟩
    simp only [K, this, ite_true, hι']
  have HF : EqOn H h F := by
    intro z hz
    by_cases hze : z ∈ range e
    · rcases c.mem_range_of_mem hz hze with rfl | rfl
      · rw [Hrange, he'0]
      · rw [Hrange, he'1]
    · simp only [H, hze, ite_false]
  have KF : EqOn K k F' := by
    intro w hw
    by_cases hwe : w ∈ range e'
    · rcases c'.mem_range_of_mem hw hwe with rfl | rfl
      · rw [Krange, he'0, m3 he0]
      · rw [Krange, he'1, m3 he1]
    · simp only [K, hwe, ite_false]
  have hbdside : ∀ {d d' : unitInterval → ℂ}, IsArcMap d → (∀ s, d s ∈ F) → d' = h ∘ d →
      BdMatch (side d e) (side d' e') H K := by
    rintro d _ hd hmem rfl
    refine bdMatch_of_arcs hd c.arc_e (harc hd hmem) he'arc (fun s => HF (hmem s)) Hrange
      (fun s => ?_) Krange
    change K (h (d s)) = d s
    rw [KF (m1 (hmem s))]
    exact m3 (hmem s)
  have hrangesub : range e ⊆ closedInner F := by
    obtain ⟨-, h1, -, -, -, -⟩ := c.closedInner_facts J
    exact fun z hz => h1 (Or.inr (Or.inr hz))
  have hrangesub' : range e' ⊆ closedInner F' := by
    obtain ⟨-, h1, -, -, -, -⟩ := c'.closedInner_facts J'
    exact fun z hz => h1 (Or.inr (Or.inr hz))
  have hother : ∀ {G : Set ℂ}, closedInner F ∩ G ⊆ F → EqOn H h G := by
    intro G hG z hz
    by_cases hze : z ∈ range e
    · exact HF (hG ⟨hrangesub hze, hz⟩)
    · simp only [H, hze, ite_false]
  have hother' : ∀ {G : Set ℂ}, closedInner F' ∩ G ⊆ F' → EqOn K k G := by
    intro G hG z hz
    by_cases hze : z ∈ range e'
    · exact KF (hG ⟨hrangesub' hze, hz⟩)
    · simp only [K, hze, ite_false]
  have hp1 : (F, F').1 = F := rfl
  have hsubq : ∀ q ∈ S \ {(F, F')}, closedInner F ∩ closedInner q.1 ⊆ F ∩ q.1 ∧
      closedInner F' ∩ closedInner q.2 ⊆ F' ∩ q.2 := by
    rintro q ⟨hqS, hne⟩
    have hne' : (F, F') ≠ q := fun he => hne he.symm
    exact ⟨P.meet _ hq q hqS hne', P.meet' _ hq q hqS hne'⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := c.closedInner_facts J
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := c'.closedInner_facts J'
  have T := c.isTheta J
  obtain ⟨z₁, hz₁⟩ := T.parts₁.isConnected_inner.nonempty
  obtain ⟨z₂, hz₂⟩ := T.parts₂.isConnected_inner.nonempty
  refine ⟨e', H, K, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, g2, g3, ?_, ?_, ?_⟩
  · exact ((P.fin.subset sdiff_subset).insert _).insert _
  · rintro q (rfl | rfl | hq')
    · exact c.oArc_side
    · exact c.symm.oArc_side
    · exact P.oarc q hq'.1
  · rintro q (rfl | rfl | hq')
    · exact c'.oArc_side
    · exact c'.symm.oArc_side
    · exact P.oarc' q hq'.1
  · rintro q (rfl | rfl | hq')
    · exact hbdside c.arc_a hae rfl
    · exact hbdside c.arc_b hbe rfl
    · have hs := hsubq q hq'
      have hz1 : ∀ {G : Set ℂ} {Z : Set ℂ}, closedInner F ∩ closedInner Z ⊆ F ∩ Z → G ⊆ Z →
          closedInner F ∩ G ⊆ F := by
        intro G Z h1 h2 z hz
        exact (h1 ⟨hz.1, Or.inr (h2 hz.2)⟩).1
      have h3 : closedInner F ∩ q.1 ⊆ F := fun z hz => (hs.1 ⟨hz.1, Or.inr hz.2⟩).1
      have h4 : closedInner F' ∩ q.2 ⊆ F' := fun z hz => (hs.2 ⟨hz.1, Or.inr hz.2⟩).1
      exact (P.bd q hq'.1).congr (hother h3) (hother' h4)
  · refine Subset.antisymm ?_ ?_
    · refine iUnion₂_subset ?_
      rintro q (rfl | rfl | hq')
      · exact f2.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov.subset)
      · exact f3.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov.subset)
      · exact (subset_iUnion₂_of_subset q hq'.1 Subset.rfl).trans P.cov.subset
    · rw [← P.cov]
      refine iUnion₂_subset fun q hqS => ?_
      by_cases heq : q = (F, F')
      · subst heq
        intro z hz
        have hz' : z ∈ closedInner (side a e) ∪ closedInner (side b e) := f1 ▸ hz
        rcases hz' with h' | h'
        · exact mem_iUnion₂.mpr ⟨_, Or.inl rfl, h'⟩
        · exact mem_iUnion₂.mpr ⟨_, Or.inr (Or.inl rfl), h'⟩
      · exact subset_iUnion₂_of_subset q (Or.inr (Or.inr ⟨hqS, heq⟩)) Subset.rfl
  · refine Subset.antisymm ?_ ?_
    · refine iUnion₂_subset ?_
      rintro q (rfl | rfl | hq')
      · exact g2.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov'.subset)
      · exact g3.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov'.subset)
      · exact (subset_iUnion₂_of_subset q hq'.1 Subset.rfl).trans P.cov'.subset
    · rw [← P.cov']
      refine iUnion₂_subset fun q hqS => ?_
      by_cases heq : q = (F, F')
      · subst heq
        intro z hz
        have hz' : z ∈ closedInner (side (h ∘ a) e') ∪ closedInner (side (h ∘ b) e') := g1 ▸ hz
        rcases hz' with h' | h'
        · exact mem_iUnion₂.mpr ⟨_, Or.inl rfl, h'⟩
        · exact mem_iUnion₂.mpr ⟨_, Or.inr (Or.inl rfl), h'⟩
      · exact subset_iUnion₂_of_subset q (Or.inr (Or.inr ⟨hqS, heq⟩)) Subset.rfl
  · rintro q (rfl | rfl | hq1) q' (rfl | rfl | hq2) hne
    · exact absurd rfl hne
    · exact c.meet_sides J
    · exact c.meet_side J (hsubq _ hq2).1
    · rw [inter_comm, inter_comm (side b e)]
      exact c.meet_sides J
    · exact absurd rfl hne
    · exact c.symm.meet_side J (hsubq _ hq2).1
    · rw [inter_comm, inter_comm q.1]
      exact c.meet_side J (hsubq _ hq1).1
    · rw [inter_comm, inter_comm q.1]
      exact c.symm.meet_side J (hsubq _ hq1).1
    · exact P.meet q hq1.1 q' hq2.1 hne
  · rintro q (rfl | rfl | hq1) q' (rfl | rfl | hq2) hne
    · exact absurd rfl hne
    · exact c'.meet_sides J'
    · exact c'.meet_side J' (hsubq _ hq2).2
    · rw [inter_comm, inter_comm (side (h ∘ b) e')]
      exact c'.meet_sides J'
    · exact absurd rfl hne
    · exact c'.symm.meet_side J' (hsubq _ hq2).2
    · rw [inter_comm, inter_comm q.2]
      exact c'.meet_side J' (hsubq _ hq1).2
    · rw [inter_comm, inter_comm q.2]
      exact c'.symm.meet_side J' (hsubq _ hq1).2
    · exact P.meet' q hq1.1 q' hq2.1 hne
  · rintro q (rfl | rfl | hq') z ⟨hz1, hz2⟩
    · exact Or.inl (f5 ⟨hz1, P.top _ hq ⟨f2 hz1, hz2⟩⟩)
    · exact Or.inl (f6 ⟨hz1, P.top _ hq ⟨f3 hz1, hz2⟩⟩)
    · exact P.top q hq'.1 ⟨hz1, hz2⟩
  · rintro q (rfl | rfl | hq') z ⟨hz1, hz2⟩
    · exact Or.inl (g5 ⟨hz1, P.top' _ hq ⟨g2 hz1, hz2⟩⟩)
    · exact Or.inl (g6 ⟨hz1, P.top' _ hq ⟨g3 hz1, hz2⟩⟩)
    · exact P.top' q hq'.1 ⟨hz1, hz2⟩
  · refine (hother fun z hz => ?_).trans P.ext
    exact P.top _ hq ⟨hz.1, hz.2⟩
  · refine (hother' fun z hz => ?_).trans P.ext'
    exact P.top' _ hq ⟨hz.1, hz.2⟩
  · intro he
    have h1 : side a e = side b e := congrArg Prod.fst he
    have hin : z₁ ∈ inner (side b e) := h1 ▸ hz₁
    exact Set.disjoint_left.mp T.disjoint_inner hz₁ hin
  · rintro ⟨hqS, hne⟩
    have hs := hsubq _ ⟨hqS, hne⟩
    have hz := hs.1 ⟨f2 (Or.inl hz₁), Or.inl hz₁⟩
    exact Set.disjoint_left.mp T.inner_disjoint_F hz₁ hz.1
  · rintro ⟨hqS, hne⟩
    have hs := hsubq _ ⟨hqS, hne⟩
    have hz := hs.1 ⟨f3 (Or.inl hz₂), Or.inl hz₂⟩
    exact Set.disjoint_left.mp T.symm.inner_disjoint_F hz₂ hz.1

end PaperLib.GraphMinor.Surface

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/DomainHomeo.lean#L27
namespace PaperLib.GraphMinor.Surface

open Set Topology Metric

variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ}

/-- Each pair of `S'` lies in a pair of `S`. -/
def Refines (S' S : Set (Set ℂ × Set ℂ)) : Prop :=
  ∀ q ∈ S', ∃ r ∈ S, closedInner q.1 ⊆ closedInner r.1 ∧ closedInner q.2 ⊆ closedInner r.2

theorem Refines.trans {S₁ S₂ S₃ : Set (Set ℂ × Set ℂ)} (h : Refines S₁ S₂) (h' : Refines S₂ S₃) :
    Refines S₁ S₃ := by
  intro q hq
  obtain ⟨r, hr, h1, h2⟩ := h q hq
  obtain ⟨s, hs, h3, h4⟩ := h' r hr
  exact ⟨s, hs, h1.trans h3, h2.trans h4⟩

theorem Refines.refl (S : Set (Set ℂ × Set ℂ)) : Refines S S :=
  fun q hq => ⟨q, hq, Subset.rfl, Subset.rfl⟩

theorem Refines.swap {S' S : Set (Set ℂ × Set ℂ)} (h : Refines S' S) :
    Refines (Prod.swap '' S') (Prod.swap '' S) := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨r, hr, h1, h2⟩ := h q hq
  exact ⟨_, ⟨r, hr, rfl⟩, h2, h1⟩

/-- Following a tree of cuts from one pair of a state. -/
theorem IsPairing.refine {P : Set ℂ → Prop} {F : Set ℂ} (ht : CutTree P F) :
    ∀ {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}, IsPairing F₀ F₀' h₀ k₀ S h k → ∀ {F' : Set ℂ},
      (F, F') ∈ S → ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
        (∀ q ∈ S, q ≠ (F, F') → q ∈ S') ∧
        ∀ q ∈ S', (q ∈ S ∧ q ≠ (F, F')) ∨
          (P (inner q.1) ∧ closedInner q.1 ⊆ closedInner F ∧ closedInner q.2 ⊆ closedInner F') := by
  induction ht with
  | @leaf F hp =>
    intro S h k P' F' hq
    refine ⟨S, h, k, P', fun q hq' _ => hq', fun q hq' => ?_⟩
    by_cases he : q = (F, F')
    · subst he
      exact Or.inr ⟨hp, Subset.rfl, Subset.rfl⟩
    · exact Or.inl ⟨hq', he⟩
  | @node F a b e c _ _ ih₁ ih₂ =>
    intro S h k P' F' hq
    obtain ⟨φ⟩ := P'.oarc _ hq
    have J := isJordanParts φ
    obtain ⟨e', h₁, k₁, P₁, g2, g3, hne, hn1, hn2⟩ := P'.cut hq c
    obtain ⟨-, f2, f3, -, -, -⟩ := c.closedInner_facts J
    obtain ⟨S₂, h₂, k₂, P₂, h21, h22⟩ := ih₁ P₁ (Or.inl rfl)
    have hb₂ : (side b e, side (h ∘ b) e') ∈ S₂ := h21 _ (Or.inr (Or.inl rfl)) (Ne.symm hne)
    obtain ⟨S₃, h₃, k₃, P₃, h31, h32⟩ := ih₂ P₂ hb₂
    refine ⟨S₃, h₃, k₃, P₃, ?_, ?_⟩
    · intro q hqS hqne
      have hq1 : q ∈ S \ {(F, F')} := ⟨hqS, hqne⟩
      refine h31 q (h21 q (Or.inr (Or.inr hq1)) fun he => hn1 (he ▸ hq1)) fun he => hn2 (he ▸ hq1)
    · intro q hqS
      rcases h32 q hqS with ⟨hq2, hne2⟩ | ⟨hp, h1, h2⟩
      · rcases h22 q hq2 with ⟨hq1, hne1⟩ | ⟨hp, h1, h2⟩
        · rcases hq1 with he | he | he
          · exact absurd he hne1
          · exact absurd he hne2
          · exact Or.inl he
        · exact Or.inr ⟨hp, h1.trans f2, h2.trans g2⟩
      · exact Or.inr ⟨hp, h1.trans f3, h2.trans g3⟩

/-- All left domains of a finite part of a state can be made small. -/
private theorem IsPairing.make_small_aux {ε : ℝ} (hε : 0 < ε) {T : Set (Set ℂ × Set ℂ)}
    (hT : T.Finite) : ∀ {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}, IsPairing F₀ F₀' h₀ k₀ S h k →
      T ⊆ S → ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
        Refines S' S ∧ ∀ q ∈ S', q ∈ S \ T ∨ ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := by
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    intro S h k P _
    exact ⟨S, h, k, P, Refines.refl S, fun q hq => Or.inl ⟨hq, fun h => h⟩⟩
  | @insert p T hpT _ ih =>
    intro S h k P hsub
    have hpS : p ∈ S := hsub (mem_insert _ _)
    have hpS' : (p.1, p.2) ∈ S := hpS
    obtain ⟨S₁, h₁, k₁, P₁, h1, h2⟩ := P.refine (cutTree_small (P.oarc p hpS) hε) hpS'
    have hTS₁ : T ⊆ S₁ := fun q hq => h1 q (hsub (mem_insert_of_mem _ hq))
      (fun he => hpT (by
        have he' : q = p := he
        exact he' ▸ hq))
    obtain ⟨S₂, h₂, k₂, P₂, h3, h4⟩ := ih P₁ hTS₁
    refine ⟨S₂, h₂, k₂, P₂, h3.trans ?_, fun q hq => ?_⟩
    · intro q hq
      rcases h2 q hq with ⟨hqS, -⟩ | ⟨-, h5, h6⟩
      · exact ⟨q, hqS, Subset.rfl, Subset.rfl⟩
      · exact ⟨p, hpS, h5, h6⟩
    · rcases h4 q hq with ⟨hq1, hq2⟩ | hsm
      · rcases h2 q hq1 with ⟨hqS, hne⟩ | ⟨hp, -, -⟩
        · left
          refine ⟨hqS, ?_⟩
          rintro (he | he)
          · exact hne he
          · exact hq2 he
        · exact Or.inr hp
      · exact Or.inr hsm

/-- Two points of the closure of a set of small diameter are close. -/
private theorem dist_le_of_closure {U : Set ℂ} {ε : ℝ} (hU : ∀ x ∈ U, ∀ y ∈ U, dist x y < ε)
    {x y : ℂ} (hx : x ∈ closure U) (hy : y ∈ closure U) : dist x y ≤ ε := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨x', hx', h1⟩ := Metric.mem_closure_iff.mp hx (η / 2) (half_pos hη)
  obtain ⟨y', hy', h2⟩ := Metric.mem_closure_iff.mp hy (η / 2) (half_pos hη)
  have h3 := hU x' hx' y' hy'
  have h4 := dist_triangle x x' y
  have h5 := dist_triangle x' y' y
  rw [dist_comm y' y] at h5
  linarith

/-- The diameters of the domains of a state are at most `ε`. -/
def Mesh (ε : ℝ) (S : Set (Set ℂ × Set ℂ)) : Prop :=
  ∀ q ∈ S, (∀ x ∈ closedInner q.1, ∀ y ∈ closedInner q.1, dist x y ≤ ε) ∧
    ∀ x ∈ closedInner q.2, ∀ y ∈ closedInner q.2, dist x y ≤ ε

/-- A state can be refined to one of mesh at most `ε`. -/
theorem IsPairing.exists_mesh {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
      Refines S' S ∧ Mesh ε S' := by
  have hsmall : ∀ {G : Set ℂ}, Nonempty (Circle ≃ₜ G) →
      (∀ x ∈ inner G, ∀ y ∈ inner G, dist x y < ε) →
      ∀ x ∈ closedInner G, ∀ y ∈ closedInner G, dist x y ≤ ε := by
    rintro G ⟨φ⟩ hs x hx y hy
    have h1 : closedInner G = closure (inner G) := (isJordanParts φ).closure_inner.symm
    rw [h1] at hx hy
    exact dist_le_of_closure hs hx hy
  obtain ⟨S₁, h₁, k₁, P₁, r1, s1⟩ := P.make_small_aux hε P.fin Subset.rfl
  have hs1 : ∀ q ∈ S₁, ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := fun q hq => by
    rcases s1 q hq with h' | h'
    · exact absurd h'.1 h'.2
    · exact h'
  obtain ⟨S₂, h₂, k₂, P₂, r2, s2⟩ := P₁.swap.make_small_aux hε P₁.swap.fin Subset.rfl
  have hs2 : ∀ q ∈ S₂, ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := fun q hq => by
    rcases s2 q hq with h' | h'
    · exact absurd h'.1 h'.2
    · exact h'
  have P₃ := P₂.swap
  refine ⟨Prod.swap '' S₂, k₂, h₂, P₃, ?_, ?_⟩
  · refine Refines.trans ?_ r1
    have hsw := r2.swap
    rwa [image_image, show (fun x : Set ℂ × Set ℂ => Prod.swap (Prod.swap x)) = id from
      funext Prod.swap_swap, image_id] at hsw
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨?_, hsmall (P₂.oarc q hq) (hs2 q hq)⟩
    obtain ⟨r, ⟨r', hr', rfl⟩, h3, h4⟩ := r2 q hq
    exact fun x hx y hy => hsmall (P₁.oarc r' hr') (hs1 r' hr') x (h4 hx) y (h4 hy)

/-- The relation of a state. -/
def stateRel (S : Set (Set ℂ × Set ℂ)) : Set (ℂ × ℂ) :=
  ⋃ q ∈ S, closedInner q.1 ×ˢ closedInner q.2

/-- Two partners of one point are close. -/
theorem IsPairing.dist_le {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {ε : ℝ} (hm : Mesh ε S) {x y y' : ℂ}
    (hy : (x, y) ∈ stateRel S) (hy' : (x, y') ∈ stateRel S) : dist y y' ≤ 2 * ε := by
  obtain ⟨q, hq, hxy⟩ := mem_iUnion₂.mp hy
  obtain ⟨q', hq', hxy'⟩ := mem_iUnion₂.mp hy'
  have hε : 0 ≤ ε := by
    have := (hm q hq).2 y hxy.2 y hxy.2
    rwa [dist_self] at this
  by_cases he : q = q'
  · subst he
    have := (hm q hq).2 y hxy.2 y' hxy'.2
    linarith
  · have hz := P.meet q hq q' hq' he ⟨hxy.1, hxy'.1⟩
    have h1 : h x ∈ q.2 := (P.bd q hq).1 hz.1
    have h2 : h x ∈ q'.2 := (P.bd q' hq').1 hz.2
    have h3 := (hm q hq).2 y hxy.2 (h x) (Or.inr h1)
    have h4 := (hm q' hq').2 (h x) (Or.inr h2) y' hxy'.2
    have h5 := dist_triangle y (h x) y'
    linarith

theorem stateRel_swap {S : Set (Set ℂ × Set ℂ)} {x y : ℂ} :
    (x, y) ∈ stateRel S ↔ (y, x) ∈ stateRel (Prod.swap '' S) := by
  constructor
  · intro hxy
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hxy
    exact mem_iUnion₂.mpr ⟨_, ⟨q, hq, rfl⟩, h1.2, h1.1⟩
  · intro hxy
    obtain ⟨_, ⟨q, hq, rfl⟩, h1⟩ := mem_iUnion₂.mp hxy
    exact mem_iUnion₂.mpr ⟨q, hq, h1.2, h1.1⟩

theorem Mesh.swap {ε : ℝ} {S : Set (Set ℂ × Set ℂ)} (h : Mesh ε S) : Mesh ε (Prod.swap '' S) := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨(h q hq).2, (h q hq).1⟩

private theorem IsPairing.exists_partner {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {x : ℂ} (hx : x ∈ closedInner F₀) :
    ∃ y, (x, y) ∈ stateRel S := by
  rw [← P.cov] at hx
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
  obtain ⟨φ⟩ := P.oarc' q hq
  obtain ⟨y, hy⟩ := (isJordanParts φ).isConnected_inner.nonempty
  exact ⟨y, mem_iUnion₂.mpr ⟨q, hq, hxq, Or.inl hy⟩⟩

private theorem isCompact_closedInner {G : Set ℂ} (hG : Nonempty (Circle ≃ₜ G)) :
    IsCompact (closedInner G) := by
  obtain ⟨φ⟩ := hG
  exact (isJordanParts φ).isCompact_closure_inner

private theorem IsPairing.isCompact_stateRel {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) : IsCompact (stateRel S) :=
  P.fin.isCompact_biUnion fun q hq =>
    (isCompact_closedInner (P.oarc q hq)).prod (isCompact_closedInner (P.oarc' q hq))

private theorem nested_inter {R : ℕ → Set (ℂ × ℂ)} (hanti : Antitone R)
    (hc : ∀ n, IsCompact (R n)) {A : Set (ℂ × ℂ)} (hA : IsClosed A)
    (hne : ∀ n, (R n ∩ A).Nonempty) : ((⋂ n, R n) ∩ A).Nonempty := by
  have h := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => R n ∩ A) (fun n => inter_subset_inter_left _ (hanti (Nat.le_succ n))) hne
    ((hc 0).inter_right hA) (fun n => (hc n).isClosed.inter hA)
  obtain ⟨z, hz⟩ := h
  exact ⟨z, mem_iInter.mpr fun n => (mem_iInter.mp hz n).1, (mem_iInter.mp hz 0).2⟩

/-- A sequence of states, each refining the last, with mesh tending to `0`. -/
private theorem exists_state_seq {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ (S : ℕ → Set (Set ℂ × Set ℂ)) (h k : ℕ → ℂ → ℂ),
      (∀ n, IsPairing F F' h₀ k₀ (S n) (h n) (k n)) ∧ (∀ n, Refines (S (n + 1)) (S n)) ∧
      ∀ n : ℕ, Mesh (1 / ((n : ℝ) + 1)) (S (n + 1)) := by
  classical
  have P₀ : IsPairing F F' h₀ k₀ {(F, F')} h₀ k₀ := by
    refine ⟨finite_singleton _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    · rintro _ rfl
      exact hF
    · rintro _ rfl
      exact hF'
    · rintro _ rfl
      exact m
    · simp
    · simp
    · rintro _ rfl _ rfl hne
      exact absurd rfl hne
    · rintro _ rfl _ rfl hne
      exact absurd rfl hne
    · rintro _ rfl z hz
      exact hz.2
    · rintro _ rfl z hz
      exact hz.2
  let St := {x : Set (Set ℂ × Set ℂ) × (ℂ → ℂ) × (ℂ → ℂ) // IsPairing F F' h₀ k₀ x.1 x.2.1 x.2.2}
  have hstep : ∀ (n : ℕ) (x : St), ∃ y : St, Refines y.1.1 x.1.1 ∧ Mesh (1 / ((n : ℝ) + 1)) y.1.1 :=
      by
    intro n x
    obtain ⟨S', h', k', P', r, hm⟩ := x.2.exists_mesh (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨⟨(S', h', k'), P'⟩, r, hm⟩
  choose next hnext1 hnext2 using hstep
  let X : ℕ → St := fun n => Nat.rec ⟨({(F, F')}, h₀, k₀), P₀⟩ next n
  have hXs : ∀ n, X (n + 1) = next n (X n) := fun n => rfl
  refine ⟨fun n => (X n).1.1, fun n => (X n).1.2.1, fun n => (X n).1.2.2, fun n => (X n).2,
    fun n => ?_, fun n => ?_⟩
  · change Refines (X (n + 1)).1.1 (X n).1.1
    rw [hXs]
    exact hnext1 n (X n)
  · change Mesh _ (X (n + 1)).1.1
    rw [hXs]
    exact hnext2 n (X n)

/-- **Extension to the closed domains.** Every homeomorphism between two `O`-arcs of the plane
extends to a homeomorphism between their closed domains. See the module docstring for the route. -/
theorem exists_homeomorph_closedInner {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ Ψ : closedInner F ≃ₜ closedInner F', ∀ x : closedInner F, x.1 ∈ F → (Ψ x).1 = h₀ x.1 := by
  classical
  obtain ⟨S, hs, ks, hP, hRef, hMesh⟩ := exists_state_seq hF hF' m
  let R : ℕ → Set (ℂ × ℂ) := fun n => stateRel (S n)
  have hRanti : Antitone R := antitone_nat_of_succ_le fun n z hz => by
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hz
    obtain ⟨r, hr, h2, h3⟩ := hRef n q hq
    exact mem_iUnion₂.mpr ⟨r, hr, h2 h1.1, h3 h1.2⟩
  have hRc : ∀ n, IsCompact (R n) := fun n => (hP n).isCompact_stateRel
  have hsub : ∀ n, ∀ z ∈ R n, z.1 ∈ closedInner F ∧ z.2 ∈ closedInner F' := by
    intro n z hz
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hz
    exact ⟨(hP n).cov ▸ mem_iUnion₂.mpr ⟨q, hq, h1.1⟩, (hP n).cov' ▸ mem_iUnion₂.mpr ⟨q, hq, h1.2⟩⟩
  set Rinf := ⋂ n, R n with hRinf
  have hRinfc : IsCompact Rinf :=
    (hRc 0).of_isClosed_subset (isClosed_iInter fun n => (hRc n).isClosed) (iInter_subset _ 0)
  have hmemR : ∀ {z}, z ∈ Rinf → ∀ n, z ∈ R n := fun hz n => mem_iInter.mp hz n
  have hsmall : ∀ {a b : ℂ}, (∀ n : ℕ, dist a b ≤ 2 * (1 / ((n : ℝ) + 1))) → a = b := by
    intro a b hab
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
    refine (hab n).trans ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : 2 / ε < (n : ℝ) + 1 := by linarith
    rw [mul_one_div, div_le_iff₀ hpos]
    rw [div_lt_iff₀ hε] at h1
    linarith
  have huniq : ∀ {x y y' : ℂ}, (x, y) ∈ Rinf → (x, y') ∈ Rinf → y = y' := fun hy hy' =>
    hsmall fun n => (hP (n + 1)).dist_le (hMesh n) (hmemR hy _) (hmemR hy' _)
  have huniq' : ∀ {x x' y : ℂ}, (x, y) ∈ Rinf → (x', y) ∈ Rinf → x = x' := fun hy hy' =>
    hsmall fun n => (hP (n + 1)).swap.dist_le (hMesh n).swap (stateRel_swap.mp (hmemR hy _))
      (stateRel_swap.mp (hmemR hy' _))
  have hex : ∀ x ∈ closedInner F, ∃ y, (x, y) ∈ Rinf := by
    intro x hx
    obtain ⟨z, hz, hzA⟩ := nested_inter hRanti hRc (A := {x} ×ˢ univ)
      (isClosed_singleton.prod isClosed_univ) (fun n => by
        obtain ⟨y, hy⟩ := (hP n).exists_partner hx
        exact ⟨(x, y), hy, rfl, mem_univ _⟩)
    obtain ⟨z1, z2⟩ := z
    have : z1 = x := hzA.1
    subst this
    exact ⟨z2, hz⟩
  have hex' : ∀ y ∈ closedInner F', ∃ x, (x, y) ∈ Rinf := by
    intro y hy
    obtain ⟨z, hz, hzA⟩ := nested_inter hRanti hRc (A := univ ×ˢ {y})
      (isClosed_univ.prod isClosed_singleton) (fun n => by
        obtain ⟨x, hx⟩ := (hP n).swap.exists_partner hy
        exact ⟨(x, y), stateRel_swap.mpr hx, mem_univ _, rfl⟩)
    obtain ⟨z1, z2⟩ := z
    have : z2 = y := hzA.2
    subst this
    exact ⟨z1, hz⟩
  have : CompactSpace Rinf := isCompact_iff_compactSpace.mp hRinfc
  have hmem₀ : ∀ z : Rinf, z.1.1 ∈ closedInner F ∧ z.1.2 ∈ closedInner F' := fun z =>
    hsub 0 z.1 (hmemR z.2 0)
  let π₁ : Rinf → closedInner F := fun z => ⟨z.1.1, (hmem₀ z).1⟩
  let π₂ : Rinf → closedInner F' := fun z => ⟨z.1.2, (hmem₀ z).2⟩
  have hπ₁c : Continuous π₁ :=
    Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  have hπ₂c : Continuous π₂ :=
    Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _
  have hπ₁b : Function.Bijective π₁ := by
    constructor
    · rintro ⟨⟨x, y⟩, hz⟩ ⟨⟨x', y'⟩, hz'⟩ he
      have h1 : x = x' := congrArg Subtype.val he
      subst h1
      have h2 := huniq hz hz'
      subst h2
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hex x hx
      exact ⟨⟨(x, y), hy⟩, rfl⟩
  have hπ₂b : Function.Bijective π₂ := by
    constructor
    · rintro ⟨⟨x, y⟩, hz⟩ ⟨⟨x', y'⟩, hz'⟩ he
      have h1 : y = y' := congrArg Subtype.val he
      subst h1
      have h2 := huniq' hz hz'
      subst h2
      rfl
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := hex' y hy
      exact ⟨⟨(x, y), hx⟩, rfl⟩
  have : CompactSpace (closedInner F) := isCompact_iff_compactSpace.mp (isCompact_closedInner hF)
  have : CompactSpace (closedInner F') := isCompact_iff_compactSpace.mp (isCompact_closedInner hF')
  let E₁ : Rinf ≃ₜ closedInner F :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π₁ hπ₁b) hπ₁c
  let E₂ : Rinf ≃ₜ closedInner F' :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π₂ hπ₂b) hπ₂c
  refine ⟨E₁.symm.trans E₂, fun x hxF => ?_⟩
  -- A point of `F` and its image lie in the limit relation.
  have hin : (x.1, h₀ x.1) ∈ Rinf := by
    refine mem_iInter.mpr fun n => ?_
    have hx : x.1 ∈ ⋃ q ∈ S n, closedInner q.1 := by
      rw [(hP n).cov]
      exact x.2
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
    have hxq1 : x.1 ∈ q.1 := (hP n).top q hq ⟨hxq, hxF⟩
    have h1 := (hP n).bd q hq |>.1 hxq1
    rw [(hP n).ext hxF] at h1
    exact mem_iUnion₂.mpr ⟨q, hq, hxq, Or.inr h1⟩
  obtain ⟨z, hz⟩ := hπ₁b.2 x
  have hzs : E₁.symm x = z := by
    apply E₁.injective
    rw [E₁.apply_symm_apply]
    exact hz.symm
  change (E₂ (E₁.symm x)).1 = h₀ x.1
  rw [hzs]
  have h1 : z.1.1 = x.1 := congrArg Subtype.val hz
  have h2 : (z.1.1, z.1.2) ∈ Rinf := z.2
  rw [h1] at h2
  exact huniq h2 hin

end PaperLib.GraphMinor.Surface

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/Schoenflies.lean#L34
namespace PaperLib.GraphMinor.Surface

open Set Topology Metric Complex

/-- If open sets `O, I` split the complement of `G`, and `O` is bounded and not empty, then they are
the two parts of the complement. -/
theorem IsJordanParts.eq_of_cover {G : Set ℂ} (J : IsJordanParts G) {O I : Set ℂ} (hO : IsOpen O)
    (hI : IsOpen I) (hdis : Disjoint O I) (hcov : O ∪ I = Gᶜ) (hne : O.Nonempty)
    (hb : Bornology.IsBounded O) : inner G = O ∧ outer G = I := by
  have hsplit : ∀ {C : Set ℂ}, IsPreconnected C → C ⊆ Gᶜ → C ⊆ O ∨ C ⊆ I := by
    intro C hC hsub
    have hsub' : C ⊆ O ∪ I := hcov ▸ hsub
    by_cases hemp : (C ∩ O).Nonempty
    · exact Or.inl (hC.subset_left_of_subset_union hO hI hdis hsub' hemp)
    · right
      exact fun z hz => (hsub' hz).resolve_left fun h => hemp ⟨z, hz, h⟩
  have houter : outer G ⊆ I := by
    rcases hsplit J.isConnected_outer.isPreconnected J.outer_subset_compl with h | h
    · exact absurd (hb.subset h) J.not_isBounded_outer
    · exact h
  have hinner : inner G ⊆ O := by
    rcases hsplit J.isConnected_inner.isPreconnected J.inner_subset_compl with h | h
    · exact h
    · exfalso
      obtain ⟨z, hz⟩ := hne
      have hz' : z ∈ Gᶜ := hcov ▸ Or.inl hz
      rw [← J.union_eq] at hz'
      rcases hz' with h' | h'
      · exact Set.disjoint_left.mp hdis hz (h h')
      · exact Set.disjoint_left.mp hdis hz (houter h')
  constructor
  · refine Subset.antisymm hinner fun z hz => ?_
    have hz' : z ∈ Gᶜ := hcov ▸ Or.inl hz
    rw [← J.union_eq] at hz'
    exact hz'.resolve_right fun h => Set.disjoint_left.mp hdis hz (houter h)
  · refine Subset.antisymm houter fun z hz => ?_
    have hz' : z ∈ Gᶜ := hcov ▸ Or.inr hz
    rw [← J.union_eq] at hz'
    exact hz'.resolve_left fun h => Set.disjoint_left.mp hdis (hinner h) hz

/-- The unit circle of `ℂ` as an `O`-arc. -/
theorem oArc_sphere : Nonempty (Circle ≃ₜ sphere (0 : ℂ) 1) := by
  have hemb : IsEmbedding fun w : Circle => (w : ℂ) := IsEmbedding.subtypeVal
  have hr : range (fun w : Circle => (w : ℂ)) = sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w)
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

theorem inner_sphere : inner (sphere (0 : ℂ) 1) = ball 0 1 := by
  obtain ⟨φ⟩ := oArc_sphere
  refine ((isJordanParts φ).eq_of_cover (I := (closedBall 0 1)ᶜ) isOpen_ball
    isClosed_closedBall.isOpen_compl ?_ ?_ ⟨0, by simp⟩ isBounded_ball).1
  · exact Set.disjoint_left.mpr fun z h1 h2 => h2 (ball_subset_closedBall h1)
  · ext z
    simp only [mem_union, mem_ball_zero_iff, mem_compl_iff, mem_closedBall_zero_iff,
      mem_sphere_zero_iff_norm]
    constructor
    · rintro (h | h) <;> intro h' <;> linarith
    · intro h
      rcases lt_trichotomy ‖z‖ 1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd h1 h
      · exact Or.inr (not_le.mpr h1)

theorem closedInner_sphere : closedInner (sphere (0 : ℂ) 1) = closedBall 0 1 := by
  rw [closedInner, inner_sphere, ball_union_sphere]

/-- A push of the closed disc that fixes the circle and takes the centre to a given point. -/
theorem exists_disc_push {c : ℂ} (hc : ‖c‖ < 1) :
    ∃ θ : ℂ → ℂ, Continuous θ ∧ BijOn θ (closedBall 0 1) (closedBall 0 1) ∧ θ 0 = c ∧
      ∀ z ∈ sphere (0 : ℂ) 1, θ z = z := by
  let θ : ℂ → ℂ := fun z => z + ((1 - ‖z‖ : ℝ) : ℂ) * c
  have hθc : Continuous θ := by fun_prop
  have hnorm : ∀ z, ‖z‖ ≤ 1 → ‖θ z‖ ≤ ‖z‖ + (1 - ‖z‖) * ‖c‖ := fun z hz => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hinj : InjOn θ univ := by
    intro z _ z' _ h
    by_contra hne
    have h1 : z - z' = ((‖z‖ - ‖z'‖ : ℝ) : ℂ) * c := by
      have : z + ((1 - ‖z‖ : ℝ) : ℂ) * c = z' + ((1 - ‖z'‖ : ℝ) : ℂ) * c := h
      push_cast at this ⊢
      linear_combination this
    have h2 : ‖z - z'‖ = |‖z‖ - ‖z'‖| * ‖c‖ := by
      rw [h1, norm_mul, norm_real, Real.norm_eq_abs]
    have h3 : |‖z‖ - ‖z'‖| ≤ ‖z - z'‖ := abs_norm_sub_norm_le z z'
    have h4 : 0 < ‖z - z'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h5 : |‖z‖ - ‖z'‖| * ‖c‖ ≤ ‖z - z'‖ * ‖c‖ :=
      mul_le_mul_of_nonneg_right h3 (norm_nonneg c)
    nlinarith
  have hfix : ∀ z ∈ sphere (0 : ℂ) 1, θ z = z := fun z hz => by
    have : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    simp [θ, this]
  have hmaps : MapsTo θ (closedBall 0 1) (closedBall 0 1) := by
    intro z hz
    have hz' := mem_closedBall_zero_iff.mp hz
    refine mem_closedBall_zero_iff.mpr ((hnorm z hz').trans ?_)
    nlinarith [norm_nonneg c]
  have hopen : MapsTo θ (ball 0 1) (ball 0 1) := by
    intro z hz
    have hz' := mem_ball_zero_iff.mp hz
    refine mem_ball_zero_iff.mpr (lt_of_le_of_lt (hnorm z hz'.le) ?_)
    nlinarith [norm_nonneg c]
  have hzero : θ 0 = c := by simp [θ]
  refine ⟨θ, hθc, ⟨hmaps, hinj.mono (subset_univ _), ?_⟩, hzero, hfix⟩
  have hU : IsOpen (θ '' ball 0 1) :=
    isOpen_image_of_injOn isOpen_ball hθc.continuousOn (hinj.mono (subset_univ _))
  have hclosed : IsClosed (θ '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image hθc).isClosed
  have hball : ball (0 : ℂ) 1 ⊆ θ '' ball 0 1 := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hU
      ⟨c, mem_ball_zero_iff.mpr hc, 0, by simp, hzero⟩ ?_
    rintro y ⟨hy1, hy2⟩
    have hy3 : y ∈ θ '' closedBall 0 1 :=
      hclosed.closure_subset_iff.mpr (image_mono ball_subset_closedBall) hy1
    obtain ⟨z, hz, rfl⟩ := hy3
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with h | h
    · exact ⟨z, mem_ball_zero_iff.mpr h, rfl⟩
    · have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h
      rw [hfix z hzs] at hy2
      exact absurd h (mem_ball_zero_iff.mp hy2).ne
  intro y hy
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hy) with h | h
  · obtain ⟨z, hz, rfl⟩ := hball (mem_ball_zero_iff.mpr h)
    exact ⟨z, ball_subset_closedBall hz, rfl⟩
  · exact ⟨y, hy, hfix y (mem_sphere_zero_iff_norm.mpr h)⟩

/-- A homeomorphism of subsets is given by a pair of functions on the plane. -/
theorem exists_bdMatch {A B : Set ℂ} (e : A ≃ₜ B) :
    ∃ h k : ℂ → ℂ, BdMatch A B h k ∧ ∀ x : A, h x.1 = (e x).1 := by
  classical
  let h : ℂ → ℂ := fun z => if hz : z ∈ A then (e ⟨z, hz⟩).1 else 0
  let k : ℂ → ℂ := fun z => if hz : z ∈ B then (e.symm ⟨z, hz⟩).1 else 0
  have hv : ∀ x : A, h x.1 = (e x).1 := fun x => by simp [h]
  have kv : ∀ x : B, k x.1 = (e.symm x).1 := fun x => by simp [k]
  refine ⟨h, k, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hv⟩
  · intro z hz
    rw [hv ⟨z, hz⟩]
    exact (e _).2
  · intro z hz
    rw [kv ⟨z, hz⟩]
    exact (e.symm _).2
  · intro z hz
    show k (h z) = z
    rw [hv ⟨z, hz⟩, kv]
    simp
  · intro z hz
    show h (k z) = z
    rw [kv ⟨z, hz⟩, hv]
    simp
  · rw [continuousOn_iff_continuous_domRestrict]
    have : A.domRestrict h = fun x => (e x).1 := funext hv
    rw [this]
    exact continuous_subtype_val.comp e.continuous
  · rw [continuousOn_iff_continuous_domRestrict]
    have : B.domRestrict k = fun x => (e.symm x).1 := funext kv
    rw [this]
    exact continuous_subtype_val.comp e.symm.continuous

/-- `exists_homeomorph_closedInner` in terms of functions on the plane. -/
theorem exists_extension {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ ψ : ℂ → ℂ, ContinuousOn ψ (closedInner F) ∧ BijOn ψ (closedInner F) (closedInner F') ∧
      EqOn ψ h₀ F := by
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_closedInner hF hF' m
  obtain ⟨ψ, χ, ⟨h1, h2, h3, h4, h5, -⟩, hv⟩ := exists_bdMatch Ψ
  have hsub : F ⊆ closedInner F := subset_union_right
  refine ⟨ψ, h5, ⟨h1, h3.injOn, h4.surjOn h2⟩, fun z hz => ?_⟩
  rw [hv ⟨z, hsub hz⟩]
  exact hΨ ⟨z, hsub hz⟩ hz

/-- The inversion about `a`, as a bijection of the plane that exchanges `a` and `0`. -/
private noncomputable def invAt (a z : ℂ) : ℂ := a + z⁻¹

private theorem invAt_eq_iff {a z w : ℂ} : invAt a w = z ↔ w = (z - a)⁻¹ := by
  simp only [invAt]
  constructor
  · rintro rfl
    simp
  · rintro rfl
    simp

private theorem invAt_invAt {a z : ℂ} : invAt a (z - a)⁻¹ = z := invAt_eq_iff.mpr rfl

private theorem invAt_injective (a : ℂ) : Function.Injective (invAt a) := by
  intro w w' h
  have := invAt_eq_iff.mp h
  simpa [invAt] using this

private theorem invAt_zero (a : ℂ) : invAt a 0 = a := by simp [invAt]

private theorem continuousOn_invAt (a : ℂ) {A : Set ℂ} (hA : (0 : ℂ) ∉ A) :
    ContinuousOn (invAt a) A :=
  continuousOn_const.add (continuousOn_id.inv₀ fun _ hz h => hA (h ▸ hz))

/-- The image of a curve under inversion about a point off it. -/
private theorem oArc_preimage_invAt {F : Set ℂ} (φ : Circle ≃ₜ F) {a : ℂ} (ha : a ∉ F) :
    Nonempty (Circle ≃ₜ invAt a ⁻¹' F) := by
  let f : Circle → ℂ := fun w => ((φ w).1 - a)⁻¹
  have hne : ∀ w, (φ w).1 - a ≠ 0 := fun w h => ha (sub_eq_zero.mp h ▸ (φ w).2)
  have hc : Continuous f :=
    ((continuous_subtype_val.comp φ.continuous).sub continuous_const).inv₀ hne
  have hi : Function.Injective f := by
    intro w w' h
    have h1 : (φ w).1 - a = (φ w').1 - a := inv_injective h
    exact φ.injective (Subtype.ext (sub_left_inj.mp h1))
  have hr : range f = invAt a ⁻¹' F := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      change invAt a _ ∈ F
      rw [invAt_invAt]
      exact (φ v).2
    · intro hw
      obtain ⟨v, hv⟩ := φ.surjective ⟨_, hw⟩
      refine ⟨v, ?_⟩
      change ((φ v).1 - a)⁻¹ = w
      rw [hv]
      exact (invAt_eq_iff.mp rfl).symm
  exact ⟨(hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- Inversion about a point of the inside exchanges the two sides of a curve. -/
private theorem inner_preimage_invAt {F : Set ℂ} (φ : Circle ≃ₜ F) {a : ℂ} (ha : a ∈ inner F) :
    inner (invAt a ⁻¹' F) = invAt a ⁻¹' outer F ∪ {0} := by
  have J := isJordanParts φ
  have haF : a ∉ F := J.inner_subset_compl ha
  obtain ⟨φ'⟩ := oArc_preimage_invAt φ haF
  have J' := isJordanParts φ'
  have hdisj : ∀ {z}, z ∈ inner F → z ∉ outer F := fun h h' => Set.disjoint_left.mp J.disjoint h h'
  have hsplit : ∀ {z}, z ∉ F → z ∈ inner F ∨ z ∈ outer F := fun {z} hz => by
    have : z ∈ Fᶜ := hz
    rwa [← J.union_eq] at this
  have hopen : ∀ {U : Set ℂ}, IsOpen U → IsOpen ((invAt a ⁻¹' U) \ {0}) := by
    intro U hU
    have h1 := (continuousOn_invAt a (A := {0}ᶜ) (by simp)).isOpen_inter_preimage
      isOpen_compl_singleton hU
    have h2 : {0}ᶜ ∩ invAt a ⁻¹' U = (invAt a ⁻¹' U) \ {0} := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
      tauto
    rwa [h2] at h1
  have hd : ∀ w : ℂ, dist (invAt a w) a = ‖w‖⁻¹ := fun w => by
    rw [dist_eq_norm, invAt, add_sub_cancel_left, norm_inv]
  obtain ⟨R₀, hR₀⟩ := J.isCompact_closure_inner.isBounded.subset_closedBall a
  have hR : 0 < max R₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set R := max R₀ 1 with hRdef
  have hfar : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 / R → invAt a w ∈ outer F := by
    intro w hw hwR
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1 : ‖w‖ * ‖w‖⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    have h2 : ‖w‖ * R < 1 := (lt_div_iff₀ hR).mp hwR
    have h3 : R < ‖w‖⁻¹ := by
      by_contra hn
      have := mul_le_mul_of_nonneg_left (not_lt.mp hn) hpos.le
      linarith
    have h4 : invAt a w ∉ inner F ∪ F := fun hin => by
      have h5 := hR₀ hin
      rw [mem_closedBall, hd] at h5
      exact absurd (h5.trans (le_max_left _ _)) (not_le.mpr h3)
    exact (hsplit fun h => h4 (Or.inr h)).resolve_left fun h => h4 (Or.inl h)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp J.isOpen_inner a ha
  have hOopen : IsOpen (invAt a ⁻¹' outer F ∪ {0}) := by
    have heq : invAt a ⁻¹' outer F ∪ {0} = (invAt a ⁻¹' outer F \ {0}) ∪ ball 0 (1 / R) := by
      ext w
      by_cases hw : w = 0
      · subst hw
        simp [hR]
      · have h1 := hfar w hw
        simp only [mem_union, mem_preimage, mem_singleton_iff, hw, or_false, mem_sdiff,
          not_false_eq_true, and_true, mem_ball_zero_iff]
        tauto
    rw [heq]
    exact (hopen J.isOpen_outer).union isOpen_ball
  refine (J'.eq_of_cover (I := invAt a ⁻¹' inner F \ {0}) hOopen (hopen J.isOpen_inner) ?_ ?_
    ⟨0, Or.inr rfl⟩ ?_).1
  · refine Set.disjoint_left.mpr ?_
    rintro w (h1 | h1) ⟨h2, h3⟩
    · exact hdisj h2 h1
    · exact h3 h1
  · ext w
    constructor
    · rintro ((h1 | h1) | ⟨h1, -⟩)
      · exact fun h => J.outer_subset_compl h1 h
      · rw [mem_singleton_iff.mp h1]
        change invAt a 0 ∉ F
        rwa [invAt_zero]
      · exact fun h => J.inner_subset_compl h1 h
    · intro hw
      by_cases h0 : w = 0
      · exact Or.inl (Or.inr h0)
      · rcases hsplit hw with h | h
        · exact Or.inr ⟨h, h0⟩
        · exact Or.inl (Or.inl h)
  · refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 / δ)).subset ?_
    rintro w (h1 | h1)
    · by_cases h0 : w = 0
      · subst h0
        simp [hδ.le]
      · rw [mem_closedBall_zero_iff, le_div_iff₀ hδ]
        have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
        have h2 : ‖w‖ * ‖w‖⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
        have h3 : δ ≤ ‖w‖⁻¹ := by
          by_contra hn
          have h4 : invAt a w ∈ ball a δ := by
            rw [mem_ball, hd]
            exact not_le.mp hn
          exact hdisj (hball h4) h1
        have := mul_le_mul_of_nonneg_left h3 hpos.le
        linarith
    · rw [mem_singleton_iff.mp h1]
      simp [hδ.le]

/-- **Extension to the plane.** A homeomorphism from the unit circle of `ℂ` onto an `O`-arc extends
to a homeomorphism of `ℂ`. See the module docstring for the route. -/
theorem exists_homeomorph_of_bdMatch {F : Set ℂ} (hF : Nonempty (Circle ≃ₜ F)) {h₀ k₀ : ℂ → ℂ}
    (m : BdMatch (sphere 0 1) F h₀ k₀) : ∃ G : ℂ ≃ₜ ℂ, EqOn G h₀ (sphere 0 1) := by
  classical
  obtain ⟨φ⟩ := id hF
  have J := isJordanParts φ
  obtain ⟨a, ha⟩ := J.isConnected_inner.nonempty
  have haF : a ∉ F := J.inner_subset_compl ha
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := id m
  obtain ⟨ψ, ψc, ψb, ψe⟩ := exists_extension oArc_sphere hF m
  rw [closedInner_sphere] at ψc ψb
  set Fs := invAt a ⁻¹' F with hFs
  have h0F : (0 : ℂ) ∉ Fs := by
    change invAt a 0 ∉ F
    rwa [invAt_zero]
  have hs : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z⁻¹ ∈ sphere (0 : ℂ) 1 := fun {z} hz => by
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    rw [norm_inv, hz, inv_one]
  have hs0 : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z ≠ 0 := fun {z} hz h => by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
    exact zero_ne_one hz
  let hs' : ℂ → ℂ := fun z => (h₀ z⁻¹ - a)⁻¹
  let ks' : ℂ → ℂ := fun w => (k₀ (invAt a w))⁻¹
  have hmem : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → invAt a (hs' z) = h₀ z⁻¹ := fun _ => invAt_invAt
  have hc1 : ContinuousOn (fun z : ℂ => h₀ z⁻¹) (sphere 0 1) :=
    m5.comp (continuousOn_id.inv₀ fun z hz => hs0 hz) fun z hz => hs hz
  have ms : BdMatch (sphere 0 1) Fs hs' ks' := by
    refine ⟨fun z hz => ?_, fun w hw => hs (m2 hw), fun z hz => ?_, fun w hw => ?_, ?_, ?_⟩
    · change invAt a (hs' z) ∈ F
      rw [hmem hz]
      exact m1 (hs hz)
    · show ks' (hs' z) = z
      simp only [ks']
      rw [hmem hz, m3 (hs hz), inv_inv]
    · show hs' (ks' w) = w
      simp only [hs', ks']
      rw [inv_inv, m4 hw]
      exact (invAt_eq_iff.mp rfl).symm
    · exact (hc1.sub continuousOn_const).inv₀ fun z hz h =>
        haF (by
          have h' : h₀ z⁻¹ = a := sub_eq_zero.mp h
          rw [← h']
          exact m1 (hs hz))
    · exact (m6.comp (continuousOn_invAt a h0F) fun w hw => hw).inv₀ fun w hw => hs0 (m2 hw)
  have hFs' := oArc_preimage_invAt φ haF
  obtain ⟨ψ', ψ'c, ψ'b, ψ'e⟩ := exists_extension oArc_sphere hFs' ms
  rw [closedInner_sphere] at ψ'c ψ'b
  obtain ⟨φ'⟩ := id hFs'
  have hin : inner Fs = invAt a ⁻¹' outer F ∪ {0} := inner_preimage_invAt φ ha
  have h0in : (0 : ℂ) ∈ closedInner Fs := Or.inl (hin ▸ Or.inr rfl)
  obtain ⟨c, hc, hc0⟩ := ψ'b.2.2 h0in
  have hclt : ‖c‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hc) fun h => h0F ?_
    have hcs : c ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h
    rw [← hc0, ψ'e hcs]
    exact ms.1 hcs
  obtain ⟨θ, θc, θb, θ0, θe⟩ := exists_disc_push hclt
  let χ : ℂ → ℂ := ψ' ∘ θ
  have χc : ContinuousOn χ (closedBall 0 1) := ψ'c.comp θc.continuousOn θb.1
  have χb : BijOn χ (closedBall 0 1) (closedInner Fs) := ψ'b.comp θb
  have χ0 : χ 0 = 0 := by
    change ψ' (θ 0) = 0
    rw [θ0, hc0]
  have χe : EqOn χ hs' (sphere 0 1) := fun z hz => by
    change ψ' (θ z) = hs' z
    rw [θe z hz, ψ'e hz]
  have hinv : ∀ {z : ℂ}, 1 ≤ ‖z‖ → z⁻¹ ∈ closedBall (0 : ℂ) 1 ∧ z⁻¹ ≠ 0 := fun {z} hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
    refine ⟨?_, inv_ne_zero hz0⟩
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hχne : ∀ {v : ℂ}, v ∈ closedBall (0 : ℂ) 1 → v ≠ 0 → χ v ≠ 0 := fun hv hv0 h =>
    hv0 (χb.2.1 hv h00 (h.trans χ0.symm))
  have hχF : ∀ {v : ℂ}, v ∈ closedBall (0 : ℂ) 1 → χ v ∈ Fs → v ∈ sphere (0 : ℂ) 1 := by
    intro v hv hvF
    have hk : ks' (χ v) ∈ sphere (0 : ℂ) 1 := ms.2.1 hvF
    have h1 : χ (ks' (χ v)) = χ v := by
      rw [χe hk]
      exact ms.2.2.2.1 hvF
    have h2 := χb.2.1 (sphere_subset_closedBall hk) hv h1
    rwa [h2] at hk
  have hout : ∀ {z : ℂ}, 1 < ‖z‖ → invAt a (χ z⁻¹) ∈ outer F := by
    intro z hz
    obtain ⟨hv, hv0⟩ := hinv hz.le
    have hvs : z⁻¹ ∉ sphere (0 : ℂ) 1 := fun h => by
      rw [mem_sphere_zero_iff_norm, norm_inv] at h
      have := inv_lt_one_of_one_lt₀ hz
      linarith
    rcases χb.1 hv with h | h
    · rw [hin] at h
      exact h.resolve_right (hχne hv hv0)
    · exact absurd (hχF hv h) hvs
  let G : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then ψ z else invAt a (χ z⁻¹)
  have Gin : ∀ {z : ℂ}, ‖z‖ ≤ 1 → G z = ψ z := fun {z} hz => by simp only [G, hz, ite_true]
  have Gout : ∀ {z : ℂ}, 1 < ‖z‖ → G z = invAt a (χ z⁻¹) := fun {z} hz => by
    simp only [G, not_le.mpr hz, ite_false]
  have hGe : EqOn G h₀ (sphere 0 1) := fun z hz => by
    rw [Gin (mem_sphere_zero_iff_norm.mp hz).le]
    exact ψe hz
  have hagree : ∀ {z : ℂ}, 1 ≤ ‖z‖ → G z = invAt a (χ z⁻¹) := by
    intro z hz
    rcases lt_or_eq_of_le hz with h | h
    · exact Gout h
    · have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h.symm
      rw [hGe hzs, χe (hs hzs), hmem (hs hzs), inv_inv]
  have Gc : Continuous G := by
    have hc1 : ContinuousOn G (closedBall 0 1) :=
      ψc.congr fun z hz => Gin (mem_closedBall_zero_iff.mp hz)
    have hc2 : ContinuousOn G {z : ℂ | 1 ≤ ‖z‖} := by
      refine ContinuousOn.congr ?_ fun z hz => hagree hz
      have hi : ContinuousOn (fun z : ℂ => z⁻¹) {z : ℂ | 1 ≤ ‖z‖} :=
        continuousOn_id.inv₀ fun z hz => norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
      have hχi : ContinuousOn (fun z : ℂ => χ z⁻¹) {z : ℂ | 1 ≤ ‖z‖} :=
        χc.comp hi fun z hz => (hinv hz).1
      exact (continuousOn_invAt a (A := {0}ᶜ) (by simp)).comp hχi fun z hz =>
        hχne (hinv hz).1 (hinv hz).2
    have hcl : IsClosed {z : ℂ | 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    have hun := hc1.union_of_isClosed hc2 isClosed_closedBall hcl
    have hu : closedBall (0 : ℂ) 1 ∪ {z : ℂ | 1 ≤ ‖z‖} = univ := by
      ext z
      simp only [mem_union, mem_closedBall_zero_iff, mem_ofPred_eq, mem_univ, iff_true]
      exact le_total _ _
    rwa [hu, continuousOn_univ] at hun
  have hdisj : ∀ {z}, z ∈ closedInner F → z ∉ outer F := by
    rintro z (h | h) h'
    · exact Set.disjoint_left.mp J.disjoint h h'
    · exact J.outer_subset_compl h' h
  have Gi : Function.Injective G := by
    intro z z' he
    rcases le_or_gt ‖z‖ 1 with h1 | h1 <;> rcases le_or_gt ‖z'‖ 1 with h2 | h2
    · rw [Gin h1, Gin h2] at he
      exact ψb.2.1 (mem_closedBall_zero_iff.mpr h1) (mem_closedBall_zero_iff.mpr h2) he
    · rw [Gin h1, Gout h2] at he
      exact absurd (hout h2) (he ▸ hdisj (ψb.1 (mem_closedBall_zero_iff.mpr h1)))
    · rw [Gout h1, Gin h2] at he
      exact absurd (hout h1) (he.symm ▸ hdisj (ψb.1 (mem_closedBall_zero_iff.mpr h2)))
    · rw [Gout h1, Gout h2] at he
      have h3 := χb.2.1 (hinv h1.le).1 (hinv h2.le).1 (invAt_injective a he)
      exact inv_injective h3
  have Gs : Function.Surjective G := by
    intro y
    by_cases hy : y ∈ closedInner F
    · obtain ⟨z, hz, rfl⟩ := ψb.2.2 hy
      exact ⟨z, Gin (mem_closedBall_zero_iff.mp hz)⟩
    have hyF : y ∉ F := fun h => hy (Or.inr h)
    have hyo : y ∈ outer F := by
      have : y ∈ Fᶜ := hyF
      rw [← J.union_eq] at this
      exact this.resolve_left fun h => hy (Or.inl h)
    let w := (y - a)⁻¹
    have hwy : invAt a w = y := invAt_invAt
    have hw : w ∈ closedInner Fs := Or.inl (by
      rw [hin]
      exact Or.inl (show invAt a w ∈ outer F by rwa [hwy]))
    obtain ⟨v, hv, hvw⟩ := χb.2.2 hw
    have hw0 : w ≠ 0 := fun h => by
      rw [h, invAt_zero] at hwy
      exact hdisj (Or.inl ha) (hwy ▸ hyo)
    have hv0 : v ≠ 0 := fun h => hw0 (by rw [← hvw, h, χ0])
    have hvs : v ∉ sphere (0 : ℂ) 1 := fun h => by
      have h1 : χ v ∈ Fs := by
        rw [χe h]
        exact ms.1 h
      rw [hvw] at h1
      exact hyF (hwy ▸ h1)
    have hvn : ‖v‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hv)
      fun h => hvs (mem_sphere_zero_iff_norm.mpr h)
    have hz : 1 < ‖v⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hv0)).mpr hvn
    refine ⟨v⁻¹, ?_⟩
    rw [Gout hz, inv_inv, hvw, hwy]
  have Go : IsOpenMap G := fun U hU =>
    isOpen_image_of_injOn hU Gc.continuousOn Gi.injOn
  exact ⟨(Equiv.ofBijective G ⟨Gi, Gs⟩).toHomeomorphOfContinuousOpen Gc Go, hGe⟩

end PaperLib.GraphMinor.Surface

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/ArcPlane.lean#L29
namespace PaperLib.GraphMinor.Surface

open Set Topology Metric Filter Complex


/-- The Joukowski map. -/
noncomputable def jou (w : ℂ) : ℂ := (w + w⁻¹) / 2

/-- Every continuous function on the open unit interval without zeros, which extends continuously to
the closed interval, has a continuous square root that vanishes at the ends. -/
theorem exists_sqrt_of_ends {d : unitInterval → ℂ} (hd : Continuous d) (h0 : d 0 = 0) (h1 : d 1 = 0)
    (hne : ∀ t, t ≠ 0 → t ≠ 1 → d t ≠ 0) : ∃ r : unitInterval → ℂ, Continuous r ∧ ∀ t, r t ^ 2 = d t := by
  classical
  have hmem : ∀ x : ℝ, (x / (1 + |x|) + 1) / 2 ∈ Ioo (0 : ℝ) 1 := fun x => by
    have hp : 0 < 1 + |x| := by positivity
    have h1 : -(1 + |x|) < x := by linarith [neg_abs_le x]
    have h2 : x < 1 + |x| := by linarith [le_abs_self x]
    have h3 : -1 < x / (1 + |x|) := by rw [lt_div_iff₀ hp]; linarith
    have h4 : x / (1 + |x|) < 1 := by rw [div_lt_iff₀ hp]; linarith
    constructor <;> linarith
  let τ : ℝ → unitInterval := fun x => ⟨(x / (1 + |x|) + 1) / 2, (hmem x).1.le, (hmem x).2.le⟩
  have hτc : Continuous τ := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.div_const (Continuous.add (Continuous.div continuous_id (by fun_prop) fun x =>
        ?_) continuous_const) _
    positivity
  let ν : unitInterval → ℝ := fun t => (2 * t.1 - 1) / (1 - |2 * t.1 - 1|)
  have hτν : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → τ (ν t) = t ∧ ContinuousAt ν t := by
    intro t h0' h1'
    have ht0 : 0 < t.1 := lt_of_le_of_ne t.2.1 fun h => h0' (Subtype.ext h.symm)
    have ht1 : t.1 < 1 := lt_of_le_of_ne t.2.2 fun h => h1' (Subtype.ext h)
    have hab : |2 * t.1 - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hp : 0 < 1 - |2 * t.1 - 1| := by linarith
    constructor
    · apply Subtype.ext
      change (ν t / (1 + |ν t|) + 1) / 2 = t.1
      have h2 : |ν t| = |2 * t.1 - 1| / (1 - |2 * t.1 - 1|) := by
        simp only [ν]
        rw [abs_div, abs_of_pos hp]
      rw [h2]
      have h3 : 1 + |2 * t.1 - 1| / (1 - |2 * t.1 - 1|) = 1 / (1 - |2 * t.1 - 1|) := by
        field_simp
        ring
      rw [h3]
      simp only [ν]
      field_simp
      ring
    · refine ContinuousAt.div (by fun_prop) (by fun_prop) hp.ne'
  obtain ⟨g, hg, hfg⟩ := hasLogOn_univ_of_ne_zero (E := ℝ) (f := fun x => d (τ x)) (hd.comp hτc)
      (fun x => by
    apply hne
    · intro h
      have := congrArg Subtype.val h
      exact (hmem x).1.ne' this
    · intro h
      have := congrArg Subtype.val h
      exact (hmem x).2.ne this)
  have hgc : Continuous g := continuousOn_univ.mp hg
  let r : unitInterval → ℂ := fun t => if t = 0 ∨ t = 1 then 0 else exp (g (ν t) / 2)
  have hr2 : ∀ t, r t ^ 2 = d t := by
    intro t
    by_cases h : t = 0 ∨ t = 1
    · rcases h with rfl | rfl
      · simp [r, h0]
      · simp [r, h1]
    · push Not at h
      simp only [r, if_neg (not_or.mpr h)]
      rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero)]
      have h5 : d (τ (ν t)) = exp (g (ν t)) := hfg (ν t) (mem_univ _)
      rw [← h5, (hτν t h.1 h.2).1]
  refine ⟨r, ?_, hr2⟩
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h : t = 0 ∨ t = 1
  · have hz : r t = 0 := by simp [r, h]
    have hdz : d t = 0 := by
      rcases h with rfl | rfl
      · exact h0
      · exact h1
    rw [ContinuousAt, hz]
    have h3 : Tendsto (fun s => Real.sqrt ‖d s‖) (𝓝 t) (𝓝 0) := by
      have := (hd.norm.sqrt).tendsto t
      simpa [hdz] using this
    refine squeeze_zero_norm (fun s => ?_) h3
    apply le_of_eq
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _), ← norm_pow,
        hr2]
  · push Not at h
    have hopen : IsOpen {s : unitInterval | s ≠ 0 ∧ s ≠ 1} := isOpen_ne.inter isOpen_ne
    have hev : r =ᶠ[𝓝 t] fun s => exp (g (ν s) / 2) := by
      filter_upwards [hopen.mem_nhds h] with s hs
      simp only [r, if_neg (not_or.mpr hs)]
    refine ContinuousAt.congr ?_ hev.symm
    have := (hτν t h.1 h.2).2
    exact (Complex.continuous_exp.continuousAt).comp (((hgc.continuousAt (x := ν t)).comp
        this).div_const _)

/-- Each `O`-arc of the plane goes to the unit circle under some homeomorphism of the plane. -/
theorem exists_plane_circle {F : Set ℂ} (hF : Nonempty (Circle ≃ₜ F)) :
    ∃ g : ℂ ≃ₜ ℂ, g '' F = sphere 0 1 := by
  obtain ⟨φ⟩ := id hF
  obtain ⟨φ₀⟩ := oArc_sphere
  let t : sphere (0 : ℂ) 1 ≃ₜ F := φ₀.symm.trans φ
  obtain ⟨h₀, k₀, m, hv⟩ := exists_bdMatch t
  obtain ⟨G, hG⟩ := exists_homeomorph_of_bdMatch hF m
  refine ⟨G.symm, ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 : G (t.symm ⟨x, hx⟩).1 = x := by
      rw [hG (t.symm ⟨x, hx⟩).2, hv]
      simp
    have h2 : G.symm x = (t.symm ⟨x, hx⟩).1 := by
      apply G.injective
      rw [G.apply_symm_apply, h1]
    rw [h2]
    exact (t.symm ⟨x, hx⟩).2
  · intro hz
    refine ⟨G z, ?_, G.symm_apply_apply z⟩
    rw [hG hz, hv ⟨z, hz⟩]
    exact (t ⟨z, hz⟩).2

/-- A path between two points of the unit circle, off the circle between its ends, and off a given
point that is not on the circle. -/
theorem exists_side_path {p q z₀ : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) (hz : ‖z₀‖ ≠ 1) :
    ∃ ξ : unitInterval → ℂ, Continuous ξ ∧ ξ 0 = p ∧ ξ 1 = q ∧ (∀ t, t ≠ 0 → t ≠ 1 → ‖ξ t‖ ≠ 1) ∧ ∀ t, ξ t ≠
        z₀ := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  rcases lt_or_gt_of_ne hz with hz | hz
  · obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, q = p * exp (θ * I) := by
      refine ⟨arg (q / p), ?_⟩
      have h1 : ‖q / p‖ = 1 := by rw [norm_div, hp, hq]; norm_num
      have h2 := Complex.norm_mul_exp_arg_mul_I (q / p)
      rw [h1] at h2
      simp only [ofReal_one, one_mul] at h2
      rw [h2]
      field_simp
    refine ⟨fun t => ((1 + t.1 * (1 - t.1) : ℝ) : ℂ) * (p * exp ((t.1 * θ : ℝ) * I)), by
      have : Continuous fun t : unitInterval => t.1 := continuous_subtype_val
      fun_prop, by simp, by simp [hθ], ?_, ?_⟩
    · intro t h0 h1
      have ht0 : 0 < t.1 := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
      have ht1 : t.1 < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
      have hpos : 0 < t.1 * (1 - t.1) := mul_pos ht0 (by linarith)
      rw [norm_mul, norm_mul, hp, norm_exp_ofReal_mul_I, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      simp only [mul_one]
      linarith
    · intro t he
      have hpos : 0 ≤ t.1 * (1 - t.1) := mul_nonneg t.2.1 (by linarith [t.2.2])
      have : ‖z₀‖ = 1 + t.1 * (1 - t.1) := by
        rw [← he, norm_mul, norm_mul, hp, norm_exp_ofReal_mul_I, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        simp
      linarith
  · have key : ∀ t : unitInterval, ‖(1 - t.1 : ℂ) * p + t.1 * q‖ ≤ 1 := fun t => by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖(1 - (t.1 : ℂ))‖ = 1 - t.1 := by
        rw [← ofReal_one, ← ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [t.2.2])]
      rw [norm_mul, norm_mul, h1, hp, hq, Complex.norm_real, Real.norm_of_nonneg t.2.1]
      linarith
    refine ⟨fun t => (1 - t.1 : ℂ) * p + t.1 * q, by
      have : Continuous fun t : unitInterval => (t.1 : ℂ) := continuous_ofReal.comp continuous_subtype_val
      fun_prop, by simp, by simp, ?_, ?_⟩
    · intro t h0 h1 he
      have ht0 : 0 < t.1 := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
      have ht1 : t.1 < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
      have hs : ‖(1 - t.1) • p + t.1 • q‖ < 1 := by
        have h4 := (strictConvex_closedBall ℝ (0 : ℂ) 1) (x := p) (y := q) (by simpa using hp.le)
            (by simpa using hq.le) hpq (a := 1 - t.1) (b := t.1) (by linarith) ht0 (by ring)
        rw [interior_closedBall _ one_ne_zero] at h4
        simpa using h4
      have h3 : (1 - t.1) • p + t.1 • q = (1 - (t.1 : ℂ)) * p + t.1 * q := by
        simp [Complex.real_smul]
      rw [h3] at hs
      exact hs.ne he
    · intro t he
      have := key t
      rw [show (1 - (t.1 : ℂ)) * p + t.1 * q = z₀ from he] at this
      linarith

theorem jou_eq {w n r : ℂ} (h1 : w = n + r) (h2 : (n + r) * (n - r) = 1) : jou w = n := by
  subst h1
  have h3 : (n + r)⁻¹ = n - r := (eq_inv_of_mul_eq_one_right h2).symm
  rw [jou, h3]
  ring

/-- **Every arc of the plane lies on an `O`-arc.** -/
theorem exists_closing_arc {a : unitInterval → ℂ} (ha : IsArcMap a) :
    ∃ b : unitInterval → ℂ, IsArcMap b ∧ b 0 = a 0 ∧ b 1 = a 1 ∧
      ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  have hne : a 0 ≠ a 1 := fun h => zero_ne_one (ha.2 h)
  set c : ℂ := (a 0 + a 1) / 2 with hc
  set e : ℂ := (a 1 - a 0) / 2 with he
  have he0 : e ≠ 0 := by
    rw [he]
    exact div_ne_zero (sub_ne_zero.mpr hne.symm) two_ne_zero
  let n : unitInterval → ℂ := fun t => (a t - c) / e
  have hnc : Continuous n := (ha.1.sub continuous_const).div_const _
  have hninj : Function.Injective n := fun s t h => by
    have h1 : a s - c = a t - c := by
      have := he0.isUnit.div_left_inj |>.mp h
      exact this
    exact ha.2 (sub_left_inj.mp h1)
  have hn0 : n 0 = -1 := by
    simp only [n, hc, he]
    field_simp [sub_ne_zero.mpr hne.symm]
    ring
  have hn1 : n 1 = 1 := by
    simp only [n, hc, he]
    field_simp [sub_ne_zero.mpr hne.symm]
    ring
  have h01 : ∀ t, t ≠ 0 → t ≠ 1 → n t ^ 2 - 1 ≠ 0 := by
    intro t h0 h1 h
    have h2 : (n t - 1) * (n t + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h1 (hninj (by rw [hn1]; linear_combination h3))
    · exact h0 (hninj (by rw [hn0]; linear_combination h3))
  obtain ⟨r, hrc, hr⟩ := exists_sqrt_of_ends (d := fun t => n t ^ 2 - 1) (by fun_prop)
    (by simp [hn0]) (by simp [hn1]) h01
  have hprod : ∀ t, (n t + r t) * (n t - r t) = 1 := fun t => by
    linear_combination -(hr t)
  have hr0 : r 0 = 0 := by
    have := hr 0
    simp only [hn0] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (by rw [this]; norm_num)
  have hr1 : r 1 = 0 := by
    have := hr 1
    simp only [hn1] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (by rw [this]; norm_num)
  let w₁ : unitInterval → ℂ := fun t => n t + r t
  let w₂ : unitInterval → ℂ := fun t => n t - r t
  have hj₁ : ∀ t, jou (w₁ t) = n t := fun t => jou_eq rfl (hprod t)
  have hj₂ : ∀ t, jou (w₂ t) = n t := fun t => by
    have := jou_eq (n := n t) (r := -r t) (w := w₂ t) (by simp [w₂, sub_eq_add_neg]) (by
      linear_combination hprod t)
    exact this
  have hw₁ : IsArcMap w₁ := ⟨hnc.add hrc, fun s t h => hninj (by rw [← hj₁, ← hj₁, h])⟩
  have hw₂ : IsArcMap w₂ := ⟨hnc.sub hrc, fun s t h => hninj (by rw [← hj₂, ← hj₂, h])⟩
  have hmeet : ∀ s t, w₁ s = w₂ t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    intro s t h
    have hst : s = t := hninj (by rw [← hj₁, ← hj₂, h])
    subst hst
    have h3 : r s = 0 := by
      have : (2 : ℂ) * r s = 0 := by
        have h4 : n s + r s = n s - r s := h
        linear_combination h4
      simpa using this
    by_cases h0 : s = 0
    · exact .inl ⟨h0, h0⟩
    · by_cases h1 : s = 1
      · exact .inr ⟨h1, h1⟩
      · exact absurd (by rw [← hr s, h3]; simp) (h01 s h0 h1)
  have hO := oArc_of_two_arcs hw₁ hw₂ (by simp [w₁, w₂, hr0]) (by simp [w₁, w₂, hr1]) hmeet
  obtain ⟨g, hg⟩ := exists_plane_circle hO
  have hmemC : ∀ w : ℂ, w ≠ 0 → ∀ t, jou w = n t → w ∈ range w₁ ∪ range w₂ := by
    intro w hw t h
    have h1 : (w - w₁ t) * (w - w₂ t) = 0 := by
      have h2 : w + w⁻¹ = 2 * n t := by
        rw [jou] at h
        linear_combination 2 * h
      have h3 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
      have h4 := hprod t
      simp only [w₁, w₂]
      linear_combination w * h2 - h3 + h4
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact .inl ⟨t, (sub_eq_zero.mp h2).symm⟩
    · exact .inr ⟨t, (sub_eq_zero.mp h2).symm⟩
  have hsph : ∀ w, w ∈ range w₁ ∪ range w₂ → ‖g w‖ = 1 := fun w hw => by
    have : g w ∈ sphere (0 : ℂ) 1 := hg ▸ mem_image_of_mem g hw
    simpa using this
  have hsph' : ∀ w, ‖g w‖ = 1 → w ∈ range w₁ ∪ range w₂ := fun w hw => by
    have : g w ∈ g '' (range w₁ ∪ range w₂) := by
      rw [hg]
      simpa using hw
    obtain ⟨y, hy, he'⟩ := this
    rwa [← g.injective he']
  have h1C : w₁ 0 = -1 ∧ w₁ 1 = 1 := by simp [w₁, hn0, hn1, hr0, hr1]
  have hzero : (0 : ℂ) ∉ range w₁ ∪ range w₂ := by
    rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · have := hprod t
      simp only [w₁] at ht
      rw [ht] at this
      simp at this
    · have := hprod t
      simp only [w₂] at ht
      rw [ht] at this
      simp at this
  have hp : ‖g 1‖ = 1 := hsph _ (.inl ⟨1, h1C.2⟩)
  have hq : ‖g (-1)‖ = 1 := hsph _ (.inl ⟨0, h1C.1⟩)
  have hpq : g 1 ≠ g (-1) := fun h => by
    have := g.injective h
    norm_num at this
  have hz : ‖g 0‖ ≠ 1 := fun h => hzero (hsph' _ h)
  obtain ⟨ξ, hξc, hξ0, hξ1, hξn, hξz⟩ := exists_side_path hp hq hpq hz
  let y : unitInterval → ℂ := fun t => g.symm (ξ t)
  have hyc : Continuous y := g.symm.continuous.comp hξc
  have hy0 : ∀ t, y t ≠ 0 := fun t h => hξz t (by
    rw [← g.apply_symm_apply (ξ t)]
    exact congrArg g h)
  let β : unitInterval → ℂ := fun t => c + e * jou (y t)
  have hβc : Continuous β := by
    have h1 : Continuous fun t => (y t)⁻¹ := hyc.inv₀ hy0
    simp only [β, jou]
    fun_prop
  have hy00 : y 0 = 1 := by simp [y, hξ0]
  have hy1 : y 1 = -1 := by simp [y, hξ1]
  have hβ0 : β 0 = a 1 := by
    simp only [β, hy00, jou, hc, he]
    norm_num
    field_simp
    ring
  have hβ1 : β 1 = a 0 := by
    simp only [β, hy1, jou, hc, he]
    norm_num
    field_simp
    ring
  have hβa : ∀ t s, β t = a s → t = 0 ∨ t = 1 := by
    intro t s h
    by_contra hc'
    push Not at hc'
    have h1 : jou (y t) = n s := by
      simp only [n, ← h, β]
      field_simp
      ring
    have h2 := hsph _ (hmemC _ (hy0 t) s h1)
    simp only [y, g.apply_symm_apply] at h2
    exact hξn t hc'.1 hc'.2 h2
  obtain ⟨e', he'c, he'i, he'0, he'1, he'r⟩ := exists_arc_of_path hβc
      (by rw [hβ0, hβ1]; exact hne.symm)
  let σ : unitInterval → unitInterval := unitInterval.symm
  refine ⟨e' ∘ σ, ⟨he'c.comp unitInterval.continuous_symm,
      he'i.comp unitInterval.symm_bijective.injective⟩, ?_, ?_, ?_⟩
  · simp [σ, he'1, hβ1]
  · simp [σ, he'0, hβ0]
  · intro s t h
    obtain ⟨u, hu⟩ := he'r (mem_range_self (σ t))
    have h3 : β u = a s := by rw [hu]; exact h.symm
    rcases hβa u s h3 with rfl | rfl
    · have h4 : a s = a 1 := by rw [← h3, hβ0]
      have hs : s = 1 := ha.2 h4
      have h5 : e' (σ t) = e' 0 := by rw [← hu, he'0]
      have h6 := he'i h5
      right
      refine ⟨hs, ?_⟩
      have : σ (σ t) = σ 0 := congrArg σ h6
      simpa [σ] using this
    · have h4 : a s = a 0 := by rw [← h3, hβ1]
      have hs : s = 0 := ha.2 h4
      have h5 : e' (σ t) = e' 1 := by rw [← hu, he'1]
      have h6 := he'i h5
      left
      refine ⟨hs, ?_⟩
      have : σ (σ t) = σ 1 := congrArg σ h6
      simpa [σ] using this

/-- **Straightening an arc of the plane.** A homeomorphism of the plane maps the arc to an arc of
the unit circle, with an increasing angle. -/
theorem exists_straight {a : unitInterval → ℂ} (ha : IsArcMap a) :
    ∃ (g : ℂ ≃ₜ ℂ) (θ : unitInterval → ℝ), Continuous θ ∧ StrictMono θ ∧ (∀ t, θ t ∈ Ioo (-Real.pi) Real.pi) ∧
      ∀ t, g (a t) = exp (θ t * I) := by
  obtain ⟨b, hb, h0, h1, hm⟩ := exists_closing_arc ha
  have hO := oArc_of_two_arcs ha hb h0.symm h1.symm hm
  obtain ⟨g₀, hg₀⟩ := exists_plane_circle hO
  have hnorm : ∀ x ∈ range a ∪ range b, ‖g₀ x‖ = 1 := fun x hx => by
    have : g₀ x ∈ sphere (0 : ℂ) 1 := hg₀ ▸ mem_image_of_mem g₀ hx
    simpa using this
  set m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩ with hmd
  have hm0 : m ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    norm_num [hmd] at this
  have hm1 : m ≠ 1 := fun h => by
    have := congrArg Subtype.val h
    norm_num [hmd] at this
  set z := g₀ (b m) with hz
  have hzn : ‖z‖ = 1 := hnorm _ (.inr ⟨m, rfl⟩)
  have hz0 : z ≠ 0 := fun h => by simp [h] at hzn
  have hzu : (-z⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz0)
  let ρ : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (-z⁻¹) hzu
  let g₁ : ℂ ≃ₜ ℂ := g₀.trans ρ
  have hg₁ : ∀ t, ‖g₁ (a t)‖ = 1 := fun t => by
    change ‖-z⁻¹ * g₀ (a t)‖ = 1
    rw [norm_mul, norm_neg, norm_inv, hzn, hnorm _ (.inl ⟨t, rfl⟩)]
    simp
  have hne : ∀ t, g₁ (a t) ≠ -1 := fun t h => by
    have h2 : g₀ (a t) = z := by
      have h3 : -z⁻¹ * g₀ (a t) = -1 := h
      have h4 : z⁻¹ * g₀ (a t) = 1 := by linear_combination -h3
      rw [inv_mul_eq_iff_eq_mul₀ hz0, mul_one] at h4
      exact h4
    have h3 : a t = b m := g₀.injective h2
    rcases hm t m h3 with h4 | h4
    · exact hm0 h4.2
    · exact hm1 h4.2
  have hslit : ∀ t, g₁ (a t) ∈ slitPlane := fun t => by
    rw [mem_slitPlane_iff]
    by_contra h
    push Not at h
    have h3 : (g₁ (a t)).re ^ 2 = 1 := by
      have h4 := hg₁ t
      have h5 : normSq (g₁ (a t)) = 1 := by rw [normSq_eq_norm_sq, h4]; norm_num
      rw [normSq_apply, h.2] at h5
      nlinarith
    apply hne t
    apply Complex.ext
    · have : (g₁ (a t)).re = -1 := by nlinarith [h.1]
      simpa using this
    · simpa using h.2
  let θ₀ : unitInterval → ℝ := fun t => arg (g₁ (a t))
  have hc : Continuous θ₀ := continuous_iff_continuousAt.mpr fun t =>
    ContinuousAt.comp (g := arg) (f := fun t => g₁ (a t)) (continuousAt_arg (hslit t))
      (g₁.continuous.comp ha.1).continuousAt
  have hexp : ∀ t, g₁ (a t) = exp (θ₀ t * I) := fun t => by
    have := Complex.norm_mul_exp_arg_mul_I (g₁ (a t))
    rw [hg₁] at this
    simpa using this.symm
  have hinj : Function.Injective θ₀ := fun s t h => ha.2 (g₁.injective (by rw [hexp, hexp, h]))
  have hrange : ∀ t, θ₀ t ∈ Ioo (-Real.pi) Real.pi := fun t =>
    ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (fun h => hne t (by
      have := hexp t
      rw [h] at this
      rw [this]
      simp [exp_pi_mul_I]))⟩
  rcases hc.strictMono_of_inj hinj with hmono | hanti
  · exact ⟨g₁, θ₀, hc, hmono, hrange, hexp⟩
  · let κ : ℂ ≃ₜ ℂ := conjCLE.toHomeomorph
    refine ⟨g₁.trans κ, fun t => -θ₀ t, hc.neg, fun s t h => neg_lt_neg (hanti h), fun t =>
        ⟨by linarith [(hrange t).2], by linarith [(hrange t).1]⟩, fun t => ?_⟩
    change (starRingEnd ℂ) (g₁ (a t)) = _
    rw [hexp, ← exp_conj]
    simp

end PaperLib.GraphMinor.Surface


namespace OMA.FiniteIntersections

open Set Topology Metric PaperLib.GraphMinor.Surface
open scoped unitInterval

private theorem paste_bijOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {left right : Set X} {left' right' : Set Y} {first second : X → Y}
    (hleft : IsClosed left) (hright : IsClosed right)
    (hfirst : ContinuousOn first left) (hsecond : ContinuousOn second right)
    (hf : BijOn first left left') (hg : BijOn second right right')
    (hagree : EqOn first second (left ∩ right))
    (hoverlap : left' ∩ right' ⊆ first '' (left ∩ right)) :
    ∃ combined : X → Y, ContinuousOn combined (left ∪ right) ∧
      BijOn combined (left ∪ right) (left' ∪ right') ∧
      EqOn combined first left ∧ EqOn combined second right := by
  classical
  let combined := left.piecewise first second
  have hl : EqOn combined first left := piecewise_eqOn _ _ _
  have hr : EqOn combined second right := by
    intro point hp
    by_cases h : point ∈ left
    · exact (hl h).trans (hagree ⟨h, hp⟩)
    · exact piecewise_eq_of_notMem _ _ _ h
  refine ⟨combined, (hfirst.congr hl).union_of_isClosed (hsecond.congr hr) hleft hright,
    ⟨?_, ?_, ?_⟩, hl, hr⟩
  · intro point hp
    rcases hp with hp | hp
    · exact Or.inl (hl hp ▸ hf.mapsTo hp)
    · exact Or.inr (hr hp ▸ hg.mapsTo hp)
  · have mixed : ∀ {point other}, point ∈ left → other ∈ right →
        combined point = combined other → point = other := by
      intro point other hp ho heq
      rw [hl hp, hr ho] at heq
      obtain ⟨common, hcommon, hvalue⟩ := hoverlap ⟨hf.mapsTo hp, heq ▸ hg.mapsTo ho⟩
      have hpo := hf.injOn hp hcommon.1 hvalue.symm
      have hco := hg.injOn hcommon.2 ho ((hagree hcommon).symm.trans (hvalue.trans heq))
      exact hpo.trans hco
    intro point hp other ho heq
    rcases hp with hp | hp <;> rcases ho with ho | ho
    · exact hf.injOn hp ho ((hl hp).symm.trans (heq.trans (hl ho)))
    · exact mixed hp ho heq
    · exact (mixed ho hp heq.symm).symm
    · exact hg.injOn hp ho ((hr hp).symm.trans (heq.trans (hr ho)))
  · intro value hv
    rcases hv with hv | hv
    · obtain ⟨point, hp, hval⟩ := hf.surjOn hv
      exact ⟨point, Or.inl hp, (hl hp).trans hval⟩
    · obtain ⟨point, hp, hval⟩ := hg.surjOn hv
      exact ⟨point, Or.inr hp, (hr hp).trans hval⟩

theorem replace_crosscut {boundary : Set ℂ} (circle : Circle ≃ₜ boundary)
    {old new : I → ℂ} (hold : IsArcMap old) (hnew : IsArcMap new)
    (hzero : new 0 = old 0) (hone : new 1 = old 1)
    (hbound0 : old 0 ∈ boundary) (hbound1 : old 1 ∈ boundary)
    (holdinside : ∀ t, t ≠ 0 → t ≠ 1 → old t ∈ inner boundary)
    (hnewinside : ∀ t, t ≠ 0 → t ≠ 1 → new t ∈ inner boundary) :
    ∃ move : closedInner boundary ≃ₜ closedInner boundary,
      (∀ point : closedInner boundary, (point : ℂ) ∈ boundary → move point = point) ∧
      (∀ (t : I) (point : closedInner boundary), (point : ℂ) = old t →
        (move point : ℂ) = new t) := by
  classical
  have hends : old 0 ≠ old 1 := fun h => zero_ne_one (hold.2 h)
  obtain ⟨left, right, cut⟩ := exists_isCut circle hold hends hbound0 hbound1 holdinside
  have cut' : IsCut boundary left right new := {
    arc_a := cut.arc_a
    arc_b := cut.arc_b
    arc_e := hnew
    a_zero := cut.a_zero.trans hzero.symm
    a_one := cut.a_one.trans hone.symm
    b_zero := cut.b_zero.trans hzero.symm
    b_one := cut.b_one.trans hone.symm
    ne := by rwa [hzero, hone]
    union := cut.union
    meet := cut.meet
    inside := hnewinside }
  obtain ⟨oldInv, holdInv, _⟩ := hold.exists_inv
  obtain ⟨newInv, hnewInv, _⟩ := hnew.exists_inv
  let forward (point : ℂ) := if point ∈ range old then new (oldInv point) else point
  let backward (point : ℂ) := if point ∈ range new then old (newInv point) else point
  have hf (t : I) : forward (old t) = new t := by
    simp only [forward, if_pos (mem_range_self t), holdInv]
  have hg (t : I) : backward (new t) = old t := by
    simp only [backward, if_pos (mem_range_self t), hnewInv]
  have hfix : EqOn forward id boundary := by
    intro point hp
    by_cases h : point ∈ range old
    · rcases cut.mem_range_of_mem hp h with rfl | rfl
      · exact (hf 0).trans hzero
      · exact (hf 1).trans hone
    · simp only [forward, if_neg h, id_eq]
  have hfix' : EqOn backward id boundary := by
    intro point hp
    by_cases h : point ∈ range new
    · rcases cut'.mem_range_of_mem hp h with rfl | rfl
      · exact (hg 0).trans hzero.symm
      · exact (hg 1).trans hone.symm
    · simp only [backward, if_neg h, id_eq]
  have extend {edge : I → ℂ} (he : IsArcMap edge) (hem : ∀ t, edge t ∈ boundary)
      (ho : Nonempty (Circle ≃ₜ side edge old)) (hn : Nonempty (Circle ≃ₜ side edge new)) :=
    exists_extension ho hn (bdMatch_of_arcs he hold he hnew (fun t => hfix (hem t)) hf
      (fun t => hfix' (hem t)) hg)
  obtain ⟨first, hfc, hfb, hfa⟩ := extend cut.arc_a cut.a_mem cut.oArc_side cut'.oArc_side
  obtain ⟨second, hsc, hsb, hsa⟩ := extend cut.arc_b cut.b_mem cut.symm.oArc_side cut'.symm.oArc_side
  obtain ⟨cover, _, _, inter, _, _⟩ := cut.closedInner_facts (isJordanParts circle)
  obtain ⟨cover', _, _, inter', _, _⟩ := cut'.closedInner_facts (isJordanParts circle)
  have hclosed {curve : Set ℂ} (h : Nonempty (Circle ≃ₜ curve)) : IsClosed (closedInner curve) := by
    obtain ⟨param⟩ := h
    exact (isJordanParts param).isCompact_closure_inner.isClosed
  have hboundOld : ∀ t, old t ∈ closedInner (side left old) ∩ closedInner (side right old) :=
    fun t => ⟨Or.inr (Or.inr (mem_range_self t)), Or.inr (Or.inr (mem_range_self t))⟩
  have hfirstOld (t : I) : first (old t) = new t :=
    (hfa (Or.inr (mem_range_self t))).trans (hf t)
  have hsecondOld (t : I) : second (old t) = new t :=
    (hsa (Or.inr (mem_range_self t))).trans (hf t)
  obtain ⟨combined, hcc, hcb, hcl, hcr⟩ := paste_bijOn (hclosed cut.oArc_side)
    (hclosed cut.symm.oArc_side) hfc hsc hfb hsb (by
      intro point hp
      obtain ⟨t, rfl⟩ := inter hp
      exact (hfirstOld t).trans (hsecondOld t).symm) (by
      intro point hp
      obtain ⟨t, rfl⟩ := inter' hp
      exact ⟨old t, hboundOld t, hfirstOld t⟩)
  rw [cover] at hcc
  rw [cover, cover'] at hcb
  let f : closedInner boundary → closedInner boundary :=
    fun p => ⟨combined p, hcb.mapsTo p.property⟩
  have hcont : Continuous f := hcc.domRestrict.subtype_mk _
  have hbij : Function.Bijective f := ⟨fun p q hpq =>
    Subtype.ext (hcb.injOn p.property q.property (congrArg Subtype.val hpq)), fun q => by
    obtain ⟨p, hp, he⟩ := hcb.surjOn q.property
    exact ⟨⟨p, hp⟩, Subtype.ext he⟩⟩
  let _ : CompactSpace (closedInner boundary) := isCompact_iff_compactSpace.mp
    (isJordanParts circle).isCompact_closure_inner
  let move := (Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed hcont
    hcont.isClosedMap
  refine ⟨move, ?_, ?_⟩
  · intro point hp
    apply Subtype.ext
    change combined point = (point : ℂ)
    have hmem : (point : ℂ) ∈ range left ∪ range right := cut.union ▸ hp
    rcases hmem with hl | hr
    · exact (hcl (Or.inr (Or.inl hl))).trans ((hfa (Or.inl hl)).trans (hfix hp))
    · exact (hcr (Or.inr (Or.inl hr))).trans ((hsa (Or.inl hr)).trans (hfix hp))
  · intro t point hp
    change combined point = new t
    rw [hp, hcl (hboundOld t).1, hfirstOld]

theorem replace_unit_crosscut {old new : I → ℂ} (hold : IsArcMap old) (hnew : IsArcMap new)
    (hzero : new 0 = old 0) (hone : new 1 = old 1) (hbound0 : ‖old 0‖ = 1)
    (hbound1 : ‖old 1‖ = 1)
    (holdinside : ∀ t, t ≠ 0 → t ≠ 1 → ‖old t‖ < 1)
    (hnewinside : ∀ t, t ≠ 0 → t ≠ 1 → ‖new t‖ < 1) :
    ∃ move : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ point : closedBall (0 : ℂ) 1, ‖(point : ℂ)‖ = 1 → move point = point) ∧
      (∀ (t : I) (point : closedBall (0 : ℂ) 1), (point : ℂ) = old t →
        (move point : ℂ) = new t) := by
  obtain ⟨param⟩ := oArc_sphere
  have hb₀ : old 0 ∈ sphere (0 : ℂ) 1 := by simpa using hbound0
  have hb₁ : old 1 ∈ sphere (0 : ℂ) 1 := by simpa using hbound1
  have hi {arc : I → ℂ} (h : ∀ t, t ≠ 0 → t ≠ 1 → ‖arc t‖ < 1) :
      ∀ t, t ≠ 0 → t ≠ 1 → arc t ∈ inner (sphere (0 : ℂ) 1) := by
    intro t h0 h1
    rw [inner_sphere]
    exact mem_ball_zero_iff.mpr (h t h0 h1)
  rw [← closedInner_sphere]
  simpa only [mem_sphere_zero_iff_norm] using
    replace_crosscut param hold hnew hzero hone hb₀ hb₁ (hi holdinside) (hi hnewinside)

end OMA.FiniteIntersections


namespace OMA.FiniteIntersections

open Set Topology Metric PaperLib.GraphMinor.Surface
open scoped unitInterval Manifold

universe u

theorem flatten_chart_arc {Surface : Type u} [TopologicalSpace Surface]
    (chart : OpenPartialHomeomorph Surface ℂ) {arc : I → Surface}
    (hcont : Continuous arc) (hinj : Function.Injective arc)
    (hsource : ∀ t, arc t ∈ chart.source) :
    ∃ flat : OpenPartialHomeomorph Surface ℂ, flat.source ⊆ chart.source ∧
      (∀ t, arc t ∈ flat.source) ∧
      (∀ t, (flat (arc t)).re = 0) ∧ StrictMono (fun t => (flat (arc t)).im) := by
  let planar : I → ℂ := chart ∘ arc
  have harc : IsArcMap planar := ⟨chart.continuousOn.comp_continuous hcont hsource,
    fun _ _ heq => hinj (chart.injOn (hsource _) (hsource _) heq)⟩
  obtain ⟨straight, angle, _, hmono, hb, heq⟩ := exists_straight harc
  let logarithm := Complex.expOpenPartialHomeomorph.symm
  let flat := (chart.transHomeomorph straight).trans logarithm
  have hform (t : I) : (chart.transHomeomorph straight) (arc t) =
      Complex.exp ((angle t : ℂ) * Complex.I) := heq t
  have him (t : I) : ((angle t : ℂ) * Complex.I).im = angle t := by simp
  have hexp (t : I) : (angle t : ℂ) * Complex.I ∈ Complex.expOpenPartialHomeomorph.source := by
    change ((angle t : ℂ) * Complex.I).im ∈ Ioo (-Real.pi) Real.pi
    rw [him]
    exact hb t
  have hflat (t : I) : flat (arc t) = (angle t : ℂ) * Complex.I := by
    change logarithm ((chart.transHomeomorph straight) (arc t)) = _
    rw [hform]
    exact Complex.expOpenPartialHomeomorph.left_inv (hexp t)
  refine ⟨flat, ?_, ?_, ?_, ?_⟩
  · rw [show flat = _ from rfl, OpenPartialHomeomorph.trans_source]
    exact inter_subset_left
  · intro t
    change arc t ∈ ((chart.transHomeomorph straight).trans logarithm).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hsource t, ?_⟩
    change (chart.transHomeomorph straight) (arc t) ∈ logarithm.source
    rw [hform]
    exact Complex.expOpenPartialHomeomorph.map_source (hexp t)
  · intro t
    rw [hflat]
    simp
  · intro first second hlt
    simpa only [hflat, him] using hmono hlt

theorem exists_flat_chart_of_circle {Surface : Type u} [TopologicalSpace Surface]
    [T2Space Surface] (curve : C(UnitAddCircle, Surface)) (hinj : Function.Injective curve)
    (param : UnitAddCircle) (chart : OpenPartialHomeomorph Surface ℂ)
    (hparam : curve param ∈ chart.source) :
    ∃ flat : OpenPartialHomeomorph Surface ℂ, curve param ∈ flat.source ∧
      flat.source ⊆ chart.source ∧ ∀ point ∈ flat.source ∩ range curve, (flat point).re = 0 := by
  let center : ℝ := AddCircle.equivIco 1 0 param
  let quotientChart := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (center - 1 / 2)
  have hcenter : (center : UnitAddCircle) = param := AddCircle.coe_equivIco
  have hq (real : ℝ) : quotientChart real = (real : UnitAddCircle) := rfl
  let good := quotientChart.source ∩ (fun real : ℝ => curve (real : UnitAddCircle)) ⁻¹' chart.source
  have hopen : IsOpen good := quotientChart.open_source.inter
    (chart.open_source.preimage (curve.continuous.comp (AddCircle.continuous_mk' 1)))
  have hc : center ∈ good := by
    constructor
    · change center - 1 / 2 < center ∧ center < center - 1 / 2 + 1
      constructor <;> linarith
    · change curve (center : UnitAddCircle) ∈ chart.source
      rwa [hcenter]
  obtain ⟨radius, hr, hball⟩ := Metric.isOpen_iff.mp hopen center hc
  let radius' := radius / 2
  have hr' : 0 < radius' := by dsimp [radius']; positivity
  have hsub : Icc (center - radius') (center + radius') ⊆ good := by
    intro real hreal
    apply hball
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> dsimp [radius'] at hreal ⊢ <;> linarith [hreal.1, hreal.2]
  let linear (t : I) : ℝ := center - radius' + 2 * radius' * t
  have hlinear (t : I) : linear t ∈ Icc (center - radius') (center + radius') := by
    change center - radius' ≤ center - radius' + 2 * radius' * (t : ℝ) ∧
      center - radius' + 2 * radius' * (t : ℝ) ≤ center + radius'
    constructor <;> nlinarith [t.property.1, t.property.2]
  have hsurj : Icc (center - radius') (center + radius') ⊆ range linear := by
    intro real hreal
    let coordinate := (real - (center - radius')) / (2 * radius')
    have hpos : 0 < 2 * radius' := by positivity
    have hco : 0 ≤ coordinate ∧ coordinate ≤ 1 := by
      dsimp [coordinate]
      refine ⟨div_nonneg (sub_nonneg.mpr hreal.1) hpos.le, (div_le_iff₀ hpos).2 ?_⟩
      linarith [hreal.2]
    refine ⟨⟨coordinate, hco⟩, ?_⟩
    change center - radius' + 2 * radius' * coordinate = real
    dsimp [coordinate]
    field_simp
    <;> ring
  let arc (t : I) := curve (quotientChart (linear t))
  have hlincont : Continuous linear := by unfold linear; fun_prop
  have hcont : Continuous arc := curve.continuous.comp
    ((AddCircle.continuous_mk' 1).comp hlincont)
  have hinjArc : Function.Injective arc := by
    intro first second heq
    have he := quotientChart.injOn (hsub (hlinear first)).1 (hsub (hlinear second)).1 (hinj heq)
    apply Subtype.ext
    dsimp [linear] at he
    exact (mul_left_cancel₀ (by positivity : 2 * radius' ≠ 0))
      (add_left_cancel he)
  obtain ⟨flat, hflatSub, hflatSource, hflat, _⟩ := flatten_chart_arc chart hcont hinjArc
    (fun t => (hsub (hlinear t)).2)
  let inside := quotientChart '' Ioo (center - radius') (center + radius')
  have hopenInside : IsOpen inside := quotientChart.isOpen_image_of_subset_source isOpen_Ioo
    (fun _ hx => (hsub (Ioo_subset_Icc_self hx)).1)
  have hinside : param ∈ inside := ⟨center, ⟨by linarith, by linarith⟩, hcenter⟩
  have hcovered : curve '' inside ⊆ range arc := by
    rintro _ ⟨_, ⟨real, hreal, rfl⟩, rfl⟩
    obtain ⟨t, rfl⟩ := hsurj (Ioo_subset_Icc_self hreal)
    exact mem_range_self t
  have houtside : IsClosed (curve '' insideᶜ) :=
    (hopenInside.isClosed_compl.isCompact.image curve.continuous).isClosed
  let restrict := flat.restrOpen _ houtside.isOpen_compl
  refine ⟨restrict, ?_, fun _ hx => hflatSub hx.1, ?_⟩
  · refine ⟨?_, ?_⟩
    · obtain ⟨t, he⟩ := hcovered (mem_image_of_mem curve hinside)
      rw [← he]
      exact hflatSource t
    · rintro ⟨other, ho, he⟩
      exact ho (hinj he ▸ hinside)
  · rintro point ⟨⟨_, hout⟩, other, rfl⟩
    have ho : other ∈ inside := by
      by_contra hn
      exact hout ⟨other, hn, rfl⟩
    obtain ⟨t, he⟩ := hcovered (mem_image_of_mem curve ho)
    change (flat (curve other)).re = 0
    rw [← he]
    exact hflat t

theorem exists_flat_chart {Surface : Type u} [TopologicalSpace Surface] [T2Space Surface]
    [ChartedSpace (EuclideanHalfSpace 2) Surface] (curve : C(UnitAddCircle, Surface))
    (hinj : Function.Injective curve) (hin : range curve ⊆ (𝓡∂ 2).interior Surface)
    (point : Surface) (hpoint : point ∈ range curve) :
    ∃ flat : OpenPartialHomeomorph Surface ℂ, point ∈ flat.source ∧
      ∀ other ∈ flat.source ∩ range curve, (flat other).re = 0 := by
  obtain ⟨param, rfl⟩ := hpoint
  obtain ⟨chart, hchart⟩ := exists_complex_chart (curve param) (hin (mem_range_self param))
  obtain ⟨flat, hflat, _, hline⟩ := exists_flat_chart_of_circle curve hinj param chart hchart
  exact ⟨flat, hflat, hline⟩

end OMA.FiniteIntersections


namespace OMA.FiniteIntersections

open Set Topology Metric PaperLib.GraphMinor.Surface
open scoped unitInterval Convex

universe u

theorem exists_off_vertical_in_ball (center : ℂ) {radius : ℝ} (hpos : 0 < radius) :
    ∃ point ∈ ball center radius, Complex.re point ≠ 0 := by
  by_cases h : center.re = 0
  · refine ⟨center + ((radius / 2 : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · simp [h, hpos.ne']
  · exact ⟨center, mem_ball_self hpos, h⟩

private theorem finite_vertical_segment (start finish : ℂ) (hoff : finish.re ≠ 0) :
    ({point : ℂ | point.re = 0} ∩ range (Path.segment start finish)).Finite := by
  apply Set.Subsingleton.finite
  rintro _ ⟨hs, s, rfl⟩ _ ⟨ht, t, rfl⟩
  have hform (param : I) : (Path.segment start finish param).re =
      (1 - (param : ℝ)) * start.re + (param : ℝ) * finish.re := by
    simp [Path.segment_apply, AffineMap.lineMap_apply_module, Complex.smul_re]
  change (Path.segment start finish s).re = 0 at hs
  change (Path.segment start finish t).re = 0 at ht
  rw [hform] at hs ht
  by_cases he : finish.re = start.re
  · rw [← he] at hs
    exact False.elim (hoff (by linear_combination hs))
  · have hprod : ((s : ℝ) - (t : ℝ)) * (finish.re - start.re) = 0 := by
      linear_combination hs - ht
    have hst := (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr he)))
    rw [show s = t from Subtype.ext hst]

theorem finiteJoined_of_planar_charts {Space : Type u} [TopologicalSpace Space]
    [PreconnectedSpace Space] (mark : Set Space)
    (hchart : ∀ point, ∃ chart : OpenPartialHomeomorph Space ℂ, point ∈ chart.source ∧
      ∀ value ∈ chart.source ∩ mark, (chart value).re = 0) :
    ∀ start finish, FiniteJoined mark start finish := by
  apply finiteJoined_of_local mark
  intro point
  obtain ⟨chart, hpoint, hline⟩ := hchart point
  obtain ⟨radius, hr, hball⟩ := Metric.isOpen_iff.mp chart.open_target _ (chart.map_source hpoint)
  let localBall := ball (chart point) radius
  let neigh := chart.symm '' localBall
  have hneigh : IsOpen neigh := chart.isOpen_image_symm_of_subset_target isOpen_ball hball
  have hpm : point ∈ neigh := ⟨chart point, mem_ball_self hr, chart.left_inv hpoint⟩
  obtain ⟨pivot, hpivot, hoff⟩ := exists_off_vertical_in_ball (chart point) hr
  refine ⟨neigh, hneigh, hpm, ?_⟩
  have leg (start : ℂ) (hs : start ∈ localBall) :
      FiniteJoined mark (chart.symm start) (chart.symm pivot) := by
    let planar := Path.segment start pivot
    have hsub : range planar ⊆ chart.target := by
      apply Subset.trans _ hball
      rw [show planar = _ from rfl, Path.range_segment]
      exact (convex_ball _ _).segment_subset hs hpivot
    let pull := planar.map' (chart.continuousOn_symm.mono hsub)
    refine ⟨pull, ((finite_vertical_segment start pivot hoff).image chart.symm).subset ?_⟩
    rintro value ⟨hvalue, t, rfl⟩
    have hmem : planar t ∈ chart.target := hsub (mem_range_self t)
    refine ⟨planar t, ⟨?_, mem_range_self t⟩, rfl⟩
    change (planar t).re = 0
    rw [← chart.right_inv hmem]
    exact hline _ ⟨chart.map_target hmem, hvalue⟩
  rintro value ⟨z, hz, rfl⟩
  have hfirst := leg (chart point) (mem_ball_self hr)
  rw [chart.left_inv hpoint] at hfirst
  exact hfirst.trans (leg z hz).symm

theorem finiteJoined_unitBall {mark : Set ℂ} (hclosed : IsClosed mark)
    (hchart : ∀ point ∈ ball (0 : ℂ) 1 ∩ mark,
      ∃ chart : OpenPartialHomeomorph ℂ ℂ, point ∈ chart.source ∧
        ∀ value ∈ chart.source ∩ mark, (chart value).re = 0)
    (start finish : ball (0 : ℂ) 1) :
    ∃ path : Path (start : ℂ) (finish : ℂ), range path ⊆ ball 0 1 ∧
      (mark ∩ range path).Finite := by
  let U : TopologicalSpace.Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
  have hne : Nonempty U := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
  let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp
    (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected
  let mark' : Set U := Subtype.val ⁻¹' mark
  obtain ⟨path, hfin⟩ := finiteJoined_of_planar_charts mark' (fun point => by
    have chooseChart : ∃ chart : OpenPartialHomeomorph ℂ ℂ, (point : ℂ) ∈ chart.source ∧
      ∀ value ∈ chart.source ∩ mark, (chart value).re = 0 := by
      by_cases hp : (point : ℂ) ∈ mark
      · exact hchart point ⟨point.property, hp⟩
      · exact ⟨OpenPartialHomeomorph.ofSet markᶜ hclosed.isOpen_compl, hp,
          fun _ h => False.elim (h.1 h.2)⟩
    obtain ⟨chart, hp, hl⟩ := chooseChart
    refine ⟨chart.subtypeRestr hne, ?_, ?_⟩
    · rwa [OpenPartialHomeomorph.subtypeRestr_source]
    · intro value hv
      rw [OpenPartialHomeomorph.subtypeRestr_source] at hv
      exact hl value ⟨hv.1, hv.2⟩) (show U from start) (show U from finish)
  refine ⟨path.map continuous_subtype_val, ?_, (hfin.image Subtype.val).subset ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (path t).property
  · rintro _ ⟨hp, t, rfl⟩
    exact ⟨path t, ⟨hp, mem_range_self t⟩, rfl⟩

private theorem inward_leg {mark : Set ℂ} (hclosed : IsClosed mark) {endpoint : ℂ}
    (hnorm : ‖endpoint‖ = 1) (hoff : endpoint ∉ mark) :
    ∃ middle : ball (0 : ℂ) 1, ∃ path : Path endpoint (middle : ℂ),
      range path ⊆ ball 0 1 ∪ {endpoint} ∧ Disjoint mark (range path) := by
  obtain ⟨radius, hr, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl endpoint hoff
  let step := min radius 1 / 2
  have hstep : 0 < step := half_pos (lt_min hr zero_lt_one)
  have hsmall : step < 1 := (div_le_div_of_nonneg_right (min_le_right radius 1) (by norm_num)).trans_lt (by norm_num)
  have hdist : step < radius :=
    (div_le_div_of_nonneg_right (min_le_left radius 1) (by norm_num)).trans_lt (by linarith)
  let next := (1 - step) • endpoint
  have hnext : next ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, show next = _ from rfl, norm_smul, hnorm, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hnear : next ∈ ball endpoint radius := by
    rw [mem_ball, dist_eq_norm]
    change ‖(1 - step) • endpoint - endpoint‖ < radius
    have heq : (1 - step) • endpoint - endpoint = (-step) • endpoint := by
      rw [sub_smul, one_smul, sub_sub_cancel_left, neg_smul]
    rw [heq, norm_smul, norm_neg, hnorm, mul_one, Real.norm_of_nonneg hstep.le]
    exact hdist
  let path := Path.segment endpoint next
  refine ⟨⟨next, hnext⟩, path, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    by_cases h : t = 0
    · subst t
      exact Or.inr (show path 0 = endpoint from path.source)
    · have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1
        (fun hval => h (Subtype.ext hval.symm))
      have hprod : 0 < (t : ℝ) * step := mul_pos ht hstep
      have hle : (t : ℝ) * step ≤ step := mul_le_of_le_one_left hstep.le t.property.2
      left
      have heq : path t = (1 - (t : ℝ) * step) • endpoint := by
        rw [show path = _ from rfl, Path.segment_apply, AffineMap.lineMap_apply_module]
        change (1 - (t : ℝ)) • endpoint + (t : ℝ) • ((1 - step) • endpoint) = _
        rw [smul_smul, ← add_smul]
        congr 1 <;> ring
      rw [heq, mem_ball_zero_iff, norm_smul, hnorm, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
  · apply Set.disjoint_left.mpr
    intro point hp hpp
    have hs : range path ⊆ ball endpoint radius := by
      rw [show path = _ from rfl, Path.range_segment]
      exact (convex_ball _ _).segment_subset (mem_ball_self hr) hnear
    exact hball (hs hpp) hp

theorem exists_finite_crosscut {mark : Set ℂ} (hclosed : IsClosed mark)
    (hchart : ∀ point ∈ ball (0 : ℂ) 1 ∩ mark,
      ∃ chart : OpenPartialHomeomorph ℂ ℂ, point ∈ chart.source ∧
        ∀ value ∈ chart.source ∩ mark, (chart value).re = 0)
    {start finish : ℂ} (hne : start ≠ finish) (hs : ‖start‖ = 1) (ht : ‖finish‖ = 1)
    (hstart : start ∉ mark) (hfinish : finish ∉ mark) :
    ∃ arc : I → ℂ, IsArcMap arc ∧ arc 0 = start ∧ arc 1 = finish ∧
      (∀ t, t ≠ 0 → t ≠ 1 → ‖arc t‖ < 1) ∧ (mark ∩ range arc).Finite := by
  obtain ⟨start', first, hfirst, hfirstMark⟩ := inward_leg hclosed hs hstart
  obtain ⟨finish', last, hlast, hlastMark⟩ := inward_leg hclosed ht hfinish
  obtain ⟨middle, hmid, hfin⟩ := finiteJoined_unitBall hclosed hchart start' finish'
  let path := first.trans (middle.trans last.symm)
  have hpath : range path ⊆ ball 0 1 ∪ ({start, finish} : Set ℂ) := by
    simp only [path, Path.trans_range, Path.symm_range]
    rintro point (hp | hp | hp)
    · rcases hfirst hp with hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
    · exact Or.inl (hmid hp)
    · rcases hlast hp with hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inr hp)
  have hpathFin : (mark ∩ range path).Finite := by
    apply hfin.subset
    intro point hp
    refine ⟨hp.1, ?_⟩
    have hr := hp.2
    simp only [path, Path.trans_range, Path.symm_range] at hr
    rcases hr with hr | hr | hr
    · exact False.elim (Set.disjoint_left.mp hfirstMark hp.1 hr)
    · exact hr
    · exact False.elim (Set.disjoint_left.mp hlastMark hp.1 hr)
  obtain ⟨arc, hc, hi, h0, h1, hsub⟩ := exists_arc_of_path path.continuous
    (by simpa only [path.source, path.target] using hne)
  rw [path.source] at h0
  rw [path.target] at h1
  refine ⟨arc, ⟨hc, hi⟩, h0, h1, ?_, hpathFin.subset (inter_subset_inter_right mark hsub)⟩
  intro t hz ho
  rcases hpath (hsub (mem_range_self t)) with hb | hb
  · exact mem_ball_zero_iff.mp hb
  · rcases hb with hb | hb
    · exact False.elim (hz (hi ((mem_singleton_iff.mp hb).trans h0.symm)))
    · exact False.elim (ho (hi ((mem_singleton_iff.mp hb).trans h1.symm)))

end OMA.FiniteIntersections


namespace OMA.FiniteIntersections

open Set Topology Metric PaperLib.GraphMinor.Surface
open scoped unitInterval

universe u

theorem extend_chart_disk {Surface : Type u} [TopologicalSpace Surface] [T2Space Surface]
    (chart : OpenPartialHomeomorph Surface ℂ) (hball : closedBall (0 : ℂ) 1 ⊆ chart.target)
    (motion : AmbientMotion (closedBall (0 : ℂ) 1))
    (hfix : ∀ time (point : closedBall (0 : ℂ) 1), ‖(point : ℂ)‖ = 1 →
      motion.atTime time point = point) :
    ∃ move : AmbientMotion Surface,
      (∀ time (point : closedBall (0 : ℂ) 1), move.atTime time (chart.symm point) =
        chart.symm (motion.atTime time point)) ∧
      ∀ time point, point ∉ chart.symm '' ball 0 1 → move.atTime time point = point := by
  let embed : closedBall (0 : ℂ) 1 → Surface := fun point => chart.symm point
  have hcnt : Continuous embed := (chart.continuousOn_symm.mono hball).domRestrict
  have hcompact : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  let _ := isCompact_iff_compactSpace.mp hcompact
  have hemb : IsClosedEmbedding embed := hcnt.isClosedEmbedding fun first second he =>
    Subtype.ext (chart.symm.injOn (hball first.property) (hball second.property) he)
  refine motion.extend_closed hemb (chart.isOpen_image_symm_of_subset_target
    isOpen_ball (ball_subset_closedBall.trans hball)) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, ball_subset_closedBall hz⟩, rfl⟩
  · intro time point hp
    refine hfix time point (le_antisymm (mem_closedBall_zero_iff.mp point.property) ?_)
    by_contra! hlt
    exact hp ⟨point, mem_ball_zero_iff.mpr hlt, rfl⟩

theorem repair_crosscut_in_chart {Surface : Type u} [TopologicalSpace Surface] [T2Space Surface]
    (chart : OpenPartialHomeomorph Surface ℂ) (hball : closedBall (0 : ℂ) 1 ⊆ chart.target)
    {mark : Set Surface} (hclosed : IsClosed mark)
    (hflat : ∀ point ∈ mark ∩ (chart.symm '' ball (0 : ℂ) 1),
      ∃ flat : OpenPartialHomeomorph Surface ℂ, point ∈ flat.source ∧
        ∀ value ∈ flat.source ∩ mark, (flat value).re = 0)
    {arc : I → ℂ} (hArc : IsArcMap arc) (hzero : ‖arc 0‖ = 1) (hone : ‖arc 1‖ = 1)
    (hInside : ∀ t, t ≠ 0 → t ≠ 1 → ‖arc t‖ < 1)
    (hzeroMark : chart.symm (arc 0) ∉ mark) (honeMark : chart.symm (arc 1) ∉ mark) :
    ∃ motion : AmbientMotion Surface,
      (∀ time point, point ∉ chart.symm '' ball 0 1 → motion.atTime time point = point) ∧
      (mark ∩ range (motion.atTime 1 ∘ chart.symm ∘ arc)).Finite := by
  let diskMark := closedBall (0 : ℂ) 1 ∩ chart.symm ⁻¹' mark
  have hMark : IsClosed diskMark := (chart.continuousOn_symm.mono hball).preimage_isClosed_of_isClosed
    isClosed_closedBall hclosed
  have hlocal : ∀ point ∈ ball (0 : ℂ) 1 ∩ diskMark,
      ∃ flat : OpenPartialHomeomorph ℂ ℂ, point ∈ flat.source ∧
        ∀ value ∈ flat.source ∩ diskMark, (flat value).re = 0 := by
    intro point hp
    obtain ⟨flat, hflat, hline⟩ := hflat (chart.symm point)
      ⟨hp.2.2, mem_image_of_mem chart.symm hp.1⟩
    refine ⟨chart.symm.trans flat, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hball hp.2.1, hflat⟩
    · intro value hv
      have hdom := hv.1
      rw [OpenPartialHomeomorph.trans_source] at hdom
      exact hline _ ⟨hdom.2, hv.2.2⟩
  have hne : arc 0 ≠ arc 1 := fun h => zero_ne_one (hArc.2 h)
  obtain ⟨replacement, hrep, hrep0, hrep1, hrepInt, hfin⟩ := exists_finite_crosscut hMark hlocal
    hne hzero hone (fun h => hzeroMark h.2) (fun h => honeMark h.2)
  obtain ⟨move, hfix, heq⟩ := replace_unit_crosscut hArc hrep hrep0 hrep1 hzero hone hInside hrepInt
  obtain ⟨isotopy, htimeone, hisoFix⟩ := alexander_closedBall move hfix
  obtain ⟨motion, hDisk, hout⟩ := extend_chart_disk chart hball isotopy hisoFix
  have hmem {param : I} : arc param ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    by_cases h : param = 0
    · rw [h, hzero]
    by_cases h' : param = 1
    · rw [h', hone]
    exact (hInside param h h').le
  refine ⟨motion, hout, (hfin.image chart.symm).subset ?_⟩
  rintro point ⟨hp, param, rfl⟩
  let diskPoint : closedBall (0 : ℂ) 1 := ⟨arc param, hmem⟩
  have hcalc : motion.atTime 1 (chart.symm (arc param)) = chart.symm (replacement param) := by
    change motion.atTime 1 (chart.symm diskPoint) = chart.symm (replacement param)
    rw [hDisk, htimeone, heq param diskPoint rfl]
  change motion.atTime 1 (chart.symm (arc param)) ∈ mark at hp
  rw [hcalc] at hp
  refine ⟨replacement param, ⟨⟨?_, hp⟩, mem_range_self param⟩, hcalc.symm⟩
  rw [mem_closedBall_zero_iff]
  by_cases h : param = 0
  · rw [h, hrep0, hzero]
  by_cases h' : param = 1
  · rw [h', hrep1, hone]
  exact (hrepInt param h h').le

end OMA.FiniteIntersections

namespace OMA.FiniteIntersections

open Set Topology Metric PaperLib.GraphMinor.Surface
open scoped unitInterval Manifold

universe u

noncomputable def planeAffine (center : ℂ) (width height : ℝ)
    (hwidth : width ≠ 0) (hheight : height ≠ 0) : ℂ ≃ₜ ℂ where
  toFun point := ⟨center.re + width * point.re, center.im + height * point.im⟩
  invFun point := ⟨(point.re - center.re) / width, (point.im - center.im) / height⟩
  left_inv point := Complex.ext (by dsimp; field_simp; ring)
    (by dsimp; field_simp; ring)
  right_inv point := Complex.ext (by dsimp; field_simp; ring)
    (by dsimp; field_simp; ring)
  continuous_toFun := by
    change Continuous (fun point : ℂ => Complex.equivRealProdCLM.symm
      (center.re + width * point.re, center.im + height * point.im))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.add (continuous_const.mul Complex.continuous_re)).prodMk
        (continuous_const.add (continuous_const.mul Complex.continuous_im)))
  continuous_invFun := by
    change Continuous (fun point : ℂ => Complex.equivRealProdCLM.symm
      ((point.re - center.re) / width, (point.im - center.im) / height))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((Complex.continuous_re.sub continuous_const).div_const _).prodMk
        ((Complex.continuous_im.sub continuous_const).div_const _))

theorem move_off_mark {Surface : Type u} [TopologicalSpace Surface] [T2Space Surface]
    {mark : Set Surface} {point : Surface} {U : Set Surface} (hU : IsOpen U) (hp : point ∈ U)
    (flat : OpenPartialHomeomorph Surface ℂ) (hpoint : point ∈ flat.source)
    (hline : ∀ value ∈ flat.source ∩ mark, (flat value).re = 0) :
    ∃ move : AmbientMotion Surface, move.atTime 1 point ∉ mark ∧
      ∀ time value, value ∉ U → move.atTime time value = value := by
  by_cases hm : point ∈ mark
  · let chart := flat.restrOpen U hU
    have hsource : point ∈ chart.source := ⟨hpoint, hp⟩
    let center := chart point
    have hcenter : center ∈ chart.target := chart.map_source hsource
    obtain ⟨radius, hrad, hball⟩ := Metric.isOpen_iff.mp chart.open_target center hcenter
    let scale := planeAffine center (radius / 2) (radius / 2) (by positivity) (by positivity)
    have hscale (value : ℂ) : scale value = center + ((radius / 2 : ℝ) : ℂ) * value :=
      Complex.ext (by simp [scale, planeAffine, Complex.mul_re])
        (by simp [scale, planeAffine, Complex.mul_im])
    let unitChart := chart.transHomeomorph scale.symm
    have htarget : closedBall (0 : ℂ) 1 ⊆ unitChart.target := by
      intro value hv
      apply hball
      change scale value ∈ ball center radius
      rw [mem_ball, Complex.dist_eq, hscale, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity : 0 < radius / 2)]
      nlinarith [mem_closedBall_zero_iff.mp hv, norm_nonneg value]
    let dest : ℂ := (1 / 2 : ℝ)
    have hdest : ‖dest‖ < 1 := by norm_num [dest, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨push, hpush, hbij, hzero, hfix⟩ := exists_disc_push hdest
    let embed : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 :=
      fun z => ⟨push z, hbij.mapsTo z.property⟩
    have hcont : Continuous embed := (hpush.comp continuous_subtype_val).subtype_mk _
    have hbij' : Function.Bijective embed := by
      constructor
      · intro x y heq
        exact Subtype.ext (hbij.injOn x.property y.property (congrArg Subtype.val heq))
      · intro y
        obtain ⟨x, hx, heq⟩ := hbij.surjOn y.property
        exact ⟨⟨x, hx⟩, Subtype.ext heq⟩
    let _ := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
    let move := (Equiv.ofBijective embed hbij').toHomeomorphOfContinuousClosed hcont hcont.isClosedMap
    obtain ⟨isotopy, htimeone, hisoFix⟩ := alexander_closedBall move (by
      intro z hz
      exact Subtype.ext (hfix z (mem_sphere_zero_iff_norm.mpr hz)))
    obtain ⟨ambient, hDisk, hout⟩ := extend_chart_disk unitChart htarget isotopy hisoFix
    let orig : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    have hpre : unitChart.symm orig = point := by
      change chart.symm (scale 0) = point
      rw [hscale, mul_zero, add_zero, chart.left_inv hsource]
    refine ⟨ambient, ?_, ?_⟩
    · rw [← hpre, hDisk, htimeone]
      change chart.symm (scale (push 0)) ∉ mark
      rw [hzero]
      intro hmem
      have htar : scale dest ∈ chart.target := htarget (mem_closedBall_zero_iff.mpr hdest.le)
      have hmem' : chart.symm (scale dest) ∈ chart.source := chart.map_target htar
      have heq := hline _ ⟨hmem'.1, hmem⟩
      change (chart (chart.symm (scale dest))).re = 0 at heq
      rw [chart.right_inv htar, hscale] at heq
      have hcz : center.re = 0 := hline _ ⟨hpoint, hm⟩
      simp [Complex.mul_re, dest, hcz] at heq
      linarith
    · intro time value hvalue
      apply hout
      rintro ⟨z, hz, rfl⟩
      exact hvalue (unitChart.map_target (htarget (ball_subset_closedBall hz))).2
  · exact ⟨AmbientMotion.refl, hm, fun _ _ _ => rfl⟩

theorem finite_points_off_mark {Surface : Type u} [TopologicalSpace Surface] [T2Space Surface]
    {mark : Set Surface} (hflat : ∀ point ∈ mark, ∃ flat : OpenPartialHomeomorph Surface ℂ,
      point ∈ flat.source ∧ ∀ value ∈ flat.source ∩ mark, (flat value).re = 0)
    (vertices : Finset Surface) : ∃ move : AmbientMotion Surface,
      ∀ point ∈ vertices, move.atTime 1 point ∉ mark := by
  classical
  induction vertices using Finset.induction_on with
  | empty => exact ⟨AmbientMotion.refl, by simp⟩
  | @insert point vertices hfresh ih =>
    obtain ⟨before, hbefore⟩ := ih
    let image := before.atTime 1 '' (↑vertices : Set Surface)
    by_cases hm : before.atTime 1 point ∈ mark
    · obtain ⟨flat, hpoint, hline⟩ := hflat _ hm
      have hopen : IsOpen imageᶜ := ((vertices.finite_toSet.image _).isClosed).isOpen_compl
      have hp : before.atTime 1 point ∈ imageᶜ := by
        rintro ⟨other, ho, heq⟩
        exact hfresh ((before.slice 1).injective heq ▸ ho)
      obtain ⟨move, hmove, hfix⟩ := move_off_mark hopen hp flat hpoint hline
      refine ⟨before.trans move, ?_⟩
      intro value hv
      rw [AmbientMotion.trans_atTime]
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hmove
      · rw [hfix 1 _ (by simpa [image] using mem_image_of_mem (before.atTime 1) hv)]
        exact hbefore value hv
    · exact ⟨before, fun value hv => (Finset.mem_insert.1 hv).elim
        (fun heq => heq.symm ▸ hm) (hbefore value)⟩

theorem interval_map_range {start finish : I} (hle : start ≤ finish) :
    range (Icc.convexComb start finish) = Icc start finish := by
  apply Subset.antisymm
  · rintro _ ⟨param, rfl⟩
    exact ⟨Icc.le_convexComb hle param, Icc.convexComb_le hle param⟩
  · intro point hp
    rw [Icc.eq_convexComb hp.1 hp.2]
    exact mem_range_self _

theorem interval_map_strictMono {start finish : I} (hlt : start < finish) :
    StrictMono (Icc.convexComb start finish) := by
  intro first second hfs
  change (first : ℝ) < second at hfs
  change (start : ℝ) < finish at hlt
  rw [← Subtype.coe_lt_coe]
  simp only [Icc.coe_convexComb]
  nlinarith [mul_pos (sub_pos.mpr hfs) (sub_pos.mpr hlt)]

theorem interval_map_interior {start finish : I} (hlt : start < finish) :
    Icc.convexComb start finish '' Ioo 0 1 = Ioo start finish := by
  apply Subset.antisymm
  · rintro _ ⟨param, hp, rfl⟩
    have hmono := interval_map_strictMono hlt
    simpa using And.intro (hmono hp.1) (hmono hp.2)
  · intro point hp
    have hm : point ∈ range (Icc.convexComb start finish) := by
      rw [interval_map_range hlt.le]
      exact Ioo_subset_Icc_self hp
    obtain ⟨param, rfl⟩ := hm
    refine ⟨param, ⟨?_, ?_⟩, rfl⟩
    · apply lt_of_le_of_ne (show (0 : I) ≤ param from param.property.1)
      rintro rfl
      simpa using hp.1
    · apply lt_of_le_of_ne (show param ≤ (1 : I) from param.property.2)
      rintro rfl
      simpa using hp.2

theorem norm_of_re_zero {value : ℂ} (h : value.re = 0) : ‖value‖ = |value.im| := by
  rw [Complex.norm_def, Complex.normSq_apply, h, zero_mul, zero_add, ← pow_two,
    Real.sqrt_sq_eq_abs]

theorem ellipse_chart {Surface : Type u} [TopologicalSpace Surface]
    (flat : OpenPartialHomeomorph Surface ℂ) {arc : I → Surface} {start finish : I}
    (hab : start < finish) (hsource : ∀ t ∈ Icc start finish, arc t ∈ flat.source)
    (hcont : Continuous fun t => flat (arc t)) (hline : ∀ t, (flat (arc t)).re = 0)
    (hmono : StrictMono fun t => (flat (arc t)).im) :
    ∃ chart : OpenPartialHomeomorph Surface ℂ,
      chart.source = flat.source ∧ closedBall (0 : ℂ) 1 ⊆ chart.target ∧
      ‖chart (arc start)‖ = 1 ∧ ‖chart (arc finish)‖ = 1 ∧
      (∀ t ∈ Ioo start finish, ‖chart (arc t)‖ < 1) ∧
      (∀ t, arc t ∈ chart.symm '' ball (0 : ℂ) 1 → t ∈ Ioo start finish) := by
  let low := (flat (arc start)).im
  let high := (flat (arc finish)).im
  have hlo : low < high := hmono hab
  let center : ℂ := ⟨0, (low + high) / 2⟩
  let radius := (high - low) / 2
  have hrad : 0 < radius := by dsimp [radius]; linarith
  let segment := (fun t => flat (arc t)) '' Icc start finish
  have hsegment : segment ⊆ flat.target := by
    rintro _ ⟨param, hp, rfl⟩
    exact flat.map_source (hsource param hp)
  obtain ⟨delta, hdelta, hthick⟩ := (isCompact_Icc.image hcont).exists_thickening_subset_open
    flat.open_target hsegment
  let scale := planeAffine center (delta / 2) radius (by positivity) hrad.ne'
  let chart := flat.transHomeomorph scale.symm
  have hball : closedBall (0 : ℂ) 1 ⊆ chart.target := by
    intro value hv
    change scale value ∈ flat.target
    apply hthick
    have hb := mem_closedBall_zero_iff.mp hv
    have him := abs_le.mp ((Complex.abs_im_le_norm value).trans hb)
    have hp : center.im + radius * value.im ∈ Icc low high := by
      change low ≤ (low + high) / 2 + radius * value.im ∧
        (low + high) / 2 + radius * value.im ≤ high
      constructor <;> nlinarith [mul_nonneg hrad.le (sub_nonneg.mpr him.1),
        mul_nonneg hrad.le (sub_nonneg.mpr him.2), show 2 * radius = high - low by dsimp [radius]; ring]
    obtain ⟨param, hp', heq⟩ := intermediate_value_Icc hab.le
      (Complex.continuous_im.comp hcont).continuousOn hp
    change (flat (arc param)).im = _ at heq
    have hdiff : scale value - flat (arc param) = (((delta / 2) * value.re : ℝ) : ℂ) :=
      Complex.ext (by change 0 + delta / 2 * value.re - (flat (arc param)).re = _; simp [hline])
        (by change center.im + radius * value.im - (flat (arc param)).im = _; simp [heq])
    refine mem_thickening_iff.mpr ⟨flat (arc param), ⟨param, hp', rfl⟩, ?_⟩
    rw [Complex.dist_eq, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < delta / 2)]
    nlinarith [(Complex.abs_re_le_norm value).trans hb]
  have hre (t : I) : (chart (arc t)).re = 0 := by
    change ((flat (arc t)).re - 0) / (delta / 2) = 0
    rw [hline, sub_zero, zero_div]
  have him (t : I) : (chart (arc t)).im = ((flat (arc t)).im - (low + high) / 2) / radius := rfl
  have hstart : (chart (arc start)).im = -1 := by
    rw [him, div_eq_iff hrad.ne']
    change low - (low + high) / 2 = -1 * ((high - low) / 2)
    ring
  have hfinish : (chart (arc finish)).im = 1 := by
    rw [him, div_eq_iff hrad.ne']
    change high - (low + high) / 2 = 1 * ((high - low) / 2)
    ring
  have hmono' : StrictMono fun t => (chart (arc t)).im := by
    intro first second hlt
    simpa only [him, div_lt_div_iff_of_pos_right hrad, sub_lt_sub_iff_right] using hmono hlt
  refine ⟨chart, rfl, hball, ?_, ?_, ?_, ?_⟩
  · rw [norm_of_re_zero (hre start), hstart, abs_neg, abs_one]
  · rw [norm_of_re_zero (hre finish), hfinish, abs_one]
  · intro t ht
    rw [norm_of_re_zero (hre t), abs_lt, ← hstart, ← hfinish]
    exact ⟨hmono' ht.1, hmono' ht.2⟩
  · rintro t ⟨value, hv, heq⟩
    have hval : value ∈ chart.target := hball (ball_subset_closedBall hv)
    have hi : chart (arc t) = value := by rw [← heq, chart.right_inv hval]
    have hnorm : ‖chart (arc t)‖ < 1 := hi ▸ mem_ball_zero_iff.mp hv
    rw [norm_of_re_zero (hre t), abs_lt, ← hstart, ← hfinish] at hnorm
    exact ⟨hmono'.lt_iff_lt.mp hnorm.1, hmono'.lt_iff_lt.mp hnorm.2⟩

end OMA.FiniteIntersections

namespace OMA.FiniteIntersections

open Set Topology
open scoped unitInterval Manifold

universe u

def unitCircleParam (param : I) : UnitAddCircle := ((param : ℝ) : UnitAddCircle)

theorem continuous_unitCircleParam : Continuous unitCircleParam :=
  (AddCircle.continuous_mk' 1).comp continuous_subtype_val

theorem unitCircleParam_surjective : Function.Surjective unitCircleParam := by
  intro point
  have hcov : ((↑) : ℝ → UnitAddCircle) '' Icc 0 1 = univ := by
    simpa using AddCircle.coe_image_Icc_eq (1 : ℝ) 0
  obtain ⟨param, hp, heq⟩ := hcov.symm ▸ (mem_univ point)
  exact ⟨⟨param, hp⟩, heq⟩

theorem unitCircleParam_eq_of_interior {first second : I} (hfirst : first ∈ Ioo 0 1)
    (heq : unitCircleParam first = unitCircleParam second) : first = second := by
  apply Subtype.ext
  by_cases hs : (second : ℝ) < 1
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      ⟨first.property.1, by simpa using hfirst.2⟩
      ⟨second.property.1, by simpa using hs⟩).mp heq
  · have hs' : (second : ℝ) = 1 := le_antisymm second.property.2 (le_of_not_gt hs)
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (a := (0 : ℝ)) (p := 1)
      ⟨hfirst.1, by simpa using first.property.2⟩
      ⟨by rw [hs']; exact zero_lt_one, by simpa using second.property.2⟩).mp heq

theorem isOpen_unitCircleParam_image_Ioo (left right : I) :
    IsOpen (unitCircleParam '' Ioo left right) := by
  have heq : unitCircleParam '' Ioo left right =
      ((↑) : ℝ → UnitAddCircle) '' Ioo (left : ℝ) (right : ℝ) := by
    ext value
    constructor
    · rintro ⟨param, hp, rfl⟩
      exact ⟨param, hp, rfl⟩
    · rintro ⟨param, hp, rfl⟩
      exact ⟨⟨param, left.property.1.trans hp.1.le, hp.2.le.trans right.property.2⟩, hp, rfl⟩
  rw [heq]
  exact QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

theorem exists_chart_partition {Surface : Type u} [TopologicalSpace Surface]
    [ChartedSpace (EuclideanHalfSpace 2) Surface] (curve : C(UnitAddCircle, Surface))
    (hint : range curve ⊆ (𝓡∂ 2).interior Surface) :
    ∃ (count : ℕ) (edge : Fin count → I → UnitAddCircle)
      (chart : Fin count → OpenPartialHomeomorph Surface ℂ) (movable : Fin count → Set UnitAddCircle),
      (∀ i, Continuous (edge i)) ∧
      (∀ i, (Function.Injective (edge i) ∧ movable i = edge i '' Ioo 0 1) ∨
        ((∀ t, edge i t = edge i 0) ∧ movable i = ∅)) ∧
      (∀ i, IsOpen (movable i)) ∧
      (∀ i t, curve (edge i t) ∈ (chart i).source) ∧
      (⋃ i, range (edge i)) = univ ∧
      Pairwise (fun i j => Disjoint (movable i) (range (edge j))) := by
  let family (i : OpenPartialHomeomorph Surface ℂ × Bool) : Set I :=
    (curve ∘ unitCircleParam) ⁻¹' i.1.source ∩ {if i.2 then 0 else 1}ᶜ
  have hc : Continuous (curve ∘ unitCircleParam) := curve.continuous.comp continuous_unitCircleParam
  obtain ⟨cuts, hzero, hmono, ⟨count, hend⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := family)
      (fun i => (i.1.open_source.preimage hc).inter isClosed_singleton.isOpen_compl) (by
        intro param _
        obtain ⟨chart, hchart⟩ := exists_complex_chart (curve (unitCircleParam param))
          (hint (mem_range_self _))
        by_cases hp : param = 0
        · exact mem_iUnion.2 ⟨(chart, false), hchart, by simp [hp, zero_ne_one]⟩
        · exact mem_iUnion.2 ⟨(chart, true), hchart, by simpa using hp⟩)
  choose chosen hchosen using hsub
  let line (i : Fin count) := Icc.convexComb (cuts i) (cuts (i + 1))
  let edge (i : Fin count) := unitCircleParam ∘ line i
  let movable (i : Fin count) := unitCircleParam '' Ioo (cuts i) (cuts (i + 1))
  have hle (i : Fin count) : cuts i ≤ cuts (i + 1) := hmono (Nat.le_succ _)
  have hmem (i : Fin count) (t : I) : line i t ∈ Icc (cuts i) (cuts (i + 1)) :=
    ⟨Icc.le_convexComb (hle i) t, Icc.convexComb_le (hle i) t⟩
  have hconst {i : Fin count} (hi : cuts i = cuts (i + 1)) (t : I) : edge i t = edge i 0 := by
    simp [edge, line, ← hi]
  refine ⟨count, edge, fun i => (chosen i).1, movable,
    fun i => continuous_unitCircleParam.comp (Icc.continuous_convexComb _ _), ?_,
    fun i => isOpen_unitCircleParam_image_Ioo _ _,
    fun i t => (hchosen i (hmem i t)).1, ?_, ?_⟩
  · intro i
    by_cases hlt : cuts i < cuts (i + 1)
    · refine Or.inl ⟨?_, ?_⟩
      · intro first second heq
        apply (interval_map_strictMono hlt).injective
        apply Subtype.ext
        have havoid (t : I) := (hchosen i (hmem i t)).2
        cases hb : (chosen i).2
        · have ht (t : I) : (line i t : ℝ) < 1 := by
            apply lt_of_le_of_ne (line i t).property.2
            intro he
            exact havoid t (by simp [hb, show line i t = 1 from Subtype.ext he])
          exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
            ⟨(line i first).property.1, by simpa using ht first⟩
            ⟨(line i second).property.1, by simpa using ht second⟩).mp heq
        · have ht (t : I) : 0 < (line i t : ℝ) := by
            apply lt_of_le_of_ne (line i t).property.1
            intro he
            exact havoid t (by simp [hb, show line i t = 0 from Subtype.ext he.symm])
          exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (a := 0)
            ⟨ht first, by simpa using (line i first).property.2⟩
            ⟨ht second, by simpa using (line i second).property.2⟩).mp heq
      · change _ = (unitCircleParam ∘ Icc.convexComb (cuts i) (cuts (i + 1))) '' Ioo 0 1
        rw [image_comp, interval_map_interior hlt]
    · have heq := le_antisymm (hle i) (le_of_not_gt hlt)
      exact Or.inr ⟨hconst heq, by simp [movable, ← heq]⟩
  · apply Subset.antisymm (subset_univ _)
    intro point _
    obtain ⟨param, rfl⟩ := unitCircleParam_surjective point
    have hcover (bound : ℕ) (hb : 0 < bound) {param : I} (hp : param ≤ cuts bound) :
        ∃ index < bound, param ∈ Icc (cuts index) (cuts (index + 1)) := by
      induction bound with
      | zero => omega
      | succ bound ih =>
        by_cases h : param ≤ cuts bound
        · by_cases hb0 : bound = 0
          · subst bound
            exact ⟨0, Nat.zero_lt_succ _, ⟨hzero.symm ▸ param.property.1, hp⟩⟩
          · obtain ⟨index, hindex, hi⟩ := ih (by omega) h
            exact ⟨index, by omega, hi⟩
        · exact ⟨bound, Nat.lt_succ_self _, ⟨(lt_of_not_ge h).le, hp⟩⟩
    have hpos : 0 < count := by
      by_contra! h
      have he := hend 0 h
      rw [hzero] at he
      exact zero_ne_one he
    have hparam : param ≤ cuts count := by
      rw [hend count le_rfl]
      exact param.property.2
    obtain ⟨index, hindex, hi⟩ := hcover count hpos hparam
    have hr : param ∈ range (line ⟨index, hindex⟩) := by
      rw [show line ⟨index, hindex⟩ = _ from rfl, interval_map_range (hle ⟨index, hindex⟩)]
      exact hi
    obtain ⟨t, rfl⟩ := hr
    exact mem_iUnion.2 ⟨⟨index, hindex⟩, mem_range_self t⟩
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨param, hp, rfl⟩ ⟨t, he⟩
    have hp' : param ∈ Ioo (0 : I) 1 :=
      ⟨(cuts i).property.1.trans_lt hp.1, hp.2.trans_le (cuts (i + 1)).property.2⟩
    have heq : param = line j t := unitCircleParam_eq_of_interior hp' he.symm
    have ht := hmem j t
    rw [← heq] at ht
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact (not_lt_of_ge ((hmono (show (i : ℕ) + 1 ≤ j from hlt)).trans ht.1)) hp.2
    · exact (not_lt_of_ge (ht.2.trans (hmono (show (j : ℕ) + 1 ≤ i from hlt)))) hp.1

end OMA.FiniteIntersections

namespace OMA.FiniteIntersections

open Set Topology Metric PaperLib.GraphMinor.Surface
open scoped unitInterval Manifold

universe u v

theorem clean_end_intervals {Surface : Type u} [TopologicalSpace Surface]
    {mark : Set Surface} (hclosed : IsClosed mark) {arc : I → Surface}
    (hcont : Continuous arc) (hzero : arc 0 ∉ mark) (hone : arc 1 ∉ mark) :
    ∃ start finish : I, 0 < start ∧ start < finish ∧ finish < 1 ∧
      (∀ t ≤ start, arc t ∉ mark) ∧ (∀ t ≥ finish, arc t ∉ mark) := by
  let clean := arc ⁻¹' markᶜ
  have ho : IsOpen clean := hclosed.isOpen_compl.preimage hcont
  let half : I := ⟨1 / 2, by norm_num⟩
  have hh0 : 0 < half := by change (0 : ℝ) < 1 / 2; norm_num
  have hh1 : half < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨left, hl, hleft⟩ := exists_Ico_subset_of_mem_nhds' (ho.mem_nhds (show 0 ∈ clean from hzero)) hh0
  obtain ⟨right, hr, hright⟩ := exists_Ioc_subset_of_mem_nhds' (ho.mem_nhds (show 1 ∈ clean from hone)) hh1
  obtain ⟨start, hs0, hsl⟩ := exists_between hl.1
  obtain ⟨finish, hrf, hf1⟩ := exists_between hr.2
  refine ⟨start, finish, hs0, hsl.trans_le (hl.2.trans (hr.1.trans hrf.le)), hf1, ?_, ?_⟩
  · intro t ht
    exact hleft ⟨t.property.1, ht.trans_lt hsl⟩
  · intro t ht
    exact hright ⟨hrf.trans_le ht, t.property.2⟩

theorem repair_circle_edge {Surface : Type u} [TopologicalSpace Surface] [T2Space Surface]
    {Parameters : Type v} [TopologicalSpace Parameters] [CompactSpace Parameters]
    {mark : Set Surface} (hclosed : IsClosed mark)
    (hflat : ∀ point ∈ mark, ∃ flat : OpenPartialHomeomorph Surface ℂ, point ∈ flat.source ∧
      ∀ value ∈ flat.source ∩ mark, (flat value).re = 0)
    {curve : Parameters → Surface} (hcurve : Continuous curve) (hinj : Function.Injective curve)
    {edge : I → Parameters} (hedge : Continuous edge) (heinj : Function.Injective edge)
    (hopen : IsOpen (edge '' Ioo 0 1)) (chart : OpenPartialHomeomorph Surface ℂ)
    (hsource : ∀ t, curve (edge t) ∈ chart.source)
    (hzero : curve (edge 0) ∉ mark) (hone : curve (edge 1) ∉ mark) :
    ∃ move : AmbientMotion Surface,
      (∀ p ∉ edge '' Ioo 0 1, move.atTime 1 (curve p) = curve p) ∧
      (mark ∩ range (move.atTime 1 ∘ curve ∘ edge)).Finite := by
  let arc := curve ∘ edge
  have harc : Continuous arc := hcurve.comp hedge
  have hinjArc : Function.Injective arc := hinj.comp heinj
  obtain ⟨start, finish, hs0, hsf, hf1, hleft, hright⟩ := clean_end_intervals hclosed harc hzero hone
  obtain ⟨flat, _, hsrc, hline, hmono⟩ := flatten_chart_arc chart harc hinjArc hsource
  let outside := curve '' (edge '' Ioo 0 1)ᶜ
  have hclosedOut : IsClosed outside := (hopen.isClosed_compl.isCompact.image hcurve).isClosed
  let flat' := flat.restrOpen outsideᶜ hclosedOut.isOpen_compl
  have hsource' (t : I) (ht : t ∈ Icc start finish) : arc t ∈ flat'.source := by
    refine ⟨hsrc t, ?_⟩
    rintro ⟨param, hp, heq⟩
    exact hp ⟨t, ⟨hs0.trans_le ht.1, ht.2.trans_lt hf1⟩, hinj heq.symm⟩
  have hcont : Continuous fun t => flat' (arc t) := flat.continuousOn.comp_continuous harc hsrc
  obtain ⟨disk, hdisk, hball, hs, hf, hint, hrev⟩ :=
    ellipse_chart flat' hsf hsource' hcont hline hmono
  let param := Icc.convexComb start finish
  let trimmed := disk ∘ arc ∘ param
  have hmaps (t : I) : arc (param t) ∈ disk.source := by
    rw [hdisk]
    exact hsource' _ ⟨Icc.le_convexComb hsf.le _, Icc.convexComb_le hsf.le _⟩
  have htrim : IsArcMap trimmed :=
    ⟨disk.continuousOn.comp_continuous (harc.comp (Icc.continuous_convexComb _ _)) hmaps,
      fun first second heq => (interval_map_strictMono hsf).injective
        (hinjArc (disk.injOn (hmaps first) (hmaps second) heq))⟩
  have htrim0 : ‖trimmed 0‖ = 1 := by simpa [trimmed, param] using hs
  have htrim1 : ‖trimmed 1‖ = 1 := by simpa [trimmed, param] using hf
  have htrimInside (t : I) (hz : t ≠ 0) (ho : t ≠ 1) : ‖trimmed t‖ < 1 := by
    apply hint
    rw [← interval_map_interior hsf]
    exact mem_image_of_mem _ ⟨lt_of_le_of_ne t.property.1 hz.symm, lt_of_le_of_ne t.property.2 ho⟩
  have hback (t : I) : disk.symm (trimmed t) = arc (param t) := disk.left_inv (hmaps t)
  obtain ⟨move, hfix, hfinite⟩ := repair_crosscut_in_chart disk hball hclosed
    (fun point hp => hflat point hp.1) htrim htrim0 htrim1 htrimInside
    (by simpa [hback, param] using hleft start le_rfl)
    (by simpa [hback, param] using hright finish le_rfl)
  refine ⟨move, ?_, hfinite.subset ?_⟩
  · intro p hp
    apply hfix
    rintro ⟨value, hv, heq⟩
    have hsrc' := disk.map_target (hball (ball_subset_closedBall hv))
    rw [heq, hdisk] at hsrc'
    exact hsrc'.2 ⟨p, hp, rfl⟩
  · rintro _ ⟨hm, t, rfl⟩
    change move.atTime 1 (arc t) ∈ mark at hm
    by_cases ht : t ∈ Icc start finish
    · have hparam : t ∈ range param := (interval_map_range hsf.le).symm ▸ ht
      obtain ⟨s, rfl⟩ := hparam
      exact ⟨hm, s, congrArg (move.atTime 1) (hback s)⟩
    · have hfixed : move.atTime 1 (arc t) = arc t := hfix _ _
        (fun h => ht (Ioo_subset_Icc_self (hrev t h)))
      rw [hfixed] at hm
      rcases not_and_or.mp ht with h | h
      · exact False.elim (hleft t (le_of_not_ge h) hm)
      · exact False.elim (hright t (le_of_not_ge h) hm)

theorem finite_intersection_motion {Surface : Type u} [TopologicalSpace Surface] [T2Space Surface]
    [ChartedSpace (EuclideanHalfSpace 2) Surface] (α β : C(UnitAddCircle, Surface))
    (ha : Function.Injective α) (hb : Function.Injective β)
    (hai : range α ⊆ (𝓡∂ 2).interior Surface) (hbi : range β ⊆ (𝓡∂ 2).interior Surface) :
    ∃ move : AmbientMotion Surface, (range α ∩ range (move.atTime 1 ∘ β)).Finite := by
  classical
  have hc : IsClosed (range α) := (isCompact_range α.continuous).isClosed
  have hflat := exists_flat_chart α ha hai
  obtain ⟨count, edge, chart, movable, hcont, hcases, hopen, hsrc, hcover, hdisj⟩ :=
    exists_chart_partition β hbi
  let starts := Finset.univ.image (fun i : Fin count => β (edge i 0))
  let finishes := Finset.univ.image (fun i : Fin count => β (edge i 1))
  obtain ⟨push, hpush⟩ := finite_points_off_mark hflat (starts ∪ finishes)
  let curve := push.atTime 1 ∘ β
  have hcurve : Continuous curve := (push.continuous_atTime 1).comp β.continuous
  have hcurveInj : Function.Injective curve := (push.slice 1).injective.comp hb
  have hstart (i : Fin count) : curve (edge i 0) ∉ range α :=
    hpush _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hfinish (i : Fin count) : curve (edge i 1) ∉ range α :=
    hpush _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hlocal (i : Fin count) (before : AmbientMotion Surface)
      (heq : EqOn (before.atTime 1 ∘ curve) curve (range (edge i))) :
      ∃ repair : AmbientMotion Surface,
        (∀ p ∉ movable i, repair.atTime 1 (before.atTime 1 (curve p)) = before.atTime 1 (curve p)) ∧
        (range α ∩ (repair.atTime 1 ∘ before.atTime 1 ∘ curve) '' range (edge i)).Finite := by
    rcases hcases i with ⟨hi, hmov⟩ | ⟨hconst, _⟩
    · rw [hmov]
      let transported := (push.slice 1).symm.transOpenPartialHomeomorph (chart i)
      have hin (t : I) : (before.atTime 1 ∘ curve) (edge i t) ∈ transported.source := by
        rw [heq (mem_range_self t), Homeomorph.transOpenPartialHomeomorph_source]
        change (push.slice 1).symm ((push.slice 1) (β (edge i t))) ∈ (chart i).source
        rw [Homeomorph.symm_apply_apply]
        exact hsrc i t
      obtain ⟨repair, hfix, hfinite⟩ := repair_circle_edge hc hflat
        ((before.continuous_atTime 1).comp hcurve) ((before.slice 1).injective.comp hcurveInj)
        (hcont i) hi (hmov ▸ hopen i) transported hin
        (heq (mem_range_self 0) ▸ hstart i) (heq (mem_range_self 1) ▸ hfinish i)
      refine ⟨repair, hfix, ?_⟩
      rw [← range_comp]
      exact hfinite
    · refine ⟨AmbientMotion.refl, fun _ _ => rfl, ?_⟩
      apply Set.Finite.subset (finite_singleton (curve (edge i 0)))
      rintro _ ⟨_, p, ⟨t, rfl⟩, rfl⟩
      change before.atTime 1 (curve (edge i t)) ∈ _
      rw [show before.atTime 1 (curve (edge i t)) = curve (edge i t) from heq (mem_range_self t)]
      exact mem_singleton_iff.mpr (congrArg curve (hconst t))
  obtain ⟨repair, hrepair⟩ := finite_inter_of_sequential_repair (range α) curve
    (fun i => range (edge i)) movable hcover hdisj hlocal
  have heq : (push.trans repair).atTime 1 ∘ β = repair.atTime 1 ∘ curve :=
    funext fun p => AmbientMotion.trans_atTime push repair 1 (β p)
  exact ⟨push.trans repair, heq.symm ▸ hrepair⟩

end OMA.FiniteIntersections

theorem OMA.solution : type_of% @OMA.S_mo_509638.main := by
  intro Surface _ _ _ _ _ α β ha hb hai hbi _ _ _
  obtain ⟨move, hmove⟩ := OMA.FiniteIntersections.finite_intersection_motion α β
    ha.injective hb.injective hai hbi
  exact ⟨move.total, move.time, move.zero, hmove⟩


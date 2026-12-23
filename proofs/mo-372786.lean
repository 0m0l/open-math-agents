import OMAStatements.S_mo_372786

-- Problem: All complex surfaces embed into a common complex manifold
-- Credit: @magician-blue

/-
For an ambient manifold of complex dimension n, vary 2n+1 blowup centers on the
Hopf surface with multipliers 1/2 and 1/3. Each center moves in one real direction,
and a further fixed center anchors the family.

The space of embeddings in this family has a second countable graph topology.
Near each embedding, evaluation at one ordinary point controls the parameter
by a Lipschitz estimate. Consequently the embeddable parameters have Hausdorff
dimension at most 2n and cannot exhaust the open parameter set.

To prove the estimate, normalize differences of nearby embeddings and take a
holomorphic limit in moving charts. The normal components at a generic point
determine the normal components everywhere. Indeed, coordinates in a maximal
independent family are meromorphic along complex curves and invariant under
the deck action. A Cauchy integral argument extends a quotient to the origin,
where the distinct weights 2^i * 3^j force the coordinates to be constant.
The remaining tangential motion descends to a vector field on the Hopf surface.
The anchor kills that field and hence every velocity of a moving center.
-/

namespace OMA.Mo372786

open OMA.S_mo_372786 MeasureTheory Set
open scoped Manifold NNReal ContDiff

structure ClosedSurface where
  carrier : Type
  [topology : TopologicalSpace carrier]
  [charts : ChartedSpace (Cn 2) carrier]
  [manifold : IsManifold 𝓘(ℂ, Cn 2) ⊤ carrier]
  [compact : CompactSpace carrier]
  [hausdorff : T2Space carrier]
  [connected : ConnectedSpace carrier]

abbrev ClosedSurface.Embeds (surface : ClosedSurface) (n : ℕ) (M : Type)
    [topology : TopologicalSpace M] [charts : ChartedSpace (Cn n) M] : Prop :=
  @EmbedsHolomorphically surface.carrier surface.topology surface.charts n M topology charts

section QuotientManifold

variable {Scalar : Type*} [NontriviallyNormedField Scalar] {Model : Type*}
  [NormedAddCommGroup Model] [NormedSpace Scalar Model] {Space Acting : Type*} [Group Acting]
  [TopologicalSpace Space] [ChartedSpace Model Space] {order : ℕ∞ω}
  [IsManifold 𝓘(Scalar, Model) order Space] [MulAction Acting Space]
  [ContinuousConstSMul Acting Space]

private abbrev orbitProjection : Space → MulAction.orbitRel.Quotient Acting Space :=
  Quotient.mk (MulAction.orbitRel Acting Space)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-295364.lean#L53
omit [IsManifold 𝓘(Scalar, Model) order Space] in
private theorem quotientTransition_contDiffOn
    (hsmooth : ∀ scalar : Acting,
      ContMDiff 𝓘(Scalar, Model) 𝓘(Scalar, Model) order (fun point : Space => scalar • point))
    {first second : OpenPartialHomeomorph (MulAction.orbitRel.Quotient Acting Space) Space}
    (hfirst : ∀ point ∈ first.source, orbitProjection (first point) = point)
    (hsecond : ∀ point ∈ second.source, orbitProjection (second point) = point)
    {chart₁ chart₂ : OpenPartialHomeomorph Space Model}
    (hchart₁ : chart₁ ∈ IsManifold.maximalAtlas 𝓘(Scalar, Model) order Space)
    (hchart₂ : chart₂ ∈ IsManifold.maximalAtlas 𝓘(Scalar, Model) order Space) :
    ContDiffOn Scalar order ((first.trans chart₁).symm.trans (second.trans chart₂))
      ((first.trans chart₁).symm.trans (second.trans chart₂)).source := by
  let transition := (first.trans chart₁).symm.trans (second.trans chart₂)
  intro coord hcoord
  have htarget : coord ∈ chart₁.target := hcoord.1.1
  let lift := chart₁.symm coord
  have hlift : lift ∈ first.target := hcoord.1.2
  let point := first.symm lift
  have hpoint : point ∈ second.source := hcoord.2.1
  have hchart₂source : second point ∈ chart₂.source := hcoord.2.2
  have hleft {sheet : OpenPartialHomeomorph (MulAction.orbitRel.Quotient Acting Space) Space}
      (hsheet : ∀ point ∈ sheet.source, orbitProjection (sheet point) = point)
      {value : Space} (hvalue : value ∈ sheet.target) :
      orbitProjection value = sheet.symm value := by
    simpa only [sheet.right_inv hvalue] using hsheet (sheet.symm value) (sheet.map_target hvalue)
  have hproj : orbitProjection (Acting := Acting) (second point) = orbitProjection lift :=
    (hsecond point hpoint).trans (hleft hfirst hlift).symm
  obtain ⟨scalar, hscalar⟩ := (MulAction.orbitRel_apply (G := Acting) (α := Space)).mp
    (Quotient.exact hproj)
  change scalar • lift = second point at hscalar
  let neighborhood : Set Space := first.target ∩ (fun value : Space => scalar • value) ⁻¹' second.target
  have hopen : IsOpen neighborhood := first.open_target.inter
    (second.open_target.preimage (continuous_const_smul scalar))
  have hxn : lift ∈ neighborhood := ⟨hlift, by
    change scalar • lift ∈ second.target
    rw [hscalar]
    exact second.map_source hpoint⟩
  have hagree {value : Space} (hvalue : value ∈ neighborhood) :
      second (first.symm value) = scalar • value := by
    have horbit : orbitProjection (Acting := Acting) (scalar • value) = orbitProjection value :=
      Quotient.sound ((MulAction.orbitRel_apply (G := Acting) (α := Space)).mpr ⟨scalar, rfl⟩)
    rw [← hleft hfirst hvalue.1, ← horbit, hleft hsecond hvalue.2, second.right_inv hvalue.2]
  let coords : Set Model := chart₁.target ∩ chart₁.symm ⁻¹' neighborhood
  have hcoords : IsOpen coords := chart₁.symm.isOpen_inter_preimage hopen
  have hlocal : transition =ᶠ[nhds coord] (fun value => chart₂ (scalar • chart₁.symm value)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨coords, hcoords.mem_nhds ⟨htarget, hxn⟩, by
      intro value hvalue
      exact congrArg chart₂ (hagree hvalue.2)⟩
  have ha := contMDiffAt_symm_of_mem_maximalAtlas hchart₁ htarget
  have hb := (hsmooth scalar).contMDiffAt (x := lift)
  have hc : ContMDiffAt 𝓘(Scalar, Model) 𝓘(Scalar, Model) order chart₂ (scalar • lift) :=
    contMDiffAt_of_mem_maximalAtlas hchart₂ (by rwa [hscalar])
  exact (((hc.comp lift hb).comp coord ha).contDiffAt.congr_of_eventuallyEq hlocal).contDiffWithinAt

theorem isManifold_orbitSpace [T2Space Space] [LocallyCompactSpace Space]
    [ProperlyDiscontinuousSMul Acting Space] [IsCancelSMul Acting Space]
    (hsmooth : ∀ scalar : Acting,
      ContMDiff 𝓘(Scalar, Model) 𝓘(Scalar, Model) order (fun point : Space => scalar • point)) :
    IsManifold 𝓘(Scalar, Model) order (MulAction.orbitRel.Quotient Acting Space) := by
  refine isManifold_of_contDiffOn 𝓘(Scalar, Model) order _ ?_
  rintro _ _ ⟨point₁, rfl⟩ ⟨point₂, rfl⟩
  have hlocal : IsLocalHomeomorph (orbitProjection (Acting := Acting) (Space := Space)) :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap.isLocalHomeomorph
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, Set.preimage_id_eq, id_eq, Set.range_id, Set.inter_univ] using
    quotientTransition_contDiffOn hsmooth
      (fun _ hpoint => hlocal.apply_localInverseAt_of_mem hpoint)
      (fun _ hpoint => hlocal.apply_localInverseAt_of_mem hpoint)
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)

-- Source: https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/Instances/QuotientManifold.lean#L358
theorem isLocalDiffeomorph_orbitProjection [T2Space Space] [LocallyCompactSpace Space]
    [ProperlyDiscontinuousSMul Acting Space] [IsCancelSMul Acting Space]
    (hsmooth : ∀ scalar : Acting,
      ContMDiff 𝓘(Scalar, Model) 𝓘(Scalar, Model) order (fun point : Space => scalar • point)) :
    IsLocalDiffeomorph 𝓘(Scalar, Model) 𝓘(Scalar, Model) order
      (orbitProjection (Acting := Acting) (Space := Space)) := by
  have := isManifold_orbitSpace hsmooth
  have hlocal : IsLocalHomeomorph (orbitProjection (Acting := Acting) (Space := Space)) :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap.isLocalHomeomorph
  intro point
  let sheet := hlocal.localInverseAt point
  let baseChart := chartAt Model point
  let coveredChart := sheet.trans baseChart
  have hbase := IsManifold.chart_mem_maximalAtlas (I := 𝓘(Scalar, Model)) (n := order) point
  have htransition (left right : Space) :
      ((hlocal.localInverseAt left).trans (chartAt Model left)).symm.trans
        ((hlocal.localInverseAt right).trans (chartAt Model right)) ∈
          contDiffGroupoid order 𝓘(Scalar, Model) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.preimage_id_eq, id_eq, Set.range_id, Set.inter_univ,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    constructor <;> exact quotientTransition_contDiffOn hsmooth
      (fun _ hpoint => hlocal.apply_localInverseAt_of_mem hpoint)
      (fun _ hpoint => hlocal.apply_localInverseAt_of_mem hpoint)
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
  have hcovered : coveredChart ∈ IsManifold.maximalAtlas 𝓘(Scalar, Model) order _ := by
    rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
    rintro _ ⟨other, rfl⟩
    exact ⟨htransition point _, htransition _ point⟩
  let localMap := baseChart.trans coveredChart.symm
  let localDiffeo : PartialDiffeomorph 𝓘(Scalar, Model) 𝓘(Scalar, Model) Space
      (MulAction.orbitRel.Quotient Acting Space) order :=
    { toPartialEquiv := localMap.toPartialEquiv
      open_source := localMap.open_source
      open_target := localMap.open_target
      contMDiffOn_toFun := (contMDiffOn_symm_of_mem_maximalAtlas hcovered).comp
        ((contMDiffOn_of_mem_maximalAtlas hbase).mono inter_subset_left) inter_subset_right
      contMDiffOn_invFun := (contMDiffOn_symm_of_mem_maximalAtlas hbase).comp
        ((contMDiffOn_of_mem_maximalAtlas hcovered).mono inter_subset_left) inter_subset_right }
  refine ⟨localDiffeo, ⟨mem_chart_source _ _, ?_⟩, ?_⟩
  · have hsource : orbitProjection (Acting := Acting) point ∈ coveredChart.source :=
      ⟨hlocal.apply_self_mem_localInverseAt_source, by
        change hlocal.localInverseAt point (orbitProjection (Acting := Acting) point) ∈ baseChart.source
        rw [hlocal.localInverseAt_apply_self]
        exact mem_chart_source _ _⟩
    have htarget := coveredChart.map_source hsource
    change baseChart (hlocal.localInverseAt point (orbitProjection (Acting := Acting) point)) ∈
      coveredChart.target at htarget
    rwa [hlocal.localInverseAt_apply_self] at htarget
  · intro value hvalue
    change value ∈ baseChart.source ∩ baseChart ⁻¹' coveredChart.target at hvalue
    change orbitProjection (Acting := Acting) value = sheet.symm (baseChart.symm (baseChart value))
    rw [baseChart.left_inv hvalue.1]
    exact (congrFun (hlocal.localInverseAt_symm point) value).symm

end QuotientManifold

abbrev Punctured (Model : Type*) [Zero Model] := {point : Model // point ≠ 0}

private theorem norm_pow_smul_le_of_contraction {Model Acting : Type*}
    [NormedAddCommGroup Model] [Group Acting] [MulAction Acting (Punctured Model)]
    (generator : Acting) {upper : ℝ} (hupper : 0 ≤ upper)
    (hcontraction : ∀ point : Punctured Model, ‖(generator • point).val‖ ≤ upper * ‖point.val‖)
    (point : Punctured Model) (exponent : ℕ) :
    ‖(generator ^ exponent • point).val‖ ≤ upper ^ exponent * ‖point.val‖ := by
  induction exponent with
  | zero => simp
  | succ exponent ih =>
    rw [pow_succ', mul_smul, pow_succ', mul_assoc]
    exact (hcontraction _).trans (mul_le_mul_of_nonneg_left ih hupper)

theorem properlyDiscontinuousSMul_punctured_of_cyclic_contraction {Model Acting : Type*}
    [NormedAddCommGroup Model] [Group Acting] [MulAction Acting (Punctured Model)]
    (generator : Acting) (hgen : Function.Surjective fun exponent : ℤ => generator ^ exponent)
    {upper : ℝ} (hupper₀ : 0 ≤ upper) (hupper₁ : upper < 1)
    (hcontraction : ∀ point : Punctured Model, ‖(generator • point).val‖ ≤ upper * ‖point.val‖) :
    ProperlyDiscontinuousSMul Acting (Punctured Model) := by
  constructor
  intro first second hcompact₁ hcompact₂
  by_cases hfirst : first.Nonempty
  swap
  · simp [Set.not_nonempty_iff_eq_empty.mp hfirst]
  by_cases hsecond : second.Nonempty
  swap
  · simp [Set.not_nonempty_iff_eq_empty.mp hsecond]
  have hescape {source target : Set (Punctured Model)} (hs : IsCompact source)
      (ht : IsCompact target) (hsne : source.Nonempty) (htne : target.Nonempty) :
      ∃ bound : ℕ, ∀ exponent ≥ bound, ∀ point ∈ source, generator ^ exponent • point ∉ target := by
    have hcont : Continuous fun point : Punctured Model => ‖point.val‖ :=
      continuous_norm.comp continuous_subtype_val
    obtain ⟨largest, _, hlarge⟩ := hs.exists_isMaxOn hsne hcont.continuousOn
    obtain ⟨smallest, _, hsmall⟩ := ht.exists_isMinOn htne hcont.continuousOn
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hupper₀ hupper₁).mul_const ‖largest.val‖
    rw [zero_mul] at hlim
    obtain ⟨bound, hbound⟩ := Filter.eventually_atTop.mp
      (hlim.eventually (gt_mem_nhds (norm_pos_iff.mpr smallest.property)))
    refine ⟨bound, fun exponent hexponent point hpoint htarget => ?_⟩
    exact (hsmall htarget).not_gt <|
      ((norm_pow_smul_le_of_contraction generator hupper₀ hcontraction point exponent).trans
        (mul_le_mul_of_nonneg_left (hlarge hpoint) (pow_nonneg hupper₀ _))).trans_lt
          (hbound exponent hexponent)
  obtain ⟨forward, hforward⟩ := hescape hcompact₁ hcompact₂ hfirst hsecond
  obtain ⟨reverse, hreverse⟩ := hescape hcompact₂ hcompact₁ hsecond hfirst
  apply ((Set.finite_Icc (a := -(reverse : ℤ)) (b := (forward : ℤ))).image
    (fun exponent => generator ^ exponent)).subset
  rintro scalar ⟨_, ⟨point, hpoint, rfl⟩, htarget⟩
  obtain ⟨exponent, rfl⟩ := hgen scalar
  change generator ^ exponent • point ∈ second at htarget
  refine ⟨exponent, ?_, rfl⟩
  change -(reverse : ℤ) ≤ exponent ∧ exponent ≤ (forward : ℤ)
  cases exponent with
  | ofNat steps =>
    rw [Int.ofNat_eq_natCast, zpow_natCast] at htarget
    rw [Int.ofNat_eq_natCast]
    have hlt : steps < forward := lt_of_not_ge fun hge => hforward steps hge point hpoint htarget
    omega
  | negSucc steps =>
    rw [zpow_negSucc] at htarget
    have hlt : steps + 1 < reverse := lt_of_not_ge fun hge =>
      hreverse (steps + 1) hge _ htarget (by rwa [smul_inv_smul])
    omega

theorem isCancelSMul_punctured_of_cyclic_contraction {Model Acting : Type*}
    [NormedAddCommGroup Model] [Group Acting] [MulAction Acting (Punctured Model)]
    (generator : Acting) (hgen : ∀ scalar : Acting, ∃ exponent : ℤ, generator ^ exponent = scalar)
    {upper : ℝ} (hupper : upper < 1)
    (hcontraction : ∀ point : Punctured Model, ‖(generator • point).val‖ ≤ upper * ‖point.val‖) :
    IsCancelSMul Acting (Punctured Model) := by
  have hstep (point : Punctured Model) : ‖(generator • point).val‖ < ‖point.val‖ :=
    (hcontraction point).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr point.property) hupper)
  have hstrict (point : Punctured Model) (steps : ℕ) :
      ‖(generator ^ (steps + 1) • point).val‖ < ‖point.val‖ := by
    induction steps with
    | zero => simpa only [zero_add, pow_one] using hstep point
    | succ steps ih =>
      rw [pow_succ', mul_smul]
      exact (hstep _).trans ih
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro scalar point hfix
  obtain ⟨exponent, rfl⟩ := hgen scalar
  cases exponent with
  | ofNat steps =>
    rw [Int.ofNat_eq_natCast, zpow_natCast] at hfix ⊢
    cases steps with
    | zero => exact pow_zero _
    | succ steps => exact False.elim ((hstrict point steps).ne (congrArg (fun point => ‖point.val‖) hfix))
  | negSucc steps =>
    rw [zpow_negSucc] at hfix
    have hpos : generator ^ (steps + 1) • point = point := by
      calc
        generator ^ (steps + 1) • point =
            generator ^ (steps + 1) • ((generator ^ (steps + 1))⁻¹ • point) :=
          congrArg (fun value => generator ^ (steps + 1) • value) hfix.symm
        _ = point := smul_inv_smul _ _
    exact False.elim ((hstrict point steps).ne (congrArg (fun point => ‖point.val‖) hpos))

theorem compactSpace_punctured_orbitSpace_of_contraction {Model Acting : Type*}
    [NormedAddCommGroup Model] [ProperSpace Model] [Group Acting] [MulAction Acting (Punctured Model)]
    (generator : Acting) {lower upper : ℝ} (hlower : 0 < lower)
    (hupper₀ : 0 ≤ upper) (hupper₁ : upper < 1)
    (hcontraction : ∀ point : Punctured Model,
      lower * ‖point.val‖ ≤ ‖(generator • point).val‖ ∧
      ‖(generator • point).val‖ ≤ upper * ‖point.val‖) :
    CompactSpace (MulAction.orbitRel.Quotient Acting (Punctured Model)) := by
  have hpow := norm_pow_smul_le_of_contraction generator hupper₀ (fun point => (hcontraction point).2)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hupper₀ hupper₁
  let annulus : Set (Punctured Model) := {point | ‖point.val‖ ∈ Icc lower 1}
  have hcompact : IsCompact annulus := by
    apply (Subtype.isCompact_iff).mpr
    have heq : Subtype.val '' annulus = {point : Model | ‖point‖ ∈ Icc lower 1} := by
      ext point
      constructor
      · rintro ⟨lift, hlift, rfl⟩
        exact hlift
      · intro hpoint
        have hne : point ≠ 0 := norm_pos_iff.mp (hlower.trans_le hpoint.1)
        exact ⟨⟨point, hne⟩, hpoint, rfl⟩
    rw [heq]
    exact (isCompact_closedBall (0 : Model) 1).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) (fun _ hpoint => mem_closedBall_zero_iff.mpr hpoint.2)
  let projection := Quotient.mk (MulAction.orbitRel Acting (Punctured Model))
  have hsurj : projection '' annulus = univ := by
    apply eq_univ_of_forall
    intro orbit
    obtain ⟨point, rfl⟩ := Quotient.mk_surjective orbit
    obtain ⟨escape, hescape⟩ := (hlim.eventually (gt_mem_nhds (norm_pos_iff.mpr point.property))).exists
    let outside := (generator ^ escape)⁻¹ • point
    have hout : 1 < ‖outside.val‖ := by
      by_contra! hsmall
      have hbound := hpow outside escape
      have hback : generator ^ escape • outside = point := smul_inv_smul _ _
      rw [hback] at hbound
      exact (hbound.trans (mul_le_of_le_one_right (pow_nonneg hupper₀ escape) hsmall)).not_gt hescape
    have hex : ∃ exponent : ℕ, ‖(generator ^ exponent • outside).val‖ ≤ 1 := by
      have hlim' := hlim.mul_const ‖outside.val‖
      rw [zero_mul] at hlim'
      obtain ⟨exponent, hlt⟩ := (hlim'.eventually (gt_mem_nhds zero_lt_one)).exists
      exact ⟨exponent, (hpow outside exponent).trans hlt.le⟩
    have hpos : Nat.find hex ≠ 0 := by
      intro heq
      have hspec := Nat.find_spec hex
      rw [heq, pow_zero, one_smul] at hspec
      exact hout.not_ge hspec
    obtain ⟨prev, hprev⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have habove : 1 < ‖(generator ^ prev • outside).val‖ :=
      lt_of_not_ge (Nat.find_min hex (by omega))
    refine ⟨generator ^ Nat.find hex • outside, ⟨?_, Nat.find_spec hex⟩, ?_⟩
    · rw [hprev, pow_succ', mul_smul]
      exact (le_mul_of_one_le_right hlower.le habove.le).trans (hcontraction _).1
    · exact Quotient.sound ((MulAction.orbitRel_apply (G := Acting)).mpr
        ⟨generator ^ Nat.find hex * (generator ^ escape)⁻¹, mul_smul _ _ _⟩)
  exact ⟨hsurj ▸ hcompact.image continuous_quot_mk⟩

abbrev hopfOpen : TopologicalSpace.Opens (Cn 2) :=
  ⟨{point | point ≠ 0}, isClosed_singleton.isOpen_compl⟩

abbrev HopfCover := ↥hopfOpen
abbrev HopfDeck := Multiplicative ℤ

noncomputable def hopfWeight (index : Fin 2) : ℂ :=
  if index = 0 then 1 / 2 else 1 / 3

private theorem hopfWeight_ne_zero (index : Fin 2) : hopfWeight index ≠ 0 := by
  unfold hopfWeight
  split <;> norm_num

noncomputable def hopfLinear (scalar : HopfDeck) : Cn 2 →L[ℂ] Cn 2 :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun index => hopfWeight index ^ scalar.toAdd • PiLp.proj 2 _ index)

theorem hopfLinear_apply (scalar : HopfDeck) (point : Cn 2) (index : Fin 2) :
    hopfLinear scalar point index = hopfWeight index ^ scalar.toAdd * point index := rfl

private theorem hopfLinear_ne_zero (scalar : HopfDeck) {point : Cn 2} (hpoint : point ≠ 0) :
    hopfLinear scalar point ≠ 0 := by
  intro hzero
  apply hpoint
  apply WithLp.ofLp_injective
  funext index
  have hcoord : hopfWeight index ^ scalar.toAdd * point index = 0 :=
    (hopfLinear_apply scalar point index).symm.trans (congrArg (fun value : Cn 2 => value index) hzero)
  exact (mul_eq_zero.mp hcoord).resolve_left (zpow_ne_zero _ (hopfWeight_ne_zero index))

noncomputable instance hopfDeckAction : MulAction HopfDeck HopfCover where
  smul scalar point := ⟨hopfLinear scalar point.val, hopfLinear_ne_zero scalar point.property⟩
  one_smul point := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    funext index
    change hopfWeight index ^ (0 : ℤ) * point.val index = point.val index
    simp
  mul_smul left right point := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    funext index
    change hopfWeight index ^ (left.toAdd + right.toAdd) * point.val index =
      hopfWeight index ^ left.toAdd * (hopfWeight index ^ right.toAdd * point.val index)
    rw [zpow_add₀ (hopfWeight_ne_zero index), mul_assoc]

theorem hopf_smul_apply (scalar : HopfDeck) (point : HopfCover) (index : Fin 2) :
    (scalar • point).val index = hopfWeight index ^ scalar.toAdd * point.val index := rfl

def hopfGenerator : HopfDeck := Multiplicative.ofAdd 1

private theorem hopfGenerator_zpow_surjective :
    Function.Surjective fun exponent : ℤ => hopfGenerator ^ exponent := by
  intro scalar
  refine ⟨scalar.toAdd, ?_⟩
  change Multiplicative.ofAdd (1 : ℤ) ^ scalar.toAdd = scalar
  rw [← Int.ofAdd_mul, one_mul]
  rfl

private theorem hopf_contraction (point : HopfCover) :
    (1 / 3 : ℝ) * ‖point.val‖ ≤ ‖(hopfGenerator • point).val‖ ∧
    ‖(hopfGenerator • point).val‖ ≤ (1 / 2 : ℝ) * ‖point.val‖ := by
  have hweight (index : Fin 2) : (1 / 3 : ℝ) ≤ ‖hopfWeight index‖ ∧ ‖hopfWeight index‖ ≤ 1 / 2 := by
    unfold hopfWeight
    split <;> simp only [norm_div, norm_one, Complex.norm_ofNat] <;> norm_num
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro index _
    rw [hopf_smul_apply, show hopfGenerator.toAdd = 1 from rfl, zpow_one, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr (hweight index).1) (sq_nonneg _)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro index _
    rw [hopf_smul_apply, show hopfGenerator.toAdd = 1 from rfl, zpow_one, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr (hweight index).2) (sq_nonneg _)

theorem contMDiff_hopf_smul (scalar : HopfDeck) :
    ContMDiff 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ (fun point : HopfCover => scalar • point) := by
  intro point
  apply (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (U := hopfOpen) (fun value : HopfCover => scalar • value) univ point).mp
  exact ((hopfLinear scalar).contMDiff.comp contMDiff_subtype_val) point

instance : ContinuousConstSMul HopfDeck HopfCover := ⟨fun scalar => (contMDiff_hopf_smul scalar).continuous⟩

instance : ProperlyDiscontinuousSMul HopfDeck HopfCover :=
  @properlyDiscontinuousSMul_punctured_of_cyclic_contraction (Cn 2) HopfDeck _ _ hopfDeckAction hopfGenerator
    hopfGenerator_zpow_surjective (1 / 2) (by norm_num) (by norm_num)
    fun point => (hopf_contraction point).2

instance : IsCancelSMul HopfDeck HopfCover :=
  @isCancelSMul_punctured_of_cyclic_contraction (Cn 2) HopfDeck _ _ hopfDeckAction hopfGenerator
    hopfGenerator_zpow_surjective (1 / 2) (by norm_num) fun point => (hopf_contraction point).2

instance : LocallyCompactSpace HopfCover := hopfOpen.isOpen.locallyCompactSpace

instance : ConnectedSpace HopfCover := by
  apply isConnected_iff_connectedSpace.mp
  change IsConnected ({0}ᶜ : Set (Cn 2))
  apply isConnected_compl_singleton_of_one_lt_rank
  apply Module.one_lt_rank_of_one_lt_finrank
  rw [← Module.finrank_mul_finrank ℝ ℂ (Cn 2), Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]
  decide

abbrev HopfSurface := MulAction.orbitRel.Quotient HopfDeck HopfCover

instance : CompactSpace HopfSurface :=
  @compactSpace_punctured_orbitSpace_of_contraction (Cn 2) HopfDeck _ _ _ hopfDeckAction hopfGenerator
    (1 / 3) (1 / 2) (by norm_num) (by norm_num) (by norm_num) hopf_contraction

instance : IsManifold 𝓘(ℂ, Cn 2) ⊤ HopfSurface := isManifold_orbitSpace contMDiff_hopf_smul

noncomputable abbrev hopfProjection : HopfCover → HopfSurface := orbitProjection

theorem isCoveringMap_hopfProjection : IsCoveringMap hopfProjection :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap

theorem isLocalDiffeomorph_hopfProjection :
    IsLocalDiffeomorph 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ hopfProjection :=
  isLocalDiffeomorph_orbitProjection contMDiff_hopf_smul

theorem hopfProjection_smul (scalar : HopfDeck) (point : HopfCover) :
    hopfProjection (scalar • point) = hopfProjection point :=
  Quotient.sound ((MulAction.orbitRel_apply (G := HopfDeck) (α := HopfCover)).mpr ⟨scalar, rfl⟩)

private theorem hopfGenerator_toAdd_zpow (power : ℤ) :
    (hopfGenerator ^ power).toAdd = power := by
  change (Multiplicative.ofAdd (1 : ℤ) ^ power).toAdd = power
  rw [← Int.ofAdd_mul, one_mul]
  rfl

open scoped Topology in
theorem exists_continuous_extension_punctured_pair {Target : Type*}
    [NormedAddCommGroup Target] [NormedSpace ℂ Target] [CompleteSpace Target]
    {map : ℂ × ℂ → Target} (hmap : DifferentiableOn ℂ map ({0}ᶜ : Set (ℂ × ℂ))) :
    ∃ extension : ℂ × ℂ → Target, Continuous extension ∧ EqOn extension map ({0}ᶜ : Set (ℂ × ℂ)) := by
  classical
  let strip : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) (1 / 2) ×ˢ univ
  have hopen : IsOpen strip := Metric.isOpen_ball.prod isOpen_univ
  have : LocallyCompactSpace strip := hopen.locallyCompactSpace
  have hzero : (0 : ℂ × ℂ) ∈ strip := ⟨Metric.mem_ball_self (by norm_num), trivial⟩
  let integrand (point : ℂ × ℂ) (time : ℝ) : Target :=
    Complex.I • map (point + (circleMap 0 1 time, 0))
  let mean (point : ℂ × ℂ) : Target := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    ∫ time in Icc 0 (2 * Real.pi), integrand point time
  have hnorm (time : ℝ) : ‖circleMap 0 1 time‖ = 1 := by simp
  have havoid (point : strip) (time : ℝ) :
      point.val + (circleMap 0 1 time, 0) ∈ ({0}ᶜ : Set (ℂ × ℂ)) := by
    intro heq
    have hfirst : point.val.1 = -circleMap 0 1 time := eq_neg_of_add_eq_zero_left (congrArg Prod.fst heq)
    have hsmall : ‖point.val.1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using point.property.1
    rw [hfirst, norm_neg, hnorm] at hsmall
    norm_num at hsmall
  have hcontinuous : ContinuousOn mean strip := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hkernel : Continuous (Function.uncurry (fun point : strip => integrand point.val)) := by
      apply Continuous.const_smul _ Complex.I
      refine hmap.continuousOn.comp_continuous (f := fun point : strip × ℝ =>
        point.1.val + (circleMap 0 1 point.2, 0)) ?_ (fun point => havoid point.1 point.2)
      exact (continuous_subtype_val.comp continuous_fst).add
        (((continuous_circleMap 0 1).comp continuous_snd).prodMk continuous_const)
    exact (continuous_parametric_integral_of_continuous (μ := volume) hkernel isCompact_Icc).const_smul _
  have hmean (point : ℂ × ℂ) (hpoint : point.2 ≠ 0) : mean point = map point := by
    let slice : ℂ → Target := fun value => map (point + (value, 0))
    have hslice : Differentiable ℂ slice := by
      intro value
      have hmem : point + (value, 0) ∈ ({0}ᶜ : Set (ℂ × ℂ)) := by
        intro heq
        exact hpoint (by simpa using congrArg Prod.snd heq)
      exact ((hmap _ hmem).differentiableAt (isOpen_compl_singleton.mem_nhds hmem)).comp value
        ((differentiableAt_const point).add ((differentiableAt_id).prodMk (differentiableAt_const 0)))
    have hcauchy := hslice.differentiableOn.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1) : (0 : ℂ) ∈ Metric.ball 0 1)
    rw [circleIntegral_def_Icc] at hcauchy
    simp only [sub_zero, deriv_circleMap, smul_smul] at hcauchy
    have hcancel (time : ℝ) : circleMap 0 1 time * Complex.I * (circleMap 0 1 time)⁻¹ = Complex.I := by
      have hn : circleMap 0 1 time ≠ 0 := by
        intro heq
        simpa [heq] using hnorm time
      rw [mul_comm _ Complex.I, mul_assoc, mul_inv_cancel₀ hn, mul_one]
    simpa only [hcancel, slice, mean, integrand, Prod.mk_zero_zero, add_zero] using hcauchy
  let densePart : Set (ℂ × ℂ) := univ ×ˢ ({0}ᶜ : Set ℂ)
  have hdense : Dense densePart := dense_univ.prod (dense_compl_singleton 0)
  let puncturedStrip := strip ∩ ({0}ᶜ : Set (ℂ × ℂ))
  have hpunctured : IsOpen puncturedStrip := hopen.inter isOpen_compl_singleton
  have hagree : EqOn mean map puncturedStrip := by
    refine (show EqOn mean map (densePart ∩ puncturedStrip) from fun point hpoint => hmean point hpoint.1.2)
      |>.of_subset_closure (hcontinuous.mono inter_subset_left) (hmap.continuousOn.mono inter_subset_right)
        inter_subset_right (by simpa only [inter_comm] using hdense.open_subset_closure_inter hpunctured)
  let extension : ℂ × ℂ → Target := fun point => if point = 0 then mean point else map point
  have hpagree : EqOn extension mean strip := by
    intro point hpoint
    by_cases h : point = 0
    · simp [extension, h]
    · simpa [extension, h] using (hagree (show point ∈ puncturedStrip from ⟨hpoint, h⟩)).symm
  have hextagree : EqOn extension map ({0}ᶜ : Set (ℂ × ℂ)) := fun point hpoint =>
    if_neg (show point ≠ 0 from hpoint)
  refine ⟨extension, continuous_iff_continuousAt.mpr fun point => ?_, hextagree⟩
  by_cases hpoint : point = 0
  · subst point
    exact ((hcontinuous.congr hpagree) _ hzero).continuousAt (hopen.mem_nhds hzero)
  · exact ((hmap.continuousOn.congr hextagree) _ hpoint).continuousAt
      (isOpen_compl_singleton.mem_nhds hpoint)

private noncomputable def hopfCoordinates : Cn 2 ≃L[ℂ] ℂ × ℂ :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).trans
    (LinearEquiv.piFinTwo ℂ (fun _ : Fin 2 => ℂ)).toContinuousLinearEquiv

theorem exists_continuous_hopfLift_extension {Target : Type*}
    [NormedAddCommGroup Target] [NormedSpace ℂ Target] [CompleteSpace Target]
    {map : HopfCover → Target} (hmap : MDifferentiable 𝓘(ℂ, Cn 2) 𝓘(ℂ, Target) map) :
    ∃ extension : Cn 2 → Target, Continuous extension ∧
      DifferentiableOn ℂ extension ({0}ᶜ : Set (Cn 2)) ∧ ∀ point : HopfCover, extension point.val = map point := by
  classical
  let total (point : Cn 2) := if hp : point ≠ 0 then map ⟨point, hp⟩ else 0
  have htotal (point : HopfCover) : total point.val = map point := dif_pos point.property
  have hdiff : DifferentiableOn ℂ total ({0}ᶜ : Set (Cn 2)) := by
    intro point hp
    apply DifferentiableAt.differentiableWithinAt
    rw [← mdifferentiableAt_iff_differentiableAt]
    have hdiffSub : MDifferentiableAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Target)
        (fun value : HopfCover => total value.val) ⟨point, hp⟩ := by
      rw [funext htotal]
      exact hmap _
    exact (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val
      (U := hopfOpen) total ⟨point, hp⟩).mpr hdiffSub
  have hdiff' : DifferentiableOn ℂ (total ∘ hopfCoordinates.symm) ({0}ᶜ : Set (ℂ × ℂ)) :=
    hdiff.comp hopfCoordinates.symm.differentiable.differentiableOn
      (fun point hp => show hopfCoordinates.symm point ≠ 0 from fun heq =>
        hp (hopfCoordinates.symm.injective (heq.trans hopfCoordinates.symm.map_zero.symm)))
  obtain ⟨extension, hcont, hagree⟩ := exists_continuous_extension_punctured_pair hdiff'
  have hforward : EqOn (extension ∘ hopfCoordinates) total ({0}ᶜ : Set (Cn 2)) := by
    intro point hp
    have hmem : hopfCoordinates point ∈ ({0}ᶜ : Set (ℂ × ℂ)) :=
      fun heq => hp (hopfCoordinates.injective (heq.trans hopfCoordinates.map_zero.symm))
    simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using hagree hmem
  exact ⟨extension ∘ hopfCoordinates, hcont.comp hopfCoordinates.continuous, hdiff.congr hforward,
    fun point => (hforward (show point.val ∈ ({0}ᶜ : Set (Cn 2)) from point.property)).trans (htotal point)⟩

open Filter Metric in
private theorem affine_of_cauchy_growth {Target : Type*}
    [NormedAddCommGroup Target] [NormedSpace ℂ Target] [CompleteSpace Target]
    {map : ℂ → Target} (hmap : Differentiable ℂ map)
    (hbound : ∀ center : ℂ, ∃ bound : ℝ, ∀ exponent : ℕ,
      ∀ value ∈ sphere center ((2 : ℝ) ^ exponent), ‖map value‖ ≤ (3 : ℝ) ^ exponent * bound) :
    ∀ value : ℂ, map value = map 0 + value • deriv map 0 := by
  have hzero (center : ℂ) : deriv (deriv map) center = 0 := by
    obtain ⟨bound, hbound⟩ := hbound center
    have haux (exponent : ℕ) : ‖iteratedDeriv 2 map center‖ ≤ (3 / 4 : ℝ) ^ exponent * (2 * bound) := by
      calc
        _ ≤ (Nat.factorial 2 : ℝ) * ((3 : ℝ) ^ exponent * bound) / ((2 : ℝ) ^ exponent) ^ 2 :=
          Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by positivity)
            hmap.differentiableOn.diffContOnCl (hbound exponent)
        _ = _ := by
          rw [pow_right_comm (2 : ℝ) exponent 2, div_pow]
          norm_num
          ring
    have hlim : Tendsto (fun exponent : ℕ => (3 / 4 : ℝ) ^ exponent * (2 * bound)) atTop (nhds 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).mul_const (2 * bound)
    have h := norm_le_zero_iff.mp (ge_of_tendsto' hlim haux)
    simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using h
  have hconst (value : ℂ) : deriv map value = deriv map 0 :=
    is_const_of_deriv_eq_zero hmap.deriv hzero value 0
  have hz (value : ℂ) : HasDerivAt (fun arg => map arg - arg • deriv map 0) 0 value := by
    change HasDerivAt (map - fun arg => arg • deriv map 0) 0 value
    simpa only [hconst value, one_smul, id_eq, sub_self] using
      (hmap value).hasDerivAt.sub ((hasDerivAt_id value).smul_const (deriv map 0))
  intro value
  have heq := is_const_of_deriv_eq_zero (fun x => (hz x).differentiableAt) (fun x => (hz x).deriv) value 0
  change map value - value • deriv map 0 = map 0 - (0 : ℂ) • deriv map 0 at heq
  rw [zero_smul, sub_zero, sub_eq_iff_eq_add] at heq
  exact heq

private theorem differentiable_affine_line_of_continuous {Model Target : Type*}
    [NormedAddCommGroup Model] [NormedSpace ℂ Model] [NormedAddCommGroup Target]
    [NormedSpace ℂ Target] [CompleteSpace Target]
    {map : Model → Target} (hcont : Continuous map) (hmap : DifferentiableOn ℂ map ({0}ᶜ : Set Model))
    (base direction : Model) : Differentiable ℂ (fun parameter : ℂ => map (base + parameter • direction)) := by
  by_cases hdir : direction = 0
  · subst direction
    simpa only [smul_zero, add_zero] using differentiable_const (𝕜 := ℂ) (E := ℂ) (map base)
  have hline : Differentiable ℂ (fun parameter : ℂ => base + parameter • direction) :=
    (differentiable_const base).add (differentiable_id.smul (differentiable_const direction))
  have hon (parameter : ℂ) (hpoint : base + parameter • direction ≠ 0) :
      DifferentiableAt ℂ (fun value : ℂ => map (base + value • direction)) parameter :=
    ((hmap _ hpoint).differentiableAt (isOpen_compl_singleton.mem_nhds hpoint)).comp parameter (hline parameter)
  by_cases hex : ∃ parameter : ℂ, base + parameter • direction = 0
  · obtain ⟨hit, hhit⟩ := hex
    rw [← differentiableOn_univ]
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := hit) Filter.univ_mem).mp
    refine ⟨fun value hvalue => (hon value ?_).differentiableWithinAt, (hcont.comp hline.continuous).continuousAt⟩
    intro heq
    exact hvalue.2 (smul_left_injective ℂ hdir (add_left_cancel (heq.trans hhit.symm)))
  · exact fun parameter => hon parameter (fun heq => hex ⟨parameter, heq⟩)

private theorem norm_hopfLinear_zpow_bounds (point : Cn 2) (exponent : ℕ) :
    (1 / 3 : ℝ) ^ exponent * ‖point‖ ≤ ‖hopfLinear (hopfGenerator ^ exponent) point‖ ∧
      ‖hopfLinear (hopfGenerator ^ exponent) point‖ ≤ (1 / 2 : ℝ) ^ exponent * ‖point‖ := by
  by_cases hp : point = 0
  · simp [hp]
  let coverPoint : HopfCover := ⟨point, hp⟩
  have hlower (exponent : ℕ) :
      (1 / 3 : ℝ) ^ exponent * ‖coverPoint.val‖ ≤ ‖(hopfGenerator ^ exponent • coverPoint).val‖ := by
    induction exponent with
    | zero => simp
    | succ exponent ih =>
      rw [pow_succ', pow_succ', mul_smul, mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (hopf_contraction _).1
  exact ⟨hlower exponent, @norm_pow_smul_le_of_contraction (Cn 2) HopfDeck _ _ hopfDeckAction
    hopfGenerator _ (by norm_num) (fun value => (hopf_contraction value).2) coverPoint exponent⟩

open Metric in
private theorem hopf_line_growth {map : Cn 2 → Cn 2} (hcont : Continuous map)
    (hcommute : ∀ exponent : ℕ, ∀ point, map (hopfLinear (hopfGenerator ^ exponent) point) =
      hopfLinear (hopfGenerator ^ exponent) (map point)) (base direction : Cn 2) :
    ∀ center : ℂ, ∃ bound : ℝ, ∀ exponent : ℕ, ∀ value ∈ sphere center ((2 : ℝ) ^ exponent),
      ‖map (base + value • direction)‖ ≤ (3 : ℝ) ^ exponent * bound := by
  intro center
  let radius := ‖base + center • direction‖ + ‖direction‖
  obtain ⟨bound, hbound⟩ := (isCompact_closedBall (0 : Cn 2) radius).bddAbove_image hcont.norm.continuousOn
  refine ⟨bound, fun exponent value hvalue => ?_⟩
  let point := base + value • direction
  have hpower : 1 ≤ (2 : ℝ) ^ exponent := one_le_pow₀ (by norm_num)
  have hboundPoint : ‖point‖ ≤ (2 : ℝ) ^ exponent * radius := by
    calc
      ‖point‖ = ‖(base + center • direction) + (value - center) • direction‖ := by
        rw [sub_smul]
        congr 1
        dsimp [point]
        abel
      _ ≤ ‖base + center • direction‖ + (2 : ℝ) ^ exponent * ‖direction‖ := by
        simpa only [norm_smul, mem_sphere_iff_norm.mp hvalue] using
          norm_add_le (base + center • direction) ((value - center) • direction)
      _ ≤ _ := by
        dsimp only [radius]
        rw [mul_add]
        exact add_le_add (le_mul_of_one_le_left (norm_nonneg (base + center • direction)) hpower) le_rfl
  have hball : hopfLinear (hopfGenerator ^ exponent) point ∈ closedBall 0 radius := by
    rw [mem_closedBall, dist_zero_right]
    refine (norm_hopfLinear_zpow_bounds point exponent).2.trans ?_
    rw [one_div_pow, one_div_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hboundPoint)
  have hupper : ‖map (hopfLinear (hopfGenerator ^ exponent) point)‖ ≤ bound := hbound ⟨_, hball, rfl⟩
  have hlower := (norm_hopfLinear_zpow_bounds (map point) exponent).1
  rw [← hcommute, one_div_pow, one_div_mul_eq_div] at hlower
  exact (div_le_iff₀ (by positivity)).mp (hlower.trans hupper) |>.trans_eq (mul_comm _ _)

theorem exists_hopfLinear_equivariant {lift : HopfCover → Cn 2}
    (hhol : MDifferentiable 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) lift)
    (hintertwinePow : ∀ exponent : ℕ, ∀ point : HopfCover,
      lift (hopfGenerator ^ exponent • point) = hopfLinear (hopfGenerator ^ exponent) (lift point)) :
    ∃ linear : Cn 2 →L[ℂ] Cn 2, (∀ point : HopfCover, linear point.val = lift point) ∧
      ∀ point, linear (hopfLinear hopfGenerator point) = hopfLinear hopfGenerator (linear point) := by
  obtain ⟨extension, hcont, hdiff, hagree⟩ := exists_continuous_hopfLift_extension hhol
  have hcommute (exponent : ℕ) (point : Cn 2) :
      extension (hopfLinear (hopfGenerator ^ exponent) point) =
        hopfLinear (hopfGenerator ^ exponent) (extension point) := by
    have heq : extension ∘ hopfLinear (hopfGenerator ^ exponent) =
        hopfLinear (hopfGenerator ^ exponent) ∘ extension := by
      apply Continuous.ext_on (dense_compl_singleton (0 : Cn 2))
        (hcont.comp (hopfLinear _).continuous) ((hopfLinear _).continuous.comp hcont)
      intro point hp
      let coverPoint : HopfCover := ⟨point, hp⟩
      change extension (hopfGenerator ^ exponent • coverPoint).val = hopfLinear _ (extension coverPoint.val)
      rw [hagree, hagree, hintertwinePow]
    exact congrFun heq point
  have hzero : extension 0 = 0 := by
    have heq := hcommute 1 0
    rw [map_zero] at heq
    have hbound := (norm_hopfLinear_zpow_bounds (extension 0) 1).2
    rw [← heq, pow_one] at hbound
    apply norm_le_zero_iff.mp
    linarith
  obtain ⟨base⟩ := (inferInstance : Nonempty HopfCover)
  let linear := fderiv ℂ extension base.val
  have hderiv : HasFDerivAt extension linear base.val :=
    ((hdiff _ base.property).differentiableAt (isOpen_compl_singleton.mem_nhds base.property)).hasFDerivAt
  have haffine (point : Cn 2) : extension point = extension base.val + linear (point - base.val) := by
    let direction := point - base.val
    have hline : HasDerivAt (fun value : ℂ => base.val + value • direction) direction 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℂ)).smul_const direction).const_add base.val
    have hl := (hderiv.comp_hasDerivAt_of_eq (0 : ℂ) hline (by simp)).deriv
    have ha := affine_of_cauchy_growth (differentiable_affine_line_of_continuous hcont hdiff base.val direction)
      (hopf_line_growth hcont hcommute base.val direction) 1
    change deriv (fun value : ℂ => extension (base.val + value • direction)) 0 = linear direction at hl
    simpa [hl, direction] using ha
  have hbase : extension base.val = linear base.val := by
    have h := haffine 0
    rwa [hzero, zero_sub, map_neg, ← sub_eq_add_neg, eq_comm, sub_eq_zero] at h
  have hlinear (point : Cn 2) : extension point = linear point := by
    rw [haffine point, hbase, map_sub]
    abel
  refine ⟨linear, fun point => (hlinear point.val).symm.trans (hagree point), fun point => ?_⟩
  simpa only [pow_one, hlinear] using hcommute 1 point

private theorem hopfLinear_generator_apply (point : Cn 2) (index : Fin 2) :
    hopfLinear hopfGenerator point index = hopfWeight index * point index := by
  rw [hopfLinear_apply, show hopfGenerator.toAdd = 1 from rfl, zpow_one]

section RiemannSphere

open Filter OnePoint
open scoped Topology

abbrev RiemannSphere := OnePoint ℂ

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Topology/Compactification/OnePoint/Inversion.lean
noncomputable def riemannSphereReciprocal (value : ℂ) : RiemannSphere :=
  if value = 0 then OnePoint.infty else ((value⁻¹ : ℂ) : RiemannSphere)

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Geometry/Manifold/Instances/RiemannSphere.lean
theorem continuous_riemannSphereReciprocal : Continuous riemannSphereReciprocal := by
  refine continuous_iff_continuousAt.mpr fun value => ?_
  by_cases hvalue : value = 0
  · subst value
    rw [continuousAt_iff_punctured_nhds]
    have h : Tendsto (fun v : ℂ => ((v⁻¹ : ℂ) : RiemannSphere)) (𝓝[≠] 0) (𝓝 OnePoint.infty) := by
      refine tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_nhdsNE_zero
    simp only [riemannSphereReciprocal]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with value hvalue
    exact (if_neg (show value ≠ 0 from hvalue)).symm
  · refine (continuous_coe.continuousAt.comp (continuousAt_inv₀ hvalue)).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hvalue] with value hv
    exact (if_neg (show value ≠ 0 from hv)).symm

noncomputable def riemannSphereFinite : OpenPartialHomeomorph RiemannSphere ℂ where
  toFun point := point.elim 0 id
  invFun value := value
  source := {OnePoint.infty}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' value _ := coe_ne_infty value
  left_inv' point hp := by
    induction point using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe => rfl
  right_inv' _ _ := rfl
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun point hp := by
    induction point using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe value =>
      have h := (OnePoint.continuousAt_coe (f := fun p : RiemannSphere => p.elim (0 : ℂ) id)
        (x := value)).mpr continuousAt_id
      exact h.continuousWithinAt
  continuousOn_invFun := continuous_coe.continuousOn

noncomputable def riemannSphereInfinity : OpenPartialHomeomorph RiemannSphere ℂ where
  toFun point := point.elim 0 (·⁻¹)
  invFun := riemannSphereReciprocal
  source := {((0 : ℂ) : RiemannSphere)}ᶜ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' value _ := by
    by_cases hvalue : value = 0
    · simp [riemannSphereReciprocal, hvalue]
    · simp [riemannSphereReciprocal, hvalue]
  left_inv' point hp := by
    induction point using OnePoint.rec with
    | infty => exact if_pos rfl
    | coe value =>
      have hvalue : value ≠ 0 := fun h => hp (by rw [h]; rfl)
      change riemannSphereReciprocal value⁻¹ = value
      simp [riemannSphereReciprocal, inv_ne_zero hvalue]
  right_inv' value _ := by
    by_cases hvalue : value = 0
    · subst value
      change (riemannSphereReciprocal 0).elim 0 Inv.inv = 0
      rw [show riemannSphereReciprocal 0 = OnePoint.infty from if_pos rfl]
      rfl
    · change (riemannSphereReciprocal value).elim 0 Inv.inv = value
      rw [show riemannSphereReciprocal value = ↑(value⁻¹) from if_neg hvalue]
      exact inv_inv value
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun point hp := by
    induction point using OnePoint.rec with
    | infty =>
      refine (OnePoint.continuousAt_infty'.mpr ?_).continuousWithinAt
      change Tendsto (fun value : ℂ => value⁻¹) (coclosedCompact ℂ) (𝓝 0)
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    | coe value =>
      have hvalue : value ≠ 0 := fun h => hp (by rw [h]; rfl)
      refine (OnePoint.continuousAt_coe.mpr ?_).continuousWithinAt
      exact continuousAt_inv₀ hvalue
  continuousOn_invFun := continuous_riemannSphereReciprocal.continuousOn

noncomputable instance : ChartedSpace ℂ RiemannSphere where
  atlas := {riemannSphereFinite, riemannSphereInfinity}
  chartAt point := point.elim riemannSphereInfinity (fun _ => riemannSphereFinite)
  mem_chart_source point := by
    induction point using OnePoint.rec with
    | infty => exact (coe_ne_infty (0 : ℂ)).symm
    | coe value => exact coe_ne_infty value
  chart_mem_atlas point := by
    induction point using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe => exact Or.inl rfl

private theorem riemannSphere_transition {first second : OpenPartialHomeomorph RiemannSphere ℂ}
    (hfirst : first ∈ atlas ℂ RiemannSphere) (hsecond : second ∈ atlas ℂ RiemannSphere) :
    ContDiffOn ℂ (⊤ : ℕ∞ω) (first.symm ≫ₕ second) (first.symm ≫ₕ second).source := by
  change first = riemannSphereFinite ∨ first = riemannSphereInfinity at hfirst
  change second = riemannSphereFinite ∨ second = riemannSphereInfinity at hsecond
  have hid (chart : OpenPartialHomeomorph RiemannSphere ℂ) :
      ContDiffOn ℂ (⊤ : ℕ∞ω) (chart.symm ≫ₕ chart) (chart.symm ≫ₕ chart).source :=
    contDiffOn_id.congr fun value hv => chart.right_inv hv.1
  rcases hfirst with rfl | rfl <;> rcases hsecond with rfl | rfl
  · exact hid _
  · refine (contDiffOn_inv ℂ).congr_mono (fun _ _ => rfl) (fun value hv h => hv.2 ?_)
    change (value : RiemannSphere) = ((0 : ℂ) : RiemannSphere)
    exact congrArg (fun value : ℂ => (value : RiemannSphere)) h
  · have hne (value : ℂ) (hv : value ∈ (riemannSphereInfinity.symm ≫ₕ riemannSphereFinite).source) :
        value ≠ 0 := by
      intro h
      apply hv.2
      change riemannSphereReciprocal value = OnePoint.infty
      rw [h]
      exact if_pos rfl
    refine (contDiffOn_inv ℂ).congr_mono (fun value hv => ?_) hne
    change (riemannSphereFinite (riemannSphereReciprocal value)) = value⁻¹
    rw [show riemannSphereReciprocal value = ↑(value⁻¹) from if_neg (hne value hv)]
    rfl
  · exact hid _

instance : IsManifold 𝓘(ℂ) ⊤ RiemannSphere :=
  isManifold_of_contDiffOn 𝓘(ℂ) ⊤ RiemannSphere fun first second hfirst hsecond =>
    by simpa using riemannSphere_transition hfirst hsecond

end RiemannSphere

section AffineBlowup

open OnePoint Topology
open scoped Topology

def affineBlowupIncidence (point : (ℂ × ℂ) × RiemannSphere) : Prop :=
  point.2.elim (point.1.1 = 0) (fun slope => point.1.2 = point.1.1 * slope)

abbrev AffineBlowup := {point // affineBlowupIncidence point}

def affineBlowdown (point : AffineBlowup) : ℂ × ℂ := point.val.1

def affineBlowupDirection (point : AffineBlowup) : RiemannSphere := point.val.2

theorem continuous_affineBlowdown : Continuous affineBlowdown :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_affineBlowupDirection : Continuous affineBlowupDirection :=
  continuous_snd.comp continuous_subtype_val

def affineExceptional (direction : RiemannSphere) : AffineBlowup :=
  ⟨(0, direction), by
    induction direction using OnePoint.rec with
    | infty => rfl
    | coe => exact (zero_mul _).symm⟩

theorem continuous_affineExceptional : Continuous affineExceptional :=
  (continuous_const.prodMk continuous_id).subtype_mk _

noncomputable def affineBlowupLift (point : ℂ × ℂ) : AffineBlowup :=
  if h : point.1 = 0 then ⟨(point, OnePoint.infty), h⟩
  else ⟨(point, ((point.2 / point.1 : ℂ) : RiemannSphere)), by
    change point.2 = point.1 * (point.2 / point.1)
    field_simp⟩

@[simp] theorem affineBlowdown_lift (point : ℂ × ℂ) :
    affineBlowdown (affineBlowupLift point) = point := by
  unfold affineBlowupLift
  split <;> rfl

theorem affineBlowupLift_blowdown (point : AffineBlowup) (hne : affineBlowdown point ≠ 0) :
    affineBlowupLift (affineBlowdown point) = point := by
  obtain ⟨⟨⟨first, second⟩, direction⟩, h⟩ := point
  change (first, second) ≠ (0 : ℂ × ℂ) at hne
  unfold affineBlowupLift affineBlowdown
  induction direction using OnePoint.rec with
  | infty =>
    rw [dif_pos (show first = 0 from h)]
  | coe slope =>
    change second = first * slope at h
    have hfirst : first ≠ 0 := by
      intro hz
      exact hne (Prod.ext hz (by simp [hz] at h; exact h))
    rw [dif_neg hfirst]
    apply Subtype.ext
    refine Prod.ext rfl (congrArg (fun value : ℂ => (value : RiemannSphere)) ?_)
    change second / first = slope
    rw [h, mul_comm, mul_div_cancel_right₀ _ hfirst]

theorem affineBlowdown_fiber_zero : affineBlowdown ⁻¹' ({0} : Set (ℂ × ℂ)) =
    range affineExceptional := by
  ext point
  constructor
  · intro hp
    refine ⟨affineBlowupDirection point, Subtype.ext (Prod.ext ?_ rfl)⟩
    exact (show affineBlowdown point = 0 from hp).symm
  · rintro ⟨direction, rfl⟩
    rfl

private theorem affineIncidence_iff_finite (point : ℂ × ℂ) (slope : ℂ) :
    affineBlowupIncidence (point, riemannSphereFinite.symm slope) ↔
      point.2 = point.1 * slope := Iff.rfl

private theorem affineIncidence_iff_infinity (point : ℂ × ℂ) (slope : ℂ) :
    affineBlowupIncidence (point, riemannSphereReciprocal slope) ↔
      point.1 = point.2 * slope := by
  by_cases hs : slope = 0
  · subst slope
    rw [show riemannSphereReciprocal 0 = OnePoint.infty from if_pos rfl, mul_zero]
    rfl
  · rw [show riemannSphereReciprocal slope = ↑(slope⁻¹) from if_neg hs]
    change (point.2 = point.1 * slope⁻¹) ↔ point.1 = point.2 * slope
    rw [← div_eq_mul_inv, eq_comm, div_eq_iff hs, eq_comm]

theorem isClosed_affineBlowupIncidence : IsClosed {point | affineBlowupIncidence point} := by
  let chart : Bool → OpenPartialHomeomorph RiemannSphere ℂ :=
    fun infinity => if infinity then riemannSphereInfinity else riemannSphereFinite
  let cover : Bool → TopologicalSpace.Opens ((ℂ × ℂ) × RiemannSphere) := fun infinity =>
    ⟨Prod.snd ⁻¹' (chart infinity).source, (chart infinity).open_source.preimage continuous_snd⟩
  have hcover : TopologicalSpace.IsOpenCover cover := by
    apply TopologicalSpace.IsOpenCover.of_sets (fun infinity => (cover infinity).isOpen)
    apply eq_univ_of_forall
    intro point
    apply mem_iUnion.mpr
    change ∃ infinity : Bool, point.2 ∈ (chart infinity).source
    induction point.2 using OnePoint.rec with
    | infty => exact ⟨true, (coe_ne_infty (0 : ℂ)).symm⟩
    | coe value => exact ⟨false, coe_ne_infty value⟩
  apply hcover.isClosed_iff_coe_preimage.mpr
  intro infinity
  let coordinates (point : cover infinity) := chart infinity point.val.2
  have hc : Continuous coordinates :=
    (chart infinity).continuousOn.comp_continuous (continuous_snd.comp continuous_subtype_val)
      (fun point => point.property)
  have hfst : Continuous (fun point : cover infinity => point.val.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
  have hsnd : Continuous (fun point : cover infinity => point.val.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
  cases infinity
  · convert isClosed_eq hsnd (hfst.mul hc) using 1
    ext point
    change affineBlowupIncidence point.val ↔ point.val.1.2 = point.val.1.1 * coordinates point
    rw [← affineIncidence_iff_finite, show riemannSphereFinite.symm (coordinates point) = point.val.2 from
      riemannSphereFinite.left_inv point.property]
  · convert isClosed_eq hfst (hsnd.mul hc) using 1
    ext point
    change affineBlowupIncidence point.val ↔ point.val.1.1 = point.val.1.2 * coordinates point
    rw [← affineIncidence_iff_infinity, show riemannSphereReciprocal (coordinates point) = point.val.2 from
      riemannSphereInfinity.left_inv point.property]

theorem isProperMap_affineBlowdown : IsProperMap affineBlowdown :=
  (isProperMap_fst_of_compactSpace (Y := RiemannSphere)).comp
    isClosed_affineBlowupIncidence.isClosedEmbedding_subtypeVal.isProperMap

noncomputable def affineBlowupFinite : OpenPartialHomeomorph AffineBlowup (ℂ × ℂ) where
  toFun point := ((affineBlowdown point).1, riemannSphereFinite (affineBlowupDirection point))
  invFun coord := ⟨((coord.1, coord.1 * coord.2), riemannSphereFinite.symm coord.2), rfl⟩
  source := affineBlowupDirection ⁻¹' riemannSphereFinite.source
  target := univ
  map_source' _ _ := trivial
  map_target' coord _ := riemannSphereFinite.map_target (mem_univ coord.2)
  left_inv' point hp := by
    have hdir := riemannSphereFinite.left_inv hp
    have h := point.property
    change affineBlowupIncidence (affineBlowdown point, affineBlowupDirection point) at h
    rw [← hdir, affineIncidence_iff_finite] at h
    exact Subtype.ext (Prod.ext (Prod.ext rfl h.symm) hdir)
  right_inv' coord _ := Prod.ext rfl (riemannSphereFinite.right_inv (mem_univ coord.2))
  open_source := riemannSphereFinite.open_source.preimage continuous_affineBlowupDirection
  open_target := isOpen_univ
  continuousOn_toFun := continuous_affineBlowdown.fst.continuousOn.prodMk
    (riemannSphereFinite.continuousOn.comp continuous_affineBlowupDirection.continuousOn (fun _ hp => hp))
  continuousOn_invFun := (((continuous_fst.prodMk (continuous_fst.mul continuous_snd)).prodMk
    (continuous_coe.comp continuous_snd)).subtype_mk _).continuousOn

noncomputable def affineBlowupInfinity : OpenPartialHomeomorph AffineBlowup (ℂ × ℂ) where
  toFun point := ((affineBlowdown point).2, riemannSphereInfinity (affineBlowupDirection point))
  invFun coord := ⟨((coord.1 * coord.2, coord.1), riemannSphereReciprocal coord.2),
    (affineIncidence_iff_infinity _ _).mpr rfl⟩
  source := affineBlowupDirection ⁻¹' riemannSphereInfinity.source
  target := univ
  map_source' _ _ := trivial
  map_target' coord _ := riemannSphereInfinity.map_target (mem_univ coord.2)
  left_inv' point hp := by
    have hdir : riemannSphereReciprocal (riemannSphereInfinity (affineBlowupDirection point)) =
        affineBlowupDirection point := riemannSphereInfinity.left_inv hp
    have h := point.property
    change affineBlowupIncidence (affineBlowdown point, affineBlowupDirection point) at h
    rw [← hdir, affineIncidence_iff_infinity] at h
    exact Subtype.ext (Prod.ext (Prod.ext h.symm rfl) hdir)
  right_inv' coord _ := Prod.ext rfl (riemannSphereInfinity.right_inv (mem_univ coord.2))
  open_source := riemannSphereInfinity.open_source.preimage continuous_affineBlowupDirection
  open_target := isOpen_univ
  continuousOn_toFun := continuous_affineBlowdown.snd.continuousOn.prodMk
    (riemannSphereInfinity.continuousOn.comp continuous_affineBlowupDirection.continuousOn (fun _ hp => hp))
  continuousOn_invFun := ((((continuous_fst.mul continuous_snd).prodMk continuous_fst).prodMk
    (continuous_riemannSphereReciprocal.comp continuous_snd)).subtype_mk _).continuousOn

noncomputable instance : ChartedSpace (ℂ × ℂ) AffineBlowup where
  atlas := {affineBlowupFinite, affineBlowupInfinity}
  chartAt point := (affineBlowupDirection point).elim affineBlowupInfinity (fun _ => affineBlowupFinite)
  mem_chart_source point := by
    generalize heq : affineBlowupDirection point = direction
    induction direction using OnePoint.rec with
    | infty =>
      change affineBlowupDirection point ≠ ((0 : ℂ) : RiemannSphere)
      rw [heq]
      exact (coe_ne_infty (0 : ℂ)).symm
    | coe value =>
      change affineBlowupDirection point ≠ OnePoint.infty
      rw [heq]
      exact coe_ne_infty value
  chart_mem_atlas point := by
    cases affineBlowupDirection point using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe => exact Or.inl rfl

private theorem affineBlowup_transition {first second : OpenPartialHomeomorph AffineBlowup (ℂ × ℂ)}
    (hfirst : first ∈ atlas (ℂ × ℂ) AffineBlowup) (hsecond : second ∈ atlas (ℂ × ℂ) AffineBlowup) :
    ContDiffOn ℂ (⊤ : ℕ∞ω) (first.symm ≫ₕ second) (first.symm ≫ₕ second).source := by
  change first = affineBlowupFinite ∨ first = affineBlowupInfinity at hfirst
  change second = affineBlowupFinite ∨ second = affineBlowupInfinity at hsecond
  have hid (chart : OpenPartialHomeomorph AffineBlowup (ℂ × ℂ)) :
      ContDiffOn ℂ (⊤ : ℕ∞ω) (chart.symm ≫ₕ chart) (chart.symm ≫ₕ chart).source :=
    contDiffOn_id.congr fun value hv => chart.right_inv hv.1
  have hmodel : ContDiffOn ℂ (⊤ : ℕ∞ω) (fun point : ℂ × ℂ => (point.1 * point.2, point.2⁻¹))
      (Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) :=
    (contDiff_fst.mul contDiff_snd).contDiffOn.prodMk
      ((contDiffOn_inv ℂ).comp contDiff_snd.contDiffOn (fun _ hp => hp))
  rcases hfirst with rfl | rfl <;> rcases hsecond with rfl | rfl
  · exact hid _
  · refine hmodel.congr_mono (fun _ _ => rfl) (fun point hp hn => hp.2 ?_)
    change (point.2 : RiemannSphere) = ((0 : ℂ) : RiemannSphere)
    exact congrArg (fun value : ℂ => (value : RiemannSphere)) hn
  · have hne (point : ℂ × ℂ) (hp : point ∈ (affineBlowupInfinity.symm ≫ₕ affineBlowupFinite).source) :
        point.2 ≠ 0 := by
      intro h
      apply hp.2
      change riemannSphereReciprocal point.2 = OnePoint.infty
      rw [h]
      exact if_pos rfl
    refine hmodel.congr_mono (fun point hp => ?_) hne
    change (point.1 * point.2, riemannSphereFinite (riemannSphereReciprocal point.2)) = _
    rw [show riemannSphereReciprocal point.2 = ↑(point.2⁻¹) from if_neg (hne point hp)]
    rfl
  · exact hid _

instance : IsManifold 𝓘(ℂ, ℂ × ℂ) ⊤ AffineBlowup :=
  isManifold_of_contDiffOn 𝓘(ℂ, ℂ × ℂ) ⊤ AffineBlowup fun first second hfirst hsecond =>
    by simpa using affineBlowup_transition hfirst hsecond

theorem mdifferentiable_affineExceptional :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) affineExceptional := by
  have hchart {first : OpenPartialHomeomorph RiemannSphere ℂ}
      {second : OpenPartialHomeomorph AffineBlowup (ℂ × ℂ)}
      (ha : first ∈ atlas ℂ RiemannSphere) (hb : second ∈ atlas (ℂ × ℂ) AffineBlowup)
      (hmaps : MapsTo affineExceptional first.source second.source)
      (hcoord : DifferentiableOn ℂ (second ∘ affineExceptional ∘ first.symm) first.target) :
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) affineExceptional first.source := by
    apply (mdifferentiableOn_iff_of_mem_maximalAtlas (I := 𝓘(ℂ)) (I' := 𝓘(ℂ, ℂ × ℂ))
      (IsManifold.subset_maximalAtlas ha) (IsManifold.subset_maximalAtlas hb) (subset_refl _) hmaps).mpr
    refine ⟨continuous_affineExceptional.continuousOn, ?_⟩
    simpa only [mfld_simps, OpenPartialHomeomorph.image_source_eq_target] using hcoord
  have hfinite := hchart (first := riemannSphereFinite) (second := affineBlowupFinite)
    (Or.inl rfl) (Or.inl rfl) (fun _ hp => hp) (by
      exact ((differentiable_const (0 : ℂ)).prodMk differentiable_id).differentiableOn.congr
        fun _ hp => Prod.ext rfl (riemannSphereFinite.right_inv hp))
  have hinfinity := hchart (first := riemannSphereInfinity) (second := affineBlowupInfinity)
    (Or.inr rfl) (Or.inr rfl) (fun _ hp => hp) (by
      exact ((differentiable_const (0 : ℂ)).prodMk differentiable_id).differentiableOn.congr
        fun _ hp => Prod.ext rfl (riemannSphereInfinity.right_inv hp))
  intro point
  induction point using OnePoint.rec with
  | infty =>
    have hp : OnePoint.infty ∈ riemannSphereInfinity.source := (coe_ne_infty (0 : ℂ)).symm
    exact (hinfinity _ hp).mdifferentiableAt (riemannSphereInfinity.open_source.mem_nhds hp)
  | coe value =>
    have hp : (value : RiemannSphere) ∈ riemannSphereFinite.source := coe_ne_infty value
    exact (hfinite _ hp).mdifferentiableAt (riemannSphereFinite.open_source.mem_nhds hp)

theorem contMDiffOn_affineBlowupLift :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ⊤ affineBlowupLift ({0}ᶜ : Set (ℂ × ℂ)) := by
  intro point hp
  by_cases hfirst : point.1 = 0
  · have hsecond : point.2 ≠ 0 := fun h => hp (Prod.ext hfirst h)
    have hcoord (value : ℂ × ℂ) (hv : value.2 ≠ 0) :
        affineBlowdown (affineBlowupInfinity.symm (value.2, value.1 / value.2)) = value := by
      change (value.2 * (value.1 / value.2), value.2) = value
      exact Prod.ext (by field_simp) rfl
    have heq : affineBlowupLift =ᶠ[𝓝 point]
        fun value => affineBlowupInfinity.symm (value.2, value.1 / value.2) := by
      filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hsecond] with value hv
      have hnonzero : value ≠ 0 := fun heq => hv (congrArg Prod.snd heq)
      have hh := affineBlowupLift_blowdown (affineBlowupInfinity.symm (value.2, value.1 / value.2))
        (fun heq => hnonzero ((hcoord value hv).symm.trans heq))
      simpa only [hcoord value hv] using hh
    have ha : affineBlowupInfinity ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ⊤ AffineBlowup :=
      IsManifold.subset_maximalAtlas (Or.inr rfl)
    have hc : ContDiffAt ℂ (⊤ : ℕ∞ω) (fun value : ℂ × ℂ => (value.2, value.1 / value.2)) point :=
      contDiffAt_snd.prodMk (contDiffAt_fst.div contDiffAt_snd hsecond)
    exact ((contMDiffAt_symm_of_mem_maximalAtlas ha (mem_univ _)).comp point
      (contMDiffAt_iff_contDiffAt.mpr hc)).contMDiffWithinAt.congr_of_eventuallyEq_of_mem
        (heq.filter_mono nhdsWithin_le_nhds) hp
  · have hcoord (value : ℂ × ℂ) (hv : value.1 ≠ 0) :
        affineBlowdown (affineBlowupFinite.symm (value.1, value.2 / value.1)) = value := by
      change (value.1, value.1 * (value.2 / value.1)) = value
      exact Prod.ext rfl (by field_simp)
    have heq : affineBlowupLift =ᶠ[𝓝 point]
        fun value => affineBlowupFinite.symm (value.1, value.2 / value.1) := by
      filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds hfirst] with value hv
      have hnonzero : value ≠ 0 := fun heq => hv (congrArg Prod.fst heq)
      have hh := affineBlowupLift_blowdown (affineBlowupFinite.symm (value.1, value.2 / value.1))
        (fun heq => hnonzero ((hcoord value hv).symm.trans heq))
      simpa only [hcoord value hv] using hh
    have ha : affineBlowupFinite ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ⊤ AffineBlowup :=
      IsManifold.subset_maximalAtlas (Or.inl rfl)
    have hc : ContDiffAt ℂ (⊤ : ℕ∞ω) (fun value : ℂ × ℂ => (value.1, value.2 / value.1)) point :=
      contDiffAt_fst.prodMk (contDiffAt_snd.div contDiffAt_fst hfirst)
    exact ((contMDiffAt_symm_of_mem_maximalAtlas ha (mem_univ _)).comp point
      (contMDiffAt_iff_contDiffAt.mpr hc)).contMDiffWithinAt.congr_of_eventuallyEq_of_mem
        (heq.filter_mono nhdsWithin_le_nhds) hp

theorem contMDiff_affineBlowdown :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ⊤ affineBlowdown := by
  intro point
  let chart := chartAt (ℂ × ℂ) point
  have hd : ContDiff ℂ (⊤ : ℕ∞ω) (affineBlowdown ∘ chart.symm) := by
    have hc : chart = affineBlowupFinite ∨ chart = affineBlowupInfinity := chart_mem_atlas (ℂ × ℂ) point
    rcases hc with h | h <;> rw [h]
    · change ContDiff ℂ _ (fun point : ℂ × ℂ => (point.1, point.1 * point.2))
      exact contDiff_fst.prodMk (contDiff_fst.mul contDiff_snd)
    · change ContDiff ℂ _ (fun point : ℂ × ℂ => (point.1 * point.2, point.1))
      exact (contDiff_fst.mul contDiff_snd).prodMk contDiff_fst
  have hchart : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ⊤ chart point :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas point) (mem_chart_source _ _)
  apply ((contMDiffAt_iff_contDiffAt.mpr hd.contDiffAt).comp point hchart).congr_of_eventuallyEq
  filter_upwards [chart.open_source.mem_nhds (mem_chart_source _ point)] with p hp
  exact congrArg affineBlowdown (chart.left_inv hp).symm

theorem continuousOn_affineBlowupLift : ContinuousOn affineBlowupLift ({0}ᶜ : Set (ℂ × ℂ)) :=
  contMDiffOn_affineBlowupLift.continuousOn

end AffineBlowup

section GlobalBlowup

open Topology


/-- Disjoint local coordinates for a simultaneous blowup. -/
structure BlowupData (X I : Type) [TopologicalSpace X] where
  center : I → X
  coord : I → OpenPartialHomeomorph X (ℂ × ℂ)
  mem_source : ∀ i, center i ∈ (coord i).source
  at_center : ∀ i, coord i (center i) = 0
  disjoint : Pairwise fun i j => Disjoint (coord i).source (coord j).source

namespace BlowupData

variable {X I : Type} [TopologicalSpace X] (d : BlowupData X I)

/-- A point away from the centers has a unique representative. -/
structure Space where
  base : X
  direction : RiemannSphere
  unique : base ∉ range d.center → direction = OnePoint.infty

def regular : Set X := (range d.center)ᶜ

def ordinary (x : X) : d.Space := ⟨x, OnePoint.infty, fun _ => rfl⟩

def exceptional (i : I) (z : RiemannSphere) : d.Space :=
  ⟨d.center i, z, fun h => False.elim (h ⟨i, rfl⟩)⟩

def down (p : d.Space) := p.base

theorem ordinary_down {p : d.Space} (hp : d.down p ∈ d.regular) : d.ordinary (d.down p) = p := by
  obtain ⟨x, z, hz⟩ := p
  change x ∉ range d.center at hp
  cases hz hp
  rfl

theorem center_injective : Function.Injective d.center := by
  intro i j heq
  by_contra h
  exact Set.disjoint_left.mp (d.disjoint h) (d.mem_source i) (heq.symm ▸ d.mem_source j)

theorem regular_iff {i : I} {x : X} (hx : x ∈ (d.coord i).source) :
    x ∈ d.regular ↔ d.coord i x ≠ 0 := by
  constructor
  · intro h hz
    exact h ⟨i, (d.coord i).injOn (d.mem_source i) hx ((d.at_center i).trans hz.symm)⟩
  · rintro h ⟨j, rfl⟩
    have heq : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (d.disjoint hn) hx (d.mem_source j)
    exact h (heq ▸ d.at_center i)

def patch (i : I) := affineBlowdown ⁻¹' (d.coord i).target

theorem open_patch (i : I) : IsOpen (d.patch i) :=
  (d.coord i).open_target.preimage continuous_affineBlowdown

noncomputable def insertPatch (i : I) (p : AffineBlowup) : d.Space :=
  if affineBlowdown p = 0 then d.exceptional i (affineBlowupDirection p)
  else d.ordinary ((d.coord i).symm (affineBlowdown p))

noncomputable def readPatch (i : I) (p : d.Space) : AffineBlowup :=
  if d.coord i (d.down p) = 0 then affineExceptional p.direction
  else affineBlowupLift (d.coord i (d.down p))

theorem down_insert {i : I} {p : AffineBlowup} (_hp : p ∈ d.patch i) :
    d.down (d.insertPatch i p) = (d.coord i).symm (affineBlowdown p) := by
  unfold insertPatch
  split
  · rename_i h
    rw [h, ← d.at_center i, (d.coord i).left_inv (d.mem_source i)]
    rfl
  · rfl

theorem blowdown_read (i : I) (p : d.Space) :
    affineBlowdown (d.readPatch i p) = d.coord i (d.down p) := by
  unfold readPatch
  split
  · rename_i h
    rw [h]
    rfl
  · exact affineBlowdown_lift _

theorem insert_read {i : I} {p : d.Space} (hp : d.down p ∈ (d.coord i).source) :
    d.insertPatch i (d.readPatch i p) = p := by
  unfold insertPatch
  rw [d.blowdown_read]
  split
  · rename_i h
    have heq := (d.coord i).injOn hp (d.mem_source i) (h.trans (d.at_center i).symm)
    rw [readPatch, if_pos h]
    obtain ⟨x, z, _⟩ := p
    change x = d.center i at heq
    subst x
    rfl
  · rename_i h
    rw [(d.coord i).left_inv hp]
    exact d.ordinary_down ((d.regular_iff hp).mpr h)

theorem read_insert {i : I} {p : AffineBlowup} (hp : p ∈ d.patch i) :
    d.readPatch i (d.insertPatch i p) = p := by
  rw [readPatch, d.down_insert hp, (d.coord i).right_inv hp]
  split
  · rename_i h
    rw [insertPatch, if_pos h]
    exact Subtype.ext (Prod.ext h.symm rfl)
  · exact affineBlowupLift_blowdown _ ‹_›

private def testOpen {Y : Type} [TopologicalSpace Y] (s : Set Y) (f : Y → d.Space)
    (u : Set d.Space) : Prop := IsOpen (s ∩ f ⁻¹' u)

private theorem testOpen_sUnion {Y : Type} [TopologicalSpace Y] {s : Set Y} {f : Y → d.Space}
    {U : Set (Set d.Space)} (h : ∀ u ∈ U, d.testOpen s f u) : d.testOpen s f (⋃₀ U) := by
  unfold testOpen
  rw [sUnion_eq_biUnion, preimage_iUnion, inter_iUnion]
  apply isOpen_iUnion
  intro u
  rw [preimage_iUnion, inter_iUnion]
  exact isOpen_iUnion (fun hu => h u hu)

variable [Finite I] [T2Space X]

theorem open_regular : IsOpen d.regular := (finite_range d.center).isClosed.isOpen_compl

noncomputable instance : TopologicalSpace d.Space where
  IsOpen u := d.testOpen d.regular d.ordinary u ∧ ∀ i, d.testOpen (d.patch i) (d.insertPatch i) u
  isOpen_univ := by
    simp only [testOpen, preimage_univ, inter_univ]
    exact ⟨d.open_regular, d.open_patch⟩
  isOpen_inter u v hu hv := by
    have combine {Y : Type} [TopologicalSpace Y] {s : Set Y} {f : Y → d.Space}
        (h : d.testOpen s f u) (k : d.testOpen s f v) : d.testOpen s f (u ∩ v) := by
      unfold testOpen
      rw [preimage_inter, inter_inter_distrib_left]
      exact IsOpen.inter h k
    exact ⟨combine hu.1 hv.1, fun i => combine (hu.2 i) (hv.2 i)⟩
  isOpen_sUnion U h := ⟨d.testOpen_sUnion (fun u hu => (h u hu).1),
    fun i => d.testOpen_sUnion (fun u hu => (h u hu).2 i)⟩

theorem continuousOn_ordinary : ContinuousOn d.ordinary d.regular :=
  (continuousOn_open_iff d.open_regular).mpr fun _ hu => hu.1

theorem continuousOn_insert (i : I) : ContinuousOn (d.insertPatch i) (d.patch i) :=
  (continuousOn_open_iff (d.open_patch i)).mpr fun _ hu => hu.2 i

theorem continuous_down : Continuous d.down := by
  apply continuous_def.mpr
  intro u hu
  refine ⟨d.open_regular.inter hu, fun i => ?_⟩
  have hc : ContinuousOn (d.down ∘ d.insertPatch i) (d.patch i) :=
    ((d.coord i).symm.continuousOn.comp continuous_affineBlowdown.continuousOn
      (fun _ hp => hp)).congr (fun _ hp => d.down_insert hp)
  exact (continuousOn_open_iff (d.open_patch i)).mp hc u hu

noncomputable def exteriorChart : OpenPartialHomeomorph d.Space X where
  toFun := d.down
  invFun := d.ordinary
  source := d.down ⁻¹' d.regular
  target := d.regular
  map_source' _ hp := hp
  map_target' _ hp := hp
  left_inv' _ hp := d.ordinary_down hp
  right_inv' _ _ := rfl
  open_source := d.open_regular.preimage d.continuous_down
  open_target := d.open_regular
  continuousOn_toFun := d.continuous_down.continuousOn
  continuousOn_invFun := d.continuousOn_ordinary

theorem continuousOn_read (i : I) :
    ContinuousOn (d.readPatch i) (d.down ⁻¹' (d.coord i).source) := by
  rw [continuousOn_open_iff ((d.coord i).open_source.preimage d.continuous_down)]
  intro u hu
  constructor
  · have hc : ContinuousOn (d.readPatch i ∘ d.ordinary) (d.regular ∩ (d.coord i).source) := by
      refine (continuousOn_affineBlowupLift.comp
        ((d.coord i).continuousOn.mono (inter_subset_right (s := d.regular))) ?_).congr ?_
      · intro x hx
        exact (d.regular_iff hx.2).mp hx.1
      · intro x hx
        exact if_neg ((d.regular_iff hx.2).mp hx.1)
    unfold testOpen
    rw [preimage_inter, ← inter_assoc]
    exact (continuousOn_open_iff (d.open_regular.inter (d.coord i).open_source)).mp hc u hu
  · intro j
    unfold testOpen
    by_cases heq : i = j
    · subst j
      convert (d.open_patch i).inter hu using 1
      ext p
      by_cases hp : p ∈ d.patch i
      · have hs : d.down (d.insertPatch i p) ∈ (d.coord i).source := by
          rw [d.down_insert hp]
          exact (d.coord i).map_target hp
        simp only [mem_inter_iff, mem_preimage, hp, hs, d.read_insert hp, true_and]
      · simp only [mem_inter_iff, hp, false_and]
    · convert isOpen_empty (X := AffineBlowup) using 1
      apply eq_empty_of_forall_notMem
      intro p hp
      have hs : d.down (d.insertPatch j p) ∈ (d.coord j).source := by
        rw [d.down_insert hp.1]
        exact (d.coord j).map_target hp.1
      exact Set.disjoint_left.mp (d.disjoint heq) hp.2.1 hs

noncomputable def interiorChart (i : I) : OpenPartialHomeomorph d.Space AffineBlowup where
  toFun := d.readPatch i
  invFun := d.insertPatch i
  source := d.down ⁻¹' (d.coord i).source
  target := d.patch i
  map_source' p hp := by
    change affineBlowdown (d.readPatch i p) ∈ (d.coord i).target
    rw [d.blowdown_read]
    exact (d.coord i).map_source hp
  map_target' p hp := by
    change d.down (d.insertPatch i p) ∈ (d.coord i).source
    rw [d.down_insert hp]
    exact (d.coord i).map_target hp
  left_inv' _ hp := d.insert_read hp
  right_inv' _ hp := d.read_insert hp
  open_source := (d.coord i).open_source.preimage d.continuous_down
  open_target := d.open_patch i
  continuousOn_toFun := d.continuousOn_read i
  continuousOn_invFun := d.continuousOn_insert i

instance : T2Space d.Space := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro p q hne
  by_cases heq : d.down p = d.down q
  · have hcenter : d.down p ∈ range d.center := by
      by_contra hp
      have hq : d.down q ∈ d.regular := heq ▸ (show d.down p ∈ d.regular from hp)
      exact hne ((d.ordinary_down hp).symm.trans ((congrArg d.ordinary heq).trans (d.ordinary_down hq)))
    obtain ⟨i, hi⟩ := hcenter
    have hp : p ∈ (d.interiorChart i).source := show d.down p ∈ (d.coord i).source from hi ▸ d.mem_source i
    have hq : q ∈ (d.interiorChart i).source := show d.down q ∈ (d.coord i).source from (hi.trans heq) ▸ d.mem_source i
    have hdiff := mt ((d.interiorChart i).injOn hp hq) hne
    exact ((d.interiorChart i).continuousAt hp).tendsto.disjoint (disjoint_nhds_nhds.mpr hdiff)
      ((d.interiorChart i).continuousAt hq)
  · exact (d.continuous_down.continuousAt (x := p)).tendsto.disjoint (disjoint_nhds_nhds.mpr heq)
      d.continuous_down.continuousAt

theorem continuous_exceptional (i : I) : Continuous (d.exceptional i) := by
  have hm : ∀ z, affineExceptional z ∈ d.patch i := fun _ => by
    change (0 : ℂ × ℂ) ∈ (d.coord i).target
    rw [← d.at_center i]
    exact (d.coord i).map_source (d.mem_source i)
  have heq : d.insertPatch i ∘ affineExceptional = d.exceptional i := by
    funext z
    exact if_pos (show affineBlowdown (affineExceptional z) = 0 from rfl)
  rw [← heq]
  exact (d.continuousOn_insert i).comp_continuous continuous_affineExceptional hm

omit [Finite I] [T2Space X] in
theorem fiber_center (i : I) : d.down ⁻¹' {d.center i} = range (d.exceptional i) := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, z, _⟩ := p
    change x = d.center i at hp
    subst x
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    rfl

omit [Finite I] [T2Space X] in
theorem fiber_regular {x : X} (hx : x ∈ d.regular) : d.down ⁻¹' {x} = {d.ordinary x} := by
  ext p
  constructor
  · intro hp
    change d.down p = x at hp
    subst x
    exact (d.ordinary_down hx).symm
  · rintro (rfl : p = _)
    rfl

instance [CompactSpace X] : CompactSpace d.Space := by
  choose K hcompact hmem hsub using fun i =>
    exists_compact_subset (d.coord i).open_source (d.mem_source i)
  let outside := (⋃ i, interior (K i))ᶜ
  have hout : outside ⊆ d.regular := by
    rintro _ hx ⟨i, rfl⟩
    exact hx (mem_iUnion.mpr ⟨i, hmem i⟩)
  have ho : IsCompact outside := (isOpen_iUnion (fun _ => isOpen_interior)).isClosed_compl.isCompact
  have hk (i : I) : IsCompact (d.down ⁻¹' K i) := by
    have heq : d.down ⁻¹' K i = d.insertPatch i '' (affineBlowdown ⁻¹' (d.coord i '' K i)) := by
      ext p
      constructor
      · intro hp
        exact ⟨d.readPatch i p, ⟨d.down p, hp, (d.blowdown_read i p).symm⟩, d.insert_read (hsub i hp)⟩
      · rintro ⟨a, ⟨x, hx, heq⟩, rfl⟩
        have ha : a ∈ d.patch i := show affineBlowdown a ∈ (d.coord i).target from heq ▸ (d.coord i).map_source (hsub i hx)
        change d.down (d.insertPatch i a) ∈ K i
        rw [d.down_insert ha, ← heq, (d.coord i).left_inv (hsub i hx)]
        exact hx
    rw [heq]
    apply (isProperMap_affineBlowdown.isCompact_preimage
      ((hcompact i).image_of_continuousOn ((d.coord i).continuousOn.mono (hsub i)))).image_of_continuousOn
    exact (d.continuousOn_insert i).mono
      (preimage_mono (image_subset_iff.mpr (fun _ hx => (d.coord i).map_source (hsub i hx))))
  refine ⟨((ho.image_of_continuousOn (d.continuousOn_ordinary.mono hout)).union
    (isCompact_iUnion hk)).of_isClosed_subset isClosed_univ ?_⟩
  intro p _
  by_cases hp : d.down p ∈ outside
  · exact Or.inl ⟨d.down p, hp, d.ordinary_down (hout hp)⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (not_not.mp hp)
    exact Or.inr (mem_iUnion.mpr ⟨i, show d.down p ∈ K i from interior_subset hi⟩)

theorem quotient_down [CompactSpace X] : IsQuotientMap d.down :=
  d.continuous_down.isClosedMap.isQuotientMap d.continuous_down (fun x => ⟨d.ordinary x, rfl⟩)

instance [CompactSpace X] [ConnectedSpace X] : ConnectedSpace d.Space := by
  have hf (x : X) : IsConnected (d.down ⁻¹' {x}) := by
    by_cases h : x ∈ range d.center
    · obtain ⟨i, rfl⟩ := h
      rw [d.fiber_center]
      exact isConnected_range (d.continuous_exceptional i)
    · rw [d.fiber_regular h]
      exact isConnected_singleton
  apply connectedSpace_iff_univ.mpr
  simpa only [preimage_univ] using d.quotient_down.isCoinducing.isConnected_preimage_of_isClosed
    hf isClosed_univ isConnected_univ

end BlowupData

namespace BlowupData

variable {X I : Type} [TopologicalSpace X] [ChartedSpace (Cn 2) X] (d : BlowupData X I)

class Holomorphic : Prop where
  forward : ∀ i, ContMDiffOn 𝓘(ℂ, Cn 2) 𝓘(ℂ, ℂ × ℂ) ⊤ (d.coord i) (d.coord i).source
  backward : ∀ i, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Cn 2) ⊤ (d.coord i).symm (d.coord i).target

variable [Finite I] [T2Space X]

noncomputable def affineModelChart (p : AffineBlowup) : OpenPartialHomeomorph AffineBlowup (Cn 2) :=
  (chartAt (ℂ × ℂ) p).transHomeomorph hopfCoordinates.symm.toHomeomorph

def charts : Set (OpenPartialHomeomorph d.Space (Cn 2)) :=
  {chart | (∃ x : X, chart = d.exteriorChart.trans (chartAt (Cn 2) x)) ∨
    ∃ i p, chart = (d.interiorChart i).trans (affineModelChart p)}

theorem charts_cover (p : d.Space) : ∃ chart ∈ d.charts, p ∈ chart.source := by
  by_cases hp : d.down p ∈ range d.center
  · obtain ⟨i, hi⟩ := hp
    refine ⟨_, Or.inr ⟨i, d.readPatch i p, rfl⟩, ?_, mem_chart_source _ _⟩
    change d.down p ∈ (d.coord i).source
    rw [← hi]
    exact d.mem_source i
  · exact ⟨_, Or.inl ⟨d.down p, rfl⟩, hp, mem_chart_source _ _⟩

noncomputable instance : ChartedSpace (Cn 2) d.Space where
  atlas := d.charts
  chartAt p := (d.charts_cover p).choose
  mem_chart_source p := (d.charts_cover p).choose_spec.2
  chart_mem_atlas p := (d.charts_cover p).choose_spec.1

private theorem affineModelChart_smooth (p : AffineBlowup) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Cn 2) ⊤ (affineModelChart p) (affineModelChart p).source := by
  exact (contMDiff_iff_contDiff.mpr hopfCoordinates.symm.contDiff).comp_contMDiffOn contMDiffOn_chart

private theorem affineModelChart_symm_smooth (p : AffineBlowup) :
    ContMDiffOn 𝓘(ℂ, Cn 2) 𝓘(ℂ, ℂ × ℂ) ⊤ (affineModelChart p).symm (affineModelChart p).target := by
  exact (contMDiffOn_chart_symm (x := p)).comp
    (contMDiff_iff_contDiff.mpr hopfCoordinates.contDiff).contMDiffOn (fun _ hp => hp)

private theorem smoothRefinement {A Y Z E F : Type} [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace F Z]
    {e : OpenPartialHomeomorph A Y} {f : OpenPartialHomeomorph A Z}
    {a : OpenPartialHomeomorph Y (Cn 2)} {b : OpenPartialHomeomorph Z (Cn 2)}
    (ha : ContMDiffOn 𝓘(ℂ, Cn 2) 𝓘(ℂ, E) ⊤ a.symm a.target)
    (hb : ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, Cn 2) ⊤ b b.source)
    (h : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ⊤ (e.symm ≫ₕ f) (e.symm ≫ₕ f).source) :
    ContDiffOn ℂ (⊤ : ℕ∞ω) ((e.trans a).symm ≫ₕ f.trans b) ((e.trans a).symm ≫ₕ f.trans b).source := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact hb.comp (h.comp (ha.mono (fun _ hp => hp.1.1)) (fun _ hp => ⟨hp.1.2, hp.2.1⟩))
    (fun _ hp => hp.2.2)

private theorem smoothSame {A Y E : Type} [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
    (e : OpenPartialHomeomorph A Y) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ⊤ (e.symm ≫ₕ e) (e.symm ≫ₕ e).source :=
  contMDiffOn_id.congr (fun _ hp => e.right_inv hp.1)

variable [d.Holomorphic]

omit [Finite I] [T2Space X] in
theorem smooth_insert_down (i : I) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Cn 2) ⊤ (d.down ∘ d.insertPatch i) (d.patch i) := by
  exact ((Holomorphic.backward (d := d) i).comp contMDiff_affineBlowdown.contMDiffOn
    (fun _ hp => hp)).congr (fun _ hp => d.down_insert hp)

omit [Finite I] [T2Space X] in
theorem smooth_read_ordinary (i : I) :
    ContMDiffOn 𝓘(ℂ, Cn 2) 𝓘(ℂ, ℂ × ℂ) ⊤ (d.readPatch i ∘ d.ordinary)
      (d.regular ∩ (d.coord i).source) := by
  refine (contMDiffOn_affineBlowupLift.comp ((Holomorphic.forward (d := d) i).mono
    inter_subset_right) (fun _ hx => (d.regular_iff hx.2).mp hx.1)).congr ?_
  exact fun _ hx => if_neg ((d.regular_iff hx.2).mp hx.1)

variable [IsManifold 𝓘(ℂ, Cn 2) ⊤ X]

private theorem transition {a b : OpenPartialHomeomorph d.Space (Cn 2)}
    (ha : a ∈ d.charts) (hb : b ∈ d.charts) :
    ContDiffOn ℂ (⊤ : ℕ∞ω) (a.symm ≫ₕ b) (a.symm ≫ₕ b).source := by
  rcases ha with ⟨x, rfl⟩ | ⟨i, p, rfl⟩ <;> rcases hb with ⟨y, rfl⟩ | ⟨j, q, rfl⟩
  · exact smoothRefinement contMDiffOn_chart_symm contMDiffOn_chart (smoothSame d.exteriorChart)
  · exact smoothRefinement contMDiffOn_chart_symm (affineModelChart_smooth q) (d.smooth_read_ordinary j)
  · exact smoothRefinement (affineModelChart_symm_smooth p) contMDiffOn_chart
      ((d.smooth_insert_down i).mono inter_subset_left)
  · apply smoothRefinement (affineModelChart_symm_smooth p) (affineModelChart_smooth q)
    by_cases h : i = j
    · subst j
      exact smoothSame _
    · intro z hz
      exact False.elim (Set.disjoint_left.mp (d.disjoint h) ((d.interiorChart i).map_target hz.1) hz.2)

instance : IsManifold 𝓘(ℂ, Cn 2) ⊤ d.Space :=
  isManifold_of_contDiffOn 𝓘(ℂ, Cn 2) ⊤ d.Space fun _ _ ha hb => by simpa using d.transition ha hb

noncomputable def closedSurface [ConnectedSpace X] [CompactSpace X] : ClosedSurface := ⟨d.Space⟩

private theorem smooth_patch_inverse {Y E : Type} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    (e : OpenPartialHomeomorph d.Space Y) (a : OpenPartialHomeomorph Y (Cn 2))
    (ha : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Cn 2) ⊤ a a.source)
    (hatlas : e.trans a ∈ d.charts) {p : Y} (hp : p ∈ e.target) (hpa : p ∈ a.source) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Cn 2) ⊤ e.symm p := by
  have hh : e.trans a ∈ IsManifold.maximalAtlas 𝓘(ℂ, Cn 2) ⊤ d.Space :=
    IsManifold.subset_maximalAtlas hatlas
  have ht : a p ∈ (e.trans a).target := ⟨a.map_source hpa, by
    change a.symm (a p) ∈ e.target
    rwa [a.left_inv hpa]⟩
  apply ((contMDiffAt_symm_of_mem_maximalAtlas hh ht).comp p
    (ha.contMDiffAt (a.open_source.mem_nhds hpa))).congr_of_eventuallyEq
  filter_upwards [a.open_source.mem_nhds hpa] with q hq
  exact congrArg e.symm (a.left_inv hq).symm

theorem smooth_ordinary : ContMDiffOn 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ d.ordinary d.regular := by
  intro x hx
  exact (d.smooth_patch_inverse d.exteriorChart (chartAt (Cn 2) x) contMDiffOn_chart
    (Or.inl ⟨x, rfl⟩) hx (mem_chart_source _ x)).contMDiffWithinAt

end BlowupData
end GlobalBlowup

section
open OMA.S_mo_372786 Set Topology Filter Metric Asymptotics
open scoped Manifold ContDiff

section Removal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem schwarz_zero {f : ℂ → E} {r b : ℝ} {z : ℂ} (hf : DifferentiableOn ℂ f (ball 0 r))
    (hz : f 0 = 0) (hb : ∀ w ∈ ball 0 r, ‖f w‖ ≤ b) (hw : z ∈ ball 0 r) :
    ‖f z‖ ≤ b / r * ‖z‖ := by
  have hm : MapsTo f (ball 0 r) (closedBall (f 0) b) := by
    intro w h
    simpa only [mem_closedBall, hz, dist_zero_right] using hb w h
  simpa only [hz, dist_zero_right] using Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hm hw

/-- A separately holomorphic function vanishing on both axes has zero differential at zero. -/
private theorem vanishing_mixed_derivative {f : ℂ × ℂ → E} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x ∈ ball (0 : ℂ) r, ∀ y ∈ ball (0 : ℂ) r, ‖f (x, y)‖ ≤ 1)
    (hx : ∀ y ∈ ball (0 : ℂ) r, DifferentiableOn ℂ (fun x => f (x, y)) (ball 0 r))
    (hy : ∀ x ∈ ball (0 : ℂ) r, DifferentiableOn ℂ (fun y => f (x, y)) (ball 0 r))
    (hx0 : ∀ y, f (0, y) = 0) (hy0 : ∀ x, f (x, 0) = 0) :
    HasFDerivAt f (0 : (ℂ × ℂ) →L[ℂ] E) 0 := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have hsmall : ∀ᶠ p : ℂ × ℂ in 𝓝 0, 1 / r * ‖p.1‖ / r < ε := by
    have hc : Continuous (fun p : ℂ × ℂ => 1 / r * ‖p.1‖ / r) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [ball_mem_nhds (0 : ℂ × ℂ) hr, hsmall] with p hp hs
  have hp' : ‖p.1‖ < r ∧ ‖p.2‖ < r := by
    simpa only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] using hp
  have hfirst (y : ℂ) (hy : y ∈ ball (0 : ℂ) r) : ‖f (p.1, y)‖ ≤ 1 / r * ‖p.1‖ :=
    schwarz_zero (hx y hy) (hx0 y) (fun x h => hf x h y hy) (mem_ball_zero_iff.mpr hp'.1)
  have hsecond := schwarz_zero (hy p.1 (mem_ball_zero_iff.mpr hp'.1)) (hy0 p.1) hfirst
    (mem_ball_zero_iff.mpr hp'.2)
  simp only [show f 0 = 0 from hx0 0, zero_apply, sub_zero]
  exact hsecond.trans ((mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le p) hε.le))

variable [CompleteSpace E]

theorem differentiableAt_pair_of_punctured {f : ℂ × ℂ → E} (hc : ContinuousAt f 0)
    (hd : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), p ≠ 0 → DifferentiableAt ℂ f p) : DifferentiableAt ℂ f 0 := by
  let g (p : ℂ × ℂ) := f p - f (p.1, 0) - f (0, p.2) + f 0
  have hg : ContinuousAt g 0 :=
    ((hc.sub (hc.comp (f := fun p : ℂ × ℂ => (p.1, 0))
      (continuous_fst.prodMk continuous_const).continuousAt)).sub
      (hc.comp (f := fun p : ℂ × ℂ => (0, p.2))
        (continuous_const.prodMk continuous_snd).continuousAt)).add continuousAt_const
  have hgz (y : ℂ) : g (0, y) = 0 := by simp [g, sub_sub_cancel_left, Prod.mk_zero_zero]
  have hzg (x : ℂ) : g (x, 0) = 0 := by simp [g, Prod.mk_zero_zero]
  have hgsmall : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ‖g p‖ < 1 :=
    hg.norm.eventually (gt_mem_nhds (by change ‖g 0‖ < 1; rw [show g 0 = 0 from hgz 0, norm_zero]; norm_num))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hd.and hgsmall)
  let D : Set ℂ := ball 0 r
  have h0 : (0 : ℂ) ∈ D := mem_ball_self hr
  have hmem {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D) : (x, y) ∈ ball (0 : ℂ × ℂ) r := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hy)
  have ha : DifferentiableOn ℂ (fun x => f (x, 0)) D := by
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds _ hr)).mp
    refine ⟨fun x hx => ?_, hc.comp (f := fun x : ℂ => (x, 0)) (continuous_id.prodMk continuous_const).continuousAt⟩
    exact ((hball (hmem hx.1 h0)).1 (fun h => hx.2 (congrArg Prod.fst h))).comp x
      (differentiableAt_id.prodMk (differentiableAt_const 0)) |>.differentiableWithinAt
  have hb : DifferentiableOn ℂ (fun y => f (0, y)) D := by
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds _ hr)).mp
    refine ⟨fun y hy => ?_, hc.comp (f := fun y : ℂ => (0, y)) (continuous_const.prodMk continuous_id).continuousAt⟩
    exact ((hball (hmem h0 hy.1)).1 (fun h => hy.2 (congrArg Prod.snd h))).comp y
      ((differentiableAt_const 0).prodMk differentiableAt_id) |>.differentiableWithinAt
  have hdx (y : ℂ) (hy : y ∈ D) : DifferentiableOn ℂ (fun x => f (x, y)) D := by
    by_cases h : y = 0
    · subst y
      exact ha
    exact fun x hx => (((hball (hmem hx hy)).1 (fun heq => h (congrArg Prod.snd heq))).comp x
      (differentiableAt_id.prodMk (differentiableAt_const y))).differentiableWithinAt
  have hdy (x : ℂ) (hx : x ∈ D) : DifferentiableOn ℂ (fun y => f (x, y)) D := by
    by_cases h : x = 0
    · subst x
      exact hb
    exact fun y hy => (((hball (hmem hx hy)).1 (fun heq => h (congrArg Prod.fst heq))).comp y
      ((differentiableAt_const x).prodMk differentiableAt_id)).differentiableWithinAt
  have hdiff : DifferentiableAt ℂ g 0 := by
    apply HasFDerivAt.differentiableAt (vanishing_mixed_derivative hr
      (fun _ hx _ hy => (hball (hmem hx hy)).2.le) ?_ ?_ hgz hzg)
    · exact fun y hy => (((hdx y hy).sub ha).sub (differentiableOn_const (f (0, y)))).add (differentiableOn_const (f 0))
    · exact fun x hx => (((hdy x hx).sub (differentiableOn_const (f (x, 0)))).sub hb).add (differentiableOn_const (f 0))
  have ha0 := (ha 0 h0).differentiableAt (ball_mem_nhds _ hr)
  have hb0 := (hb 0 h0).differentiableAt (ball_mem_nhds _ hr)
  have heq : f = fun p => g p - f 0 + f (0, p.2) + f (p.1, 0) := by
    funext p
    simp only [g, add_sub_cancel_right, sub_add_cancel]
  rw [heq]
  exact ((hdiff.sub (differentiableAt_const (f 0))).add
    (hb0.comp (f := Prod.snd) (0 : ℂ × ℂ) differentiableAt_snd)).add (ha0.comp (f := Prod.fst) (0 : ℂ × ℂ) differentiableAt_fst)

end Removal
end

section
open Topology

namespace BlowupData

variable {X I : Type} [TopologicalSpace X]

noncomputable def recenter (chart : I → OpenPartialHomeomorph X (ℂ × ℂ))
    (hsep : Pairwise fun i j => Disjoint (chart i).source (chart j).source)
    (z : I → ℂ × ℂ) (hz : ∀ i, z i ∈ (chart i).target) : BlowupData X I where
  center i := (chart i).symm (z i)
  coord i := (chart i).transHomeomorph (Homeomorph.subRight (z i))
  mem_source i := (chart i).map_target (hz i)
  at_center i := by
    change chart i ((chart i).symm (z i)) - z i = 0
    rw [(chart i).right_inv (hz i), sub_self]
  disjoint := hsep

variable [ChartedSpace (Cn 2) X]

theorem holomorphic_recenter (chart : I → OpenPartialHomeomorph X (ℂ × ℂ))
    (hsep : Pairwise fun i j => Disjoint (chart i).source (chart j).source)
    (z : I → ℂ × ℂ) (hz : ∀ i, z i ∈ (chart i).target)
    (h : ∀ i, ContMDiffOn 𝓘(ℂ, Cn 2) 𝓘(ℂ, ℂ × ℂ) ⊤ (chart i) (chart i).source)
    (h' : ∀ i, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Cn 2) ⊤ (chart i).symm (chart i).target) :
    (recenter chart hsep z hz).Holomorphic where
  forward i := (h i).sub_const (z i)
  backward i := by
    have hadd : ContDiff ℂ (⊤ : ℕ∞ω) (fun p : ℂ × ℂ => p + z i) := contDiff_id.add contDiff_const
    exact (h' i).comp (contMDiff_iff_contDiff.mpr hadd).contMDiffOn (fun _ hp => hp)

theorem exists_centered [IsManifold 𝓘(ℂ, Cn 2) ⊤ X] [Finite I] [T2Space X]
    (x : I → X) (hx : Function.Injective x) :
    ∃ d : BlowupData X I, d.Holomorphic ∧ d.center = x := by
  have hdisj : Pairwise fun i j => Disjoint (𝓝 (x i)) (𝓝 (x j)) :=
    fun _ _ h => disjoint_nhds_nhds.mpr (hx.ne h)
  obtain ⟨U, hu, hsep⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun i => 𝓝 (x i)) hdisj
  let chart (i : I) := ((chartAt (Cn 2) (x i)).restr (U i)).transHomeomorph hopfCoordinates.toHomeomorph
  have hs : Pairwise fun i j => Disjoint (chart i).source (chart j).source := by
    intro i j hij
    exact (hsep hij).mono (fun _ hp => interior_subset hp.2) (fun _ hp => interior_subset hp.2)
  have hm (i : I) : x i ∈ (chart i).source := ⟨mem_chart_source _ _, mem_interior_iff_mem_nhds.mpr (hu i)⟩
  let z i := chart i (x i)
  have hz (i : I) : z i ∈ (chart i).target := (chart i).map_source (hm i)
  refine ⟨recenter chart hs z hz, holomorphic_recenter chart hs z hz ?_ ?_,
    funext fun i => (chart i).left_inv (hm i)⟩
  · intro i
    exact (contMDiff_iff_contDiff.mpr hopfCoordinates.contDiff).comp_contMDiffOn
      ((contMDiffOn_chart (x := x i)).mono inter_subset_left)
  · intro i
    exact (contMDiffOn_chart_symm (x := x i)).comp
      (contMDiff_iff_contDiff.mpr hopfCoordinates.symm.contDiff).contMDiffOn (fun _ hp => hp.1)

variable {k : ℕ} (d : BlowupData X (Option (Fin k)))

noncomputable def offset (p : Fin k → ℝ) (i : Option (Fin k)) : ℂ × ℂ :=
  i.elim 0 fun j => ((p j : ℂ), 0)

def parameters : Set (Fin k → ℝ) := {p | ∀ i, offset p i ∈ (d.coord i).target}

omit [ChartedSpace (Cn 2) X] in
theorem parameters_open : IsOpen d.parameters := by
  have hc (i : Option (Fin k)) : Continuous fun p : Fin k → ℝ => offset p i := by
    cases i with
    | none => exact continuous_const
    | some j => exact (Complex.continuous_ofReal.comp (continuous_apply j)).prodMk continuous_const
  rw [parameters, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => (d.coord i).open_target.preimage (hc i)

omit [ChartedSpace (Cn 2) X] in
theorem zero_parameter : (0 : Fin k → ℝ) ∈ d.parameters := by
  intro i
  have h : offset (0 : Fin k → ℝ) i = 0 := by cases i <;> simp [offset, Prod.mk_zero_zero]
  rw [h, ← d.at_center i]
  exact (d.coord i).map_source (d.mem_source i)

noncomputable def moving (p : d.parameters) : BlowupData X (Option (Fin k)) :=
  recenter d.coord d.disjoint (offset p.val) p.property

instance [d.Holomorphic] (p : d.parameters) : (d.moving p).Holomorphic :=
  holomorphic_recenter d.coord d.disjoint (offset p.val) p.property
    (Holomorphic.forward (d := d)) (Holomorphic.backward (d := d))

omit [ChartedSpace (Cn 2) X] in
theorem moving_anchor (p : d.parameters) : (d.moving p).center none = d.center none := by
  change (d.coord none).symm 0 = d.center none
  rw [← d.at_center none, (d.coord none).left_inv (d.mem_source none)]

end BlowupData

noncomputable def fixedHopfPoint : HopfCover :=
  ⟨WithLp.toLp 2 (fun _ : Fin 2 => (1 : ℂ)), by
    intro h
    exact one_ne_zero (α := ℂ) (congrArg (fun p : Cn 2 => p 0) h)⟩

/-- A deck-equivariant holomorphic vector field is determined by its value at the anchor. -/
theorem hopf_field_zero_of_anchor {field : HopfCover → Cn 2}
    (hhol : MDifferentiable 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) field)
    (heq : ∀ γ : HopfDeck, ∀ p : HopfCover, field (γ • p) = hopfLinear γ (field p))
    (ha : field fixedHopfPoint = 0) (p : HopfCover) : field p = 0 := by
  obtain ⟨linear, hl, _⟩ := exists_hopfLinear_equivariant hhol (fun k => heq (hopfGenerator ^ k))
  let x := fixedHopfPoint
  let y := hopfGenerator • x
  have hx : linear x.val = 0 := (hl x).trans ha
  have hy : linear y.val = 0 := by
    rw [hl, show y = hopfGenerator • fixedHopfPoint from rfl, heq, ha, map_zero]
  have hspan : p.val = (3 * p.val 1 - 2 * p.val 0) • x.val +
      (6 * (p.val 0 - p.val 1)) • y.val := by
    apply WithLp.ofLp_injective
    funext i
    change p.val i = ((3 * p.val 1 - 2 * p.val 0) • x.val +
      (6 * (p.val 0 - p.val 1)) • y.val) i
    have hxi : x.val i = 1 := rfl
    have hyi : y.val i = hopfWeight i := by
      change hopfLinear hopfGenerator x.val i = _
      rw [hopfLinear_generator_apply, hxi, mul_one]
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hxi, hyi, smul_eq_mul, smul_eq_mul]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl <;> norm_num [hopfWeight] <;> ring
  rw [← hl p, hspan, map_add, map_smul, map_smul, hx, hy, smul_zero, smul_zero, add_zero]

theorem exists_hopf_centers (k : ℕ) :
    ∃ d : BlowupData HopfSurface (Option (Fin k)), d.Holomorphic ∧
      d.center none = hopfProjection fixedHopfPoint := by
  let x := hopfProjection fixedHopfPoint
  let a := chartAt (Cn 2) x
  have ht : a.target.Infinite := infinite_of_mem_nhds (a x)
    (a.open_target.mem_nhds (a.map_source (mem_chart_source _ _)))
  let rest := a.symm '' a.target \ {x}
  have : Infinite rest := ((ht.image a.symm.injOn).sdiff (finite_singleton x)).to_subtype
  let seq := Infinite.natEmbedding rest
  let pts : Fin k ↪ HopfSurface := ⟨fun j => (seq j.val).val, fun _ _ h =>
    Fin.ext (seq.injective (Subtype.ext h))⟩
  have hx : x ∉ range pts := by
    rintro ⟨j, hj⟩
    exact (seq j.val).property.2 hj
  let base := pts.optionElim x hx
  obtain ⟨d, hd, heq⟩ := BlowupData.exists_centered base base.injective
  exact ⟨d, hd, congrFun heq none⟩

end

section
open OMA.S_mo_372786 Set Topology Filter MeasureTheory TopologicalSpace
open scoped Manifold ContDiff NNReal

section Evaluation

variable {G : Type} {k n : ℕ} (parameter : G → (Fin k → ℝ))

theorem dimH_image_of_evaluation_bound (s : Set G) (eval : G → Cn n) (C : ℝ≥0)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (parameter x) (parameter y) ≤ C * dist (eval x) (eval y)) :
    dimH (parameter '' s) ≤ ↑(2 * n : ℕ) := by
  classical
  let f (z : Cn n) := if hz : z ∈ eval '' s then parameter (Classical.choose hz) else 0
  have hf (x : G) (hx : x ∈ s) : f (eval x) = parameter x := by
    have hm : eval x ∈ eval '' s := ⟨x, hx, rfl⟩
    rw [show f (eval x) = _ from dif_pos hm]
    obtain ⟨hy, he⟩ := Classical.choose_spec hm
    have hdist := h _ hy x hx
    rw [he, dist_self, mul_zero] at hdist
    exact dist_le_zero.mp hdist
  have hlip : LipschitzOnWith C f (eval '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hf x hx, hf y hy]
    exact h x hx y hy
  have hsub : parameter '' s ⊆ f '' (eval '' s) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨eval x, ⟨x, hx, rfl⟩, hf x hx⟩
  refine (dimH_mono hsub).trans (hlip.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans ?_))
  rw [Real.dimH_univ_eq_finrank, ← Module.finrank_mul_finrank ℝ ℂ (Cn n),
    Complex.finrank_real_complex, finrank_euclideanSpace, Fintype.card_fin]

variable [TopologicalSpace G] [SecondCountableTopology G]

/-- A high-dimensional parameter image forces arbitrarily small pairs whose evaluations are
much closer than their parameters, for every local choice of evaluation. -/
theorem exists_pairs_of_large_dimH (hlarge : ↑(2 * n : ℕ) < dimH (range parameter)) :
    ∃ g : G, ∀ eval : G → Cn n, ∃ a b : ℕ → G, Tendsto a atTop (𝓝 g) ∧ Tendsto b atTop (𝓝 g) ∧
      ∀ j : ℕ, (j : ℝ) * dist (eval (a j)) (eval (b j)) < dist (parameter (a j)) (parameter (b j)) := by
  have h : ∃ g : G, ∀ s ∈ 𝓝 g, ↑(2 * n : ℕ) < dimH (parameter '' s) := by
    by_contra! h
    choose U hU hbound using h
    obtain ⟨S, hS, hcover⟩ := TopologicalSpace.countable_cover_nhds hU
    apply hlarge.not_ge
    rw [← image_univ, ← hcover, image_iUnion₂, dimH_bUnion hS]
    exact iSup₂_le fun g _ => hbound g
  obtain ⟨g, hg⟩ := h
  refine ⟨g, fun eval => ?_⟩
  obtain ⟨U, hU⟩ := (𝓝 g).exists_antitone_basis
  have hp (j : ℕ) : ∃ x ∈ U j, ∃ y ∈ U j,
      (j : ℝ) * dist (eval x) (eval y) < dist (parameter x) (parameter y) := by
    by_contra! hn
    exact (hg _ (hU.mem j)).not_ge (dimH_image_of_evaluation_bound parameter _ eval j hn)
  choose a ha b hb hdist using hp
  exact ⟨a, b, hU.tendsto ha, hU.tendsto hb, hdist⟩

end Evaluation

section Graphs

variable {k : ℕ} (d : BlowupData HopfSurface (Option (Fin k))) [d.Holomorphic]
  (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Cn n) M]

structure EmbeddingGraph where
  parameter : d.parameters
  map : (d.moving parameter).Space → M
  holomorphic : MDifferentiable 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn n) map
  injective : Function.Injective map
  immersion : ∀ x, Function.Injective (mfderiv 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn n) map x)

namespace EmbeddingGraph

variable {d n M}

noncomputable def baseEvaluation (g : EmbeddingGraph d n M) (x : HopfSurface) : M :=
  g.map ((d.moving g.parameter).ordinary x)

variable [CompactSpace M]

/-- On the patch around each moving center, record the direction as well as the base point.
Taking the closure allows every graph to be represented in the same compact space. -/
noncomputable def patchGraph (g : EmbeddingGraph d n M) (i : Option (Fin k)) :
    Compacts ((HopfSurface × RiemannSphere) × M) :=
  let b := d.moving g.parameter
  ⟨closure ((fun p => ((b.down p, affineBlowupDirection (b.readPatch i p)), g.map p)) ''
      (b.interiorChart i).source), isClosed_closure.isCompact⟩

noncomputable def baseGraph (g : EmbeddingGraph d n M) : Compacts (HopfSurface × M) :=
  ⟨range (fun p => ((d.moving g.parameter).down p, g.map p)),
    isCompact_range ((d.moving g.parameter).continuous_down.prodMk g.holomorphic.continuous)⟩

noncomputable def code (g : EmbeddingGraph d n M) := (g.parameter.val, g.baseGraph, g.patchGraph)

noncomputable instance : TopologicalSpace (EmbeddingGraph d n M) :=
  TopologicalSpace.induced code inferInstance

instance : SecondCountableTopology (EmbeddingGraph d n M) := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (Cn n) M
  have : SecondCountableTopology HopfSurface := ChartedSpace.secondCountable_of_sigmaCompact (Cn 2) HopfSurface
  have : SecondCountableTopology RiemannSphere := ChartedSpace.secondCountable_of_sigmaCompact ℂ RiemannSphere
  exact (IsInducing.induced (code (d := d) (n := n) (M := M))).secondCountableTopology

omit [d.Holomorphic] in
theorem continuous_code : Continuous (code (d := d) (n := n) (M := M)) := continuous_induced_dom

end EmbeddingGraph

variable [CompactSpace M]

omit [CompactSpace M] in
theorem embeddingGraph_range :
    range (fun g : EmbeddingGraph d n M => g.parameter.val) =
      Subtype.val '' {p : d.parameters | (d.moving p).closedSurface.Embeds n M} := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.parameter, ⟨g.map, g.holomorphic, g.injective, g.immersion⟩, rfl⟩
  · rintro ⟨p, ⟨f, hf, hi, hd⟩, rfl⟩
    exact ⟨⟨p, f, hf, hi, hd⟩, rfl⟩

/-- The local estimate needed for the moving blowup family. -/
def HasEvaluationEstimate (g : EmbeddingGraph d n M) : Prop :=
  ∃ x ∈ (d.moving g.parameter).regular,
    let eval := fun h : EmbeddingGraph d n M => chartAt (Cn n) (g.baseEvaluation x) (h.baseEvaluation x)
    ∀ a b : ℕ → EmbeddingGraph d n M, Tendsto a atTop (𝓝 g) → Tendsto b atTop (𝓝 g) →
      ∃ j : ℕ, dist (a j).parameter.val (b j).parameter.val ≤ (j : ℝ) * dist (eval (a j)) (eval (b j))

theorem dimH_embeddable_of_evaluation (h : ∀ g : EmbeddingGraph d n M, HasEvaluationEstimate d n M g) :
    dimH (Subtype.val '' {p : d.parameters | (d.moving p).closedSurface.Embeds n M}) ≤ ↑(2 * n : ℕ) := by
  rw [← embeddingGraph_range]
  by_contra! hlarge
  obtain ⟨g, hg⟩ := exists_pairs_of_large_dimH _ hlarge
  obtain ⟨x, _, hx⟩ := h g
  obtain ⟨a, b, ha, hb, hl⟩ := hg (fun h => chartAt (Cn n) (g.baseEvaluation x) (h.baseEvaluation x))
  obtain ⟨j, hj⟩ := hx a b ha hb
  exact (hl j).not_ge hj

end Graphs

theorem disproof_of_hopf_evaluation
    (estimate : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Cn n) M]
      [IsManifold 𝓘(ℂ, Cn n) ⊤ M] [CompactSpace M] [T2Space M]
      (d : BlowupData HopfSurface (Option (Fin (2 * n + 1)))) [d.Holomorphic],
      d.center none = hopfProjection fixedHopfPoint →
        ∀ g : EmbeddingGraph d n M, HasEvaluationEstimate d n M g) :
    ¬ (type_of% @OMA.S_mo_372786.main) := by
  rintro ⟨n, M, topology, charts, manifold, compact, hausdorff, universal⟩
  obtain ⟨d, hd, ha⟩ := exists_hopf_centers (2 * n + 1)
  have hbound := dimH_embeddable_of_evaluation d n M (estimate n M d ha)
  have hsubset : d.parameters ⊆ Subtype.val '' {p : d.parameters | (d.moving p).closedSurface.Embeds n M} := by
    intro x hx
    let p : d.parameters := ⟨x, hx⟩
    exact ⟨p, universal (d.moving p).Space, rfl⟩
  have hint : (interior d.parameters).Nonempty := by rw [d.parameters_open.interior_eq]; exact ⟨_, d.zero_parameter⟩
  have hdim : dimH d.parameters = ↑(2 * n + 1 : ℕ) := by
    simpa only [Module.finrank_fin_fun] using Real.dimH_of_nonempty_interior hint
  have hle := (dimH_mono hsubset).trans hbound
  rw [hdim] at hle
  exact (Nat.not_succ_le_self (2 * n)) (by exact_mod_cast hle)

end

section
open OMA.S_mo_372786 Set Topology Filter MeasureTheory TopologicalSpace
open scoped Manifold ContDiff NNReal

private theorem continuousAt_of_compact_graph {A X Y : Type}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    {a : A} {x : A → X} {y : A → Y} {K : A → Compacts (X × Y)}
    (hK : ContinuousAt K a) (hx : ContinuousAt x a)
    (hmem : ∀ᶠ b in 𝓝 a, (x b, y b) ∈ K b)
    (huniq : ∀ z, (x a, z) ∈ K a → z = y a) : ContinuousAt y a := by
  apply tendsto_nhds.mpr
  intro U hU hy
  have hd : Disjoint (K a : Set (X × Y)) ({x a} ×ˢ Uᶜ) := by
    apply Set.disjoint_left.mpr
    rintro ⟨p, q⟩ hp ⟨(rfl : p = _), hq⟩
    exact hq ((huniq q hp).symm ▸ hy)
  obtain ⟨V, W, hV, hW, hkv, hsw, hvw⟩ := SeparatedNhds.of_isCompact_isClosed
    (K a).isCompact (isClosed_singleton.prod hU.isClosed_compl) hd
  obtain ⟨S, T, hs, _, hxs, hut, hw⟩ := generalized_tube_lemma
    isCompact_singleton hU.isClosed_compl.isCompact hW hsw
  have hk : ∀ᶠ b in 𝓝 a, (K b : Set (X × Y)) ⊆ V :=
    hK.eventually ((Compacts.isOpen_subsets_of_isOpen hV).mem_nhds hkv)
  filter_upwards [hmem, hk, hx.eventually (hs.mem_nhds (hxs rfl))] with b hb hkb hxb
  by_contra hout
  exact Set.disjoint_left.mp hvw (hkb hb) (hw ⟨hxb, hut hout⟩)

namespace EmbeddingGraph

variable {k n : ℕ} {d : BlowupData HopfSurface (Option (Fin k))}
  {M : Type} [TopologicalSpace M] [ChartedSpace (Cn n) M] [CompactSpace M] [T2Space M]

/-- Joint continuity away from the moving exceptional curves. -/
theorem continuousAt_baseEvaluation (g : EmbeddingGraph d n M) {x : HopfSurface}
    (hx : x ∈ (d.moving g.parameter).regular) :
    ContinuousAt (fun p : EmbeddingGraph d n M × HopfSurface => p.1.baseEvaluation p.2) (g, x) := by
  apply continuousAt_of_compact_graph (K := fun p : EmbeddingGraph d n M × HopfSurface => p.1.baseGraph)
    (x := Prod.snd) (continuous_code.snd.fst.comp continuous_fst).continuousAt continuous_snd.continuousAt
  · exact Eventually.of_forall fun p => ⟨(d.moving p.1.parameter).ordinary p.2, rfl⟩
  · rintro z ⟨p, hp⟩
    have hdown : (d.moving g.parameter).down p = x := congrArg Prod.fst hp
    have hmap : g.map p = z := congrArg Prod.snd hp
    have h : p ∈ (d.moving g.parameter).down ⁻¹' {x} := hdown
    rw [(d.moving g.parameter).fiber_regular hx, mem_singleton_iff] at h
    exact hmap.symm.trans (congrArg g.map h)

private theorem patchGraph_unique (g : EmbeddingGraph d n M) (i : Option (Fin k))
    {p : (d.moving g.parameter).Space} (hp : p ∈ ((d.moving g.parameter).interiorChart i).source)
    {z : M} (hz : (((d.moving g.parameter).down p,
      affineBlowupDirection ((d.moving g.parameter).readPatch i p)), z) ∈ g.patchGraph i) : z = g.map p := by
  let b := d.moving g.parameter
  let F (a : b.Space × RiemannSphere) := ((b.down a.1, a.2), g.map a.1)
  let dir := affineBlowupDirection ∘ b.readPatch i
  let s := (b.interiorChart i).source
  let graph : Set (b.Space × RiemannSphere) := {a | a.1 ∈ s ∧ dir a.1 = a.2}
  have hF : Continuous F :=
    ((b.continuous_down.comp continuous_fst).prodMk continuous_snd).prodMk
      (g.holomorphic.continuous.comp continuous_fst)
  have hm : ((b.down p, dir p), z) ∈ closure (F '' graph) := by
    apply closure_mono _ hz
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(q, dir q), ⟨hq, rfl⟩, rfl⟩
  obtain ⟨⟨q, v⟩, hq, heq⟩ := hF.isClosedMap.closure_image_subset graph hm
  have hbase : b.down q = b.down p := congrArg (fun a => a.1.1) heq
  have hv : v = dir p := congrArg (fun a => a.1.2) heq
  have hmap : g.map q = z := congrArg Prod.snd heq
  have hqs : q ∈ s := by
    change b.down q ∈ (b.coord i).source
    rw [hbase]
    exact hp
  have hc : ContinuousAt dir q := continuous_affineBlowupDirection.continuousAt.comp
    ((b.interiorChart i).continuousAt hqs)
  have he : dir q = v := by
    by_contra h
    have hd : ContinuousAt (fun a : b.Space × RiemannSphere => (dir a.1, a.2)) (q, v) :=
      (hc.comp (f := Prod.fst) (x := (q, v)) continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
    have hh : ∀ᶠ a : b.Space × RiemannSphere in 𝓝 (q, v), dir a.1 ≠ a.2 :=
      hd.eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h)
    exact (mem_closure_iff_frequently.mp hq)
      (hh.mono fun a ha h => ha h.2)
  have hread : b.readPatch i q = b.readPatch i p := by
    apply Subtype.ext
    refine Prod.ext ?_ (he.trans hv)
    change affineBlowdown (b.readPatch i q) = affineBlowdown (b.readPatch i p)
    rw [b.blowdown_read, b.blowdown_read, hbase]
  exact hmap.symm.trans (congrArg g.map ((b.interiorChart i).injOn hqs hp hread))

noncomputable def patchEvaluation (g : EmbeddingGraph d n M) (i : Option (Fin k))
    (a : AffineBlowup) : M := g.map ((d.moving g.parameter).insertPatch i a)

theorem continuousAt_patchEvaluation (g : EmbeddingGraph d n M) (i : Option (Fin k))
    {a : AffineBlowup} (ha : a ∈ (d.moving g.parameter).patch i) :
    ContinuousAt (fun p : EmbeddingGraph d n M × AffineBlowup => p.1.patchEvaluation i p.2) (g, a) := by
  let shift (p : EmbeddingGraph d n M × AffineBlowup) :=
    affineBlowdown p.2 + BlowupData.offset p.1.parameter.val i
  have hparam : Continuous fun p : EmbeddingGraph d n M × AffineBlowup => p.1.parameter.val :=
    continuous_code.fst.comp continuous_fst
  have hc : Continuous shift := by
    apply (continuous_affineBlowdown.comp continuous_snd).add
    cases i with
    | none => exact continuous_const
    | some j => exact (Complex.continuous_ofReal.comp ((continuous_apply j).comp hparam)).prodMk continuous_const
  let b (p : EmbeddingGraph d n M × AffineBlowup) := d.moving p.1.parameter
  let loc (p : EmbeddingGraph d n M × AffineBlowup) :=
    ((d.coord i).symm (shift p), affineBlowupDirection p.2)
  have ht : shift (g, a) ∈ (d.coord i).target := ha
  have hloc : ContinuousAt loc (g, a) :=
    (((d.coord i).symm.continuousAt ht).comp hc.continuousAt).prodMk
      (continuous_affineBlowupDirection.comp continuous_snd).continuousAt
  have hgraph (p : EmbeddingGraph d n M × AffineBlowup) (hp : shift p ∈ (d.coord i).target) :
      loc p = ((b p).down ((b p).insertPatch i p.2),
        affineBlowupDirection ((b p).readPatch i ((b p).insertPatch i p.2))) := by
    have hm : p.2 ∈ (b p).patch i := hp
    rw [(b p).down_insert hm, (b p).read_insert hm]
    rfl
  have hk : Continuous (fun p : EmbeddingGraph d n M × AffineBlowup => p.1.patchGraph i) :=
    ((continuous_apply i).comp continuous_code.snd.snd).comp continuous_fst
  apply continuousAt_of_compact_graph hk.continuousAt hloc
  · filter_upwards [hc.continuousAt.eventually ((d.coord i).open_target.mem_nhds ht)] with p hp
    rw [hgraph p hp]
    exact subset_closure ⟨(b p).insertPatch i p.2, ((b p).interiorChart i).map_target hp, rfl⟩
  · intro z hz
    rw [hgraph _ ht] at hz
    exact g.patchGraph_unique i (((b (g, a)).interiorChart i).map_target ha) hz

end EmbeddingGraph
end

section
open OMA.S_mo_372786 Set Topology Filter
open scoped Manifold ContDiff

/-- Descent near the exceptional fiber only requires holomorphy in a neighborhood of that fiber. -/
theorem affine_descent_near_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : AffineBlowup → E}
    (hf : ∀ z, ∀ᶠ p in 𝓝 (affineExceptional z), MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) f p) :
    (∀ p, (f ∘ affineBlowupLift) (affineBlowdown p) = f p) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), DifferentiableAt ℂ (f ∘ affineBlowupLift) x := by
  have hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) (f ∘ affineExceptional) :=
    fun z => (hf z).self_of_nhds.comp z (mdifferentiable_affineExceptional z)
  have heq (p : AffineBlowup) : (f ∘ affineBlowupLift) (affineBlowdown p) = f p := by
    by_cases hp : affineBlowdown p = 0
    · have hfiber (q : AffineBlowup) (h : affineBlowdown q = 0) : ∃ z, affineExceptional z = q := by
        change q ∈ range affineExceptional
        rw [← affineBlowdown_fiber_zero]
        exact h
      obtain ⟨w, hw⟩ := hfiber (affineBlowupLift (affineBlowdown p)) ((affineBlowdown_lift _).trans hp)
      obtain ⟨z, hz⟩ := hfiber p hp
      exact (congrArg f hw).symm.trans ((hc.apply_eq_of_compactSpace w z).trans (congrArg f hz))
    · exact congrArg f (affineBlowupLift_blowdown p hp)
  have hcontinuity : ContinuousAt (f ∘ affineBlowupLift) 0 := by
    apply tendsto_nhds.mpr
    intro U hu hz
    have hnear : ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), ∀ p ∈ affineBlowdown ⁻¹' {x}, f p ∈ U := by
      apply isProperMap_affineBlowdown.isClosedMap.eventually_nhds_fiber
      rw [affineBlowdown_fiber_zero]
      rintro _ ⟨z, rfl⟩
      have hm : f (affineExceptional z) ∈ U := heq (affineExceptional z) ▸
        (show (f ∘ affineBlowupLift) (affineBlowdown (affineExceptional z)) ∈ U from hz)
      exact (hf z).self_of_nhds.continuousAt.eventually (hu.mem_nhds hm)
    exact hnear.mono fun x h => h (affineBlowupLift x) (affineBlowdown_lift x)
  have hd : ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), x ≠ 0 → DifferentiableAt ℂ (f ∘ affineBlowupLift) x := by
    have hnear : ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), ∀ p ∈ affineBlowdown ⁻¹' {x},
        MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) f p := by
      apply isProperMap_affineBlowdown.isClosedMap.eventually_nhds_fiber
      rw [affineBlowdown_fiber_zero]
      rintro _ ⟨z, rfl⟩
      exact hf z
    filter_upwards [hnear] with x hx hne
    have h := (contMDiffOn_affineBlowupLift.contMDiffAt
      (isOpen_compl_singleton.mem_nhds hne)).mdifferentiableAt (by decide)
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((hx (affineBlowupLift x) (affineBlowdown_lift x)).comp x h)
  refine ⟨heq, ?_⟩
  filter_upwards [hd] with x hx
  by_cases h : x = 0
  · subst x
    exact differentiableAt_pair_of_punctured hcontinuity hd
  · exact hx h

/-- If a projected infinitesimal displacement differs from the center velocity by a vector
along the exceptional direction, then its descended value equals the center velocity. -/
theorem affine_descent_at_moving_center {f : AffineBlowup → ℂ × ℂ} {velocity : ℂ × ℂ}
    (hf : ∀ z, ∀ᶠ p in 𝓝 (affineExceptional z), MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) f p)
    (hline : ∀ z, affineBlowupIncidence (f (affineExceptional z) - velocity, z)) :
    (f ∘ affineBlowupLift) 0 = velocity := by
  have heq (z : RiemannSphere) : (f ∘ affineBlowupLift) 0 = f (affineExceptional z) :=
    (affine_descent_near_zero hf).1 (affineExceptional z)
  apply sub_eq_zero.mp
  apply Prod.ext
  · rw [heq OnePoint.infty]
    exact hline OnePoint.infty
  · rw [heq ((0 : ℂ) : RiemannSphere)]
    have h := hline ((0 : ℂ) : RiemannSphere)
    change (f (affineExceptional ((0 : ℂ) : RiemannSphere)) - velocity).2 =
      (f (affineExceptional ((0 : ℂ) : RiemannSphere)) - velocity).1 * 0 at h
    exact h.trans (mul_zero _)

end

end OMA.Mo372786

namespace OMA.Mo372786
section Normal
open Set Filter Topology Metric Asymptotics

variable {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {x : E} {r B : ℝ} {f : E → F}

omit [NormedSpace ℂ E] [NormedSpace ℂ F] in
private theorem bound_at_center (hr : 0 < r) (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ B) :
    MapsTo f (ball x r) (closedBall (f x) (B+B)) := fun y hy =>
  mem_closedBall_iff_norm.mpr (norm_sub_le_of_le (hb y hy) (hb x (mem_ball_self hr)))

/-- Apply Schwarz to a translated difference to control the variation of the Jacobian. -/
private theorem variation_fderiv (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball x (2*r)))
    (hb : ∀ z ∈ ball x (2*r), ‖f z‖ ≤ B) {y : E} (hy : y ∈ ball x r) :
    dist (fderiv ℂ f y) (fderiv ℂ f x) ≤
      ((B+B) / r * dist y x + (B+B) / r * dist y x) / r := by
  let g (z : E) := f (z + (y - x)) - f z
  have hsub (z) (hz : z ∈ ball x r) : ball z r ⊆ ball x (2*r) :=
    ball_subset_ball' (by linarith [mem_ball.mp hz])
  have hnear (z : E) : dist (z + (y - x)) z = dist y x := by rw [dist_eq_norm, add_sub_cancel_left, dist_eq_norm]
  have ht (z) : z + (y - x) ∈ ball z r := by rw [mem_ball, hnear]; exact hy
  have hdiff (z) (hz : z ∈ ball x r) :
      HasFDerivAt g (fderiv ℂ f (z + (y - x)) - fderiv ℂ f z) z := by
    have h₁ := (hd.differentiableAt (isOpen_ball.mem_nhds (hsub z hz (ht z)))).hasFDerivAt
    have h₂ := (hd.differentiableAt (isOpen_ball.mem_nhds (hsub z hz (mem_ball_self hr)))).hasFDerivAt
    exact (h₁.comp z ((hasFDerivAt_id (𝕜 := ℂ) z).add_const (y - x))).sub h₂
  have hbound (z) (hz : z ∈ ball x r) : ‖g z‖ ≤ (B+B)/r * dist y x := by
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.mono (hsub z hz))
      (bound_at_center hr fun a ha => hb a (hsub z hz ha)) (ht z)
    rwa [hnear, dist_eq_norm] at h
  have h := Complex.norm_fderiv_le_div_of_mapsTo_ball
    (fun z hz => (hdiff z hz).differentiableAt.differentiableWithinAt) (bound_at_center hr hbound) hr
  rwa [(hdiff x (mem_ball_self hr)).fderiv, add_sub_cancel, ← dist_eq_norm] at h

variable {u : Ultrafilter I}

theorem tendsto_of_bounded_ultra {A : Type} [NormedAddCommGroup A] [ProperSpace A]
    {a : I → A} (h : ∀ᶠ i in u, ‖a i‖ ≤ B) : Tendsto a u (𝓝 (limUnder u a)) := by
  obtain ⟨y, _, hy⟩ := (isCompact_closedBall (0 : A) B).ultrafilter_le_nhds' (u.map a)
    (show ∀ᶠ i in u, a i ∈ closedBall (0 : A) B from h.mono fun _ hi => mem_closedBall_zero_iff.mpr hi)
  have ht : Tendsto a u (𝓝 y) := hy
  rwa [ht.limUnder_eq]

variable {l : Filter I} {a : I → E → F}

omit [NormedSpace ℂ E] [NormedSpace ℂ F] in
private theorem joint_of_variation {b : F} {w : ℝ → ℝ} (hr : 0 < r)
    (hw : Tendsto w (𝓝 0) (𝓝 0)) (hc : Tendsto (fun i => a i x) l (𝓝 b))
    (hd : ∀ᶠ i in l, ∀ y ∈ ball x r, dist (a i y) (a i x) ≤ w (dist y x)) :
    Tendsto (fun p : I × E => a p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 b) := by
  have ht : Tendsto (fun p : I × E => dist p.2 x) (l ×ˢ 𝓝 x) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp tendsto_snd
  have hd' := tendsto_iff_dist_tendsto_zero.mp (hc.comp (tendsto_fst (g := 𝓝 x)))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (by simpa using (hw.comp ht).add hd')
  filter_upwards [hd.prod_mk (eventually_mem_set.mpr (ball_mem_nhds x hr))] with p hp
  exact (dist_triangle _ (a p.1 x) b).trans (add_le_add_left (hp.1 p.2 hp.2) _)

/-- A common local domain and bound for an indexed family of maps. -/
def BoundedHolomorphicAt (a : I → E → F) (l : Filter I) (x : E) : Prop :=
  ∃ B : ℝ, ∀ᶠ p : I × E in l ×ˢ 𝓝 x, DifferentiableAt ℂ (a p.1) p.2 ∧ ‖a p.1 p.2‖ ≤ B

noncomputable def holLimit (a : I → E → F) (u : Ultrafilter I) (x : E) : F :=
  limUnder u (fun i => a i x)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- Simultaneous local compactness for any collection of charts, with convergence of
Jacobians. Both convergence statements allow the argument to move with the index. -/
theorem BoundedHolomorphicAt.normal (h : BoundedHolomorphicAt a u x) :
    DifferentiableAt ℂ (holLimit a u) x ∧
    Tendsto (fun p : I × E => a p.1 p.2) ((u : Filter I) ×ˢ 𝓝 x) (𝓝 (holLimit a u x)) ∧
    Tendsto (fun p : I × E => fderiv ℂ (a p.1) p.2) ((u : Filter I) ×ˢ 𝓝 x)
      (𝓝 (fderiv ℂ (holLimit a u) x)) := by
  let := FiniteDimensional.proper ℂ F
  let := FiniteDimensional.proper ℂ (E →L[ℂ] F)
  obtain ⟨B, hB⟩ := h
  obtain ⟨P, hp, Q, hq, hm⟩ := eventually_prod_iff.mp hB
  obtain ⟨r, hr, hball⟩ := eventually_nhds_iff_ball.mp hq
  have hd {i} (hi : P i) : DifferentiableOn ℂ (a i) (ball x r) :=
    fun y hy => (hm hi (hball y hy)).1.differentiableWithinAt
  have hb {i} (hi : P i) (y) (hy : y ∈ ball x r) : ‖a i y‖ ≤ B := (hm hi (hball y hy)).2
  have hlim : ∀ᶠ y in 𝓝 x, Tendsto (fun i => a i y) u (𝓝 (holLimit a u y)) :=
    hq.mono fun y hy => tendsto_of_bounded_ultra (hp.mono fun i hi => (hm hi hy).2)
  let D := limUnder u fun i => fderiv ℂ (a i) x
  have hD : Tendsto (fun i => fderiv ℂ (a i) x) u (𝓝 D) :=
    tendsto_of_bounded_ultra (hp.mono fun i hi =>
      Complex.norm_fderiv_le_div_of_mapsTo_ball (hd hi) (bound_at_center hr (hb hi)) hr)
  have hj : Tendsto (fun p : I × E => fderiv ℂ (a p.1) p.2) ((u : Filter I) ×ˢ 𝓝 x) (𝓝 D) := by
    refine joint_of_variation (a := fun i => fderiv ℂ (a i)) (half_pos hr)
      (w := fun t => ((B+B) / (r/2) * t + (B+B) / (r/2) * t) / (r/2)) ?_ hD ?_
    · simpa using (((show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from Filter.tendsto_id).const_mul ((B+B)/(r/2))).add
        (Filter.tendsto_id.const_mul ((B+B)/(r/2)))).div_const (r/2)
    · filter_upwards [hp] with i hi y hy
      exact variation_fderiv (B := B) (f := a i) (half_pos hr) (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hd hi)
        (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hb hi) hy
  have he : HasFDerivAt (holLimit a u) D x := by
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := a) (g' := fun _ => D)
      (f' := fun i => fderiv ℂ (a i)) ?_ (hB.mono fun p h => h.1.hasFDerivAt) hlim
    exact Metric.tendstoUniformlyOnFilter_iff.mpr fun ε hε =>
      (Metric.tendsto_nhds.mp hj ε hε).mono fun p h => (dist_comm _ _).trans_lt h
  refine ⟨he.differentiableAt, ?_, by rwa [he.fderiv]⟩
  refine joint_of_variation (a := a) hr (w := fun t => (B+B)/r * t) ?_ hlim.self_of_nhds ?_
  · simpa using (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from Filter.tendsto_id).const_mul ((B+B)/r)
  · exact hp.mono fun i hi _ hy => Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd hi)
      (bound_at_center hr (hb hi)) hy

end Normal
end OMA.Mo372786

namespace OMA.Mo372786
section Secant
open Set Filter Topology Metric

variable {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {x : E} {f : E → F}
  {u : Ultrafilter I} {l : Filter I} {a : I → E → F}

omit [NormedSpace ℂ E] [NormedSpace ℂ F] in
theorem holLimit_eq_of_tendsto (h : ∀ᶠ y in 𝓝 x, Tendsto (fun i => a i y) u (𝓝 (f y))) :
    holLimit a u =ᶠ[𝓝 x] f := h.mono fun _ hy => hy.limUnder_eq

/-- First-order change of coordinates, allowing the maps and both endpoints to vary. -/
theorem tendsto_scaled_secant {p q : I → E} {c : I → ℂ} {v : E} {D : E →L[ℂ] F}
    (hd : ∀ᶠ z : I × E in l ×ˢ 𝓝 x, DifferentiableAt ℂ (a z.1) z.2)
    (hD : Tendsto (fun z : I × E => fderiv ℂ (a z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 D))
    (hp : Tendsto p l (𝓝 x)) (hq : Tendsto q l (𝓝 x))
    (hv : Tendsto (fun i => c i • (p i - q i)) l (𝓝 v)) :
    Tendsto (fun i => c i • (a i (p i) - a i (q i))) l (𝓝 (D v)) := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  have herr : Tendsto (fun i => c i • (a i (p i) - a i (q i)) - D (c i • (p i - q i))) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let b := ‖v‖ + 1
    have hb : 0 < b := by unfold b; positivity
    have hc : 0 < ε / b := div_pos hε hb
    obtain ⟨P, hP, Q, hQ, h⟩ := eventually_prod_iff.mp (hd.and (Metric.tendsto_nhds.mp hD _ hc))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hQ
    filter_upwards [hP, hp.eventually (ball_mem_nhds x hr), hq.eventually (ball_mem_nhds x hr),
      hv.norm.eventually (gt_mem_nhds (show ‖v‖ < b from lt_add_one _))] with i hi hpi hqi hvi
    have hle := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℂ) (φ := D) (f := a i)
      (fun z hz => (h hi (hball z hz)).1)
      (fun z hz => by rw [← dist_eq_norm]; exact (h hi (hball z hz)).2.le) hqi hpi
    rw [dist_zero_right, map_smul, ← smul_sub, norm_smul]
    apply (mul_le_mul_of_nonneg_left hle (norm_nonneg (c i))).trans_lt
    rw [mul_left_comm, ← norm_smul]
    exact (mul_lt_mul_of_pos_left hvi hc).trans_eq (div_mul_cancel₀ ε hb.ne')
  simpa only [sub_add_cancel, zero_add, Function.comp_apply] using herr.add (D.continuous.continuousAt.tendsto.comp hv)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- Difference quotients form a bounded family on a fixed neighborhood. -/
theorem differentiableAt_directional (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) (v : E) :
    DifferentiableAt ℂ (fun y => fderiv ℂ f y v) x := by
  let U := Ultrafilter.of (𝓝[≠] (0 : ℂ))
  let a (t : ℂ) (y : E) := t⁻¹ • (f (y + t • v) - f y)
  have heq : holLimit a U =ᶠ[𝓝 x] fun y => fderiv ℂ f y v := holLimit_eq_of_tendsto
    (hf.mono fun y hy => (hy.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.mono_left (Ultrafilter.of_le _))
  suffices ha : BoundedHolomorphicAt a U x from ha.normal.1.congr_of_eventuallyEq heq.symm
  let B := ‖f x‖ + 1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf.and (hf.self_of_nhds.continuousAt.norm.eventually (gt_mem_nhds (show ‖f x‖ < B from lt_add_one _))))
  have ht : Tendsto (fun t : ℂ => t • v) U (𝓝 0) := by
    simpa only [zero_smul] using ((show Continuous (fun t : ℂ => t • v) by fun_prop).tendsto 0).mono_left
      ((Ultrafilter.of_le (𝓝[≠] (0 : ℂ))).trans nhdsWithin_le_nhds)
  refine ⟨(B+B)/(r/2) * ‖v‖, ?_⟩
  have ht' : ∀ᶠ t : ℂ in (U : Filter ℂ), t ≠ 0 := (Ultrafilter.of_le (𝓝[≠] (0 : ℂ))) self_mem_nhdsWithin
  filter_upwards [((ht.eventually (ball_mem_nhds _ (half_pos hr))).and ht').prod_mk
    (eventually_mem_set.mpr (ball_mem_nhds x (half_pos hr)))] with p hp
  obtain ⟨t,y⟩ := p
  obtain ⟨⟨htv, hne⟩, hy⟩ := hp
  have hsub : ball y (r/2) ⊆ ball x r := ball_subset_ball' (by linarith [mem_ball.mp hy])
  have hty : y + t • v ∈ ball y (r/2) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact mem_ball_zero_iff.mp htv
  have hd (z) (hz : z ∈ ball y (r/2)) := (hball z (hsub hz)).1
  refine ⟨(((hd _ hty).comp y ((differentiableAt_id (𝕜 := ℂ)).add_const (t • v))).sub
    (hd _ (mem_ball_self (half_pos hr)))).const_smul _, ?_⟩
  have hb : MapsTo f (ball y (r/2)) (closedBall (f y) (B+B)) := fun z hz =>
    mem_closedBall_iff_norm.mpr (norm_sub_le_of_le (hball z (hsub hz)).2.le
      (hball y (hsub (mem_ball_self (half_pos hr)))).2.le)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun z hz => (hd z hz).differentiableWithinAt) hb hty
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, mul_left_comm] at h
  change ‖t⁻¹ • (f (y + t • v) - f y)‖ ≤ _
  rwa [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hne)]

end Secant
end OMA.Mo372786

namespace OMA.Mo372786
section Scale
open Set Topology Filter Metric
variable {X I C V F : Type} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem uniform_on_core {K : Set X} (hk : IsCompact K) {l : Filter I} {P : I × X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, P z) : ∀ᶠ i in l, ∀ x ∈ K, P (i,x) := by
  apply (eventually_prod_principal_iff (p := P)).mp
  exact (Filter.prod_mono le_rfl principal_le_nhdsSet) (hk.mem_prod_nhdsSet_of_forall h)

/-- Normalize on compact cores whose interiors cover the source. At each point at least
one chart then has a uniform bound nearby. Vanishing in every chart is impossible,
including when the maximum approaches the boundary of a core. -/
theorem normalize_motion [CompactSpace X] [T2Space X] [ProperSpace V]
    (u : Ultrafilter I) (U : C → Set X) (a : C → I → X → F) (δ : I → V)
    (hδ : ∀ᶠ i in (u : Filter I), δ i ≠ 0)
    (ho : ∀ c, IsOpen (U c)) (hcover : ∀ x, ∃ c, x ∈ U c)
    (ha : ∀ c, ∀ x ∈ U c, Tendsto (fun p : I × X => a c p.1 p.2) ((u : Filter I) ×ˢ 𝓝 x) (𝓝 0)) :
    ∃ (t : I → ℝ) (v : V),
      (∀ᶠ i in (u : Filter I), ‖t i • δ i‖ ≤ 1) ∧ Tendsto (fun i => t i • δ i) u (𝓝 v) ∧
      (∀ x, ∃ c, x ∈ U c ∧ ∀ᶠ p : I × X in (u : Filter I) ×ˢ 𝓝 x, ‖t p.1 • a c p.1 p.2‖ ≤ 1) ∧
      (v = 0 → (∀ c, ∀ x ∈ U c, Tendsto (fun p : I × X => t p.1 • a c p.1 p.2)
        ((u : Filter I) ×ˢ 𝓝 x) (𝓝 0)) → False) := by
  choose j hj using hcover
  choose K hk hmem hsub using fun x => exists_compact_subset (ho (j x)) (hj x)
  obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover (fun x => interior (K x))
    (fun x _ => isOpen_interior.mem_nhds (hmem x))
  let A (i : I) : Set ℝ := insert ‖δ i‖ {b | ∃ x ∈ s, ∃ y ∈ K x, ‖a (j x) i y‖ = b}
  let t (i : I) := (sSup (A i))⁻¹
  have hsmall : ∀ᶠ i in (u : Filter I), ∀ x ∈ s, ∀ y ∈ K x, ‖a (j x) i y‖ < 1 := by
    refine (eventually_all_finset s).mpr fun x _ => uniform_on_core (P := fun z => ‖a (j x) z.1 z.2‖ < 1)
      (hk x) (fun y hy => ?_)
    exact (ha (j x) y (hsub x hy)).norm.eventually (gt_mem_nhds (by simp))
  have hgood : ∀ᶠ i in (u : Filter I), 0 < sSup (A i) ∧ ∀ b ∈ A i, |t i| * b ≤ 1 := by
    filter_upwards [hδ, hsmall] with i hi hsm
    have hb : BddAbove (A i) := by
      refine ⟨max ‖δ i‖ 1, ?_⟩
      rintro b (rfl | ⟨x, hx, y, hy, rfl⟩)
      · exact le_max_left _ _
      · exact (hsm x hx y hy).le.trans (le_max_right _ _)
    have hpos := (norm_pos_iff.mpr hi).trans_le (le_csSup hb (mem_insert _ _))
    refine ⟨hpos, fun b hbi => ?_⟩
    rw [abs_of_pos (show 0 < t i from inv_pos.mpr hpos), inv_mul_le_iff₀ hpos, mul_one]
    exact le_csSup hb hbi
  have hd : ∀ᶠ i in (u : Filter I), ‖t i • δ i‖ ≤ 1 := by
    filter_upwards [hgood] with i hi
    rw [norm_smul, Real.norm_eq_abs]
    exact hi.2 _ (mem_insert _ _)
  have hv := tendsto_of_bounded_ultra hd
  refine ⟨t, _, hd, hv, fun x => ?_, fun hz hzero => ?_⟩
  · obtain ⟨z, hz⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨hzs, hx⟩ := mem_iUnion.mp hz
    refine ⟨j z, hsub z (interior_subset hx), ?_⟩
    filter_upwards [hgood.prod_mk (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hx))] with p hp
    rw [norm_smul, Real.norm_eq_abs]
    exact hp.1.2 _ (Or.inr ⟨z, hzs, p.2, hp.2, rfl⟩)
  · rw [hz] at hv
    have hl : ∀ᶠ i in (u : Filter I), ∀ x ∈ s, ∀ y ∈ K x, ‖t i • a (j x) i y‖ < 1/2 := by
      refine (eventually_all_finset s).mpr fun x _ =>
        uniform_on_core (P := fun z => ‖t z.1 • a (j x) z.1 z.2‖ < 1/2) (hk x) (fun y hy => ?_)
      exact (hzero (j x) y (hsub x hy)).norm.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨i, ⟨hi, _⟩, hsi, hdi⟩ := (hgood.and (hl.and (hv.norm.eventually
      (gt_mem_nhds (show ‖(0 : V)‖ < 1/2 by norm_num))))).exists
    have hs' : sSup (A i) ≤ sSup (A i) * (1/2) := by
      refine Real.sSup_le (fun b hb => ?_) (by positivity)
      rw [← inv_mul_le_iff₀ hi, ← abs_of_pos (inv_pos.mpr hi)]
      rcases hb with rfl | ⟨x, hx, y, hy, rfl⟩
      · simpa only [norm_smul, Real.norm_eq_abs] using hdi.le
      · simpa only [norm_smul, Real.norm_eq_abs] using (hsi x hx y hy).le
    linarith

end Scale
end OMA.Mo372786

namespace OMA.Mo372786
section Moving
open OMA.S_mo_372786 Set Topology Filter Metric Asymptotics

private theorem strict_secant {I E F 𝕜 : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [LinearMap.CompatibleSMul E F ℝ 𝕜]
    {l : Filter I} {p q : I → E} {x v : E} {c : I → ℝ} {f : E → F} {D : E →L[𝕜] F}
    (hf : HasStrictFDerivAt f D x) (hp : Tendsto p l (𝓝 x)) (hq : Tendsto q l (𝓝 x))
    (hv : Tendsto (fun i => c i • (p i - q i)) l (𝓝 v)) :
    Tendsto (fun i => c i • (f (p i) - f (q i))) l (𝓝 (D v)) := by
  have ho := (isBigO_refl c l).smul_isLittleO (hf.isLittleO.comp_tendsto (hp.prodMk_nhds hq))
  have he := ho.norm_right.tendsto_zero_of_tendsto hv.norm
  simpa only [Function.comp_apply, smul_sub, map_sub, D.map_smul_of_tower, sub_add_cancel, zero_add]
    using he.add (D.continuous.continuousAt.tendsto.comp hv)

variable {G X C : Type} [TopologicalSpace G] [TopologicalSpace X] {n k : ℕ}

/-- Coordinates for a family at a fixed member. `move c d` takes source coordinates
in chart `c` to chart `d`, while `change c d` takes target coordinates back. -/
structure MovingAtlas (X C : Type) [TopologicalSpace X] (n : ℕ)
    (param : G → Fin k → ℝ) (g : G) where
  chart : C → OpenPartialHomeomorph X (Cn 2)
  cover : ∀ x, ∃ c, x ∈ (chart c).source
  value : C → G → Cn 2 → Cn n
  joint : ∀ c, ∀ y ∈ (chart c).target,
    ContinuousAt (fun p : G × Cn 2 => value c p.1 p.2) (g, y)
  hol : ∀ c, ∀ y ∈ (chart c).target,
    ∀ᶠ p : G × Cn 2 in 𝓝 (g, y), DifferentiableAt ℂ (value c p.1) p.2
  move : C → C → (Fin k → ℝ) × Cn 2 → Cn 2
  change : C → C → Cn n → Cn n
  overlap : ∀ c d, ∀ x ∈ (chart c).source, x ∈ (chart d).source →
    let p := (param g, chart c x)
    let z := value d g (chart d x)
    move c d p = chart d x ∧
    HasStrictFDerivAt (move c d) (fderiv ℝ (move c d) p) p ∧
    HasStrictFDerivAt (change c d) (fderiv ℂ (change c d) z) z ∧
    ∀ᶠ a : G × Cn 2 in 𝓝 (g, chart c x),
      value c a.1 a.2 = change c d (value d a.1 (move c d (param a.1, a.2)))

namespace MovingAtlas
variable {param : G → Fin k → ℝ} {g : G} (A : MovingAtlas X C n param g)

/-- Infinitesimal motion of the map in each chart. Motion of the source contributes
a tangent vector on overlaps. -/
def Compatible (v : Fin k → ℝ) (w : C → Cn 2 → Cn n) : Prop :=
  (∀ c, DifferentiableOn ℂ (w c) (A.chart c).target) ∧
  ∀ c d, ∀ x ∈ (A.chart c).source, x ∈ (A.chart d).source →
    w c (A.chart c x) = fderiv ℂ (A.change c d) (A.value d g (A.chart d x))
      (w d (A.chart d x) + fderiv ℂ (A.value d g) (A.chart d x)
        (fderiv ℝ (A.move c d) (param g, A.chart c x) (v, 0)))

variable {I : Type} {u : Ultrafilter I} {a b : I → G} {t : I → ℝ} {v : Fin k → ℝ}

noncomputable def delta (a b : I → G) (t : I → ℝ) (c : C) (i : I) (z : Cn 2) :=
  t i • (A.value c (a i) z - A.value c (b i) z)

private theorem jacobian {d : C} {y : Cn 2} (hy : y ∈ (A.chart d).target)
    (hb : Tendsto b u (𝓝 g)) :
    Tendsto (fun p : I × Cn 2 => fderiv ℂ (A.value d (b p.1)) p.2) ((u : Filter I) ×ˢ 𝓝 y)
      (𝓝 (fderiv ℂ (A.value d g) y)) := by
  let f (i : I) := A.value d (b i)
  have ht := (hb.comp (tendsto_fst (g := 𝓝 y))).prodMk_nhds tendsto_snd
  have h : BoundedHolomorphicAt f u y := by
    refine ⟨‖A.value d g y‖ + 1, ?_⟩
    exact (ht.eventually (A.hol d y hy)).and (((A.joint d y hy).tendsto.comp ht).norm.eventually
      (ge_mem_nhds (lt_add_one _)))
  have heq : holLimit f u =ᶠ[𝓝 y] A.value d g := by
    refine holLimit_eq_of_tendsto ?_
    filter_upwards [(A.chart d).open_target.mem_nhds hy] with z hz
    exact (A.joint d z hz).tendsto.comp (hb.prodMk_nhds tendsto_const_nhds)
  have hlim := h.normal.2.2
  rwa [heq.fderiv_eq] at hlim

/-- Propagate a limit through an overlap. Only one side needs a local bound. -/
theorem transfer (hg : ContinuousAt param g) (ha : Tendsto a u (𝓝 g)) (hb : Tendsto b u (𝓝 g))
    (hv : Tendsto (fun i => t i • (param (a i) - param (b i))) u (𝓝 v))
    {c d : C} {x : X} (hc : x ∈ (A.chart c).source) (hd : x ∈ (A.chart d).source)
    {w : Cn n} (hw : Tendsto (fun p : I × Cn 2 => A.delta a b t d p.1 p.2)
      ((u : Filter I) ×ˢ 𝓝 (A.chart d x)) (𝓝 w)) :
    Tendsto (fun p : I × Cn 2 => A.delta a b t c p.1 p.2) ((u : Filter I) ×ˢ 𝓝 (A.chart c x))
      (𝓝 (fderiv ℂ (A.change c d) (A.value d g (A.chart d x))
        (w + fderiv ℂ (A.value d g) (A.chart d x)
          (fderiv ℝ (A.move c d) (param g, A.chart c x) (v, 0))))) := by
  obtain ⟨he, hm, hs, heq⟩ := A.overlap c d x hc hd
  let z := A.chart c x
  let y := A.chart d x
  let l := (u : Filter I) ×ˢ 𝓝 z
  let P (a : I → G) (p : I × Cn 2) := (param (a p.1), p.2)
  let R (a : I → G) := A.move c d ∘ P a
  have hP (a : I → G) (h : Tendsto a u (𝓝 g)) : Tendsto (P a) l (𝓝 (param g, z)) :=
    ((hg.tendsto.comp h).comp tendsto_fst).prodMk_nhds tendsto_snd
  have hR (a : I → G) (h : Tendsto a u (𝓝 g)) : Tendsto (R a) l (𝓝 y) := by
    have hh := hm.hasFDerivAt.continuousAt.tendsto.comp (hP a h)
    rwa [he] at hh
  have hV : Tendsto (fun p : I × Cn 2 => t p.1 • (P a p - P b p)) l (𝓝 (v, 0)) := by
    simpa [P, Prod.smul_mk, Prod.mk_sub_mk, Function.comp_def] using
      (hv.comp (tendsto_fst (g := 𝓝 z))).prodMk_nhds (tendsto_const_nhds (x := (0 : Cn 2)))
  have hM := strict_secant hm (hP a ha) (hP b hb) hV
  let V := fderiv ℝ (A.move c d) (param g, z) (v, 0)
  have hM' : Tendsto (fun p : I × Cn 2 => (t p.1 : ℂ) • (R a p - R b p)) l (𝓝 V) := by
    simp only [Complex.coe_smul]; exact hM
  have hy := (A.chart d).map_source hd
  have hproj : Tendsto (fun q : (I × Cn 2) × Cn 2 => (q.1.1, q.2)) (l ×ˢ 𝓝 y)
      ((u : Filter I) ×ˢ 𝓝 y) := (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
  have hB := tendsto_scaled_secant (a := fun p : I × Cn 2 => A.value d (b p.1))
    (hproj.eventually (((hb.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually (A.hol d y hy)))
    ((A.jacobian hy hb).comp hproj) (hR a ha) (hR b hb) hM'
  simp only [Complex.coe_smul] at hB
  have hsum : Tendsto (fun p : I × Cn 2 => t p.1 •
      (A.value d (a p.1) (R a p) - A.value d (b p.1) (R b p))) l
      (𝓝 (w + fderiv ℂ (A.value d g) y V)) := by
    apply ((hw.comp (tendsto_fst.prodMk (hR a ha))).add hB).congr'
    exact Eventually.of_forall fun p => by simp only [Function.comp_apply, delta, ← smul_add, sub_add_sub_cancel]
  have hj (a : I → G) (h : Tendsto a u (𝓝 g)) :
      Tendsto (fun p : I × Cn 2 => A.value d (a p.1) (R a p)) l (𝓝 (A.value d g y)) :=
    (A.joint d y hy).tendsto.comp ((h.comp tendsto_fst).prodMk_nhds (hR a h))
  apply (strict_secant hs (hj a ha) (hj b hb) hsum).congr'
  filter_upwards [((ha.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually heq,
    ((hb.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually heq] with p h₁ h₂
  unfold delta
  simp only [Function.comp_apply] at h₁ h₂
  rw [h₁, h₂]
  rfl

end MovingAtlas
end Moving
end OMA.Mo372786

namespace OMA.Mo372786.MovingAtlas
open OMA.S_mo_372786 Set Topology Filter Metric
variable {G X C : Type} [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n k : ℕ} {param : G → Fin k → ℝ} {g : G} (A : MovingAtlas X C n param g)

/-- A sequence of distinct parameter pairs gives a nonzero solution of the linearized
overlap equations. The normalization also controls every fixed evaluation. -/
theorem exists_motion {I : Type} {u : Ultrafilter I} {a b : I → G}
    (hg : ContinuousAt param g) (ha : Tendsto a u (𝓝 g)) (hb : Tendsto b u (𝓝 g))
    (hne : ∀ᶠ i in (u : Filter I), param (a i) ≠ param (b i)) :
    ∃ (t : I → ℝ) (v : Fin k → ℝ) (w : C → Cn 2 → Cn n), A.Compatible v w ∧
      (∀ᶠ i in (u : Filter I), ‖t i • (param (a i) - param (b i))‖ ≤ 1) ∧
      (∀ c, ∀ z ∈ (A.chart c).target, Tendsto (fun i => A.delta a b t c i z) u (𝓝 (w c z))) ∧
      (v = 0 → (∀ c, ∀ z ∈ (A.chart c).target, w c z = 0) → False) := by
  let D (c : C) (i : I) (x : X) := A.value c (a i) (A.chart c x) - A.value c (b i) (A.chart c x)
  have hD (c : C) (x : X) (hx : x ∈ (A.chart c).source) :
      Tendsto (fun p : I × X => D c p.1 p.2) ((u : Filter I) ×ˢ 𝓝 x) (𝓝 0) := by
    have h (a : I → G) (h : Tendsto a u (𝓝 g)) :=
      (A.joint c _ ((A.chart c).map_source hx)).tendsto.comp
        ((h.comp (tendsto_fst (g := 𝓝 x))).prodMk_nhds (((A.chart c).continuousAt hx).tendsto.comp tendsto_snd))
    simpa only [sub_self, Function.comp_apply] using (h a ha).sub (h b hb)
  obtain ⟨t, v, ht, hv, hlocal, hn⟩ := normalize_motion u (fun c => (A.chart c).source) D
    (fun i => param (a i) - param (b i)) (hne.mono fun _ h => sub_ne_zero.mpr h)
    (fun c => (A.chart c).open_source) A.cover hD
  let w (c : C) := holLimit (A.delta a b t c) u
  have hdiff (c : C) (z : Cn 2) (hz : z ∈ (A.chart c).target) :
      ∀ᶠ p : I × Cn 2 in (u : Filter I) ×ˢ 𝓝 z, DifferentiableAt ℂ (A.delta a b t c p.1) p.2 := by
    filter_upwards [((ha.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually (A.hol c z hz),
      ((hb.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually (A.hol c z hz)] with p h₁ h₂
    exact (h₁.sub h₂).const_smul (t p.1)
  have hlim (c : C) (z : Cn 2) (hz : z ∈ (A.chart c).target) :
      BoundedHolomorphicAt (A.delta a b t c) u z := by
    let x := (A.chart c).symm z
    have hx : x ∈ (A.chart c).source := (A.chart c).map_target hz
    obtain ⟨d, hd, hbound⟩ := hlocal x
    have hy := (A.chart d).map_source hd
    have hbd : BoundedHolomorphicAt (A.delta a b t d) u (A.chart d x) := by
      have hct := ((A.chart d).symm.continuousAt hy).tendsto
      rw [(A.chart d).left_inv hd] at hct
      refine ⟨1, (hdiff d _ hy).and ?_⟩
      filter_upwards [((tendsto_fst (g := 𝓝 (A.chart d x))).prodMk (hct.comp tendsto_snd)).eventually hbound,
        tendsto_snd.eventually ((A.chart d).open_target.mem_nhds hy)] with p h₁ h₂
      simp only [D, Function.comp_apply, (A.chart d).right_inv h₂] at h₁
      exact h₁
    have H := A.transfer hg ha hb hv hx hd hbd.normal.2.1
    rw [show A.chart c x = z from (A.chart c).right_inv hz] at H
    exact ⟨_, (hdiff c z hz).and (H.norm.eventually (ge_mem_nhds (lt_add_one _)))⟩
  have hJ (c : C) (z : Cn 2) (hz : z ∈ (A.chart c).target) := (hlim c z hz).normal.2.1
  refine ⟨t, v, w, ⟨fun c z hz => (hlim c z hz).normal.1.differentiableWithinAt, ?_⟩, ht, ?_, ?_⟩
  · intro c d x hc hd
    exact tendsto_nhds_unique (hJ c _ ((A.chart c).map_source hc))
      (A.transfer hg ha hb hv hc hd (hJ d _ ((A.chart d).map_source hd)))
  · intro c z hz
    exact (hJ c z hz).comp (Filter.tendsto_id.prodMk tendsto_const_nhds)
  · intro hz hw
    apply hn hz
    intro c x hx
    have h := (hJ c _ ((A.chart c).map_source hx)).comp
      (tendsto_fst.prodMk (((A.chart c).continuousAt hx).tendsto.comp (tendsto_snd (f := (u : Filter I)))))
    rw [show holLimit (A.delta a b t c) u (A.chart c x) = 0 from hw c _ ((A.chart c).map_source hx)] at h
    exact h

def RigidAt (c : C) (z : Cn 2) : Prop :=
  ∀ v w, A.Compatible v w → w c z = 0 → v = 0 ∧ ∀ d, ∀ y ∈ (A.chart d).target, w d y = 0

/-- Injectivity of one evaluation for infinitesimal motions gives the nonlinear estimate. -/
theorem estimate (hg : ContinuousAt param g) {c : C} {z : Cn 2} (hz : z ∈ (A.chart c).target)
    (hr : A.RigidAt c z) (a b : ℕ → G) (ha : Tendsto a atTop (𝓝 g)) (hb : Tendsto b atTop (𝓝 g)) :
    ∃ j : ℕ, dist (param (a j)) (param (b j)) ≤ (j : ℝ) * dist (A.value c (a j) z) (A.value c (b j) z) := by
  by_contra! h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hne : ∀ᶠ i in (u : Filter ℕ), param (a i) ≠ param (b i) :=
    .of_forall fun i => dist_pos.mp ((mul_nonneg (Nat.cast_nonneg _) dist_nonneg).trans_lt (h i))
  obtain ⟨t, v, w, hw, ht, hl, hn⟩ := A.exists_motion hg (ha.mono_left hu) (hb.mono_left hu) hne
  have he : w c z = 0 := by
    apply tendsto_nhds_unique (hl c z hz)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.mono_left hu))
    filter_upwards [ht, (eventually_gt_atTop 0).filter_mono hu] with j hj hpos
    have hpos' : 0 < (j : ℝ) := by exact_mod_cast hpos
    rw [Function.comp_apply, ← one_div, le_div_iff₀ hpos', delta, norm_smul, mul_assoc, mul_comm _ (j : ℝ)]
    rw [norm_smul] at hj
    simpa only [dist_eq_norm] using (mul_le_mul_of_nonneg_left (h j).le (norm_nonneg (t j))).trans
      (by simpa only [dist_eq_norm] using hj)
  exact (hr v w hw he).elim hn

end OMA.Mo372786.MovingAtlas

namespace OMA.Mo372786
open OMA.S_mo_372786 Set Topology Filter BlowupData
open scoped Manifold ContDiff

inductive SourceChart (k : ℕ) where
  | base (x : HopfSurface)
  | patch (i : Option (Fin k)) (p : AffineBlowup)

namespace SourceChart
variable {k : ℕ} (d : BlowupData HopfSurface (Option (Fin k)))

noncomputable def model (p : d.parameters) : SourceChart k → OpenPartialHomeomorph (d.moving p).Space (Cn 2)
  | base x => (d.moving p).exteriorChart.trans (chartAt (Cn 2) x)
  | patch i a => ((d.moving p).interiorChart i).trans (affineModelChart a)

theorem mem_atlas (p : d.parameters) (c : SourceChart k) : model d p c ∈ (d.moving p).charts := by
  cases c with
  | base x => exact Or.inl ⟨x, rfl⟩
  | patch i a => exact Or.inr ⟨i, a, rfl⟩

theorem cover (p : d.parameters) (x : (d.moving p).Space) : ∃ c, x ∈ (model d p c).source := by
  obtain ⟨e, he, hx⟩ := (d.moving p).charts_cover x
  rcases he with ⟨y, rfl⟩ | ⟨i, a, rfl⟩
  · exact ⟨base y, hx⟩
  · exact ⟨patch i a, hx⟩

theorem smooth_offset (i : Option (Fin k)) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun p : Fin k → ℝ => offset p i) := by
  cases i with
  | none => exact contDiff_const
  | some j => exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j)).prodMk contDiff_const

theorem continuous_center (i : Option (Fin k)) :
    Continuous (fun p : d.parameters => (d.moving p).center i) := by
  exact (d.coord i).continuousOn_symm.comp_continuous ((smooth_offset i).continuous.comp continuous_subtype_val)
    (fun p => p.property i)

theorem regular_open : IsOpen {p : d.parameters × HopfSurface | p.2 ∈ (d.moving p.1).regular} := by
  have heq : {p : d.parameters × HopfSurface | p.2 ∈ (d.moving p.1).regular} =
      ⋂ i, {p | (d.moving p.1).center i ≠ p.2} := by
    ext p
    simp [regular]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun ((continuous_center d i).comp continuous_fst) continuous_snd

theorem eventually_target (c : SourceChart k) {p : d.parameters} {z : Cn 2}
    (hz : z ∈ (model d p c).target) :
    ∀ᶠ r : d.parameters × Cn 2 in 𝓝 (p, z), r.2 ∈ (model d r.1 c).target := by
  cases c with
  | base x =>
    let e := chartAt (Cn 2) x
    have h₁ : z ∈ e.target := hz.1
    have h₂ : e.symm z ∈ (d.moving p).regular := hz.2
    have ht : ContinuousAt (fun r : d.parameters × Cn 2 => (r.1, e.symm r.2)) (p,z) :=
      continuousAt_fst.prodMk ((e.symm.continuousAt h₁).comp continuousAt_snd)
    exact (continuousAt_snd.eventually (e.open_target.mem_nhds h₁)).and
      (ht.eventually ((regular_open d).mem_nhds h₂))
  | patch i a =>
    let e := affineModelChart a
    have h₁ : z ∈ e.target := hz.1
    have h₂ : affineBlowdown (e.symm z) + offset p.val i ∈ (d.coord i).target := hz.2
    have ht : ContinuousAt (fun r : d.parameters × Cn 2 => affineBlowdown (e.symm r.2) + offset r.1.val i) (p,z) :=
      (continuous_affineBlowdown.continuousAt.comp ((e.symm.continuousAt h₁).comp continuousAt_snd)).add
        ((smooth_offset i).continuous.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
    exact (continuousAt_snd.eventually (e.open_target.mem_nhds h₁)).and
      (ht.eventually ((d.coord i).open_target.mem_nhds h₂))

noncomputable def move : SourceChart k → SourceChart k → (Fin k → ℝ) × Cn 2 → Cn 2
  | base x, base y, r => chartAt (Cn 2) y ((chartAt (Cn 2) x).symm r.2)
  | base x, patch i b, r => affineModelChart b (affineBlowupLift
      (d.coord i ((chartAt (Cn 2) x).symm r.2) - offset r.1 i))
  | patch i a, base y, r => chartAt (Cn 2) y ((d.coord i).symm
      (affineBlowdown ((affineModelChart a).symm r.2) + offset r.1 i))
  | patch _ a, patch _ b, r => affineModelChart b ((affineModelChart a).symm r.2)

variable {d} {p : d.parameters} {z : Cn 2}

theorem read_base {i : Option (Fin k)} {x : HopfSurface} (hx : x ∈ (d.coord i).source)
    (hr : x ∈ (d.moving p).regular) :
    (d.moving p).readPatch i ((d.moving p).ordinary x) = affineBlowupLift (d.coord i x - offset p.val i) :=
  if_neg (((d.moving p).regular_iff (i := i) hx).mp hr)

theorem move_eq {c e : SourceChart k} (hz : z ∈ (model d p c).target)
    (he : (model d p c).symm z ∈ (model d p e).source) :
    move d c e (p.val,z) = model d p e ((model d p c).symm z) := by
  cases c with
  | base x =>
    cases e with
    | base y => rfl
    | patch i b => exact congrArg (affineModelChart b) (read_base (d := d) (p := p) (i := i) he.1 hz.2).symm
  | patch i a =>
    cases e with
    | base y => exact congrArg (chartAt (Cn 2) y) ((d.moving p).down_insert (i := i) (p := (affineModelChart a).symm z) hz.2).symm
    | patch j b =>
      have h : i = j := by
        by_contra hn
        exact Set.disjoint_left.mp ((d.moving p).disjoint hn)
          (((d.moving p).interiorChart i).map_target hz.2) he.1
      subst j
      exact congrArg (affineModelChart b) ((d.moving p).read_insert (i := i) (p := (affineModelChart a).symm z) hz.2).symm

end SourceChart
end OMA.Mo372786

namespace OMA.Mo372786.SourceChart
open OMA.S_mo_372786 Set Topology Filter BlowupData
open scoped Manifold ContDiff

variable {k : ℕ} {d : BlowupData HopfSurface (Option (Fin k))}
  {p : d.parameters} {z : Cn 2} {c e : SourceChart k}

private theorem down_continuous (hz : z ∈ (model d p c).target) :
    ContinuousAt (fun r : d.parameters × Cn 2 => (d.moving r.1).down ((model d r.1 c).symm r.2)) (p,z) := by
  cases c with
  | base x => exact ((chartAt (Cn 2) x).symm.continuousAt hz.1).comp (f := Prod.snd) (x := (p,z)) continuousAt_snd
  | patch i a =>
    let E := affineModelChart a
    have hs : ContinuousAt (fun r : d.parameters × Cn 2 => affineBlowdown (E.symm r.2) + offset r.1.val i) (p,z) :=
      (continuous_affineBlowdown.continuousAt.comp ((E.symm.continuousAt hz.1).comp continuousAt_snd)).add
        ((smooth_offset i).continuous.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
    have ht := ((d.coord i).symm.continuousAt (show affineBlowdown (E.symm z) + offset p.val i ∈ (d.coord i).target from hz.2)).tendsto.comp hs.tendsto
    apply ContinuousAt.congr (show ContinuousAt ((d.coord i).symm ∘ (fun r : d.parameters × Cn 2 => affineBlowdown (E.symm r.2) + offset r.1.val i)) (p,z) from ht)
    filter_upwards [eventually_target d _ hz] with r hr
    exact ((d.moving r.1).down_insert (i := i) (p := E.symm r.2) hr.2).symm

/-- Overlaps in the moving source persist for small simultaneous changes of the
coordinates and parameter. -/
theorem eventually_source (hz : z ∈ (model d p c).target) (he : (model d p c).symm z ∈ (model d p e).source) :
    ∀ᶠ r : d.parameters × Cn 2 in 𝓝 (p,z), (model d r.1 c).symm r.2 ∈ (model d r.1 e).source := by
  have hdown := down_continuous hz
  cases e with
  | base y =>
    exact ((continuousAt_fst.prodMk hdown).eventually ((regular_open d).mem_nhds he.1)).and
      (hdown.eventually ((chartAt (Cn 2) y).open_source.mem_nhds he.2))
  | patch i b =>
    have hs := hdown.eventually ((d.coord i).open_source.mem_nhds he.1)
    refine hs.and ?_
    cases c with
    | base x =>
      let f (r : d.parameters × Cn 2) := d.coord i ((chartAt (Cn 2) x).symm r.2) - offset r.1.val i
      have h₁ : ContinuousAt (fun r : d.parameters × Cn 2 => d.coord i ((chartAt (Cn 2) x).symm r.2)) (p,z) :=
        ((d.coord i).continuousAt he.1).tendsto.comp hdown.tendsto
      have hf : ContinuousAt f (p,z) := h₁.sub
        ((smooth_offset i).continuous.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
      have hne : f (p,z) ≠ 0 := ((d.moving p).regular_iff (i := i) he.1).mp hz.2
      have hL := (continuousOn_affineBlowupLift.continuousAt (isOpen_compl_singleton.mem_nhds hne)).tendsto.comp hf.tendsto
      have hbe : affineBlowupLift (f (p,z)) ∈ (affineModelChart b).source := by
        have h := he.2
        change (d.moving p).readPatch i ((d.moving p).ordinary ((chartAt (Cn 2) x).symm z)) ∈ (affineModelChart b).source at h
        rwa [read_base (x := (chartAt (Cn 2) x).symm z) he.1 hz.2] at h
      filter_upwards [hs, eventually_target d _ hz, hL.eventually ((affineModelChart b).open_source.mem_nhds hbe)] with r hr ht h
      change (d.moving r.1).readPatch i ((d.moving r.1).ordinary ((chartAt (Cn 2) x).symm r.2)) ∈ (affineModelChart b).source
      rwa [read_base (x := (chartAt (Cn 2) x).symm r.2) hr ht.2]
    | patch j a =>
      have h : j = i := by
        by_contra hn
        exact Set.disjoint_left.mp ((d.moving p).disjoint hn)
          (((d.moving p).interiorChart j).map_target hz.2) he.1
      subst i
      have hb : (affineModelChart a).symm z ∈ (affineModelChart b).source := by
        rw [← (d.moving p).read_insert (i := j) (p := (affineModelChart a).symm z) hz.2]
        exact he.2
      filter_upwards [eventually_target d _ hz, (((affineModelChart a).symm.continuousAt hz.1).comp
        continuousAt_snd).eventually ((affineModelChart b).open_source.mem_nhds hb)] with r ht hr
      change (d.moving r.1).readPatch j ((d.moving r.1).insertPatch j ((affineModelChart a).symm r.2)) ∈ (affineModelChart b).source
      rwa [(d.moving r.1).read_insert ht.2]

end OMA.Mo372786.SourceChart

namespace OMA.Mo372786.SourceChart
open OMA.S_mo_372786 Set Topology Filter BlowupData
open scoped Manifold ContDiff

variable {k : ℕ} {d : BlowupData HopfSurface (Option (Fin k))} [d.Holomorphic]
  {p : d.parameters} {z : Cn 2} {c e : SourceChart k}

theorem smooth_move (hz : z ∈ (model d p c).target) (he : (model d p c).symm z ∈ (model d p e).source) :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (move d c e) (p.val,z) := by
  cases c with
  | base x =>
    let X := chartAt (Cn 2) x
    have hx := (contMDiffOn_chart_symm (I := 𝓘(ℂ, Cn 2)) (n := ⊤) (x := x)).contMDiffAt (X.open_target.mem_nhds hz.1)
    cases e with
    | base y =>
      have hy := (contMDiffOn_chart (I := 𝓘(ℂ, Cn 2)) (n := ⊤) (x := y)).contMDiffAt
        ((chartAt (Cn 2) y).open_source.mem_nhds (show X.symm z ∈ _ from he.2))
      exact ((contMDiffAt_iff_contDiffAt.mp (hy.comp z hx)).restrict_scalars ℝ).comp (f := Prod.snd) (p.val,z) contDiffAt_snd
    | patch i b =>
      have hi := (Holomorphic.forward (d := d) i).contMDiffAt
        ((d.coord i).open_source.mem_nhds (show X.symm z ∈ _ from he.1))
      let f (r : (Fin k → ℝ) × Cn 2) := d.coord i (X.symm r.2) - offset r.1 i
      have hd := (contMDiffAt_iff_contDiffAt.mp (hi.comp z hx)).restrict_scalars ℝ
      have hf : ContDiffAt ℝ (⊤ : ℕ∞ω) f (p.val,z) :=
        (hd.comp (f := Prod.snd) (p.val,z) contDiffAt_snd).sub
          ((smooth_offset i).contDiffAt.comp _ contDiffAt_fst)
      have hn : f (p.val,z) ≠ 0 := ((d.moving p).regular_iff (i := i) he.1).mp hz.2
      have hb : affineBlowupLift (f (p.val,z)) ∈ (affineModelChart b).source := by
        rw [show affineBlowupLift (f (p.val,z)) = (d.moving p).readPatch i ((d.moving p).ordinary (X.symm z))
          from (read_base he.1 hz.2).symm]
        exact he.2
      have hl := contMDiffOn_affineBlowupLift.contMDiffAt (isOpen_compl_singleton.mem_nhds hn)
      have h := (affineModelChart_smooth b).contMDiffAt ((affineModelChart b).open_source.mem_nhds hb)
      exact ((contMDiffAt_iff_contDiffAt.mp (h.comp _ hl)).restrict_scalars ℝ).comp _ hf
  | patch i a =>
    let E := affineModelChart a
    have ha := (affineModelChart_symm_smooth a).contMDiffAt (E.open_target.mem_nhds (show z ∈ _ from hz.1))
    cases e with
    | base y =>
      let f (r : (Fin k → ℝ) × Cn 2) := affineBlowdown (E.symm r.2) + offset r.1 i
      have hd := (contMDiffAt_iff_contDiffAt.mp ((contMDiff_affineBlowdown _).comp z ha)).restrict_scalars ℝ
      have hf : ContDiffAt ℝ (⊤ : ℕ∞ω) f (p.val,z) :=
        (hd.comp (f := Prod.snd) (p.val,z) contDiffAt_snd).add ((smooth_offset i).contDiffAt.comp _ contDiffAt_fst)
      have hi := (Holomorphic.backward (d := d) i).contMDiffAt
        ((d.coord i).open_target.mem_nhds (show f (p.val,z) ∈ _ from hz.2))
      have hy : (d.coord i).symm (f (p.val,z)) ∈ (chartAt (Cn 2) y).source := by
        change ((d.moving p).coord i).symm (affineBlowdown (E.symm z)) ∈ _
        rw [← (d.moving p).down_insert (i := i) (p := E.symm z) hz.2]
        exact he.2
      have h := (contMDiffOn_chart (I := 𝓘(ℂ, Cn 2)) (n := ⊤) (x := y)).contMDiffAt
        ((chartAt (Cn 2) y).open_source.mem_nhds hy)
      exact ((contMDiffAt_iff_contDiffAt.mp (h.comp _ hi)).restrict_scalars ℝ).comp _ hf
    | patch j b =>
      have h : i = j := by
        by_contra hn
        exact Set.disjoint_left.mp ((d.moving p).disjoint hn)
          (((d.moving p).interiorChart i).map_target hz.2) he.1
      subst j
      have hb : E.symm z ∈ (affineModelChart b).source := by
        rw [← (d.moving p).read_insert (i := i) (p := E.symm z) hz.2]
        exact he.2
      have h := (affineModelChart_smooth b).contMDiffAt ((affineModelChart b).open_source.mem_nhds hb)
      exact ((contMDiffAt_iff_contDiffAt.mp (h.comp z ha)).restrict_scalars ℝ).comp (f := Prod.snd) (p.val,z) contDiffAt_snd

end OMA.Mo372786.SourceChart

namespace OMA.Mo372786.EmbeddingGraph
open OMA.S_mo_372786 Set Topology Filter BlowupData SourceChart
open scoped Manifold ContDiff
variable {k n : ℕ} {d : BlowupData HopfSurface (Option (Fin k))}
  {M : Type} [TopologicalSpace M] [ChartedSpace (Cn n) M] [CompactSpace M] [T2Space M]

noncomputable def localMap (g : EmbeddingGraph d n M) (c : SourceChart k) (z : Cn 2) :=
  g.map ((model d g.parameter c).symm z)

theorem joint_localMap (g : EmbeddingGraph d n M) (c : SourceChart k) {z : Cn 2}
    (hz : z ∈ (model d g.parameter c).target) :
    ContinuousAt (fun r : EmbeddingGraph d n M × Cn 2 => r.1.localMap c r.2) (g,z) := by
  cases c with
  | base x =>
    have ht : ContinuousAt (fun r : EmbeddingGraph d n M × Cn 2 => (r.1, (chartAt (Cn 2) x).symm r.2)) (g,z) :=
      continuousAt_fst.prodMk (((chartAt (Cn 2) x).symm.continuousAt hz.1).comp continuousAt_snd)
    exact (g.continuousAt_baseEvaluation (x := (chartAt (Cn 2) x).symm z) hz.2).tendsto.comp ht.tendsto
  | patch i a =>
    have ht : ContinuousAt (fun r : EmbeddingGraph d n M × Cn 2 => (r.1, (affineModelChart a).symm r.2)) (g,z) :=
      continuousAt_fst.prodMk (((affineModelChart a).symm.continuousAt hz.1).comp continuousAt_snd)
    exact (g.continuousAt_patchEvaluation i (a := (affineModelChart a).symm z) hz.2).tendsto.comp ht.tendsto

omit [T2Space M] in
theorem continuous_parameter : Continuous (fun g : EmbeddingGraph d n M => g.parameter) :=
  continuous_code.fst.subtype_mk _

noncomputable def window (g : EmbeddingGraph d n M) (c : SourceChart k × M) :=
  (model d g.parameter c.1).restrOpen (g.map ⁻¹' (chartAt (Cn n) c.2).source)
    ((chartAt (Cn n) c.2).open_source.preimage g.holomorphic.continuous)

noncomputable def expression (c : SourceChart k × M) (g : EmbeddingGraph d n M) (z : Cn 2) :=
  chartAt (Cn n) c.2 (g.localMap c.1 z)

omit [CompactSpace M] [T2Space M] in
theorem cover_window (g : EmbeddingGraph d n M) (x : (d.moving g.parameter).Space) :
    ∃ c, x ∈ (g.window c).source := by
  obtain ⟨c, hc⟩ := SourceChart.cover d g.parameter x
  exact ⟨(c, g.map x), hc, mem_chart_source _ _⟩

theorem joint_expression (g : EmbeddingGraph d n M) (c : SourceChart k × M) {z : Cn 2}
    (hz : z ∈ (g.window c).target) :
    ContinuousAt (fun r : EmbeddingGraph d n M × Cn 2 => expression c r.1 r.2) (g,z) :=
  ((chartAt (Cn n) c.2).continuousAt (show g.localMap c.1 z ∈ _ from hz.2)).tendsto.comp
    (g.joint_localMap c.1 hz.1).tendsto

variable [d.Holomorphic] [IsManifold 𝓘(ℂ, Cn n) ⊤ M]

theorem hol_expression (g : EmbeddingGraph d n M) (c : SourceChart k × M) {z : Cn 2}
    (hz : z ∈ (g.window c).target) :
    ∀ᶠ r : EmbeddingGraph d n M × Cn 2 in 𝓝 (g,z), DifferentiableAt ℂ (expression c r.1) r.2 := by
  have hp : ContinuousAt (fun r : EmbeddingGraph d n M × Cn 2 => (r.1.parameter,r.2)) (g,z) :=
    (continuous_parameter.comp continuous_fst).continuousAt.prodMk continuousAt_snd
  filter_upwards [hp.eventually (eventually_target d c.1 hz.1),
    (g.joint_localMap c.1 hz.1).eventually ((chartAt (Cn n) c.2).open_source.mem_nhds hz.2)] with r ht hv
  have ha : model d r.1.parameter c.1 ∈ IsManifold.maximalAtlas 𝓘(ℂ, Cn 2) ⊤ (d.moving r.1.parameter).Space :=
    IsManifold.subset_maximalAtlas (SourceChart.mem_atlas _ _ _)
  have hs := (contMDiffAt_symm_of_mem_maximalAtlas ha ht).mdifferentiableAt (by decide)
  have h := (contMDiffOn_chart (I := 𝓘(ℂ, Cn n)) (n := ⊤) (x := c.2)).contMDiffAt
    ((chartAt (Cn n) c.2).open_source.mem_nhds hv)
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((h.mdifferentiableAt (by decide)).comp r.2 ((r.1.holomorphic _).comp r.2 hs))

end OMA.Mo372786.EmbeddingGraph

namespace OMA.Mo372786.EmbeddingGraph
open OMA.S_mo_372786 Set Topology Filter BlowupData SourceChart
open scoped Manifold ContDiff
variable {k n : ℕ} {d : BlowupData HopfSurface (Option (Fin k))}
  {M : Type} [TopologicalSpace M] [ChartedSpace (Cn n) M]

noncomputable def switchTarget (c e : SourceChart k × M) : Cn n → Cn n :=
  chartAt (Cn n) c.2 ∘ (chartAt (Cn n) e.2).symm

theorem expression_at (g : EmbeddingGraph d n M) {c : SourceChart k × M} {x : (d.moving g.parameter).Space}
    (hx : x ∈ (g.window c).source) : expression c g (g.window c x) = chartAt (Cn n) c.2 (g.map x) := by
  exact congrArg (fun y => chartAt (Cn n) c.2 (g.map y)) ((model d g.parameter c.1).left_inv hx.1)

variable [CompactSpace M] [T2Space M]

theorem eventually_expression (g : EmbeddingGraph d n M) {c e : SourceChart k × M}
    {x : (d.moving g.parameter).Space} (hc : x ∈ (g.window c).source) (he : x ∈ (g.window e).source) :
    ∀ᶠ r : EmbeddingGraph d n M × Cn 2 in 𝓝 (g,g.window c x),
      expression c r.1 r.2 = switchTarget c e
        (expression e r.1 (move d c.1 e.1 (r.1.parameter.val, r.2))) := by
  let z := g.window c x
  have hz : z ∈ (model d g.parameter c.1).target := (model d g.parameter c.1).map_source hc.1
  have hx : (model d g.parameter c.1).symm z = x := (model d g.parameter c.1).left_inv hc.1
  have hsrc : (model d g.parameter c.1).symm z ∈ (model d g.parameter e.1).source := hx.symm ▸ he.1
  have hp : ContinuousAt (fun r : EmbeddingGraph d n M × Cn 2 => (r.1.parameter,r.2)) (g,z) :=
    (continuous_parameter.comp continuous_fst).continuousAt.prodMk continuousAt_snd
  have hv : g.localMap c.1 z ∈ (chartAt (Cn n) e.2).source := by rw [localMap, hx]; exact he.2
  filter_upwards [hp.eventually (eventually_target d c.1 hz), hp.eventually (eventually_source hz hsrc),
    (g.joint_localMap c.1 hz).eventually ((chartAt (Cn n) e.2).open_source.mem_nhds hv)] with r ht hs hr
  have h : move d c.1 e.1 (r.1.parameter.val, r.2) = model d r.1.parameter e.1
      ((model d r.1.parameter c.1).symm r.2) := move_eq ht hs
  unfold localMap at hr
  unfold expression localMap switchTarget
  rw [h, (model d r.1.parameter e.1).left_inv hs, Function.comp_apply,
    (chartAt (Cn n) e.2).left_inv hr]

variable [d.Holomorphic] [IsManifold 𝓘(ℂ, Cn n) ⊤ M]

/-- A simultaneous atlas for the moving blowups and ambient charts. -/
noncomputable def movingAtlas (g : EmbeddingGraph d n M) :
    MovingAtlas (d.moving g.parameter).Space (SourceChart k × M) n
      (fun h : EmbeddingGraph d n M => h.parameter.val) g where
  chart := g.window
  cover := g.cover_window
  value := expression
  joint := fun c _ hz => g.joint_expression c hz
  hol := fun c _ hz => g.hol_expression c hz
  move c e := move d c.1 e.1
  change := switchTarget
  overlap := by
    intro c e x hc he
    let z := g.window c x
    have hz : z ∈ (model d g.parameter c.1).target := (model d g.parameter c.1).map_source hc.1
    have hx : (model d g.parameter c.1).symm z = x := (model d g.parameter c.1).left_inv hc.1
    have hsrc : (model d g.parameter c.1).symm z ∈ (model d g.parameter e.1).source := hx.symm ▸ he.1
    refine ⟨(move_eq hz hsrc).trans (congrArg (model d g.parameter e.1) hx),
      (smooth_move hz hsrc).hasStrictFDerivAt (by decide), ?_, g.eventually_expression hc he⟩
    rw [g.expression_at he]
    let E := chartAt (Cn n) e.2
    let B := chartAt (Cn n) c.2
    have h₁ := (contMDiffOn_chart_symm (I := 𝓘(ℂ, Cn n)) (n := ⊤) (x := e.2)).contMDiffAt
      (E.open_target.mem_nhds (E.map_source (show g.map x ∈ E.source from he.2)))
    have h₂ := (contMDiffOn_chart (I := 𝓘(ℂ, Cn n)) (n := ⊤) (x := c.2)).contMDiffAt
      (B.open_source.mem_nhds (show E.symm (E (g.map x)) ∈ B.source by rw [E.left_inv he.2]; exact hc.2))
    exact (contMDiffAt_iff_contDiffAt.mp (h₂.comp _ h₁)).hasStrictFDerivAt (by decide)

def RigidEvaluation (g : EmbeddingGraph d n M) : Prop :=
  ∃ x ∈ (d.moving g.parameter).regular,
    g.movingAtlas.RigidAt (base x, g.baseEvaluation x) (chartAt (Cn 2) x x)

theorem estimate_of_rigid (g : EmbeddingGraph d n M) (h : g.RigidEvaluation) :
    HasEvaluationEstimate d n M g := by
  obtain ⟨x, hx, hr⟩ := h
  let c := (base (k := k) x, g.baseEvaluation x)
  let z := chartAt (Cn 2) x x
  have hm : (d.moving g.parameter).ordinary x ∈ (g.window c).source :=
    ⟨⟨hx, mem_chart_source (Cn 2) x⟩, mem_chart_source (Cn n) (g.baseEvaluation x)⟩
  have hz : z ∈ (g.movingAtlas.chart c).target := (g.window c).map_source hm
  have he (a : EmbeddingGraph d n M) : g.movingAtlas.value c a z =
      chartAt (Cn n) (g.baseEvaluation x) (a.baseEvaluation x) := by
    change chartAt (Cn n) (g.baseEvaluation x) (a.baseEvaluation ((chartAt (Cn 2) x).symm (chartAt (Cn 2) x x))) = _
    rw [(chartAt (Cn 2) x).left_inv (mem_chart_source _ _)]
  refine ⟨x, hx, fun a b ha hb => ?_⟩
  obtain ⟨j,hj⟩ := g.movingAtlas.estimate continuous_code.fst.continuousAt hz hr a b ha hb
  rw [he, he] at hj
  exact ⟨j,hj⟩

end OMA.Mo372786.EmbeddingGraph

namespace OMA.Mo372786
open OMA.S_mo_372786
open scoped Manifold ContDiff

theorem disproof_of_hopf_rigidity
    (rigid : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Cn n) M]
      [IsManifold 𝓘(ℂ, Cn n) ⊤ M] [CompactSpace M] [T2Space M]
      (d : BlowupData HopfSurface (Option (Fin (2 * n + 1)))) [d.Holomorphic],
      d.center none = hopfProjection fixedHopfPoint → ∀ g : EmbeddingGraph d n M, g.RigidEvaluation) :
    ¬ (type_of% @OMA.S_mo_372786.main) := by
  apply disproof_of_hopf_evaluation
  intro n M _ _ _ _ _ d _ ha g
  exact g.estimate_of_rigid (rigid n M d ha g)

end OMA.Mo372786

namespace OMA.Mo372786
open OMA.S_mo_372786 Set Filter Topology
open scoped Manifold ContDiff

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {U : Set E}

private theorem holomorphic_smooth (hU : IsOpen U) (n : ℕ) {f : E → F} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ n f U := by
  induction n generalizing f with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU, contDiffOn_clm_apply]
    refine ⟨hf, by simp, fun v => ih ?_⟩
    intro x hx
    exact (differentiableAt_directional ((eventually_mem_set.mpr (hU.mem_nhds hx)).mono
      fun _ hy => hf.differentiableAt (hU.mem_nhds hy)) v).differentiableWithinAt

theorem holomorphic_jacobian (hU : IsOpen U) {f : E → F} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fderiv ℂ f) U := by
  have h := holomorphic_smooth hU (1+1) hf
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU] at h
  exact h.2.2.differentiableOn (by decide)

/-- A pointwise solution of an injective holomorphic family of linear equations is holomorphic. -/
theorem holomorphic_of_injective_system {x : E} {J : E → E →L[ℂ] F} {w : E → F} {b : E → E}
    (hJ : DifferentiableAt ℂ J x) (hi : Function.Injective (J x)) (hw : DifferentiableAt ℂ w x)
    (he : ∀ᶠ y in 𝓝 x, J y (b y) = w y) : DifferentiableAt ℂ b x := by
  obtain ⟨L, hL⟩ := (J x).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let P := L.toContinuousLinearMap
  let T (y : E) := P.comp (J y)
  have ht : T x = 1 := by
    ext v
    exact LinearMap.congr_fun hL v
  have hu : IsUnit (T x) := ht.symm ▸ isUnit_one
  have hT : DifferentiableAt ℂ T x := (differentiableAt_const P).clm_comp hJ
  have hD : DifferentiableAt ℂ (fun y => Ring.inverse (T y) (P (w y))) x :=
    ((differentiableAt_inverse hu).comp x hT).clm_apply (P.differentiableAt.comp x hw)
  apply hD.congr_of_eventuallyEq
  filter_upwards [he, hT.continuousAt.eventually (Units.isOpen.mem_nhds hu)] with y hy hunit
  rw [← hy]
  change b y = (Ring.inverse (T y) * T y) (b y)
  rw [Ring.inverse_mul_cancel _ hunit]
  rfl

end

private theorem injective_mfderiv_left {m n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Cn m) X] [ChartedSpace (Cn n) Y] {f : X → Y} {g : Y → X} {x : X}
    (hf : MDifferentiableAt 𝓘(ℂ, Cn m) 𝓘(ℂ, Cn n) f x)
    (hg : MDifferentiableAt 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn m) g (f x)) (he : g ∘ f =ᶠ[𝓝 x] id) :
    Function.Injective (mfderiv 𝓘(ℂ, Cn m) 𝓘(ℂ, Cn n) f x) := by
  have h := mfderiv_comp x hg hf
  rw [he.mfderiv_eq, mfderiv_id] at h
  intro a b hab
  have h' := congrArg (mfderiv 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn m) g (f x)) hab
  exact (DFunLike.congr_fun h a).trans (h'.trans (DFunLike.congr_fun h b).symm)

namespace EmbeddingGraph
open SourceChart
variable {n k : ℕ} {d : BlowupData HopfSurface (Option (Fin k))} [d.Holomorphic]
  {M : Type} [TopologicalSpace M] [ChartedSpace (Cn n) M] [IsManifold 𝓘(ℂ, Cn n) ⊤ M]

theorem expression_immersion (g : EmbeddingGraph d n M) (c : SourceChart k × M) {z : Cn 2}
    (hz : z ∈ (g.window c).target) : Function.Injective (fderiv ℂ (expression c g) z) := by
  let S := model d g.parameter c.1
  let T := chartAt (Cn n) c.2
  have hz' : z ∈ S.target := hz.1
  have hy : g.map (S.symm z) ∈ T.source := hz.2
  have hS : S ∈ atlas (Cn 2) (d.moving g.parameter).Space := SourceChart.mem_atlas _ _ _
  have hT : T ∈ atlas (Cn n) M := chart_mem_atlas _ _
  have hs := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, Cn 2)) hS hz'
  have ht := mdifferentiableAt_atlas (I := 𝓘(ℂ, Cn n)) hT hy
  have hs' := injective_mfderiv_left hs (mdifferentiableAt_atlas hS (S.map_target hz'))
    (S.symm.eventually_left_inverse hz')
  have ht' := injective_mfderiv_left ht (mdifferentiableAt_atlas_symm hT (T.map_source hy))
    (T.eventually_left_inverse hy)
  change Function.Injective (fderiv ℂ (T ∘ g.map ∘ S.symm) z)
  rw [← mfderiv_eq_fderiv, mfderiv_comp z ht ((g.holomorphic _).comp z hs), mfderiv_comp z (g.holomorphic _) hs]
  exact ht'.comp ((g.immersion _).comp hs')

variable [CompactSpace M] [T2Space M]

theorem differentiable_expression (g : EmbeddingGraph d n M) (c : SourceChart k × M) :
    DifferentiableOn ℂ (expression c g) (g.window c).target := fun _ hz =>
  (g.hol_expression c hz).self_of_nhds.differentiableWithinAt

theorem lift_tangent (g : EmbeddingGraph d n M) (c : SourceChart k × M) {w : Cn 2 → Cn n}
    (hw : DifferentiableOn ℂ w (g.window c).target)
    (ht : ∀ z ∈ (g.window c).target, w z ∈ range (fderiv ℂ (expression c g) z)) :
    ∃ b : Cn 2 → Cn 2, DifferentiableOn ℂ b (g.window c).target ∧
      ∀ z ∈ (g.window c).target, fderiv ℂ (expression c g) z (b z) = w z := by
  choose! b hb using ht
  refine ⟨b, fun x hx => ?_, hb⟩
  have h := (g.window c).open_target.mem_nhds hx
  exact (holomorphic_of_injective_system
    ((holomorphic_jacobian (g.window c).open_target (g.differentiable_expression c)).differentiableAt h)
    (g.expression_immersion c hx) (hw.differentiableAt h)
    ((eventually_mem_set.mpr h).mono hb)).differentiableWithinAt

end EmbeddingGraph
end OMA.Mo372786

namespace OMA.Mo372786
open OMA.S_mo_372786 Set Filter Topology SourceChart
open scoped Manifold ContDiff

namespace MovingAtlas
variable {G X C : Type} [TopologicalSpace G] [TopologicalSpace X] {n k : ℕ}
  {param : G → Fin k → ℝ} {g : G} (A : MovingAtlas X C n param g)

theorem derivative_overlap {c d : C} {x : X} (hc : x ∈ (A.chart c).source) (hd : x ∈ (A.chart d).source)
    (b : Cn 2) :
    fderiv ℂ (A.value c g) (A.chart c x) b = fderiv ℂ (A.change c d) (A.value d g (A.chart d x))
      (fderiv ℂ (A.value d g) (A.chart d x) (fderiv ℝ (A.move c d) (param g, A.chart c x) (0, b))) := by
  obtain ⟨he, hm, hs, heq⟩ := A.overlap c d x hc hd
  let z := A.chart c x
  let R (y : Cn 2) := A.move c d (param g,y)
  let L := (0 : Cn 2 →L[ℝ] (Fin k → ℝ)).prod (ContinuousLinearMap.id ℝ (Cn 2))
  have hr : HasFDerivAt R ((fderiv ℝ (A.move c d) (param g,z)).comp L) z :=
    hm.hasFDerivAt.comp z ((hasFDerivAt_const (𝕜 := ℝ) (param g) z).prodMk (hasFDerivAt_id z))
  have h₁ := ((A.hol c _ ((A.chart c).map_source hc)).self_of_nhds.hasFDerivAt).restrictScalars ℝ
  have h₂ := ((A.hol d _ ((A.chart d).map_source hd)).self_of_nhds.hasFDerivAt).restrictScalars ℝ
  have h₃ := hs.hasFDerivAt.restrictScalars ℝ
  have h : R z = A.chart d x := he
  rw [← h] at h₂ h₃
  have hcomp := h₃.comp z (h₂.comp z hr)
  have heq' : A.value c g =ᶠ[𝓝 z] A.change c d ∘ A.value d g ∘ R :=
    (tendsto_const_nhds.prodMk_nhds Filter.tendsto_id).eventually heq
  have hEq := DFunLike.congr_fun (h₁.unique (hcomp.congr_of_eventuallyEq heq')) b
  rw [← h]
  exact hEq

theorem tangent_overlap {c d : C} {x : X} (hc : x ∈ (A.chart c).source) (hd : x ∈ (A.chart d).source)
    (hi : Function.Injective (fderiv ℂ (A.value c g) (A.chart c x)))
    {v : Fin k → ℝ} {w : C → Cn 2 → Cn n} (hw : A.Compatible v w) {b e : Cn 2}
    (hb : fderiv ℂ (A.value c g) (A.chart c x) b = w c (A.chart c x))
    (he : fderiv ℂ (A.value d g) (A.chart d x) e = w d (A.chart d x)) :
    e = fderiv ℝ (A.move c d) (param g, A.chart c x) (-v, b) := by
  let L := fderiv ℝ (A.move c d) (param g, A.chart c x)
  let K := L.comp (ContinuousLinearMap.inr ℝ (Fin k → ℝ) (Cn 2))
  have hK : Function.Injective K := by
    intro a b hab
    apply hi
    rw [A.derivative_overlap hc hd a, A.derivative_overlap hc hd b]
    change L (0,a) = L (0,b) at hab
    unfold L at hab
    rw [hab]
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective.mp (show Function.Injective K.toLinearMap from hK))
    (e + L (v,0))
  change fderiv ℝ (A.move c d) (param g, A.chart c x) (0,a) = e + _ at ha
  have hab : a = b := by
    apply hi
    rw [A.derivative_overlap hc hd, ha, map_add, he, hb, hw.2 c d x hc hd]
  subst a
  rw [show (-v,b) = ((0,b) : (Fin k → ℝ) × Cn 2) - (v,0) by simp, map_sub, ha]
  exact (add_sub_cancel_right _ _).symm

end MovingAtlas

namespace EmbeddingGraph
variable {n k : ℕ} {d : BlowupData HopfSurface (Option (Fin k))} [d.Holomorphic]
  {M : Type} [TopologicalSpace M] [ChartedSpace (Cn n) M] [IsManifold 𝓘(ℂ, Cn n) ⊤ M]
  [CompactSpace M] [T2Space M]

def Tangential (g : EmbeddingGraph d n M) (w : SourceChart k × M → Cn 2 → Cn n) : Prop :=
  ∀ c, ∀ z ∈ (g.window c).target, w c z ∈ range (fderiv ℂ (expression c g) z)

def NormalEvaluation (g : EmbeddingGraph d n M) : Prop :=
  ∃ x ∈ (d.moving g.parameter).regular,
    ∀ v w, g.movingAtlas.Compatible v w → w (base x, g.baseEvaluation x) (chartAt (Cn 2) x x) = 0 →
      g.Tangential w

/-- The parameter derivative enters with a minus sign when lifting the map motion. -/
theorem lift_motion (g : EmbeddingGraph d n M) {v : Fin k → ℝ} {w : SourceChart k × M → Cn 2 → Cn n}
    (hw : g.movingAtlas.Compatible v w) (ht : g.Tangential w) :
    ∃ b : SourceChart k × M → Cn 2 → Cn 2,
      (∀ c, DifferentiableOn ℂ (b c) (g.window c).target) ∧
      (∀ c, ∀ z ∈ (g.window c).target, fderiv ℂ (expression c g) z (b c z) = w c z) ∧
      ∀ c e, ∀ x ∈ (g.window c).source, x ∈ (g.window e).source →
        b e (g.window e x) = fderiv ℝ (move d c.1 e.1) (g.parameter.val, g.window c x) (-v, b c (g.window c x)) := by
  choose b hb heq using fun c => g.lift_tangent c (hw.1 c) (ht c)
  refine ⟨b, hb, heq, fun c e x hc he => ?_⟩
  have h₁ := (g.window c).map_source hc
  have h₂ := (g.window e).map_source he
  exact g.movingAtlas.tangent_overlap (c := c) (d := e) (x := x) hc he (g.expression_immersion c h₁)
    hw (heq c _ h₁) (heq e _ h₂)

end EmbeddingGraph
end OMA.Mo372786

namespace OMA.Mo372786
open OMA.S_mo_372786 Set Filter Topology SourceChart BlowupData
open scoped Manifold ContDiff

variable {n k : ℕ} {d : BlowupData HopfSurface (Option (Fin k))}

/-- The infinitesimal change of the moving surface, expressed entirely on the source. -/
def SourceChart.Field (d : BlowupData HopfSurface (Option (Fin k))) (p : d.parameters)
    (v : Fin k → ℝ) (b : SourceChart k → Cn 2 → Cn 2) : Prop :=
  (∀ c, DifferentiableOn ℂ (b c) (model d p c).target) ∧
    ∀ c e, ∀ x ∈ (model d p c).source, x ∈ (model d p e).source →
      b e (model d p e x) = fderiv ℝ (move d c e) (p.val, model d p c x) (v, b c (model d p c x))

theorem SourceChart.self_move {p : d.parameters} {z : Cn 2} (c : SourceChart k) (hz : z ∈ (model d p c).target)
    (v : Fin k → ℝ) (b : Cn 2) : fderiv ℝ (move d c c) (p.val,z) (v,b) = b := by
  have h : move d c c =ᶠ[𝓝 (p.val,z)] Prod.snd := by
    cases c with
    | base x =>
      filter_upwards [continuousAt_snd.eventually ((chartAt (Cn 2) x).open_target.mem_nhds hz.1)] with r hr
      exact (chartAt (Cn 2) x).right_inv hr
    | patch i a =>
      filter_upwards [continuousAt_snd.eventually ((affineModelChart a).open_target.mem_nhds hz.1)] with r hr
      exact (affineModelChart a).right_inv hr
  rw [h.fderiv_eq, fderiv_snd]
  rfl

def SourceChart.TrivialFields (d : BlowupData HopfSurface (Option (Fin k))) (p : d.parameters) : Prop :=
  ∀ v b, SourceChart.Field d p v b → v = 0 ∧ ∀ c, ∀ z ∈ (model d p c).target, b c z = 0

namespace EmbeddingGraph
variable [d.Holomorphic] {M : Type} [TopologicalSpace M] [ChartedSpace (Cn n) M] [IsManifold 𝓘(ℂ, Cn n) ⊤ M]
  [CompactSpace M] [T2Space M]

theorem tangent_source_field (g : EmbeddingGraph d n M) {v : Fin k → ℝ} {w : SourceChart k × M → Cn 2 → Cn n}
    (hw : g.movingAtlas.Compatible v w) (ht : g.Tangential w) :
    ∃ b, SourceChart.Field d g.parameter (-v) b ∧
      ∀ c, ∀ z ∈ (g.window c).target, fderiv ℂ (expression c g) z (b c.1 z) = w c z := by
  obtain ⟨B, hB, heq, hmove⟩ := g.lift_motion hw ht
  let b (c : SourceChart k) (z : Cn 2) := B (c, g.localMap c z) z
  have hsame (c : SourceChart k × M) (z : Cn 2) (hz : z ∈ (g.window c).target) : b c.1 z = B c z := by
    let e := (c.1, g.localMap c.1 z)
    have h₁ : z ∈ (model d g.parameter c.1).target := hz.1
    have h₂ : z ∈ (g.window e).target := ⟨h₁, mem_chart_source (Cn n) (g.localMap c.1 z)⟩
    have h := hmove c e _ ((g.window c).map_target hz) ((g.window e).map_target h₂)
    change B e (model d g.parameter c.1 ((model d g.parameter c.1).symm z)) =
      fderiv ℝ (move d c.1 c.1) (g.parameter.val, model d g.parameter c.1 ((model d g.parameter c.1).symm z))
        (-v, B c (model d g.parameter c.1 ((model d g.parameter c.1).symm z))) at h
    rw [(model d g.parameter c.1).right_inv h₁, SourceChart.self_move c.1 h₁] at h
    exact h
  refine ⟨b, ⟨?_, ?_⟩, fun c z hz => by rw [hsame c z hz, heq c z hz]⟩
  · intro c z hz
    let e := (c, g.localMap c z)
    have hm : z ∈ (g.window e).target := ⟨hz, mem_chart_source (Cn n) (g.localMap c z)⟩
    have hn := (g.window e).open_target.mem_nhds hm
    exact ((hB e |>.differentiableAt hn).congr_of_eventuallyEq
      ((eventually_mem_set.mpr hn).mono (hsame e))).differentiableWithinAt
  · intro c e x hc he
    let C := (c, g.map x)
    let E := (e, g.map x)
    have hC : x ∈ (g.window C).source := ⟨hc, mem_chart_source _ (g.map x)⟩
    have hE : x ∈ (g.window E).source := ⟨he, mem_chart_source _ (g.map x)⟩
    have h := hmove C E x hC hE
    rw [← hsame C _ ((g.window C).map_source hC), ← hsame E _ ((g.window E).map_source hE)] at h
    exact h

theorem rigid_of_normal (g : EmbeddingGraph d n M) (hn : g.NormalEvaluation)
    (hf : SourceChart.TrivialFields d g.parameter) : g.RigidEvaluation := by
  obtain ⟨x,hx,h⟩ := hn
  refine ⟨x,hx,fun v w hw hz => ?_⟩
  obtain ⟨b, hb, heq⟩ := g.tangent_source_field hw (h v w hw hz)
  obtain ⟨hv, hzero⟩ := hf _ _ hb
  refine ⟨neg_eq_zero.mp hv, fun c z hzc => ?_⟩
  rw [← heq c z hzc, hzero c.1 z hzc.1, map_zero]

end EmbeddingGraph

theorem disproof_of_normal_and_field
    (normal : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Cn n) M]
      [IsManifold 𝓘(ℂ, Cn n) ⊤ M] [CompactSpace M] [T2Space M]
      (d : BlowupData HopfSurface (Option (Fin (2 * n + 1)))) [d.Holomorphic],
      d.center none = hopfProjection fixedHopfPoint → ∀ g : EmbeddingGraph d n M, g.NormalEvaluation)
    (field : ∀ (k : ℕ) (d : BlowupData HopfSurface (Option (Fin k))) [d.Holomorphic],
      d.center none = hopfProjection fixedHopfPoint → ∀ p : d.parameters, SourceChart.TrivialFields d p) :
    ¬ (type_of% @OMA.S_mo_372786.main) := by
  apply disproof_of_hopf_rigidity
  intro n M _ _ _ _ _ d _ ha g
  exact g.rigid_of_normal (normal n M d ha g) (field _ d ha _)

end OMA.Mo372786

namespace OMA.Mo372786
open OMA.S_mo_372786 Set Filter Topology SourceChart BlowupData
open scoped Manifold ContDiff

private theorem exceptional_curve (a : RiemannSphere) :
    ∃ f : ℂ → AffineBlowup, Continuous f ∧ f 0 = affineExceptional a ∧ ∀ t ≠ 0, affineBlowdown (f t) ≠ 0 := by
  induction a using OnePoint.rec with
  | infty =>
    refine ⟨fun t => ⟨((0,t), OnePoint.infty), rfl⟩,
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).subtype_mk _, rfl, ?_⟩
    exact fun t ht h => ht (congrArg Prod.snd h)
  | coe a =>
    refine ⟨fun t => ⟨((t,t*a), (a : RiemannSphere)), rfl⟩,
      ((continuous_id.prodMk (continuous_id.mul continuous_const)).prodMk continuous_const).subtype_mk _, ?_, ?_⟩
    · exact Subtype.ext (Prod.ext (Prod.ext rfl (zero_mul _)) rfl)
    · exact fun t ht h => ht (congrArg Prod.fst h)

theorem BlowupData.dense_ordinary {X I : Type} [TopologicalSpace X] [Finite I] [T2Space X]
    (d : BlowupData X I) : Dense (d.down ⁻¹' d.regular) := by
  intro x
  by_cases hx : d.down x ∈ range d.center
  · obtain ⟨i, hi⟩ := hx
    have hs : x ∈ (d.interiorChart i).source := by
      change d.down x ∈ (d.coord i).source
      rw [← hi]
      exact d.mem_source i
    have ha : d.readPatch i x ∈ affineBlowdown ⁻¹' ({0} : Set (ℂ × ℂ)) := by
      change affineBlowdown (d.readPatch i x) = 0
      rw [d.blowdown_read, ← hi, d.at_center]
    rw [affineBlowdown_fiber_zero] at ha
    obtain ⟨a, ha⟩ := ha
    obtain ⟨f, hf, he, hne⟩ := exceptional_curve a
    have ht := hf.tendsto 0
    rw [he, ha] at ht
    have hm : d.readPatch i x ∈ d.patch i := (d.interiorChart i).map_source hs
    have h := ((d.interiorChart i).symm.continuousAt hm).tendsto.comp ht
    change Tendsto (d.insertPatch i ∘ f) (𝓝 0) (𝓝 (d.insertPatch i (d.readPatch i x))) at h
    rw [d.insert_read hs] at h
    apply mem_closure_of_tendsto (h.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ))))
    filter_upwards [self_mem_nhdsWithin, (ht.eventually ((d.open_patch i).mem_nhds hm)).filter_mono nhdsWithin_le_nhds] with t hne' ht'
    apply (d.regular_iff (i := i) ((d.interiorChart i).map_target ht')).mpr
    change d.coord i (d.down (d.insertPatch i (f t))) ≠ 0
    rw [d.down_insert ht', (d.coord i).right_inv ht']
    exact hne t hne'
  · exact subset_closure hx

theorem SourceChart.Field.zero_of_regular {k : ℕ} {d : BlowupData HopfSurface (Option (Fin k))}
    {p : d.parameters} {b : SourceChart k → Cn 2 → Cn 2} (h : SourceChart.Field d p 0 b)
    (hb : ∀ x ∈ (d.moving p).regular, b (base x) (chartAt (Cn 2) x x) = 0) :
    ∀ c, ∀ z ∈ (model d p c).target, b c z = 0 := by
  intro c z hz
  let e := model d p c
  let x := e.symm z
  have hx : x ∈ e.source := e.map_target hz
  have hd := (d.moving p).dense_ordinary.open_subset_closure_inter e.open_source hx
  have hc := ((h.1 c).continuousOn.comp e.continuousOn (fun _ hy => e.map_source hy)).continuousAt
    (e.open_source.mem_nhds hx)
  have heq : (b c ∘ e) x = 0 := by
    by_contra hn
    have hn' := hc.eventually (isOpen_compl_singleton.mem_nhds hn)
    apply (mem_closure_iff_frequently.mp hd) (hn'.mono fun y hy hm => ?_)
    have hr : (d.moving p).down y ∈ (d.moving p).regular := hm.2
    have H := h.2 (base ((d.moving p).down y)) c y ⟨hr, mem_chart_source (Cn 2) ((d.moving p).down y)⟩ hm.1
    apply hy
    change b c (model d p c y) = 0
    have hzero : b (base ((d.moving p).down y)) (model d p (base ((d.moving p).down y)) y) = 0 := hb _ hr
    rw [H, hzero, Prod.mk_zero_zero, map_zero]
  exact (congrArg (b c) (e.right_inv hz)).symm.trans heq

end OMA.Mo372786

namespace OMA.Mo372786.SourceChart
open OMA.S_mo_372786 Set Filter Topology BlowupData
open scoped Manifold ContDiff

variable {k : ℕ} {d : BlowupData HopfSurface (Option (Fin k))}
  {p : d.parameters} {v : Fin k → ℝ} {b : SourceChart k → Cn 2 → Cn 2}

noncomputable def localDown (a : AffineBlowup) := affineBlowdown ∘ (affineModelChart a).symm

private theorem localDown_smooth (a : AffineBlowup) {z : Cn 2} (hz : z ∈ (affineModelChart a).target) :
    ContDiffAt ℂ (⊤ : ℕ∞ω) (localDown a) z :=
  contMDiffAt_iff_contDiffAt.mp ((contMDiff_affineBlowdown _).comp z ((affineModelChart_symm_smooth a).contMDiffAt ((affineModelChart a).open_target.mem_nhds hz)))

noncomputable def projected (b : SourceChart k → Cn 2 → Cn 2) (i : Option (Fin k)) (a : AffineBlowup) : ℂ × ℂ :=
  fderiv ℂ (localDown a) (affineModelChart a a) (b (patch i a) (affineModelChart a a))

private theorem static_move {F : Cn 2 → Cn 2} {z : Cn 2} (hf : DifferentiableAt ℂ F z)
    (t v : Fin k → ℝ) (w : Cn 2) :
    fderiv ℝ (fun r : (Fin k → ℝ) × Cn 2 => F r.2) (t,z) (v,w) = fderiv ℂ F z w := by
  have h := (hf.hasFDerivAt.restrictScalars ℝ).comp (f := Prod.snd) (t,z) (hasFDerivAt_snd (𝕜 := ℝ))
  exact DFunLike.congr_fun h.fderiv (v,w)

theorem Field.projected_eq (h : Field d p v b) {i : Option (Fin k)} {a y : AffineBlowup}
    (hy : y ∈ (d.moving p).patch i) (ha : y ∈ (affineModelChart a).source) :
    projected b i y = fderiv ℂ (localDown a) (affineModelChart a y) (b (patch i a) (affineModelChart a y)) := by
  let A := affineModelChart a
  let Y := affineModelChart y
  let z := A y
  have hz := A.map_source ha
  have he : y ∈ Y.source := mem_chart_source _ _
  have hzy : A.symm z = y := A.left_inv ha
  have hT : DifferentiableAt ℂ (Y ∘ A.symm) z := by
    have hF := (affineModelChart_smooth y).contMDiffAt (Y.open_source.mem_nhds
      (show A.symm z ∈ Y.source by rw [hzy]; exact he))
    exact (contMDiffAt_iff_contDiffAt.mp (hF.comp z ((affineModelChart_symm_smooth a).contMDiffAt ((affineModelChart a).open_target.mem_nhds hz)))).differentiableAt (by decide)
  have hm : (Y ∘ A.symm) z = Y y := congrArg Y hzy
  have hd : DifferentiableAt ℂ (localDown y) ((Y ∘ A.symm) z) := by
    rw [hm]
    exact (localDown_smooth y (Y.map_source he)).differentiableAt (by decide)
  have heq : localDown a =ᶠ[𝓝 z] localDown y ∘ (Y ∘ A.symm) := by
    have hs : A.symm z ∈ Y.source := hzy.symm ▸ he
    filter_upwards [(A.symm.continuousAt hz).eventually (Y.open_source.mem_nhds hs)] with w hw
    exact congrArg affineBlowdown (Y.left_inv hw).symm
  have hcomp := (hd.hasFDerivAt.comp z hT.hasFDerivAt).congr_of_eventuallyEq heq
  rw [hm] at hcomp
  let D := d.moving p
  have hread := D.read_insert (i := i) (p := y) hy
  have hmov := h.2 (patch i a) (patch i y) (D.insertPatch i y)
    ⟨(D.interiorChart i).map_target hy, by change D.readPatch i (D.insertPatch i y) ∈ A.source; rwa [hread]⟩
    ⟨(D.interiorChart i).map_target hy, by change D.readPatch i (D.insertPatch i y) ∈ Y.source; rwa [hread]⟩
  change b (patch i y) (Y (D.readPatch i (D.insertPatch i y))) =
    fderiv ℝ (fun r : (Fin k → ℝ) × Cn 2 => (Y ∘ A.symm) r.2) (p.val,A (D.readPatch i (D.insertPatch i y)))
      (v, b (patch i a) (A (D.readPatch i (D.insertPatch i y)))) at hmov
  rw [hread, static_move hT] at hmov
  change fderiv ℂ (localDown y) (Y y) (b (patch i y) (Y y)) = fderiv ℂ (localDown a) z _
  rw [hmov, hcomp.fderiv]
  rfl

theorem Field.projected_hol (h : Field d p v b) (i : Option (Fin k)) {a : AffineBlowup}
    (ha : a ∈ (d.moving p).patch i) :
    MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) (projected b i) a := by
  let A := affineModelChart a
  have he : a ∈ A.source := mem_chart_source _ _
  have hz := A.map_source he
  have ht : A a ∈ (model d p (patch i a)).target := ⟨hz, by change A.symm (A a) ∈ (d.moving p).patch i; rwa [A.left_inv he]⟩
  have hb := (h.1 _).differentiableAt ((model d p (patch i a)).open_target.mem_nhds ht)
  have hj := (localDown_smooth a hz).fderiv_right (m := 1) (by decide)
  have hd := (hj.differentiableAt (by decide)).clm_apply hb
  apply ((mdifferentiableAt_iff_differentiableAt.mpr hd).comp a
    (((affineModelChart_smooth a).contMDiffAt (A.open_source.mem_nhds he)).mdifferentiableAt (by decide))).congr_of_eventuallyEq
  filter_upwards [A.open_source.mem_nhds he, ((d.moving p).open_patch i).mem_nhds ha] with y hy hpatch
  exact h.projected_eq hpatch hy

private theorem localDown_line (t : RiemannSphere) (w : Cn 2) :
    affineBlowupIncidence (fderiv ℂ (localDown (affineExceptional t))
      (affineModelChart (affineExceptional t) (affineExceptional t)) w, t) := by
  induction t using OnePoint.rec with
  | infty =>
    let z := hopfCoordinates.symm (0,0)
    have hx := hasFDerivAt_fst (𝕜 := ℂ) (p := hopfCoordinates z)
    have hy := hasFDerivAt_snd (𝕜 := ℂ) (p := hopfCoordinates z)
    have hd := ((hx.mul hy).prodMk hx).comp z hopfCoordinates.hasFDerivAt
    let F : ℂ × ℂ → ℂ × ℂ := fun q => (q.1*q.2, q.1)
    change (fderiv ℂ (F ∘ hopfCoordinates) z w).1 = 0
    have hF : fderiv ℂ (F ∘ hopfCoordinates) z = _ := hd.fderiv
    rw [hF]
    change (hopfCoordinates z).1 * (hopfCoordinates w).2 + (hopfCoordinates z).2 * (hopfCoordinates w).1 = 0
    simp [z]
  | coe t =>
    let z := hopfCoordinates.symm (0,t)
    have hx := hasFDerivAt_fst (𝕜 := ℂ) (p := hopfCoordinates z)
    have hy := hasFDerivAt_snd (𝕜 := ℂ) (p := hopfCoordinates z)
    have hd := (hx.prodMk (hx.mul hy)).comp z hopfCoordinates.hasFDerivAt
    let F : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, q.1*q.2)
    change (fderiv ℂ (F ∘ hopfCoordinates) z w).2 = (fderiv ℂ (F ∘ hopfCoordinates) z w).1 * t
    have hF : fderiv ℂ (F ∘ hopfCoordinates) z = _ := hd.fderiv
    rw [hF]
    change (hopfCoordinates z).1 * (hopfCoordinates w).2 + (hopfCoordinates z).2 * (hopfCoordinates w).1 = (hopfCoordinates w).1 * t
    simp [z, mul_comm]

theorem Field.descended (h : Field d p v b) (i : Option (Fin k)) :
    DifferentiableAt ℂ (projected b i ∘ affineBlowupLift) 0 ∧ (projected b i ∘ affineBlowupLift) 0 = 0 := by
  have hf (z : RiemannSphere) : ∀ᶠ y in 𝓝 (affineExceptional z),
      MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) (projected b i) y := by
    have hm : affineExceptional z ∈ (d.moving p).patch i := by
      change (0 : ℂ × ℂ) ∈ ((d.moving p).coord i).target
      rw [← (d.moving p).at_center i]
      exact ((d.moving p).coord i).map_source ((d.moving p).mem_source i)
    filter_upwards [((d.moving p).open_patch i).mem_nhds hm] with y hy
    exact h.projected_hol i hy
  refine ⟨(affine_descent_near_zero hf).2.self_of_nhds, affine_descent_at_moving_center hf ?_⟩
  intro t
  rw [sub_zero]
  exact localDown_line t _

end OMA.Mo372786.SourceChart

namespace OMA.Mo372786.SourceChart
open OMA.S_mo_372786 Set Filter Topology BlowupData
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {k : ℕ} {d : BlowupData HopfSurface (Option (Fin k))}
  {p : d.parameters} {v : Fin k → ℝ} {b : SourceChart k → Cn 2 → Cn 2}
  {x : HopfSurface} {f : HopfSurface → Cn 2}

noncomputable def push (A : OpenPartialHomeomorph HopfSurface E) (f : HopfSurface → Cn 2)
    (x : HopfSurface) (u : E) : Cn 2 := fderiv ℂ (f ∘ A.symm) (A x) u

private theorem std_forward (y : HopfSurface) (hy : x ∈ (chartAt (Cn 2) y).source) :
    ContMDiffAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ (chartAt (Cn 2) y) x :=
  contMDiffOn_chart.contMDiffAt ((chartAt (Cn 2) y).open_source.mem_nhds hy)

private theorem std_backward (y : HopfSurface) (hy : x ∈ (chartAt (Cn 2) y).source) :
    ContMDiffAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ (chartAt (Cn 2) y).symm (chartAt (Cn 2) y x) :=
  contMDiffOn_chart_symm.contMDiffAt ((chartAt (Cn 2) y).open_target.mem_nhds ((chartAt (Cn 2) y).map_source hy))

private theorem std_change {A : OpenPartialHomeomorph HopfSurface E} (ha : x ∈ A.source)
    (hA : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Cn 2) ⊤ A.symm (A x)) :
    DifferentiableAt ℂ (chartAt (Cn 2) x ∘ A.symm) (A x) := by
  have hs : A.symm (A x) ∈ (chartAt (Cn 2) x).source := by rw [A.left_inv ha]; exact mem_chart_source _ _
  exact (contMDiffAt_iff_contDiffAt.mp ((std_forward x hs).comp _ hA)).differentiableAt (by decide)

private theorem push_change {A : OpenPartialHomeomorph HopfSurface E} (ha : x ∈ A.source)
    (hA : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Cn 2) ⊤ A.symm (A x))
    (hf : ContMDiffAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ f x) (u : E) :
    push (chartAt (Cn 2) x) f x (push A (chartAt (Cn 2) x) x u) = push A f x u := by
  let X := chartAt (Cn 2) x
  have hs : x ∈ X.source := mem_chart_source _ _
  have hd : DifferentiableAt ℂ (f ∘ X.symm) ((X ∘ A.symm) (A x)) := by
    have hf' : ContMDiffAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ f (X.symm (X x)) := by rwa [X.left_inv hs]
    rw [Function.comp_apply, A.left_inv ha]
    exact (contMDiffAt_iff_contDiffAt.mp (hf'.comp _ (std_backward x hs))).differentiableAt (by decide)
  have hcomp := hd.hasFDerivAt.comp _ (std_change ha hA).hasFDerivAt
  have heq : f ∘ A.symm =ᶠ[𝓝 (A x)] (f ∘ X.symm) ∘ (X ∘ A.symm) := by
    have ht : A.symm (A x) ∈ X.source := by rwa [A.left_inv ha]
    filter_upwards [hA.continuousAt.eventually (X.open_source.mem_nhds ht)] with z hz
    exact congrArg f (X.left_inv hz).symm
  have h := (hcomp.congr_of_eventuallyEq heq).fderiv
  rw [Function.comp_apply, A.left_inv ha] at h
  exact (DFunLike.congr_fun h u).symm

noncomputable def action (d : BlowupData HopfSurface (Option (Fin k))) (p : d.parameters)
    (v : Fin k → ℝ) (b : SourceChart k → Cn 2 → Cn 2) (f : HopfSurface → Cn 2) (x : HopfSurface) : Cn 2 := by
  classical
  exact if hx : x ∈ range (d.moving p).center then push (d.coord hx.choose) f x (offset v hx.choose)
    else push (chartAt (Cn 2) x) f x (b (base x) (chartAt (Cn 2) x x))

theorem action_center (i : Option (Fin k)) :
    action d p v b f ((d.moving p).center i) = push (d.coord i) f ((d.moving p).center i) (offset v i) := by
  have hc : (d.moving p).center i ∈ range (d.moving p).center := ⟨i,rfl⟩
  rw [action, dif_pos hc, (d.moving p).center_injective hc.choose_spec]

theorem action_regular (hr : x ∈ (d.moving p).regular) :
    action d p v b f x = push (chartAt (Cn 2) x) f x (b (base x) (chartAt (Cn 2) x x)) := by
  rw [action, dif_neg (show x ∉ range (d.moving p).center from hr)]

theorem Field.action_base (h : Field d p v b) (hr : x ∈ (d.moving p).regular)
    {y : HopfSurface} (hy : x ∈ (chartAt (Cn 2) y).source)
    (hf : ContMDiffAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ f x) :
    action d p v b f x = push (chartAt (Cn 2) y) f x (b (base y) (chartAt (Cn 2) y x)) := by
  let Y := chartAt (Cn 2) y
  let X := chartAt (Cn 2) x
  have hm := h.2 (base y) (base x) ((d.moving p).ordinary x) ⟨hr,hy⟩ ⟨hr,mem_chart_source (Cn 2) x⟩
  change b (base x) (X x) = fderiv ℝ (fun r : (Fin k → ℝ) × Cn 2 => (X ∘ Y.symm) r.2)
    (p.val,Y x) (v,b (base y) (Y x)) at hm
  rw [static_move (std_change hy (std_backward y hy))] at hm
  rw [action_regular hr, hm]
  exact push_change hy (std_backward y hy) hf _

noncomputable def offsetLinear (i : Option (Fin k)) : (Fin k → ℝ) →L[ℝ] ℂ × ℂ :=
  i.elim 0 fun j => (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)).prod 0

theorem offsetLinear_apply (i : Option (Fin k)) (v : Fin k → ℝ) : offsetLinear i v = offset v i := by
  cases i <;> rfl

variable [d.Holomorphic]

theorem Field.to_base (h : Field d p v b) (hr : x ∈ (d.moving p).regular)
    {i : Option (Fin k)} (hi : x ∈ (d.coord i).source) :
    b (base x) (chartAt (Cn 2) x x) = push (d.coord i) (chartAt (Cn 2) x) x
      ((projected b i ∘ affineBlowupLift) ((d.moving p).coord i x) + offset v i) := by
  let D := d.moving p
  let A := d.coord i
  let X := chartAt (Cn 2) x
  let a := D.readPatch i (D.ordinary x)
  let z := affineModelChart a a
  let R := fun r : (Fin k → ℝ) × Cn 2 => localDown a r.2 + offset r.1 i
  have ha : a ∈ (affineModelChart a).source := mem_chart_source _ _
  have hax : a = affineBlowupLift (D.coord i x) := read_base hi hr
  have he : R (p.val,z) = A x := by
    change affineBlowdown ((affineModelChart a).symm (affineModelChart a a)) + offset p.val i = A x
    rw [(affineModelChart a).left_inv ha, hax, affineBlowdown_lift]
    exact sub_add_cancel _ _
  have hm := h.2 (patch i a) (base x) (D.ordinary x) ⟨hi,ha⟩ ⟨hr,mem_chart_source (Cn 2) x⟩
  change b (base x) (X x) = fderiv ℝ ((X ∘ A.symm) ∘ R) (p.val,z) (v,b (patch i a) z) at hm
  have hs := (localDown_smooth a ((affineModelChart a).map_source ha)).differentiableAt (by decide)
  have hd := (hs.hasFDerivAt.restrictScalars ℝ).comp (f := Prod.snd) (p.val,z) (hasFDerivAt_snd (𝕜 := ℝ))
  have hoff : HasFDerivAt (fun r : (Fin k → ℝ) × Cn 2 => offset r.1 i)
      ((offsetLinear i).comp (ContinuousLinearMap.fst ℝ _ _)) (p.val,z) := by
    simp_rw [← offsetLinear_apply]
    exact (offsetLinear i).hasFDerivAt.comp _ hasFDerivAt_fst
  have hR : HasFDerivAt R _ (p.val,z) := hd.add hoff
  have hA := (Holomorphic.backward (d := d) i).contMDiffAt (A.open_target.mem_nhds (A.map_source hi))
  have hT : DifferentiableAt ℂ (X ∘ A.symm) (R (p.val,z)) := he.symm ▸ std_change hi hA
  have hh := ((hT.hasFDerivAt.restrictScalars ℝ).comp _ hR).fderiv
  rw [he] at hh
  rw [hm, hh, Function.comp_apply, ← hax, ← offsetLinear_apply]
  rfl

theorem Field.action_patch (h : Field d p v b) {i : Option (Fin k)} (hi : x ∈ (d.coord i).source)
    (hf : ContMDiffAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ f x) :
    action d p v b f x = push (d.coord i) f x
      ((projected b i ∘ affineBlowupLift) ((d.moving p).coord i x) + offset v i) := by
  by_cases hr : x ∈ (d.moving p).regular
  · rw [action_regular hr, h.to_base hr hi]
    exact push_change hi ((Holomorphic.backward (d := d) i).contMDiffAt
      ((d.coord i).open_target.mem_nhds ((d.coord i).map_source hi))) hf _
  · have he : (d.moving p).coord i x = 0 := not_not.mp (mt ((d.moving p).regular_iff (i := i) hi).mpr hr)
    have hx := ((d.moving p).coord i).injOn ((d.moving p).mem_source i) hi (((d.moving p).at_center i).trans he.symm)
    rw [he, (h.descended i).2, zero_add, ← hx, action_center]

private theorem hol_push [FiniteDimensional ℂ E] {A : OpenPartialHomeomorph HopfSurface E} (ha : x ∈ A.source)
    (hA : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Cn 2) ⊤ A.symm (A x))
    (hA' : ContMDiffAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, E) ⊤ A x)
    (hf : ContMDiffAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ f x) {u : HopfSurface → E}
    (hu : MDifferentiableAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, E) u x) :
    MDifferentiableAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) (fun y => push A f y (u y)) x := by
  have hf' : ContMDiffAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ f (A.symm (A x)) := by rwa [A.left_inv ha]
  have hj := (contMDiffAt_iff_contDiffAt.mp (hf'.comp _ hA)).fderiv_right (m := 1) (by decide)
  have hd := (mdifferentiableAt_iff_differentiableAt.mpr (hj.differentiableAt (by decide))).comp x
    (hA'.mdifferentiableAt (by decide))
  exact hd.clm_apply hu

theorem Field.action_hol (h : Field d p v b)
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ f y) :
    MDifferentiableAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) (action d p v b f) x := by
  by_cases hr : x ∈ (d.moving p).regular
  · let A := chartAt (Cn 2) x
    have hx : x ∈ A.source := mem_chart_source _ _
    have ht : A x ∈ (model d p (base x)).target := ⟨A.map_source hx, by
      change A.symm (A x) ∈ (d.moving p).regular
      rwa [A.left_inv hx]⟩
    have hb := (h.1 _).differentiableAt ((model d p (base x)).open_target.mem_nhds ht)
    have hu := (mdifferentiableAt_iff_differentiableAt.mpr hb).comp x ((std_forward x hx).mdifferentiableAt (by decide))
    apply (hol_push hx (std_backward x hx) (std_forward x hx) hf.self_of_nhds hu).congr_of_eventuallyEq
    filter_upwards [hf, A.open_source.mem_nhds hx, (d.moving p).open_regular.mem_nhds hr] with y hy ha hr'
    exact h.action_base hr' ha hy
  · obtain ⟨i,rfl⟩ := (show x ∈ range (d.moving p).center from not_not.mp hr)
    let D := d.moving p
    let a := D.center i
    have ha : a ∈ (d.coord i).source := D.mem_source i
    have hA := (Holomorphic.backward (d := d) i).contMDiffAt ((d.coord i).open_target.mem_nhds ((d.coord i).map_source ha))
    have hA' := (Holomorphic.forward (d := d) i).contMDiffAt ((d.coord i).open_source.mem_nhds ha)
    have hu : DifferentiableAt ℂ (fun z => (projected b i ∘ affineBlowupLift) z + offset v i) (D.coord i a) := by
      rw [show D.coord i a = 0 from D.at_center i]
      exact (h.descended i).1.add_const _
    have hc := (Holomorphic.forward (d := D) i).contMDiffAt ((D.coord i).open_source.mem_nhds (D.mem_source i))
    have hd := (mdifferentiableAt_iff_differentiableAt.mpr hu).comp a (hc.mdifferentiableAt (by decide))
    apply (hol_push ha hA hA' hf.self_of_nhds hd).congr_of_eventuallyEq
    filter_upwards [hf, (d.coord i).open_source.mem_nhds ha] with y hy hi
    exact h.action_patch hi hy

end OMA.Mo372786.SourceChart

namespace OMA.Mo372786.SourceChart
open OMA.S_mo_372786 Set Filter Topology BlowupData
open scoped Manifold ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {k : ℕ} {d : BlowupData HopfSurface (Option (Fin k))} [d.Holomorphic]
  {p : d.parameters} {v : Fin k → ℝ} {b : SourceChart k → Cn 2 → Cn 2}
  {x : HopfSurface} {f : HopfSurface → Cn 2}

private theorem push_chain {A : OpenPartialHomeomorph HopfSurface E} (ha : x ∈ A.source)
    (hA : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Cn 2) ⊤ A.symm (A x))
    (hf : ContMDiffAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ f x) {g : Cn 2 → F} (hg : DifferentiableAt ℂ g (f x))
    {r : HopfSurface → F} (he : r =ᶠ[𝓝 x] g ∘ f) (u : E) :
    fderiv ℂ (r ∘ A.symm) (A x) u = fderiv ℂ g (f x) (push A f x u) := by
  have ht := hA.continuousAt.tendsto
  rw [A.left_inv ha] at ht
  have heq : r ∘ A.symm =ᶠ[𝓝 (A x)] g ∘ (f ∘ A.symm) := he.comp_tendsto ht
  have hf' : ContMDiffAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ f (A.symm (A x)) := by rwa [A.left_inv ha]
  have hd := (contMDiffAt_iff_contDiffAt.mp (hf'.comp _ hA)).differentiableAt (by decide)
  have hg' : DifferentiableAt ℂ g ((f ∘ A.symm) (A x)) := by rwa [Function.comp_apply, A.left_inv ha]
  rw [heq.fderiv_eq, fderiv_comp _ hg' hd, Function.comp_apply, A.left_inv ha]
  rfl

theorem action_linear (d : BlowupData HopfSurface (Option (Fin k))) [d.Holomorphic] (p : d.parameters)
    (v : Fin k → ℝ) (b : SourceChart k → Cn 2 → Cn 2)
    (hf : ContMDiffAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ f x) {L : Cn 2 →L[ℂ] Cn 2}
    {r : HopfSurface → Cn 2} (he : r =ᶠ[𝓝 x] L ∘ f) :
    action d p v b r x = L (action d p v b f x) := by
  have H {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {A : OpenPartialHomeomorph HopfSurface E} (ha : x ∈ A.source)
      (hA : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Cn 2) ⊤ A.symm (A x)) (u : E) :
      push A r x u = L (push A f x u) := by
    have hh := push_chain ha hA hf L.differentiableAt he u
    rw [L.fderiv] at hh
    exact hh
  by_cases hr : x ∈ (d.moving p).regular
  · rw [action_regular hr, action_regular hr]
    have hs := mem_chart_source (Cn 2) x
    exact H hs (contMDiffOn_chart_symm.contMDiffAt ((chartAt (Cn 2) x).open_target.mem_nhds
      ((chartAt (Cn 2) x).map_source hs))) _
  · obtain ⟨i,rfl⟩ := (show x ∈ range (d.moving p).center from not_not.mp hr)
    rw [action_center, action_center]
    have hs : (d.moving p).center i ∈ (d.coord i).source := (d.moving p).mem_source i
    exact H hs ((Holomorphic.backward (d := d) i).contMDiffAt
      ((d.coord i).open_target.mem_nhds ((d.coord i).map_source hs))) _

noncomputable def branch (a : HopfCover) : HopfSurface → Cn 2 :=
  Subtype.val ∘ (isLocalDiffeomorph_hopfProjection a).localInverse

theorem branch_hol (a : HopfCover) : ∀ᶠ y in 𝓝 (hopfProjection a),
    ContMDiffAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) ⊤ (branch a) y := by
  let S := isLocalDiffeomorph_hopfProjection a
  filter_upwards [S.localInverse.open_source.mem_nhds S.localInverse_mem_source] with y hy
  exact (contMDiff_subtype_val (U := hopfOpen) _).comp y
    (S.localInverse_contMDiffOn.contMDiffAt (S.localInverse.open_source.mem_nhds hy))

private theorem branch_compare {a c : HopfCover} (hb : a ∈ (isLocalDiffeomorph_hopfProjection c).localInverse.target)
    (γ : HopfDeck) : branch (γ • a) =ᶠ[𝓝 (hopfProjection a)] hopfLinear γ ∘ branch c := by
  let S := isLocalDiffeomorph_hopfProjection c
  let T := isLocalDiffeomorph_hopfProjection (γ • a)
  have hs : hopfProjection a ∈ S.localInverse.source := by
    have h := S.localInverse.map_target hb
    have he := S.localInverse_right_inv h
    rw [S.localInverse.right_inv hb] at he
    rwa [← he] at h
  have ht := (continuous_const_smul γ).continuousAt.comp
    (S.localInverse_contMDiffOn.contMDiffAt (S.localInverse.open_source.mem_nhds hs)).continuousAt
  have hm : γ • S.localInverse (hopfProjection a) ∈ T.localInverse.target := by
    rw [S.localInverse_left_inv hb]
    exact T.localInverse_mem_target
  filter_upwards [S.localInverse.open_source.mem_nhds hs,
    ht.eventually (T.localInverse.open_target.mem_nhds hm)] with y hy hty
  have he : T.localInverse y = γ • S.localInverse y := by
    have h := T.localInverse_left_inv (x' := γ • S.localInverse y) hty
    rwa [hopfProjection_smul, S.localInverse_right_inv hy] at h
  exact congrArg Subtype.val he

noncomputable def lifted (d : BlowupData HopfSurface (Option (Fin k))) (p : d.parameters)
    (v : Fin k → ℝ) (b : SourceChart k → Cn 2 → Cn 2) (a : HopfCover) : Cn 2 :=
  action d p v b (branch a) (hopfProjection a)

theorem Field.lifted_hol (h : Field d p v b) :
    MDifferentiable 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) (lifted d p v b) := by
  intro a
  let S := isLocalDiffeomorph_hopfProjection a
  apply ((h.action_hol (branch_hol a)).comp a (S.mdifferentiableAt (by decide))).congr_of_eventuallyEq
  filter_upwards [S.localInverse.open_target.mem_nhds S.localInverse_mem_target,
    isCoveringMap_hopfProjection.continuous.continuousAt.eventually (branch_hol a)] with y hy hh
  have he := action_linear d p v b hh (branch_compare (a := y) (c := a) hy 1)
  rw [one_smul] at he
  refine he.trans ?_
  apply WithLp.ofLp_injective
  funext j
  change hopfLinear 1 _ j = _
  rw [hopfLinear_apply, show (1 : HopfDeck).toAdd = 0 from rfl, zpow_zero, one_mul]
  rfl

theorem lifted_eq (γ : HopfDeck) (a : HopfCover) :
    lifted d p v b (γ • a) = hopfLinear γ (lifted d p v b a) := by
  unfold lifted
  rw [hopfProjection_smul]
  exact action_linear d p v b (branch_hol a).self_of_nhds
    (branch_compare (c := a) (isLocalDiffeomorph_hopfProjection a).localInverse_mem_target γ)

private theorem push_branch_zero {A : OpenPartialHomeomorph HopfSurface E} (ha : x ∈ A.source)
    (hA : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Cn 2) ⊤ A.symm (A x))
    (hA' : ContMDiffAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, E) ⊤ A x)
    {a : HopfCover} (he : hopfProjection a = x) {u : E} (hz : push A (branch a) x u = 0) : u = 0 := by
  subst x
  classical
  let S := isLocalDiffeomorph_hopfProjection a
  let g (z : Cn 2) := if hz : z ≠ 0 then A (hopfProjection ⟨z,hz⟩) else 0
  have hge (y : HopfCover) : g y.val = A (hopfProjection y) := dif_pos y.property
  have hg : DifferentiableAt ℂ g (branch a (hopfProjection a)) := by
    change DifferentiableAt ℂ g (S.localInverse (hopfProjection a)).val
    rw [S.localInverse_left_inv S.localInverse_mem_target, ← mdifferentiableAt_iff_differentiableAt]
    apply (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val
      (U := hopfOpen) g a).mpr
    change MDifferentiableAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, E) (fun y : HopfCover => g y.val) a
    rw [funext hge]
    exact (hA'.comp _ S.contMDiffAt).mdifferentiableAt (by decide)
  have heq : (A : HopfSurface → E) =ᶠ[𝓝 (hopfProjection a)] g ∘ branch a := by
    filter_upwards [S.localInverse.open_source.mem_nhds S.localInverse_mem_source] with y hy
    exact ((hge (S.localInverse y)).trans (congrArg A (S.localInverse_right_inv hy))).symm
  have H := push_chain ha hA (branch_hol a).self_of_nhds hg heq u
  have hright : (A ∘ A.symm) =ᶠ[𝓝 (A (hopfProjection a))] id := by
    filter_upwards [A.open_target.mem_nhds (A.map_source ha)] with y hy
    exact A.right_inv hy
  rw [hz, map_zero, hright.fderiv_eq, fderiv_id] at H
  exact H

theorem trivialFields (ha : d.center none = hopfProjection fixedHopfPoint) (p : d.parameters) : TrivialFields d p := by
  intro v b h
  have hzero : lifted d p v b fixedHopfPoint = 0 := by
    unfold lifted
    rw [← ha, ← d.moving_anchor p, action_center]
    exact map_zero _
  have hz := hopf_field_zero_of_anchor h.lifted_hol lifted_eq hzero
  have hv : v = 0 := by
    funext j
    let i := some j
    let x := (d.moving p).center i
    obtain ⟨a, he⟩ := Quotient.mk_surjective x
    have he' : hopfProjection a = x := he
    have hh := hz a
    unfold lifted at hh
    rw [he', action_center] at hh
    have hm : x ∈ (d.coord i).source := (d.moving p).mem_source i
    have hA := (Holomorphic.backward (d := d) i).contMDiffAt ((d.coord i).open_target.mem_nhds ((d.coord i).map_source hm))
    have hA' := (Holomorphic.forward (d := d) i).contMDiffAt ((d.coord i).open_source.mem_nhds hm)
    have hvel := push_branch_zero hm hA hA' he' hh
    exact Complex.ofReal_injective ((congrArg Prod.fst hvel).trans Complex.ofReal_zero.symm)
  subst v
  refine ⟨rfl, h.zero_of_regular ?_⟩
  intro x hr
  obtain ⟨a, he⟩ := Quotient.mk_surjective x
  have he' : hopfProjection a = x := he
  have hh := hz a
  unfold lifted at hh
  rw [he', action_regular hr] at hh
  have hm := mem_chart_source (Cn 2) x
  exact push_branch_zero hm
    (contMDiffOn_chart_symm.contMDiffAt ((chartAt (Cn 2) x).open_target.mem_nhds ((chartAt (Cn 2) x).map_source hm)))
    (contMDiffOn_chart.contMDiffAt ((chartAt (Cn 2) x).open_source.mem_nhds hm)) he' hh

end OMA.Mo372786.SourceChart

namespace OMA.Mo372786
open OMA.S_mo_372786
open scoped Manifold ContDiff

theorem disproof_of_normal
    (normal : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Cn n) M]
      [IsManifold 𝓘(ℂ, Cn n) ⊤ M] [CompactSpace M] [T2Space M]
      (d : BlowupData HopfSurface (Option (Fin (2 * n + 1)))) [d.Holomorphic],
      d.center none = hopfProjection fixedHopfPoint → ∀ g : EmbeddingGraph d n M, g.NormalEvaluation) :
    ¬ (type_of% @OMA.S_mo_372786.main) :=
  disproof_of_normal_and_field normal (fun _ _ _ ha => SourceChart.trivialFields ha)

end OMA.Mo372786

namespace OMA.Mo372786.Cylinder
open Metric Set Topology Filter MeasureTheory

/-- Elimination with analytic coefficients. The equations are indexed by an arbitrary set,
but only a finite number of unknowns occur. -/
theorem analytic_dependence {X : Type} {K : Set ℂ} (hc : IsCompact K) (hk : IsPreconnected K)
    (I : Finset ℕ) {S : Set ℂ} (hs : S.Infinite) (hsub : S ⊆ K)
    (F : ℕ → X → ℂ → ℂ) (hf : ∀ i, ∀ x, AnalyticOnNhd ℂ (F i x) K)
    (hdep : ∀ z ∈ S, ∃ a : ℕ → ℂ, (∃ i ∈ I, a i ≠ 0) ∧ ∀ x, ∑ i ∈ I, a i * F i x z = 0) :
    ∃ a : ℕ → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (a i) K) ∧ (∃ z ∈ S, ∃ i ∈ I, a i z ≠ 0) ∧
      ∀ z ∈ K, ∀ x, ∑ i ∈ I, a i z * F i x z = 0 := by
  classical
  induction I using Finset.induction_on generalizing S F with
  | empty =>
    obtain ⟨z,hz⟩ := hs.nonempty
    obtain ⟨_, ⟨i,hi,_⟩, _⟩ := hdep z hz
    exact absurd hi (Finset.notMem_empty _)
  | @insert j I hj ih =>
    by_cases hall : ∀ x, EqOn (F j x) 0 K
    · obtain ⟨z,hz⟩ := hs.nonempty
      refine ⟨fun i _ => if i = j then 1 else 0, fun _ _ _ => analyticAt_const,
        ⟨z,hz,j,Finset.mem_insert_self _ _,by simp⟩, fun t ht x => ?_⟩
      simp only [Finset.sum_insert hj, ↓reduceIte, one_mul, show F j x t = 0 from hall x ht, zero_add]
      exact Finset.sum_eq_zero fun i hi => by rw [if_neg (show i ≠ j by rintro rfl; exact hj hi), zero_mul]
    push Not at hall
    obtain ⟨y, hy⟩ := hall
    have hne := ((hf j y).eqOn_zero_or_eventually_ne_zero_of_preconnected hk).resolve_left hy
    let T := S \ (K \ {z | F j y z ≠ 0})
    have ht : T.Infinite := hs.sdiff (hc.finite_sdiff_of_mem_codiscreteWithin hne)
    have hpiv (z : ℂ) (hz : z ∈ T) : F j y z ≠ 0 := by
      intro he
      exact hz.2 ⟨hsub hz.1, fun h => h he⟩
    let G (i : ℕ) (x : X) (z : ℂ) := F j y z * F i x z - F i y z * F j x z
    have hg (i : ℕ) (x : X) : AnalyticOnNhd ℂ (G i x) K := fun z hz =>
      ((hf j y z hz).mul (hf i x z hz)).sub ((hf i y z hz).mul (hf j x z hz))
    have calcG (a : ℕ → ℂ) (z : ℂ) (x : X) :
        ∑ i ∈ I, a i * G i x z = F j y z * (∑ i ∈ I, a i * F i x z) - (∑ i ∈ I, a i * F i y z) * F j x z := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold G; ring
    have hd (z : ℂ) (hz : z ∈ T) : ∃ a : ℕ → ℂ, (∃ i ∈ I, a i ≠ 0) ∧ ∀ x, ∑ i ∈ I, a i * G i x z = 0 := by
      obtain ⟨a, ha, he⟩ := hdep z hz.1
      simp only [Finset.sum_insert hj] at he
      refine ⟨a, ?_, fun x => ?_⟩
      · by_contra! hn
        have hs0 : ∑ i ∈ I, a i * F i y z = 0 := Finset.sum_eq_zero fun i hi => by rw [hn i hi, zero_mul]
        have hj0 := (mul_eq_zero.mp (by simpa [hs0] using he y : a j * F j y z = 0)).resolve_right (hpiv z hz)
        obtain ⟨i,hi,hni⟩ := ha
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hni hj0
        exact hni (hn i hi)
      · rw [calcG]
        linear_combination F j y z * he x - F j x z * he y
    obtain ⟨a, ha, ⟨z,hz,i,hi,hai⟩, he⟩ := ih ht (fun _ hz => hsub hz.1) G hg hd
    let A (i : ℕ) := if i = j then (fun z => - ∑ l ∈ I, a l z * F l y z) else (fun z => F j y z * a i z)
    have hA (l : ℕ) (hl : l ∈ I) (t : ℂ) : A l t = F j y t * a l t := by
      unfold A
      rw [if_neg (show l ≠ j by rintro rfl; exact hj hl)]
    refine ⟨A, ?_, ⟨z,hz.1,i,Finset.mem_insert_of_mem hi, by rw [hA i hi]; exact mul_ne_zero (hpiv z hz) hai⟩, ?_⟩
    · intro l t ht'
      unfold A
      split
      · exact (I.analyticAt_fun_sum (f := fun m w => a m w * F m y w)
          (fun m _ => (ha m t ht').mul (hf m y t ht'))).neg
      · exact (hf j y t ht').mul (ha l t ht')
    · intro t ht' x
      have h1 := he t ht' x
      rw [calcG (fun i => a i t)] at h1
      rw [Finset.sum_insert hj, show A j t = - ∑ l ∈ I, a l t * F l y t by simp [A]]
      have h2 : ∑ i ∈ I, A i t * F i x t = F j y t * ∑ i ∈ I, a i t * F i x t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l hl => by rw [hA l hl, mul_assoc]
      rw [h2]
      linear_combination h1

open Polynomial in
theorem clear_poles {f : ℂ → ℂ} {K : Set ℂ} (hc : IsCompact K) (hf : MeromorphicOn f K) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ AnalyticOnNhd ℂ (fun z => p.eval z * f z) K := by
  classical
  let T := K \ {z | AnalyticAt ℂ f z}
  have ht : T.Finite := hc.finite_sdiff_of_mem_codiscreteWithin (hf.eventually_codiscreteWithin_analyticAt f)
  let I := ht.toFinset
  choose n hn using fun z hz => (show ∃ n : ℕ, AnalyticAt ℂ (fun w => (w-z)^n • f w) z from hf z hz)
  let P (z : ℂ) : Polynomial ℂ := (X - C z) ^ (if hz : z ∈ K then n z hz else 0)
  have hprod (s : Finset ℂ) (z : ℂ) : AnalyticAt ℂ (fun w => (∏ t ∈ s, P t).eval w) z := by
    simp only [Polynomial.eval_prod, P, eval_pow, eval_sub, eval_X, eval_C]
    fun_prop
  refine ⟨∏ z ∈ I, P z, Finset.prod_ne_zero_iff.mpr (fun z _ => pow_ne_zero _ (X_sub_C_ne_zero z)), ?_⟩
  intro z hz
  by_cases ha : AnalyticAt ℂ f z
  · exact (hprod I z).mul ha
  have hi : z ∈ I := ht.mem_toFinset.mpr ⟨hz,ha⟩
  rw [← Finset.prod_erase_mul _ _ hi]
  simp only [eval_mul, mul_assoc]
  refine (hprod (I.erase z) z).mul ?_
  simpa only [P, dif_pos hz, eval_pow, eval_sub, eval_X, eval_C, smul_eq_mul] using hn z hz

end OMA.Mo372786.Cylinder

namespace OMA.Mo372786.Cylinder
open Metric Set Topology Filter MeasureTheory
open scoped Real

private theorem param_integral {x : ℂ × ℂ} {r : ℝ} (hr : 0 < r)
    {G : ℂ × ℂ → ℝ → ℂ} {J : ℂ × ℂ → ℝ → (ℂ × ℂ) →L[ℂ] ℂ}
    (hG : ∀ z ∈ closedBall x r, Continuous (G z))
    (hJ : ContinuousOn (Function.uncurry J) (closedBall x r ×ˢ Icc 0 (2*π)))
    (hdx : ∀ t, ∀ z ∈ closedBall x r, HasFDerivAt (fun y => G y t) (J z t) z) :
    DifferentiableAt ℂ (fun z => ∫ t in Icc 0 (2*π), G z t) x := by
  let T := Icc 0 (2*π)
  let μ := volume.restrict T
  have : IsFiniteMeasure μ := by unfold μ T; infer_instance
  obtain ⟨B,hB⟩ := ((isCompact_closedBall x r).prod isCompact_Icc).exists_bound_of_continuousOn hJ
  have hxr := mem_closedBall_self (x := x) hr.le
  have hj : ContinuousOn (J x) T := hJ.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun t ht => ⟨hxr,ht⟩)
  have hmeas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (G z) μ := by
    filter_upwards [closedBall_mem_nhds x hr] with z hz
    exact (hG z hz).aestronglyMeasurable
  have hb : ∀ᵐ t ∂μ, ∀ z ∈ closedBall x r, ‖J z t‖ ≤ B := by
    unfold μ T
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z hz
    exact hB (z,t) ⟨hz,ht⟩
  have hi : Integrable (G x) μ := (hG x hxr).continuousOn.integrableOn_compact isCompact_Icc
  have hjm : AEStronglyMeasurable (J x) μ := hj.aestronglyMeasurable measurableSet_Icc
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := G) (F' := J) (bound := fun _ => B)
    (μ := μ) (closedBall_mem_nhds x hr) hmeas hi hjm hb (integrable_const B) (ae_of_all _ hdx)).differentiableAt

/-- Holomorphic dependence of a contour integral on two complex parameters. -/
theorem circle_hol {U : Set ((ℂ × ℂ) × ℂ)} {x : ℂ × ℂ} {R : ℝ}
    (hR : 0 < R) (hu : IsOpen U) {F : (ℂ × ℂ) × ℂ → ℂ} (hf : DifferentiableOn ℂ F U)
    (hx : ∀ w ∈ sphere (0 : ℂ) R, (x,w) ∈ U) :
    DifferentiableAt ℂ (fun z => ∮ w in C(0,R), F (z,w)) x := by
  obtain ⟨V,W,hv,_,hvx,hw,hvw⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
    (isCompact_sphere (0 : ℂ) R) hu (by rintro ⟨z,w⟩ ⟨hz,hw⟩; exact (show z = x from hz).symm ▸ hx w hw)
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hvx (mem_singleton x)))
  let L := (ContinuousLinearMap.id ℂ (ℂ × ℂ)).prod (0 : (ℂ × ℂ) →L[ℂ] ℂ)
  let c := circleMap 0 R
  let G (z : ℂ × ℂ) (t : ℝ) := (c t * Complex.I) • F (z, c t)
  let J (z : ℂ × ℂ) (t : ℝ) := (c t * Complex.I) • (fderiv ℂ F (z,c t)).comp L
  have hmem (z : ℂ × ℂ) (hz : z ∈ closedBall x r) (t : ℝ) : (z,c t) ∈ U :=
    hvw ⟨hb hz,hw (circleMap_mem_sphere _ hR.le _)⟩
  have hc : Continuous c := continuous_circleMap _ _
  have hG (z : ℂ × ℂ) (hz : z ∈ closedBall x r) : Continuous (G z) :=
    (hc.mul continuous_const).smul (hf.continuousOn.comp_continuous (continuous_const.prodMk hc) (hmem z hz))
  have hJ : ContinuousOn (Function.uncurry J) (closedBall x r ×ˢ Icc 0 (2*π)) := by
    have hc' := hc.comp (continuous_snd (X := ℂ × ℂ))
    exact (hc'.mul continuous_const).continuousOn.smul
      ((((holomorphic_jacobian hu hf).continuousOn.comp (continuous_fst.prodMk hc').continuousOn
        (fun y hy => hmem _ hy.1 y.2))).clm_comp continuousOn_const)
  have hdx (t : ℝ) (z : ℂ × ℂ) (hz : z ∈ closedBall x r) : HasFDerivAt (fun y => G y t) (J z t) z := by
    have h := (hf.differentiableAt (hu.mem_nhds (hmem z hz t))).hasFDerivAt
    have hL : HasFDerivAt (fun y => (y, c t)) L z :=
      (hasFDerivAt_id (𝕜 := ℂ) z).prodMk (hasFDerivAt_const (c t) z)
    exact (h.comp (f := fun y => (y,c t)) z hL).const_smul (c t * Complex.I)
  simp only [circleIntegral_def_Icc, deriv_circleMap]
  exact param_integral (x := x) (G := G) (J := J) hr hG hJ hdx

noncomputable def integral (R : ℝ) (F : ℂ × ℂ → ℂ) (i : ℕ) (x : ℂ × ℂ) : ℂ :=
  (2 * (π : ℂ) * Complex.I)⁻¹ * ∮ w in C(0,R), (w-x.2)⁻¹ * (w^i * F (x.1,w))

theorem integral_hol {U : Set (ℂ × ℂ)} {x : ℂ × ℂ} {R : ℝ} (hR : 0 < R)
    (hu : IsOpen U) {F : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ F U)
    (hx : ∀ w ∈ sphere (0 : ℂ) R, (x.1,w) ∈ U) (hb : x.2 ∈ ball (0 : ℂ) R) (i : ℕ) :
    DifferentiableAt ℂ (integral R F i) x := by
  let V : Set ((ℂ × ℂ) × ℂ) := {q | (q.1.1,q.2) ∈ U ∧ q.2 ≠ q.1.2}
  have hv : IsOpen V := (hu.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
    (isOpen_ne_fun continuous_snd continuous_fst.snd)
  let G (q : (ℂ × ℂ) × ℂ) := (q.2-q.1.2)⁻¹ * (q.2^i * F (q.1.1,q.2))
  have hg : DifferentiableOn ℂ G V := by
    intro q hq
    have hL : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ => (q.1.1,q.2)) q := by fun_prop
    have hd := (hf.differentiableAt (hu.mem_nhds hq.1)).comp (f := fun u : (ℂ × ℂ) × ℂ => (u.1.1,u.2)) q hL
    have hw : DifferentiableAt ℂ (fun u : (ℂ × ℂ) × ℂ => u.2 - u.1.2) q := by fun_prop
    have hp : DifferentiableAt ℂ (fun u : (ℂ × ℂ) × ℂ => u.2 ^ i) q := by fun_prop
    exact ((hw.inv (sub_ne_zero.mpr hq.2)).mul (hp.mul hd)).differentiableWithinAt
  have hmem (w : ℂ) (hw : w ∈ sphere (0 : ℂ) R) : (x,w) ∈ V := by
    refine ⟨hx w hw, fun he => ?_⟩
    rw [show w = x.2 from he] at hw
    exact (mem_ball.mp hb).ne (mem_sphere.mp hw)
  exact (circle_hol hR hv hg hmem).const_mul _

end OMA.Mo372786.Cylinder

namespace OMA.Mo372786.Cylinder
open Metric Set Topology Filter MeasureTheory
open scoped Real

variable {R : ℝ} {F : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} {z x : ℂ}

noncomputable def defect (R : ℝ) (F : ℂ × ℂ → ℂ) (i : ℕ) (x z : ℂ) : ℂ :=
  x^i * F (z,x) - integral R F i (z,x)

open Polynomial in
theorem slice_relation (hR : 0 < R) (hx : x ∈ ball (0 : ℂ) R)
    (hc : ContinuousOn (fun w => F (z,w)) (sphere (0 : ℂ) R))
    {p : Polynomial ℂ} (hp : AnalyticOnNhd ℂ (fun w => p.eval w * F (z,w)) (closedBall 0 R)) :
    ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * defect R F i x z = 0 := by
  let I := Finset.range (p.natDegree+1)
  let G (i : ℕ) (w : ℂ) := (w-x)⁻¹ * (w^i * F (z,w))
  have hci (i : ℕ) (_hi : i ∈ I) : CircleIntegrable (fun w => p.coeff i * G i w) 0 R := by
    have hne : ∀ w ∈ sphere (0 : ℂ) R, w - x ≠ 0 := by
      intro w hw
      apply sub_ne_zero.mpr
      intro h
      subst w
      exact (mem_ball.mp hx).ne (mem_sphere.mp hw)
    exact ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul
      (((continuousOn_id.sub continuousOn_const).inv₀ hne).mul ((continuousOn_id.pow _).mul hc)))
  have hcauchy := (hp.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hx
  have heq : (fun w => (w-x)⁻¹ • (p.eval w * F (z,w))) =
      (fun w => ∑ i ∈ I, p.coeff i * G i w) := by
    funext w
    rw [smul_eq_mul, eval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold G; ring
  change (2 * (π : ℂ) * Complex.I)⁻¹ • (∮ w in C(0,R), (w-x)⁻¹ • (p.eval w * F (z,w))) =
    p.eval x * F (z,x) at hcauchy
  rw [heq, circleIntegral.integral_fun_sum hci, smul_eq_mul, Finset.mul_sum, eval_eq_sum_range, Finset.sum_mul] at hcauchy
  simp only [defect,mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  refine Eq.trans ?_ (hcauchy.symm.trans ?_)
  · exact Finset.sum_congr rfl fun i _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [circleIntegral.integral_const_mul]
    unfold integral G
    ring

open Polynomial in
private theorem polynomial_nonzero {a : ℕ → ℂ} {I : Finset ℕ} {j : ℕ} (hj : j ∈ I) (hne : a j ≠ 0)
    {V : Set ℂ} (hV : V.Infinite) : ∃ x ∈ V, ∑ i ∈ I, a i * x^i ≠ 0 := by
  by_contra! h
  let p : Polynomial ℂ := ∑ i ∈ I, C (a i) * X ^ i
  have hp : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine hV.mono fun w hw => ?_
    change p.eval w = Polynomial.eval w 0
    simpa only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_zero] using h w hw
  have hc : p.coeff j = a j := by
    simp [p,finsetSum_coeff,hj]
  exact hne (hc.symm.trans (by rw [hp, coeff_zero]))

/-- Slice-wise meromorphy on uncountably many disks yields a joint quotient on an entire
bidisk. The quotient agrees with the given holomorphic function on the prescribed open patch. -/
theorem quotient_extension {r ρ : ℝ} {V S : Set ℂ} (hR : 0 < R) (hr : r < ρ)
    (hu : IsOpen U) (hf : DifferentiableOn ℂ F U) (hv : V.Infinite) (hv' : V ⊆ ball 0 R)
    (hcyl : ball 0 ρ ×ˢ (sphere 0 R ∪ V) ⊆ U)
    (hs : ¬ S.Countable) (hs' : S ⊆ ball 0 r)
    (hmer : ∀ z ∈ S, MeromorphicOn (fun w => F (z,w)) (closedBall 0 R)) :
    ∃ P Q : ℂ × ℂ → ℂ, DifferentiableOn ℂ P (ball 0 r ×ˢ ball 0 R) ∧
      DifferentiableOn ℂ Q (ball 0 r ×ˢ ball 0 R) ∧
      (∃ y ∈ ball 0 r ×ˢ V, Q y ≠ 0) ∧ ∀ y ∈ ball 0 r ×ˢ V, Q y * F y = P y := by
  classical
  let H (i : ℕ) (x : V) := defect R F i x.val
  have hd (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) (x : ℂ) (hx : x ∈ ball (0 : ℂ) R) (i : ℕ) :
      DifferentiableAt ℂ (integral R F i) (z,x) :=
    integral_hol hR hu hf (fun w hw => hcyl ⟨hz,Or.inl hw⟩) hx i
  have hH (i : ℕ) (x : V) : AnalyticOnNhd ℂ (H i x) (closedBall 0 r) := by
    apply AnalyticOnNhd.mono _ (closedBall_subset_ball hr)
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro z hz
    have hc : DifferentiableAt ℂ (fun u => (u,x.val)) z := differentiableAt_id.prodMk (differentiableAt_const _)
    have hh := hf.differentiableAt (hu.mem_nhds (hcyl (show (z,x.val) ∈ _ from ⟨hz,Or.inr x.property⟩)))
    exact (((hh.comp z hc).const_mul (x.val^i)).sub ((hd z hz x.val (hv' x.property) i).comp z hc)).differentiableWithinAt
  let T (n : ℕ) := {z ∈ S | ∃ a : ℕ → ℂ, (∃ i ∈ Finset.range n, a i ≠ 0) ∧
    ∀ x : V, ∑ i ∈ Finset.range n, a i * H i x z = 0}
  have hsub : S ⊆ ⋃ n, T n := by
    intro z hz
    have hzc : ContinuousOn (fun w => F (z,w)) (sphere (0 : ℂ) R) :=
      hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun w hw => hcyl ⟨ball_subset_ball hr.le (hs' hz),Or.inl hw⟩)
    obtain ⟨p,hp,ha⟩ := clear_poles (isCompact_closedBall _ _) (hmer z hz)
    exact mem_iUnion.mpr ⟨p.natDegree+1, hz, p.coeff, ⟨p.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _),
      by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hp⟩,
        fun x => slice_relation hR (hv' x.property) hzc ha⟩
  obtain ⟨n,hn⟩ : ∃ n, (T n).Infinite := by
    by_contra! h
    exact hs ((countable_iUnion (fun n => (h n).countable)).mono hsub)
  obtain ⟨a,ha,⟨z,hz,j,hj,hne⟩,he⟩ := analytic_dependence (isCompact_closedBall _ r)
    isPreconnected_closedBall (Finset.range n) hn (fun _ ht => ball_subset_closedBall (hs' ht.1)) H hH (fun _ ht => ht.2)
  let P (y : ℂ × ℂ) := ∑ i ∈ Finset.range n, a i y.1 * integral R F i y
  let Q (y : ℂ × ℂ) := ∑ i ∈ Finset.range n, a i y.1 * y.2^i
  have hda (y : ℂ × ℂ) (hy : y ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) R) (i : ℕ) :
      DifferentiableAt ℂ (fun w : ℂ × ℂ => a i w.1) y :=
    (ha i _ (ball_subset_closedBall hy.1)).differentiableAt.comp y differentiableAt_fst
  refine ⟨P,Q,?_,?_,?_,?_⟩
  · intro y hy
    apply DifferentiableAt.differentiableWithinAt
    exact DifferentiableAt.fun_sum fun i _ => (hda y hy i).mul (hd y.1 (ball_subset_ball hr.le hy.1) y.2 hy.2 i)
  · intro y hy
    apply DifferentiableAt.differentiableWithinAt
    exact DifferentiableAt.fun_sum fun i _ => (hda y hy i).mul (differentiableAt_snd.pow i)
  · obtain ⟨w,hw,hw'⟩ := polynomial_nonzero (a := fun i => a i z) hj hne hv
    exact ⟨(z,w),⟨hs' hz.1,hw⟩,hw'⟩
  · rintro ⟨t,w⟩ ⟨ht,hw⟩
    have hh := he t (ball_subset_closedBall ht) ⟨w,hw⟩
    simp only [H,defect,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] at hh
    unfold P Q
    rw [Finset.sum_mul]
    simpa only [mul_assoc] using hh

end OMA.Mo372786.Cylinder

namespace OMA.Mo372786.Cylinder
open Metric Set Topology Filter MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Regularity tested along complex curves meeting the regular locus. -/
structure SliceData (U B : Set E) (F : E → ℂ) : Prop where
  op : IsOpen U
  hol : DifferentiableOn ℂ F U
  small : B.Countable
  slice : ∀ l : ℂ → E, Differentiable ℂ l → (∃ t, l t ∈ U) →
    {t | l t ∉ U}.Countable ∧ ∀ t, l t ∉ B → MeromorphicAt (F ∘ l) t

private theorem disk_preconnected {R : ℝ} (hr : 0 < R) {s : Set ℂ} (hs : sᶜ.Countable) :
    IsPreconnected (ball (0 : ℂ) R ∩ s) := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall 0 R
  have hm (x : ℂ) : x ∈ e.source := by simp [e]
  have hi : Function.Injective e := fun x y h => e.injOn (hm x) (hm y) h
  have hc := (hs.preimage hi).isConnected_compl_of_one_lt_rank (by simp)
  have he : e '' (e ⁻¹' sᶜ)ᶜ = ball (0 : ℂ) R ∩ s := by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hr]
    change _ = e.target ∩ s
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨e.map_source (hm x),not_not.mp hx⟩
    · rintro ⟨hy,hys⟩
      exact ⟨e.symm y, fun hn => hn (by rwa [e.right_inv hy]), e.right_inv hy⟩
  rw [← he]
  exact hc.2.image _ (OpenPartialHomeomorph.continuous_univBall _ _).continuousOn

private theorem analytic_pull {G : E → ℂ} {U : Set E} (hu : IsOpen U) (hg : DifferentiableOn ℂ G U)
    {l : ℂ → E} (hl : Differentiable ℂ l) {t : ℂ} (ht : l t ∈ U) : AnalyticAt ℂ (G ∘ l) t :=
  (hg.comp hl.differentiableOn (mapsTo_preimage _ _)).analyticAt ((hu.preimage hl.continuous).mem_nhds ht)

private theorem nonzero_germ {r R : ℝ} {Q : ℂ × ℂ → ℂ}
    (hq : DifferentiableOn ℂ Q (ball 0 r ×ˢ ball 0 R)) {y : ℂ × ℂ}
    (hy : y ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) R) (hn : Q y ≠ 0) :
    ∃ᶠ z in 𝓝 (0 : ℂ × ℂ), Q z ≠ 0 := by
  let l (t : ℂ) := t • y
  have hl : Differentiable ℂ l := by unfold l; fun_prop
  have ha : AnalyticOnNhd ℂ (Q ∘ l) (closedBall 0 1) := by
    intro t ht
    apply analytic_pull (isOpen_ball.prod isOpen_ball) hq hl
    have htn : ‖t‖ ≤ 1 := by simpa using mem_closedBall.mp ht
    have h (x : ℂ) : ‖t • x‖ ≤ ‖x‖ := by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) htn
    simpa only [l,mem_prod,Prod.smul_fst,Prod.smul_snd,mem_ball,dist_zero_right] using
      And.intro ((h y.1).trans_lt (show ‖y.1‖ < r by simpa using mem_ball.mp hy.1))
        ((h y.2).trans_lt (show ‖y.2‖ < R by simpa using mem_ball.mp hy.2))
  intro hz
  have ht := hl.continuous.tendsto 0
  rw [show l 0 = 0 from zero_smul _ _] at ht
  have he : Q ∘ l =ᶠ[𝓝 (0 : ℂ)] 0 := (ht.eventually hz).mono fun _ hh => not_not.mp hh
  have h1 := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_closedBall
    (mem_closedBall_self (by norm_num)) he (show (1 : ℂ) ∈ closedBall 0 1 by simp)
  exact hn (by simpa [l] using h1)

def HasQuotient (U : Set E) (F : E → ℂ) : Prop :=
  ∃ P Q : E → ℂ, (∃ᶠ y in 𝓝 0, Q y ≠ 0) ∧ ∀ᶠ y in 𝓝 0,
    DifferentiableAt ℂ P y ∧ DifferentiableAt ℂ Q y ∧ (y ∈ U → Q y * F y = P y)

theorem SliceData.vertical {U B : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ} (h : SliceData U B F)
    {a : ℂ} (ha : (0,a) ∈ U) : HasQuotient U F := by
  have hb := (h.slice (fun t => (0,t)) (by fun_prop) ⟨a,ha⟩).1
  obtain ⟨R,havoid,hR⟩ := ((hb.image (fun t : ℂ => ‖t‖)).dense_compl ℝ).exists_mem_open
    isOpen_Ioi (show (Ioi ‖a‖).Nonempty from nonempty_Ioi)
  have hr : 0 < R := (norm_nonneg a).trans_lt hR
  have hmem : ({0} : Set ℂ) ×ˢ (sphere (0 : ℂ) R ∪ {a}) ⊆ U := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    change z = 0 at hz
    subst z
    rcases hw with hw | hw
    · by_contra he
      exact havoid ⟨w,he,by simpa using mem_sphere.mp hw⟩
    · rwa [show w = a from hw]
  obtain ⟨D,W,hd,hw,hd0,hw',hdw⟩ := generalized_tube_lemma isCompact_singleton
    ((isCompact_sphere (0 : ℂ) R).union isCompact_singleton) h.op hmem
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.mem_nhds_iff.mp (hd.mem_nhds (hd0 rfl))
  let V := W ∩ ball (0 : ℂ) R
  have hv : IsOpen V := hw.inter isOpen_ball
  have hva : a ∈ V := ⟨hw' (Or.inr rfl),mem_ball.mpr (by rwa [dist_zero_right])⟩
  have hcyl : ball 0 ρ ×ˢ (sphere 0 R ∪ V) ⊆ U := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    exact hdw ⟨hρ' hz, hw.elim (fun h => hw' (Or.inl h)) And.left⟩
  obtain ⟨r,hr0,hrr⟩ := exists_between hρ
  let S := ball (0 : ℂ) r \ (Prod.fst '' B)
  have hs : ¬ S.Countable := by
    intro he
    obtain ⟨z,hz,hzr⟩ := ((he.union (h.small.image Prod.fst)).dense_compl ℂ).exists_mem_open
      isOpen_ball (nonempty_ball.mpr hr0)
    exact hz (Or.inl ⟨hzr,fun hn => hz (Or.inr hn)⟩)
  have hsli (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) := h.slice (fun t => (z,t)) (by fun_prop)
    ⟨a,hcyl ⟨ball_subset_ball hrr.le hz,Or.inr hva⟩⟩
  have hmer (z : ℂ) (hz : z ∈ S) : MeromorphicOn (fun t => F (z,t)) (closedBall 0 R) :=
    fun t _ => (hsli z hz.1).2 t fun hn => hz.2 ⟨(z,t),hn,rfl⟩
  obtain ⟨P,Q,hp,hq,⟨y,hy,hn⟩,he⟩ := quotient_extension hr hrr h.op h.hol
    (infinite_of_mem_nhds a (hv.mem_nhds hva)) inter_subset_right hcyl hs (show S ⊆ _ from sdiff_subset) hmer
  let D' := ball (0 : ℂ) r ×ˢ ball (0 : ℂ) R
  have hd' : IsOpen D' := isOpen_ball.prod isOpen_ball
  refine ⟨P,Q,nonzero_germ hq (y := y) ⟨hy.1,hy.2.2⟩ hn, ?_⟩
  filter_upwards [hd'.mem_nhds (show (0 : ℂ × ℂ) ∈ D' from ⟨mem_ball_self hr0,mem_ball_self hr⟩)] with q hq'
  refine ⟨hp.differentiableAt (hd'.mem_nhds hq'), hq.differentiableAt (hd'.mem_nhds hq'), fun hu => ?_⟩
  let l (t : ℂ) := (q.1,t)
  have hl : Differentiable ℂ l := by unfold l; fun_prop
  let K := ball (0 : ℂ) R ∩ l ⁻¹' U
  have hK : IsPreconnected K := disk_preconnected hr (hsli q.1 hq'.1).1
  have H₁ : AnalyticOnNhd ℂ (fun t => Q (l t) * F (l t)) K := fun t ht =>
    (analytic_pull hd' hq hl (t := t) ⟨hq'.1,ht.1⟩).mul (analytic_pull h.op h.hol hl ht.2)
  have H₂ : AnalyticOnNhd ℂ (P ∘ l) K := fun t ht => analytic_pull hd' hp hl ⟨hq'.1,ht.1⟩
  have haK : a ∈ K := ⟨hva.2,hcyl ⟨ball_subset_ball hrr.le hq'.1, Or.inr hva⟩⟩
  exact H₁.eqOn_of_preconnected_of_eventuallyEq H₂ hK haK
    ((eventually_mem_set.mpr (hv.mem_nhds hva)).mono fun t ht => he (l t) ⟨hq'.1,ht⟩)
    (show q.2 ∈ K from ⟨hq'.2,hu⟩)

variable {U B : Set E} {F : E → ℂ}

theorem SliceData.pull (h : SliceData U B F) (e : (ℂ × ℂ) ≃L[ℂ] E) :
    SliceData (e ⁻¹' U) (e ⁻¹' B) (F ∘ e) where
  op := h.op.preimage e.continuous
  hol := h.hol.comp e.differentiable.differentiableOn (mapsTo_preimage _ _)
  small := h.small.preimage e.injective
  slice l hl hm := h.slice (e ∘ l) (e.differentiable.comp hl) hm

theorem HasQuotient.of_pull (e : (ℂ × ℂ) ≃L[ℂ] E) (h : HasQuotient (e ⁻¹' U) (F ∘ e)) :
    HasQuotient U F := by
  obtain ⟨P,Q,hq,hh⟩ := h
  refine ⟨P ∘ e.symm, Q ∘ e.symm, ?_, ?_⟩
  · have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
    exact ht.frequently (hq.mono fun x hx => by simpa using hx)
  · have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa using e.symm.continuous.tendsto 0
    filter_upwards [ht.eventually hh] with y hy
    refine ⟨hy.1.comp _ e.symm.differentiableAt, hy.2.1.comp _ e.symm.differentiableAt, fun hu => ?_⟩
    simpa using hy.2.2 (by simpa using hu)

theorem SliceData.quotient (h : SliceData U B F) (e : (ℂ × ℂ) ≃L[ℂ] E) (hne : U.Nonempty) :
    HasQuotient U F := by
  obtain ⟨u,hu⟩ := hne
  have hd : Dense (({0}ᶜ : Set ℂ) ×ˢ (univ : Set ℂ)) := (dense_compl_singleton 0).prod dense_univ
  obtain ⟨⟨x,y⟩,hx,hxy⟩ := hd.exists_mem_open (h.op.preimage e.continuous)
    ⟨e.symm u,by simpa using hu⟩
  let a := ContinuousLinearEquiv.refl ℂ ℂ
  let L := (y/x) • ContinuousLinearMap.id ℂ ℂ
  let T := ((ContinuousLinearEquiv.prodComm ℂ ℂ ℂ).trans (a.skewProd a L)).trans e
  have hT : T (0,x) = e (x,y) := by
    change e (x, 0 + y / x * x) = _
    rw [zero_add, div_mul_cancel₀ _ (show x ≠ 0 from hx.1)]
  apply HasQuotient.of_pull T
  exact (h.pull T).vertical (a := x) (by change T (0,x) ∈ U; rwa [hT])

theorem SliceData.dense (h : SliceData U B F) (hne : U.Nonempty) : Dense U := by
  obtain ⟨x,hx⟩ := hne
  intro y
  let l (t : ℂ) := y + t • (x-y)
  have hl : Differentiable ℂ l := by unfold l; fun_prop
  have h0 : l 0 = y := by simp [l]
  have h1 : l 1 = x := by simp [l]
  have hc : (l ⁻¹' U)ᶜ.Countable := (h.slice l hl ⟨1,h1.symm ▸ hx⟩).1
  have hd : Dense (l ⁻¹' U) := by simpa using hc.dense_compl ℂ
  rw [← h0]
  exact closure_mono (image_preimage_subset l U)
    (image_closure_subset_closure_image hl.continuous (s := l ⁻¹' U) ⟨0,hd 0,rfl⟩)

theorem SliceData.constant (h : SliceData U B F) {x : E} (hx : x ∈ U)
    {c : ℂ} (he : ∀ᶠ y in 𝓝 x, F y = c) : ∀ y ∈ U, F y = c := by
  intro y hy
  let l (t : ℂ) := x + t • (y-x)
  have hl : Differentiable ℂ l := by unfold l; fun_prop
  have h0 : l 0 = x := by simp [l]
  have h1 : l 1 = y := by simp [l]
  have hc : (l ⁻¹' U)ᶜ.Countable := (h.slice l hl ⟨0,h0.symm ▸ hx⟩).1
  have hp : IsPreconnected (l ⁻¹' U) := by simpa using (hc.isConnected_compl_of_one_lt_rank (by simp)).2
  have ha : AnalyticOnNhd ℂ (F ∘ l) (l ⁻¹' U) := fun _ ht => analytic_pull h.op h.hol hl ht
  have ht := hl.continuous.tendsto 0
  rw [h0] at ht
  have hh := ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => c) (fun _ _ => analyticAt_const) hp
    (show (0 : ℂ) ∈ l ⁻¹' U by rwa [mem_preimage,h0]) (ht.eventually he)
    (show (1 : ℂ) ∈ l ⁻¹' U by rwa [mem_preimage,h1])
  simpa [h1] using hh

end OMA.Mo372786.Cylinder

namespace OMA.Mo372786.Cylinder
open Metric Set Topology Filter MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {U B : Set E} {F : E → ℂ}

private theorem countable_exceptions {s : Set ℂ} (hs : ∀ t ∈ s, ∀ᶠ z in 𝓝[≠] t, z ∉ s) : s.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  intro t ht
  rw [← disjoint_iff, disjoint_principal_right]
  exact hs t ht

private theorem countable_preimage {l : ℂ → E} (hl : Differentiable ℂ l) (hb : B.Countable)
    (hne : ∃ t, l t ∉ B) : (l ⁻¹' B).Countable := by
  have hsub : l ⁻¹' B ⊆ ⋃ b ∈ B, {t | l t = b} := fun t ht => mem_iUnion₂.mpr ⟨l t,ht,rfl⟩
  refine (hb.biUnion ?_).mono hsub
  intro b hb'
  have ha : AnalyticOnNhd ℂ (fun t => l t - b) univ := (hl.sub_const b).differentiableOn.analyticOnNhd isOpen_univ
  apply countable_exceptions
  intro t _
  rcases (ha t trivial).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨w,hw⟩ := hne
    have he : l w - b = 0 := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ t) h (mem_univ w)
    exact (hw ((sub_eq_zero.mp he).symm ▸ hb')).elim
  · exact h.mono fun z hz he => hz (sub_eq_zero.mpr he)

/-- A local test for the slice hypothesis. At boundary points it suffices to exhibit a
single denominator which is nonzero arbitrarily close to the point. -/
theorem sliceData_of_local (hu : IsOpen U) (hf : DifferentiableOn ℂ F U) (hb : B.Countable)
    (hdis : Disjoint U B)
    (hlocal : ∀ l : ℂ → E, Differentiable ℂ l → ∀ t, l t ∉ B → t ∈ closure (l ⁻¹' U) →
      ∃ p q : ℂ → ℂ, AnalyticAt ℂ p t ∧ AnalyticAt ℂ q t ∧ (∃ᶠ z in 𝓝 t, q z ≠ 0) ∧
        ∀ᶠ z in 𝓝 t, q z ≠ 0 → l z ∈ U ∧ F (l z) = p z / q z) : SliceData U B F := by
  refine ⟨hu,hf,hb,?_⟩
  intro l hl hm
  obtain ⟨w,hw⟩ := hm
  let S := l ⁻¹' U
  let T := l ⁻¹' B
  have ht : T.Countable := countable_preimage hl hb ⟨w,Set.disjoint_left.mp hdis hw⟩
  have hc (t : ℂ) (ht' : t ∉ T) (hs : t ∈ closure S) :
      (∀ᶠ z in 𝓝[≠] t, z ∈ S) ∧ MeromorphicAt (F ∘ l) t := by
    obtain ⟨p,q,hp,hq,hn,he⟩ := hlocal l hl t ht' hs
    have hn' := hq.eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun hz => hn (hz.mono fun _ h => not_not.mpr h))
    have hd := hn'.mp (he.filter_mono nhdsWithin_le_nhds)
    exact ⟨hd.mono fun _ h => h.1, (hp.meromorphicAt.div hq.meromorphicAt).congr (hd.mono fun _ h => h.2.symm)⟩
  have hs : Tᶜ ⊆ interior (closure S) := by
    apply (ht.isConnected_compl_of_one_lt_rank (by simp)).2.subset_of_closure_inter_subset isOpen_interior
    · exact ⟨w,Set.disjoint_left.mp hdis hw,interior_maximal subset_closure (hu.preimage hl.continuous) hw⟩
    · rintro t ⟨h₁,h₂⟩
      have hcl : t ∈ closure S := (closure_minimal interior_subset isClosed_closure) h₁
      apply mem_interior_iff_mem_nhds.mpr
      rw [← nhdsNE_sup_pure t, mem_sup]
      exact ⟨(hc t h₂ hcl).1.mono fun _ h => subset_closure h,hcl⟩
  have hall (t : ℂ) (ht' : t ∉ T) := hc t ht' (interior_subset (hs ht'))
  refine ⟨?_,fun t ht' => (hall t ht').2⟩
  have hsmall : (Sᶜ ∩ Tᶜ).Countable := countable_exceptions fun t ht' =>
    (hall t ht'.2).1.mono fun _ hz h => h.1 hz
  exact (ht.union hsmall).mono fun z hz => by
    by_cases h : z ∈ T
    · exact Or.inl h
    exact Or.inr ⟨hz,h⟩

end OMA.Mo372786.Cylinder

namespace OMA.Mo372786.Cylinder
open OMA.S_mo_372786 Metric Set Topology Filter

/-- A deck orbit off both axes determines a holomorphic germ at zero. -/
def OrbitUnique : Prop :=
  ∀ (x : Cn 2), (∀ i, x i ≠ 0) → ∀ f : Cn 2 → ℂ, (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ f z) →
    (∀ᶠ n : ℕ in atTop, f (hopfLinear (hopfGenerator ^ n) x) = 0) → ∀ᶠ z in 𝓝 0, f z = 0

private theorem shrink (x : Cn 2) : Tendsto (fun n : ℕ => hopfLinear (hopfGenerator ^ n) x) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (norm_hopfLinear_zpow_bounds x n).2)
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)).mul_const ‖x‖

theorem SliceData.constant_of_orbit {U B : Set (Cn 2)} {F : Cn 2 → ℂ}
    (h : SliceData U B F) (ho : OrbitUnique) (hne : U.Nonempty)
    (hinv : ∀ x ∈ U, ∀ n : ℕ, hopfLinear (hopfGenerator ^ n) x ∈ U ∧
      F (hopfLinear (hopfGenerator ^ n) x) = F x) : ∃ c, ∀ x ∈ U, F x = c := by
  obtain ⟨P,Q,hq,hh⟩ := h.quotient hopfCoordinates.symm hne
  have he (x : Cn 2) (hx : x ∈ U) (hxn : ∀ i, x i ≠ 0) : ∀ᶠ z in 𝓝 0, P z = Q z * F x := by
    have h₁ : ∀ᶠ z in 𝓝 (0 : Cn 2), DifferentiableAt ℂ (fun y => P y - Q y * F x) z :=
      hh.mono fun _ hy => hy.1.sub (hy.2.1.mul_const _)
    apply (ho x hxn _ h₁ ?_).mono
    · exact fun _ hz => sub_eq_zero.mp hz
    · filter_upwards [(shrink x).eventually hh] with n hn
      obtain ⟨hm,hf⟩ := hinv x hx n
      exact sub_eq_zero.mpr (hf ▸ (hn.2.2 hm).symm)
  let V := {x : Cn 2 | ∀ i, x i ≠ 0}
  have hv : IsOpen V := by
    unfold V
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (PiLp.continuous_apply _ _ i) continuous_const
  obtain ⟨x,hx,hxv⟩ := (h.dense hne).exists_mem_open hv ⟨fixedHopfPoint.val, fun _ => one_ne_zero⟩
  refine ⟨F x, h.constant hx ?_⟩
  filter_upwards [h.op.mem_nhds hx,hv.mem_nhds hxv] with y hy hyv
  obtain ⟨z,hz,hxz,hyz⟩ := (hq.and_eventually ((he x hx hxv).and (he y hy hyv))).exists
  exact mul_left_cancel₀ hz (hyz.symm.trans hxz)

end OMA.Mo372786.Cylinder

namespace OMA.Mo372786.Cylinder
open Metric Set Topology Filter MeasureTheory
open scoped Real

noncomputable def tail (F : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ := dslope (fun w => F (x.1,w)) 0 x.2

theorem tail_eq (F : ℂ × ℂ → ℂ) (z w : ℂ) : F (z,w) = F (z,0) + w * tail F (z,w) := by
  have h := sub_smul_dslope (fun w => F (z,w)) 0 w
  rw [sub_zero,smul_eq_mul] at h
  exact (sub_eq_iff_eq_add'.mp h.symm)

/-- Dividing by the second coordinate after subtracting the restriction to the axis
preserves holomorphy on the full bidisk. -/
theorem tail_hol {F : ℂ × ℂ → ℂ} {r R : ℝ}
    (hf : DifferentiableOn ℂ F (ball 0 r ×ˢ ball 0 R)) :
    DifferentiableOn ℂ (tail F) (ball 0 r ×ˢ ball 0 R) := by
  intro x hx
  let D := ball (0 : ℂ) r ×ˢ ball (0 : ℂ) R
  have hd : IsOpen D := isOpen_ball.prod isOpen_ball
  have hR : 0 < R := pos_of_mem_ball hx.2
  let U := D ∩ {q : ℂ × ℂ | q.2 ≠ 0}
  have hu : IsOpen U := hd.inter (isOpen_ne_fun continuous_snd continuous_const)
  have hg : DifferentiableOn ℂ (tail F) U := by
    intro y hy
    have h₁ := hf.differentiableAt (hd.mem_nhds hy.1)
    have h₂ := hf.differentiableAt (hd.mem_nhds (show (y.1,0) ∈ D from ⟨hy.1.1,mem_ball_self hR⟩))
    have h₃ : DifferentiableAt ℂ (fun q : ℂ × ℂ => F (q.1,0)) y :=
      h₂.comp (f := fun q : ℂ × ℂ => (q.1,0)) y (differentiableAt_fst.prodMk (differentiableAt_const 0))
    have hi : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.2⁻¹) y := differentiableAt_snd.inv hy.2
    apply DifferentiableAt.differentiableWithinAt
    apply (hi.mul (h₁.sub h₃)).congr_of_eventuallyEq
    filter_upwards [hu.mem_nhds hy] with z hz
    change dslope (fun w => F (z.1,w)) 0 z.2 = z.2⁻¹ * (F z - F (z.1,0))
    rw [dslope_of_ne _ (show z.2 ≠ 0 from hz.2), slope_def_module, sub_zero,smul_eq_mul]
  obtain ⟨s,hxs,hsR⟩ := exists_between (mem_ball.mp hx.2)
  have hs : 0 < s := dist_nonneg.trans_lt hxs
  have hi := integral_hol (F := tail F) (x := x) hs hu hg (by
    intro w hw
    refine ⟨⟨hx.1,mem_ball.mpr ((mem_sphere.mp hw).trans_lt hsR)⟩,?_⟩
    change w ≠ 0
    exact dist_pos.mp (hs.trans_eq (mem_sphere.mp hw).symm)) (mem_ball.mpr hxs) 0
  apply DifferentiableAt.differentiableWithinAt
  apply hi.congr_of_eventuallyEq
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds (show x ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) s from
    ⟨hx.1,mem_ball.mpr hxs⟩)] with y hy
  have hslice : DifferentiableOn ℂ (fun w => F (y.1,w)) (ball (0 : ℂ) R) :=
    hf.comp ((differentiable_const _).prodMk differentiable_id).differentiableOn (fun _ hw => ⟨hy.1,hw⟩)
  have ha := (Complex.differentiableOn_dslope (ball_mem_nhds _ hR)).mpr hslice
  have hb := (ha.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hsR))).diffContOnCl
  have he := hb.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hy.2
  simpa only [integral,tail,pow_zero,one_mul,smul_eq_mul] using he.symm

variable {F : ℂ × ℂ → ℂ} {r R : ℝ}

theorem iterate_tail_hol (hf : DifferentiableOn ℂ F (ball 0 r ×ˢ ball 0 R)) (n : ℕ) :
    DifferentiableOn ℂ (tail^[n] F) (ball 0 r ×ˢ ball 0 R) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact tail_hol ih

theorem tail_expansion (F : ℂ × ℂ → ℂ) (z w : ℂ) (n : ℕ) :
    F (z,w) = (∑ j ∈ Finset.range n, w^j * (tail^[j] F) (z,0)) + w^n * (tail^[n] F) (z,w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', pow_succ, ih]
    have h := tail_eq (tail^[n] F) z w
    linear_combination w^n * h

theorem zero_of_tail (hr : 0 < r) (hR : 0 < R)
    (hf : DifferentiableOn ℂ F (ball 0 r ×ˢ ball 0 R))
    (h : ∀ n : ℕ, ∀ᶠ z in 𝓝 (0 : ℂ), (tail^[n] F) (z,0) = 0) :
    EqOn F 0 (ball 0 r ×ˢ ball 0 R) := by
  rintro ⟨z,w⟩ ⟨hz,hw⟩
  have he (n : ℕ) : (tail^[n] F) (z,0) = 0 := by
    have ha : AnalyticOnNhd ℂ (fun u => (tail^[n] F) (u,0)) (ball (0 : ℂ) r) := by
      apply DifferentiableOn.analyticOnNhd _ isOpen_ball
      exact (iterate_tail_hol hf n).comp (differentiable_id.prodMk (differentiable_const _)).differentiableOn
        (fun _ ht => ⟨ht,mem_ball_self hR⟩)
    exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
      (mem_ball_self hr) (h n) hz
  let g (u : ℂ) := F (z,u)
  have ha : AnalyticOnNhd ℂ g (ball 0 R) :=
    (hf.comp ((differentiable_const z).prodMk differentiable_id).differentiableOn
      (fun _ ht => ⟨hz,ht⟩)).analyticOnNhd isOpen_ball
  have hg (n : ℕ) : (Function.swap dslope 0)^[n] g = fun t => (tail^[n] F) (z,t) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]; rfl
  obtain ⟨p,hp⟩ := ha 0 (mem_ball_self hR)
  have hzero : p = 0 := by
    by_contra hn
    exact hp.iterate_dslope_fslope_ne_zero hn (by rw [hg]; exact he _)
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
    (mem_ball_self hR) (hp.locally_zero_iff.mpr hzero) hw

end OMA.Mo372786.Cylinder

namespace OMA.Mo372786.Cylinder
open OMA.S_mo_372786 Metric Set Topology Filter

private theorem smallRatio {d D : ℕ} (h : d < D) :
    Tendsto (fun n : ℕ => ((d : ℂ) / D)^n) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_lt_one (by exact_mod_cast Nat.zero_lt_of_lt h)]
  exact_mod_cast h

/-- Factor each nonzero coefficient of the second-variable expansion in the first
variable. After rescaling by the smallest weight, precisely one term survives. -/
private theorem orbit_bidisk {F : ℂ × ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hf : DifferentiableOn ℂ F (ball 0 r ×ˢ ball 0 R)) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, F ((1/2)^n * a,(1/3)^n * b) = 0) :
    EqOn F 0 (ball 0 r ×ˢ ball 0 R) := by
  classical
  let z (n : ℕ) := (1/2 : ℂ)^n * a
  let w (n : ℕ) := (1/3 : ℂ)^n * b
  have hz : Tendsto z atTop (𝓝 0) := by simpa [z] using (smallRatio (by decide : 1 < 2)).mul_const a
  have hw : Tendsto w atTop (𝓝 0) := by simpa [w] using (smallRatio (by decide : 1 < 3)).mul_const b
  have factor (j : ℕ) : ∃ (m : ℕ) (g : ℂ → ℂ), ContinuousAt g 0 ∧ (g 0 = 0 → g = 0) ∧
      ∀ᶠ u in 𝓝 0, (tail^[j] F) (u,0) = u^m * g u := by
    have hd : AnalyticAt ℂ (fun u => (tail^[j] F) (u,0)) 0 := by
      apply DifferentiableOn.analyticAt _ (ball_mem_nhds 0 hr)
      exact (iterate_tail_hol hf j).comp (differentiable_id.prodMk (differentiable_const _)).differentiableOn
        (fun _ ht => ⟨ht,mem_ball_self hR⟩)
    by_cases he : ∀ᶠ u in 𝓝 0, (tail^[j] F) (u,0) = 0
    · exact ⟨0,0,continuousAt_const,fun _ => rfl,by simpa using he⟩
    obtain ⟨m,g,hg,hg₀,heq⟩ := hd.exists_eventuallyEq_pow_smul_nonzero_iff.mpr he
    exact ⟨m,g,hg.continuousAt,fun h₀ => (hg₀ h₀).elim,by simpa using heq⟩
  choose m g hg hg₀ he using factor
  apply zero_of_tail hr hR hf
  intro k
  by_contra hk
  let D (j : ℕ) := 2 ^ m j * 3 ^ j
  have hinj : Function.Injective D := by
    intro i j hij
    have fac (u : ℕ) : (D u).factorization 3 = u := by
      unfold D
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow]
      simp
    exact (fac i).symm.trans ((congrArg (fun n : ℕ => n.factorization 3) hij).trans (fac j))
  have hex : ∃ d, ∃ j, g j 0 ≠ 0 ∧ D j = d := by
    refine ⟨D k,k,fun h₀ => hk ?_,rfl⟩
    simpa [hg₀ k h₀] using he k
  obtain ⟨i,hi,hdi⟩ := Nat.find_spec hex
  let N := D i + 1
  have hN : D i < 3 ^ N := (Nat.lt_succ_self _).trans ((Nat.lt_two_pow_self (n := N)).trans_le
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) N))
  have hiN : i < N := by
    have hi' : 3^i ≤ D i := Nat.le_mul_of_pos_left _ (by positivity)
    exact lt_of_not_ge fun hn => hN.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 3) hn).trans hi')
  let term (j n : ℕ) := (D i : ℂ)^n * (w n ^ j * (tail^[j] F) (z n,0))
  let L := b^i * a^(m i) * g i 0
  have ht (j : ℕ) : Tendsto (term j) atTop (𝓝 (if j = i then L else 0)) := by
    have eq : term j =ᶠ[atTop] fun n => ((D i : ℂ) / D j)^n * (b^j * a^(m j) * g j (z n)) := by
      filter_upwards [hz.eventually (he j)] with n hn
      dsimp only [term]
      rw [hn]
      simp only [D,w,z,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,mul_pow,
        ← pow_mul, mul_comm n j,mul_comm n (m j)]
      ring
    apply Tendsto.congr' eq.symm
    have hlim := (hg j |>.tendsto.comp hz).const_mul (b^j * a^(m j))
    by_cases hji : j = i
    · subst j
      have hd : (D i : ℂ) ≠ 0 := by exact_mod_cast (show D i ≠ 0 by unfold D; positivity)
      simpa [div_self hd,L,Function.comp_def] using hlim
    rw [if_neg hji]
    by_cases hj : g j 0 = 0
    · simp [hg₀ j hj]
    have hlt : D i < D j := lt_of_le_of_ne (hdi.trans_le (Nat.find_min' hex ⟨j,hj,rfl⟩))
      (fun e => hji (hinj e.symm))
    simpa only [zero_mul,Function.comp_apply] using (smallRatio hlt).mul hlim
  have hsum := tendsto_finsetSum (f := term) (a := fun j => if j = i then L else 0)
    (Finset.range N) (fun j _ => ht j)
  rw [Finset.sum_ite_eq' _ i, if_pos (Finset.mem_range.mpr hiN)] at hsum
  have hc := (iterate_tail_hol hf N).continuousOn.continuousAt
    ((isOpen_ball.prod isOpen_ball).mem_nhds (show ((0,0) : ℂ × ℂ) ∈ ball 0 r ×ˢ ball 0 R from
      ⟨mem_ball_self hr,mem_ball_self hR⟩))
  have hrem := (smallRatio hN).mul ((hc.tendsto.comp (hz.prodMk_nhds hw)).const_mul (b^N))
  rw [zero_mul] at hrem
  have hall := hsum.add hrem
  rw [add_zero] at hall
  have hzero : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 L) := by
    apply hall.congr'
    filter_upwards [h] with n hn
    change F (z n,w n) = 0 at hn
    rw [tail_expansion F _ _ N] at hn
    dsimp only [term, Function.comp_apply]
    refine Eq.trans ?_ ((congrArg (fun x => (D i : ℂ)^n * x) hn).trans (mul_zero _))
    rw [← Finset.mul_sum,mul_add]
    congr 1
    simp only [w,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,mul_pow,← pow_mul,mul_comm n N]
    ring
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ ha)) hi)
    (tendsto_nhds_unique hzero tendsto_const_nhds)

theorem orbitUnique : OrbitUnique := by
  intro x hx f hf h
  let F := f ∘ hopfCoordinates.symm
  have hF : ∀ᶠ z in 𝓝 ((0,0) : ℂ × ℂ), DifferentiableAt ℂ F z := by
    have ht : Tendsto hopfCoordinates.symm (𝓝 (0 : ℂ × ℂ)) (𝓝 0) := by
      simpa only [map_zero] using (hopfCoordinates.symm.continuous.tendsto 0)
    exact (ht.eventually hf).mono fun z hz => hz.comp z (hopfCoordinates.symm.differentiable z)
  obtain ⟨u,hu,v,hv,huv⟩ := mem_nhds_prod_iff.mp (eventually_iff.mp hF)
  obtain ⟨r,hr,hru⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨R,hR,hRv⟩ := Metric.mem_nhds_iff.mp hv
  have hd : DifferentiableOn ℂ F (ball 0 r ×ˢ ball 0 R) := fun _ hz =>
    (show DifferentiableAt ℂ F _ from huv ⟨hru hz.1,hRv hz.2⟩).differentiableWithinAt
  have ho : ∀ᶠ n : ℕ in atTop, F ((1/2)^n * x 0,(1/3)^n * x 1) = 0 := by
    filter_upwards [h] with n hn
    have he : ((1/2)^n * x 0,(1/3)^n * x 1) = hopfCoordinates (hopfLinear (hopfGenerator^n) x) := by
      have hp := hopfGenerator_toAdd_zpow (n : ℤ)
      rw [zpow_natCast] at hp
      change _ = (hopfLinear (hopfGenerator^n) x 0,hopfLinear (hopfGenerator^n) x 1)
      simp [hopfLinear_apply,hp,hopfWeight]
    simpa only [he,F,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using hn
  have ht : Tendsto hopfCoordinates (𝓝 0) (𝓝 (0 : ℂ × ℂ)) := by
    simpa only [map_zero] using (hopfCoordinates.continuous.tendsto 0)
  filter_upwards [ht.eventually ((isOpen_ball.prod isOpen_ball).mem_nhds
    (show (0 : ℂ × ℂ) ∈ ball 0 r ×ˢ ball 0 R from ⟨mem_ball_self hr,mem_ball_self hR⟩))] with z hz
  simpa [F] using orbit_bidisk hr hR hd (hx 0) (hx 1) ho hz

end OMA.Mo372786.Cylinder

namespace OMA.Mo372786.Cylinder
open OMA.S_mo_372786 Set Filter Topology Metric Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def frameMatrix (P : Cn n →L[ℂ] (ι → ℂ)) (v : ι → Cn n) : Matrix ι ι ℂ :=
  Matrix.of fun i j => P (v j) i

omit [DecidableEq ι] in
theorem frame_mul (P : Cn n →L[ℂ] (ι → ℂ)) (v : ι → Cn n) (a : ι → ℂ) :
    (frameMatrix P v).mulVec a = P (∑ i, a i • v i) := by
  ext i
  simp [frameMatrix,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]

theorem frame_injective {P : Cn n →L[ℂ] (ι → ℂ)} {v : ι → Cn n}
    (h : (frameMatrix P v).det ≠ 0) : LinearIndependent ℂ v := by
  have hi := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  have he : a = 0 := hi (by rw [frame_mul,ha,map_zero,mulVec_zero])
  exact fun i => congrFun he i

theorem frame_project {v : ι → Cn n} (h : LinearIndependent ℂ v) :
    ∃ P : Cn n →L[ℂ] (ι → ℂ), (frameMatrix P v).det ≠ 0 := by
  let A : (ι → ℂ) →ₗ[ℂ] Cn n := ∑ i, (LinearMap.proj i).smulRight (v i)
  have hA (a) : A a = ∑ i, a i • v i := by simp [A,LinearMap.sum_apply]
  have hk : LinearMap.ker A = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    rw [hA] at ha
    exact funext (Fintype.linearIndependent_iff.mp h a ha)
  obtain ⟨B,hB⟩ := A.exists_leftInverse_of_injective hk
  let P := B.toContinuousLinearMap
  have he (a : ι → ℂ) : (frameMatrix P v).mulVec a = a := by
    rw [frame_mul, ← hA]
    exact DFunLike.congr_fun hB a
  exact ⟨P, isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp
    (fun a b hab => (he a).symm.trans (hab.trans (he b)))))⟩

theorem frame_coeff {P : Cn n →L[ℂ] (ι → ℂ)} {v : ι → Cn n} {a : ι → ℂ} {b : Cn n}
    (h : (frameMatrix P v).det ≠ 0) (he : ∑ i, a i • v i = b) (i : ι) :
    a i = ((frameMatrix P v).updateCol i (P b)).det / (frameMatrix P v).det := by
  rw [← cramer_apply,cramer_eq_adjugate_mulVec,← he,← frame_mul,mulVec_mulVec,
    adjugate_mul,smul_mulVec,one_mulVec, Pi.smul_apply,smul_eq_mul]
  exact (mul_div_cancel_left₀ _ h).symm

private theorem diff_det {A : E → Matrix ι ι ℂ} {x : E}
    (h : ∀ i j, DifferentiableAt ℂ (fun y => A y i j) x) :
    DifferentiableAt ℂ (fun y => (A y).det) x := by
  simp only [det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.const_mul
  suffices ∀ s : Finset ι, DifferentiableAt ℂ (fun y => ∏ i ∈ s, A y (σ i) i) x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h _ _).mul ih

theorem diff_frame (P : Cn n →L[ℂ] (ι → ℂ)) {v : E → ι → Cn n} {b : E → Cn n} {x : E}
    (hv : ∀ i, DifferentiableAt ℂ (fun y => v y i) x) (hb : DifferentiableAt ℂ b x) (i : ι) :
    DifferentiableAt ℂ (fun y => (frameMatrix P (v y)).det) x ∧
    DifferentiableAt ℂ (fun y => ((frameMatrix P (v y)).updateCol i (P (b y))).det) x := by
  have h (j k) : DifferentiableAt ℂ (fun y => frameMatrix P (v y) j k) x :=
    (differentiableAt_apply (𝕜 := ℂ) (F' := fun _ : ι => ℂ) j _).comp x (P.differentiableAt.comp x (hv k))
  refine ⟨diff_det h, diff_det ?_⟩
  intro j k
  by_cases he : k = i
  · simp only [updateCol_apply,if_pos he]
    exact (differentiableAt_apply (𝕜 := ℂ) (F' := fun _ : ι => ℂ) j _).comp x (P.differentiableAt.comp x hb)
  simpa only [updateCol_apply,if_neg he] using h j k

theorem frame_open {v : E → ι → Cn n} {x : E} (i : ι)
    (hv : ∀ j, DifferentiableAt ℂ (fun y => v y j) x) (hi : LinearIndependent ℂ (v x)) :
    ∀ᶠ y in 𝓝 x, LinearIndependent ℂ (v y) := by
  obtain ⟨P,hP⟩ := frame_project hi
  exact ((diff_frame P hv (differentiableAt_const (0 : Cn n)) i).1.continuousAt.eventually_ne hP).mono
    fun _ hy => frame_injective hy

/-- A scalar coordinate obtained by solving local holomorphic linear systems.
At a boundary point of a slice, project using a full-rank point on the same disk. -/
theorem sliceData_of_frames [CompleteSpace E] {U B : Set E} {F : E → ℂ} (i : ι)
    (hb : B.Countable) (hdis : Disjoint U B)
    (hloc : ∀ x ∉ B, ∃ (v : E → ι → Cn n) (b : E → Cn n), ∀ᶠ y in 𝓝 x,
      (∀ j, DifferentiableAt ℂ (fun u => v u j) y) ∧ DifferentiableAt ℂ b y ∧
      (y ∈ U ↔ LinearIndependent ℂ (v y)) ∧ (y ∈ U → ∃ a : ι → ℂ,
        ∑ j, a j • v y j = b y ∧ a i = F y)) : SliceData U B F := by
  have hr (x : E) (hx : x ∈ U) : U ∈ 𝓝 x ∧ DifferentiableAt ℂ F x := by
    obtain ⟨v,b,h⟩ := hloc x (Set.disjoint_left.mp hdis hx)
    obtain ⟨hv,hb',hi,_⟩ := h.self_of_nhds
    obtain ⟨P,hP⟩ := frame_project (hi.mp hx)
    obtain ⟨hd,hu⟩ := diff_frame P hv hb' i
    have he : ∀ᶠ y in 𝓝 x, y ∈ U ∧ F y = ((frameMatrix P (v y)).updateCol i (P (b y))).det /
        (frameMatrix P (v y)).det := by
      filter_upwards [h,hd.continuousAt.eventually_ne hP] with y hy hn
      have hm := hy.2.2.1.mpr (frame_injective hn)
      obtain ⟨a,ha,he⟩ := hy.2.2.2 hm
      exact ⟨hm,he.symm.trans (frame_coeff hn ha i)⟩
    exact ⟨he.mono fun _ hy => hy.1, (hu.mul (hd.inv hP)).congr_of_eventuallyEq (he.mono fun _ hy => hy.2.trans (div_eq_mul_inv _ _))⟩
  apply sliceData_of_local (isOpen_iff_mem_nhds.mpr fun x hx => (hr x hx).1)
    (fun x hx => (hr x hx).2.differentiableWithinAt) hb hdis
  intro l hl t ht hc
  obtain ⟨v,b,h⟩ := hloc (l t) ht
  obtain ⟨r,hr',hd⟩ := Metric.mem_nhds_iff.mp (eventually_iff.mp ((hl.continuous.tendsto t).eventually h))
  obtain ⟨s,hs,hsr⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually
    (eventually_mem_set.mpr (ball_mem_nhds t hr'))).exists
  obtain ⟨P,hP⟩ := frame_project ((hd hsr).2.2.1.mp hs)
  let q (z : ℂ) := (frameMatrix P (v (l z))).det
  let p (z : ℂ) := ((frameMatrix P (v (l z))).updateCol i (P (b (l z)))).det
  have hh (z) (hz : z ∈ ball t r) : DifferentiableAt ℂ q z ∧ DifferentiableAt ℂ p z := by
    obtain ⟨hq,hp⟩ := diff_frame P (hd hz).1 (hd hz).2.1 i
    exact ⟨hq.comp z (hl z), hp.comp z (hl z)⟩
  have ha : AnalyticOnNhd ℂ q (ball t r) := DifferentiableOn.analyticOnNhd
    (fun z hz => (hh z hz).1.differentiableWithinAt) isOpen_ball
  refine ⟨p,q,DifferentiableOn.analyticAt (fun z hz => (hh z hz).2.differentiableWithinAt)
    (ball_mem_nhds t hr'), ha _ (mem_ball_self hr'), ?_, ?_⟩
  · intro he
    exact hP (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
      (mem_ball_self hr') (he.mono fun _ hz => not_not.mp hz) hsr)
  filter_upwards [ball_mem_nhds t hr'] with z hz hn
  have hm := (hd hz).2.2.1.mpr (frame_injective hn)
  obtain ⟨a,ha',he⟩ := (hd hz).2.2.2 hm
  exact ⟨hm,he.symm.trans (frame_coeff hn ha' i)⟩

end OMA.Mo372786.Cylinder

namespace OMA.Mo372786.Normal
open OMA.S_mo_372786 Set Filter Topology Cylinder
variable {n r : ℕ} {J : Cn 2 →L[ℂ] Cn n} {W : Fin r → Cn n} {w : Cn n}

noncomputable def cols (J : Cn 2 →L[ℂ] Cn n) (W : Fin r → Cn n) : Fin 2 ⊕ Fin r → Cn n :=
  Sum.elim (fun i => J (EuclideanSpace.basisFun (Fin 2) ℂ i)) W

def Solves (J : Cn 2 →L[ℂ] Cn n) (W : Fin r → Cn n) (a : Fin r → ℂ) (w : Cn n) :=
  ∃ u, J u + ∑ i, a i • W i = w

def Indep (J : Cn 2 →L[ℂ] Cn n) (W : Fin r → Cn n) := ∀ a, Solves J W a 0 → a = 0

theorem sum_cols (J : Cn 2 →L[ℂ] Cn n) (W : Fin r → Cn n) (a : Fin 2 ⊕ Fin r → ℂ) :
    ∑ i, a i • cols J W i = J (WithLp.toLp 2 (fun i => a (.inl i))) + ∑ i, a (.inr i) • W i := by
  rw [Fintype.sum_sum_type]
  congr 1
  have h := (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr (WithLp.toLp 2 (fun i => a (.inl i)))
  simpa [cols,map_sum] using congrArg J h

theorem Solves.cols_eq {a : Fin r → ℂ} (h : Solves J W a w) :
    ∃ b : Fin 2 ⊕ Fin r → ℂ, ∑ i, b i • cols J W i = w ∧ ∀ i, b (.inr i) = a i := by
  obtain ⟨u,hu⟩ := h
  exact ⟨Sum.elim (fun i => u i) a, by rw [sum_cols]; exact hu, fun _ => rfl⟩

theorem indep_iff (hi : Function.Injective J) : Indep J W ↔ LinearIndependent ℂ (cols J W) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a ha
    rw [sum_cols] at ha
    have he : (fun i => a (.inr i)) = 0 := h _ ⟨_,ha⟩
    have hz (i) : a (.inr i) = 0 := congrFun he i
    simp only [hz,zero_smul,Finset.sum_const_zero,add_zero] at ha
    have h₀ := hi (ha.trans J.map_zero.symm)
    rintro (i | i)
    · exact congrArg (fun x : Cn 2 => x i) h₀
    · exact hz i
  · intro h a ha
    obtain ⟨b,hb,he⟩ := ha.cols_eq
    exact funext fun i => (he i).symm.trans (h b hb (.inr i))

theorem Indep.extend (h : Indep J W) (hw : ¬∃ a, Solves J W a w) :
    Indep J (Fin.cons w W) := by
  rintro a ⟨u,hu⟩
  rw [Fin.sum_univ_succ] at hu
  simp only [Fin.cons_zero,Fin.cons_succ] at hu
  by_cases ha : a 0 = 0
  · rw [ha,zero_smul,zero_add] at hu
    have hh : (fun i : Fin r => a i.succ) = 0 := h _ ⟨u,hu⟩
    funext i
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => exact congrFun hh i
  exfalso
  apply hw
  refine ⟨fun i => (-(a 0)⁻¹) * a i.succ, (-(a 0)⁻¹) • u,?_⟩
  simp only [map_smul,mul_smul,← Finset.smul_sum,← smul_add]
  rw [add_left_comm,add_eq_zero_iff_eq_neg'] at hu
  rw [hu,smul_neg,← mul_smul,neg_mul,inv_mul_cancel₀ ha,neg_smul,one_smul,neg_neg]

theorem empty_indep (J : Cn 2 →L[ℂ] Cn n) (W : Fin 0 → Cn n) : Indep J W :=
  fun _ _ => Subsingleton.elim _ _

theorem nonTangent_iff : w ∉ range J ↔ Indep J (fun _ : Fin 1 => w) := by
  constructor
  · intro hw
    apply (empty_indep J (fun _ => w)).extend (w := w)
    rintro ⟨a,u,hu⟩
    exact hw ⟨u,by simpa using hu⟩
  · rintro h ⟨u,hu⟩
    have hh := h 1 ⟨-u,by simp [hu]⟩
    exact one_ne_zero (congrFun hh 0)

end OMA.Mo372786.Normal

namespace OMA.Mo372786.MovingAtlas
open OMA.S_mo_372786 OMA.Mo372786.Normal Set Filter Topology Cylinder
variable {G X C : Type} [TopologicalSpace G] [TopologicalSpace X] {n k r : ℕ}
  {param : G → Fin k → ℝ} {g : G} (A : MovingAtlas X C n param g)

structure Motion where
  v : Fin k → ℝ
  w : C → Cn 2 → Cn n
  compat : A.Compatible v w

instance : Zero A.Motion := ⟨⟨0,0, fun _ => differentiableOn_const _, by
  intro c d x _ _
  simp [Prod.mk_zero_zero]⟩⟩

noncomputable def jac (c : C) (z : Cn 2) := fderiv ℂ (A.value c g) z
noncomputable def vectors (W : Fin r → A.Motion) (c : C) (z : Cn 2) (i : Fin r) := (W i).w c z

theorem diff_cols (W : Fin r → A.Motion) (c : C) {z : Cn 2} (hz : z ∈ (A.chart c).target)
    (i : Fin 2 ⊕ Fin r) : DifferentiableAt ℂ (fun y => cols (A.jac c y) (A.vectors W c y) i) z := by
  have hm := (A.chart c).open_target.mem_nhds hz
  cases i with
  | inr j => exact ((W j).compat.1 c).differentiableAt hm
  | inl j =>
    have h : DifferentiableOn ℂ (A.value c g) (A.chart c).target := fun y hy =>
      (A.hol c y hy).self_of_nhds.differentiableWithinAt
    exact ((holomorphic_jacobian (A.chart c).open_target h).differentiableAt hm).clm_apply
      (differentiableAt_const _)

theorem transfer_solves (W : Fin r → A.Motion) (w : A.Motion) {c d : C} {x : X}
    (hc : x ∈ (A.chart c).source) (hd : x ∈ (A.chart d).source)
    (hi : Function.Injective (A.jac c (A.chart c x))) {a : Fin r → ℂ}
    (h : Solves (A.jac d (A.chart d x)) (A.vectors W d (A.chart d x)) a (w.w d (A.chart d x))) :
    Solves (A.jac c (A.chart c x)) (A.vectors W c (A.chart c x)) a (w.w c (A.chart c x)) := by
  let L := fderiv ℝ (A.move c d) (param g, A.chart c x)
  let K := L.comp (ContinuousLinearMap.inr ℝ (Fin k → ℝ) (Cn 2))
  let T := fderiv ℂ (A.change c d) (A.value d g (A.chart d x))
  let J := A.jac d (A.chart d x)
  let shift (m : A.Motion) := L (m.v,0)
  have hJ (u) : A.jac c (A.chart c x) u = T (J (K u)) := A.derivative_overlap hc hd u
  have hK : Function.Injective K := fun u v e => hi ((hJ u).trans ((congrArg (fun z => T (J z)) e).trans (hJ v).symm))
  have hm (m : A.Motion) : m.w c (A.chart c x) = T (m.w d (A.chart d x) + J (shift m)) :=
    m.compat.2 c d x hc hd
  obtain ⟨b,hb⟩ := h
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective.mp (show Function.Injective K.toLinearMap from hK))
    (b + shift w - ∑ i, a i • shift (W i))
  change K u = _ at hu
  change J b + ∑ i, a i • (W i).w d (A.chart d x) = _ at hb
  refine ⟨u,?_⟩
  rw [hJ,hu,hm w]
  simp only [vectors,hm,map_sub,map_add,map_sum,map_smul,smul_add,Finset.sum_add_distrib]
  rw [← hb,map_add,map_sum]
  simp only [map_smul]
  abel

theorem transfer_indep (W : Fin r → A.Motion) {c d : C} {x : X}
    (hc : x ∈ (A.chart c).source) (hd : x ∈ (A.chart d).source)
    (hi : Function.Injective (A.jac c (A.chart c x)))
    (h : Indep (A.jac c (A.chart c x)) (A.vectors W c (A.chart c x))) :
    Indep (A.jac d (A.chart d x)) (A.vectors W d (A.chart d x)) :=
  fun a ha => h a (A.transfer_solves W 0 hc hd hi ha)

end OMA.Mo372786.MovingAtlas

namespace OMA.Mo372786
open OMA.S_mo_372786 OMA.Mo372786.Normal Set Filter Topology Cylinder SourceChart
open scoped Manifold ContDiff
noncomputable def coverProj (z : Cn 2) : HopfSurface := by
  classical
  exact if h : z ≠ 0 then hopfProjection ⟨z,h⟩ else hopfProjection fixedHopfPoint

theorem coverProj_val (x : HopfCover) : coverProj x.val = hopfProjection x := dif_pos x.property

theorem coverProj_hol {z : Cn 2} (hz : z ≠ 0) :
    MDifferentiableAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) coverProj z := by
  apply (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val
    (U := hopfOpen) coverProj ⟨z,hz⟩).mpr
  change MDifferentiableAt 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn 2) (fun y : HopfCover => coverProj y.val) _
  rw [funext coverProj_val]
  exact isLocalDiffeomorph_hopfProjection.mdifferentiable (by decide) _

theorem coverProj_smul {z : Cn 2} (hz : z ≠ 0) (γ : HopfDeck) :
    hopfLinear γ z ≠ 0 ∧ coverProj (hopfLinear γ z) = coverProj z := by
  let x : HopfCover := ⟨z,hz⟩
  exact ⟨(γ • x).property, (coverProj_val (γ • x)).trans ((hopfProjection_smul γ x).trans
    (coverProj_val x).symm)⟩

theorem cover_bad_countable {I : Type} [Finite I] (D : BlowupData HopfSurface I) :
    {z : Cn 2 | ¬(z ≠ 0 ∧ coverProj z ∈ D.regular)}.Countable := by
  choose x hx using fun i => Quotient.mk_surjective (D.center i)
  let f (p : I × HopfDeck) := (p.2 • x p.1).val
  apply ((countable_range f).insert (0 : Cn 2)).mono
  intro z hz
  by_cases h : z = 0
  · exact Or.inl h
  have hn : coverProj z ∈ range D.center := not_not.mp (fun hh => hz ⟨h,hh⟩)
  obtain ⟨i,hi⟩ := hn
  let y : HopfCover := ⟨z,h⟩
  have he : hopfProjection y = hopfProjection (x i) := (coverProj_val y).symm.trans (hi.symm.trans (hx i).symm)
  obtain ⟨γ,hγ⟩ := (MulAction.orbitRel_apply (G := HopfDeck) (α := HopfCover)).mp (Quotient.exact he)
  exact Or.inr ⟨(i,γ),congrArg Subtype.val hγ⟩

namespace EmbeddingGraph
variable {n k r : ℕ} {d : BlowupData HopfSurface (Option (Fin k))} [d.Holomorphic]
  {M : Type} [TopologicalSpace M] [ChartedSpace (Cn n) M] [IsManifold 𝓘(ℂ, Cn n) ⊤ M]
  [CompactSpace M] [T2Space M] (g : EmbeddingGraph d n M)

noncomputable def basePair (x : HopfSurface) : SourceChart k × M := (base x,g.baseEvaluation x)

omit [d.Holomorphic] [IsManifold 𝓘(ℂ, Cn n) ⊤ M] [CompactSpace M] [T2Space M] in
theorem base_mem {x : HopfSurface} (hx : x ∈ (d.moving g.parameter).regular) :
    (d.moving g.parameter).ordinary x ∈ (g.window (g.basePair x)).source :=
  ⟨⟨hx,mem_chart_source (Cn 2) x⟩,mem_chart_source (Cn n) (g.baseEvaluation x)⟩

noncomputable def baseJac (x : HopfSurface) := g.movingAtlas.jac (g.basePair x) (chartAt (Cn 2) x x)
noncomputable def motionAt (w : g.movingAtlas.Motion) (x : HopfSurface) := w.w (g.basePair x) (chartAt (Cn 2) x x)

def Full (W : Fin r → g.movingAtlas.Motion) (x : HopfSurface) :=
  x ∈ (d.moving g.parameter).regular ∧ Indep (g.baseJac x) (fun i => g.motionAt (W i) x)

def MaximalFamily (W : Fin r → g.movingAtlas.Motion) :=
  ∀ x, g.Full W x → ∀ w, ∃ a, Solves (g.baseJac x) (fun i => g.motionAt (W i) x) a (g.motionAt w x)

/-- Maximize the number of motions independent modulo the tangent plane over all
ordinary points. The same motions then span at every point of independence. -/
theorem maximal_family : ∃ (r : ℕ) (W : Fin r → g.movingAtlas.Motion) (x : HopfSurface),
    g.Full W x ∧ g.MaximalFamily W := by
  classical
  let P (j : ℕ) := ∃ (V : Fin j → g.movingAtlas.Motion) (x : HopfSurface), g.Full V x
  have bound (j : ℕ) (hj : P j) : j ≤ n := by
    obtain ⟨V,x,hr,hi⟩ := hj
    have hinj : Function.Injective (g.baseJac x) := g.expression_immersion _ ((g.window _).map_source (g.base_mem hr))
    have hle := ((indep_iff hinj).mp hi).fintype_card_le_finrank
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,finrank_euclideanSpace_fin] at hle
    omega
  have hzero : P 0 := by
    let D := d.moving g.parameter
    let _ : Nonempty D.Space := ⟨D.ordinary (hopfProjection fixedHopfPoint)⟩
    obtain ⟨x,hx⟩ := D.dense_ordinary.nonempty
    exact ⟨0,D.down x,hx,empty_indep _ _⟩
  let s := Nat.findGreatest P n
  obtain ⟨W,x,hx⟩ := Nat.findGreatest_spec (Nat.zero_le n) hzero
  refine ⟨s,W,x,hx,?_⟩
  intro y hy w
  by_contra hw
  have he : P (s+1) := by
    refine ⟨Fin.cons w W,y,hy.1,?_⟩
    have heq : (fun i : Fin (s+1) => g.motionAt (Fin.cons (α := fun _ => g.movingAtlas.Motion) w W i) y) =
        Fin.cons (g.motionAt w y) (fun i => g.motionAt (W i) y) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [heq]
    exact hy.2.extend hw
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self s) (bound _ he) he

end EmbeddingGraph
end OMA.Mo372786

namespace OMA.Mo372786.EmbeddingGraph
open OMA.S_mo_372786 OMA.Mo372786.Normal Set Filter Topology Cylinder SourceChart
open scoped Manifold ContDiff
variable {n k r : ℕ} {d : BlowupData HopfSurface (Option (Fin k))} [d.Holomorphic]
  {M : Type} [TopologicalSpace M] [ChartedSpace (Cn n) M] [IsManifold 𝓘(ℂ, Cn n) ⊤ M]
  [CompactSpace M] [T2Space M] (g : EmbeddingGraph d n M)

theorem jac_inj {c : SourceChart k × M} {u : (d.moving g.parameter).Space}
    (hc : u ∈ (g.window c).source) : Function.Injective (g.movingAtlas.jac c (g.movingAtlas.chart c u)) :=
  g.expression_immersion c ((g.window c).map_source hc)

theorem full_iff (W : Fin r → g.movingAtlas.Motion) {x : HopfSurface}
    (hx : x ∈ (d.moving g.parameter).regular) {c : SourceChart k × M}
    (hc : (d.moving g.parameter).ordinary x ∈ (g.window c).source) :
    let z := g.window c ((d.moving g.parameter).ordinary x)
    g.Full W x ↔ Indep (g.movingAtlas.jac c z) (g.movingAtlas.vectors W c z) := by
  constructor
  · exact fun h => g.movingAtlas.transfer_indep W (x := (d.moving g.parameter).ordinary x) (c := g.basePair x) (d := c) (g.base_mem hx) hc
      (g.jac_inj (g.base_mem hx)) h.2
  · exact fun h => ⟨hx,g.movingAtlas.transfer_indep W (x := (d.moving g.parameter).ordinary x) (c := c) (d := g.basePair x) hc (g.base_mem hx)
      (g.jac_inj hc) h⟩

def fullLift (W : Fin r → g.movingAtlas.Motion) := {z : Cn 2 | z ≠ 0 ∧ g.Full W (coverProj z)}

theorem fullLift_nonempty {W : Fin r → g.movingAtlas.Motion} {x : HopfSurface} (hx : g.Full W x) :
    (g.fullLift W).Nonempty := by
  obtain ⟨y,hy⟩ := Quotient.mk_surjective x
  exact ⟨y.val,y.property,by rwa [coverProj_val,show hopfProjection y = x from hy]⟩

omit [IsManifold 𝓘(ℂ, Cn n) ⊤ M] [CompactSpace M] [T2Space M] in
theorem ordinary_near {z : Cn 2} (hz : z ≠ 0) (hr : coverProj z ∈ (d.moving g.parameter).regular)
    {c : SourceChart k × M} (hc : (d.moving g.parameter).ordinary (coverProj z) ∈ (g.window c).source) :
    ∀ᶠ y in 𝓝 z, y ≠ 0 ∧ coverProj y ∈ (d.moving g.parameter).regular ∧
      (d.moving g.parameter).ordinary (coverProj y) ∈ (g.window c).source := by
  let D := d.moving g.parameter
  have hp := (coverProj_hol hz).continuousAt
  have ho := (D.smooth_ordinary.continuousOn.continuousAt (D.open_regular.mem_nhds hr)).comp hp
  exact (eventually_ne_nhds hz).and ((hp.eventually (D.open_regular.mem_nhds hr)).and
    (ho.eventually ((g.window c).open_source.mem_nhds hc)))

theorem solved_cols (W : Fin r → g.movingAtlas.Motion) (w : g.movingAtlas.Motion)
    {a : Fin r → ℂ} {x : HopfSurface} (hx : x ∈ (d.moving g.parameter).regular)
    {c : SourceChart k × M} (hc : (d.moving g.parameter).ordinary x ∈ (g.window c).source)
    (ha : Solves (g.baseJac x) (fun j => g.motionAt (W j) x) a (g.motionAt w x)) :
    let t := g.window c ((d.moving g.parameter).ordinary x)
    ∃ b : Fin 2 ⊕ Fin r → ℂ, ∑ j, b j • cols (g.movingAtlas.jac c t) (g.movingAtlas.vectors W c t) j = w.w c t ∧
      ∀ i, b (.inr i) = a i := by
  have hs := g.movingAtlas.transfer_solves W w (x := (d.moving g.parameter).ordinary x)
    (a := a) (c := c) (d := g.basePair x) hc (g.base_mem hx) (g.jac_inj hc) ha
  exact hs.cols_eq

omit [IsManifold 𝓘(ℂ, Cn n) ⊤ M] [CompactSpace M] [T2Space M] in
theorem lifted_chart_hol {c : SourceChart k × M} {y : Cn 2} (hy : y ≠ 0)
    (hr : coverProj y ∈ (d.moving g.parameter).regular)
    (hc : (d.moving g.parameter).ordinary (coverProj y) ∈ (g.window c).source) :
    DifferentiableAt ℂ (fun z => g.window c ((d.moving g.parameter).ordinary (coverProj z))) y := by
  let D := d.moving g.parameter
  have ho := (D.smooth_ordinary.contMDiffAt (D.open_regular.mem_nhds hr)).mdifferentiableAt (by decide)
  have hm := mdifferentiableAt_atlas (I := 𝓘(ℂ, Cn 2)) (SourceChart.mem_atlas d g.parameter c.1)
    (show D.ordinary (coverProj y) ∈ (model d g.parameter c.1).source from hc.1)
  exact mdifferentiableAt_iff_differentiableAt.mp (hm.comp y (ho.comp y (coverProj_hol hy)))

theorem coefficient_slice (W : Fin r → g.movingAtlas.Motion) (w : g.movingAtlas.Motion)
    {a : HopfSurface → Fin r → ℂ} (ha : ∀ x, g.Full W x →
      Solves (g.baseJac x) (fun j => g.motionAt (W j) x) (a x) (g.motionAt w x)) (i : Fin r) :
    SliceData (g.fullLift W) {z : Cn 2 | ¬(z ≠ 0 ∧ coverProj z ∈ (d.moving g.parameter).regular)}
      (fun z => a (coverProj z) i) := by
  let D := d.moving g.parameter
  let A := g.movingAtlas
  refine sliceData_of_frames (U := g.fullLift W) (n := n) (.inr i : Fin 2 ⊕ Fin r) (cover_bad_countable D)
    (Set.disjoint_left.mpr fun _ h hn => hn ⟨h.1,h.2.1⟩) ?_
  intro z hz
  obtain ⟨hne,hr⟩ := not_not.mp hz
  let x := coverProj z
  let c := g.basePair x
  let t (y : Cn 2) := g.window c (D.ordinary (coverProj y))
  let v (y : Cn 2) := cols (A.jac c (t y)) (A.vectors W c (t y))
  refine ⟨v,w.w c ∘ t,?_⟩
  filter_upwards [g.ordinary_near (c := c) hne hr (g.base_mem hr)] with y hy
  obtain ⟨hy,hy',hc⟩ := hy
  have hc' : D.ordinary (coverProj y) ∈ (g.window c).source := hc
  have hm : t y ∈ (g.window c).target := (g.window c).map_source hc'
  have hj : Function.Injective (A.jac c (t y)) := g.jac_inj hc'
  have ht : DifferentiableAt ℂ t y := g.lifted_chart_hol hy hy' hc'
  refine ⟨fun j => (A.diff_cols W c hm j).comp y ht,
    ((w.compat.1 c).differentiableAt ((g.window c).open_target.mem_nhds hm)).comp y ht, ?_, ?_⟩
  · exact (and_iff_right hy).trans ((g.full_iff W hy' hc').trans (indep_iff hj))
  · intro hf
    obtain ⟨b,hb,he⟩ := g.solved_cols W w hy' hc' (ha _ hf.2)
    exact ⟨b,hb,he i⟩

end OMA.Mo372786.EmbeddingGraph

namespace OMA.Mo372786.EmbeddingGraph
open OMA.S_mo_372786 OMA.Mo372786.Normal Set Filter Topology Cylinder SourceChart
open scoped Manifold ContDiff
variable {n k r : ℕ} {d : BlowupData HopfSurface (Option (Fin k))} [d.Holomorphic]
  {M : Type} [TopologicalSpace M] [ChartedSpace (Cn n) M] [IsManifold 𝓘(ℂ, Cn n) ⊤ M]
  [CompactSpace M] [T2Space M] (g : EmbeddingGraph d n M)

theorem dense_fullLift {W : Fin r → g.movingAtlas.Motion} {x : HopfSurface} (hx : g.Full W x)
    (hm : g.MaximalFamily W) : Dense (g.fullLift W) := by
  classical
  cases r with
  | zero =>
    apply ((cover_bad_countable (d.moving g.parameter)).dense_compl ℂ).mono
    intro z hz
    obtain ⟨hne,hr⟩ := not_not.mp hz
    exact ⟨hne,hr,empty_indep _ _⟩
  | succ r =>
    choose! a ha using fun y hy => hm y hy 0
    exact (g.coefficient_slice W 0 ha 0).dense (g.fullLift_nonempty hx)

/-- The coefficients descend to the surface, so deck invariance forces constancy.
At the chosen point all coefficients vanish by independence. -/
theorem tangent_on_full {W : Fin r → g.movingAtlas.Motion} {x : HopfSurface} (hx : g.Full W x)
    (hm : g.MaximalFamily W) (w : g.movingAtlas.Motion) (hw : g.motionAt w x = 0) :
    ∀ y, g.Full W y → g.motionAt w y ∈ range (g.baseJac y) := by
  classical
  choose! a ha using fun y hy => hm y hy w
  have hzero : a x = 0 := hx.2 (a x) (hw ▸ ha x hx)
  intro y hy
  have heq : a y = a x := by
    funext i
    obtain ⟨c,hc⟩ := (g.coefficient_slice W w ha i).constant_of_orbit orbitUnique
      (g.fullLift_nonempty hx) (by
        intro u hu j
        obtain ⟨h₁,h₂⟩ := coverProj_smul hu.1 (hopfGenerator ^ j)
        exact ⟨⟨h₁,by rw [h₂]; exact hu.2⟩,by rw [h₂]⟩)
    have h (v) (hv : g.Full W v) : a v i = c := by
      obtain ⟨z,hz⟩ := Quotient.mk_surjective v
      have he : coverProj z.val = v := (coverProj_val z).trans hz
      exact he ▸ hc z.val ⟨z.property,by rwa [he]⟩
    exact (h y hy).trans (h x hx).symm
  obtain ⟨v,hv⟩ := ha y hy
  exact ⟨v,by simpa [heq,hzero] using hv⟩

theorem full_on_ordinary {W : Fin r → g.movingAtlas.Motion} (hd : Dense (g.fullLift W))
    {c : SourceChart k × M} {u : (d.moving g.parameter).Space} (hc : u ∈ (g.window c).source)
    {P : (d.moving g.parameter).Space → Prop} (hp : ∀ᶠ y in 𝓝 u, P y) :
    ∃ x, g.Full W x ∧ (d.moving g.parameter).ordinary x ∈ (g.window c).source ∧
      P ((d.moving g.parameter).ordinary x) := by
  let D := d.moving g.parameter
  have h₁ := mem_closure_iff_frequently.mp (D.dense_ordinary u)
  obtain ⟨y,hy,hyc,hpy⟩ := (h₁.and_eventually ((eventually_mem_set.mpr
    ((g.window c).open_source.mem_nhds hc)).and (eventually_eventually_nhds.mpr hp))).exists
  have hr : D.down y ∈ D.regular := hy
  obtain ⟨z,hz⟩ := Quotient.mk_surjective (D.down y)
  have he : coverProj z.val = D.down y := (coverProj_val z).trans hz
  have hy' : D.ordinary (coverProj z.val) = y := (congrArg D.ordinary he).trans (D.ordinary_down hr)
  have hcont : ContinuousAt (D.ordinary ∘ coverProj) z.val :=
    (D.smooth_ordinary.continuousOn.continuousAt (D.open_regular.mem_nhds (he.symm ▸ hr))).comp
      (coverProj_hol z.property).continuousAt
  have hp' : ∀ᶠ t in 𝓝 y, P t := hpy
  obtain ⟨v,hv,hvc,hvp⟩ := ((mem_closure_iff_frequently.mp (hd z.val)).and_eventually
    (hcont.eventually (show ∀ᶠ a in 𝓝 (D.ordinary (coverProj z.val)), a ∈ (g.window c).source ∧ P a by
      rw [hy']
      exact (eventually_mem_set.mpr ((g.window c).open_source.mem_nhds hyc)).and hp'))).exists
  exact ⟨coverProj v,hv.2,hvc,hvp⟩

theorem tangential_of_dense {W : Fin r → g.movingAtlas.Motion} (hd : Dense (g.fullLift W))
    (w : g.movingAtlas.Motion) (ht : ∀ y, g.Full W y → g.motionAt w y ∈ range (g.baseJac y)) :
    g.Tangential w.w := by
  intro c z hz
  let A := g.movingAtlas
  let V : Fin 1 → A.Motion := fun _ => w
  let e := g.window c
  by_contra h
  have hi : Indep (A.jac c z) (A.vectors V c z) := nonTangent_iff.mp h
  have ho := frame_open (.inl 0 : Fin 2 ⊕ Fin 1) (v := fun t => cols (A.jac c t) (A.vectors V c t))
    (A.diff_cols V c hz) ((indep_iff (g.expression_immersion c hz)).mp hi)
  have hu := e.map_target hz
  have he : Tendsto e (𝓝 (e.symm z)) (𝓝 z) := by
    simpa only [e.right_inv hz] using (e.continuousAt hu).tendsto
  obtain ⟨x,hx,hc,hv⟩ := g.full_on_ordinary hd (c := c) hu (he.eventually ho)
  have hf := (g.full_iff V hx.1 hc).mpr ((indep_iff (g.jac_inj hc)).mpr hv)
  exact nonTangent_iff.mpr hf.2 (ht x hx)

theorem normal_evaluation : g.NormalEvaluation := by
  obtain ⟨r,W,x,hx,hm⟩ := g.maximal_family
  refine ⟨x,hx.1,?_⟩
  intro v w hw hz
  let m : g.movingAtlas.Motion := ⟨v,w,hw⟩
  exact g.tangential_of_dense (g.dense_fullLift hx hm) m (g.tangent_on_full hx hm m hz)

end OMA.Mo372786.EmbeddingGraph

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372786.main) := by
  apply OMA.Mo372786.disproof_of_normal
  intro n M _ _ _ _ _ d _ _ g
  exact g.normal_evaluation

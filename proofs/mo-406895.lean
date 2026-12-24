import OMAStatements.S_mo_406895

/-
Crux. Let T = (ℝ/ℤ) × (ℝ/2ℤ), and let q : ℝ² → T be coordinatewise
reduction. The inverses to q on the open rectangle (-1/2,1/2) × (-1,1)
and their translates give smooth charts. The Euclidean inner product
defines a smooth tensor g in these charts, and for every x = (x₁,x₂)
and y = (y₁,y₂) in T the intrinsic distance of g is
sqrt(dist(x₁,y₁)^2 + dist(x₂,y₂)^2), using the quotient circle distances.
For every x and y in T, translation by y - x preserves g and sends x to y.

The short antipode of each x is the unique point at distance 1/2 from x
with two distinct midpoints with x. Subtracting the squared distances to x
and its short antipode recovers the first coordinate distance.
Python checked 62,400 midpoint, antipode and minimizing lift identities.
-/

noncomputable section

namespace OMA.RectangularTorus

open OMA.S_mo_406895
open Set Function Filter Bundle Manifold Topology
open scoped ContDiff Manifold ENNReal NNReal Topology

private abbrev A := AddCircle (1 : ℝ)
private abbrev B := AddCircle (2 : ℝ)
universe u
private abbrev T := ULift.{u} (A × B)
private abbrev E := Model 2

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
local instance : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

private instance torConnected : ConnectedSpace T :=
  Homeomorph.ulift.connectedSpace_iff.mpr inferInstance

private instance torSecondCountable : SecondCountableTopology T :=
  Homeomorph.ulift.secondCountableTopology

private def coordinates : E ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv

private def quotientMap : E →+ T where
  toFun v := ⟨(coordinates v).1, (coordinates v).2⟩
  map_zero' := by
    apply ULift.down_injective
    simp
  map_add' x y := by
    apply ULift.down_injective
    simp

private theorem quotientMap_cont : Continuous quotientMap :=
  Homeomorph.ulift.symm.continuous.comp
    (((AddCircle.continuous_mk' (1 : ℝ)).comp coordinates.continuous.fst).prodMk
      ((AddCircle.continuous_mk' (2 : ℝ)).comp coordinates.continuous.snd))

private theorem quotientMap_surj : Surjective quotientMap := by
  rintro ⟨⟨x, y⟩⟩
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      exact ⟨coordinates.symm (x, y), by simp [quotientMap]⟩

private def baseChart : OpenPartialHomeomorph T E :=
  Homeomorph.ulift.transOpenPartialHomeomorph
    ((((AddCircle.openPartialHomeomorphCoe (1 : ℝ) (-(1 / 2 : ℝ))).prod
      (AddCircle.openPartialHomeomorphCoe (2 : ℝ) (-1 : ℝ))).symm).transHomeomorph
      coordinates.symm.toHomeomorph)

private theorem baseChart_symm (v : E) : baseChart.symm v = quotientMap v := rfl

private theorem zero_mem_base_target : (0 : E) ∈ baseChart.{u}.target := by
  change coordinates (0 : E) ∈ Ioo (-(1 / 2 : ℝ)) (-(1 / 2) + 1) ×ˢ
    Ioo (-1 : ℝ) (-1 + 2)
  rw [map_zero]
  norm_num [Set.mem_prod, Set.mem_Ioo]

private def torChart (x : T) : OpenPartialHomeomorph T E :=
  (Homeomorph.addRight (-x)).transOpenPartialHomeomorph baseChart

private theorem torChart_symm (x : T) (v : E) :
    (torChart x).symm v = quotientMap v + x := by
  change baseChart.symm v + -(-x) = _
  rw [baseChart_symm, neg_neg]

private theorem torChart_target (x : T.{u}) : (torChart x).target = baseChart.{u}.target := by
  simp [torChart, Homeomorph.transOpenPartialHomeomorph_eq_trans]

private theorem torChart_source (x : T.{u}) : x ∈ (torChart x).source := by
  have h := (torChart x).map_target (show (0 : E) ∈ (torChart x).target by
    rw [torChart_target]; exact zero_mem_base_target.{u})
  rwa [torChart_symm, map_zero, zero_add] at h

private instance torCharted : ChartedSpace E T where
  atlas := range torChart
  chartAt := torChart
  mem_chart_source := torChart_source
  chart_mem_atlas x := mem_range_self x

private theorem torChart_eventually (x : T) (u : E)
    (h : quotientMap u ∈ (torChart x).source) :
    (fun v => torChart x (quotientMap v)) =ᶠ[𝓝 u]
      (fun v => v - u + torChart x (quotientMap u)) := by
  have htarget := (torChart x).map_source h
  have hcont : Continuous (fun v : E => v - u + torChart x (quotientMap u)) :=
    (continuous_id.sub continuous_const).add continuous_const
  have hh : ∀ᶠ v in 𝓝 u, v - u + torChart x (quotientMap u) ∈ (torChart x).target := by
    apply hcont.continuousAt (IsOpen.mem_nhds (torChart x).open_target _)
    simpa using htarget
  have hu := (torChart x).left_inv h
  rw [torChart_symm] at hu
  filter_upwards [hh] with v hv
  have hv' := (torChart x).right_inv hv
  rw [torChart_symm, map_add, map_sub, add_assoc, hu, sub_add_cancel] at hv'
  exact hv'

private theorem chartChange_eventually (a b : T) (u : E)
    (h : (torChart a).symm u ∈ (torChart b).source) :
    (fun v => torChart b ((torChart a).symm v)) =ᶠ[𝓝 u]
      (fun v => v - u + torChart b ((torChart a).symm u)) := by
  obtain ⟨w, hw⟩ := quotientMap_surj a
  have hh : quotientMap (u + w) ∈ (torChart b).source := by
    simpa only [map_add, hw, torChart_symm] using h
  have heq := (torChart_eventually b (u + w) hh).comp_tendsto
    ((continuous_id.add (continuous_const : Continuous (fun _ : E => w))).continuousAt :
      Tendsto (fun v : E => v + w) (𝓝 u) (𝓝 (u + w)))
  filter_upwards [heq] with v hv
  change torChart b (quotientMap (v + w)) =
    v + w - (u + w) + torChart b (quotientMap (u + w)) at hv
  simpa only [Function.comp_apply, map_add, hw, add_sub_add_right_eq_sub, torChart_symm] using hv

private instance torManifold : IsManifold 𝓘(ℝ, E) ∞ T := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ u hu
  have h : (torChart a).symm u ∈ (torChart b).source := hu.1.2
  have hc : ContDiffAt ℝ ∞ (fun v : E => v - u + torChart b ((torChart a).symm u)) u :=
    (contDiffAt_id.sub contDiffAt_const).add contDiffAt_const
  exact (hc.congr_of_eventuallyEq (chartChange_eventually a b u h)).contDiffWithinAt

private theorem fderiv_translation_germ {f : E → E} {u c : E}
    (h : f =ᶠ[𝓝 u] (fun v => v - u + c)) :
    fderiv ℝ f u = ContinuousLinearMap.id ℝ E := by
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) u).sub_const u).add_const c)
  exact (hd.congr_of_eventuallyEq h).fderiv

private theorem coordChange_id (x z y : T) (hy : y ∈ (torChart x).source)
    (hz : y ∈ (torChart z).source) :
    (tangentBundleCore 𝓘(ℝ, E) T).coordChange (achart E x) (achart E z) y =
      ContinuousLinearMap.id ℝ E := by
  rw [tangentBundleCore_coordChange_achart]
  simp only [mfld_simps, fderivWithin_univ]
  apply fderiv_translation_germ
  apply chartChange_eventually
  change (torChart x).symm (torChart x y) ∈ (torChart z).source
  rwa [(torChart x).left_inv hy]

private def flatInner (x : T) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
  innerSL ℝ (E := E)

set_option maxHeartbeats 650000 in
private def flatTensor : SmoothMetric 2 T where
  inner := flatInner
  symm _ := (riemannianMetricVectorSpace E).symm (0 : E)
  pos _ := (riemannianMetricVectorSpace E).pos (0 : E)
  isVonNBounded _ := (riemannianMetricVectorSpace E).isVonNBounded (0 : E)
  contMDiff := by
    intro x
    refine (contMDiffAt_section (IB := 𝓘(ℝ, E)) (s := flatInner) x).2 ?_
    let ip : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ (E := E)
    have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (fun _ : T => ip) x :=
      contMDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [(torChart x).open_source.mem_nhds (torChart_source x)] with y hy
    rw [hom_trivializationAt_apply]
    ext v w
    have ht := TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ, E))
      (b₀ := x) (b := y) hy
    rw [coordChange_id x y y hy (torChart_source y)] at ht
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply, ht, ip, flatInner]
    change (trivializationAt (E →L[ℝ] ℝ)
      (fun y : T => TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) x).continuousLinearMapAt ℝ y
        ((innerSL ℝ) v) w = (innerSL ℝ) v w
    erw [Trivialization.continuousLinearMapAt_apply_of_mem]
    · simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, ht]
      rfl
    · rw [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
      change y ∈ (torChart x).source ∩ (Set.univ : Set T)
      exact ⟨hy, mem_univ y⟩

private def compatibleMetric {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    [CompactSpace X] (e : X ≃ₜ Y) : CompleteCompatibleMetric X := by
  let m := e.isEmbedding.comapMetricSpace e
  exact ⟨m, rfl, @complete_of_compact X m.toUniformSpace inferInstance⟩

private def rect : CompleteCompatibleMetric T :=
  compatibleMetric (Homeomorph.ulift.trans (WithLp.homeomorphProd 2 A B).symm)

private theorem rect_dist (x y : T) :
    rect.metric.dist x y = Real.sqrt (dist x.down.1 y.down.1 ^ 2 + dist x.down.2 y.down.2 ^ 2) := by
  exact WithLp.prod_dist_eq_of_L2 (WithLp.toLp 2 x.down) (WithLp.toLp 2 y.down)

private theorem rect_dist_nonneg (x y : T) : 0 ≤ rect.metric.dist x y := by
  rw [rect_dist]
  exact Real.sqrt_nonneg _

private theorem rect_dist_sq (x y : T) :
    rect.metric.dist x y ^ 2 = dist x.down.1 y.down.1 ^ 2 + dist x.down.2 y.down.2 ^ 2 := by
  rw [rect_dist, Real.sq_sqrt (by positivity)]

private theorem circle_min_rep {p : ℝ} (x : AddCircle p) :
    ∃ v : ℝ, (v : AddCircle p) = x ∧ |v| = ‖x‖ := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    refine ⟨r - round (p⁻¹ * r) * p, ?_, (AddCircle.norm_eq (p := p)).symm⟩
    rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, sub_zero]

private theorem coordinate_dist_sq (x y : E) :
    dist x y ^ 2 = ((coordinates x).1 - (coordinates y).1) ^ 2 +
      ((coordinates x).2 - (coordinates y).2) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private theorem circle_dist_coe_le {p : ℝ} (x y : ℝ) :
    dist (x : AddCircle p) (y : AddCircle p) ≤ |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

private theorem quotient_dist_le (x y : E) :
    rect.metric.dist (quotientMap.{u} x) (quotientMap.{u} y) ≤ dist x y := by
  apply (sq_le_sq₀ (rect_dist_nonneg _ _) dist_nonneg).1
  rw [rect_dist_sq, coordinate_dist_sq]
  exact add_le_add
    ((sq_le_sq₀ dist_nonneg (abs_nonneg _)).2 (circle_dist_coe_le (p := 1) _ _) |>.trans_eq (sq_abs _))
    ((sq_le_sq₀ dist_nonneg (abs_nonneg _)).2 (circle_dist_coe_le (p := 2) _ _) |>.trans_eq (sq_abs _))

private theorem quotient_min_lift (x y : T) :
    ∃ a b : E, quotientMap a = x ∧ quotientMap b = y ∧ dist a b = rect.metric.dist x y := by
  obtain ⟨a, ha⟩ := quotientMap_surj x
  obtain ⟨r, hr, hrn⟩ := circle_min_rep (y.down.1 - x.down.1)
  obtain ⟨s, hs, hsn⟩ := circle_min_rep (y.down.2 - x.down.2)
  let v := coordinates.symm (r, s)
  have hv : quotientMap v = y - x := by
    apply ULift.down_injective
    change (((coordinates v).1 : A), ((coordinates v).2 : B)) =
      (y.down.1 - x.down.1, y.down.2 - x.down.2)
    simp [v, hr, hs]
  refine ⟨a, a + v, ha, ?_, ?_⟩
  · rw [map_add, ha, hv]
    abel
  · apply (sq_eq_sq₀ dist_nonneg (rect_dist_nonneg _ _)).mp
    rw [coordinate_dist_sq, rect_dist_sq]
    simp only [map_add, Prod.fst_add, Prod.snd_add, v, ContinuousLinearEquiv.apply_symm_apply]
    rw [show (coordinates a).1 - ((coordinates a).1 + r) = -r by ring,
      show (coordinates a).2 - ((coordinates a).2 + s) = -s by ring, neg_sq, neg_sq,
      ← sq_abs r, ← sq_abs s, hrn, hsn, ← dist_eq_norm, ← dist_eq_norm, dist_comm y.down.1,
      dist_comm y.down.2]

private theorem quotientMap_smooth :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (quotientMap.{u} : E → T.{u}) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨quotientMap_cont.continuousAt, ?_⟩
  simp only [mfld_simps, contDiffWithinAt_univ]
  have hc : ContDiffAt ℝ ∞
      (fun v : E => v - p + torChart (quotientMap.{u} p) (quotientMap.{u} p)) p :=
    (contDiffAt_id.sub contDiffAt_const).add contDiffAt_const
  exact hc.congr_of_eventuallyEq
    (torChart_eventually (quotientMap p) p (torChart_source (quotientMap p)))

private theorem quotientMap_derivative (p : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (quotientMap.{u} : E → T.{u}) p =
      ContinuousLinearMap.id ℝ E := by
  apply HasMFDerivAt.mfderiv
  refine ⟨quotientMap_cont.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, mfld_simps]
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) p).sub_const p).add_const
    (torChart (quotientMap.{u} p) (quotientMap.{u} p)))
  exact (hd.congr_of_eventuallyEq
    (torChart_eventually (quotientMap p) p (torChart_source (quotientMap p)))).hasFDerivWithinAt

private theorem path_lift (γ : C(unitInterval, T)) :
    ∃ η : C(unitInterval, E), ∀ t, quotientMap (η t) = γ t := by
  let γ₁ : C(unitInterval, A) := ⟨fun t => (γ t).down.1,
    (Homeomorph.ulift.continuous.comp γ.continuous).fst⟩
  let γ₂ : C(unitInterval, B) := ⟨fun t => (γ t).down.2,
    (Homeomorph.ulift.continuous.comp γ.continuous).snd⟩
  obtain ⟨v, hv⟩ := quotientMap_surj (γ 0)
  have h₁ : γ₁ 0 = ((coordinates v).1 : A) :=
    (congrArg (fun t : T => t.down.1) hv).symm
  have h₂ : γ₂ 0 = ((coordinates v).2 : B) :=
    (congrArg (fun t : T => t.down.2) hv).symm
  let c₁ := AddCircle.isCoveringMap_coe (1 : ℝ)
  let c₂ := AddCircle.isCoveringMap_coe (2 : ℝ)
  let η₁ := c₁.liftPath γ₁ _ h₁
  let η₂ := c₂.liftPath γ₂ _ h₂
  refine ⟨⟨fun t => coordinates.symm (η₁ t, η₂ t),
    coordinates.symm.continuous.comp (η₁.continuous.prodMk η₂.continuous)⟩, fun t => ?_⟩
  apply ULift.down_injective
  change (((coordinates (coordinates.symm (η₁ t, η₂ t))).1 : A),
    ((coordinates (coordinates.symm (η₁ t, η₂ t))).2 : B)) = (γ t).down
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext (congr_fun (c₁.liftPath_lifts γ₁ _ h₁) t)
    (congr_fun (c₂.liftPath_lifts γ₂ _ h₂) t)

private theorem path_lift_smooth {γ : unitInterval → T} {η : C(unitInterval, E)}
    (hγ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) 1 γ) (hη : ∀ t, quotientMap (η t) = γ t) :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) 1 η := by
  intro t
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (torChart (γ t)) (γ t) :=
    contMDiffAt_extChartAt
  have hm := ((hc.comp t (hγ t)).sub (contMDiffAt_const (c := torChart (γ t) (γ t)))).add
    (contMDiffAt_const (c := η t))
  apply hm.congr_of_eventuallyEq
  have hs : quotientMap (η t) ∈ (torChart (γ t)).source := by
    rw [hη]
    exact torChart_source (γ t)
  have he := (torChart_eventually (γ t) (η t) hs).comp_tendsto η.continuous.continuousAt
  filter_upwards [he] with s h
  change torChart (γ t) (quotientMap (η s)) = η s - η t +
    torChart (γ t) (quotientMap (η t)) at h
  rw [hη, hη] at h
  change η s = torChart (γ t) (γ s) - torChart (γ t) (γ t) + η t
  rw [h]
  abel

section

open MeasureTheory

local instance flatRiemannian :
    RiemannianBundle (TangentSpace 𝓘(ℝ, E) : T → Type _) :=
  ⟨flatTensor.toRiemannianMetric⟩

set_option maxHeartbeats 650000 in
private theorem flat_enorm (x : T) (v : TangentSpace 𝓘(ℝ, E) x) :
    ‖v‖ₑ = ‖(show E from v)‖ₑ := by
  have hv : ‖v‖ = ‖(show E from v)‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    rfl
  calc
    ‖v‖ₑ = ENNReal.ofReal ‖v‖ := (ofReal_norm v).symm
    _ = ENNReal.ofReal ‖(show E from v)‖ := congrArg ENNReal.ofReal hv
    _ = ‖(show E from v)‖ₑ := ofReal_norm (show E from v)

set_option maxHeartbeats 650000 in
private theorem quotient_length (η : ℝ → E)
    (hη : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 η (Icc 0 1)) :
    pathELength 𝓘(ℝ, E) (quotientMap.{u} ∘ η) 0 1 =
      pathELength 𝓘(ℝ, E) η 0 1 := by
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, pathELength_eq_lintegral_mfderivWithin_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hq : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) quotientMap.{u} (η t) :=
    (quotientMap_smooth (η t)).mdifferentiableAt (by simp)
  have hd := (hη t ht).mdifferentiableWithinAt (by simp)
  have he := mfderiv_comp_mfderivWithin t hq hd
    ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)
  dsimp only
  rw [he, quotientMap_derivative]
  exact (flat_enorm _ _).trans (enorm_tangentSpace_vectorSpace (F := E)).symm

private theorem rect_edist (x y : T) :
    rect.metric.edist x y = ENNReal.ofReal (rect.metric.dist x y) :=
  @edist_dist _ rect.metric.toPseudoMetricSpace x y

set_option maxHeartbeats 800000 in
private theorem rect_induced : IsInducedDistance (n := 2) flatTensor rect := by
  change ∀ x y : T, rect.metric.edist x y = riemannianEDist 𝓘(ℝ, E) x y
  intro x y
  apply le_antisymm
  · simp only [riemannianEDist, le_iInf_iff]
    intro γ hγ
    obtain ⟨η, hη⟩ := path_lift γ.toContinuousMap
    have hd : ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) 1 η := path_lift_smooth hγ hη
    let α : ℝ → E := η ∘ projIcc 0 1 zero_le_one
    have ha : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 α (Icc 0 1) :=
      hd.comp_contMDiffOn contMDiffOn_projIcc
    have he : (quotientMap ∘ α) = (γ ∘ projIcc 0 1 zero_le_one) :=
      funext fun t => hη _
    have h₀ : quotientMap (η 0) = x := (hη 0).trans γ.source
    have h₁ : quotientMap (η 1) = y := (hη 1).trans γ.target
    have hle := quotient_dist_le (η 0) (η 1)
    rw [h₀, h₁] at hle
    rw [lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc, ← he, quotient_length α ha]
    calc
      rect.metric.edist x y ≤ edist (η 0) (η 1) := by
        rw [rect_edist, edist_dist]
        exact ENNReal.ofReal_le_ofReal hle
      _ = riemannianEDist 𝓘(ℝ, E) (η 0) (η 1) := IsRiemannianManifold.out _ _
      _ ≤ pathELength 𝓘(ℝ, E) α 0 1 :=
        riemannianEDist_le_pathELength ha (by simp [α]) (by simp [α]) zero_le_one
  · obtain ⟨a, b, ha, hb, hab⟩ := quotient_min_lift x y
    let γ := ContinuousAffineMap.lineMap (R := ℝ) a b
    have hd : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.mpr γ.contDiff.contDiffOn
    calc
      riemannianEDist 𝓘(ℝ, E) x y ≤ pathELength 𝓘(ℝ, E) (quotientMap ∘ γ) 0 1 :=
        riemannianEDist_le_pathELength
          ((quotientMap_smooth.of_le (by norm_num)).comp_contMDiffOn hd)
          (by simpa [γ, ContinuousAffineMap.coe_lineMap_eq] using ha)
          (by simpa [γ, ContinuousAffineMap.coe_lineMap_eq] using hb) zero_le_one
      _ = pathELength 𝓘(ℝ, E) γ 0 1 := quotient_length γ hd
      _ = edist a b := by
        rw [pathELength_eq_lintegral_mfderivWithin_Icc]
        simp only [mfderivWithin_eq_fderivWithin, enorm_tangentSpace_vectorSpace]
        exact lintegral_fderiv_lineMap_eq_edist
      _ = rect.metric.edist x y := by rw [rect_edist, edist_dist, hab]

end

private theorem translation_chart (k p : T) :
    (fun v => torChart (p + k) ((torChart p).symm v + k)) =ᶠ[𝓝 (torChart p p)] id := by
  filter_upwards [(torChart p).open_target.mem_nhds
    ((torChart p).map_source (torChart_source p))] with v hv
  have hv' : v ∈ (torChart (p + k)).target := by simpa only [torChart_target] using hv
  simpa only [torChart_symm, add_assoc, id_eq] using (torChart (p + k)).right_inv hv'

private theorem translation_smooth (k : T) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun p : T => p + k) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(continuous_id.add continuous_const).continuousAt, ?_⟩
  simp only [mfld_simps, contDiffWithinAt_univ]
  exact contDiffAt_id.congr_of_eventuallyEq (translation_chart k p)

private theorem translation_derivative (k p : T) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : T => z + k) p = ContinuousLinearMap.id ℝ E := by
  apply HasMFDerivAt.mfderiv
  refine ⟨(continuous_id.add continuous_const).continuousAt, ?_⟩
  simp only [writtenInExtChartAt, mfld_simps]
  exact ((hasFDerivAt_id (𝕜 := ℝ) (torChart p p)).congr_of_eventuallyEq
    (translation_chart k p)).hasFDerivWithinAt

private theorem flatTensor_homogeneous : IsHomogeneousMetric (n := 2) flatTensor := by
  intro x y
  let k := y - x
  let f : T ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ T :=
    { (Homeomorph.addRight k).toEquiv with
      contMDiff_toFun := translation_smooth k
      contMDiff_invFun := translation_smooth (-k) }
  refine ⟨f, ?_, fun p v w => ?_⟩
  · change x + (y - x) = y
    abel
  · change (innerSL ℝ (E := E)) _ _ = (innerSL ℝ (E := E)) _ _
    have h :
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f p = ContinuousLinearMap.id ℝ E :=
      translation_derivative k p
    rw [h]
    rfl

private def normalize : B ≃ₜ A :=
  AddCircle.homeomorphAddCircle 2 1 (by norm_num) (by norm_num)

private def squareCoordinates : T ≃ₜ A × A :=
  Homeomorph.ulift.trans ((Homeomorph.refl A).prodCongr normalize)

private def square : CompleteCompatibleMetric T := compatibleMetric squareCoordinates

private theorem normalize_dist (x y : B) :
    dist (normalize x) (normalize y) = dist x y / 2 := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    induction y using QuotientAddGroup.induction_on with
    | H s =>
      have h (q : ℝ) (hq : (1 / 2 : ℝ) * 2 = q) :
          ‖((↑((1 / 2 : ℝ) * (r - s))) : AddCircle q)‖ =
            |(1 / 2 : ℝ)| * ‖((↑(r - s)) : B)‖ := by
        subst q
        exact AddCircle.norm_coe_mul 2 (r - s) (1 / 2)
      simp only [normalize, AddCircle.homeomorphAddCircle_apply_mk, mul_one, dist_eq_norm,
        ← AddCircle.coe_sub]
      rw [show r * (2 : ℝ)⁻¹ - s * (2 : ℝ)⁻¹ = (1 / 2) * (r - s) by ring,
        h 1 (by norm_num), abs_of_nonneg (by norm_num)]
      ring

private theorem square_dist (x y : T) :
    square.metric.dist x y = max (dist x.down.1 y.down.1) (dist x.down.2 y.down.2 / 2) := by
  change max (dist x.down.1 y.down.1) (dist (normalize x.down.2) (normalize y.down.2)) = _
  rw [normalize_dist]

private def swapHomeomorph : T.{u} ≃ₜ T.{u} :=
  squareCoordinates.{u}.trans ((Homeomorph.prodComm A A).trans squareCoordinates.{u}.symm)

private def swapSquare : isometries square.{u} := by
  refine ⟨swapHomeomorph.{u}, fun x y => ?_⟩
  change dist (squareCoordinates.{u} (swapHomeomorph x)) (squareCoordinates.{u} (swapHomeomorph y)) =
    dist (squareCoordinates.{u} x) (squareCoordinates.{u} y)
  simp [swapHomeomorph, Prod.dist_eq, max_comm]

private theorem circle_id_not_homotopic_const (a : A) :
    ¬ (ContinuousMap.id A).Homotopic (ContinuousMap.const A a) := by
  rintro ⟨H⟩
  let e : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let p : C(ℝ, A) := ⟨fun x => (x : A), AddCircle.continuous_mk' 1⟩
  let F := H.compContinuousMap (p.comp e)
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have h₀ (t : unitInterval) : F (0, t) = p (e t) := by simp [F]
  let L := cov.liftHomotopy F.toContinuousMap e h₀
  have hL (s t : unitInterval) : p (L (s, t)) = F (s, t) :=
    congr_fun (cov.liftHomotopy_lifts F.toContinuousMap e h₀) (s, t)
  have hL₀ (t : unitInterval) : L (0, t) = (t : ℝ) :=
    cov.liftHomotopy_zero F.toContinuousMap e h₀ t
  have hF₁ (t : unitInterval) : F (1, t) = a := by simp [F]
  have heq (s : unitInterval) : F (s, 1) = F (s, 0) := by
    change H (s, p 1) = H (s, p 0)
    have hp : p 1 = p 0 := by
      change ((1 : ℝ) : A) = ((0 : ℝ) : A)
      simp
    rw [hp]
  let δ : unitInterval → ℝ := fun s => L (s, 1) - L (s, 0)
  have hδ : Continuous δ := (L.continuous.comp (continuous_id.prodMk continuous_const)).sub
    (L.continuous.comp (continuous_id.prodMk continuous_const))
  have hδp (s : unitInterval) : p (δ s) = 0 := by
    change ((↑(L (s, 1) - L (s, 0))) : A) = 0
    rw [AddCircle.coe_sub, show ((L (s, 1) : ℝ) : A) = F (s, 1) from hL s 1,
      show ((L (s, 0) : ℝ) : A) = F (s, 0) from hL s 0, heq, sub_self]
  have hδeq : δ 0 = δ 1 :=
    cov.const_of_comp hδ (fun s t => (hδp s).trans (hδp t).symm) 0 1
  have hδ₀ : δ 0 = 1 := by simp [δ, hL₀]
  have h₁ : L (1, 1) = L (1, 0) :=
    cov.const_of_comp (L.continuous.comp (continuous_const.prodMk continuous_id))
      (fun s t => ((hL 1 s).trans (hF₁ s)).trans ((hL 1 t).trans (hF₁ t)).symm) 1 0
  have hδ₁ : δ 1 = 0 := sub_eq_zero.mpr h₁
  exact one_ne_zero (hδ₀.symm.trans (hδeq.trans hδ₁))

private def IsCircleMid {p : ℝ} (x y z : AddCircle p) : Prop :=
  dist x z = dist x y / 2 ∧ dist z y = dist x y / 2

private theorem circle_mid_rep {p : ℝ} {x y z : AddCircle p} (hz : IsCircleMid x y z) :
    ∃ r : ℝ, (r : AddCircle p) = z - x ∧
      ((2 * r : ℝ) : AddCircle p) = y - x ∧ |2 * r| = dist x y := by
  obtain ⟨r, hr, hrn⟩ := circle_min_rep (z - x)
  obtain ⟨s, hs, hsn⟩ := circle_min_rep (y - z)
  have ha : |r| = dist x y / 2 := by
    rw [hrn, ← dist_eq_norm, dist_comm]
    exact hz.1
  have hb : |s| = dist x y / 2 := by
    rw [hsn, ← dist_eq_norm, dist_comm]
    exact hz.2
  have hq : ((r + s : ℝ) : AddCircle p) = y - x := by
    rw [AddCircle.coe_add, hr, hs]
    abel
  have hd : dist x y ≤ |r + s| := by
    have hc := circle_dist_coe_le (p := p) (r + s) 0
    rw [sub_zero, dist_eq_norm, AddCircle.coe_zero, sub_zero, hq, ← dist_eq_norm, dist_comm] at hc
    exact hc
  have hi : |r + s| = |r| + |s| :=
    le_antisymm (abs_add_le _ _) (by linarith only [hd, ha, hb])
  have he : r = s := by
    have h := ha.trans hb.symm
    rcases abs_cases r with ⟨hr', _⟩ | ⟨hr', _⟩ <;>
      rcases abs_cases s with ⟨hs', _⟩ | ⟨hs', _⟩ <;> rw [hr', hs'] at h
    · linarith only [h]
    · have hz' : r + s = 0 := by linarith only [h]
      rw [hz', abs_zero, hr', hs'] at hi
      linarith only [h, hi]
    · have hz' : r + s = 0 := by linarith only [h]
      rw [hz', abs_zero, hr', hs'] at hi
      linarith only [h, hi]
    · linarith only [h]
  refine ⟨r, hr, ?_, ?_⟩
  · simpa only [← he, two_mul] using hq
  · rw [← he, ← two_mul] at hi
    linarith only [hi, ha]

private theorem circle_mid_unique {p : ℝ} {x y z w : AddCircle p}
    (hxy : dist x y < p / 2) (hz : IsCircleMid x y z) (hw : IsCircleMid x y w) : z = w := by
  let _ : Fact (0 < p) := ⟨by linarith only [dist_nonneg (x := x) (y := y), hxy]⟩
  obtain ⟨r, hr, hrq, hrn⟩ := circle_mid_rep hz
  obtain ⟨s, hs, hsq, hsn⟩ := circle_mid_rep hw
  have inside (v : ℝ) (hv : |v| = dist x y) : v ∈ Ico (-(p / 2)) (-(p / 2) + p) := by
    have hb := abs_lt.mp (hv ▸ hxy : |v| < p / 2)
    exact ⟨hb.1.le, by linarith only [hb.2]⟩
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (inside (2 * r) hrn) (inside (2 * s) hsn)).mp (hrq.trans hsq.symm)
  have he : r = s := by linarith only [h]
  have hsub : z - x = w - x := by rw [← hr, ← hs, he]
  simpa only [sub_add_cancel] using congrArg (· + x) hsub

private def IsRectMid (x y z : T) : Prop :=
  rect.metric.dist x z = rect.metric.dist x y / 2 ∧
    rect.metric.dist z y = rect.metric.dist x y / 2

private theorem rect_mid_coords {x y z : T} (hz : IsRectMid x y z) :
    IsCircleMid x.down.1 y.down.1 z.down.1 ∧ IsCircleMid x.down.2 y.down.2 z.down.2 := by
  have hxz := rect_dist_sq x z
  have hzy := rect_dist_sq z y
  have hxy := rect_dist_sq x y
  have hm₁ := hz.1
  have hm₂ := hz.2
  rw [hm₁] at hxz
  rw [hm₂] at hzy
  set a := dist x.down.1 y.down.1
  set b := dist x.down.2 y.down.2
  set r := dist x.down.1 z.down.1
  set s := dist x.down.2 z.down.2
  set v := dist z.down.1 y.down.1
  set w := dist z.down.2 y.down.2
  have ha : 0 ≤ a := dist_nonneg
  have hb : 0 ≤ b := dist_nonneg
  have hr : 0 ≤ r := dist_nonneg
  have hs : 0 ≤ s := dist_nonneg
  have hv : 0 ≤ v := dist_nonneg
  have hw : 0 ≤ w := dist_nonneg
  have h₁ : a ^ 2 ≤ (r + v) ^ 2 :=
    (sq_le_sq₀ ha (add_nonneg hr hv)).2 (dist_triangle _ z.down.1 _)
  have h₂ : b ^ 2 ≤ (s + w) ^ 2 :=
    (sq_le_sq₀ hb (add_nonneg hs hw)).2 (dist_triangle _ z.down.2 _)
  have h₃ : (r - v) ^ 2 + (s - w) ^ 2 ≤ 0 :=
    by nlinarith only [hxz, hzy, hxy, h₁, h₂]
  have hrv : r = v := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith only [h₃, sq_nonneg (s - w)]) (sq_nonneg (r - v))))
  have hsw : s = w := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith only [h₃, sq_nonneg (r - v)]) (sq_nonneg (s - w))))
  have h₄ : a = r + v := (sq_eq_sq₀ ha (add_nonneg hr hv)).mp
    (le_antisymm h₁ (by nlinarith only [hxz, hzy, hxy, h₂, sq_nonneg (r - v), sq_nonneg (s - w)]))
  have h₅ : b = s + w := (sq_eq_sq₀ hb (add_nonneg hs hw)).mp
    (le_antisymm h₂ (by nlinarith only [hxz, hzy, hxy, h₁, sq_nonneg (r - v), sq_nonneg (s - w)]))
  change (r = a / 2 ∧ v = a / 2) ∧ (s = b / 2 ∧ w = b / 2)
  exact ⟨⟨by linarith only [h₄, hrv], by linarith only [h₄, hrv]⟩,
    ⟨by linarith only [h₅, hsw], by linarith only [h₅, hsw]⟩⟩

private theorem circle_dist_le_half {p : ℝ} (hp : 0 < p) (x y : AddCircle p) :
    dist x y ≤ p / 2 := by
  simpa only [dist_eq_norm, abs_of_pos hp] using
    (AddCircle.norm_le_half_period p (x := x - y) hp.ne')

private abbrev half : A := ((1 / 2 : ℝ) : A)

private def shift (r : ℝ) (x : T) : T :=
  ⟨((r : A) + x.down.1, x.down.2)⟩

private theorem shift_zero (x : T) : shift 0 x = x := by
  apply ULift.down_injective
  exact Prod.ext (by simp [shift]) rfl

private theorem shift_dist (r s : ℝ) (x : T) :
    rect.metric.dist (shift r x) (shift s x) = ‖((↑(r - s)) : A)‖ := by
  apply (sq_eq_sq₀ (rect_dist_nonneg _ _) (norm_nonneg _)).mp
  rw [rect_dist_sq]
  change dist ((r : A) + x.down.1) ((s : A) + x.down.1) ^ 2 +
    dist x.down.2 x.down.2 ^ 2 = _
  simp only [dist_self, zero_pow (by decide : 2 ≠ 0), add_zero, dist_eq_norm, AddCircle.coe_sub,
    add_sub_add_right_eq_sub]

private theorem short_circle_norm (r : ℝ) (h : |r| ≤ 1 / 2) : ‖(r : A)‖ = |r| :=
  (AddCircle.norm_coe_eq_abs_iff (p := 1) (by norm_num)).2 (by simpa only [abs_one] using h)

private theorem coe_neg_half : ((-(1 / 2 : ℝ) : ℝ) : A) = half := by
  have h := AddCircle.coe_add_period (1 : ℝ) (-(1 / 2 : ℝ))
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
  exact h.symm

set_option maxHeartbeats 800000 in
private theorem turn_two_mids (x : T) :
    rect.metric.dist x (shift (1 / 2) x) = 1 / 2 ∧
      ∃ z w : T, IsRectMid x (shift (1 / 2) x) z ∧
        IsRectMid x (shift (1 / 2) x) w ∧ z ≠ w := by
  have shift_small (r s : ℝ) (h : |r - s| ≤ 1 / 2) :
      rect.metric.dist (shift r x) (shift s x) = |r - s| := by
    rw [shift_dist, short_circle_norm _ h]
  have from_origin (s : ℝ) (hs : |s| ≤ 1 / 2) :
      rect.metric.dist x (shift s x) = |s| := by
    have h := shift_small 0 s (by rw [zero_sub, abs_neg]; exact hs)
    rw [shift_zero, zero_sub, abs_neg] at h
    exact h
  have hxy : rect.metric.dist x (shift (1 / 2) x) = 1 / 2 := by
    exact (from_origin (1 / 2) (by norm_num)).trans (by norm_num)
  have hzw : rect.metric.dist (shift (1 / 4) x) (shift (-(1 / 4)) x) = 1 / 2 := by
    exact (shift_small (1 / 4) (-(1 / 4)) (by norm_num)).trans (by norm_num)
  refine ⟨hxy, shift (1 / 4) x, shift (-(1 / 4)) x, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hxy]
    exact (from_origin (1 / 4) (by norm_num)).trans (by norm_num)
  · rw [hxy]
    exact (shift_small (1 / 4) (1 / 2) (by norm_num)).trans (by norm_num)
  · rw [hxy]
    exact (from_origin (-(1 / 4)) (by norm_num)).trans (by norm_num)
  · have h := AddCircle.coe_add_period (1 : ℝ) (-(1 / 4 : ℝ) - 1 / 2)
    rw [show -(1 / 4 : ℝ) - 1 / 2 + 1 = 1 / 4 by norm_num] at h
    rw [hxy, shift_dist, ← h]
    rw [short_circle_norm _ (by norm_num)]
    norm_num
  · intro h
    rw [h, @dist_self _ rect.metric.toPseudoMetricSpace] at hzw
    norm_num at hzw

private theorem turn_of_two_mids {x y z w : T}
    (hxy : rect.metric.dist x y = 1 / 2) (hz : IsRectMid x y z)
    (hw : IsRectMid x y w) (hne : z ≠ w) : y = shift (1 / 2) x := by
  have ha : dist x.down.1 y.down.1 ≤ 1 / 2 :=
    circle_dist_le_half (by norm_num : (0 : ℝ) < 1) _ _
  have hb : dist x.down.2 y.down.2 ≤ 1 / 2 := by
    have h := rect_dist_sq x y
    rw [hxy] at h
    exact (sq_le_sq₀ dist_nonneg (by norm_num)).mp
      (by nlinarith only [h, sq_nonneg (dist x.down.1 y.down.1)])
  have he : dist x.down.1 y.down.1 = 1 / 2 := by
    by_contra h
    have h₁ := lt_of_le_of_ne ha h
    have h₂ : dist x.down.2 y.down.2 < (2 : ℝ) / 2 := by linarith only [hb]
    exact hne (ULift.down_injective (Prod.ext
      (circle_mid_unique h₁ (rect_mid_coords hz).1 (rect_mid_coords hw).1)
      (circle_mid_unique h₂ (rect_mid_coords hz).2 (rect_mid_coords hw).2)))
  have hv : y.down.2 = x.down.2 := by
    have h := rect_dist_sq x y
    rw [hxy, he] at h
    have hd : dist x.down.2 y.down.2 ^ 2 = 0 := by linarith only [h]
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp hd)).symm
  obtain ⟨r, hr, hn⟩ := circle_min_rep (y.down.1 - x.down.1)
  rw [← dist_eq_norm, dist_comm, he] at hn
  have hq : (r : A) = half := by
    rcases abs_cases r with ⟨hs, _⟩ | ⟨hs, _⟩
    · rw [hs] at hn
      rw [hn]
    · rw [hs] at hn
      rw [show r = -(1 / 2) by linarith only [hn], coe_neg_half]
  apply ULift.down_injective
  refine Prod.ext ?_ hv
  change y.down.1 = half + x.down.1
  rw [← hq, hr, sub_add_cancel]

private theorem turn_isometry (f : isometries rect) (x : T) :
    f.val (shift (1 / 2) x) = shift (1 / 2) (f.val x) := by
  obtain ⟨hxy, z, w, hz, hw, hne⟩ := turn_two_mids x
  have h (a b : T) : rect.metric.dist (f.val a) (f.val b) = rect.metric.dist a b :=
    f.property a b
  refine turn_of_two_mids ((h _ _).trans hxy) ?_ ?_ (fun he => hne (f.val.injective he))
  · exact ⟨by rw [h, h]; exact hz.1, by rw [h, h]; exact hz.2⟩
  · exact ⟨by rw [h, h]; exact hw.1, by rw [h, h]; exact hw.2⟩

private theorem turn_coord_dist (x y : T) :
    dist (shift (1 / 2) x).down.1 y.down.1 = 1 / 2 - dist x.down.1 y.down.1 := by
  obtain ⟨r, hr, hn⟩ := circle_min_rep (x.down.1 - y.down.1)
  have hb : |r| ≤ 1 / 2 := by
    rw [hn, ← dist_eq_norm]
    exact circle_dist_le_half (by norm_num : (0 : ℝ) < 1) _ _
  change dist (half + x.down.1) y.down.1 = _
  rw [dist_eq_norm, dist_eq_norm, add_sub_assoc, ← hn, ← hr, ← AddCircle.coe_add]
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h] at hb ⊢
    have he := AddCircle.coe_add_period (1 : ℝ) (r - 1 / 2)
    rw [show r - (1 / 2 : ℝ) + 1 = 1 / 2 + r by ring] at he
    rw [he, short_circle_norm]
    · rw [abs_of_nonpos (by linarith only [hb])]
      ring
    · rw [abs_of_nonpos (by linarith only [hb])]
      linarith only [h]
  · rw [abs_of_nonpos h] at hb ⊢
    rw [short_circle_norm]
    · rw [abs_of_nonneg (by linarith only [hb])]
      ring
    · rw [abs_of_nonneg (by linarith only [hb])]
      linarith only [h]

private theorem rect_axis_formula (x y : T) :
    rect.metric.dist x y ^ 2 - rect.metric.dist (shift (1 / 2) x) y ^ 2 =
      dist x.down.1 y.down.1 - 1 / 4 := by
  rw [rect_dist_sq, rect_dist_sq, turn_coord_dist]
  change dist x.down.1 y.down.1 ^ 2 + dist x.down.2 y.down.2 ^ 2 -
    ((1 / 2 - dist x.down.1 y.down.1) ^ 2 + dist x.down.2 y.down.2 ^ 2) = _
  ring

private theorem rect_isometry_coords (f : isometries rect) (x y : T) :
    dist (f.val x).down.1 (f.val y).down.1 = dist x.down.1 y.down.1 ∧
      dist (f.val x).down.2 (f.val y).down.2 = dist x.down.2 y.down.2 := by
  have h (a b : T) : rect.metric.dist (f.val a) (f.val b) = rect.metric.dist a b :=
    f.property a b
  have hd := rect_axis_formula (f.val x) (f.val y)
  rw [← turn_isometry f x, h, h, rect_axis_formula] at hd
  have ha : dist (f.val x).down.1 (f.val y).down.1 = dist x.down.1 y.down.1 :=
    by linarith only [hd]
  have hb := rect_dist_sq (f.val x) (f.val y)
  rw [h, rect_dist_sq, ha] at hb
  exact ⟨ha, (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (add_left_cancel hb.symm)⟩

private theorem rect_to_square : HomotopicSubgroup rect square := by
  let σ : isometries rect →* isometries square :=
    { toFun := fun f => ⟨f.val, fun x y => by
        rw [square_dist, square_dist, (rect_isometry_coords f x y).1,
          (rect_isometry_coords f x y).2]⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let _ : TopologicalSpace (isometries rect) := isometryTopology rect
  let _ : TopologicalSpace (isometries square) := isometryTopology square
  refine ⟨σ, ?_, fun f => ContinuousMap.Homotopic.refl _⟩
  refine ⟨⟨?_⟩, ?_⟩
  · change TopologicalSpace.induced (asContinuousMap (d := rect)) inferInstance =
      TopologicalSpace.induced (⇑σ)
        (TopologicalSpace.induced (asContinuousMap (d := square)) inferInstance)
    rw [induced_compose] <;> rfl
  · intro f g h
    exact Subtype.ext (congrArg (fun k : isometries square => k.val) h)

private theorem square_not_to_rect : ¬ HomotopicSubgroup square.{u} rect.{u} := by
  rintro ⟨σ, _, hσ⟩
  let i : C(A, T.{u}) := ⟨fun x => ⟨(x, 0)⟩,
    Homeomorph.ulift.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let p : C(T.{u}, A) := ⟨fun x => normalize x.down.2,
    normalize.continuous.comp Homeomorph.ulift.continuous.snd⟩
  let f := σ swapSquare
  have h := (ContinuousMap.Homotopic.refl p).comp
    ((hσ swapSquare).comp (ContinuousMap.Homotopic.refl i))
  have h₀ : p.comp ((asContinuousMap swapSquare).comp i) = ContinuousMap.id A := by
    ext x
    change (squareCoordinates.{u} (swapHomeomorph (i x))).2 = x
    simp [swapHomeomorph, squareCoordinates, i]
    rfl
  have h₁ : p.comp ((asContinuousMap f).comp i) = ContinuousMap.const A (p (f.val (i 0))) := by
    ext x
    have hd := (rect_isometry_coords f (i x) (i 0)).2
    change dist (f.val (i x)).down.2 (f.val (i 0)).down.2 = dist (0 : B) 0 at hd
    rw [dist_self] at hd
    exact congrArg normalize (dist_eq_zero.mp hd)
  rw [h₀, h₁] at h
  exact circle_id_not_homotopic_const _ h

end OMA.RectangularTorus

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406895.main) := by
  intro h
  apply OMA.RectangularTorus.square_not_to_rect
  exact h OMA.RectangularTorus.flatTensor OMA.RectangularTorus.rect
    OMA.RectangularTorus.rect_induced OMA.RectangularTorus.flatTensor_homogeneous
    OMA.RectangularTorus.square OMA.RectangularTorus.rect_to_square

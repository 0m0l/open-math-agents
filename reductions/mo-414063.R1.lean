import OMAStatements.S_mo_414063
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Closed geodesics via compact local isometries
Reduction mo-414063.R1
Credit: @CheeseKirby

The four inputs are the simply connected and infinite fundamental group cases,
a compact simply connected local isometry in the finite case, and a local
four-point property of Riemannian distance.

The source is small up to isometry by sampling distances on a dense sequence.
Pulling the smooth metric back to this model lets the four statements use
ordinary types without limiting the universe of the conclusion.

For descent, Baire gives one common arc for two curves of equal image.
The four-point property propagates equality from this arc along the real line.
After synchronizing the parameters, each projected image can account for
only finitely many images above it, by uniqueness of lifts from a fixed point
and compactness of the source.
-/

namespace OMA.R_mo_414063_R1

/-- Encode points by distances to a countable dense set, with the induced metric. -/
lemma smallModel {M : Type*} [EMetricSpace M] [CompactSpace M] [Nonempty M] :
    ∃ (X : Type) (_ : EMetricSpace X) (e : X ≃ₜ M), Isometry e := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq M
  let f := fun x : M => fun i : ℕ => edist x (d i)
  have hf : Function.Injective f := by
    intro x y h
    have hxy : (fun z : M => edist x z) = (fun z : M => edist y z) :=
      hd.equalizer (continuous_const.edist continuous_id)
        (continuous_const.edist continuous_id) h
    exact edist_eq_zero.mp ((congrFun hxy y).trans (edist_self y))
  let j := (Equiv.ofInjective f hf).symm
  let em : EMetricSpace (Set.range f) := EMetricSpace.induced j j.injective inferInstance
  let e : (Set.range f) ≃ᵢ M := ⟨j, fun _ _ => rfl⟩
  exact ⟨Set.range f, em, e.toHomeomorph, e.isometry⟩

section
open scoped Bundle ContDiff Manifold

universe u v

lemma transportCharts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type u} {M : Type v} [TopologicalSpace X] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (e : X ≃ₜ M) :
    ∃ _ : ChartedSpace E X, IsManifold 𝓘(ℝ, E) ∞ X ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm ∧
      ∀ x : X, chartAt E x = e.toOpenPartialHomeomorph.trans (chartAt E (e x)) := by
  let cs : ChartedSpace E X := {
    atlas := (fun c => e.toOpenPartialHomeomorph.trans c) '' atlas E M
    chartAt := fun x => e.toOpenPartialHomeomorph.trans (chartAt E (e x))
    mem_chart_source := fun x => ⟨Set.mem_univ x, mem_chart_source E (e x)⟩
    chart_mem_atlas := fun x => ⟨_, chart_mem_atlas E (e x), rfl⟩
  }
  have hchart : ∀ x : X, chartAt E x = e.toOpenPartialHomeomorph.trans (chartAt E (e x)) :=
    fun _ => rfl
  have hcancel : e.toOpenPartialHomeomorph.symm.trans e.toOpenPartialHomeomorph =
      OpenPartialHomeomorph.refl M := by
    change e.symm.toOpenPartialHomeomorph.trans _ = _
    rw [← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_trans_self]
    rfl
  have hg : HasGroupoid X (contDiffGroupoid ∞ 𝓘(ℝ, E)) := by
    refine ⟨?_⟩
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_assoc, ← OpenPartialHomeomorph.trans_assoc
        e.toOpenPartialHomeomorph.symm, hcancel, OpenPartialHomeomorph.refl_trans]
    exact (contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible hc hd
  refine ⟨cs, IsManifold.mk' _ _ _, ?_, ?_, hchart⟩
  · intro x
    refine contMDiffAt_iff.mpr ⟨e.continuous.continuousAt, ?_⟩
    have heq : e ∘ (extChartAt 𝓘(ℝ, E) x).symm =
        (extChartAt 𝓘(ℝ, E) (e x)).symm := by
      funext z
      exact e.apply_symm_apply _
    rw [heq]
    exact (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓘(ℝ, E)) (x := e x))).2
  · intro y
    refine contMDiffAt_iff.mpr ⟨e.symm.continuous.continuousAt, ?_⟩
    have heq : extChartAt 𝓘(ℝ, E) (e.symm y) ∘ e.symm = extChartAt 𝓘(ℝ, E) y := by
      funext z
      change chartAt E (e (e.symm y)) (e (e.symm z)) = chartAt E y z
      rw [e.apply_symm_apply, e.apply_symm_apply]
    rw [← Function.comp_assoc, heq]
    exact (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓘(ℝ, E)) (x := y))).2

end

section
open Bundle Manifold Filter Set
open scoped ContDiff Topology ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} {M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [ChartedSpace E X] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Chart pullback leaves the inverse tangent coordinate change unchanged. -/
lemma transportedSymm [IsManifold 𝓘(ℝ, E) ∞ X] (e : X ≃ₜ M)
    (hc : ∀ x : X, chartAt E x = e.toOpenPartialHomeomorph.trans (chartAt E (e x)))
    {x y : X} (hy : y ∈ (chartAt E x).source) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ y =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (e x)).symmL ℝ (e y) := by
  have hy' : e y ∈ (chartAt E (e x)).source := by rw [hc] at hy; exact hy.2
  rw [TangentBundle.symmL_trivializationAt_eq_core hy,
      TangentBundle.symmL_trivializationAt_eq_core hy',
      tangentBundleCore_coordChange, tangentBundleCore_coordChange]
  dsimp only [achart]
  rw [hc x, hc y]
  congr 1
  funext z
  change (chartAt E (e y)) (e (e.symm ((chartAt E (e x)).symm z))) =
    (chartAt E (e y)) ((chartAt E (e x)).symm z)
  rw [e.apply_symm_apply]

lemma transportedDerivative (e : X ≃ₜ M) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e)
    (hc : ∀ x : X, chartAt E x = e.toOpenPartialHomeomorph.trans (chartAt E (e x)))
    (x : X) (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v = v := by
  rw [(he.mdifferentiable (by simp) x).mfderiv]
  have h : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x e =
      ((chartAt E (e x)).extend 𝓘(ℝ, E)) ∘ ((chartAt E (e x)).extend 𝓘(ℝ, E)).symm := by
    unfold writtenInExtChartAt extChartAt
    rw [hc x]
    funext z
    change (chartAt E (e x)) (e (e.symm ((chartAt E (e x)).symm z))) =
      (chartAt E (e x)) ((chartAt E (e x)).symm z)
    rw [e.apply_symm_apply]
  rw [h]
  unfold extChartAt
  rw [hc x]
  exact (tangentBundleCore 𝓘(ℝ, E) M).coordChange_self (achart E (e x)) (e x)
    (mem_achart_source E (e x)) v

variable [IsManifold 𝓘(ℝ, E) ∞ X]

set_option maxHeartbeats 1300000 in
/-- Pull back the fiber metric and its smoothness using the aligned charts. -/
lemma transportMetric
    [g : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [hg : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    (e : X ≃ₜ M) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e)
    (hc : ∀ x : X, chartAt E x = e.toOpenPartialHomeomorph.trans (chartAt E (e x))) :
    ∃ _ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x),
      IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x) ∧
      ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
        ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v‖ₑ = ‖v‖ₑ := by
  let gX : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨⟨fun x => g.g.inner (e x), fun x => g.g.symm (e x), fun x => g.g.pos (e x),
      fun x => g.g.continuousAt (e x), fun x => g.g.isVonNBounded (e x)⟩⟩
  refine ⟨gX, ?_, ?_⟩
  · obtain ⟨b, hb, hb'⟩ := hg.exists_contMDiff
    let bX : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
      fun x => b (e x)
    refine ⟨bX, fun x => ?_, fun x => hb' (e x)⟩
    have H := hb (e x)
    rw [contMDiffAt_section] at H ⊢
    apply (H.comp x (he x)).congr_of_eventuallyEq
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    have hy' : e y ∈ (chartAt E (e x)).source := by rw [hc] at hy; exact hy.2
    ext v w
    simp only [Function.comp_apply, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      transportedSymm e hc hy, hy, hy']
    rfl
  · intro x v
    rw [transportedDerivative e he hc x v]
    rfl

end

section
open Bundle Manifold MeasureTheory
open scoped ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X M : Type*} [EMetricSpace X] [EMetricSpace M] [ChartedSpace E X] [ChartedSpace E M]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

lemma transportLength [IsRiemannianManifold 𝓘(ℝ, E) M]
    (e : X ≃ₜ M) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e)
    (hei : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm)
    (hiso : Isometry e)
    (hT : ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v‖ₑ = ‖v‖ₑ) :
    IsRiemannianManifold 𝓘(ℝ, E) X := by
  have he₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e := he.of_le (by simp)
  have hei₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e.symm := hei.of_le (by simp)
  have len (γ : ℝ → X) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ) :
      pathELength 𝓘(ℝ, E) (e ∘ γ) 0 1 = pathELength 𝓘(ℝ, E) γ 0 1 := by
    rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc]
    apply lintegral_congr
    intro t
    rw [mfderiv_comp t (he₁.mdifferentiable one_ne_zero (γ t)) (hγ.mdifferentiable one_ne_zero t)]
    exact hT (γ t) _
  refine ⟨fun x y => ?_⟩
  rw [← hiso.edist_eq x y, IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  apply le_antisymm
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨γ, h₀, h₁, hγ, hlen, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
    rw [← len γ hγ] at hlen
    exact lt_of_le_of_lt (riemannianEDist_le_pathELength (he₁.comp hγ).contMDiffOn
      (congrArg e h₀) (congrArg e h₁) zero_le_one) hlen
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨γ, h₀, h₁, hγ, hlen, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
    have ha : (e.symm ∘ γ) 0 = x := by simp [h₀]
    have hb : (e.symm ∘ γ) 1 = y := by simp [h₁]
    apply lt_of_le_of_lt (riemannianEDist_le_pathELength (hei₁.comp hγ).contMDiffOn ha hb zero_le_one)
    rw [← len _ (hei₁.comp hγ), show e ∘ e.symm ∘ γ = γ from funext fun t => e.apply_symm_apply (γ t)]
    exact hlen

end

section
open OMA.S_mo_414063 Filter Topology Set

lemma curveContinuous {X : Type*} [EMetricSpace X] {f : ℝ → X}
    (hf : IsClosedGeodesic f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  obtain ⟨ε, hε, hd⟩ := hf.2 t
  have hL : LipschitzOnWith 1 f (Metric.ball t ε) := by
    intro x hx y hy
    rw [hd x hx y hy]
    simp
  exact hL.continuousOn.continuousAt (Metric.ball_mem_nhds t hε)

/-- A countable collection of compact isometric arcs of the second curve
covers the first. Some arc contains the entire image of an open subinterval. -/
lemma arcInPatch {X : Type*} [EMetricSpace X] {f g : ℝ → X}
    (hf : IsClosedGeodesic f) (hg : IsClosedGeodesic g)
    (h : Set.range f = Set.range g) :
    ∃ (t : ℝ) (K : Set ℝ), (∀ a ∈ K, ∀ b ∈ K, edist (g a) (g b) = edist a b) ∧
        ∀ᶠ x in 𝓝 t, f x ∈ g '' K := by
  choose r hr hd using hg.2
  let U (u : ℝ) := Metric.ball u (r u / 2)
  let K (u : ℝ) := Metric.closedBall u (r u / 2)
  have hcover : (univ : Set ℝ) ⊆ ⋃ u, U u := fun x _ ↦
    mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hr x))⟩
  obtain ⟨A, hA, hcov⟩ := isLindelof_univ.elim_countable_subcover U
    (fun _ ↦ Metric.isOpen_ball) hcover
  let _ := hA.to_subtype
  let F (u : A) := f ⁻¹' (g '' K u)
  have hF (u : A) : IsClosed (F u) :=
    ((isCompact_closedBall _ _).image (curveContinuous hg)).isClosed.preimage (curveContinuous hf)
  have hfull : ⋃ u, F u = univ := by
    refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
    have hx : f x ∈ range g := h ▸ (mem_range_self x : f x ∈ range f)
    obtain ⟨y, hy⟩ := hx
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.mp (hcov (mem_univ y))
    exact ⟨⟨u, hu⟩, y, Metric.ball_subset_closedBall hyu, hy⟩
  obtain ⟨u, t, ht⟩ := nonempty_interior_of_iUnion_of_closed hF hfull
  have hu : K u ⊆ Metric.ball (u : ℝ) (r u) :=
    Metric.closedBall_subset_ball (half_lt_self (hr u))
  exact ⟨t, K u, fun a ha b hb ↦ hd u a (hu ha) b (hu hb),
    mem_interior_iff_mem_nhds.mp ht⟩

lemma commonArc {X : Type*} [EMetricSpace X] {f g : ℝ → X}
    (hf : IsClosedGeodesic f) (hg : IsClosedGeodesic g)
    (h : Set.range f = Set.range g) :
    ∃ c : ℝ, (∃ t : ℝ, ∀ᶠ x in 𝓝 t, f x = g (x + c)) ∨
      (∃ t : ℝ, ∀ᶠ x in 𝓝 t, f x = g (c - x)) := by
  obtain ⟨t, K, hK, hpatch⟩ := arcInPatch hf hg h
  obtain ⟨u, hu, hut⟩ := hpatch.self_of_nhds
  obtain ⟨ε, hε, hd⟩ := hf.2 t
  have hsplit : ∀ᶠ x in 𝓝 t, f x = g (x + (u - t)) ∨ f x = g (u + t - x) := by
    filter_upwards [hpatch, Metric.ball_mem_nhds t hε] with x hx hxt
    obtain ⟨y, hy, hyx⟩ := hx
    have he : edist x t = edist y u := by
      rw [← hd x hxt t (Metric.mem_ball_self hε), ← hyx, ← hut, hK y hy u hu]
    rw [edist_dist, edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg,
        Real.dist_eq, Real.dist_eq, abs_eq_abs] at he
    rcases he with hpos | hneg
    · left
      rw [show x + (u - t) = y by linarith, hyx]
    · right
      rw [show u + t - x = y by linarith, hyx]
  by_cases hall : ∀ x : ℝ, (∀ᶠ y in 𝓝 x, f y = g (y + (u - t)) ∨ f y = g (u + t - y)) →
      f x = g (x + (u - t))
  · exact ⟨u - t, Or.inl ⟨t, hsplit.eventually_nhds.mono hall⟩⟩
  push Not at hall
  obtain ⟨z, hz, hne⟩ := hall
  have hopen : IsOpen {x : ℝ | f x ≠ g (x + (u - t))} :=
    isOpen_ne_fun (curveContinuous hf) ((curveContinuous hg).comp
      (continuous_id.add continuous_const))
  refine ⟨u + t, Or.inr ⟨z, ?_⟩⟩
  filter_upwards [hz, hopen.mem_nhds hne] with x hx hn
  exact hx.resolve_left hn

end

section
open OMA.S_mo_414063 Set Filter Topology
open scoped Bundle ContDiff Manifold

lemma acrossPoint {u : ℝ} {V : Set ℝ} (hV : V ∈ 𝓝 u) (y : ℝ) :
    ∃ a ∈ V, a ≠ u ∧ edist a y = edist a u + edist u y := by
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  simp only [edist_dist]
  simp only [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
  simp only [Real.dist_eq]
  rcases le_total u y with h | h
  · obtain ⟨a, hla, hau⟩ := exists_between hl
    refine ⟨a, hsub ⟨hla, hau.trans hr⟩, hau.ne, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (hau.le.trans h)),
      abs_of_nonpos (sub_nonpos.mpr hau.le), abs_of_nonpos (sub_nonpos.mpr h)]
    congr 1
    linarith
  · obtain ⟨a, hua, har⟩ := exists_between hr
    refine ⟨a, hsub ⟨hl.trans hua, har⟩, hua.ne', ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (h.trans hua.le)),
      abs_of_nonneg (sub_nonneg.mpr hua.le), abs_of_nonneg (sub_nonneg.mpr h)]
    congr 1
    linarith

/-- The interior of the coincidence set is closed by local nonbranching. -/
lemma continueArc {M : Type*} [EMetricSpace M]
    (hnb : ∀ z : M, ∃ U ∈ 𝓝 z,
        ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, a ≠ b →
          edist b c = edist b d → edist a c = edist a b + edist b c →
          edist a d = edist a b + edist b d → c = d)
    (f g : ℝ → M) (hf : IsClosedGeodesic f) (hg : IsClosedGeodesic g)
    (t : ℝ) (ht : ∀ᶠ x in 𝓝 t, f x = g x) : f = g := by
  let A := {x | f x = g x}
  have hc : IsClosed A := isClosed_eq (curveContinuous hf) (curveContinuous hg)
  have hi : IsClosed (interior A) := by
    refine isClosed_of_closure_subset fun z hz => mem_interior_iff_mem_nhds.mpr ?_
    have hz' : f z = g z := closure_minimal interior_subset hc hz
    obtain ⟨U, hU, hrig⟩ := hnb (f z)
    obtain ⟨r, hr, hf'⟩ := hf.2 z
    obtain ⟨s, hs, hg'⟩ := hg.2 z
    let W := (Metric.ball z r ∩ Metric.ball z s) ∩ (f ⁻¹' U ∩ g ⁻¹' U)
    have hw : W ∈ 𝓝 z := inter_mem (inter_mem (Metric.ball_mem_nhds z hr)
      (Metric.ball_mem_nhds z hs)) (inter_mem ((curveContinuous hf).continuousAt hU)
        ((curveContinuous hg).continuousAt (hz' ▸ hU)))
    obtain ⟨u, hu, hua⟩ := mem_closure_iff_nhds.mp hz _ (mem_interior_iff_mem_nhds.mpr hw
      |> isOpen_interior.mem_nhds)
    have huW : u ∈ W := interior_subset hu
    have hfu : f u = g u := (show u ∈ A from interior_subset hua)
    apply mem_of_superset hw
    intro y hy
    obtain ⟨a, ⟨ha, haA⟩, hne, hd⟩ := acrossPoint
      (inter_mem (mem_interior_iff_mem_nhds.mp hu) (mem_interior_iff_mem_nhds.mp hua)) y
    have hfa : f a = g a := haA
    refine hrig _ ha.2.1 _ huW.2.1 _ hy.2.1 _ hy.2.2 ?_ ?_ ?_ ?_
    · intro he
      apply hne
      apply edist_eq_zero.mp
      rw [← hf' a ha.1.1 u huW.1.1, he, edist_self]
    · rw [hf' u huW.1.1 y hy.1.1, hfu, hg' u huW.1.2 y hy.1.2]
    · rw [hf' a ha.1.1 y hy.1.1, hf' a ha.1.1 u huW.1.1, hf' u huW.1.1 y hy.1.1, hd]
    · rw [hfa, hfu, hg' a ha.1.2 y hy.1.2, hg' a ha.1.2 u huW.1.2,
        hg' u huW.1.2 y hy.1.2, hd]
  have hall : interior A = univ :=
    IsClopen.eq_univ ⟨hi, isOpen_interior⟩ ⟨t, mem_interior_iff_mem_nhds.mpr ht⟩
  funext x
  change x ∈ A
  exact interior_subset (show x ∈ interior A by rw [hall]; exact mem_univ _)

end

section
open OMA.S_mo_414063 Filter Topology Set

lemma matchProjection {Y : Type*} [EMetricSpace Y]
    (huniq : ∀ f g : ℝ → Y, IsClosedGeodesic f → IsClosedGeodesic g →
      ∀ t : ℝ, (∀ᶠ x in 𝓝 t, f x = g x) → f = g)
    {f g : ℝ → Y} (hf : IsClosedGeodesic f) (hg : IsClosedGeodesic g)
    (he : Set.range f = Set.range g) : ∃ σ : ℝ ≃ᵢ ℝ, f = g ∘ σ := by
  obtain ⟨T, hT, hper⟩ := hg.1
  have align (σ : ℝ ≃ᵢ ℝ) (hσ : Function.Periodic (g ∘ σ) T)
      (t : ℝ) (ht : ∀ᶠ x in 𝓝 t, f x = (g ∘ σ) x) : f = g ∘ σ := by
    refine huniq _ _ hf ⟨⟨T, hT, hσ⟩, ?_⟩ t ht
    intro s
    obtain ⟨ε, hε, hd⟩ := hg.2 (σ s)
    have hb (a : ℝ) (ha : a ∈ Metric.ball s ε) : σ a ∈ Metric.ball (σ s) ε := by
      rw [Metric.mem_ball, σ.dist_eq]
      exact ha
    exact ⟨ε, hε, fun a ha b hb' ↦ (hd _ (hb a ha) _ (hb b hb')).trans (σ.edist_eq a b)⟩
  obtain ⟨c, ⟨t, ht⟩ | ⟨t, ht⟩⟩ := commonArc hf hg he
  · refine ⟨IsometryEquiv.addRight c, align _ ?_ t ht⟩
    intro x
    change g (x + T + c) = g (x + c)
    rw [add_right_comm, hper]
  · refine ⟨IsometryEquiv.subLeft c, align _ ?_ t ht⟩
    intro x
    change g (c - (x + T)) = g (c - x)
    rw [← sub_sub, hper.sub_eq]

end

section
open Set

lemma finiteFibre {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] [CompactSpace X]
    {p : X → Y} (hp : IsLocallyInjective p) (y : Y) : {x : X | p x = y}.Finite := by
  choose U ho hm hi using hp
  have hc : (univ : Set X) ⊆ ⋃ x, U x := fun x _ ↦ mem_iUnion.mpr ⟨x, hm x⟩
  obtain ⟨A, hA⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let F (u : X) := {x : X | x ∈ U u ∧ p x = y}
  have hF (u : X) : (F u).Subsingleton :=
    fun _ ha _ hb ↦ hi u ha.1 hb.1 (ha.2.trans hb.2.symm)
  refine (A.finite_toSet.biUnion (fun u _ ↦ (hF u).finite)).subset ?_
  intro x hx
  obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (hA (mem_univ x))
  exact mem_iUnion₂.mpr ⟨u, hu, hxu, hx⟩

end

section
open OMA.S_mo_414063 Set Filter Topology
open scoped Bundle ContDiff Manifold

section

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] {p : X → Y}

lemma projectCurve
    (hp : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, edist (p a) (p b) = edist a b)
    {f : ℝ → X} (hf : IsClosedGeodesic f) : IsClosedGeodesic (p ∘ f) := by
  obtain ⟨T, hT, hper⟩ := hf.1
  refine ⟨⟨T, hT, hper.comp p⟩, fun t => ?_⟩
  obtain ⟨U, ho, hU, hdist⟩ := hp (f t)
  obtain ⟨r, hr, h⟩ := hf.2 t
  have hpre : f ⁻¹' U ∈ 𝓝 t := (curveContinuous hf).continuousAt (ho.mem_nhds hU)
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Metric.ball_mem_nhds t hr) hpre)
  refine ⟨s, hs, fun a ha b hb => ?_⟩
  exact (hdist _ (hsub ha).2 _ (hsub hb).2).trans (h a (hsub ha).1 b (hsub hb).1)

end

/-- Evaluation at zero embeds the set of lifts into a single fibre. -/
lemma finiteLifts {X Y : Type*} [EMetricSpace X] {p : X → Y} (hinj : IsLocallyInjective p) (g : ℝ → Y)
    (hfin : {x | p x = g 0}.Finite) :
    {f : ℝ → X | Continuous f ∧ p ∘ f = g}.Finite := by
  refine hfin.of_injOn (f := fun f : ℝ → X => f 0) ?_ ?_
  · intro f hf
    exact congrFun hf.2 0
  · intro f hf k hk he
    exact (T2Space.isSeparatedMap p).eq_of_comp_eq hinj hf.1 hk.1 (hf.2.trans hk.2.symm) 0 he

section

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] {p : X → Y}

/-- Each image below admits only finitely many images above it. -/
lemma descendImages [CompactSpace X]
    (hp : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, edist (p a) (p b) = edist a b)
    (huniq : ∀ f g : ℝ → Y, IsClosedGeodesic f → IsClosedGeodesic g →
      ∀ t : ℝ, (∀ᶠ x in 𝓝 t, f x = g x) → f = g)
    (hX : {S : Set X | ∃ f : ℝ → X, IsClosedGeodesic f ∧ range f = S}.Infinite) :
    {S : Set Y | ∃ g : ℝ → Y, IsClosedGeodesic g ∧ range g = S}.Infinite := by
  have hinj : IsLocallyInjective p := by
    intro x
    obtain ⟨U, ho, hx, hU⟩ := hp x
    refine ⟨U, ho, hx, fun a ha b hb he => edist_eq_zero.mp ?_⟩
    rw [← hU a ha b hb, he, edist_self]
  intro hY
  let L := fun S : Set Y =>
    {A : Set X | ∃ f : ℝ → X, IsClosedGeodesic f ∧ range f = A ∧ range (p ∘ f) = S}
  have hL : ∀ S ∈ {S : Set Y | ∃ g : ℝ → Y, IsClosedGeodesic g ∧ range g = S},
      (L S).Finite := by
    rintro _ ⟨g, hg, rfl⟩
    refine ((finiteLifts hinj g (finiteFibre hinj (g 0))).image range).subset ?_
    rintro _ ⟨f, hf, rfl, he⟩
    obtain ⟨σ, hσ⟩ := matchProjection huniq (projectCurve hp hf) hg he
    refine ⟨f ∘ σ.symm, ⟨(curveContinuous hf).comp σ.symm.continuous, ?_⟩, ?_⟩
    · rw [← Function.comp_assoc, hσ]
      funext x
      simp
    · rw [range_comp, σ.symm.surjective.range_eq, image_univ]
  apply hX
  refine (hY.biUnion hL).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  exact mem_iUnion₂.mpr ⟨range (p ∘ f), ⟨_, projectCurve hp hf, rfl⟩, f, hf, rfl, rfl⟩

lemma embedImages (hp : Isometry p)
    (hX : {S : Set X | ∃ f : ℝ → X, IsClosedGeodesic f ∧ range f = S}.Infinite) :
    {S : Set Y | ∃ g : ℝ → Y, IsClosedGeodesic g ∧ range g = S}.Infinite := by
  refine (hX.image (image_injective.mpr hp.injective).injOn).mono ?_
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  exact ⟨p ∘ f, projectCurve (fun x => ⟨univ, isOpen_univ, mem_univ x,
    fun a _ b _ => hp a b⟩) hf, range_comp p f⟩

end

end

open OMA.S_mo_414063 Set Filter Topology
open scoped Bundle ContDiff Manifold

/-- Multiplicity on simply connected manifolds. -/
def H1 : Prop :=
    ∀ (n : ℕ) (M : Type) [EMetricSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M]
      [CompactSpace M] [Nonempty M],
      2 ≤ n →
      SimplyConnectedSpace M →
      {S : Set M | ∃ γ : ℝ → M, IsClosedGeodesic γ ∧ Set.range γ = S}.Infinite

/-- The case in which every component has infinite fundamental group. -/
def H2 : Prop :=
    ∀ (n : ℕ) (M : Type) [EMetricSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M]
      [CompactSpace M] [Nonempty M],
      2 ≤ n →
      (∀ x : M, Infinite (FundamentalGroup M x)) →
      {S : Set M | ∃ γ : ℝ → M, IsClosedGeodesic γ ∧ Set.range γ = S}.Infinite

/-- A finite fundamental group at some base point allows one to use the
compact simply connected Riemannian cover of that component. A map locally
preserving distances suffices, with no global surjectivity requirement. -/
def H3 : Prop :=
    ∀ (n : ℕ) (M : Type) [EMetricSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M]
      [CompactSpace M] [Nonempty M],
      2 ≤ n →
      (∃ x : M, Finite (FundamentalGroup M x)) →
      ∃ (N : Type) (_ : EMetricSpace N)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
        (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N)
        (_ : Bundle.RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
        (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
          (EuclideanSpace ℝ (Fin n)) (fun x : N => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
        (_ : IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N)
        (_ : CompactSpace N) (_ : Nonempty N),
        SimplyConnectedSpace N ∧
        ∃ p : N → M, ∀ x, ∃ U : Set N, IsOpen U ∧ x ∈ U ∧
          ∀ a ∈ U, ∀ b ∈ U, edist (p a) (p b) = edist a b

/-- Local uniqueness of continuation of a minimizing segment.
In a convex normal neighbourhood, a nontrivial segment from a to b
determines an extension of any prescribed additional length uniquely. -/
def H4 : Prop :=
    ∀ (n : ℕ) (M : Type) [EMetricSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M]
      [CompactSpace M] [Nonempty M],
      2 ≤ n →
      ∀ z : M, ∃ U ∈ 𝓝 z,
        ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, a ≠ b →
          edist b c = edist b d → edist a c = edist a b + edist b c →
          edist a d = edist a b + edist b d → c = d

section

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_414063.main := by
  intro hsc hinf hcov hloc n M em cs sm rb sb rm cp ne hn
  obtain ⟨X, emX, e, he⟩ := smallModel (M := M)
  let : CompactSpace X := e.symm.compactSpace
  let : Nonempty X := ne.map e.symm
  obtain ⟨csX, smX, he₁, he₂, hc⟩ := transportCharts (E := EuclideanSpace ℝ (Fin n)) e
  obtain ⟨rbX, sbX, hnorm⟩ := transportMetric (E := EuclideanSpace ℝ (Fin n)) e he₁ hc
  let : IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X :=
    transportLength (E := EuclideanSpace ℝ (Fin n)) e he₁ he₂ he hnorm
  apply embedImages he
  by_cases h : ∃ x : X, Finite (FundamentalGroup X x)
  · obtain ⟨N, emN, csN, smN, rbN, sbN, rmN, cpN, neN, sc, p, hp⟩ := hcov n X hn h
    exact descendImages hp (continueArc (hloc n X hn)) (hsc n N hn sc)
  · exact hinf n X hn fun x => not_finite_iff_infinite.mp fun hx => h ⟨x, hx⟩

end

end OMA.R_mo_414063_R1

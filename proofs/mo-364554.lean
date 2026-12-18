import OMAStatements.S_mo_364554
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sublists
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.TietzeExtension

/-!
A shrinking wedge of contractible filled braid complexes gives a compact
metric absolute retract. A local family of simple paths would yield a
simple contraction of one small copy into the center of its filled disk.
Truncating that contraction and retracting the punctured complex would
homotope the identity of the unfilled complex into the attaching circle.
The connected three-sheeted cover splits over that circle, which rules
out this homotopy by lifting the paths.
-/

universe u v

/-!
A connected covering obstructs homotoping a space into a region where a clopen set splits
every fiber. For a simple contraction of a compact space, truncation just before the
last time gives exactly such a homotopy on the complement of the contraction point.
-/

open Set

namespace SimplePathObstruction


noncomputable section

theorem no_homotopy_into_split_cover
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E] [ConnectedSpace E]
    {projection : E → B} (cover : IsCoveringMap projection)
    {U : Set B} {side : Set (projection ⁻¹' U)} (hside : IsClopen side)
    (split : ∀ b ∈ U, ∃ e₀ e₁ : projection ⁻¹' U,
      projection e₀ = b ∧ projection e₁ = b ∧ e₀ ∈ side ∧ e₁ ∉ side)
    (H : C(unitInterval × B, B)) (start : ∀ b, H (0, b) = b) (finish : ∀ b, H (1, b) ∈ U) :
    False := by
  let base : C(unitInterval × E, B) :=
    H.comp ⟨fun x => (x.1, projection x.2),
      continuous_fst.prodMk (cover.continuous.comp continuous_snd)⟩
  have base_zero (e : E) : base (0, e) = projection ((ContinuousMap.id E) e) :=
    start (projection e)
  let lift := cover.liftHomotopy base (ContinuousMap.id E) base_zero
  have projects (t : unitInterval) (e : E) : projection (lift (t, e)) = H (t, projection e) :=
    congrFun (cover.liftHomotopy_lifts base (ContinuousMap.id E) base_zero) (t, e)
  let last : E → (projection ⁻¹' U) := fun e =>
    ⟨lift (1, e), by
      change projection (lift (1, e)) ∈ U
      rw [projects]
      exact finish (projection e)⟩
  have hlast : Continuous last :=
    (lift.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  obtain ⟨seed⟩ : Nonempty E := inferInstance
  let b := projection seed
  let path : Path b (H (1, b)) :=
    ⟨H.comp ((ContinuousMap.id unitInterval).prodMk (.const unitInterval b)), start b, rfl⟩
  let pathClass := Path.Homotopic.Quotient.mk path
  have endpoint_in_range (e : projection ⁻¹' U) (he : projection e = H (1, b)) :
      ∃ x : E, last x = e := by
    have hs : (⟨e.1, he⟩ : projection ⁻¹' {H (1, b)}) ∈
        range (cover.monodromy pathClass) :=
      (cover.monodromy_bijective pathClass).2 ⟨e.1, he⟩
    obtain ⟨x, hx⟩ := hs
    let curve : C(unitInterval, E) :=
      lift.comp ((ContinuousMap.id unitInterval).prodMk (.const unitInterval (x : E)))
    have curve_lifts : projection ∘ curve = path := by
      funext t
      change projection (lift (t, x)) = H (t, b)
      rw [projects, show projection (x : E) = b from x.2]
    have curve_zero : curve 0 = (x : E) :=
      cover.liftHomotopy_zero base (ContinuousMap.id E) base_zero x
    have eq_lift :
        curve = cover.liftPath path (x : E) (path.source.trans x.2.symm) :=
      (cover.eq_liftPath_iff' _).2 ⟨curve_lifts, curve_zero⟩
    have hmono : (cover.monodromy pathClass x).1 = lift (1, x) := by
      change cover.liftPath path (x : E) (path.source.trans x.2.symm) 1 = curve 1
      rw [eq_lift]
    exact ⟨x, Subtype.ext (hmono.symm.trans (congrArg Subtype.val hx))⟩
  obtain ⟨e₀, e₁, he₀, he₁, hmem, hnot⟩ := split _ (finish b)
  obtain ⟨x₀, hx₀⟩ := endpoint_in_range e₀ he₀
  obtain ⟨x₁, hx₁⟩ := endpoint_in_range e₁ he₁
  have pre : IsClopen (last ⁻¹' side) :=
    ⟨hside.1.preimage hlast, hside.2.preimage hlast⟩
  have mem₀ : x₀ ∈ last ⁻¹' side := by simpa only [mem_preimage, hx₀] using hmem
  have not₁ : x₁ ∉ last ⁻¹' side := by simpa only [mem_preimage, hx₁] using hnot
  rcases isClopen_iff.mp pre with hempty | huniv
  · rw [hempty] at mem₀
    exact mem₀
  · rw [huniv] at not₁
    exact not₁ (mem_univ _)

theorem uniform_before_final_time
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f : K × unitInterval → K} (hf : Continuous f) {p : K} (final : ∀ x, f (x, 1) = p)
    {V : Set K} (hV : IsOpen V) (hp : p ∈ V) :
    ∃ t : unitInterval, t < 1 ∧ ∀ x, f (x, t) ∈ V := by
  have known : (univ : Set K) ×ˢ ({1} : Set unitInterval) ⊆ f ⁻¹' V := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have h : t = 1 := ht
    change f (x, t) ∈ V
    rw [h, final]
    exact hp
  obtain ⟨u, v, _, hv, hu, h1v, hprod⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hV.preimage hf) known
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hv (1 : unitInterval) (h1v (by simp))
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ₂ : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  let t : unitInterval := ⟨1 - δ, ⟨by linarith, by linarith⟩⟩
  have ht : t < 1 := show 1 - δ < (1 : ℝ) by linarith
  have htv : t ∈ v := by
    apply hball
    change dist (1 - δ) (1 : ℝ) < ε
    rw [Real.dist_eq, show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ]
    exact hδε
  exact ⟨t, ht, fun x => hprod ⟨hu (mem_univ x), htv⟩⟩

theorem punctured_homotopy
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {p : K} {V : Set K} (hV : IsOpen V) (hp : p ∈ V)
    (f : K × unitInterval → K) (hf : Continuous f) (initial : ∀ x, f (x, 0) = x)
    (final : ∀ x, f (x, 1) = p)
    (simple : ∀ x ≠ p, Function.Injective (fun t : unitInterval => f (x, t))) :
    ∃ H : C(unitInterval × {x : K // x ≠ p}, {x : K // x ≠ p}),
      (∀ b, H (0, b) = b) ∧ ∀ b, (H (1, b)).1 ∈ V := by
  obtain ⟨s, hs, hsmall⟩ := uniform_before_final_time hf final hV hp
  let scale : unitInterval → unitInterval := fun t =>
    ⟨(s : ℝ) * (t : ℝ),
      ⟨mul_nonneg s.property.1 t.property.1,
        (mul_le_of_le_one_right s.property.1 t.property.2).trans s.property.2⟩⟩
  have scale_cont : Continuous scale :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  have scale_zero : scale 0 = 0 := by apply Subtype.ext; simp [scale]
  have scale_one : scale 1 = s := by apply Subtype.ext; simp [scale]
  have scale_lt (t : unitInterval) : scale t < 1 :=
    (mul_le_of_le_one_right s.property.1 t.property.2).trans_lt hs
  let B := {x : K // x ≠ p}
  let G : unitInterval × B → K := fun a => f (a.2.1, scale a.1)
  have hG : Continuous G :=
    hf.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (scale_cont.comp continuous_fst))
  have avoids (a : unitInterval × B) : G a ≠ p := by
    intro reaches
    have repeats : f (a.2.1, scale a.1) = f (a.2.1, 1) :=
      reaches.trans (final a.2.1).symm
    exact (scale_lt a.1).ne (simple a.2.1 a.2.2 repeats)
  let H : C(unitInterval × B, B) := ⟨fun a => ⟨G a, avoids a⟩, hG.subtype_mk _⟩
  refine ⟨H, ?_, ?_⟩
  · intro b
    apply Subtype.ext
    change f (b.1, scale 0) = b.1
    rw [scale_zero, initial]
  · intro b
    change f (b.1, scale 1) ∈ V
    rw [scale_one]
    exact hsmall b.1


/-- The covering can be constructed on a retract of the punctured space.
It is enough that the small puncture neighborhood is mapped to a split region. -/
theorem no_simple_contraction_after_retraction
    {K B E : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace B] [TopologicalSpace E] [ConnectedSpace E]
    {p : K} {V : Set K} (hV : IsOpen V) (hp : p ∈ V)
    (includeB : C(B, {x : K // x ≠ p})) (retract : C({x : K // x ≠ p}, B))
    (fixes : ∀ b, retract (includeB b) = b)
    {U : Set B} (small : ∀ x : {x : K // x ≠ p}, x.val ∈ V → retract x ∈ U)
    {projection : E → B} (cover : IsCoveringMap projection)
    {side : Set (projection ⁻¹' U)} (hside : IsClopen side)
    (split : ∀ b ∈ U, ∃ e₀ e₁ : projection ⁻¹' U,
      projection e₀ = b ∧ projection e₁ = b ∧ e₀ ∈ side ∧ e₁ ∉ side)
    (f : K × unitInterval → K) (hf : Continuous f) (initial : ∀ x, f (x, 0) = x)
    (final : ∀ x, f (x, 1) = p)
    (simple : ∀ x ≠ p, Function.Injective (fun t : unitInterval => f (x, t))) : False := by
  obtain ⟨H, start, finish⟩ := punctured_homotopy hV hp f hf initial final simple
  let G : C(unitInterval × B, B) :=
    retract.comp (H.comp ⟨fun x => (x.1, includeB x.2),
      continuous_fst.prodMk (includeB.continuous.comp continuous_snd)⟩)
  apply no_homotopy_into_split_cover cover hside split G
  · intro b
    change retract (H (0, includeB b)) = b
    rw [start, fixes]
  · intro b
    exact small _ (finish (includeB b))

theorem pull_back_from_clopen_sheet
    {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    {e : K → X} (he : Topology.IsEmbedding e) (a : K)
    (sheet : IsClopen (Subtype.val ⁻¹' range e : Set {x : X // x ≠ e a}))
    (g : K × unitInterval → X) (hg : Continuous g)
    (initial : ∀ x, g (x, 0) = e x) (final : ∀ x, g (x, 1) = e a)
    (fixed : ∀ t : unitInterval, g (a, t) = e a)
    (simple : ∀ x ≠ a, Function.Injective (fun t : unitInterval => g (x, t))) :
    ∃ f : K × unitInterval → K, Continuous f ∧
      (∀ x, f (x, 0) = x) ∧ (∀ x, f (x, 1) = a) ∧
      (∀ x ≠ a, Function.Injective (fun t : unitInterval => f (x, t))) := by
  have stays (x : K) (t : unitInterval) : g (x, t) ∈ range e := by
    by_cases hx : x = a
    · subst x
      exact ⟨a, (fixed t).symm⟩
    by_cases ht : t = 1
    · subst t
      exact ⟨a, (final x).symm⟩
    let Before := Iio (1 : unitInterval)
    have connected : PreconnectedSpace Before := isPreconnected_iff_preconnectedSpace.mp
      (isPreconnected_Iio : IsPreconnected (Iio (1 : unitInterval)))
    have avoids (s : Before) : g (x, s) ≠ e a := by
      intro reaches
      exact s.property.ne (simple x hx (reaches.trans (final x).symm))
    let lift : Before → {z : X // z ≠ e a} := fun s => ⟨g (x, s), avoids s⟩
    have lift_cont : Continuous lift :=
      (hg.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
    have hClopen : IsClopen (lift ⁻¹' (Subtype.val ⁻¹' range e)) :=
      ⟨sheet.1.preimage lift_cont, sheet.2.preimage lift_cont⟩
    have at_zero :
        (⟨0, show (0 : ℝ) < 1 by norm_num⟩ : Before) ∈
          lift ⁻¹' (Subtype.val ⁻¹' range e) :=
      ⟨x, (initial x).symm⟩
    rcases (@isClopen_iff Before inferInstance connected _).mp hClopen with empty | all
    · rw [empty] at at_zero
      exact False.elim at_zero
    · have before : t < 1 := lt_of_le_of_ne t.property.2 ht
      have inside : (⟨t, before⟩ : Before) ∈
          lift ⁻¹' (Subtype.val ⁻¹' range e) := by
        rw [all]
        exact mem_univ _
      exact inside
  let intoRange : K × unitInterval → range e := fun z => ⟨g z, stays z.1 z.2⟩
  let f : K × unitInterval → K := he.toHomeomorph.symm ∘ intoRange
  have restored (z : K × unitInterval) : e (f z) = g z :=
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply (intoRange z))
  refine ⟨f, he.toHomeomorph.symm.continuous.comp (hg.subtype_mk _), ?_, ?_, ?_⟩
  · intro x
    apply he.injective
    rw [restored, initial]
  · intro x
    apply he.injective
    rw [restored, final]
  · intro x hx t u eq
    apply simple x hx
    change g (x, t) = g (x, u)
    change f (x, t) = f (x, u) at eq
    exact (restored (x, t)).symm.trans ((congrArg e eq).trans (restored (x, u)))

theorem simple_contraction_from_local_selection
    {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    {a : K} {p : X} (embedding : ℕ → K → X)
    (is_embedding : ∀ n, Topology.IsEmbedding (embedding n))
    (shared : ∀ n, embedding n a = p)
    (shrink : ∀ U : Set X, IsOpen U → p ∈ U → ∃ n, range (embedding n) ⊆ U)
    (sheets : ∀ n, IsClopen (Subtype.val ⁻¹' range (embedding n) : Set {x : X // x ≠ p}))
    {V : Set (X × X)} (hV : IsOpen V) (diag : ∀ x, (x, x) ∈ V)
    (f : V × unitInterval → X) (hf : Continuous f)
    (ends : ∀ q : V, f (q, 0) = q.val.1 ∧ f (q, 1) = q.val.2)
    (diagonal : ∀ (x : X) (t : unitInterval), f (⟨(x, x), diag x⟩, t) = x)
    (simple : ∀ q : V, q.val.1 ≠ q.val.2 → Function.Injective (fun t : unitInterval => f (q, t))) :
    ∃ g : K × unitInterval → K, Continuous g ∧
      (∀ x, g (x, 0) = x) ∧ (∀ x, g (x, 1) = a) ∧
      (∀ x ≠ a, Function.Injective (fun t : unitInterval => g (x, t))) := by
  let near := (fun x : X => (x, p)) ⁻¹' V
  have hnear : IsOpen near := hV.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨n, small⟩ := shrink near hnear (diag p)
  let pair : K → V := fun x => ⟨(embedding n x, p), small (mem_range_self x)⟩
  have pair_cont : Continuous pair :=
    ((is_embedding n).continuous.prodMk continuous_const).subtype_mk _
  let g : K × unitInterval → X := fun z => f (pair z.1, z.2)
  have cont : Continuous g :=
    hf.comp ((pair_cont.comp continuous_fst).prodMk continuous_snd)
  have initial (x : K) : g (x, 0) = embedding n x := (ends (pair x)).1
  have final (x : K) : g (x, 1) = embedding n a :=
    (ends (pair x)).2.trans (shared n).symm
  have fixed (t : unitInterval) : g (a, t) = embedding n a := by
    have samePair : pair a = ⟨(p, p), diag p⟩ := Subtype.ext (by simp [pair, shared n])
    simpa only [g, samePair, shared n] using diagonal p t
  have unique (x : K) (hx : x ≠ a) : Function.Injective (fun t : unitInterval => g (x, t)) :=
    simple (pair x) (fun equal => hx ((is_embedding n).injective
      (equal.trans (shared n).symm)))
  have sheet : IsClopen (Subtype.val ⁻¹' range (embedding n) :
      Set {x : X // x ≠ embedding n a}) := by
    rw [shared n]
    exact sheets n
  exact pull_back_from_clopen_sheet (is_embedding n) a sheet g cont initial final fixed unique


/-- A continuous retraction from a Tietze extension space supplies the closed
embedding formulation of the metric ANR hypothesis in the original question. -/
theorem metric_anr_of_tietze_retract
    {X : Type u} [MetricSpace X] {D : Type v} [TopologicalSpace D]
    [TietzeExtension.{u, v} D]
    (embed : C(X, D)) (retract : C(D, X))
    (fixes : ∀ x, retract (embed x) = x) :
    ∀ (Y : Type u) [MetricSpace Y] (e : X → Y), Topology.IsClosedEmbedding e →
      ∃ (U : Set Y) (hU : range e ⊆ U),
        IsOpen U ∧ ∃ r : U → X,
          Continuous r ∧ ∀ x : X, r ⟨e x, hU (mem_range_self x)⟩ = x := by
  intro Y _ e he
  obtain ⟨extension, agrees⟩ := embed.exists_extension' he
  refine ⟨univ, subset_univ _, isOpen_univ, fun y => retract (extension y), ?_, ?_⟩
  · exact retract.continuous.comp (extension.continuous.comp continuous_subtype_val)
  · intro x
    change retract (extension (e x)) = x
    exact (congrArg retract (congrFun agrees x)).trans (fixes x)


/-- A pointed contraction upgrades a retraction from an open neighborhood
of a closed subset to a global retraction in a normal ambient space. -/
theorem global_retract_of_neighborhood_retract
    {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]
    {K U : Set Y} (closed : IsClosed K) (opened : IsOpen U) (included : K ⊆ U)
    (r : C(U, K)) (retracts : ∀ x : K, r ⟨x.1, included x.2⟩ = x)
    (p : K) (contraction : C(K × unitInterval, K))
    (start : ∀ x, contraction (x, 0) = x) (finish : ∀ x, contraction (x, 1) = p) :
    ∃ R : C(Y, K), ∀ x : K, R x.1 = x := by
  classical
  have disjoint : Disjoint K Uᶜ := Set.disjoint_left.2 fun x hx hout => hout (included hx)
  obtain ⟨cutoff, zero, one, _⟩ :=
    exists_continuous_zero_one_of_isClosed closed opened.isClosed_compl disjoint
  have le01 : (0 : ℝ) ≤ 1 := by norm_num
  let clock : C(Y, unitInterval) :=
    ⟨fun x => Set.projIcc 0 1 le01 (2 * cutoff x),
      continuous_projIcc.comp (cutoff.continuous.const_mul 2)⟩
  let glue (y : Y) : K :=
    if hy : y ∈ U then contraction (r ⟨y, hy⟩, clock y) else p
  have cont_inside : ContinuousOn glue U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have agrees : U.domRestrict glue = (fun y : U => contraction (r y, clock y)) := by
      funext y
      change glue y.1 = contraction (r y, clock y)
      simp only [glue, dif_pos y.2]
    rw [agrees]
    exact contraction.continuous.comp
      (r.continuous.prodMk (clock.continuous.comp continuous_subtype_val))
  have cont : Continuous glue := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ U
    · exact cont_inside.continuousAt (opened.mem_nhds hy)
    have high_open : IsOpen {x : Y | (1 / 2 : ℝ) < cutoff x} :=
      isOpen_lt continuous_const cutoff.continuous
    have hy_high : y ∈ {x : Y | (1 / 2 : ℝ) < cutoff x} := by
      change (1 / 2 : ℝ) < cutoff y
      rw [show cutoff y = 1 from one hy]
      norm_num
    apply (continuousAt_const : ContinuousAt (fun _ : Y => p) y).congr_of_eventuallyEq
    filter_upwards [high_open.mem_nhds hy_high] with x hx
    by_cases hxU : x ∈ U
    · have htime : clock x = 1 := by
        change Set.projIcc 0 1 le01 (2 * cutoff x) = 1
        exact Set.projIcc_of_right_le le01 (by linarith [show (1 / 2 : ℝ) < cutoff x from hx])
      simp [glue, hxU, htime, finish]
    · simp [glue, hxU]
  refine ⟨⟨glue, cont⟩, ?_⟩
  intro x
  have htime : clock x.1 = 0 := by
    change Set.projIcc 0 1 le01 (2 * cutoff x.1) = 0
    rw [show cutoff x.1 = 0 from zero x.2, mul_zero]
    exact Set.projIcc_left le01
  change glue x.1 = x
  simp [glue, included x.2, htime, start, retracts]

end

end SimplePathObstruction

/-!
The shrinking wedge of copies of a pointed space is the subspace of its countable
power where at most one coordinate differs from the base point. The product
topology makes the entire coordinate images eventually lie in each apex neighborhood.
-/

open Filter Set Topology

namespace SimplePathObstruction.ShrinkingWedge

variable {K : Type*}

/-- A point lies on the wedge if at most one of its coordinates differs from `a`. -/
abbrev Space (a : K) :=
  {x : ℕ → K // ∀ i j : ℕ, i ≠ j → x i = a ∨ x j = a}

/-- The common point of all the coordinate images. -/
def apex (a : K) : Space a :=
  ⟨fun _ => a, fun _ _ _ => Or.inl rfl⟩

/-- Insert a point in coordinate `n`, filling all other coordinates with `a`. -/
def insert (a : K) (n : ℕ) (x : K) : Space a :=
  ⟨fun i => if i = n then x else a, by
    intro i j hij
    by_cases hi : i = n
    · have hj : j ≠ n := fun h => hij (hi.trans h.symm)
      exact Or.inr (if_neg hj)
    · exact Or.inl (if_neg hi)⟩

@[simp] theorem insert_apply_same (a : K) (n : ℕ) (x : K) :
    (insert a n x).val n = x := if_pos rfl

theorem insert_apply_ne (a : K) (n : ℕ) (x : K) (i : ℕ) (hi : i ≠ n) :
    (insert a n x).val i = a := if_neg hi

@[simp] theorem insert_apex (a : K) (n : ℕ) : insert a n a = apex a := by
  apply Subtype.ext
  funext i
  change (if i = n then a else a) = a
  exact ite_self a

theorem mem_range_insert_iff (a : K) (n : ℕ) (x : Space a) :
    x ∈ range (insert a n) ↔ ∀ i, i ≠ n → x.val i = a := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    exact insert_apply_ne a n y i hi
  · intro hx
    refine ⟨x.val n, Subtype.ext ?_⟩
    funext i
    by_cases hi : i = n
    · subst i
      exact insert_apply_same a n (x.val n)
    · exact (insert_apply_ne a n (x.val n) i hi).trans (hx i hi).symm

theorem mem_sheet_iff (a : K) (n : ℕ) (x : {x : Space a // x ≠ apex a}) :
    x.val ∈ range (insert a n) ↔ x.val.val n ≠ a := by
  constructor
  · rintro ⟨y, hy⟩
    intro hn
    have hya : y = a := by simpa only [← hy, insert_apply_same] using hn
    exact x.property (by simpa only [hya, insert_apex] using hy.symm)
  · intro hn
    apply (mem_range_insert_iff a n x.val).2
    intro i hi
    exact (x.val.property i n hi).resolve_right hn

variable [TopologicalSpace K]

theorem continuous_eval (a : K) (n : ℕ) :
    Continuous (fun x : Space a => x.val n) :=
  (continuous_apply n).comp continuous_subtype_val

theorem continuous_insert (a : K) (n : ℕ) : Continuous (insert a n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  by_cases hi : i = n
  · have h : Continuous (fun x : K => x) := continuous_id
    simpa only [if_pos hi] using h
  · simpa only [if_neg hi] using (continuous_const : Continuous (fun _ : K => a))

theorem isEmbedding_insert (a : K) (n : ℕ) : IsEmbedding (insert a n) :=
  IsEmbedding.of_leftInverse (f := fun x : Space a => x.val n)
    (fun x => insert_apply_same a n x) (continuous_eval a n) (continuous_insert a n)

theorem isClosed_support [T2Space K] (a : K) :
    IsClosed {x : ℕ → K | ∀ i j : ℕ, i ≠ j → x i = a ∨ x j = a} := by
  have eq_inter : {x : ℕ → K | ∀ i j : ℕ, i ≠ j → x i = a ∨ x j = a} =
      ⋂ i : ℕ, ⋂ j : ℕ, ⋂ _ : i ≠ j,
        ({x : ℕ → K | x i = a} ∪ {x : ℕ → K | x j = a}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_union]
  rw [eq_inter]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply j) continuous_const)

instance [CompactSpace K] [T2Space K] (a : K) : CompactSpace (Space a) :=
  (IsClosedEmbedding.subtypeVal (isClosed_support a)).compactSpace

theorem isClopen_sheet [CompactSpace K] [T2Space K] (a : K) (n : ℕ) :
    IsClopen (Subtype.val ⁻¹' range (insert a n) : Set {x : Space a // x ≠ apex a}) := by
  refine ⟨(isCompact_range (continuous_insert a n)).isClosed.preimage continuous_subtype_val, ?_⟩
  have eq_preimage :
      (Subtype.val ⁻¹' range (insert a n) : Set {x : Space a // x ≠ apex a}) =
        (fun x : {x : Space a // x ≠ apex a} => x.val.val n) ⁻¹' ({a} : Set K)ᶜ := by
    ext x
    simpa only [mem_preimage, mem_compl_iff, mem_singleton_iff] using mem_sheet_iff a n x
  rw [eq_preimage]
  exact isClosed_singleton.isOpen_compl.preimage
    ((continuous_eval a n).comp continuous_subtype_val)

/-- Every open set containing the apex contains all but finitely many entire sheets. -/
theorem tail_range_subset (a : K) {U : Set (Space a)} (hU : IsOpen U)
    (ha : apex a ∈ U) : ∃ N : ℕ, ∀ n ≥ N, range (insert a n) ⊆ U := by
  obtain ⟨V, hV, preimage⟩ :=
    (isOpen_induced_iff (f := (Subtype.val : Space a → ℕ → K))).1 hU
  have haV : (fun _ : ℕ => a) ∈ V := by
    change apex a ∈ Subtype.val ⁻¹' V
    rwa [preimage]
  obtain ⟨S, W, hW, hWV⟩ := isOpen_pi_iff.1 hV (fun _ => a) haV
  refine ⟨S.sup id + 1, ?_⟩
  rintro n hn _ ⟨x, rfl⟩
  rw [← preimage]
  change (insert a n x).val ∈ V
  refine hWV (Set.mem_pi.2 ?_)
  intro i hi
  have hiS : i ∈ S := hi
  have hi_le : i ≤ S.sup id := Finset.le_sup (f := id) hiS
  have hine : i ≠ n := ne_of_lt (lt_of_lt_of_le (Nat.lt_succ_of_le hi_le) hn)
  rw [insert_apply_ne a n x i hine]
  exact (hW i hiS).2

theorem exists_range_subset (a : K) {U : Set (Space a)} (hU : IsOpen U)
    (ha : apex a ∈ U) : ∃ n : ℕ, range (insert a n) ⊆ U := by
  obtain ⟨N, hN⟩ := tail_range_subset a hU ha
  exact ⟨N, hN N le_rfl⟩

theorem eventually_range_subset (a : K) {U : Set (Space a)} (hU : U ∈ 𝓝 (apex a)) :
    ∀ᶠ n : ℕ in atTop, range (insert a n) ⊆ U := by
  obtain ⟨V, hVU, hV, ha⟩ := mem_nhds_iff.1 hU
  obtain ⟨N, hN⟩ := tail_range_subset a hV ha
  exact (eventually_ge_atTop N).mono fun n hn => (hN n hn).trans hVU

end SimplePathObstruction.ShrinkingWedge

/-!
A continuous retraction from a product of finite cubes to its coordinate wedge.
Each block is truncated using the total weighted mass of all the other blocks.
-/

open Set

namespace SimplePathObstruction.CubeRetraction

noncomputable section

abbrev Cube (d : ℕ) := Fin d → Set.Icc (-1 : ℝ) 1

def zeroCube (d : ℕ) : Cube d := fun _ => ⟨0, by norm_num⟩

private def weight (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private theorem sum_bound (d : ℕ) : Summable (fun n => weight n * (d : ℝ)) := by
  apply Summable.mul_right
  exact summable_geometric_of_norm_lt_one (by norm_num [Real.norm_eq_abs] :
    ‖(1 / 2 : ℝ)‖ < 1)

private def mass {d : ℕ} (x : Cube d) : ℝ := ∑ j : Fin d, |(x j : ℝ)|

private theorem mass_nonneg {d : ℕ} (x : Cube d) : 0 ≤ mass x :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

private theorem mass_le {d : ℕ} (x : Cube d) : mass x ≤ d := by
  calc
    mass x ≤ ∑ _ : Fin d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact abs_le.2 (x j).property
    _ = d := by simp

private theorem mass_zero (d : ℕ) : mass (zeroCube d) = 0 := by
  simp [mass, zeroCube]

private theorem abs_coordinate_le_mass {d : ℕ} (x : Cube d) (j : Fin d) :
    |(x j : ℝ)| ≤ mass x := by
  exact Finset.single_le_sum (fun i _ => abs_nonneg (x i : ℝ)) (Finset.mem_univ j)

private theorem continuous_mass (d : ℕ) : Continuous (mass : Cube d → ℝ) := by
  unfold mass
  exact continuous_finsetSum _ (fun j _ =>
    (continuous_subtype_val.comp (continuous_apply j)).abs)

private def otherScore {d : ℕ} (z : ℕ → Cube d) (n m : ℕ) : ℝ :=
  if m = n then 0 else weight m * mass (z m)

private theorem score_nonneg {d : ℕ} (z : ℕ → Cube d) (n m : ℕ) :
    0 ≤ otherScore z n m := by
  unfold otherScore
  split <;> positivity [mass_nonneg (z m), (weight_pos m).le]

private theorem score_le {d : ℕ} (z : ℕ → Cube d) (n m : ℕ) :
    otherScore z n m ≤ weight m * (d : ℝ) := by
  by_cases hm : m = n
  · simp only [otherScore, if_pos hm]
    exact mul_nonneg (weight_pos m).le (Nat.cast_nonneg d)
  · simp only [otherScore, if_neg hm]
    exact mul_le_mul_of_nonneg_left (mass_le (z m)) (weight_pos m).le

private theorem score_summable {d : ℕ} (z : ℕ → Cube d) (n : ℕ) :
    Summable (otherScore z n) :=
  (sum_bound d).of_nonneg_of_le (score_nonneg z n) (score_le z n)

private def threshold {d : ℕ} (z : ℕ → Cube d) (n : ℕ) : ℝ :=
  (∑' m, otherScore z n m) / weight n

private theorem threshold_nonneg {d : ℕ} (z : ℕ → Cube d) (n : ℕ) :
    0 ≤ threshold z n :=
  div_nonneg (tsum_nonneg (score_nonneg z n)) (weight_pos n).le

private theorem threshold_continuous (d n : ℕ) :
    Continuous (fun z : ℕ → Cube d => threshold z n) := by
  apply Continuous.div_const
  refine continuous_tsum (u := fun m => weight m * (d : ℝ)) ?_ (sum_bound d) ?_
  · intro m
    by_cases hm : m = n
    · simpa [otherScore, hm] using (continuous_const :
        Continuous (fun _ : ℕ → Cube d => (0 : ℝ)))
    · simpa [otherScore, hm] using
        (((continuous_mass d).comp (continuous_apply m)).const_mul (weight m))
  · intro m z
    rw [Real.norm_eq_abs, abs_of_nonneg (score_nonneg z n m)]
    exact score_le z n m

private theorem other_mass_le {d : ℕ} (z : ℕ → Cube d) {n m : ℕ} (hm : m ≠ n) :
    weight m * mass (z m) ≤ weight n * threshold z n := by
  have h := (score_summable z n).sum_le_tsum {m} (fun i _ => score_nonneg z n i)
  have ht : weight n * threshold z n = ∑' i, otherScore z n i := by
    unfold threshold
    field_simp [(weight_pos n).ne']
  rw [ht]
  simpa [otherScore, hm] using h

private def softThreshold (c x : ℝ) : ℝ := max (x - c) 0 + min (x + c) 0

private theorem soft_in_interval {c x : ℝ} (hc : 0 ≤ c) (hx : x ∈ Icc (-1 : ℝ) 1) :
    softThreshold c x ∈ Icc (-1 : ℝ) 1 := by
  rcases le_total 0 x with h | h
  · unfold softThreshold
    rw [min_eq_right (by linarith), add_zero]
    exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (le_max_right _ _),
      max_le (by linarith [hx.2]) (by norm_num)⟩
  · unfold softThreshold
    rw [max_eq_right (by linarith), zero_add]
    exact ⟨le_min (by linarith [hx.1]) (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩

private theorem soft_zero_of_abs_le {c x : ℝ} (h : |x| ≤ c) : softThreshold c x = 0 := by
  rcases abs_le.mp h with ⟨hl, hr⟩
  unfold softThreshold
  rw [max_eq_right (by linarith), min_eq_right (by linarith), add_zero]

private theorem soft_zero_threshold (x : ℝ) : softThreshold 0 x = x := by
  unfold softThreshold
  simp only [sub_zero, add_zero]
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, min_eq_right h, add_zero]
  · rw [max_eq_right h, min_eq_left h, zero_add]

def truncate {d : ℕ} (z : ℕ → Cube d) (n : ℕ) : Cube d :=
  fun j =>
    ⟨softThreshold (threshold z n) (z n j), soft_in_interval (threshold_nonneg z n) (z n j).2⟩

theorem continuous_truncate (d : ℕ) :
    Continuous (fun z : ℕ → Cube d => truncate z) := by
  apply continuous_pi
  intro n
  apply continuous_pi
  intro j
  apply Continuous.subtype_mk
  have value : Continuous (fun z : ℕ → Cube d => (z n j : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply n))
  exact ((value.sub (threshold_continuous d n)).max continuous_const).add
    ((value.add (threshold_continuous d n)).min continuous_const)

private theorem mass_threshold_of_ne_zero {d n : ℕ} (z : ℕ → Cube d)
    (nonzero : truncate z n ≠ zeroCube d) : threshold z n < mass (z n) := by
  by_contra! h
  apply nonzero
  funext j
  apply Subtype.ext
  exact soft_zero_of_abs_le ((abs_coordinate_le_mass (z n) j).trans h)

theorem at_most_one_nonzero {d : ℕ} (z : ℕ → Cube d) {n m : ℕ} (hm : m ≠ n) :
    truncate z n = zeroCube d ∨ truncate z m = zeroCube d := by
  by_contra! ⟨hnz, hmz⟩
  have left : weight m * mass (z m) < weight n * mass (z n) :=
    (other_mass_le z hm).trans_lt
      (mul_lt_mul_of_pos_left (mass_threshold_of_ne_zero z hnz) (weight_pos n))
  have right : weight n * mass (z n) < weight m * mass (z m) :=
    (other_mass_le z hm.symm).trans_lt
      (mul_lt_mul_of_pos_left (mass_threshold_of_ne_zero z hmz) (weight_pos m))
  exact (lt_asymm left) right

theorem fixes_coordinate_wedge {d : ℕ} (z : ℕ → Cube d)
    (supported : ∀ n m, n ≠ m → z n = zeroCube d ∨ z m = zeroCube d) :
    truncate z = z := by
  funext n j
  apply Subtype.ext
  by_cases hz : z n = zeroCube d
  · have hval : (z n j : ℝ) = 0 := by rw [hz]; rfl
    change softThreshold (threshold z n) (z n j) = (z n j : ℝ)
    rw [hval]
    exact soft_zero_of_abs_le (by simpa using threshold_nonneg z n)
  · have hides (m : ℕ) : otherScore z n m = 0 := by
      by_cases hm : m = n
      · simp [otherScore, hm]
      · have other : z m = zeroCube d :=
          (supported n m (Ne.symm hm)).resolve_left hz
        simp [otherScore, hm, other, mass_zero]
    have thresh : threshold z n = 0 := by simp [threshold, hides]
    change softThreshold (threshold z n) (z n j) = (z n j : ℝ)
    rw [thresh, soft_zero_threshold]



private theorem cube_product_tietze (d : ℕ) : TietzeExtension.{u} (ℕ → Cube d) := by
  let : TietzeExtension.{u} (Set.Icc (-1 : ℝ) 1) := by
    apply TietzeExtension.of_retract (Z := ℝ)
      ⟨Subtype.val, continuous_subtype_val⟩
      ⟨Set.projIcc (-1 : ℝ) 1 (by norm_num), continuous_projIcc⟩
    ext x
    exact congrArg Subtype.val (Set.projIcc_val (by norm_num : (-1 : ℝ) ≤ 1) x)
  infer_instance

/-- A based retract of a finite cube gives an absolute retract on its
countable coordinate wedge. The displayed subtype is definitionally the
space of `ShrinkingWedge.Space`. -/
theorem coordinate_wedge_tietze
    {K : Type*} [TopologicalSpace K] {d : ℕ} (a : K)
    (encode : C(K, Cube d)) (decode : C(Cube d, K))
    (decode_encode : ∀ x, decode (encode x) = x)
    (encode_apex : encode a = zeroCube d) :
    TietzeExtension.{u} {x : ℕ → K // ∀ i j : ℕ, i ≠ j → x i = a ∨ x j = a} := by
  let W := {x : ℕ → K // ∀ i j : ℕ, i ≠ j → x i = a ∨ x j = a}
  have decode_zero : decode (zeroCube d) = a := by rw [← encode_apex, decode_encode]
  let intoCube : C(W, ℕ → Cube d) :=
    ⟨fun x n => encode (x.1 n), continuous_pi (fun n =>
      encode.continuous.comp ((continuous_apply n).comp continuous_subtype_val))⟩
  let out (z : ℕ → Cube d) : ℕ → K := fun n => decode (truncate z n)
  have support (z : ℕ → Cube d) : ∀ i j : ℕ, i ≠ j → out z i = a ∨ out z j = a := by
    intro i j distinct
    rcases at_most_one_nonzero z distinct.symm with first | second
    · left
      simp only [out, first, decode_zero]
    · right
      simp only [out, second, decode_zero]
  let back : C((ℕ → Cube d), W) :=
    ⟨fun z => ⟨out z, support z⟩,
      (continuous_pi (fun n =>
        decode.continuous.comp ((continuous_apply n).comp (continuous_truncate d)))).subtype_mk _⟩
  have left_inv : back.comp intoCube = ContinuousMap.id W := by
    ext x : 1
    apply Subtype.ext
    funext n
    have base_support : ∀ i j : ℕ, i ≠ j →
        intoCube x i = zeroCube d ∨ intoCube x j = zeroCube d := by
      intro i j distinct
      rcases x.property i j distinct with first | second
      · left
        change encode (x.1 i) = zeroCube d
        rw [first, encode_apex]
      · right
        change encode (x.1 j) = zeroCube d
        rw [second, encode_apex]
    change decode (truncate (intoCube x) n) = x.1 n
    rw [fixes_coordinate_wedge (intoCube x) base_support]
    exact decode_encode (x.1 n)
  let := cube_product_tietze.{u} d
  exact TietzeExtension.of_retract intoCube back left_inv

end

end SimplePathObstruction.CubeRetraction

namespace SimplePathObstruction.FiniteRealization

open Set
open scoped BigOperators

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The part of the standard simplex supported in one finite face. -/
def faceSet (face : Finset V) : Set (stdSimplex ℝ V) :=
  {x | ∀ v, v ∉ face → x v = 0}

/-- A barycentric point belongs to the realization if one facet contains its support. -/
def realizationSet (facets : Finset (Finset V)) : Set (stdSimplex ℝ V) :=
  ⋃ face ∈ facets, faceSet face

abbrev Realization (facets : Finset (Finset V)) := ↥(realizationSet facets)

theorem mem_realizationSet {facets : Finset (Finset V)} {x : stdSimplex ℝ V} :
    x ∈ realizationSet facets ↔ ∃ face ∈ facets, ∀ v, v ∉ face → x v = 0 := by
  simp only [realizationSet, mem_iUnion, faceSet, mem_ofPred_eq, exists_prop]

theorem isClosed_faceSet (face : Finset V) : IsClosed (faceSet face) := by
  have eq : faceSet face = ⋂ w : {v : V // v ∉ face}, {x : stdSimplex ℝ V | x w.val = 0} := by
    ext x
    constructor
    · intro hx
      exact mem_iInter.mpr fun w => hx w.val w.property
    · intro hx v hv
      exact mem_iInter.mp hx ⟨v, hv⟩
  rw [eq]
  refine isClosed_iInter fun w => ?_
  have coord : Continuous (fun x : stdSimplex ℝ V => x w.val) :=
    (continuous_apply w.val).comp continuous_subtype_val
  exact isClosed_eq coord continuous_const

theorem isCompact_realizationSet (facets : Finset (Finset V)) :
    IsCompact (realizationSet facets) := by
  unfold realizationSet
  exact facets.isCompact_biUnion fun face _ => (isClosed_faceSet face).isCompact

instance realizationCompactSpace (facets : Finset (Finset V)) :
    CompactSpace (Realization facets) :=
  isCompact_iff_compactSpace.mp (isCompact_realizationSet facets)

theorem point_ext {facets : Finset (Finset V)} {x y : Realization facets}
    (h : ∀ v, x.val v = y.val v) : x = y :=
  Subtype.ext (stdSimplex.ext (funext h))

/-- Every source facet has its image inside a target facet. -/
def FaceBound (f : V → W) (source : Finset (Finset V)) (target : Finset (Finset W)) : Prop :=
  ∀ face ∈ source, ∃ imageFace ∈ target, ∀ v ∈ face, f v ∈ imageFace

omit [Fintype V] [Fintype W] in
theorem faceBound_of_image [DecidableEq W] {f : V → W}
    {source : Finset (Finset V)} {target : Finset (Finset W)}
    (projects : ∀ face ∈ source, face.image f ∈ target) :
    FaceBound f source target :=
  fun face hface => ⟨face.image f, projects face hface, fun _ hv => Finset.mem_image_of_mem f hv⟩

private theorem map_mem {f : V → W} {source : Finset (Finset V)} {target : Finset (Finset W)}
    (bound : FaceBound f source target) (x : Realization source) :
    stdSimplex.map f x.val ∈ realizationSet target := by
  classical
  obtain ⟨face, hface, zero⟩ := mem_realizationSet.mp x.property
  obtain ⟨imageFace, hImage, mapsTo⟩ := bound face hface
  refine mem_realizationSet.mpr ⟨imageFace, hImage, fun w hw => ?_⟩
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro v hv
  apply zero v
  intro hvFace
  have heq : f v = w := (Finset.mem_filter.mp hv).2
  exact hw (heq ▸ mapsTo v hvFace)

/-- A map of vertices with a facet bound induces a continuous barycentric map. -/
noncomputable def map {f : V → W} {source : Finset (Finset V)} {target : Finset (Finset W)}
    (bound : FaceBound f source target) : C(Realization source, Realization target) where
  toFun x := ⟨stdSimplex.map f x.val, map_mem bound x⟩
  continuous_toFun :=
    ((stdSimplex.continuous_map (S := ℝ) f).comp continuous_subtype_val).subtype_mk _

theorem map_apply [DecidableEq W] {f : V → W}
    {source : Finset (Finset V)} {target : Finset (Finset W)}
    (bound : FaceBound f source target) (x : Realization source) (w : W) :
    (map bound x).val w = ∑ v ∈ Finset.univ.filter (fun v => f v = w), x.val v := by
  change stdSimplex.map f x.val w = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]

section Projection

variable {Sheet : Type*} [Fintype Sheet] [DecidableEq V]
variable {facets : Finset (Finset V)} {lifts : Finset (Finset (V × Sheet))}

/-- Forget the sheet of each vertex. -/
noncomputable def projection (projects : ∀ face ∈ lifts, face.image Prod.fst ∈ facets) :
    C(Realization lifts, Realization facets) :=
  map (faceBound_of_image projects)

/-- The coordinate at a base vertex is the sum of its lifted coordinates. -/
theorem projection_apply (projects : ∀ face ∈ lifts, face.image Prod.fst ∈ facets)
    (x : Realization lifts) (v : V) :
    (projection projects x).val v = ∑ s : Sheet, x.val (v, s) := by
  have fiber : (Finset.univ.filter (fun w : V × Sheet => w.1 = v)) =
      ({v} : Finset V) ×ˢ (Finset.univ : Finset Sheet) := by
    ext w
    constructor
    · intro hw
      exact Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr (Finset.mem_filter.mp hw).2, Finset.mem_univ _⟩
    · intro hw
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_singleton.mp (Finset.mem_product.mp hw).1⟩
  rw [projection, map_apply, fiber, Finset.sum_product, Finset.sum_singleton]

end Projection

end SimplePathObstruction.FiniteRealization

/-!
A retraction from an open neighborhood of a finite barycentric realization.

For a simplex point, choose the facet with smallest maximum coordinate
outside that facet. Subtract this maximum and truncate at zero before
renormalizing. A positive coordinate must then lie in the chosen facet.
-/

open Set

namespace SimplePathObstruction.FacetRetraction

noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

private def outsideMax (f : Finset V) (x : stdSimplex ℝ V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun v => if v ∈ f then 0 else x v)

private theorem continuous_outsideMax (f : Finset V) : Continuous (outsideMax f) := by
  unfold outsideMax
  apply Continuous.finset_sup'_apply
  intro v _
  by_cases h : v ∈ f
  · simpa [h] using (continuous_const : Continuous (fun _ : stdSimplex ℝ V => (0 : ℝ)))
  · have coord : Continuous (fun x : stdSimplex ℝ V => x v) :=
      (continuous_apply v).comp continuous_subtype_val
    simpa only [if_neg h] using coord

private theorem outsideMax_nonneg (f : Finset V) (x : stdSimplex ℝ V) : 0 ≤ outsideMax f x := by
  obtain ⟨v⟩ : Nonempty V := inferInstance
  have h :
      (if v ∈ f then 0 else x v) ≤ outsideMax f x := by
    unfold outsideMax
    exact Finset.le_sup' (fun w => if w ∈ f then 0 else x w) (Finset.mem_univ v)
  exact (show 0 ≤ (if v ∈ f then 0 else x v) by split <;> simp).trans h

private def cutoff (facets : Finset (Finset V)) (hasFacet : facets.Nonempty)
    (x : stdSimplex ℝ V) : ℝ :=
  facets.inf' hasFacet (fun f => outsideMax f x)

private theorem cutoff_continuous (facets : Finset (Finset V)) (hasFacet : facets.Nonempty) :
    Continuous (cutoff facets hasFacet) := by
  unfold cutoff
  exact Continuous.finset_inf'_apply hasFacet (fun f _ => continuous_outsideMax f)

private theorem cutoff_nonneg (facets : Finset (Finset V)) (hasFacet : facets.Nonempty)
    (x : stdSimplex ℝ V) : 0 ≤ cutoff facets hasFacet x := by
  unfold cutoff
  exact Finset.le_inf' _ _ (fun f _ => outsideMax_nonneg f x)

private def positiveCoordinate (facets : Finset (Finset V)) (hasFacet : facets.Nonempty)
    (x : stdSimplex ℝ V) (v : V) : ℝ :=
  max (x v - cutoff facets hasFacet x) 0

private theorem continuous_positiveCoordinate (facets : Finset (Finset V))
    (hasFacet : facets.Nonempty) (v : V) :
    Continuous (fun x => positiveCoordinate facets hasFacet x v) := by
  let coordinate : stdSimplex ℝ V → ℝ := fun x => x v
  have hcoord : Continuous coordinate := (continuous_apply v).comp continuous_subtype_val
  exact (hcoord.sub (cutoff_continuous facets hasFacet)).max continuous_const

private def total (facets : Finset (Finset V)) (hasFacet : facets.Nonempty)
    (x : stdSimplex ℝ V) : ℝ :=
  ∑ v : V, positiveCoordinate facets hasFacet x v

private theorem continuous_total (facets : Finset (Finset V)) (hasFacet : facets.Nonempty) :
    Continuous (total facets hasFacet) := by
  unfold total
  exact continuous_finsetSum _ (fun v _ => continuous_positiveCoordinate facets hasFacet v)

private def supported (facets : Finset (Finset V)) : Set (stdSimplex ℝ V) :=
  {x | ∃ f ∈ facets, ∀ v, v ∉ f → x v = 0}

private theorem raw_fixes (facets : Finset (Finset V)) (hasFacet : facets.Nonempty)
    {x : stdSimplex ℝ V} (hx : x ∈ supported facets) :
    ∀ v, positiveCoordinate facets hasFacet x v = x v := by
  obtain ⟨f, hf, outside⟩ := hx
  have hf0 : outsideMax f x ≤ 0 := by
    unfold outsideMax
    apply Finset.sup'_le
    intro v _
    by_cases h : v ∈ f
    · simp [h]
    · simp [h, outside v h]
  have hcut : cutoff facets hasFacet x = 0 :=
    le_antisymm ((Finset.inf'_le (fun f => outsideMax f x) hf).trans hf0)
      (cutoff_nonneg facets hasFacet x)
  intro v
  simp [positiveCoordinate, hcut]

theorem exists_neighborhood_retraction (facets : Finset (Finset V))
    (hasFacet : facets.Nonempty) :
    ∃ (U : Set (stdSimplex ℝ V)) (included : supported facets ⊆ U),
      IsOpen U ∧ ∃ (r : C(U, supported facets)),
        ∀ x : supported facets, r ⟨x.1, included x.2⟩ = x := by
  let U : Set (stdSimplex ℝ V) := {x | 0 < total facets hasFacet x}
  have mass_fixed (x : supported facets) : total facets hasFacet x.1 = 1 := by
    unfold total
    simp only [raw_fixes facets hasFacet x.2]
    exact x.1.2.2
  have inside : supported facets ⊆ U := by
    intro x hx
    change 0 < total facets hasFacet x
    rw [mass_fixed ⟨x, hx⟩]
    norm_num
  let normalized (x : U) : stdSimplex ℝ V :=
    ⟨fun v => positiveCoordinate facets hasFacet x.1 v / total facets hasFacet x.1,
      ⟨fun v => div_nonneg (le_max_right _ _) x.2.le, by
        rw [← Finset.sum_div]
        exact div_self x.2.ne'⟩⟩
  have bound (x : U) : normalized x ∈ supported facets := by
    obtain ⟨f, hf, eq⟩ := Finset.exists_mem_eq_inf' hasFacet (fun f => outsideMax f x.1)
    refine ⟨f, hf, fun v hv => ?_⟩
    have max_le : x.1 v ≤ cutoff facets hasFacet x.1 := by
      rw [show cutoff facets hasFacet x.1 = outsideMax f x.1 from eq]
      simpa only [outsideMax, if_neg hv] using
        (Finset.le_sup' (fun w => if w ∈ f then 0 else x.1 w) (Finset.mem_univ v))
    change max (x.1 v - cutoff facets hasFacet x.1) 0 / total facets hasFacet x.1 = 0
    simp [max_eq_right (sub_nonpos.2 max_le)]
  have normalized_cont : Continuous normalized := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    exact ((continuous_positiveCoordinate facets hasFacet v).comp continuous_subtype_val).div
      ((continuous_total facets hasFacet).comp continuous_subtype_val) (fun x => x.2.ne')
  refine ⟨U, inside, isOpen_lt continuous_const (continuous_total facets hasFacet),
    ⟨fun x => ⟨normalized x, bound x⟩, normalized_cont.subtype_mk _⟩, ?_⟩
  intro x
  apply Subtype.ext
  apply Subtype.ext
  funext v
  change positiveCoordinate facets hasFacet x.1 v / total facets hasFacet x.1 = x.1 v
  rw [raw_fixes facets hasFacet x.2, mass_fixed, div_one]

end

end SimplePathObstruction.FacetRetraction

/-! A projection inducing a simplicial isomorphism on each closed star gives
a covering map between the finite barycentric realizations. -/

namespace SimplePathObstruction.SimplicialCover

open Set Topology FiniteRealization
open scoped BigOperators

noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def incident {T : Type*} [DecidableEq T] (facets : Finset (Finset T)) (v : T) :
    Finset (Finset T) :=
  facets.filter fun face => v ∈ face

def starVertices {T : Type*} [DecidableEq T] (facets : Finset (Finset T)) (v : T) :
    Finset T :=
  (incident facets v).biUnion id

theorem mem_incident_iff {T : Type*} [DecidableEq T] (facets : Finset (Finset T))
    (v : T) (face : Finset T) : face ∈ incident facets v ↔ face ∈ facets ∧ v ∈ face :=
  Finset.mem_filter

theorem mem_starVertices_iff {T : Type*} [DecidableEq T] (facets : Finset (Finset T))
    (v w : T) : w ∈ starVertices facets v ↔ ∃ face ∈ facets, v ∈ face ∧ w ∈ face := by
  change w ∈ (incident facets v).biUnion id ↔ _
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨face, member, hw⟩
    have both := (mem_incident_iff facets v face).mp member
    exact ⟨face, both.1, both.2, hw⟩
  · rintro ⟨face, member, hv, hw⟩
    exact ⟨face, (mem_incident_iff facets v face).mpr ⟨member, hv⟩, hw⟩

def openStar {T : Type*} [Fintype T] (facets : Finset (Finset T)) (v : T) :
    Set (Realization facets) :=
  {x | 0 < x.val v}

theorem isOpen_openStar {T : Type*} [Fintype T] (facets : Finset (Finset T)) (v : T) :
    IsOpen (openStar facets v) :=
  isOpen_lt continuous_const ((continuous_apply v).comp
    (continuous_subtype_val.comp continuous_subtype_val))

private theorem support_in_incident {T : Type*} [Fintype T] [DecidableEq T]
    {facets : Finset (Finset T)} {v : T} {x : Realization facets}
    (positive : x ∈ openStar facets v) :
    ∃ face ∈ incident facets v, ∀ i, i ∉ face → x.val i = 0 := by
  obtain ⟨face, member, outside⟩ := mem_realizationSet.mp x.property
  have hv : v ∈ face := by
    by_contra hv
    exact positive.ne' (outside v hv)
  exact ⟨face, Finset.mem_filter.mpr ⟨member, hv⟩, outside⟩

private theorem mem_starVertices_of_nonzero {T : Type*} [Fintype T] [DecidableEq T]
    {facets : Finset (Finset T)} {v : T} {x : Realization facets}
    (positive : x ∈ openStar facets v) {i : T} (nz : x.val i ≠ 0) :
    i ∈ starVertices facets v := by
  obtain ⟨face, member, outside⟩ := support_in_incident positive
  exact Finset.mem_biUnion.mpr ⟨face, member, by simpa using (fun h => nz (outside i h))⟩

private theorem map_eq_on_nonzero {A D : Type*} [Fintype A] [Fintype D]
    [DecidableEq D] (x : stdSimplex ℝ A) {f g : A → D}
    (agree : ∀ i, x i ≠ 0 → f i = g i) :
    stdSimplex.map f x = stdSimplex.map g x := by
  apply stdSimplex.ext
  funext j
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : x i = 0
  · simp [hz]
  · rw [agree i hz]

private theorem coordinate_le_map {A D : Type*} [Fintype A] [Fintype D]
    [DecidableEq D] (f : A → D) (x : stdSimplex ℝ A) (i : A) :
    x i ≤ stdSimplex.map f x (f i) := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.single_le_sum (fun j _ => x.2.1 j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)

private theorem mapped_coordinate_zero {A D : Type*} [Fintype A] [Fintype D]
    [DecidableEq D] (f : A → D) (x : stdSimplex ℝ A) (j : D)
    (zero : ∀ i, f i = j → x i = 0) :
    stdSimplex.map f x j = 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero (fun i hi => zero i (Finset.mem_filter.mp hi).2)

structure StarCertificate (f : W → V) (up : Finset (Finset W))
    (down : Finset (Finset V)) (w : W) : Prop where
  face_image :
    (incident up w).image (·.image f) = incident down (f w)
  vertex_image :
    (starVertices up w).image f = starVertices down (f w)
  vertex_card :
    (starVertices up w).card = (starVertices down (f w)).card

omit [Fintype V] [Fintype W] in
/-- It suffices to lift each incident face and to have a single lift for
each incident vertex. This formulation works with explicit edge transport. -/
theorem starCertificate_of_face_lifts {f : W → V}
    {up : Finset (Finset W)} {down : Finset (Finset V)} {w : W}
    (projects : ∀ face ∈ up, face.image f ∈ down)
    (lifts : ∀ face ∈ incident down (f w), ∃ lifted ∈ incident up w, lifted.image f = face)
    (unique : Set.InjOn f (starVertices up w : Set W)) :
    StarCertificate f up down w := by
  have faceImage : (incident up w).image (·.image f) = incident down (f w) := by
    ext face
    constructor
    · intro h
      obtain ⟨lifted, hlifted, rfl⟩ := Finset.mem_image.mp h
      have hm := Finset.mem_filter.mp hlifted
      exact Finset.mem_filter.mpr ⟨projects lifted hm.1, Finset.mem_image_of_mem f hm.2⟩
    · intro h
      obtain ⟨lifted, hlifted, heq⟩ := lifts face h
      exact Finset.mem_image.mpr ⟨lifted, hlifted, heq⟩
  have vertexImage : (starVertices up w).image f = starVertices down (f w) := by
    ext v
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨face, hf, haf⟩ := Finset.mem_biUnion.mp ha
      have hprojected : face.image f ∈ incident down (f w) := by
        rw [← faceImage]
        exact Finset.mem_image_of_mem _ hf
      exact Finset.mem_biUnion.mpr ⟨face.image f, hprojected, Finset.mem_image_of_mem f haf⟩
    · intro h
      obtain ⟨face, hf, hv⟩ := Finset.mem_biUnion.mp h
      obtain ⟨lifted, hlifted, heq⟩ := lifts face hf
      obtain ⟨a, ha, heq'⟩ := Finset.mem_image.mp (by rwa [heq] : v ∈ lifted.image f)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_biUnion.mpr ⟨lifted, hlifted, ha⟩, heq'⟩
  refine ⟨faceImage, vertexImage, ?_⟩
  rw [← vertexImage, Finset.card_image_of_injOn unique]

omit [Fintype V] [Fintype W] in
theorem starCertificate_of_lifts_on_facets {f : W → V}
    {up : Finset (Finset W)} {down : Finset (Finset V)} {w : W}
    (projects : ∀ face ∈ up, face.image f ∈ down)
    (lifts : ∀ face ∈ down, f w ∈ face → ∃ lifted ∈ up, w ∈ lifted ∧ lifted.image f = face)
    (unique : Set.InjOn f (starVertices up w : Set W)) :
    StarCertificate f up down w := by
  apply starCertificate_of_face_lifts projects ?_ unique
  intro face member
  obtain ⟨inDown, contains⟩ := (mem_incident_iff down (f w) face).mp member
  obtain ⟨lifted, inUp, containsLift, agrees⟩ := lifts face inDown contains
  exact ⟨lifted, (mem_incident_iff up w lifted).mpr ⟨inUp, containsLift⟩, agrees⟩

theorem homeomorph_openStar {f : W → V}
    {up : Finset (Finset W)} {down : Finset (Finset V)} {w : W}
    (bound : FaceBound f up down) (cert : StarCertificate f up down w)
    (hw : w ∈ starVertices up w) :
    ∃ H : openStar up w ≃ₜ openStar down (f w),
      ∀ x : openStar up w, (H x).val = map bound x.val := by
  let source : Finset W := starVertices up w
  let target : Finset V := starVertices down (f w)
  have inject : Set.InjOn f (source : Set W) := by
    apply Finset.card_image_iff.mp
    change ((starVertices up w).image f).card = (starVertices up w).card
    rw [cert.vertex_image, ← cert.vertex_card]
  have has_lift (i : V) (hi : i ∈ target) : ∃ j ∈ source, f j = i := by
    have mid : i ∈ source.image f := by
      change i ∈ (starVertices up w).image f
      rwa [cert.vertex_image]
    exact Finset.mem_image.mp mid
  let g (i : V) : W := if hi : i ∈ target then (has_lift i hi).choose else w
  have lift_properties (i : V) (hi : i ∈ target) : g i ∈ source ∧ f (g i) = i := by
    simp only [g, dif_pos hi]
    exact (has_lift i hi).choose_spec
  have inverse_on_source (j : W) (hj : j ∈ source) : g (f j) = j := by
    have hmem : f j ∈ target := by
      change f j ∈ starVertices down (f w)
      rw [← cert.vertex_image]
      exact Finset.mem_image_of_mem f hj
    obtain ⟨mem, project⟩ := lift_properties (f j) hmem
    exact inject mem hj project
  let toStar (x : openStar up w) : openStar down (f w) :=
    ⟨map bound x.val,
      lt_of_lt_of_le x.2 (coordinate_le_map f x.val.val w)⟩
  let simplexUp (x : openStar down (f w)) : stdSimplex ℝ W :=
    stdSimplex.map g x.val.val
  have realizes (x : openStar down (f w)) : simplexUp x ∈ realizationSet up := by
    obtain ⟨face, mem, outside⟩ := support_in_incident x.2
    have face_mem_image : face ∈ (incident up w).image (·.image f) := by
      rwa [cert.face_image]
    obtain ⟨upFace, hup, img⟩ := Finset.mem_image.mp face_mem_image
    refine mem_realizationSet.mpr ⟨upFace, (Finset.mem_filter.mp hup).1, fun j hj => ?_⟩
    apply mapped_coordinate_zero g x.val.val j
    intro i hi
    apply outside i
    intro in_face
    obtain ⟨k, hk, fk⟩ := Finset.mem_image.mp (by rwa [img] : i ∈ upFace.image f)
    have hs : k ∈ source := Finset.mem_biUnion.mpr ⟨upFace, hup, hk⟩
    have lift_eq : g i = k := by rw [← fk, inverse_on_source k hs]
    exact hj (hi ▸ (lift_eq.symm ▸ hk))
  let fromStar (x : openStar down (f w)) : openStar up w :=
    ⟨⟨simplexUp x, realizes x⟩, by
      change 0 < stdSimplex.map g x.val.val w
      have hle := coordinate_le_map g x.val.val (f w)
      rw [inverse_on_source w hw] at hle
      exact lt_of_lt_of_le x.2 hle⟩
  have forward_cont : Continuous toStar :=
    ((map bound).continuous.comp continuous_subtype_val).subtype_mk _
  have backward_cont : Continuous fromStar :=
    (((stdSimplex.continuous_map g).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  refine ⟨⟨⟨toStar, fromStar, ?_, ?_⟩, forward_cont, backward_cont⟩, fun _ => rfl⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change stdSimplex.map g (stdSimplex.map f x.val.val) = x.val.val
    rw [stdSimplex.map_comp_apply]
    calc
      _ = stdSimplex.map id x.val.val :=
        map_eq_on_nonzero x.val.val (fun j nz => inverse_on_source j (mem_starVertices_of_nonzero x.2 nz))
      _ = _ := stdSimplex.map_id_apply _
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change stdSimplex.map f (stdSimplex.map g x.val.val) = x.val.val
    rw [stdSimplex.map_comp_apply]
    calc
      _ = stdSimplex.map id x.val.val :=
        map_eq_on_nonzero x.val.val (fun i nz => (lift_properties i (mem_starVertices_of_nonzero x.2 nz)).2)
      _ = _ := stdSimplex.map_id_apply _

theorem existsUnique_lift_openStar {f : W → V}
    {up : Finset (Finset W)} {down : Finset (Finset V)} {w : W}
    (bound : FaceBound f up down) (cert : StarCertificate f up down w)
    (present : ∃ face ∈ up, w ∈ face) {x : Realization down}
    (hx : 0 < x.val (f w)) :
    ∃! y : Realization up, map bound y = x ∧ 0 < y.val w := by
  obtain ⟨face, inFacet, belongs⟩ := present
  have hw := (mem_starVertices_iff up w w).mpr ⟨face, inFacet, belongs, belongs⟩
  obtain ⟨H, agrees⟩ := homeomorph_openStar bound cert hw
  let point : openStar down (f w) := ⟨x, hx⟩
  let lift := H.symm point
  refine ⟨lift.val, ⟨?_, lift.property⟩, ?_⟩
  · exact (agrees lift).symm.trans (congrArg Subtype.val (H.apply_symm_apply point))
  · intro y hy
    let yStar : openStar up w := ⟨y, hy.2⟩
    have eq : H yStar = point := Subtype.ext ((agrees yStar).trans hy.1)
    exact congrArg Subtype.val (H.injective (eq.trans (H.apply_symm_apply point).symm))

theorem isCoveringMap_of_star_certificates {f : W → V}
    {up : Finset (Finset W)} {down : Finset (Finset V)}
    (bound : FaceBound f up down) (certificates : ∀ w, StarCertificate f up down w) :
    IsCoveringMap (map bound : Realization up → Realization down) := by
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  have exists_positive : ∃ w, 0 < x.val w := by
    by_contra! not_positive
    have all_zero : ∀ w, x.val w = 0 := fun w => le_antisymm (not_positive w) (x.val.2.1 w)
    have total : ∑ w, x.val w = 1 := x.val.2.2
    simp [all_zero] at total
  obtain ⟨w, positive⟩ := exists_positive
  have source_nonempty : w ∈ starVertices up w :=
    mem_starVertices_of_nonzero positive positive.ne'
  obtain ⟨H, agrees⟩ := homeomorph_openStar bound (certificates w) source_nonempty
  refine ⟨openStar up w, (isOpen_openStar up w).mem_nhds positive, ?_⟩
  have ho : IsOpenEmbedding (Subtype.val ∘ H) :=
    (isOpen_openStar down (f w)).isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding
  convert ho using 1
  exact funext (fun x => (agrees x).symm)

end

end SimplePathObstruction.SimplicialCover

/-! Edge-path connectivity of a finite complex implies path connectivity of
its barycentric realization. The argument joins a realized point to a vertex
of a facet containing it by a simplex line segment. -/

namespace SimplePathObstruction.ConnectedRealization

open FiniteRealization Set Topology

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def adjacent (facets : Finset (Finset V)) (v w : V) : Prop :=
  ∃ face ∈ facets, v ∈ face ∧ w ∈ face

omit [DecidableEq V] in
private theorem joined_in_face {facets : Finset (Finset V)} {face : Finset V}
    (member : face ∈ facets) (x y : Realization facets)
    (hx : x.val ∈ faceSet face) (hy : y.val ∈ faceSet face) : Joined x y := by
  let support : Set (V → ℝ) := {z | ∀ v, v ∉ face → z v = 0}
  let C := stdSimplex ℝ V ∩ support
  have convexSupport : Convex ℝ support := by
    intro u hu v hv a b _ _ _
    change ∀ i, i ∉ face → (a • u + b • v) i = 0
    intro i hi
    simp [Pi.add_apply, Pi.smul_apply, hu i hi, hv i hi]
  have convexC : Convex ℝ C := (convex_stdSimplex ℝ V).inter convexSupport
  have x_mem : x.val.val ∈ C := ⟨x.val.2, hx⟩
  have y_mem : y.val.val ∈ C := ⟨y.val.2, hy⟩
  have pathC : JoinedIn C x.val.val y.val.val :=
    (convexC.isPathConnected ⟨x.val.val, x_mem⟩).joinedIn x.val.val x_mem y.val.val y_mem
  let intoRealization : C → Realization facets := fun z =>
    ⟨⟨z.1, z.2.1⟩, mem_realizationSet.mpr ⟨face, member, z.2.2⟩⟩
  have continuousInto : Continuous intoRealization :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _
  exact pathC.joined_subtype.map continuousInto

private theorem vertex_in_face {face : Finset V} {v : V} (hv : v ∈ face) :
    stdSimplex.vertex (S := ℝ) v ∈ faceSet face := by
  intro i hi
  have ne : i ≠ v := fun eq => hi (eq ▸ hv)
  simp [stdSimplex.vertex_coe, Pi.single_eq_of_ne ne]

def vertexPoint {facets : Finset (Finset V)} (v : V)
    (present : ∃ f ∈ facets, v ∈ f) : Realization facets :=
  ⟨stdSimplex.vertex v,
    mem_realizationSet.mpr (by
      obtain ⟨f, hf, hv⟩ := present
      exact ⟨f, hf, vertex_in_face hv⟩)⟩

theorem connected_of_vertex_reachability {facets : Finset (Finset V)} (root : V)
    (present : ∀ v : V, ∃ f ∈ facets, v ∈ f)
    (reaches : ∀ v, Relation.ReflTransGen (adjacent facets) root v) :
    ConnectedSpace (Realization facets) := by
  let point (v : V) := vertexPoint v (present v)
  have joined_vertices (v : V) (reach : Relation.ReflTransGen (adjacent facets) root v) :
      Joined (point root) (point v) := by
    induction reach with
    | refl => exact Joined.refl _
    | @tail u v prior edge ih =>
      obtain ⟨face, hf, hu, hv⟩ := edge
      exact ih.trans (joined_in_face hf (point u) (point v)
        (vertex_in_face hu) (vertex_in_face hv))
  have joined_point (x : Realization facets) : Joined (point root) x := by
    obtain ⟨face, hf, hx⟩ := mem_realizationSet.mp x.property
    have nonempty : face.Nonempty := by
      by_contra empty
      have all_zero : ∀ v, x.val v = 0 := fun v => hx v fun hv => empty ⟨v, hv⟩
      have total : ∑ v, x.val v = 1 := x.val.2.2
      simp [all_zero] at total
    obtain ⟨v, hv⟩ := nonempty
    exact (joined_vertices v (reaches v)).trans
      (joined_in_face hf (point v) x (vertex_in_face hv) hx)
  let : PathConnectedSpace (Realization facets) :=
    ⟨⟨point root⟩, fun x y => (joined_point x).symm.trans (joined_point y)⟩
  infer_instance

end

end SimplePathObstruction.ConnectedRealization

/-!
Finite simplicial data for the braid presentation complex and its three-sheeted cover.

The graph consists of the two triangles 0–1–2–0 and 0–3–4–0, initially without
faces. The next eighteen vertices form the top boundary of the collar of the
braid relator. Vertex 23 cones off that boundary. Filling 0–1–2 separately
produces the contractible complex used in the counterexample.
-/

namespace SimplePathObstruction.BraidComplex

abbrev Vertex := Fin 24
abbrev GraphVertex := Fin 5
abbrev Sheet := Fin 3
abbrev Boundary := Fin 18
abbrev Region := Fin 3

def walk : Boundary → GraphVertex :=
  ![0, 1, 2, 0, 3, 4, 0, 1, 2, 0, 4, 3, 0, 2, 1, 0, 4, 3]

def baseVertex (v : GraphVertex) : Vertex := ⟨v.val, by omega⟩

def rimVertex (i : Boundary) : Vertex := ⟨5 + i.val, by omega⟩

def capVertex : Vertex := 23

def transport (u v : GraphVertex) : Equiv.Perm Sheet :=
  if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then Equiv.swap 0 1
  else if (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) then Equiv.swap 1 2
  else Equiv.refl _

private def boundaryIndex (n : ℕ) : Boundary := ⟨n % 18, Nat.mod_lt _ (by decide)⟩

def track : ℕ → Sheet → Sheet
  | 0, s => s
  | i + 1, s => transport (walk (boundaryIndex i)) (walk (boundaryIndex (i + 1))) (track i s)

def baseFace (i : Boundary) (j : Region) : Finset Vertex :=
  let u := baseVertex (walk i)
  let v := baseVertex (walk (i + 1))
  let x := rimVertex i
  let y := rimVertex (i + 1)
  if j = 0 then {u, v, x}
  else if j = 1 then {v, x, y}
  else {x, y, capVertex}

def coverFace (i : Boundary) (j : Region) (s : Sheet) : Finset (Vertex × Sheet) :=
  let u := (baseVertex (walk i), track i.val s)
  let v := (baseVertex (walk (i + 1)), track (i + 1).val s)
  let x := (rimVertex i, s)
  let y := (rimVertex (i + 1), s)
  if j = 0 then {u, v, x}
  else if j = 1 then {v, x, y}
  else {x, y, (capVertex, s)}

theorem projects_face (i : Boundary) (j : Region) (s : Sheet) :
    (coverFace i j s).image Prod.fst = baseFace i j := by
  by_cases h₀ : j = 0
  · simp [coverFace, baseFace, h₀]
  by_cases h₁ : j = 1 <;> simp [coverFace, baseFace, h₀, h₁]

def baseFacets : Finset (Finset Vertex) :=
  ((Finset.univ : Finset Boundary).product (Finset.univ : Finset Region)).image
    (fun ij => baseFace ij.1 ij.2)

def coverFacets : Finset (Finset (Vertex × Sheet)) :=
  (((Finset.univ : Finset Boundary).product (Finset.univ : Finset Region)).product
    (Finset.univ : Finset Sheet)).image (fun ijs => coverFace ijs.1.1 ijs.1.2 ijs.2)

set_option maxRecDepth 20000 in
theorem baseFace_mem (i : Boundary) (j : Region) : baseFace i j ∈ baseFacets := by
  unfold baseFacets
  refine Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩

set_option maxRecDepth 20000 in
theorem coverFace_mem (i : Boundary) (j : Region) (s : Sheet) :
    coverFace i j s ∈ coverFacets := by
  unfold coverFacets
  refine Finset.mem_image.mpr ⟨((i, j), s), ?_, rfl⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
    Finset.mem_univ _⟩

set_option maxRecDepth 20000 in
theorem mem_baseFacets {face : Finset Vertex} (h : face ∈ baseFacets) :
    ∃ (i : Boundary) (j : Region), baseFace i j = face := by
  unfold baseFacets at h
  obtain ⟨⟨i, j⟩, _, eq⟩ := Finset.mem_image.mp h
  exact ⟨i, j, eq⟩

set_option maxRecDepth 20000 in
theorem mem_coverFacets {face : Finset (Vertex × Sheet)} (h : face ∈ coverFacets) :
    ∃ (i : Boundary) (j : Region) (s : Sheet), coverFace i j s = face := by
  unfold coverFacets at h
  obtain ⟨⟨⟨i, j⟩, s⟩, _, eq⟩ := Finset.mem_image.mp h
  exact ⟨i, j, s, eq⟩

def addedDisc : Finset Vertex := {0, 1, 2}

end SimplePathObstruction.BraidComplex

namespace SimplePathObstruction.BraidModel

open Set BraidComplex FiniteRealization
open scoped BigOperators

abbrev Unfilled := Realization baseFacets
abbrev Cover := Realization coverFacets

def filledFacets : Finset (Finset Vertex) := insert addedDisc baseFacets

abbrev Filled := Realization filledFacets

private theorem baseFace_mem (i : Boundary) (j : Region) : baseFace i j ∈ baseFacets :=
  Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩

set_option maxRecDepth 20000 in
theorem cover_projects_to_base (face : Finset (Vertex × Sheet)) (h : face ∈ coverFacets) :
    face.image Prod.fst ∈ baseFacets := by
  unfold coverFacets at h
  obtain ⟨idx, _, same⟩ := Finset.mem_image.mp h
  change coverFace idx.1.1 idx.1.2 idx.2 = face at same
  rw [← same, projects_face]
  exact baseFace_mem idx.1.1 idx.1.2

noncomputable def projection : C(Cover, Unfilled) :=
  FiniteRealization.projection cover_projects_to_base

theorem projection_eq_map :
    projection = FiniteRealization.map (faceBound_of_image cover_projects_to_base) := rfl

theorem projection_apply (x : Cover) (v : Vertex) :
    (projection x).val v = ∑ s : Sheet, x.val (v, s) :=
  FiniteRealization.projection_apply cover_projects_to_base x v

theorem mem_addedDisc_iff (v : Vertex) : v ∈ addedDisc ↔ v = 0 ∨ v = 1 ∨ v = 2 := by
  simp [addedDisc]

set_option maxRecDepth 20000 in
private theorem no_base_contains_disc :
    ∀ face ∈ baseFacets, ¬ addedDisc ⊆ face := by
  have check : ∀ i : Boundary, ∀ j : Region, ¬ addedDisc ⊆ baseFace i j := by
    decide +kernel
  intro face member
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp member
  exact check i j

private theorem sum_supported_disc (u : Vertex → ℝ) (zero : ∀ v, v ∉ addedDisc → u v = 0) :
    (∑ v, u v) = u 0 + (u 1 + u 2) := by
  calc
    _ = ∑ v ∈ addedDisc, u v := (Finset.sum_subset (Finset.subset_univ addedDisc)
      (fun v _ hv => zero v hv)).symm
    _ = _ := by
      change (∑ v ∈ ({0, 1, 2} : Finset Vertex), u v) = _
      rw [Finset.sum_insert (by decide : (0 : Vertex) ∉ ({1, 2} : Finset Vertex)),
        Finset.sum_insert (by decide : (1 : Vertex) ∉ ({2} : Finset Vertex)),
        Finset.sum_singleton]

private noncomputable def barycentricValues (v : Vertex) : ℝ :=
  if v ∈ addedDisc then 1 / 3 else 0

/-- The equal-weight barycenter of the attached triangle. -/
noncomputable def barycenter : Filled := by
  let x : stdSimplex ℝ Vertex :=
    ⟨barycentricValues, fun v => by by_cases h : v ∈ addedDisc <;> simp [barycentricValues, h],
      by
        rw [sum_supported_disc barycentricValues (fun v hv => by simp [barycentricValues, hv])]
        norm_num [barycentricValues, addedDisc]⟩
  exact ⟨x, mem_realizationSet.mpr ⟨addedDisc, Finset.mem_insert_self _ _,
    fun v hv => by
      change barycentricValues v = 0
      simp [barycentricValues, hv]⟩⟩

theorem barycenter_apply (v : Vertex) :
    barycenter.val v = if v ∈ addedDisc then (1 : ℝ) / 3 else 0 := rfl

/-- The relative interior of the added triangle. -/
def diskInterior : Set Filled :=
  {x | 0 < x.val 0 ∧ 0 < x.val 1 ∧ 0 < x.val 2}

private theorem continuous_coord (v : Vertex) : Continuous (fun x : Filled => x.val v) :=
  ((continuous_apply v).comp continuous_subtype_val).comp continuous_subtype_val

theorem isOpen_diskInterior : IsOpen diskInterior :=
  (isOpen_lt continuous_const (continuous_coord 0)).inter
    ((isOpen_lt continuous_const (continuous_coord 1)).inter
      (isOpen_lt continuous_const (continuous_coord 2)))

theorem barycenter_mem_diskInterior : barycenter ∈ diskInterior := by
  norm_num [diskInterior, barycenter_apply, addedDisc]

private theorem disc_subset_of_positive {x : stdSimplex ℝ Vertex} {face : Finset Vertex}
    (zero : ∀ v, v ∉ face → x v = 0)
    (positive : 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2) : addedDisc ⊆ face := by
  intro v hv
  by_contra hmiss
  have hz := zero v hmiss
  rcases (mem_addedDisc_iff v).mp hv with he | he | he
  · exact (ne_of_gt positive.1) (he ▸ hz)
  · exact (ne_of_gt positive.2.1) (he ▸ hz)
  · exact (ne_of_gt positive.2.2) (he ▸ hz)

theorem diskInterior_support {x : Filled} (h : x ∈ diskInterior) :
    x.val ∈ faceSet addedDisc := by
  obtain ⟨face, hface, zero⟩ := mem_realizationSet.mp x.property
  rcases Finset.mem_insert.mp hface with rfl | inBase
  · exact zero
  · exact (no_base_contains_disc face inBase (disc_subset_of_positive zero h)).elim

private theorem disc_edge_covered (v : Vertex) (hv : v ∈ addedDisc) :
    ∃ face ∈ baseFacets, addedDisc.erase v ⊆ face := by
  rcases (mem_addedDisc_iff v).mp hv with rfl | rfl | rfl
  · exact ⟨baseFace 1 0, baseFace_mem 1 0, by decide +kernel⟩
  · exact ⟨baseFace 2 0, baseFace_mem 2 0, by decide +kernel⟩
  · exact ⟨baseFace 0 0, baseFace_mem 0 0, by decide +kernel⟩

theorem unfilled_of_zero (x : Filled) {v : Vertex} (hv : v ∈ addedDisc) (hz : x.val v = 0) :
    x.val ∈ realizationSet baseFacets := by
  obtain ⟨face, hface, zero⟩ := mem_realizationSet.mp x.property
  rcases Finset.mem_insert.mp hface with rfl | inBase
  · obtain ⟨edgeFace, inBase, covers⟩ := disc_edge_covered v hv
    refine mem_realizationSet.mpr ⟨edgeFace, inBase, fun w hw => ?_⟩
    by_cases inside : w ∈ addedDisc
    · have equal : w = v := by
        by_contra ne
        exact hw (covers (Finset.mem_erase.mpr ⟨ne, inside⟩))
      exact equal.symm ▸ hz
    · exact zero w inside
  · exact mem_realizationSet.mpr ⟨face, inBase, zero⟩

private theorem include_mem (x : Unfilled) : x.val ∈ realizationSet filledFacets := by
  obtain ⟨face, inBase, zero⟩ := mem_realizationSet.mp x.property
  exact mem_realizationSet.mpr ⟨face, Finset.mem_insert_of_mem inBase, zero⟩

/-- The inclusion of the unfilled realization in the filled realization. -/
def includeUnfilled : C(Unfilled, Filled) where
  toFun x := ⟨x.val, include_mem x⟩
  continuous_toFun := continuous_subtype_val.subtype_mk include_mem

theorem inclusion_avoids_interior (x : Unfilled) : includeUnfilled x ∉ diskInterior := by
  intro positive
  change 0 < x.val 0 ∧ 0 < x.val 1 ∧ 0 < x.val 2 at positive
  obtain ⟨face, inBase, zero⟩ := mem_realizationSet.mp x.property
  exact no_base_contains_disc face inBase (disc_subset_of_positive zero positive)

abbrev Punctured := {x : Filled // x ≠ barycenter}

noncomputable def includePunctured : C(Unfilled, Punctured) where
  toFun x := ⟨includeUnfilled x, fun equal =>
    inclusion_avoids_interior x (equal.symm ▸ barycenter_mem_diskInterior)⟩
  continuous_toFun := includeUnfilled.continuous.subtype_mk _

private noncomputable def innerMinimum (x : Filled) : ℝ :=
  min (x.val 0) (min (x.val 1) (x.val 2))

private theorem minimum_nonneg (x : Filled) : 0 ≤ innerMinimum x :=
  le_min (stdSimplex.zero_le x.val 0) (le_min (stdSimplex.zero_le x.val 1) (stdSimplex.zero_le x.val 2))

private theorem minimum_pos_iff (x : Filled) : 0 < innerMinimum x ↔ x ∈ diskInterior := by
  change 0 < min (x.val 0) (min (x.val 1) (x.val 2)) ↔
    0 < x.val 0 ∧ 0 < x.val 1 ∧ 0 < x.val 2
  simp only [lt_min_iff]

private theorem minimum_le_coord (x : Filled) {v : Vertex} (hv : v ∈ addedDisc) :
    innerMinimum x ≤ x.val v := by
  rcases (mem_addedDisc_iff v).mp hv with rfl | rfl | rfl
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private theorem minimum_attained (x : Filled) : ∃ v ∈ addedDisc, x.val v = innerMinimum x := by
  rcases min_choice (x.val 0) (min (x.val 1) (x.val 2)) with atZero | later
  · exact ⟨0, (mem_addedDisc_iff 0).mpr (Or.inl rfl), atZero.symm⟩
  · rcases min_choice (x.val 1) (x.val 2) with atOne | atTwo
    · exact ⟨1, (mem_addedDisc_iff 1).mpr (Or.inr (Or.inl rfl)), (later.trans atOne).symm⟩
    · exact ⟨2, (mem_addedDisc_iff 2).mpr (Or.inr (Or.inr rfl)), (later.trans atTwo).symm⟩

private noncomputable def scale (x : Filled) : ℝ := 1 - 3 * innerMinimum x

private theorem scale_positive (x : Punctured) : 0 < scale x.val := by
  let y := x.val
  by_cases gone : innerMinimum y = 0
  · change 0 < 1 - 3 * innerMinimum y
    rw [gone]
    norm_num
  have positive := lt_of_le_of_ne (minimum_nonneg y) (Ne.symm gone)
  have zero : ∀ v, v ∉ addedDisc → y.val v = 0 :=
    diskInterior_support ((minimum_pos_iff y).mp positive)
  have mass : y.val 0 + (y.val 1 + y.val 2) = 1 :=
    (sum_supported_disc (fun v => y.val v) zero).symm.trans (stdSimplex.sum_eq_one y.val)
  have m0 := minimum_le_coord y ((mem_addedDisc_iff 0).mpr (Or.inl rfl))
  have m1 := minimum_le_coord y ((mem_addedDisc_iff 1).mpr (Or.inr (Or.inl rfl)))
  have m2 := minimum_le_coord y ((mem_addedDisc_iff 2).mpr (Or.inr (Or.inr rfl)))
  have upper : innerMinimum y ≤ (1 : ℝ) / 3 := by linarith
  have distinct : innerMinimum y ≠ (1 : ℝ) / 3 := by
    intro equal
    apply x.property
    apply point_ext
    intro v
    change y.val v = barycenter.val v
    rw [barycenter_apply]
    by_cases inside : v ∈ addedDisc
    · rw [if_pos inside]
      rcases (mem_addedDisc_iff v).mp inside with rfl | rfl | rfl <;> linarith
    · rw [if_neg inside]
      exact zero v inside
  change 0 < 1 - 3 * innerMinimum y
  linarith [lt_of_le_of_ne upper distinct]

private noncomputable def correction (x : Filled) (v : Vertex) : ℝ :=
  if v ∈ addedDisc then innerMinimum x else 0

private theorem correction_sum (x : Filled) : (∑ v, correction x v) = 3 * innerMinimum x := by
  rw [sum_supported_disc (correction x) (fun v hv => by simp [correction, hv])]
  simp [correction, addedDisc]
  ring

private noncomputable def radialCoords (x : Punctured) (v : Vertex) : ℝ :=
  (x.val.val v - correction x.val v) / scale x.val

private theorem radialCoords_zero {x : Punctured} {v : Vertex} (hz : x.val.val v = 0) :
    radialCoords x v = 0 := by
  have trimmed : correction x.val v = 0 := by
    by_cases hv : v ∈ addedDisc
    · rw [correction, if_pos hv]
      exact le_antisymm (hz ▸ minimum_le_coord x.val hv) (minimum_nonneg x.val)
    · simp [correction, hv]
  simp [radialCoords, hz, trimmed]

private noncomputable def radialSimplex (x : Punctured) : stdSimplex ℝ Vertex := by
  refine ⟨radialCoords x, ?_, ?_⟩
  · intro v
    apply div_nonneg _ (scale_positive x).le
    apply sub_nonneg.mpr
    by_cases hv : v ∈ addedDisc
    · rw [correction, if_pos hv]
      exact minimum_le_coord x.val hv
    · rw [correction, if_neg hv]
      exact stdSimplex.zero_le x.val.val v
  · unfold radialCoords
    rw [← Finset.sum_div, Finset.sum_sub_distrib, stdSimplex.sum_eq_one x.val.val, correction_sum]
    exact div_self (ne_of_gt (scale_positive x))

private theorem radialSimplex_mem (x : Punctured) :
    radialSimplex x ∈ realizationSet baseFacets := by
  obtain ⟨face, hface, zero⟩ := mem_realizationSet.mp x.val.property
  let target : Filled := ⟨radialSimplex x, mem_realizationSet.mpr
    ⟨face, hface, fun w hw => radialCoords_zero (zero w hw)⟩⟩
  obtain ⟨v, hv, atMinimum⟩ := minimum_attained x.val
  refine unfilled_of_zero target hv ?_
  change radialCoords x v = 0
  rw [radialCoords, correction, if_pos hv, atMinimum, sub_self, zero_div]

private theorem continuous_radialCoords : Continuous radialCoords := by
  apply continuous_pi
  intro v
  have hm : Continuous (fun x : Punctured => innerMinimum x.val) :=
    ((continuous_coord 0).min ((continuous_coord 1).min
      (continuous_coord 2))).comp continuous_subtype_val
  have hd : Continuous (fun x : Punctured => scale x.val) :=
    continuous_const.sub (continuous_const.mul hm)
  have hc : Continuous (fun x : Punctured => correction x.val v) := by
    by_cases hv : v ∈ addedDisc
    · simpa only [correction, if_pos hv] using hm
    · simpa only [correction, if_neg hv] using (continuous_const (y := (0 : ℝ)))
  exact (((continuous_coord v).comp continuous_subtype_val).sub hc).div hd
    (fun x => ne_of_gt (scale_positive x))

/-- Radially retract the punctured filled realization onto the unfilled realization. -/
noncomputable def radialRetraction : C(Punctured, Unfilled) where
  toFun x := ⟨radialSimplex x, radialSimplex_mem x⟩
  continuous_toFun := (continuous_radialCoords.subtype_mk _).subtype_mk _

theorem radialRetraction_include (x : Unfilled) : radialRetraction (includePunctured x) = x := by
  have minZero : innerMinimum (includeUnfilled x) = 0 := by
    apply le_antisymm _ (minimum_nonneg _)
    exact le_of_not_gt (fun h => inclusion_avoids_interior x ((minimum_pos_iff _).mp h))
  apply point_ext
  intro v
  change (x.val v - correction (includeUnfilled x) v) / scale (includeUnfilled x) = _
  simp [correction, scale, minZero]

/-- The circle along which the added triangle is attached. -/
def aCircle : Set Unfilled := {x | x.val ∈ faceSet addedDisc}

theorem radialRetraction_mem_aCircle {x : Punctured} (h : x.val ∈ diskInterior) :
    radialRetraction x ∈ aCircle := by
  change ∀ v, v ∉ addedDisc → radialCoords x v = 0
  intro v hv
  exact radialCoords_zero ((diskInterior_support h) v hv)

end SimplePathObstruction.BraidModel

/-! A finite certificate for the genuine three-sheeted covering of the
unfilled braid complex. Each calculation checks only one triangle at a time. -/

namespace SimplePathObstruction.BraidCoverCertificate

open BraidComplex

private def trackInverse (time : ℕ) (s : Sheet) : Sheet :=
  if track time 0 = s then 0 else if track time 1 = s then 1 else 2

private def rimIndex (v : Vertex) : Boundary :=
  ⟨(v.val - 5) % 18, Nat.mod_lt _ (by decide)⟩

private def rimAttachment (rim base : Vertex) : ℕ :=
  let i := rimIndex rim
  if base = baseVertex (walk i) then i.val else (i + 1).val

/-- The sheet of a neighboring vertex determined by one already lifted vertex. -/
private def liftNeighbor (w : Vertex × Sheet) (v : Vertex) : Vertex × Sheet :=
  (v,
    if h₁ : w.1.val < 5 then
      if h₂ : v.val < 5 then transport ⟨w.1.val, h₁⟩ ⟨v.val, h₂⟩ w.2
      else trackInverse (rimAttachment v w.1) w.2
    else if v.val < 5 then track (rimAttachment w.1 v) w.2
    else w.2)

private def facetSheet (i : Boundary) (w : Vertex × Sheet) : Sheet :=
  if w.1 = baseVertex (walk i) then trackInverse i.val w.2
  else if w.1 = baseVertex (walk (i + 1)) then trackInverse (i + 1).val w.2
  else w.2

private def corner {V : Type*} (a b c : V) (k : Fin 3) : V :=
  if k = 0 then a else if k = 1 then b else c

private theorem mem_triangle {V : Type*} [DecidableEq V] {a b c x : V} :
    x ∈ ({a, b, c} : Finset V) ↔ ∃ k : Fin 3, corner a b c k = x := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨k, eq⟩
    fin_cases k
    · exact Or.inl eq.symm
    · exact Or.inr (Or.inl eq.symm)
    · exact Or.inr (Or.inr eq.symm)

private def baseCorner (i : Boundary) (j : Region) : Fin 3 → Vertex :=
  let u := baseVertex (walk i)
  let v := baseVertex (walk (i + 1))
  let x := rimVertex i
  let y := rimVertex (i + 1)
  if j = 0 then corner u v x
  else if j = 1 then corner v x y
  else corner x y capVertex

private def coverCorner (i : Boundary) (j : Region) (s : Sheet) : Fin 3 → Vertex × Sheet :=
  let u := (baseVertex (walk i), track i.val s)
  let v := (baseVertex (walk (i + 1)), track (i + 1).val s)
  let x := (rimVertex i, s)
  let y := (rimVertex (i + 1), s)
  if j = 0 then corner u v x
  else if j = 1 then corner v x y
  else corner x y (capVertex, s)

private theorem mem_baseFace_iff {i : Boundary} {j : Region} {v : Vertex} :
    v ∈ baseFace i j ↔ ∃ k : Fin 3, baseCorner i j k = v := by
  by_cases first : j = 0
  · simp only [baseCorner, baseFace, if_pos first]
    exact mem_triangle
  · by_cases second : j = 1
    · simp only [baseCorner, baseFace, if_neg first, if_pos second]
      exact mem_triangle
    · simp only [baseCorner, baseFace, if_neg first, if_neg second]
      exact mem_triangle

private theorem mem_coverFace_iff {i : Boundary} {j : Region} {s : Sheet} {w : Vertex × Sheet} :
    w ∈ coverFace i j s ↔ ∃ k : Fin 3, coverCorner i j s k = w := by
  by_cases first : j = 0
  · simp only [coverCorner, coverFace, if_pos first]
    exact mem_triangle
  · by_cases second : j = 1
    · simp only [coverCorner, coverFace, if_neg first, if_pos second]
      exact mem_triangle
    · simp only [coverCorner, coverFace, if_neg first, if_neg second]
      exact mem_triangle

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
private theorem lifts_corner (i : Boundary) (j : Region) (k : Fin 3) (s : Sheet) :
    coverCorner i j (facetSheet i (baseCorner i j k, s)) k = (baseCorner i j k, s) := by
  revert j k s
  fin_cases i <;> decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
private theorem recovers_corners (i : Boundary) (j : Region) (s : Sheet) (a b : Fin 3) :
    liftNeighbor (coverCorner i j s a) (coverCorner i j s b).1 = coverCorner i j s b := by
  revert j s a b
  fin_cases i <;> decide +kernel

private theorem lifts_vertex (i : Boundary) (j : Region) {v : Vertex}
    (inside : v ∈ baseFace i j) (s : Sheet) :
    (v, s) ∈ coverFace i j (facetSheet i (v, s)) := by
  obtain ⟨k, eq⟩ := mem_baseFace_iff.mp inside
  have h := lifts_corner i j k s
  rw [eq] at h
  exact mem_coverFace_iff.mpr ⟨k, h⟩

private theorem recovers_neighbor (i : Boundary) (j : Region) (s : Sheet) {w y : Vertex × Sheet}
    (hw : w ∈ coverFace i j s) (hy : y ∈ coverFace i j s) : liftNeighbor w y.1 = y := by
  obtain ⟨a, first⟩ := mem_coverFace_iff.mp hw
  obtain ⟨b, second⟩ := mem_coverFace_iff.mp hy
  simpa only [first, second] using recovers_corners i j s a b

private theorem unique_lift_in_star {facets : Finset (Finset (Vertex × Sheet))}
    (w : Vertex × Sheet)
    (recovers : ∀ face ∈ facets, ∀ y z : Vertex × Sheet,
      y ∈ face → z ∈ face → liftNeighbor y z.1 = z) :
    Set.InjOn Prod.fst (SimplicialCover.starVertices facets w : Set (Vertex × Sheet)) := by
  have recovered (y : Vertex × Sheet) (hy : y ∈ SimplicialCover.starVertices facets w) :
      liftNeighbor w y.1 = y := by
    obtain ⟨face, member, hw, hy⟩ := (SimplicialCover.mem_starVertices_iff facets w y).mp hy
    exact recovers face member w y hw hy
  intro y hy z hz eq
  exact (recovered y hy).symm.trans ((congrArg (liftNeighbor w) eq).trans (recovered z hz))

set_option maxRecDepth 2400 in
theorem braid_star_certificate (w : Vertex × Sheet) :
    SimplicialCover.StarCertificate Prod.fst coverFacets baseFacets w := by
  refine SimplicialCover.starCertificate_of_lifts_on_facets (f := Prod.fst)
    (up := coverFacets) (down := baseFacets) (w := w) BraidModel.cover_projects_to_base ?_ ?_
  · intro face member contains
    obtain ⟨i, j, eq⟩ := mem_baseFacets member
    let s := facetSheet i w
    have hv : w.1 ∈ baseFace i j := eq.symm ▸ contains
    have hw : w ∈ coverFace i j s := lifts_vertex i j hv w.2
    exact ⟨coverFace i j s, coverFace_mem i j s, hw, (projects_face i j s).trans eq⟩
  · apply unique_lift_in_star (facets := coverFacets) w
    intro face member y z hy hz
    obtain ⟨i, j, s, eq⟩ := mem_coverFacets member
    have hy' : y ∈ coverFace i j s := eq.symm ▸ hy
    have hz' : z ∈ coverFace i j s := eq.symm ▸ hz
    exact recovers_neighbor i j s hy' hz'

set_option maxRecDepth 2400 in
theorem braid_projection_is_covering : IsCoveringMap BraidModel.projection := by
  change IsCoveringMap (FiniteRealization.map
    (FiniteRealization.faceBound_of_image BraidModel.cover_projects_to_base))
  exact SimplicialCover.isCoveringMap_of_star_certificates (f := Prod.fst)
    (up := coverFacets) (down := baseFacets)
    (FiniteRealization.faceBound_of_image BraidModel.cover_projects_to_base) braid_star_certificate

end SimplePathObstruction.BraidCoverCertificate

/-!
Spanning tree of the finite braid cover. The parent of each nonroot vertex
lies with it in the recorded cover triangle and has smaller depth.
-/

namespace SimplePathObstruction.BraidConnectivity

open BraidComplex

abbrev LiftedVertex := Vertex × Sheet

def Adjacent (u v : LiftedVertex) : Prop :=
  ∃ (i : Boundary) (j : Region) (s : Sheet), u ∈ coverFace i j s ∧ v ∈ coverFace i j s

private structure TreeEntry where
  parent : LiftedVertex
  depth : ℕ
  boundary : Boundary
  region : Region
  sheet : Sheet

/-- One row per lifted vertex in the order `(0,0), (0,1), (0,2), (1,0), …`. -/
private def tree : Fin 72 → TreeEntry :=
  ![
    ⟨(0, 0), 0, 0, 0, 0⟩, ⟨(2, 0), 3, 2, 0, 0⟩, ⟨(10, 0), 4, 5, 0, 0⟩,
    ⟨(0, 0), 1, 0, 0, 0⟩, ⟨(2, 1), 2, 1, 0, 1⟩, ⟨(11, 0), 4, 6, 0, 0⟩,
    ⟨(1, 0), 2, 1, 0, 0⟩, ⟨(0, 0), 1, 2, 0, 1⟩, ⟨(12, 0), 4, 7, 0, 0⟩,
    ⟨(0, 0), 1, 3, 0, 1⟩, ⟨(0, 1), 4, 3, 0, 0⟩, ⟨(15, 1), 4, 10, 0, 1⟩,
    ⟨(0, 0), 1, 5, 0, 1⟩, ⟨(9, 0), 4, 4, 0, 0⟩, ⟨(0, 1), 4, 5, 0, 2⟩,
    ⟨(0, 0), 1, 0, 0, 0⟩, ⟨(1, 1), 3, 0, 0, 1⟩, ⟨(23, 2), 3, 0, 2, 2⟩,
    ⟨(1, 0), 2, 0, 1, 0⟩, ⟨(2, 1), 2, 1, 0, 1⟩, ⟨(23, 2), 3, 0, 2, 2⟩,
    ⟨(2, 0), 3, 1, 1, 0⟩, ⟨(0, 0), 1, 2, 0, 1⟩, ⟨(23, 2), 3, 1, 2, 2⟩,
    ⟨(23, 0), 3, 2, 2, 0⟩, ⟨(0, 0), 1, 2, 1, 1⟩, ⟨(23, 2), 3, 2, 2, 2⟩,
    ⟨(23, 0), 3, 3, 2, 0⟩, ⟨(3, 0), 2, 3, 1, 1⟩, ⟨(23, 2), 3, 3, 2, 2⟩,
    ⟨(23, 0), 3, 4, 2, 0⟩, ⟨(0, 0), 1, 5, 0, 1⟩, ⟨(23, 2), 3, 4, 2, 2⟩,
    ⟨(23, 0), 3, 5, 2, 0⟩, ⟨(0, 0), 1, 5, 1, 1⟩, ⟨(1, 1), 3, 6, 0, 2⟩,
    ⟨(23, 0), 3, 6, 2, 0⟩, ⟨(1, 0), 2, 6, 1, 1⟩, ⟨(2, 1), 2, 7, 0, 2⟩,
    ⟨(23, 0), 3, 7, 2, 0⟩, ⟨(2, 0), 3, 7, 1, 1⟩, ⟨(0, 0), 1, 8, 0, 2⟩,
    ⟨(23, 0), 3, 8, 2, 0⟩, ⟨(23, 1), 3, 8, 2, 1⟩, ⟨(0, 0), 1, 8, 1, 2⟩,
    ⟨(23, 0), 3, 9, 2, 0⟩, ⟨(23, 1), 3, 9, 2, 1⟩, ⟨(3, 0), 2, 10, 0, 2⟩,
    ⟨(23, 0), 3, 10, 2, 0⟩, ⟨(23, 1), 3, 10, 2, 1⟩, ⟨(0, 0), 1, 11, 0, 2⟩,
    ⟨(2, 0), 3, 12, 0, 0⟩, ⟨(23, 1), 3, 11, 2, 1⟩, ⟨(0, 0), 1, 11, 1, 2⟩,
    ⟨(1, 0), 2, 13, 0, 0⟩, ⟨(23, 1), 3, 12, 2, 1⟩, ⟨(2, 1), 2, 12, 1, 2⟩,
    ⟨(0, 0), 1, 14, 0, 0⟩, ⟨(23, 1), 3, 13, 2, 1⟩, ⟨(1, 1), 3, 13, 1, 2⟩,
    ⟨(0, 0), 1, 14, 1, 0⟩, ⟨(23, 1), 3, 14, 2, 1⟩, ⟨(23, 2), 3, 14, 2, 2⟩,
    ⟨(3, 0), 2, 16, 0, 0⟩, ⟨(23, 1), 3, 15, 2, 1⟩, ⟨(23, 2), 3, 15, 2, 2⟩,
    ⟨(0, 0), 1, 17, 0, 0⟩, ⟨(23, 1), 3, 16, 2, 1⟩, ⟨(23, 2), 3, 16, 2, 2⟩,
    ⟨(5, 0), 2, 0, 2, 0⟩, ⟨(7, 1), 2, 1, 2, 1⟩, ⟨(13, 2), 2, 7, 2, 2⟩]


private def entry (v : LiftedVertex) : TreeEntry :=
  tree ⟨3 * v.1.val + v.2.val, by
    have hv := v.1.isLt
    have hs := v.2.isLt
    omega⟩

private def parentFace (v : LiftedVertex) : Finset LiftedVertex :=
  coverFace (entry v).boundary (entry v).region (entry v).sheet

private def Correct (v : LiftedVertex) : Prop :=
  v = (0, 0) ∨
    (entry (entry v).parent).depth < (entry v).depth ∧
      (entry v).parent ∈ parentFace v ∧ v ∈ parentFace v

private instance (v : LiftedVertex) : Decidable (Correct v) := by
  unfold Correct
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem entry_correct (v : LiftedVertex) : Correct v := by
  obtain ⟨vertex, sheet⟩ := v
  fin_cases vertex <;> fin_cases sheet <;> decide +kernel

set_option maxRecDepth 24000 in
theorem reachable (v : LiftedVertex) : Relation.ReflTransGen Adjacent (0, 0) v := by
  have atDepth (n : ℕ) :
      ∀ w : LiftedVertex, (entry w).depth = n → Relation.ReflTransGen Adjacent (0, 0) w := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro w hw
        rcases entry_correct w with hroot | ⟨hdepth, hparent, hmember⟩
        · subst w
          exact Relation.ReflTransGen.refl
        · have lower : (entry (entry w).parent).depth < n := by
            simpa only [hw] using hdepth
          refine (ih _ lower (entry w).parent rfl).tail ?_
          exact ⟨(entry w).boundary, (entry w).region, (entry w).sheet, hparent, hmember⟩
  exact atDepth _ v rfl

set_option maxRecDepth 24000 in
theorem sharedFacet {u v : LiftedVertex} (h : Adjacent u v) :
    ∃ f ∈ coverFacets, u ∈ f ∧ v ∈ f := by
  obtain ⟨i, j, s, hu, hv⟩ := h
  exact ⟨coverFace i j s, coverFace_mem i j s, hu, hv⟩

set_option maxRecDepth 24000 in
theorem vertex_in_facet (v : LiftedVertex) : ∃ f ∈ coverFacets, v ∈ f := by
  rcases entry_correct v with eq | ⟨_, _, hmember⟩
  · subst v
    exact ⟨coverFace 0 0 0, coverFace_mem 0 0 0, by decide +kernel⟩
  · exact ⟨parentFace v,
      coverFace_mem (entry v).boundary (entry v).region (entry v).sheet, hmember⟩

set_option maxRecDepth 24000 in
theorem coveringSpaceConnected :
    ConnectedSpace (FiniteRealization.Realization coverFacets) := by
  refine ConnectedRealization.connected_of_vertex_reachability (0, 0) vertex_in_facet ?_
  intro v
  induction reachable v with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ edge ih => exact ih.tail (sharedFacet edge)

end SimplePathObstruction.BraidConnectivity

namespace SimplePathObstruction.BraidSplit

open Set BraidComplex FiniteRealization
open BraidModel (Cover Unfilled aCircle)
open scoped BigOperators

noncomputable section

abbrev OverCircle := ↥((BraidModel.projection : Cover → Unfilled) ⁻¹' aCircle)

/-- The total barycentric mass of the vertices labelled by sheet 2. -/
def sheetMass (x : Cover) : ℝ := ∑ v : Vertex, x.val (v, 2)

/-- The side over the attaching circle with its entire mass on sheet 2. -/
def side : Set OverCircle := {x | sheetMass x.val = 1}

private theorem simplex_positive {V : Type*} [Fintype V] (x : stdSimplex ℝ V) :
    ∃ v, 0 < x v := by
  by_contra! h
  have zero : ∀ v, x v = 0 := fun v => le_antisymm (h v) (stdSimplex.zero_le x v)
  have mass := stdSimplex.sum_eq_one x
  simp [zero] at mass

private theorem rim_outside_disc (i : Boundary) : rimVertex i ∉ addedDisc := by
  intro member
  have high : 5 ≤ (rimVertex i).val := by
    change 5 ≤ 5 + i.val
    omega
  have low : (rimVertex i).val < 3 := by
    rcases (BraidModel.mem_addedDisc_iff _).mp member with e | e | e <;> rw [e] <;> decide
  omega

private theorem disc_vertices_of_coverFace {i : Boundary} {j : Region} {s : Sheet}
    {w : Vertex × Sheet} (hasVertex : w ∈ coverFace i j s) (onDisc : w.1 ∈ addedDisc) :
    w = (baseVertex (walk i), track i.val s) ∨
      w = (baseVertex (walk (i + 1)), track (i + 1).val s) := by
  by_cases first : j = 0
  · simp only [coverFace, if_pos first, Finset.mem_insert, Finset.mem_singleton] at hasVertex
    rcases hasVertex with hw | hw | hw
    · exact Or.inl hw
    · exact Or.inr hw
    · exact (rim_outside_disc i (by simpa only [hw] using onDisc)).elim
  · by_cases second : j = 1
    · simp only [coverFace, if_neg first, if_pos second, Finset.mem_insert,
        Finset.mem_singleton] at hasVertex
      rcases hasVertex with hw | hw | hw
      · exact Or.inr hw
      · exact (rim_outside_disc i (by simpa only [hw] using onDisc)).elim
      · exact (rim_outside_disc (i + 1) (by simpa only [hw] using onDisc)).elim
    · simp only [coverFace, if_neg first, if_neg second, Finset.mem_insert,
        Finset.mem_singleton] at hasVertex
      rcases hasVertex with hw | hw | hw
      · exact (rim_outside_disc i (by simpa only [hw] using onDisc)).elim
      · exact (rim_outside_disc (i + 1) (by simpa only [hw] using onDisc)).elim
      · exact (show capVertex ∉ addedDisc from by decide)
          (by simpa only [hw] using onDisc) |>.elim

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem consecutive_corner_sides (i : Boundary) (s : Sheet) :
    baseVertex (walk i) ∈ addedDisc → baseVertex (walk (i + 1)) ∈ addedDisc →
      (track i.val s = 2 ↔ track (i + 1).val s = 2) := by
  revert s
  fin_cases i <;> decide +kernel

private theorem same_side_in_triangle (i : Boundary) (j : Region) (s : Sheet)
    (w z : ↥(coverFace i j s)) (wDisc : w.val.1 ∈ addedDisc) (zDisc : z.val.1 ∈ addedDisc) :
    w.val.2 = 2 ↔ z.val.2 = 2 := by
  rcases disc_vertices_of_coverFace w.property wDisc with hw | hw <;>
    rcases disc_vertices_of_coverFace z.property zDisc with hz | hz
  · rw [hw, hz]
  · rw [hw, hz]
    exact consecutive_corner_sides i s (by simpa only [hw] using wDisc)
      (by simpa only [hz] using zDisc)
  · rw [hw, hz]
    exact (consecutive_corner_sides i s (by simpa only [hz] using zDisc)
      (by simpa only [hw] using wDisc)).symm
  · rw [hw, hz]

private theorem zero_outside_disc {x : Cover} (circle : BraidModel.projection x ∈ aCircle)
    {v : Vertex} (outside : v ∉ addedDisc) (s : Sheet) : x.val (v, s) = 0 := by
  have baseZero : (BraidModel.projection x).val v = 0 := by
    change ∀ w, w ∉ addedDisc → (BraidModel.projection x).val w = 0 at circle
    exact circle v outside
  have zero : (∑ t : Sheet, x.val (v, t)) = 0 :=
    (BraidModel.projection_apply x v).symm.trans baseZero
  apply le_antisymm _ (stdSimplex.zero_le x.val (v, s))
  rw [← zero]
  exact Finset.single_le_sum
    (fun t _ => stdSimplex.zero_le x.val (v, t)) (Finset.mem_univ s)

set_option maxRecDepth 24000 in
private theorem active_same_side {x : Cover} (circle : BraidModel.projection x ∈ aCircle)
    {w z : Vertex × Sheet} (wActive : x.val w ≠ 0) (zActive : x.val z ≠ 0) :
    w.2 = 2 ↔ z.2 = 2 := by
  obtain ⟨face, hFace, outside⟩ :=
    (mem_realizationSet (facets := coverFacets) (x := x.val)).mp x.property
  obtain ⟨i, j, s, same⟩ := mem_coverFacets hFace
  have inFace (a : Vertex × Sheet) (active : x.val a ≠ 0) :
      a ∈ coverFace i j s := by
    rw [same]
    by_contra ha
    exact active (outside a ha)
  have inDisc (a : Vertex × Sheet) (active : x.val a ≠ 0) : a.1 ∈ addedDisc := by
    by_contra ha
    exact active (zero_outside_disc circle ha a.2)
  exact same_side_in_triangle i j s
    ⟨w, inFace w wActive⟩ ⟨z, inFace z zActive⟩ (inDisc w wActive) (inDisc z zActive)

private theorem sum_over_sheets (x : Cover) : (∑ s : Sheet, ∑ v : Vertex, x.val (v, s)) = 1 := by
  calc
    _ = ∑ w : Vertex × Sheet, x.val w :=
      (Fintype.sum_prod_type_right (fun w : Vertex × Sheet => x.val w)).symm
    _ = 1 := stdSimplex.sum_eq_one x.val

private theorem sheetMass_one (x : Cover)
    (vanish : ∀ (v : Vertex) (s : Sheet), s ≠ 2 → x.val (v, s) = 0) :
    sheetMass x = 1 := by
  calc
    _ = ∑ s : Sheet, ∑ v : Vertex, x.val (v, s) := by
      symm
      change _ = ∑ v : Vertex, x.val (v, 2)
      refine Finset.sum_eq_single (2 : Sheet) ?_ ?_
      · intro s _ different
        exact Finset.sum_eq_zero fun v _ => vanish v s different
      · intro absent
        exact (absent (Finset.mem_univ _)).elim
    _ = 1 := sum_over_sheets x

theorem sheetMass_of_positive {x : Cover} (circle : BraidModel.projection x ∈ aCircle)
    {w : Vertex × Sheet} (positive : 0 < x.val w) :
    sheetMass x = if w.2 = 2 then 1 else 0 := by
  by_cases special : w.2 = 2
  · rw [if_pos special]
    apply sheetMass_one x
    intro v s different
    by_contra active
    exact different ((active_same_side circle positive.ne' active).mp special)
  · rw [if_neg special]
    unfold sheetMass
    apply Finset.sum_eq_zero
    intro v _
    by_contra active
    exact special ((active_same_side circle positive.ne' active).mpr rfl)

theorem sheetMass_zero_or_one (x : OverCircle) : sheetMass x.val = 0 ∨ sheetMass x.val = 1 := by
  obtain ⟨w, hw⟩ := simplex_positive x.val.val
  have overCircle : BraidModel.projection x.val ∈ aCircle := x.property
  have h := sheetMass_of_positive (x := x.val) (w := w) overCircle hw
  by_cases special : w.2 = 2
  · exact Or.inr (by simpa only [if_pos special] using h)
  · exact Or.inl (by simpa only [if_neg special] using h)

private theorem continuous_sheetMass : Continuous sheetMass :=
  continuous_finsetSum Finset.univ fun v _ =>
    (continuous_apply (v, (2 : Sheet))).comp
      (continuous_subtype_val.comp continuous_subtype_val)

theorem isClopen_side : IsClopen side := by
  have continuousMass : Continuous (fun x : OverCircle => sheetMass x.val) :=
    continuous_sheetMass.comp continuous_subtype_val
  refine ⟨isClosed_eq continuousMass continuous_const, ?_⟩
  have eq : side = {x : OverCircle | 1 / 2 < sheetMass x.val} := by
    ext x
    change sheetMass x.val = 1 ↔ 1 / 2 < sheetMass x.val
    rcases sheetMass_zero_or_one x with h | h <;> rw [h] <;> norm_num
  rw [eq]
  exact isOpen_lt continuous_const continuousMass

set_option maxRecDepth 24000 in
/-- A positive base coordinate has exactly one lift in each of its three open stars. -/
theorem existsUnique_lift_over_vertex (b : Unfilled) (v : Vertex)
    (positive : 0 < b.val v) (s : Sheet) :
    ∃! x : Cover, BraidModel.projection x = b ∧ 0 < x.val (v, s) := by
  rw [BraidModel.projection_eq_map]
  exact SimplicialCover.existsUnique_lift_openStar
    (f := (Prod.fst : Vertex × Sheet → Vertex))
    (up := coverFacets) (down := baseFacets) (w := (v, s)) (x := b)
    (faceBound_of_image BraidModel.cover_projects_to_base)
    (BraidCoverCertificate.braid_star_certificate (v, s))
    (BraidConnectivity.vertex_in_facet (v, s)) positive

/-- Every fiber over the attaching circle meets the clopen side and its complement. -/
theorem split (b : Unfilled) (hb : b ∈ aCircle) :
    ∃ e₀ e₁ : OverCircle, BraidModel.projection e₀.val = b ∧
      BraidModel.projection e₁.val = b ∧ e₀ ∈ side ∧ e₁ ∉ side := by
  obtain ⟨v, positive⟩ := simplex_positive b.val
  obtain ⟨x, hx, _⟩ := existsUnique_lift_over_vertex b v positive 2
  obtain ⟨y, hy, _⟩ := existsUnique_lift_over_vertex b v positive 0
  have xCircle : BraidModel.projection x ∈ aCircle := hx.1.symm ▸ hb
  have yCircle : BraidModel.projection y ∈ aCircle := hy.1.symm ▸ hb
  refine ⟨⟨x, xCircle⟩, ⟨y, yCircle⟩, hx.1, hy.1, ?_, ?_⟩
  · change sheetMass x = 1
    have h := sheetMass_of_positive (x := x) (w := (v, 2)) xCircle hx.2
    simpa only [if_pos rfl, if_true] using h
  · change sheetMass y ≠ 1
    have h : sheetMass y = 0 := by
      have mass := sheetMass_of_positive (x := y) (w := (v, 0)) yCircle hy.2
      simpa only [if_neg (by decide : (0 : Sheet) ≠ 2)] using mass
    rw [h]
    norm_num

end

end SimplePathObstruction.BraidSplit

/-!
An elementary collapse of a finite simplicial realization. At time `t`, move
`t` times the minimum of the free-face coordinates from every vertex of that
face to the opposite vertex. The minimum vanishes off the collapsing simplex,
so the formula is continuous and fixes the smaller realization.
-/

open Set
open scoped BigOperators

namespace SimplePathObstruction.Collapse

open FiniteRealization


noncomputable section

variable {V : Type*} [DecidableEq V]

/-- The conditions on facet families for deleting a simplex and its free face. -/
def Valid (source target : Finset (Finset V)) (free : Finset V) (vertex : V) : Prop :=
  target ⊆ source ∧ vertex ∉ free ∧ free.Nonempty ∧ insert vertex free ∈ source ∧
    (∀ face ∈ source, face = free ∨ face = insert vertex free ∨ face ∈ target) ∧
    (∀ face ∈ target, ¬ free ⊆ face) ∧
    (∀ u ∈ free, (insert vertex free).erase u ∈ target)

variable [Fintype V]

private def shifted (G : Finset V) (v : V) (d : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  x i - (if i ∈ G then d else 0) + (if i = v then (G.card : ℝ) * d else 0)

private def minimum (G : Finset V) (hG : G.Nonempty) (x : stdSimplex ℝ V) : ℝ :=
  G.inf' hG (fun i => x i)

omit [DecidableEq V] in
private theorem minimum_nonneg (G : Finset V) (hG : G.Nonempty) (x : stdSimplex ℝ V) :
    0 ≤ minimum G hG x :=
  Finset.le_inf' _ _ fun i _ => x.property.1 i

private def move (G : Finset V) (v : V) (hv : v ∉ G) (hG : G.Nonempty)
    (t : unitInterval) (x : stdSimplex ℝ V) : stdSimplex ℝ V := by
  let d : ℝ := (t : ℝ) * minimum G hG x
  have hd : 0 ≤ d := mul_nonneg t.property.1 (minimum_nonneg G hG x)
  have bound (i : V) (hi : i ∈ G) : d ≤ x i := by
    calc
      d ≤ 1 * minimum G hG x := mul_le_mul_of_nonneg_right t.property.2
        (minimum_nonneg G hG x)
      _ = minimum G hG x := one_mul _
      _ ≤ x i := Finset.inf'_le _ hi
  refine ⟨shifted G v d x, ⟨?_, ?_⟩⟩
  · intro i
    have hxi : 0 ≤ x i := x.property.1 i
    by_cases hi : i ∈ G
    · have hiv : i ≠ v := fun eq => hv (eq ▸ hi)
      simpa only [shifted, if_pos hi, if_neg hiv, add_zero] using sub_nonneg.mpr (bound i hi)
    · by_cases hiv : i = v
      · simpa only [shifted, if_neg hi, if_pos hiv, sub_zero] using
          add_nonneg hxi (mul_nonneg (Nat.cast_nonneg _) hd)
      · simpa only [shifted, if_neg hi, if_neg hiv, sub_zero, add_zero] using hxi
  · have removed : (∑ i : V, if i ∈ G then d else 0) = (G.card : ℝ) * d := by
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]
    have added : (∑ i : V, if i = v then (G.card : ℝ) * d else 0) = (G.card : ℝ) * d := by
      simp
    change (∑ i : V, shifted G v d x i) = 1
    simp only [shifted, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have mass : (∑ i : V, x i) = 1 := x.property.2
    rw [removed, added, mass, sub_add_cancel]

private theorem move_apply (G : Finset V) (v : V) (hv : v ∉ G) (hG : G.Nonempty)
    (t : unitInterval) (x : stdSimplex ℝ V) (i : V) :
    move G v hv hG t x i = shifted G v ((t : ℝ) * minimum G hG x) x i := rfl

private theorem move_at_zero (G : Finset V) (v : V) (hv : v ∉ G) (hG : G.Nonempty)
    (x : stdSimplex ℝ V) : move G v hv hG 0 x = x := by
  apply stdSimplex.ext
  funext i
  by_cases hi : i ∈ G <;> by_cases hiv : i = v <;>
    simp [move_apply, shifted, hi, hiv]

private theorem move_outside (G : Finset V) (v : V) (hv : v ∉ G) (hG : G.Nonempty)
    (t : unitInterval) (x : stdSimplex ℝ V) {i : V} (hi : i ∉ insert v G) :
    move G v hv hG t x i = x i := by
  have hiG : i ∉ G := fun hiG => hi (Finset.mem_insert_of_mem hiG)
  have hiv : i ≠ v := fun hiv => hi (Finset.mem_insert.mpr (Or.inl hiv))
  simp [move_apply, shifted, hiG, hiv]

private theorem move_fixes (G : Finset V) (v : V) (hv : v ∉ G) (hG : G.Nonempty)
    (t : unitInterval) (x : stdSimplex ℝ V) {A : Finset V}
    (outside : ∀ i, i ∉ A → x i = 0) (missing : ¬ G ⊆ A) :
    move G v hv hG t x = x := by
  obtain ⟨i, hi, hiA⟩ := Finset.not_subset.mp missing
  have hmin : minimum G hG x = 0 := le_antisymm
    ((Finset.inf'_le (fun i => x i) hi).trans (outside i hiA).le) (minimum_nonneg G hG x)
  apply stdSimplex.ext
  funext i
  by_cases hi : i ∈ G <;> by_cases hiv : i = v <;>
    simp [move_apply, shifted, hmin, hi, hiv]

private theorem continuous_move (G : Finset V) (v : V) (hv : v ∉ G) (hG : G.Nonempty) :
    Continuous (fun p : unitInterval × stdSimplex ℝ V => move G v hv hG p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hcoord (j : V) : Continuous (fun x : stdSimplex ℝ V => x j) :=
    (continuous_apply j).comp continuous_subtype_val
  have hmin : Continuous (minimum G hG) :=
    Continuous.finset_inf'_apply hG fun j _ => hcoord j
  let d : unitInterval × stdSimplex ℝ V → ℝ := fun p => (p.1 : ℝ) * minimum G hG p.2
  have hd : Continuous d :=
    (continuous_subtype_val.comp continuous_fst).mul (hmin.comp continuous_snd)
  change Continuous (fun p : unitInterval × stdSimplex ℝ V => shifted G v (d p) p.2 i)
  unfold shifted
  have hremove : Continuous (fun p : unitInterval × stdSimplex ℝ V => if i ∈ G then d p else 0) := by
    by_cases hi : i ∈ G
    · simpa only [if_pos hi] using hd
    · simpa only [if_neg hi] using (continuous_const : Continuous (fun _ : unitInterval × stdSimplex ℝ V => (0 : ℝ)))
  have hadd : Continuous
      (fun p : unitInterval × stdSimplex ℝ V => if i = v then (G.card : ℝ) * d p else 0) := by
    by_cases hiv : i = v
    · have hmul : Continuous (fun p : unitInterval × stdSimplex ℝ V => (G.card : ℝ) * d p) :=
        continuous_const.mul hd
      simpa only [if_pos hiv] using hmul
    · simpa only [if_neg hiv] using (continuous_const : Continuous (fun _ : unitInterval × stdSimplex ℝ V => (0 : ℝ)))
  exact (((hcoord i).comp continuous_snd).sub hremove).add hadd

/-- A valid elementary collapse gives a homotopy equivalence of realizations. -/
theorem homotopyEquiv {source target : Finset (Finset V)} {G : Finset V} {v : V}
    (h : Valid source target G v) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization source) (Realization target)) := by
  rcases h with ⟨included, hv, hG, htop, old_faces, excludes, opposite⟩
  let swept (p : unitInterval × Realization source) := move G v hv hG p.1 p.2.val
  have continuous_swept : Continuous swept :=
    (continuous_move G v hv hG).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))
  have carrier {A : Finset V} (hA : A ∈ source) (hAt : A ∉ target) :
      A ⊆ insert v G := by
    rcases old_faces A hA with e | e | ht
    · rw [e]
      exact Finset.subset_insert _ _
    · rw [e]
    · exact (hAt ht).elim
  have stay (p : unitInterval × Realization source) : swept p ∈ realizationSet source := by
    obtain ⟨A, hA, zero⟩ := mem_realizationSet.mp p.2.property
    by_cases hAt : A ∈ target
    · change move G v hv hG p.1 p.2.val ∈ realizationSet source
      rw [move_fixes G v hv hG p.1 p.2.val zero (excludes A hAt)]
      exact p.2.property
    · refine mem_realizationSet.mpr ⟨insert v G, htop, fun i hi => ?_⟩
      change move G v hv hG p.1 p.2.val i = 0
      rw [move_outside G v hv hG p.1 p.2.val hi]
      exact zero i (fun h => hi (carrier hA hAt h))
  have reaches (x : Realization source) : swept (1, x) ∈ realizationSet target := by
    obtain ⟨A, hA, zero⟩ := mem_realizationSet.mp x.property
    by_cases hAt : A ∈ target
    · change move G v hv hG 1 x.val ∈ realizationSet target
      rw [move_fixes G v hv hG 1 x.val zero (excludes A hAt)]
      exact mem_realizationSet.mpr ⟨A, hAt, zero⟩
    · obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hG (fun j => x.val j)
      have heq : minimum G hG x.val = x.val i := hmin
      refine mem_realizationSet.mpr ⟨(insert v G).erase i, opposite i hi, fun j hj => ?_⟩
      change move G v hv hG 1 x.val j = 0
      by_cases hji : j = i
      · subst j
        have hiv : i ≠ v := fun eq => hv (eq ▸ hi)
        simp [move_apply, shifted, hi, hiv, heq]
      · have hj' : j ∉ insert v G := fun h => hj (Finset.mem_erase.mpr ⟨hji, h⟩)
        rw [move_outside G v hv hG 1 x.val hj']
        exact zero j (fun h => hj' (carrier hA hAt h))
  have enters (x : Realization target) : x.val ∈ realizationSet source := by
    obtain ⟨A, hA, zero⟩ := mem_realizationSet.mp x.property
    exact mem_realizationSet.mpr ⟨A, included hA, zero⟩
  let inclusion : C(Realization target, Realization source) :=
    ⟨fun x => ⟨x.val, enters x⟩, continuous_subtype_val.subtype_mk enters⟩
  let retraction : C(Realization source, Realization target) :=
    ⟨fun x => ⟨swept (1, x), reaches x⟩,
      (continuous_swept.comp (continuous_const.prodMk continuous_id)).subtype_mk reaches⟩
  have hleft : (ContinuousMap.id (Realization source)).Homotopic (inclusion.comp retraction) := by
    refine ⟨{ toFun := fun p => ⟨swept p, stay p⟩
              continuous_toFun := continuous_swept.subtype_mk stay
              map_zero_left := fun x => Subtype.ext (move_at_zero G v hv hG x.val)
              map_one_left := fun _ => rfl }⟩
  have hright : retraction.comp inclusion = ContinuousMap.id (Realization target) := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    obtain ⟨A, hA, zero⟩ := mem_realizationSet.mp x.property
    exact move_fixes G v hv hG 1 x.val zero (excludes A hA)
  exact ⟨{ toFun := retraction
           invFun := inclusion
           left_inv := hleft.symm
           right_inv := by rw [hright] }⟩

end

end SimplePathObstruction.Collapse

/-!
Finite collapse certificate for the filled braid complex. Each edit changes one
entry on the rim of the braid collar. A complex with three additional faces
collapses to both sides of that edit. The last complex collapses to vertex 0.

A move deletes a nonempty free face and the one face properly containing it.
The executable checks use lists of 24-bit face masks. Their soundness proofs
recover the exact finite faces of the geometric realization.
-/

namespace SimplePathObstruction.CollapseCertificate

open BraidComplex

abbrev Face := Finset Vertex
abbrev Faces := Finset Face

structure Move where
  free : Face
  vertex : Vertex

def Move.top (move : Move) : Face := insert move.vertex move.free

def Move.remove (move : Move) (source : Faces) : Faces :=
  (source.erase move.free).erase move.top

def Move.Valid (source : Faces) (move : Move) : Prop :=
  move.vertex ∉ move.free ∧ move.free.Nonempty ∧ move.free ∈ source ∧
    move.top ∈ source ∧
    (∀ face ∈ move.remove source, ¬ move.free ⊆ face) ∧
    (∀ u ∈ move.free, move.top.erase u ∈ move.remove source)

instance (source : Faces) (move : Move) : Decidable (move.Valid source) := by
  unfold Move.Valid
  infer_instance

theorem Move.remove_subset (move : Move) (source : Faces) :
    move.remove source ⊆ source := by
  intro face hf
  exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hf)

theorem Move.mem_or_removed (move : Move) {source : Faces} {face : Face}
    (hf : face ∈ source) :
    face = move.free ∨ face = move.top ∨ face ∈ move.remove source := by
  by_cases hFree : face = move.free
  · exact Or.inl hFree
  by_cases hTop : face = move.top
  · exact Or.inr (Or.inl hTop)
  exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hTop, Finset.mem_erase.mpr ⟨hFree, hf⟩⟩))

inductive Trace : Faces → Faces → Prop
  | refl (faces : Faces) : Trace faces faces
  | step {source target : Faces} (move : Move) :
      move.Valid source → Trace (move.remove source) target → Trace source target

/-- The nonempty faces supported by the given facets. -/
def faceClosure (facets : Faces) : Faces :=
  facets.biUnion fun face => face.powerset.erase ∅

theorem mem_faceClosure {facets : Faces} {face : Face} :
    face ∈ faceClosure facets ↔ face ≠ ∅ ∧ ∃ facet ∈ facets, face ⊆ facet := by
  simp only [faceClosure, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_powerset]
  constructor
  · rintro ⟨facet, hm, hn, hs⟩
    exact ⟨hn, facet, hm, hs⟩
  · rintro ⟨hn, facet, hm, hs⟩
    exact ⟨facet, hm, hn, hs⟩

def initialFacets : Faces := insert addedDisc baseFacets

def initialFaces : Faces := faceClosure initialFacets

def finalFaces : Faces := {{0}}

private abbrev FaceMask := BitVec 24

private def faceOf (bits : FaceMask) : Face :=
  Finset.univ.filter fun v => bits.getLsbD v.val

private theorem mem_faceOf {bits : FaceMask} {v : Vertex} :
    v ∈ faceOf bits ↔ bits.getLsbD v.val = true := by
  simp [faceOf]

private theorem faceOf_injective : Function.Injective faceOf := by
  intro a b heq
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  let v : Vertex := ⟨i, hi⟩
  have h : a.getLsbD i = true ↔ b.getLsbD i = true := by
    change a.getLsbD v.val = true ↔ b.getLsbD v.val = true
    simpa only [mem_faceOf] using
      (show v ∈ faceOf a ↔ v ∈ faceOf b by rw [heq])
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

private theorem faceOf_zero : faceOf 0 = ∅ := by
  ext v
  simp [mem_faceOf]

private def vertexBit (v : Vertex) : FaceMask := (1 : FaceMask) <<< v.val

private theorem vertexBit_at (v i : Vertex) :
    (vertexBit v).getLsbD i.val = decide (i = v) := by
  rw [vertexBit, BitVec.getLsbD_shiftLeft]
  change (decide (i.val < 24) && !decide (i.val < v.val) &&
    (1#24).getLsbD (i.val - v.val)) = _
  rw [BitVec.getLsbD_one]
  by_cases h : i = v
  · subst i
    simp [v.isLt]
  have ne : i.val ≠ v.val := fun eq => h (Fin.ext eq)
  by_cases lt : i.val < v.val
  · simp [lt, h]
  · have diff : i.val - v.val ≠ 0 := by omega
    simp [lt, diff, h]

private theorem faceOf_vertex (v : Vertex) : faceOf (vertexBit v) = {v} := by
  ext i
  simp only [mem_faceOf, Finset.mem_singleton, vertexBit_at, decide_eq_true_eq]

private theorem faceOf_or (a b : FaceMask) : faceOf (a ||| b) = faceOf a ∪ faceOf b := by
  ext i
  simp only [mem_faceOf, Finset.mem_union, BitVec.getLsbD_or,
    Bool.or_eq_true_eq_eq_true_or_eq_true]

private theorem faceOf_and (a b : FaceMask) : faceOf (a &&& b) = faceOf a ∩ faceOf b := by
  ext i
  simp only [mem_faceOf, Finset.mem_inter, BitVec.getLsbD_and,
    Bool.and_eq_true_eq_eq_true_and_eq_true]

private theorem faceOf_erase (m : FaceMask) (u : Vertex) :
    faceOf (m &&& ~~~vertexBit u) = (faceOf m).erase u := by
  ext i
  simp only [Finset.mem_erase, mem_faceOf, BitVec.getLsbD_and, BitVec.getLsbD_not,
    vertexBit_at, i.isLt, decide_true, Bool.true_and, Bool.and_eq_true_eq_eq_true_and_eq_true]
  by_cases hi : i = u <;> simp [hi]

private theorem mask_subset (a b : FaceMask) : (a &&& b = a) ↔ faceOf a ⊆ faceOf b := by
  rw [← faceOf_injective.eq_iff, faceOf_and, Finset.inter_eq_left]

private def bitsOf : List Vertex → FaceMask
  | [] => 0
  | v :: rest => vertexBit v ||| bitsOf rest

private theorem faceOf_bitsOf (xs : List Vertex) : faceOf (bitsOf xs) = xs.toFinset := by
  induction xs with
  | nil => exact faceOf_zero
  | cons v rest ih =>
      rw [bitsOf, faceOf_or, faceOf_vertex, ih, List.toFinset_cons]
      ext x
      simp

private def decodeFamily (masks : List FaceMask) : Faces := (masks.map faceOf).toFinset

private theorem mem_decodeFamily {masks : List FaceMask} {f : Face} :
    f ∈ decodeFamily masks ↔ ∃ m ∈ masks, faceOf m = f := by
  simp only [decodeFamily, List.mem_toFinset, List.mem_map]

private theorem mask_in_family {masks : List FaceMask} {m : FaceMask} :
    faceOf m ∈ decodeFamily masks ↔ m ∈ masks := by
  constructor
  · rintro h
    obtain ⟨b, hb, eq⟩ := mem_decodeFamily.mp h
    exact faceOf_injective eq ▸ hb
  · exact fun h => mem_decodeFamily.mpr ⟨m, h, rfl⟩

private structure MaskMove where
  vertices : List Vertex
  vertex : Vertex

private def MaskMove.freeMask (m : MaskMove) : FaceMask := bitsOf m.vertices

private def MaskMove.topMask (m : MaskMove) : FaceMask :=
  vertexBit m.vertex ||| m.freeMask

private def MaskMove.move (m : MaskMove) : Move := ⟨faceOf m.freeMask, m.vertex⟩

private theorem topMask_decodes (m : MaskMove) : faceOf m.topMask = m.move.top := by
  rw [MaskMove.topMask, faceOf_or, faceOf_vertex]
  change {m.vertex} ∪ faceOf m.freeMask = insert m.vertex (faceOf m.freeMask)
  ext x
  simp

private def MaskMove.remaining (m : MaskMove) (source : List FaceMask) : List FaceMask :=
  source.filter fun f => decide (f ≠ m.freeMask ∧ f ≠ m.topMask)

private theorem remaining_decodes (m : MaskMove) (source : List FaceMask) :
    decodeFamily (m.remaining source) = m.move.remove (decodeFamily source) := by
  ext f
  simp only [mem_decodeFamily, MaskMove.remaining, List.mem_filter, decide_eq_true_eq,
    Move.remove, Finset.mem_erase]
  constructor
  · rintro ⟨b, ⟨hb, hf, ht⟩, rfl⟩
    refine ⟨?_, ?_, b, hb, rfl⟩
    · exact fun h => ht (faceOf_injective (h.trans (topMask_decodes m).symm))
    · exact fun h => hf (faceOf_injective h)
  · rintro ⟨ht, hf, b, hb, rfl⟩
    refine ⟨b, ⟨hb, ?_, ?_⟩, rfl⟩
    · exact fun h => hf (congrArg faceOf h)
    · exact fun h => ht ((congrArg faceOf h).trans (topMask_decodes m))

private def checkMove (source : List FaceMask) (m : MaskMove) : Bool :=
  decide (m.freeMask.getLsbD m.vertex.val ≠ true) &&
    decide (m.freeMask ≠ 0) &&
    source.contains m.freeMask &&
    source.contains m.topMask &&
    (m.remaining source).all (fun f => decide (m.freeMask &&& f ≠ m.freeMask)) &&
    m.vertices.all (fun u =>
      (m.remaining source).contains (m.topMask &&& ~~~vertexBit u))

private theorem checkMove_sound {source : List FaceMask} {m : MaskMove}
    (check : checkMove source m = true) : m.move.Valid (decodeFamily source) := by
  simp only [checkMove, Bool.and_eq_true_eq_eq_true_and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, List.all_eq_true] at check
  obtain ⟨⟨⟨⟨⟨vertexAway, nonzero⟩, hasFree⟩, hasTop⟩, noCoface⟩, hasOpposite⟩ := check
  refine ⟨?_, ?_, mask_in_family.mpr hasFree, ?_, ?_, ?_⟩
  · exact fun h => vertexAway (mem_faceOf.mp h)
  · apply Finset.nonempty_iff_ne_empty.mpr
    exact fun h => nonzero (faceOf_injective (h.trans faceOf_zero.symm))
  · rw [← topMask_decodes]
    exact mask_in_family.mpr hasTop
  · intro f hf hsub
    rw [← remaining_decodes] at hf
    obtain ⟨b, hb, rfl⟩ := mem_decodeFamily.mp hf
    exact noCoface b hb ((mask_subset _ _).mpr hsub)
  · intro u hu
    have inVertices : u ∈ m.vertices := by
      change u ∈ faceOf (bitsOf m.vertices) at hu
      rw [faceOf_bitsOf] at hu
      exact List.mem_toFinset.mp hu
    have membership : m.topMask &&& ~~~vertexBit u ∈ m.remaining source :=
      by simpa only [List.contains_iff_mem] using (hasOpposite u inVertices)
    have decoded := mask_in_family.mpr membership
    rwa [faceOf_erase, topMask_decodes, remaining_decodes] at decoded

private def checkMasks (target : List FaceMask) : List FaceMask → List MaskMove → Bool
  | source, [] => source == target
  | source, m :: moves => checkMove source m && checkMasks target (m.remaining source) moves

private theorem checkMasks_sound {source target : List FaceMask} {moves : List MaskMove}
    (h : checkMasks target source moves = true) : Trace (decodeFamily source) (decodeFamily target) := by
  induction moves generalizing source with
  | nil =>
      change (source == target) = true at h
      have eq : source = target := beq_iff_eq.mp h
      subst target
      exact Trace.refl _
  | cons m moves ih =>
      change (checkMove source m && checkMasks target (m.remaining source) moves) = true at h
      rw [Bool.and_eq_true_eq_eq_true_and_eq_true] at h
      have remaining := ih h.2
      rw [remaining_decodes] at remaining
      exact Trace.step m.move (checkMove_sound h.1) remaining

private def listFacets (facets : List (List Vertex)) : Faces :=
  (facets.map List.toFinset).toFinset

private def rawMaskClosure (facets : List (List Vertex)) : List FaceMask :=
  facets.flatMap fun face =>
    (face.sublists.map bitsOf).filter fun m => decide (m ≠ 0)

private def insertMask (m : FaceMask) : List FaceMask → List FaceMask
  | [] => [m]
  | n :: ns =>
    if m = n then n :: ns
    else if m.toNat ≤ n.toNat then m :: n :: ns
    else n :: insertMask m ns

private theorem mem_insertMask (a m : FaceMask) (ms : List FaceMask) :
    a ∈ insertMask m ms ↔ a = m ∨ a ∈ ms := by
  induction ms with
  | nil => simp [insertMask]
  | cons n ns ih =>
    by_cases same : m = n
    · subst n
      simp [insertMask]
    by_cases less : m.toNat ≤ n.toNat
    · simp [insertMask, same, less]
    · simp only [insertMask, same, if_false, less, List.mem_cons, ih, or_left_comm]

private def normalizeMasks : List FaceMask → List FaceMask
  | [] => []
  | m :: ms => insertMask m (normalizeMasks ms)

private theorem mem_normalizeMasks {m : FaceMask} (ms : List FaceMask) :
    m ∈ normalizeMasks ms ↔ m ∈ ms := by
  induction ms with
  | nil => rfl
  | cons n ns ih => rw [normalizeMasks, mem_insertMask, ih, List.mem_cons]

private def maskClosure (facets : List (List Vertex)) : List FaceMask :=
  normalizeMasks (rawMaskClosure facets)

private theorem mem_maskClosure {m : FaceMask} {facets : List (List Vertex)} :
    m ∈ maskClosure facets ↔ m ∈ rawMaskClosure facets :=
  mem_normalizeMasks _

private theorem maskClosure_decodes (facets : List (List Vertex)) :
    decodeFamily (maskClosure facets) = faceClosure (listFacets facets) := by
  ext f
  rw [mem_decodeFamily, mem_faceClosure]
  simp only [mem_maskClosure]
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨row, hrow, selected⟩ := List.mem_flatMap.mp hm
    obtain ⟨inMap, nz⟩ := List.mem_filter.mp selected
    obtain ⟨sub, hsub, rfl⟩ := List.mem_map.mp inMap
    refine ⟨?_, row.toFinset, ?_, ?_⟩
    · exact fun h => (of_decide_eq_true nz) (faceOf_injective (h.trans faceOf_zero.symm))
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨row, hrow, rfl⟩)
    · rw [faceOf_bitsOf]
      intro v hv
      exact List.mem_toFinset.mpr ((List.mem_sublists.mp hsub).subset (List.mem_toFinset.mp hv))
  · rintro ⟨nonempty, g, hg, incl⟩
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    let sub := row.filter fun v => decide (v ∈ f)
    have eq : faceOf (bitsOf sub) = f := by
      rw [faceOf_bitsOf]
      ext v
      simp only [sub, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hv => ⟨List.mem_toFinset.mp (incl hv), hv⟩⟩
    refine ⟨bitsOf sub, ?_, eq⟩
    apply List.mem_flatMap.mpr
    refine ⟨row, hrow, List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact List.mem_map.mpr ⟨sub, List.mem_sublists.mpr List.filter_sublist, rfl⟩
    · exact decide_eq_true (fun h => nonempty (eq.symm.trans ((congrArg faceOf h).trans faceOf_zero)))

private def collarVertices (w : Boundary → GraphVertex) (i : Boundary) (j : Region) : List Vertex :=
  let u := baseVertex (w i)
  let v := baseVertex (w (i + 1))
  let x := rimVertex i
  let y := rimVertex (i + 1)
  if j = 0 then [u, v, x]
  else if j = 1 then [v, x, y]
  else [x, y, capVertex]

private def walkLists (w : Boundary → GraphVertex) : List (List Vertex) :=
  [0, 1, 2] :: (List.finRange 18).flatMap fun i => (List.finRange 3).map (collarVertices w i)

private def graphEdges : List (List Vertex) := [[0, 3], [3, 4], [4, 0]]

private def walkMasks (w : Boundary → GraphVertex) : List FaceMask :=
  maskClosure (walkLists w ++ graphEdges)

def walkFaces (w : Boundary → GraphVertex) : Faces := decodeFamily (walkMasks w)

private theorem collarVertices_initial (i : Boundary) (j : Region) :
    (collarVertices walk i j).toFinset = baseFace i j := by
  by_cases h₀ : j = 0
  · simp [collarVertices, baseFace, h₀]
  by_cases h₁ : j = 1 <;> simp [collarVertices, baseFace, h₀, h₁]

private theorem walkLists_initial : listFacets (walkLists walk) = initialFacets := by
  have first : ([0, 1, 2] : List Vertex).toFinset = addedDisc := by decide +kernel
  rw [listFacets, walkLists, List.map_cons, List.toFinset_cons, first, initialFacets]
  apply congrArg (insert addedDisc)
  ext f
  constructor
  · intro hf
    obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    obtain ⟨i, _, next⟩ := List.mem_flatMap.mp rowMem
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp next
    rw [collarVertices_initial]
    exact baseFace_mem i j
  · intro hf
    obtain ⟨i, j, rfl⟩ := mem_baseFacets hf
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨collarVertices walk i j, ?_, collarVertices_initial i j⟩
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

private theorem listFacets_append (as bs : List (List Vertex)) :
    listFacets (as ++ bs) = listFacets as ∪ listFacets bs := by
  simp only [listFacets, List.map_append, List.toFinset_append]

private theorem graphEdges_bound {f : Face} (hf : f ∈ listFacets graphEdges) :
    ∃ g ∈ initialFacets, f ⊆ g := by
  have edges : listFacets graphEdges = {{0, 3}, {3, 4}, {4, 0}} := by decide +kernel
  rw [edges] at hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  have member (i : Boundary) : baseFace i 0 ∈ initialFacets :=
    Finset.mem_insert_of_mem (baseFace_mem i 0)
  rcases hf with rfl | rfl | rfl
  · exact ⟨baseFace 3 0, member 3, by decide +kernel⟩
  · exact ⟨baseFace 4 0, member 4, by decide +kernel⟩
  · exact ⟨baseFace 5 0, member 5, by decide +kernel⟩

theorem walkFaces_initial : walkFaces walk = initialFaces := by
  rw [walkFaces, walkMasks, maskClosure_decodes, listFacets_append, walkLists_initial]
  ext f
  simp only [initialFaces, mem_faceClosure, Finset.mem_union]
  constructor
  · rintro ⟨hn, g, hg | hg, hsub⟩
    · exact ⟨hn, g, hg, hsub⟩
    · obtain ⟨other, hm, gh⟩ := graphEdges_bound hg
      exact ⟨hn, other, hm, hsub.trans gh⟩
  · rintro ⟨hn, g, hg, sub⟩
    exact ⟨hn, g, Or.inl hg, sub⟩

private structure RimEdit where
  index : Boundary
  replacement : GraphVertex
  toBefore : List MaskMove
  toAfter : List MaskMove

private def edits : Fin 24 → RimEdit :=
  ![
    ⟨1, 0,
      [⟨[0, 2, 6], 1⟩, ⟨[0, 5, 6], 1⟩, ⟨[0, 6], 1⟩],
      [⟨[1, 2, 6], 0⟩, ⟨[1, 5, 6], 0⟩, ⟨[1, 5], 0⟩, ⟨[1, 6], 0⟩]⟩,
    ⟨2, 0,
      [⟨[0, 6, 7], 2⟩],
      [⟨[2, 6, 7], 0⟩, ⟨[2, 6], 0⟩, ⟨[2, 7], 0⟩]⟩,
    ⟨7, 0,
      [⟨[0, 2, 12], 1⟩, ⟨[0, 11, 12], 1⟩, ⟨[0, 12], 1⟩],
      [⟨[1, 2, 12], 0⟩, ⟨[1, 11, 12], 0⟩, ⟨[1, 11], 0⟩, ⟨[1, 12], 0⟩]⟩,
    ⟨8, 0,
      [⟨[0, 12, 13], 2⟩],
      [⟨[2, 12, 13], 0⟩, ⟨[2, 12], 0⟩, ⟨[2, 13], 0⟩]⟩,
    ⟨13, 0,
      [⟨[0, 1, 18], 2⟩, ⟨[0, 17, 18], 2⟩, ⟨[0, 18], 2⟩],
      [⟨[1, 2, 18], 0⟩, ⟨[2, 17, 18], 0⟩, ⟨[2, 17], 0⟩, ⟨[2, 18], 0⟩]⟩,
    ⟨14, 0,
      [⟨[0, 18, 19], 1⟩],
      [⟨[1, 18, 19], 0⟩, ⟨[1, 18], 0⟩, ⟨[1, 19], 0⟩]⟩,
    ⟨6, 4,
      [⟨[4, 10, 11], 0⟩, ⟨[4, 11], 0⟩],
      [⟨[0, 10, 11], 4⟩, ⟨[0, 10], 4⟩]⟩,
    ⟨7, 4,
      [⟨[4, 11, 12], 0⟩, ⟨[4, 12], 0⟩],
      [⟨[0, 11, 12], 4⟩, ⟨[0, 11], 4⟩]⟩,
    ⟨8, 4,
      [⟨[4, 12, 13], 0⟩, ⟨[4, 13], 0⟩],
      [⟨[0, 12, 13], 4⟩, ⟨[0, 12], 4⟩]⟩,
    ⟨9, 4,
      [⟨[4, 13, 14], 0⟩],
      [⟨[0, 13, 14], 4⟩, ⟨[0, 13], 4⟩, ⟨[0, 14], 4⟩]⟩,
    ⟨5, 3,
      [⟨[3, 9, 10], 4⟩, ⟨[3, 10], 4⟩],
      [⟨[4, 9, 10], 3⟩, ⟨[4, 9], 3⟩]⟩,
    ⟨6, 3,
      [⟨[3, 10, 11], 4⟩, ⟨[3, 11], 4⟩],
      [⟨[4, 10, 11], 3⟩, ⟨[4, 10], 3⟩]⟩,
    ⟨7, 3,
      [⟨[3, 11, 12], 4⟩, ⟨[3, 12], 4⟩],
      [⟨[4, 11, 12], 3⟩, ⟨[4, 11], 3⟩]⟩,
    ⟨8, 3,
      [⟨[3, 12, 13], 4⟩, ⟨[3, 13], 4⟩],
      [⟨[4, 12, 13], 3⟩, ⟨[4, 12], 3⟩]⟩,
    ⟨9, 3,
      [⟨[3, 13, 14], 4⟩, ⟨[3, 14], 4⟩],
      [⟨[4, 13, 14], 3⟩, ⟨[4, 13], 3⟩]⟩,
    ⟨10, 3,
      [⟨[3, 14, 15], 4⟩],
      [⟨[4, 14, 15], 3⟩, ⟨[4, 14], 3⟩, ⟨[4, 15], 3⟩]⟩,
    ⟨4, 0,
      [⟨[0, 8, 9], 3⟩, ⟨[0, 9], 3⟩],
      [⟨[3, 8, 9], 0⟩, ⟨[3, 8], 0⟩]⟩,
    ⟨5, 0,
      [⟨[0, 9, 10], 3⟩, ⟨[0, 10], 3⟩],
      [⟨[3, 9, 10], 0⟩, ⟨[3, 9], 0⟩]⟩,
    ⟨6, 0,
      [⟨[0, 10, 11], 3⟩, ⟨[0, 11], 3⟩],
      [⟨[3, 10, 11], 0⟩, ⟨[3, 10], 0⟩]⟩,
    ⟨7, 0,
      [⟨[0, 11, 12], 3⟩, ⟨[0, 12], 3⟩],
      [⟨[3, 11, 12], 0⟩, ⟨[3, 11], 0⟩]⟩,
    ⟨8, 0,
      [⟨[0, 12, 13], 3⟩, ⟨[0, 13], 3⟩],
      [⟨[3, 12, 13], 0⟩, ⟨[3, 12], 0⟩]⟩,
    ⟨9, 0,
      [⟨[0, 13, 14], 3⟩, ⟨[0, 14], 3⟩],
      [⟨[3, 13, 14], 0⟩, ⟨[3, 13], 0⟩]⟩,
    ⟨10, 0,
      [⟨[0, 14, 15], 3⟩, ⟨[0, 15], 3⟩],
      [⟨[3, 14, 15], 0⟩, ⟨[3, 14], 0⟩]⟩,
    ⟨11, 0,
      [⟨[0, 15, 16], 3⟩],
      [⟨[3, 15, 16], 0⟩, ⟨[3, 15], 0⟩, ⟨[3, 16], 0⟩]⟩]

private def finalMoves : List MaskMove :=
  [
    ⟨[1, 2], 0⟩, ⟨[0, 3], 22⟩, ⟨[0, 4], 20⟩, ⟨[0, 22], 5⟩, ⟨[0, 5], 6⟩,
    ⟨[0, 6], 7⟩, ⟨[0, 7], 8⟩, ⟨[0, 8], 9⟩, ⟨[0, 9], 10⟩, ⟨[0, 10], 11⟩,
    ⟨[0, 11], 12⟩, ⟨[0, 12], 13⟩, ⟨[0, 13], 14⟩, ⟨[0, 14], 15⟩, ⟨[0, 15], 16⟩,
    ⟨[0, 16], 17⟩, ⟨[0, 17], 18⟩, ⟨[0, 18], 19⟩, ⟨[0, 20], 19⟩, ⟨[3, 4], 21⟩,
    ⟨[3, 22], 21⟩, ⟨[4, 21], 20⟩, ⟨[5, 6], 23⟩, ⟨[5, 23], 22⟩, ⟨[6, 23], 7⟩,
    ⟨[7, 23], 8⟩, ⟨[8, 23], 9⟩, ⟨[9, 23], 10⟩, ⟨[10, 23], 11⟩, ⟨[11, 23], 12⟩,
    ⟨[12, 23], 13⟩, ⟨[13, 23], 14⟩, ⟨[14, 23], 15⟩, ⟨[15, 23], 16⟩, ⟨[16, 23], 17⟩,
    ⟨[17, 23], 18⟩, ⟨[18, 23], 19⟩, ⟨[19, 23], 20⟩, ⟨[20, 23], 21⟩, ⟨[22, 23], 21⟩,
    ⟨[1], 0⟩, ⟨[2], 0⟩, ⟨[3], 21⟩, ⟨[4], 20⟩, ⟨[5], 22⟩,
    ⟨[6], 7⟩, ⟨[7], 8⟩, ⟨[8], 9⟩, ⟨[9], 10⟩, ⟨[10], 11⟩,
    ⟨[11], 12⟩, ⟨[12], 13⟩, ⟨[13], 14⟩, ⟨[14], 15⟩, ⟨[15], 16⟩,
    ⟨[16], 17⟩, ⟨[17], 18⟩, ⟨[18], 19⟩, ⟨[22], 21⟩, ⟨[23], 21⟩,
    ⟨[21], 20⟩, ⟨[20], 19⟩, ⟨[19], 0⟩]


/- The face masks below are the nonempty subfaces of the rim complexes and
their bridges. Masks common to every rim complex are stored once. Each
bridge records the masks it adds to the preceding rim complex. -/
private def persistentMasks : List FaceMask :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17,
   24, 32, 33, 64, 96, 128, 129, 192, 256, 257, 384,
   385, 512, 768, 1024, 1536, 2048, 3072, 4096, 6144, 8192, 12288,
   16384, 24576, 32768, 49152, 65536, 65537, 98304, 131072, 131073, 196608, 196609,
   262144, 393216, 524288, 524289, 786432, 1048576, 1048577, 1048592, 1048593, 1572864, 1572865,
   2097152, 2097160, 2097168, 2097176, 3145728, 3145744, 4194304, 4194305, 4194312, 4194313, 4194336,
   4194337, 6291456, 6291464, 8388608, 8388640, 8388672, 8388704, 8388736, 8388800, 8388864, 8388992,
   8389120, 8389376, 8389632, 8390144, 8390656, 8391680, 8392704, 8394752, 8396800, 8400896, 8404992,
   8413184, 8421376, 8437760, 8454144, 8486912, 8519680, 8585216, 8650752, 8781824, 8912896, 9175040,
   9437184, 9961472, 10485760, 11534336, 12582912, 12582944, 14680064]

private def snapshotChanges : Fin 25 → List FaceMask :=
  ![
    [34, 35, 66, 68, 70, 98, 132, 133, 196, 264,
     265, 520, 528, 536, 776, 1025, 1040, 1041, 1552, 2049,
     2050, 2051, 3073, 4098, 4100, 4102, 6146, 8193, 8196, 8197,
     12292, 16385, 16400, 16401, 24577, 32776, 32784, 32792, 49168, 65544,
     65545, 98312, 131076, 131077, 262146, 262148, 262150, 393220, 524290, 524291,
     786434],
    [65, 68, 69, 97, 132, 133, 196, 264, 265, 520,
     528, 536, 776, 1025, 1040, 1041, 1552, 2049, 2050, 2051,
     3073, 4098, 4100, 4102, 6146, 8193, 8196, 8197, 12292, 16385,
     16400, 16401, 24577, 32776, 32784, 32792, 49168, 65544, 65545, 98312,
     131076, 131077, 262146, 262148, 262150, 393220, 524290, 524291, 786434],
    [65, 97, 193, 264, 265, 520, 528, 536, 776, 1025,
     1040, 1041, 1552, 2049, 2050, 2051, 3073, 4098, 4100, 4102,
     6146, 8193, 8196, 8197, 12292, 16385, 16400, 16401, 24577, 32776,
     32784, 32792, 49168, 65544, 65545, 98312, 131076, 131077, 262146, 262148,
     262150, 393220, 524290, 524291, 786434],
    [65, 97, 193, 264, 265, 520, 528, 536, 776, 1025,
     1040, 1041, 1552, 2049, 3073, 4097, 4100, 4101, 6145, 8193,
     8196, 8197, 12292, 16385, 16400, 16401, 24577, 32776, 32784, 32792,
     49168, 65544, 65545, 98312, 131076, 131077, 262146, 262148, 262150, 393220,
     524290, 524291, 786434],
    [65, 97, 193, 264, 265, 520, 528, 536, 776, 1025,
     1040, 1041, 1552, 2049, 3073, 4097, 6145, 8193, 12289, 16385,
     16400, 16401, 24577, 32776, 32784, 32792, 49168, 65544, 65545, 98312,
     131076, 131077, 262146, 262148, 262150, 393220, 524290, 524291, 786434],
    [65, 97, 193, 264, 265, 520, 528, 536, 776, 1025,
     1040, 1041, 1552, 2049, 3073, 4097, 6145, 8193, 12289, 16385,
     16400, 16401, 24577, 32776, 32784, 32792, 49168, 65544, 65545, 98312,
     262145, 262146, 262147, 393217, 524290, 524291, 786434],
    [65, 97, 193, 264, 265, 520, 528, 536, 776, 1025,
     1040, 1041, 1552, 2049, 3073, 4097, 6145, 8193, 12289, 16385,
     16400, 16401, 24577, 32776, 32784, 32792, 49168, 65544, 65545, 98312,
     262145, 393217, 786433],
    [65, 97, 193, 264, 265, 520, 528, 536, 776, 1040,
     1552, 2049, 2064, 2065, 3088, 4097, 6145, 8193, 12289, 16385,
     16400, 16401, 24577, 32776, 32784, 32792, 49168, 65544, 65545, 98312,
     262145, 393217, 786433],
    [65, 97, 193, 264, 265, 520, 528, 536, 776, 1040,
     1552, 2064, 3088, 4097, 4112, 4113, 6160, 8193, 12289, 16385,
     16400, 16401, 24577, 32776, 32784, 32792, 49168, 65544, 65545, 98312,
     262145, 393217, 786433],
    [65, 97, 193, 264, 265, 520, 528, 536, 776, 1040,
     1552, 2064, 3088, 4112, 6160, 8193, 8208, 8209, 12304, 16385,
     16400, 16401, 24577, 32776, 32784, 32792, 49168, 65544, 65545, 98312,
     262145, 393217, 786433],
    [65, 97, 193, 264, 265, 520, 528, 536, 776, 1040,
     1552, 2064, 3088, 4112, 6160, 8208, 12304, 16400, 24592, 32776,
     32784, 32792, 49168, 65544, 65545, 98312, 262145, 393217, 786433],
    [65, 97, 193, 264, 265, 520, 776, 1032, 1040, 1048,
     1544, 2064, 3088, 4112, 6160, 8208, 12304, 16400, 24592, 32776,
     32784, 32792, 49168, 65544, 65545, 98312, 262145, 393217, 786433],
    [65, 97, 193, 264, 265, 520, 776, 1032, 1544, 2056,
     2064, 2072, 3080, 4112, 6160, 8208, 12304, 16400, 24592, 32776,
     32784, 32792, 49168, 65544, 65545, 98312, 262145, 393217, 786433],
    [65, 97, 193, 264, 265, 520, 776, 1032, 1544, 2056,
     3080, 4104, 4112, 4120, 6152, 8208, 12304, 16400, 24592, 32776,
     32784, 32792, 49168, 65544, 65545, 98312, 262145, 393217, 786433],
    [65, 97, 193, 264, 265, 520, 776, 1032, 1544, 2056,
     3080, 4104, 6152, 8200, 8208, 8216, 12296, 16400, 24592, 32776,
     32784, 32792, 49168, 65544, 65545, 98312, 262145, 393217, 786433],
    [65, 97, 193, 264, 265, 520, 776, 1032, 1544, 2056,
     3080, 4104, 6152, 8200, 12296, 16392, 16400, 16408, 24584, 32776,
     32784, 32792, 49168, 65544, 65545, 98312, 262145, 393217, 786433],
    [65, 97, 193, 264, 265, 520, 776, 1032, 1544, 2056,
     3080, 4104, 6152, 8200, 12296, 16392, 24584, 32776, 49160, 65544,
     65545, 98312, 262145, 393217, 786433],
    [65, 97, 193, 513, 520, 521, 769, 1032, 1544, 2056,
     3080, 4104, 6152, 8200, 12296, 16392, 24584, 32776, 49160, 65544,
     65545, 98312, 262145, 393217, 786433],
    [65, 97, 193, 513, 769, 1025, 1032, 1033, 1537, 2056,
     3080, 4104, 6152, 8200, 12296, 16392, 24584, 32776, 49160, 65544,
     65545, 98312, 262145, 393217, 786433],
    [65, 97, 193, 513, 769, 1025, 1537, 2049, 2056, 2057,
     3073, 4104, 6152, 8200, 12296, 16392, 24584, 32776, 49160, 65544,
     65545, 98312, 262145, 393217, 786433],
    [65, 97, 193, 513, 769, 1025, 1537, 2049, 3073, 4097,
     4104, 4105, 6145, 8200, 12296, 16392, 24584, 32776, 49160, 65544,
     65545, 98312, 262145, 393217, 786433],
    [65, 97, 193, 513, 769, 1025, 1537, 2049, 3073, 4097,
     6145, 8193, 8200, 8201, 12289, 16392, 24584, 32776, 49160, 65544,
     65545, 98312, 262145, 393217, 786433],
    [65, 97, 193, 513, 769, 1025, 1537, 2049, 3073, 4097,
     6145, 8193, 12289, 16385, 16392, 16393, 24577, 32776, 49160, 65544,
     65545, 98312, 262145, 393217, 786433],
    [65, 97, 193, 513, 769, 1025, 1537, 2049, 3073, 4097,
     6145, 8193, 12289, 16385, 24577, 32769, 32776, 32777, 49153, 65544,
     65545, 98312, 262145, 393217, 786433],
    [65, 97, 193, 513, 769, 1025, 1537, 2049, 3073, 4097,
     6145, 8193, 12289, 16385, 24577, 32769, 49153, 98305, 262145, 393217,
     786433]]

private def bridgeAdditions : Fin 24 → List FaceMask :=
  ![
    [65, 67, 69, 71, 97, 99],
    [193, 197],
    [4097, 4099, 4101, 4103, 6145, 6147],
    [12289, 12293],
    [262145, 262147, 262149, 262151, 393217, 393221],
    [786433, 786435],
    [2064, 2065, 3088, 3089],
    [4112, 4113, 6160, 6161],
    [8208, 8209, 12304, 12305],
    [24592, 24593],
    [1032, 1048, 1544, 1560],
    [2056, 2072, 3080, 3096],
    [4104, 4120, 6152, 6168],
    [8200, 8216, 12296, 12312],
    [16392, 16408, 24584, 24600],
    [49160, 49176],
    [513, 521, 769, 777],
    [1025, 1033, 1537, 1545],
    [2049, 2057, 3073, 3081],
    [4097, 4105, 6145, 6153],
    [8193, 8201, 12289, 12297],
    [16385, 16393, 24577, 24585],
    [32769, 32777, 49153, 49161],
    [98305, 98313]]

private def snapshotMasks (i : Fin 25) : List FaceMask :=
  snapshotChanges i ++ persistentMasks

private def beforeIndex (i : Fin 24) : Fin 25 := i.castSucc

private def afterIndex (i : Fin 24) : Fin 25 := i.succ

private def bridgeMasks (i : Fin 24) : List FaceMask :=
  (bridgeAdditions i).foldr insertMask (snapshotChanges (beforeIndex i)) ++ persistentMasks

private theorem decode_normalize (masks : List FaceMask) :
    decodeFamily (normalizeMasks masks) = decodeFamily masks := by
  ext f
  simp only [mem_decodeFamily, mem_normalizeMasks]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem initial_masks_sorted :
    normalizeMasks (snapshotMasks 0) = walkMasks walk := by
  decide +kernel

private theorem snapshot_initial : decodeFamily (snapshotMasks 0) = initialFaces := by
  have h := congrArg decodeFamily initial_masks_sorted
  rw [decode_normalize] at h
  exact h.trans walkFaces_initial

private def bridgeChecks (i : Fin 24) : Bool :=
  checkMasks (snapshotMasks (beforeIndex i)) (bridgeMasks i) (edits i).toBefore &&
    checkMasks (snapshotMasks (afterIndex i)) (bridgeMasks i) (edits i).toAfter

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem bridgeChecks_pass (i : Fin 24) : bridgeChecks i = true := by
  fin_cases i <;> decide +kernel

private theorem bridge_trace (i : Fin 24) :
    Trace (decodeFamily (bridgeMasks i)) (decodeFamily (snapshotMasks (beforeIndex i))) ∧
      Trace (decodeFamily (bridgeMasks i)) (decodeFamily (snapshotMasks (afterIndex i))) := by
  have h := bridgeChecks_pass i
  rw [bridgeChecks, Bool.and_eq_true_eq_eq_true_and_eq_true] at h
  exact ⟨checkMasks_sound h.1, checkMasks_sound h.2⟩

private theorem decoded_final : decodeFamily [vertexBit 0] = finalFaces := by
  simp [decodeFamily, faceOf_vertex, finalFaces]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem final_trace : Trace (decodeFamily (snapshotMasks 24)) finalFaces := by
  rw [← decoded_final]
  exact checkMasks_sound (moves := finalMoves) (by decide +kernel)

/-- A property invariant under the verified moves propagates back from the
one-vertex realization to the actual initial complex. -/
theorem transfer (P : Faces → Prop)
    (invariant : ∀ {source target}, Trace source target → (P source ↔ P target))
    (point : P finalFaces) : P initialFaces := by
  have chain (n : ℕ) (hn : n ≤ 24) :
      P (decodeFamily (snapshotMasks ⟨n, by omega⟩)) ↔ P (decodeFamily (snapshotMasks 0)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        have hi : n < 24 := by omega
        have links := bridge_trace ⟨n, hi⟩
        exact ((invariant links.2).symm.trans (invariant links.1)).trans (ih (by omega))
  rw [← snapshot_initial]
  exact (chain 24 (by decide)).mp ((invariant final_trace).mpr point)

end SimplePathObstruction.CollapseCertificate

/-!
Contractibility of the filled braid complex follows from the finite collapse
trace. Passing to the nonempty face closure leaves the realization unchanged.
-/

open Set
open scoped BigOperators

namespace SimplePathObstruction.BraidModel

open BraidComplex CollapseCertificate FiniteRealization

private theorem contractible_iff_of_trace {source target : Faces} (trace : Trace source target) :
    ContractibleSpace (Realization source) ↔ ContractibleSpace (Realization target) := by
  induction trace with
  | refl => rfl
  | @step source target move valid remaining ih =>
      have geometric : Collapse.Valid source (move.remove source) move.free move.vertex :=
        ⟨move.remove_subset source, valid.1, valid.2.1, valid.2.2.2.1,
          fun _ hf => move.mem_or_removed hf, valid.2.2.2.2.1, valid.2.2.2.2.2⟩
      obtain ⟨equivalence⟩ := Collapse.homotopyEquiv geometric
      exact equivalence.contractibleSpace_iff.trans ih

private theorem realization_faceClosure (facets : Faces) :
    realizationSet (faceClosure facets) = realizationSet facets := by
  ext x
  simp only [mem_realizationSet]
  constructor
  · rintro ⟨face, hf, zero⟩
    obtain ⟨_, facet, hfacet, incl⟩ := mem_faceClosure.mp hf
    exact ⟨facet, hfacet, fun v hv => zero v (fun h => hv (incl h))⟩
  · rintro ⟨face, hf, zero⟩
    have nonempty : face ≠ ∅ := by
      intro empty
      have all_zero (v : Vertex) : x v = 0 := zero v (by simp [empty])
      have mass : (∑ v : Vertex, x v) = 1 := x.property.2
      simp [all_zero] at mass
    exact ⟨face, mem_faceClosure.mpr ⟨nonempty, face, hf, Subset.rfl⟩, zero⟩

private theorem final_contractible : ContractibleSpace (Realization finalFaces) := by
  have zero_off (x : Realization finalFaces) (v : Vertex) (hv : v ≠ 0) :
      x.val v = 0 := by
    obtain ⟨face, hf, zero⟩ := mem_realizationSet.mp x.property
    have face_eq : face = {0} := by simpa only [finalFaces, Finset.mem_singleton] using hf
    exact zero v (by simpa only [face_eq, Finset.mem_singleton] using hv)
  have mass_at_zero (x : Realization finalFaces) : x.val 0 = 1 := by
    have mass : (∑ v : Vertex, x.val v) = 1 := x.val.property.2
    have sum_eq : (∑ v : Vertex, x.val v) = x.val 0 :=
      Finset.sum_eq_single 0 (fun v _ hv => zero_off x v hv)
        (fun missing => (missing (Finset.mem_univ 0)).elim)
    exact sum_eq.symm.trans mass
  let : Subsingleton (Realization finalFaces) := ⟨fun x y => point_ext fun v => by
    by_cases h : v = 0
    · subst v
      exact (mass_at_zero x).trans (mass_at_zero y).symm
    · exact (zero_off x v h).trans (zero_off y v h).symm⟩
  let : Nonempty (Realization finalFaces) := ⟨⟨stdSimplex.vertex (S := ℝ) (0 : Vertex),
    mem_realizationSet.mpr ⟨{0}, by simp [finalFaces], fun v hv => by
      have h : v ≠ 0 := fun eq => hv (by simp [eq])
      simp [stdSimplex.vertex_coe, Pi.single_eq_of_ne h]⟩⟩⟩
  infer_instance

/-- The filled finite braid complex is contractible. -/
theorem filled_contractible : ContractibleSpace Filled := by
  let : ContractibleSpace (Realization initialFaces) :=
    transfer (fun faces => ContractibleSpace (Realization faces))
      (fun trace => contractible_iff_of_trace trace) final_contractible
  have eq : realizationSet initialFaces = realizationSet filledFacets :=
    realization_faceClosure initialFacets
  exact (Homeomorph.setCongr eq).symm.contractibleSpace

end SimplePathObstruction.BraidModel

/-!
A based cube retraction of a nonempty contractible finite realization.

Subtract the apex coordinates to embed into a cube with the apex at zero.
To return to the simplex, translate back, clip negative coordinates and
assign any missing mass proportionally to the apex coordinates.
-/

namespace SimplePathObstruction.RealizationRetract

open Set CubeRetraction FiniteRealization
open scoped BigOperators

noncomputable section

variable {d : ℕ} {facets : Finset (Finset (Fin d))}

def encode (apex : Realization facets) : C(Realization facets, Cube d) where
  toFun x j := ⟨x.val j - apex.val j, ⟨by
    linarith [stdSimplex.zero_le x.val j, stdSimplex.le_one apex.val j], by
    linarith [stdSimplex.le_one x.val j, stdSimplex.zero_le apex.val j]⟩⟩
  continuous_toFun := by
    apply continuous_pi
    intro j
    apply Continuous.subtype_mk
    have coordinate : Continuous (fun x : Realization facets => x.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact coordinate.sub continuous_const

theorem encode_apex (apex : Realization facets) : encode apex apex = zeroCube d := by
  funext i
  apply Subtype.ext
  exact sub_self _

private def positiveCoordinate (apex : stdSimplex ℝ (Fin d)) (z : Cube d) (i : Fin d) : ℝ :=
  max (↑(z i) + apex i) 0

private def positiveMass (apex : stdSimplex ℝ (Fin d)) (z : Cube d) : ℝ :=
  ∑ i, positiveCoordinate apex z i

private def spareMass (apex : stdSimplex ℝ (Fin d)) (z : Cube d) : ℝ :=
  max (1 - positiveMass apex z) 0

private theorem mass_pos (apex : stdSimplex ℝ (Fin d)) (z : Cube d) :
    0 < positiveMass apex z + spareMass apex z := by
  have spare : 1 - positiveMass apex z ≤ spareMass apex z := le_max_left _ _
  linarith

private def normalized (apex : stdSimplex ℝ (Fin d)) (z : Cube d) (i : Fin d) : ℝ :=
  (positiveCoordinate apex z i + spareMass apex z * apex i) /
    (positiveMass apex z + spareMass apex z)

private def simplexOfCube (apex : stdSimplex ℝ (Fin d)) :
    C(Cube d, stdSimplex ℝ (Fin d)) where
  toFun z := ⟨normalized apex z, by
    refine ⟨fun i => div_nonneg ?_ (mass_pos apex z).le, ?_⟩
    · exact add_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) (stdSimplex.zero_le apex i))
    · unfold normalized
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, stdSimplex.sum_eq_one apex, mul_one]
      exact div_self (mass_pos apex z).ne'⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have coord (j : Fin d) : Continuous (fun z : Cube d => positiveCoordinate apex z j) :=
      (((continuous_subtype_val.comp (continuous_apply j)).add continuous_const)).max continuous_const
    have mass : Continuous (positiveMass apex) :=
      continuous_finsetSum _ (fun j _ => coord j)
    have spare : Continuous (spareMass apex) :=
      ((continuous_const.sub mass)).max continuous_const
    exact ((coord i).add (spare.mul continuous_const)).div (mass.add spare)
      (fun z => (mass_pos apex z).ne')

private theorem simplexOfCube_encode (apex x : Realization facets) :
    simplexOfCube apex.val (encode apex x) = x.val := by
  have positive_fixed (i : Fin d) : positiveCoordinate apex.val (encode apex x) i = x.val i := by
    change max (x.val i - apex.val i + apex.val i) 0 = x.val i
    rw [sub_add_cancel, max_eq_left (stdSimplex.zero_le x.val i)]
  have mass_one : positiveMass apex.val (encode apex x) = 1 := by
    unfold positiveMass
    simp only [positive_fixed, stdSimplex.sum_eq_one]
  have spare_zero : spareMass apex.val (encode apex x) = 0 := by
    simp [spareMass, mass_one]
  apply stdSimplex.ext
  funext i
  change normalized apex.val (encode apex x) i = x.val i
  simp only [normalized, positive_fixed, spare_zero, mass_one, zero_mul, add_zero, div_one]

private theorem neighborhood_retraction (apex : Realization facets) :
    ∃ (U : Set (stdSimplex ℝ (Fin d))) (included : realizationSet facets ⊆ U),
      IsOpen U ∧ ∃ (r : C(U, Realization facets)),
        ∀ x : Realization facets, r ⟨x.val, included x.property⟩ = x := by
  have hasFacet : facets.Nonempty := by
    obtain ⟨f, member, _⟩ := mem_realizationSet.mp apex.property
    exact ⟨f, member⟩
  let : Nonempty (Fin d) := by
    by_cases hd : d = 0
    · subst d
      have mass := stdSimplex.sum_eq_one apex.val
      simp at mass
    · exact ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  let supported : Set (stdSimplex ℝ (Fin d)) :=
    {x | ∃ f ∈ facets, ∀ i, i ∉ f → x i = 0}
  have same : realizationSet facets = supported := by
    ext x
    exact mem_realizationSet
  change ∃ (U : Set (stdSimplex ℝ (Fin d))) (included : realizationSet facets ⊆ U),
    IsOpen U ∧ ∃ (r : C(U, ↥(realizationSet facets))),
      ∀ x : ↥(realizationSet facets), r ⟨x.val, included x.property⟩ = x
  rw [same]
  exact FacetRetraction.exists_neighborhood_retraction facets hasFacet

/-- A finite realization with a chosen apex and a contraction is a based
retract of the cube indexed by its vertices. -/
theorem exists_based_retraction (facets : Finset (Finset (Fin d)))
    [ContractibleSpace (Realization facets)] (apex : Realization facets) :
    ∃ (intoCube : C(Realization facets, Cube d)) (decode : C(Cube d, Realization facets)),
      (∀ x, decode (intoCube x) = x) ∧ intoCube apex = zeroCube d := by
  obtain ⟨U, included, opened, r, retracts⟩ := neighborhood_retraction apex
  obtain ⟨p, ⟨H⟩⟩ := id_nullhomotopic (Realization facets)
  let contraction : C(Realization facets × unitInterval, Realization facets) :=
    H.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩
  have start (x : Realization facets) : contraction (x, 0) = x := H.apply_zero x
  have finish (x : Realization facets) : contraction (x, 1) = p := H.apply_one x
  have closed : IsClosed (realizationSet facets) := (isCompact_realizationSet facets).isClosed
  obtain ⟨R, fixed⟩ :=
    global_retract_of_neighborhood_retract closed opened included r retracts p contraction start finish
  refine ⟨encode apex, R.comp (simplexOfCube apex.val), ?_, encode_apex apex⟩
  intro x
  change R (simplexOfCube apex.val (encode apex x)) = x
  rw [simplexOfCube_encode]
  exact fixed x

end

end SimplePathObstruction.RealizationRetract

/-!
These hypotheses specify the remaining geometric model. They imply the negation of
the exact statement submitted in PR #174224. No assumption here is registered
as an axiom.
-/

open Set

namespace SimplePathObstruction


theorem conditional_disproof_of_model
    {K : Type u} [MetricSpace K] [CompactSpace K]
    {a : K} {d : ℕ} (encode : C(K, CubeRetraction.Cube d))
    (decode : C(CubeRetraction.Cube d, K))
    (decode_encode : ∀ x, decode (encode x) = x)
    (encode_apex : encode a = CubeRetraction.zeroCube d)
    (obstructs : ∀ g : K × unitInterval → K, Continuous g →
      (∀ x, g (x, 0) = x) → (∀ x, g (x, 1) = a) →
      (∀ x ≠ a, Function.Injective (fun t : unitInterval => g (x, t))) → False) :
    ¬ (type_of% @OMA.S_mo_364554.main.{u}) := by
  intro proposed
  let topology : TopologicalSpace (ShrinkingWedge.Space a) := inferInstance
  have metrizable : @TopologicalSpace.MetrizableSpace (ShrinkingWedge.Space a) topology := by
    apply Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating
      (fun (n : ℕ) (x : ShrinkingWedge.Space a) => x.1 n)
    · intro n
      exact ShrinkingWedge.continuous_eval a n
    · intro x y distinct
      by_contra! same
      exact distinct (Subtype.ext (funext same))
  let metric := @TopologicalSpace.metrizableSpaceMetric (ShrinkingWedge.Space a) topology metrizable
  have compatible : topology = metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    with_reducible_and_instances rfl
  let : MetricSpace (ShrinkingWedge.Space a) :=
    @MetricSpace.replaceTopology (ShrinkingWedge.Space a) topology metric compatible
  let : TietzeExtension.{u} (ShrinkingWedge.Space a) :=
    CubeRetraction.coordinate_wedge_tietze a encode decode decode_encode encode_apex
  have is_anr : OMA.S_mo_364554.IsMetricANR (ShrinkingWedge.Space a) :=
    metric_anr_of_tietze_retract (ContinuousMap.id _) (ContinuousMap.id _) (fun _ => rfl)
  obtain ⟨V, diag, openV, paths, continuous_paths, ends, diagonal, simple⟩ :=
    proposed (ShrinkingWedge.Space a) is_anr
  obtain ⟨g, cont, start, finish, injective_paths⟩ :=
    simple_contraction_from_local_selection
      (ShrinkingWedge.insert a) (ShrinkingWedge.isEmbedding_insert a)
      (ShrinkingWedge.insert_apex a) (fun _ hV hv => ShrinkingWedge.exists_range_subset a hV hv)
      (ShrinkingWedge.isClopen_sheet a) openV diag paths continuous_paths ends diagonal simple
  exact obstructs g cont start finish injective_paths

end SimplePathObstruction

namespace SimplePathObstruction

open BraidModel


set_option maxRecDepth 24000 in
private theorem concreteDisproof : ¬ (type_of% @OMA.S_mo_364554.main.{u}) := by
  letI : ContractibleSpace Filled := filled_contractible
  letI : ConnectedSpace Cover := BraidConnectivity.coveringSpaceConnected
  obtain ⟨encode, decode, decode_encode, encode_apex⟩ :=
    RealizationRetract.exists_based_retraction filledFacets barycenter
  have obstructs : ∀ g : Filled × unitInterval → Filled, Continuous g →
      (∀ x, g (x, 0) = x) → (∀ x, g (x, 1) = barycenter) →
      (∀ x ≠ barycenter, Function.Injective (fun t : unitInterval => g (x, t))) → False :=
    no_simple_contraction_after_retraction isOpen_diskInterior barycenter_mem_diskInterior
      includePunctured radialRetraction radialRetraction_include
      (fun _ hx => radialRetraction_mem_aCircle hx)
      BraidCoverCertificate.braid_projection_is_covering BraidSplit.isClopen_side BraidSplit.split
  let e : ULift.{u} Filled ≃ₜ Filled := Homeomorph.ulift
  let down : C(ULift.{u} Filled, Filled) := ⟨e, e.continuous⟩
  let up : C(Filled, ULift.{u} Filled) := ⟨e.symm, e.symm.continuous⟩
  apply conditional_disproof_of_model (a := up barycenter)
    (encode.comp down) (up.comp decode)
  · intro x
    change e.symm (decode (encode (e x))) = x
    rw [decode_encode, e.symm_apply_apply]
  · change encode (e (e.symm barycenter)) = _
    rwa [e.apply_symm_apply]
  · intro g continuous_g starts ends simple
    let lower (z : Filled × unitInterval) : Filled := e (g (e.symm z.1, z.2))
    apply obstructs lower
    · exact e.continuous.comp
        (continuous_g.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd))
    · intro x
      change e (g (e.symm x, 0)) = x
      rw [starts, e.apply_symm_apply]
    · intro x
      change e (g (e.symm x, 1)) = barycenter
      rw [ends]
      exact e.apply_symm_apply barycenter
    · intro x different t s eq
      have not_apex : e.symm x ≠ up barycenter := fun h => different (e.symm.injective h)
      apply simple (e.symm x) not_apex
      exact e.injective eq

end SimplePathObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364554.main) :=
  SimplePathObstruction.concreteDisproof

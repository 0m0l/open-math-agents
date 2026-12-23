import OMAStatements.S_mo_510865

/-!
Credit: @bigdegenenergy

The disk case has the stronger conclusion of contractibility. The Alexander
contraction inserts a rescaled copy of a homeomorphism into the disk of radius
`t`, leaving the complement fixed. The formulas agree on the sphere of radius
`t` because the original homeomorphism fixes the unit sphere. At `t = 0`
the uniform distance from the identity is at most `2 * t`, so the contraction
extends continuously at zero in the compact-open topology. The remainder only
concerns manifold pairs that are not homeomorphic to a disk with its sphere.
-/

namespace OMA.R_mo_510865_R1

open OMA.S_mo_510865 Set Topology

universe u v

/-- The Alexander trick for the closed unit disk in each Euclidean dimension. -/
def H1 : Prop :=
  ∀ m : ℕ,
    ContractibleSpace (BoundaryFixingHomeomorphs
      (↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1))
      {x | ‖x.val‖ = 1})

/-- The CW-type question for the complementary class of manifold pairs. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (LocalModel n) X],
    (¬ ∃ (m : ℕ) (e : X ≃ₜ ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)),
      ∀ x : X, x ∈ manifoldBoundary X n ↔ ‖(e x).val‖ = 1) →
    ∃ (Y : Type) (t : TopologicalSpace Y),
      letI := t
      T2Space Y ∧ Nonempty (Topology.CWComplex (Set.univ : Set Y)) ∧
        Nonempty (ContinuousMap.HomotopyEquiv
          (BoundaryFixingHomeomorphs X (manifoldBoundary X n)) Y)

theorem continuous_conjugation {X : Type u} {Z : Type v}
    [TopologicalSpace X] [TopologicalSpace Z] {B : Set X} {D : Set Z}
    (e : X ≃ₜ Z) (h : ∀ x, x ∈ B ↔ e x ∈ D) :
    @Continuous (BoundaryFixingHomeomorphs X B) (BoundaryFixingHomeomorphs Z D) _ _
      (fun g => ⟨(e.symm.trans g.val).trans e, by
        intro z hz
        have hB : e.symm z ∈ B := (h (e.symm z)).mpr (by simpa using hz)
        simp only [Homeomorph.trans_apply, g.property _ hB, Homeomorph.apply_symm_apply]⟩) := by
  let j : BoundaryFixingHomeomorphs X B → C(X, X) :=
    fun g => ⟨g.val, g.val.continuous⟩
  have hj : Continuous j := continuous_induced_dom
  apply continuous_induced_rng.mpr
  let a : C(X, Z) := ⟨e, e.continuous⟩
  let b : C(Z, X) := ⟨e.symm, e.symm.continuous⟩
  exact (ContinuousMap.continuous_postcomp a).comp
    ((ContinuousMap.continuous_precomp b).comp hj)

private theorem conjugation {X : Type u} {Z : Type v}
    [TopologicalSpace X] [TopologicalSpace Z] {B : Set X} {D : Set Z}
    (e : X ≃ₜ Z) (h : ∀ x, x ∈ B ↔ e x ∈ D) :
    Nonempty (BoundaryFixingHomeomorphs X B ≃ₜ BoundaryFixingHomeomorphs Z D) := by
  have h' (z : Z) : z ∈ D ↔ e.symm z ∈ B := by
    simpa using (h (e.symm z)).symm
  refine ⟨{
    toFun := fun g => ⟨(e.symm.trans g.val).trans e, ?_⟩
    invFun := fun g => ⟨(e.trans g.val).trans e.symm, ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · intro z hz
    have hB := (h (e.symm z)).mpr (by simpa using hz)
    simp only [Homeomorph.trans_apply, g.property _ hB, Homeomorph.apply_symm_apply]
  · intro x hx
    simp only [Homeomorph.trans_apply, g.property _ ((h x).mp hx),
      Homeomorph.symm_apply_apply]
  · intro g
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    simp [Homeomorph.trans_apply]
  · intro g
    apply Subtype.ext
    apply Homeomorph.ext
    intro z
    simp [Homeomorph.trans_apply]
  · exact continuous_conjugation e h
  · exact continuous_conjugation e.symm h'

/-- A finite chart cover supplies a small coordinate code for each point. -/
private theorem chartedSmall {H : Type} {X : Type u}
    [TopologicalSpace H] [TopologicalSpace X] [CompactSpace X] [ChartedSpace H X] :
    Small.{0} X := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (chartAt H x).source) (fun x => (chartAt H x).open_source) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_chart_source H x⟩)
  have hp (x : X) : ∃ i : ↥s, x ∈ (chartAt H i.val).source := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨his, hix⟩ := mem_iUnion.mp hi
    exact ⟨⟨i, his⟩, hix⟩
  choose i hi using hp
  let f (x : X) : ↥s × H := (i x, chartAt H (i x).val x)
  apply small_of_injective.{0} (f := f)
  intro x y hxy
  have h₀ : i x = i y := congrArg Prod.fst hxy
  have h₁ : chartAt H (i x).val x = chartAt H (i y).val y := congrArg Prod.snd hxy
  rw [← h₀] at h₁
  exact (chartAt H (i x).val).injOn (hi x) (h₀ ▸ hi y) h₁

/-- Transport the chosen charts, so that the boundary predicate transports as well. -/
private theorem transferCharts {X : Type u} {Z : Type v}
    [TopologicalSpace X] [TopologicalSpace Z] (n : ℕ) [ChartedSpace (LocalModel n) X]
    (e : X ≃ₜ Z) :
    ∃ c : ChartedSpace (LocalModel n) Z,
      ∀ x : X, x ∈ manifoldBoundary X n ↔ e x ∈ @manifoldBoundary Z _ n c := by
  let f (z : Z) := e.symm.transOpenPartialHomeomorph (chartAt (LocalModel n) (e.symm z))
  refine ⟨{
    atlas := range f
    chartAt := f
    mem_chart_source := ?_
    chart_mem_atlas := fun z => mem_range_self z }, ?_⟩
  · intro z
    exact mem_chart_source (LocalModel n) (e.symm z)
  · intro x
    cases n with
    | zero => rfl
    | succ n =>
      simp only [manifoldBoundary, ModelWithCorners.boundary, mem_ofPred_eq,
        ModelWithCorners.IsBoundaryPoint]
      change _ ↔ modelWithCornersEuclideanHalfSpace (n + 1)
        (chartAt (LocalModel (n + 1)) (e.symm (e x)) (e.symm (e x))) ∈ _
      rw [e.symm_apply_apply]
      rfl

/-- A homeomorphism transports the CW structure, even across universes. -/
private theorem transferCW {Y : Type} {W : Type u}
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace W]
    (e : Y ≃ₜ W) [CWComplex (univ : Set Y)] : Nonempty (CWComplex (univ : Set W)) := by
  let C := (univ : Set Y)
  let f n (j : RelCWComplex.cell C n) := (RelCWComplex.map n j).transEquiv e.toEquiv
  have hf n (j : RelCWComplex.cell C n) (s : Set (Fin n → ℝ)) :
      f n j '' s = e '' (RelCWComplex.map n j '' s) := by
    rw [image_image]
    rfl
  refine ⟨{ cell := fun n => ULift (RelCWComplex.cell C n)
            map := fun n i => f n i.down
            source_eq := fun n i => RelCWComplex.source_eq n i.down
            continuousOn := fun n i => e.continuous.comp_continuousOn (RelCWComplex.continuousOn n i.down)
            continuousOn_symm := ?_
            pairwiseDisjoint' := ?_
            mapsTo' := ?_
            closed' := ?_
            union' := ?_ }⟩
  · intro n i
    exact (RelCWComplex.continuousOn_symm n i.down).comp e.symm.continuous.continuousOn
      (fun _ hz => hz)
  · intro a _ b _ hab
    simp only [hf]
    apply disjoint_image_of_injective e.injective
    refine RelCWComplex.pairwiseDisjoint' (C := C)
      (mem_univ ⟨a.1, a.2.down⟩) (mem_univ ⟨b.1, b.2.down⟩) ?_
    intro h
    exact hab (congrArg (fun p : Σ k, RelCWComplex.cell C k =>
      (⟨p.1, ULift.up p.2⟩ : Σ k, ULift (RelCWComplex.cell C k))) h)
  · intro n j
    obtain ⟨I, hI⟩ := CWComplex.mapsTo' n j.down
    let E (m : ℕ) : RelCWComplex.cell C m ↪ ULift (RelCWComplex.cell C m) :=
      ⟨ULift.up, fun _ _ h => congrArg ULift.down h⟩
    refine ⟨fun m => (I m).map (E m), ?_⟩
    intro x hx
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hI hx)
    obtain ⟨hmn, hm⟩ := mem_iUnion.mp hm
    obtain ⟨k, hk⟩ := mem_iUnion.mp hm
    obtain ⟨hkI, hk⟩ := mem_iUnion.mp hk
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmn, mem_iUnion.mpr ⟨ULift.up k,
      mem_iUnion.mpr ⟨Finset.mem_map.mpr ⟨k, hkI, rfl⟩,
        by rw [hf]; exact mem_image_of_mem _ hk⟩⟩⟩⟩
  · intro A _ hA
    have h := (CWComplex.closed C (e ⁻¹' A) (subset_univ _)).mpr (fun n i => by
      apply e.isClosed_image.mp
      change IsClosed (e '' (e ⁻¹' A ∩ (RelCWComplex.map n i '' Metric.closedBall 0 1)))
      rw [image_inter e.injective, image_preimage_eq A e.surjective, ← hf]
      exact hA n (ULift.up i))
    simpa only [image_preimage_eq A e.surjective] using e.isClosed_image.mpr h
  · have hd n : Function.Surjective (ULift.down : ULift (RelCWComplex.cell C n) → _) :=
      fun i => ⟨ULift.up i, rfl⟩
    simp only [hf, ← image_iUnion]
    have hu : (⋃ n, ⋃ j : ULift (RelCWComplex.cell C n), RelCWComplex.closedCell n j.down) =
        ⋃ n, ⋃ j : RelCWComplex.cell C n, RelCWComplex.closedCell n j := by
      exact iUnion_congr (fun n => (hd n).iUnion_comp (RelCWComplex.closedCell n))
    change e '' (⋃ n, ⋃ j : ULift (RelCWComplex.cell C n), RelCWComplex.closedCell n j.down) = univ
    rw [hu, CWComplex.union, image_univ_of_surjective e.surjective]

theorem main : H1 → H2 → type_of% @OMA.S_mo_510865.main := by
  classical
  intro h1 h2 n X _ _ _ _
  by_cases hd : ∃ (m : ℕ) (e : X ≃ₜ ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)),
    ∀ x : X, x ∈ manifoldBoundary X n ↔ ‖(e x).val‖ = 1
  · obtain ⟨m, e, he⟩ := hd
    let D : Set (↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)) := {x | ‖x.val‖ = 1}
    obtain ⟨c⟩ := conjugation (B := manifoldBoundary X n) (D := D) e he
    have := h1 m
    obtain ⟨k⟩ := ContractibleSpace.hequiv_unit
      (BoundaryFixingHomeomorphs (↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1))
        {x | ‖x.val‖ = 1})
    refine ⟨ULift Unit, inferInstance, inferInstance,
      ⟨Topology.CWComplex.ofDiscreteTopology⟩, ?_⟩
    exact ⟨(c.toHomotopyEquiv.trans k).trans Homeomorph.ulift.symm.toHomotopyEquiv⟩
  · have := chartedSmall (H := LocalModel n) (X := X)
    let Z : Type := Shrink X
    letI : TopologicalSpace Z := TopologicalSpace.induced (equivShrink X).symm inferInstance
    let e : X ≃ₜ Z := ((equivShrink X).symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm
    obtain ⟨charts, he⟩ := transferCharts n e
    letI : ChartedSpace (LocalModel n) Z := charts
    have := e.t2Space
    have := e.compactSpace
    have hzd : ¬ ∃ (m : ℕ) (d : Z ≃ₜ ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)),
        ∀ z : Z, z ∈ manifoldBoundary Z n ↔ ‖(d z).val‖ = 1 := by
      rintro ⟨m, d, h⟩
      exact hd ⟨m, e.trans d, fun x => (he x).trans (h (e x))⟩
    obtain ⟨Y, t, hT, ⟨hCW⟩, ⟨hEq⟩⟩ := h2 n Z hzd
    letI := t
    letI : CWComplex (univ : Set Y) := hCW
    obtain ⟨c⟩ := conjugation e he
    refine ⟨ULift Y, inferInstance, inferInstance, transferCW Homeomorph.ulift.symm, ?_⟩
    exact ⟨(c.toHomotopyEquiv.trans hEq).trans Homeomorph.ulift.symm.toHomotopyEquiv⟩

end OMA.R_mo_510865_R1

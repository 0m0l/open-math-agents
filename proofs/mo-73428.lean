import OMAStatements.S_mo_73428

-- Problem: When is a compact topological 4-manifold a CW complex?
-- Credit: @UlteriorAI

/-! The published statement allows a non-Hausdorff ambient space for the CW
structure. Its conclusion then holds for every topological space. Ranicki's
question about an intrinsic CW structure on a 4-manifold remains open.
It can be expressed by asking for `Nonempty (Topology.CWComplex (Set.univ : Set M))`.
https://mathoverflow.net/questions/73428 -/

open Set Metric Topology

namespace OMA.Mo73428

private theorem zeroCellImage {X : Type} (x : X) :
    (PartialEquiv.single (![] : Fin 0 → ℝ) x) '' closedBall 0 1 = {x} := by
  change (fun _ : Fin 0 → ℝ ↦ x) '' closedBall 0 1 = {x}
  exact (nonempty_closedBall.mpr zero_le_one).image_const x

-- The zero-cell data follow Mathlib's CWComplex.OfDiscreteClosed, by Floris
-- van Doorn and Hannah Scholz (2024, Apache 2.0). The closedness proof uses
-- the ambient topology permitted by the statement.
private noncomputable abbrev pointCells {X : Type} [TopologicalSpace X] (C : Set X)
    (h : ∀ x ∈ C, ¬ IsClosed ({x} : Set X)) : CWComplex C where
  cell n := match n with
    | 0 => C
    | _ + 1 => PEmpty
  map n i := match n with
    | 0 => PartialEquiv.single ![] i
    | _ + 1 => i.elim
  source_eq n i := match n with
    | 0 => by simp [ball, Matrix.empty_eq, eq_univ_iff_forall]
    | _ + 1 => i.elim
  continuousOn n i := match n with
    | 0 => continuousOn_const
    | _ + 1 => i.elim
  continuousOn_symm n i := match n with
    | 0 => continuousOn_const
    | _ + 1 => i.elim
  pairwiseDisjoint' := by
    simp_rw [PairwiseDisjoint, Set.Pairwise, Function.onFun]
    rintro ⟨_|n, j⟩ _ ⟨_|m, i⟩ _ ne
    · simp_all [Subtype.coe_injective.ne]
    · exact i.elim
    · exact j.elim
    · exact i.elim
  mapsTo' n i := match n with
    | 0 => by simp [Matrix.zero_empty, sphere_eq_empty_of_subsingleton]
    | _ + 1 => i.elim
  closed' A hAC hA := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact isClosed_empty
    · have hc := hA 0 ⟨x, hAC hx⟩
      change IsClosed (A ∩ (PartialEquiv.single (![] : Fin 0 → ℝ) x) '' closedBall 0 1) at hc
      rw [zeroCellImage, inter_singleton_of_mem hx] at hc
      exact (h x (hAC hx) hc).elim
  union' := by
    apply subset_antisymm
    · refine iUnion₂_subset_iff.mpr ?_
      intro n i
      cases n with
      | zero => exact (zeroCellImage (i : X)).le.trans (singleton_subset_iff.mpr i.property)
      | succ n => exact i.elim
    · intro x hx
      simp only [mem_iUnion]
      refine ⟨0, ⟨x, hx⟩, ?_⟩
      exact (zeroCellImage x).symm ▸ mem_singleton x

private theorem ambientPresentation (M : Type) [TopologicalSpace M] :
    ∃ (X : Type) (_ : TopologicalSpace X) (C : Set X) (_ : CWComplex C),
      Nonempty (M ≃ₜ C) := by
  let : TopologicalSpace (M × Bool) := TopologicalSpace.induced Prod.fst ‹TopologicalSpace M›
  let includePoint : M → M × Bool := fun x ↦ (x, false)
  have proj : IsInducing (@Prod.fst M Bool) := IsInducing.induced _
  have emb : IsEmbedding includePoint :=
    ⟨proj.of_comp_iff.mp (show IsInducing (id : M → M) from .id),
      fun _ _ h ↦ congrArg Prod.fst h⟩
  refine ⟨M × Bool, inferInstance, range includePoint, pointCells _ ?_, ⟨emb.toHomeomorph⟩⟩
  rintro _ ⟨x, rfl⟩ hclosed
  obtain ⟨F, _, hF⟩ := proj.isClosed_iff.mp hclosed
  have hfirst : (x, false) ∈ (@Prod.fst M Bool) ⁻¹' F := by
    rw [hF]
    exact mem_singleton _
  have htwin : (x, true) ∈ (@Prod.fst M Bool) ⁻¹' F := hfirst
  rw [hF] at htwin
  simp [includePoint] at htwin

end OMA.Mo73428

theorem OMA.solution : type_of% @OMA.S_mo_73428.main := by
  intro M _ _ _ _
  exact OMA.Mo73428.ambientPresentation M

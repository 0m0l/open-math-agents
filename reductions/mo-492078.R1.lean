import OMAStatements.S_mo_492078
import Mathlib

/-!
Credit: @bigdegenenergy

A locally compact Hausdorff space has a countable neighborhood basis at each
point that is a Gδ singleton. For a separable abelian topological group it
suffices to apply this at the identity: the resulting countable uniform
basis gives second countability.

In the absence of a compatible abelian group structure, it remains to prove
separability only for closed nowhere dense subspaces. The closure of an
arbitrary subspace is the union of its separable open interior and its closed
nowhere dense frontier. In a first countable space, a countable dense set of
the closure can be replaced by countably many sequences from the subspace.

Both hypotheses are stated in `Type 0`. This suffices at every universe:
choosing a convergent sequence in a countable dense set for each point gives
an injection into `ℕ → ℕ`, since limits in a Hausdorff space are unique.
The case split is applied to a homeomorphic copy in `Type 0`.
-/

namespace OMA.R_mo_492078_R1

open Set Filter TopologicalSpace
open scoped Topology Uniformity

/-- The group special case, in the stronger form of second countability. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SeparableSpace X] [CommGroup X] [IsTopologicalGroup X],
    IsGδ ({(1 : X)} : Set X) → SecondCountableTopology X

/-- Only closed nowhere dense subspaces of the remaining spaces are at issue. -/
def H2 : Prop :=
  ∀ (X : Type) [t : TopologicalSpace X] [T6Space X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] [SeparableSpace X],
    (¬ ∃ g : CommGroup X, @IsTopologicalGroup X t g.toGroup) →
    ∀ s : Set X, IsClosed s → interior s = ∅ → SeparableSpace s

lemma countablyGenerated_nhds_of_singleton {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] (x : X) (hx : IsGδ ({x} : Set X)) :
    (𝓝 x).IsCountablyGenerated := by
  classical
  obtain ⟨U, hUopen, hU⟩ := isGδ_iff_eq_iInter_nat.mp hx
  have hUx : ∀ n, U n ∈ 𝓝 x := by
    intro n
    apply (hUopen n).mem_nhds
    have hx' : x ∈ ⋂ i, U i := hU ▸ mem_singleton x
    exact mem_iInter.mp hx' n
  have hshrink (n : ℕ) : ∃ K : Set X, (K ∈ 𝓝 x ∧ IsCompact K) ∧ K ⊆ U n :=
    (compact_basis_nhds x).mem_iff.mp (hUx n)
  choose K hK hKU using hshrink
  let V (F : Finset ℕ) : Set X := K 0 ∩ ⋂ n ∈ F, K n
  have hVnhds (F : Finset ℕ) : V F ∈ 𝓝 x :=
    inter_mem (hK 0).1 ((Filter.biInter_finset_mem F).2 fun n _ => (hK n).1)
  have hVcompact (F : Finset ℕ) : IsCompact (V F) := by
    apply (hK 0).2.of_isClosed_subset
    · exact (hK 0).2.isClosed.inter (isClosed_iInter fun n =>
        isClosed_iInter fun _ => (hK n).2.isClosed)
    · exact inter_subset_left
  have hVsubset {F G : Finset ℕ} (hFG : F ⊆ G) : V G ⊆ V F := by
    intro y hy
    exact ⟨hy.1, mem_iInter.2 fun n => mem_iInter.2 fun hn =>
      mem_iInter.1 (mem_iInter.1 hy.2 n) (hFG hn)⟩
  have hVdirected : Directed (· ⊇ ·) V := by
    intro F G
    exact ⟨F ∪ G, hVsubset Finset.subset_union_left, hVsubset Finset.subset_union_right⟩
  have hVinter : (⋂ F, V F) ⊆ {x} := by
    intro y hy
    rw [hU]
    refine mem_iInter.2 fun n => hKU n ?_
    have hn := (mem_iInter.mp hy ({n} : Finset ℕ)).2
    exact mem_iInter.1 (mem_iInter.1 hn n) (Finset.mem_singleton_self n)
  have hb : (𝓝 x).HasBasis (fun _ : Finset ℕ => True) V := by
    refine ⟨fun W => ⟨?_, ?_⟩⟩
    · intro hW
      obtain ⟨F, hF⟩ := exists_subset_nhds_of_isCompact hVdirected hVcompact
        (U := W) (fun y hy => by
          have hyx : y = x := mem_singleton_iff.mp (hVinter hy)
          simpa only [hyx] using hW)
      exact ⟨F, trivial, hF⟩
    · rintro ⟨F, _, hFW⟩
      exact mem_of_superset (hVnhds F) hFW
  exact hb.isCountablyGenerated

lemma group_case : H1 := by
  intro X _ _ _ _ _ _ hGδ
  letI : (𝓝 (1 : X)).IsCountablyGenerated := countablyGenerated_nhds_of_singleton 1 hGδ
  letI : UniformSpace X := IsTopologicalGroup.rightUniformSpace X
  letI : IsUniformGroup X := isUniformGroup_of_commGroup
  letI : (𝓤 X).IsCountablyGenerated := IsUniformGroup.uniformity_countably_generated
  exact UniformSpace.secondCountable_of_separable X

private lemma separable_subtype_iff {X : Type*} [TopologicalSpace X] (s : Set X) :
    SeparableSpace s ↔ ∃ d : Set X, d ⊆ s ∧ d.Countable ∧ s ⊆ closure d := by
  constructor
  · intro hs
    letI : SeparableSpace s := hs
    obtain ⟨d, hc, hd⟩ := exists_countable_dense s
    refine ⟨Subtype.val '' d, ?_, hc.image _, ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      exact x.property
    · intro x hx
      have h := hd (⟨x, hx⟩ : s)
      rwa [closure_subtype] at h
  · rintro ⟨d, hds, hc, hd⟩
    refine ⟨⟨Subtype.val ⁻¹' d, hc.preimage Subtype.val_injective, fun x => ?_⟩⟩
    rw [closure_subtype, image_preimage_eq_of_subset]
    · exact hd x.property
    · simpa using hds

private lemma separable_of_separable_closure {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (s : Set X) (hs : SeparableSpace (closure s)) :
    SeparableSpace s := by
  classical
  obtain ⟨d, hd, hdc, hds⟩ := (separable_subtype_iff (closure s)).mp hs
  have hseq (x : d) : ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 x.val) :=
    mem_closure_iff_seq_limit.mp (hd x.property)
  choose u hu hlim using hseq
  let e : Set X := ⋃ x : d, range (u x)
  letI : Countable d := hdc.to_subtype
  have hec : e.Countable := countable_iUnion fun x => countable_range (u x)
  have hes : e ⊆ s := by
    intro y hy
    rcases mem_iUnion.mp hy with ⟨x, n, rfl⟩
    exact hu x n
  have hde : d ⊆ closure e := by
    intro x hx
    let y : d := ⟨x, hx⟩
    exact mem_closure_iff_seq_limit.mpr ⟨u y,
      fun n => mem_iUnion.mpr ⟨y, mem_range_self n⟩, hlim y⟩
  exact (separable_subtype_iff s).mpr ⟨e, hes, hec,
    subset_closure.trans (hds.trans (closure_minimal hde isClosed_closure))⟩

private lemma separable_closure_of_frontier {X : Type*} [TopologicalSpace X]
    [SeparableSpace X] (s : Set X) (hf : SeparableSpace (frontier (closure s))) :
    SeparableSpace (closure s) := by
  have hi : SeparableSpace (interior (closure s)) :=
    isOpen_interior.isOpenEmbedding_subtypeVal.separableSpace
  obtain ⟨d, hdi, hdc, hd⟩ := (separable_subtype_iff _).mp hi
  obtain ⟨e, hef, hec, he⟩ := (separable_subtype_iff _).mp hf
  have hcover : closure s = interior (closure s) ∪ frontier (closure s) := by
    rw [← closure_eq_interior_union_frontier, closure_closure]
  apply (separable_subtype_iff (closure s)).mpr
  refine ⟨d ∪ e, ?_, hdc.union hec, ?_⟩
  · rw [hcover]
    exact union_subset_union hdi hef
  · rw [hcover]
    exact union_subset (hd.trans (closure_mono subset_union_left))
      (he.trans (closure_mono subset_union_right))

private lemma small_space_case (h1 : H1) (h2 : H2) (X : Type) [t : TopologicalSpace X]
    [T6Space X] [LocallyCompactSpace X] [LocallyConnectedSpace X] [SeparableSpace X]
    (s : Set X) : SeparableSpace s := by
  classical
  by_cases hg : ∃ g : CommGroup X, @IsTopologicalGroup X t g.toGroup
  · obtain ⟨g, hg⟩ := hg
    letI : CommGroup X := g
    letI : IsTopologicalGroup X := hg
    letI : SecondCountableTopology X := h1 X isClosed_singleton.isGδ
    infer_instance
  · letI : FirstCountableTopology X :=
      ⟨fun x => countablyGenerated_nhds_of_singleton x isClosed_singleton.isGδ⟩
    have hf : SeparableSpace (frontier (closure s)) :=
      h2 X hg _ isClosed_frontier (interior_frontier isClosed_closure)
    exact separable_of_separable_closure s (separable_closure_of_frontier s hf)

private lemma small_of_separable_firstCountable (X : Type*) [TopologicalSpace X]
    [T2Space X] [FirstCountableTopology X] [SeparableSpace X] : Small.{0} X := by
  classical
  obtain ⟨d, hdc, hd⟩ := exists_countable_dense X
  obtain ⟨c, hc⟩ := (countable_iff_exists_injective d).mp hdc.to_subtype
  have hseq (x : X) : ∃ u : ℕ → X, (∀ n, u n ∈ d) ∧ Tendsto u atTop (𝓝 x) :=
    mem_closure_iff_seq_limit.mp (hd x)
  choose u hu hlim using hseq
  let code (x : X) (n : ℕ) : ℕ := c ⟨u x n, hu x n⟩
  apply small_of_injective (f := code)
  intro x y h
  have huv : u x = u y := by
    funext n
    exact congrArg Subtype.val (hc (congrFun h n))
  exact tendsto_nhds_unique (hlim x) (huv.symm ▸ hlim y)

theorem main : H1 → H2 → type_of% @OMA.S_mo_492078.main := by
  intro h1 h2 X t _ _ _ _ s
  have : FirstCountableTopology X :=
    ⟨fun x => countablyGenerated_nhds_of_singleton x isClosed_singleton.isGδ⟩
  have : Small.{0} X := small_of_separable_firstCountable X
  let Y := Shrink.{0} X
  let e : X ≃ Y := equivShrink X
  letI : TopologicalSpace Y := TopologicalSpace.induced e.symm t
  let f : X ≃ₜ Y := (e.symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm
  have : T6Space Y := f.symm.isEmbedding.t6Space
  have : LocallyCompactSpace Y := f.locallyCompactSpace_iff.mp inferInstance
  have : LocallyConnectedSpace Y := f.symm.locallyConnectedSpace
  have : SeparableSpace Y := f.surjective.denseRange.separableSpace f.continuous
  have : SeparableSpace (f '' s) := small_space_case h1 h2 Y (f '' s)
  exact (f.image s).symm.surjective.denseRange.separableSpace (f.image s).symm.continuous

end OMA.R_mo_492078_R1

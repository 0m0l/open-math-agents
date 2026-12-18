import OMAReductions.R_Homogeneous_countablyMonolithicSpace_card_lt_R1

/-! Closure of countable sets, sequential limits, and compact homogeneous spaces.
Credit: @ordinarybob. -/

open Set Filter Topology TopologicalSpace Cardinal
open scoped Cardinal Topology
namespace OMA.MonolithicHulls
variable {X : Type} [TopologicalSpace X]

theorem countable_closure {A : Set X} [Homogeneous.CountablyMonolithicSpace X]
    (hA : A.Countable) : closure A = seqClosure A := by
  apply Set.Subset.antisymm _ seqClosure_subset_closure
  intro x hx
  letI : MetrizableSpace (closure A) :=
    Homogeneous.CountablyMonolithicSpace.metrizable_of_closure_of_countable hA
  let D : Set (closure A) := Subtype.val ⁻¹' A
  have hd : Dense D := by
    rw [Subtype.dense_iff, Subtype.image_preimage_coe, inter_eq_right.mpr subset_closure]
  have hmem : (⟨x,hx⟩ : closure A) ∈ seqClosure D := by
    rw [seqClosure_eq_closure]; exact hd _
  obtain ⟨u,hu,lim⟩ := hmem
  exact ⟨Subtype.val ∘ u,hu,continuous_subtype_val.continuousAt.tendsto.comp lim⟩

theorem hull_iff [Homogeneous.CountablyMonolithicSpace X] {D : Set X} {x : X} :
    x ∈ seqClosure D ↔ ∃ A : Set X, A.Countable ∧ A ⊆ D ∧ x ∈ closure A := by
  constructor
  · rintro ⟨u,hu,lim⟩
    exact ⟨range u,countable_range u,range_subset_iff.mpr hu,
      seqClosure_subset_closure ⟨u,fun i => mem_range_self i,lim⟩⟩
  · rintro ⟨A,count,sub,hx⟩
    rw [countable_closure count] at hx
    obtain ⟨u,hu,lim⟩ := hx
    exact ⟨u,fun i => sub (hu i),lim⟩

theorem hull_seqClosed [Homogeneous.CountablyMonolithicSpace X] (D : Set X) :
    IsSeqClosed (seqClosure D) := by
  intro u x hu lim
  choose A counts subs incl using fun i => hull_iff.mp (hu i)
  let B := ⋃ i, A i
  have countB : B.Countable := countable_iUnion counts
  have memB (i : ℕ) : u i ∈ closure B :=
    closure_mono (subset_iUnion A i) (incl i)
  exact hull_iff.mpr ⟨B,countB,iUnion_subset subs,
    isClosed_closure.mem_of_tendsto lim (Eventually.of_forall memB)⟩

theorem hull_idempotent [Homogeneous.CountablyMonolithicSpace X] (D : Set X) :
    seqClosure (seqClosure D) = seqClosure D := (hull_seqClosed D).seqClosure_eq

theorem hull_bound [T2Space X] (D : Set X) (size : #D ≤ 𝔠) :
    #(seqClosure D) ≤ 𝔠 := by
  classical
  choose u hu lim using fun x : seqClosure D => x.property
  let f (x : seqClosure D) (i : ℕ) : D := ⟨u x i,hu x i⟩
  have inj : Function.Injective f := by
    intro x y eq
    have eq' : u x = u y := funext fun i => congrArg Subtype.val (congrFun eq i)
    apply Subtype.ext
    exact tendsto_nhds_unique (lim x) (eq' ▸ lim y)
  calc
    #(seqClosure D) ≤ #(ℕ → D) := mk_le_of_injective inj
    _ = #D ^ ℵ₀ := by simp
    _ ≤ 𝔠 ^ ℵ₀ := power_le_power_right size
    _ = 𝔠 := continuum_power_aleph0

theorem seqCompact [CompactSpace X] [Homogeneous.CountablyMonolithicSpace X] :
    SeqCompactSpace X := by
  constructor
  intro u _
  let A := range u
  letI : MetrizableSpace (closure A) :=
    Homogeneous.CountablyMonolithicSpace.metrizable_of_closure_of_countable (countable_range u)
  letI : CompactSpace (closure A) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let v (i : ℕ) : closure A := ⟨u i,subset_closure (mem_range_self i)⟩
  obtain ⟨x,φ,mono,lim⟩ := CompactSpace.tendsto_subseq v
  exact ⟨x.val,mem_univ _,φ,mono,continuous_subtype_val.continuousAt.tendsto.comp lim⟩

theorem finite_translates [CompactSpace X] [Homogeneous.HomogeneousSpace X]
    {U : Set X} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ T : Finset (X ≃ₜ X), (univ : Set X) ⊆ ⋃ e ∈ T, e '' U := by
  obtain ⟨x,hx⟩ := hu
  apply isCompact_univ.elim_finite_subcover (fun e : X ≃ₜ X => e '' U)
    (fun e => e.isOpenMap U ho)
  intro y _
  obtain ⟨e,he⟩ := Homogeneous.HomogeneousSpace.exists_equiv x y
  exact mem_iUnion.mpr ⟨e,x,hx,he⟩

theorem local_bound [CompactSpace X] [Homogeneous.HomogeneousSpace X] {U : Set X}
    (ho : IsOpen U) (hu : U.Nonempty) (size : #U ≤ 𝔠) : #X ≤ 𝔠 := by
  classical
  obtain ⟨T,cov⟩ := finite_translates ho hu
  let F (z : (↑T : Type) × U) : X := z.1.val z.2.val
  have surj : Function.Surjective F := by
    intro x
    obtain ⟨e,he,y,hy,eq⟩ := mem_iUnion₂.mp (cov (mem_univ x))
    exact ⟨(⟨e,he⟩,⟨y,hy⟩),eq⟩
  calc
    #X ≤ #((↑T : Type) × U) := mk_le_of_surjective surj
    _ = #(↑T : Type) * #U := by simp [mk_prod]
    _ ≤ 𝔠 * 𝔠 := mul_le_mul' (mk_le_aleph0.trans aleph0_le_continuum) size
    _ = 𝔠 := continuum_mul_self

theorem locally_approximated [CompactSpace X] [T2Space X] [Homogeneous.HomogeneousSpace X]
    {D : Set X} (size : #D ≤ 𝔠) (hi : (interior (seqClosure D)).Nonempty) : #X ≤ 𝔠 :=
  local_bound isOpen_interior hi ((mk_subtype_le_of_subset interior_subset).trans (hull_bound D size))

theorem sequential_implies_frechet [Homogeneous.CountablyMonolithicSpace X] [SequentialSpace X] :
    FrechetUrysohnSpace X :=
  ⟨fun A => closure_minimal subset_seqClosure (hull_seqClosed A).isClosed⟩

theorem sequential_dense_bound [T2Space X] [Homogeneous.CountablyMonolithicSpace X]
    [SequentialSpace X] {D : Set X} (size : #D ≤ 𝔠) (dense : Dense D) : #X ≤ 𝔠 := by
  letI : FrechetUrysohnSpace X := sequential_implies_frechet
  have h := hull_bound D size
  simpa only [seqClosure_eq_closure, dense.closure_eq, mk_univ] using h

theorem hull_compact_sequences [CompactSpace X] [Homogeneous.CountablyMonolithicSpace X]
    (D : Set X) : IsSeqCompact (seqClosure D) := by
  letI : SeqCompactSpace X := seqCompact
  intro u hu
  obtain ⟨x,φ,hm,lim⟩ := SeqCompactSpace.tendsto_subseq u
  exact ⟨x,hull_seqClosed D (fun i => hu (φ i)) lim,φ,hm,lim⟩

theorem converges_at_each [CompactSpace X] [Homogeneous.CountablyMonolithicSpace X]
    [Homogeneous.HomogeneousSpace X] [Infinite X] (x : X) :
    ∃ u : ℕ → X, Function.Injective u ∧ Tendsto u atTop (𝓝 x) := by
  letI : SeqCompactSpace X := seqCompact
  let v := Infinite.natEmbedding X
  obtain ⟨y,φ,mono,lim⟩ := SeqCompactSpace.tendsto_subseq (fun i => v i)
  obtain ⟨e,he⟩ := Homogeneous.HomogeneousSpace.exists_equiv y x
  refine ⟨e ∘ (fun i => v i) ∘ φ, e.injective.comp (v.injective.comp mono.injective), ?_⟩
  rw [← he]
  exact e.continuous.continuousAt.tendsto.comp lim

theorem no_countable_interior [CompactSpace X] [Homogeneous.HomogeneousSpace X]
    (ns : ¬ SeparableSpace X) {A : Set X} (count : A.Countable) :
    interior (closure A) = ∅ := by
  classical
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hi
  obtain ⟨T,cov⟩ := finite_translates isOpen_interior hi
  let B : Set X := ⋃ e : (↑T : Type), e.val '' A
  have cnt : B.Countable := countable_iUnion (fun e => count.image e.val)
  apply ns
  refine ⟨B,cnt,fun x => ?_⟩
  obtain ⟨e,he,y,hy,rfl⟩ := mem_iUnion₂.mp (cov (mem_univ x))
  have part : e '' A ⊆ B := subset_iUnion (fun z : (↑T : Type) => z.val '' A) ⟨e,he⟩
  apply closure_mono part
  rw [← e.image_closure]
  exact mem_image_of_mem _ (interior_subset hy)

end OMA.MonolithicHulls

open Set Filter Topology TopologicalSpace Cardinal
open scoped Cardinal Topology

namespace OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1_H2_R1

/-- Find a dense subset of cardinality at most the continuum. -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
    ¬ SeparableSpace X → ∃ D : Set X, #D ≤ 𝔠 ∧ Dense D

/-- For nonsequential spaces of density at most the continuum, find one open patch
covered by closures of countable subsets of one continuum-sized set. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
    ¬ SeparableSpace X → ¬ SequentialSpace X →
    (∃ D : Set X, #D ≤ 𝔠 ∧ Dense D) →
    ∃ E : Set X, #E ≤ 𝔠 ∧
      (interior {x : X | ∃ A : Set X, A.Countable ∧ A ⊆ E ∧ x ∈ closure A}).Nonempty

theorem main : H1 → H2 → OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1.H2 := by
  intro hD hloc X t haus compact hom mono ns
  letI : T2Space X := haus
  letI : CompactSpace X := compact
  letI : Homogeneous.HomogeneousSpace X := hom
  letI : Homogeneous.CountablyMonolithicSpace X := mono
  have small := hD X t haus compact hom mono ns
  by_cases sequential : SequentialSpace X
  · letI : SequentialSpace X := sequential
    obtain ⟨D,size,dense⟩ := small
    exact OMA.MonolithicHulls.sequential_dense_bound size dense
  · obtain ⟨E,size,hi⟩ := hloc X t haus compact hom mono ns sequential small
    have eq : {x : X | ∃ A : Set X, A.Countable ∧ A ⊆ E ∧ x ∈ closure A} = seqClosure E :=
      Set.ext fun _ => OMA.MonolithicHulls.hull_iff.symm
    rw [eq] at hi
    exact OMA.MonolithicHulls.locally_approximated size hi

end OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1_H2_R1

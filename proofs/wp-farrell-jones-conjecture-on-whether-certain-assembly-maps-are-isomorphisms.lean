import OMAStatements.S_wp_farrell_jones_conjecture_on_whether_certain_assembly_maps_are_isomorphisms
import Mathlib

namespace OMA.wp_farrell_jones_proof
open OMA.S_wp_farrell_jones_conjecture_on_whether_certain_assembly_maps_are_isomorphisms

open Set Topology

universe v w

abbrev Pt : Type v := ULift.{v} Bool

/-- indiscrete topology -/
def topI : TopologicalSpace Pt.{v} := ⊤

def act : MulAction PUnit.{v+1} Pt.{v} :=
  { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }

theorem closed_iff (A : Set Pt.{v}) : IsClosed[topI] A ↔ A = ∅ ∨ A = univ := by
  constructor
  · intro h
    have h2 : IsOpen[topI] Aᶜ := h.isOpen_compl
    rcases (TopologicalSpace.isOpen_top_iff Aᶜ).1 h2 with h3 | h3
    · right; simpa using h3
    · left; simpa using h3
  · rintro (rfl | rfl)
    · exact @isClosed_empty _ topI
    · exact @isClosed_univ _ topI

def cw : @CWComplex Pt.{v} topI (univ : Set Pt.{v}) :=
  letI := topI
  { cell := fun n => match n with
      | 0 => (univ : Set Pt.{v})
      | (_ + 1) => PEmpty
    map := fun n i => match n with
      | 0 => PartialEquiv.single ![] i
      | (_ + 1) => i.elim
    source_eq := fun n i => match n with
      | 0 => by simp [Metric.ball, Matrix.empty_eq, eq_univ_iff_forall]
      | (_ + 1) => i.elim
    continuousOn := fun n i => match n with
      | 0 => continuousOn_const
      | (_ + 1) => i.elim
    continuousOn_symm := fun n i => match n with
      | 0 => continuousOn_const
      | (_ + 1) => i.elim
    pairwiseDisjoint' := by
      simp_rw [PairwiseDisjoint, Set.Pairwise, Function.onFun]
      rintro ⟨_|n, j⟩ _ ⟨_|m, i⟩ _ ne
      · simp_all [Subtype.coe_injective.ne]
      · exact i.elim
      · tauto
      · exact i.elim
    mapsTo' := fun n i => match n with
      | 0 => by simp [Matrix.zero_empty, Metric.sphere_eq_empty_of_subsingleton]
      | (_ + 1) => i.elim
    closed' := by
      intro A _ hA
      rw [closed_iff]
      by_cases hne : A = ∅
      · exact Or.inl hne
      · right
        obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 hne
        have h1 := hA 0 ⟨a, mem_univ _⟩
        rw [closed_iff] at h1
        rcases h1 with h1 | h1
        · exfalso
          exact Set.eq_empty_iff_forall_notMem.1 h1 a ⟨ha, ![], by simp, rfl⟩
        · apply eq_univ_of_forall
          intro x
          have hx : x ∈ (univ : Set Pt) := mem_univ x
          rw [← h1] at hx
          obtain ⟨-, y, -, hy⟩ := hx
          rw [← hy]
          exact ha
    union' := by
      apply subset_antisymm (subset_univ _)
      intro x _
      exact mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨⟨x, mem_univ _⟩, ![], by simp, rfl⟩⟩ }

theorem contr (P : Pt.{v} → Prop) (y : Pt.{v}) (hy : P y) :
    @ContractibleSpace {x // P x} (@instTopologicalSpaceSubtype _ _ topI) := by
  letI := topI
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨y, hy⟩, ⟨?_⟩⟩
  classical
  exact
    { toFun := fun p => if (p.1 : ℝ) = 1 then ⟨y, hy⟩ else p.2
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_top
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp }

noncomputable def theory (G : Type v) [Group G] : EquivariantHomologyTheory.{v} G where
  groups X _ _ _ := X →₀ ℤ
  addGroup X _ _ _ := inferInstance
  map X Y _ _ _ _ f _ _ := Finsupp.mapDomain f
  map_id X _ _ _ := by funext x; exact Finsupp.mapDomain_id
  map_comp X Y Z _ _ _ _ _ _ f g _ _ _ := by funext x; exact Finsupp.mapDomain_comp

noncomputable def ctx (R : Type w) [Semiring R] : KTheoryContext.{v} PUnit.{v+1} R where
  H := theory PUnit.{v+1}
  K := fun _ => ℤ
  addGroupK := fun _ => inferInstance
  pointIdent := fun _ => ⟨(Finsupp.equivFunOnFinite).trans (Equiv.funUnique PUnit.{v+1} ℤ)⟩

theorem model : @IsModelForVirtuallyCyclic PUnit.{v+1} _ Pt.{v} topI act := by
  letI := topI
  letI := act
  refine ⟨⟨@CWComplex.instRelCWComplex Pt topI univ cw, fun g => continuous_id,
    fun g n i => ⟨i, Set.image_id' _⟩⟩, fun x => ⟨⊤, inferInstance, inferInstance⟩,
    fun H _ => contr _ ⟨true⟩ (fun h _ => rfl)⟩

end OMA.wp_farrell_jones_proof

open OMA.wp_farrell_jones_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_farrell_jones_conjecture_on_whether_certain_assembly_maps_are_isomorphisms.main) := by
  intro h
  have hb := @h PUnit _ PUnit _ (ctx PUnit) Pt topI act model 0
  have key := hb.1 (a₁ := Finsupp.single (⟨true⟩ : Pt) (1 : ℤ)) (a₂ := Finsupp.single (⟨false⟩ : Pt) (1 : ℤ))
    (by
      show Finsupp.mapDomain _ _ = Finsupp.mapDomain _ _
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single])
  have := Finsupp.single_left_injective (one_ne_zero (α := ℤ)) key
  simp at this

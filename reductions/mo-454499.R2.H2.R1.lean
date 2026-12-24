import OMAReductions.R_mo_454499_R2

-- Reduction mo-454499.R2.H2.R1 of step mo-454499.R2.H2
-- Credit: @qixingyiguan

/-!
The Lindelöf argument of @bigdegenenergy in the parent reduction works
without local compactness. Regularity supplies closed neighbourhoods
inside metrizable charts, and closed subspaces are Lindelöf. Separability
also suffices, since it passes to open subspaces.
-/

namespace OMA.R_mo_454499_R2_H2_R1

open Set TopologicalSpace

/-- The locally separable case outside the two global countability conditions. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T4Space X] [FirstCountableTopology X]
    (U : ℕ → Set X), (∀ n, IsOpen (U n)) → (∀ n, MetrizableSpace (U n)) →
    (⋃ n, U n) = univ → ¬ LindelofSpace X → ¬ SeparableSpace X →
    (∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ SeparableSpace V) →
    MetrizableSpace X

/-- A point all of whose open neighbourhoods are nonseparable. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T4Space X] [FirstCountableTopology X]
    (U : ℕ → Set X), (∀ n, IsOpen (U n)) → (∀ n, MetrizableSpace (U n)) →
    (⋃ n, U n) = univ → ¬ LindelofSpace X → ¬ SeparableSpace X →
    (∃ x : X, ∀ V : Set X, IsOpen V → x ∈ V → ¬ SeparableSpace V) →
    MetrizableSpace X

/-- A regular Lindelöf space with metrizable neighbourhoods is second countable. -/
theorem lindelof_case (X : Type) [TopologicalSpace X] [RegularSpace X] [LindelofSpace X]
    (charts : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ MetrizableSpace V) :
    SecondCountableTopology X := by
  have small : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ SecondCountableTopology W := by
    intro x
    obtain ⟨V, ho, hx, hm⟩ := charts x
    obtain ⟨K, hK, hc, hsub⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hx)
    have : MetrizableSpace V := hm
    have : MetrizableSpace K := (Topology.IsEmbedding.inclusion hsub).metrizableSpace
    have : LindelofSpace K := isLindelof_iff_lindelofSpace.mp hc.isLindelof
    have : SecondCountableTopology K := inferInstance
    exact ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hK,
      (Topology.IsEmbedding.inclusion interior_subset).secondCountableTopology⟩
  choose W ho hx hw using small
  obtain ⟨s, hs, cov⟩ := LindelofSpace.elim_nhds_subcover W fun x =>
    (ho x).mem_nhds (hx x)
  have : Countable s := hs.to_subtype
  have : ∀ i : s, SecondCountableTopology (W i.val) := fun i => hw i.val
  apply secondCountableTopology_of_countable_cover (U := fun i : s => W i.val)
    (fun i => ho i.val)
  simpa only [Set.iUnion_subtype] using cov

/-- The separable case uses the given countable cover directly. -/
theorem separable_case (X : Type) [TopologicalSpace X] [SeparableSpace X]
    (U : ℕ → Set X) (ho : ∀ n, IsOpen (U n)) (hm : ∀ n, MetrizableSpace (U n))
    (cov : (⋃ n, U n) = univ) : SecondCountableTopology X := by
  have : ∀ n, SecondCountableTopology (U n) := by
    intro n
    have : SeparableSpace (U n) := (ho n).isOpenEmbedding_subtypeVal.separableSpace
    have : MetrizableSpace (U n) := hm n
    letI := metrizableSpaceMetric (U n)
    exact UniformSpace.secondCountable_of_separable (U n)
  exact secondCountableTopology_of_countable_cover ho cov

theorem main : H1 → H2 → OMA.R_mo_454499_R2.H2 := by
  intro localSep badPoint X _ _ _ U ho hm cov _
  by_cases hl : LindelofSpace X
  · have : SecondCountableTopology X := lindelof_case X (by
      intro x
      obtain ⟨n, hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, U n by rw [cov]; exact mem_univ x)
      exact ⟨U n, ho n, hn, hm n⟩)
    exact metrizableSpace_of_t3_secondCountable X
  by_cases hs : SeparableSpace X
  · have : SecondCountableTopology X := separable_case X U ho hm cov
    exact metrizableSpace_of_t3_secondCountable X
  by_cases h : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ SeparableSpace V
  · exact localSep X U ho hm cov hl hs h
  · push Not at h
    exact badPoint X U ho hm cov hl hs h

end OMA.R_mo_454499_R2_H2_R1

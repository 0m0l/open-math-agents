import OMAStatements.S_mo_116956

open OMA.S_mo_116956 CategoryTheory TopologicalSpace Set

namespace OMA.P_mo_116956

def restrictPartition {X : Type} [TopologicalSpace X] {U W : Opens X}
    {ι : Type} (f : PartitionOfUnity ι U) (j : C(W, U)) :
    PartitionOfUnity ι W where
  toFun i := (f i).comp j
  locallyFinite' := f.locallyFinite.preimage_continuous j.continuous
  nonneg' := fun i x => f.nonneg i (j x)
  sum_eq_one' x _ := f.sum_eq_one (mem_univ (j x))
  sum_le_one' x := f.sum_le_one (j x)

def numerableCoverage (X : Type) [TopologicalSpace X] : Coverage (Opens X) where
  coverings U := {R | IsNumerablePresieve R}
  pullback := by
    classical
    intro U W g R hR
    change IsNumerablePresieve R at hR
    obtain ⟨ι, f, hf⟩ := hR
    choose V e he hs using hf
    let j : C(W, U) := ContinuousMap.inclusion g.le
    let T : Presieve W := fun Z _ => ∃ i, Z = V i ⊓ W
    refine ⟨T, ?_, ?_⟩
    · change IsNumerablePresieve T
      refine ⟨ι, restrictPartition f j, fun i => ?_⟩
      refine ⟨V i ⊓ W, homOfLE inf_le_right, ⟨i, rfl⟩, ?_⟩
      intro x hx
      have hsub : tsupport ((f i) ∘ j) ⊆ j ⁻¹' tsupport (f i) :=
        tsupport_comp_subset_preimage (f i) j.continuous
      have hz : j x ∈ tsupport (f i) := hsub hx
      exact ⟨hs i hz, x.property⟩
    · intro Z k hk
      change ∃ i, Z = V i ⊓ W at hk
      obtain ⟨i, rfl⟩ := hk
      exact ⟨V i, homOfLE inf_le_left, e i, he i, Subsingleton.elim _ _⟩

theorem numerable_le (X : Type) [TopologicalSpace X] :
    (numerableCoverage X).toGrothendieck ≤ Opens.grothendieckTopology X := by
  apply ((Coverage.gi (Opens X)).gc _ _).mpr
  intro U R hR
  change IsNumerablePresieve R at hR
  obtain ⟨ι, f, hf⟩ := hR
  apply ((Opens.grothendieckTopology X).mem_toCoverage_iff).mpr
  apply (Opens.mem_grothendieckTopology X).mpr
  intro x hx
  let y : U := ⟨x, hx⟩
  obtain ⟨i, hi⟩ := f.exists_pos (mem_univ y)
  obtain ⟨V, g, hg, hs⟩ := hf i
  exact ⟨V, g, Sieve.le_generate R V g hg, hs (subset_tsupport _ (ne_of_gt hi))⟩

theorem openCover_numerable {X : Type} [TopologicalSpace X] [T2Space X]
    {U : Opens X} [ParacompactSpace U] {S : Sieve U}
    (hS : S ∈ Opens.grothendieckTopology X U) : IsNumerablePresieve S.arrows := by
  classical
  let ι := {V : Opens X // ∃ g : V ⟶ U, S g}
  let A (i : ι) : Set U := Subtype.val ⁻¹' (i.val : Set X)
  have hopen (i : ι) : IsOpen (A i) := i.val.isOpen.preimage continuous_subtype_val
  have hcover : univ ⊆ ⋃ i, A i := by
    intro x _
    obtain ⟨V, g, hg, hx⟩ := (Opens.mem_grothendieckTopology X).mp hS x.val x.property
    exact mem_iUnion.mpr ⟨⟨V, g, hg⟩, hx⟩
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ A hopen hcover
  refine ⟨ι, f, fun i => ?_⟩
  obtain ⟨g, hg⟩ := i.property
  exact ⟨i.val, g, hg, hf i⟩

end OMA.P_mo_116956

open OMA.P_mo_116956

theorem OMA.solution : type_of% @OMA.S_mo_116956.main := by
  intro X _
  refine ⟨numerableCoverage X, fun _ _ => Iff.rfl, numerable_le X, ?_⟩
  intro hT2 hpara
  letI : T2Space X := hT2
  apply le_antisymm (numerable_le X)
  intro U S hS
  letI : ParacompactSpace U := hpara U
  apply Coverage.mem_toGrothendieck.mpr
  rw [← Sieve.generate_sieve S]
  exact Coverage.Saturate.of U S.arrows (openCover_numerable hS)

import OMAStatements.S_mo_450121
import Mathlib

/-!
All subsets admissible. If the condition holds, apply it to the directed family of finite subsets
of `X`, which covers `X`: some finite subset is everything. If `X` is finite and a directed
family covers it, choose for each point a member containing it; by directedness one member
contains all of them.
Open subsets. If the condition holds and `U` is an open cover, the finite unions of members of
`U` form a directed open cover, so one finite union is everything: this is a finite subcover.
Conversely a compact space is contained in one member of every directed open cover.
-/

open OMA.S_mo_450121 in
theorem OMA.solution : type_of% @OMA.S_mo_450121.main := by
  classical
  constructor
  · intro X
    have hT : IsTrans (Set X) (· ⊆ ·) := ⟨fun _ _ _ h1 h2 => Set.Subset.trans h1 h2⟩
    constructor
    · intro h
      obtain ⟨s, hs⟩ := h (Finset X) (fun s => (s : Set X)) (fun _ => trivial)
        (fun s t => ⟨s ∪ t, Finset.coe_subset.mpr Finset.subset_union_left,
          Finset.coe_subset.mpr Finset.subset_union_right⟩)
        (Set.eq_univ_of_forall fun x =>
          Set.mem_iUnion.mpr ⟨{x}, Finset.mem_coe.mpr (Finset.mem_singleton_self x)⟩)
      have hfin : (Set.univ : Set X).Finite := by
        rw [← hs]
        exact s.finite_toSet
      exact Set.finite_univ_iff.mp hfin
    · intro hX ι _ U _ hd hU
      have hx : ∀ x : X, ∃ i, x ∈ U i := by
        intro x
        have hxu : x ∈ ⋃ i, U i := by
          rw [hU]
          exact Set.mem_univ x
        exact Set.mem_iUnion.mp hxu
      choose g hg using hx
      obtain ⟨c, hc⟩ := hd.finite_le g
      exact ⟨c, Set.eq_univ_of_forall fun x => hc x (hg x)⟩
  · intro X t
    constructor
    · intro h
      refine isCompact_of_finite_subcover fun {ι} U hUo hsU => ?_
      have hdir : Directed (· ⊆ ·) (fun s : Finset ι => ⋃ i ∈ s, U i) := by
        intro s t
        refine ⟨s ∪ t, ?_, ?_⟩
        · intro x hx
          rw [Set.mem_iUnion₂] at hx ⊢
          obtain ⟨i, hi, hxi⟩ := hx
          exact ⟨i, Finset.mem_union_left _ hi, hxi⟩
        · intro x hx
          rw [Set.mem_iUnion₂] at hx ⊢
          obtain ⟨i, hi, hxi⟩ := hx
          exact ⟨i, Finset.mem_union_right _ hi, hxi⟩
      have hcov : (⋃ s : Finset ι, ⋃ i ∈ s, U i) = Set.univ := by
        refine Set.eq_univ_of_forall fun x => ?_
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsU (Set.mem_univ x))
        exact Set.mem_iUnion.mpr
          ⟨{i}, Set.mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self i, hi⟩⟩
      obtain ⟨s, hs⟩ := h (Finset ι) (fun s => ⋃ i ∈ s, U i)
        (fun s => isOpen_iUnion fun i => isOpen_iUnion fun _ => hUo i) hdir hcov
      exact ⟨s, Set.univ_subset_iff.mpr hs⟩
    · intro hK ι _ U hUo hd hU
      obtain ⟨i, hi⟩ := hK.elim_directed_cover U hUo (Set.univ_subset_iff.mpr hU) hd
      exact ⟨i, Set.univ_subset_iff.mp hi⟩

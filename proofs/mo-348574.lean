import OMAStatements.S_mo_348574
import Mathlib

open OMA.S_mo_348574 in
theorem OMA.open_cof {X : Type} (s : Set X)
    (hs : @IsOpen X (TopologicalSpace.generateFrom {U : Set X | @IsCompact X ⊥ Uᶜ}) s) :
    s = ∅ ∨ sᶜ.Finite := by
  induction hs with
  | basic u hu =>
    right
    letI : TopologicalSpace X := ⊥
    haveI : DiscreteTopology X := ⟨rfl⟩
    exact isCompact_iff_finite.1 hu
  | univ => right; simp
  | inter s t _ _ ihs iht =>
    rcases ihs with h | h
    · left; simp [h]
    rcases iht with h' | h'
    · left; simp [h']
    right
    rw [Set.compl_inter]
    exact h.union h'
  | sUnion S _ ih =>
    by_cases hne : ∃ t ∈ S, t.Nonempty
    · obtain ⟨t, ht, htn⟩ := hne
      right
      rcases ih t ht with h | h
      · exact absurd h htn.ne_empty
      apply h.subset
      exact Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem ht)
    · left
      apply Set.sUnion_eq_empty.2
      intro t ht
      exact Set.not_nonempty_iff_eq_empty.1 (fun hn => hne ⟨t, ht, hn⟩)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348574.main) := by
  intro h
  have hb : OMA.S_mo_348574.IsBetaStructure (⊥ : TopologicalSpace (OnePoint ℕ))
      (inferInstance : TopologicalSpace (OnePoint ℕ)) := by
    refine ⟨⟨inferInstance, inferInstance⟩, bot_le, ?_⟩
    intro x U _ hx
    refine ⟨{x}, @isOpen_discrete _ ⊥ (discreteTopology_bot _) _, rfl, ?_⟩
    rw [closure_singleton]
    simpa using hx
  have h2 := (h (OnePoint ℕ) ⊥ ⟨_, hb⟩).1.2
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ :=
    @t2_separation (OnePoint ℕ)
      (TopologicalSpace.generateFrom {U : Set (OnePoint ℕ) | @IsCompact _ ⊥ Uᶜ}) h2 (OnePoint.some 0) (OnePoint.some 1) (by simp)
  rcases OMA.open_cof u hu with h1 | h1
  · rw [h1] at hau; exact hau
  rcases OMA.open_cof v hv with h3 | h3
  · rw [h3] at hbv; exact hbv
  have hfin : (Set.univ : Set (OnePoint ℕ)).Finite := by
    have : (u ∩ v)ᶜ.Finite := by rw [Set.compl_inter]; exact h1.union h3
    rwa [huv.inter_eq, Set.compl_empty] at this
  exact Set.infinite_univ hfin

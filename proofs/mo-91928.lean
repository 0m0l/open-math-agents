import OMAStatements.S_mo_91928

open OMA.S_mo_91928

private theorem definable_pair {R : Type*} [Field R] [LinearOrder R]
    (f : R → R) {S : Set (R × R)} (hS : Semialgebraic S) :
    Definable f 2 {x | (x 0, x 1) ∈ S} := by
  have hcoords (x : Fin 2 → R) : ![x 0, x 1] = x := by
    funext i
    fin_cases i <;> rfl
  induction hS with
  | zero p => simpa only [Set.mem_ofPred_eq, hcoords] using Definable.zero (f := f) p
  | pos p => simpa only [Set.mem_ofPred_eq, hcoords] using Definable.pos (f := f) p
  | compl _ ih => exact Definable.compl ih
  | inter _ _ ihS ihT => exact Definable.inter ihS ihT

private theorem definable_on_graph {R : Type*} [Field R] [LinearOrder R]
    (f : R → R) {S : Set (R × R)} (hS : Semialgebraic S) :
    Definable f 1 {x | (x 0, f (x 0)) ∈ S} := by
  have hc := Definable.proj
    (Definable.inter (definable_pair f hS) (Definable.graph (f := f) (1 : Fin 2) 0))
  have hs (x : Fin 1 → R) (y : R) : Fin.snoc (α := fun _ => R) x y (1 : Fin 2) = y :=
    Fin.snoc_last _ _
  simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.snoc_apply_zero, hs, exists_eq_right] using hc

private def HoldsNearZero {R : Type*} [Zero R] [LT R] (S : Set R) : Prop :=
  ∃ ε : R, 0 < ε ∧ ∀ t : R, 0 < t → t < ε → t ∈ S

private theorem interval_decides {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {I : Set R} (hI : I.OrdConnected) : HoldsNearZero I ∨ HoldsNearZero Iᶜ := by
  by_cases h : ∀ ε : R, 0 < ε → ∃ t : R, 0 < t ∧ t < ε ∧ t ∈ I
  · obtain ⟨b, hb, _, hbI⟩ := h 1 zero_lt_one
    left
    refine ⟨b, hb, fun t ht htb => ?_⟩
    obtain ⟨a, _, hat, haI⟩ := h t ht
    exact hI.out haI hbI ⟨hat.le, htb.le⟩
  · push Not at h
    exact Or.inr h

private theorem finite_union_decides {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (T : Finset (Set R)) (hT : ∀ I ∈ T, Set.OrdConnected I) :
    HoldsNearZero (⋃ I ∈ T, I) ∨ HoldsNearZero (⋃ I ∈ T, I)ᶜ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact Or.inr ⟨1, zero_lt_one, fun t _ _ => by simp⟩
  | insert I T hnot ih =>
    change HoldsNearZero (⋃ J ∈ (↑(insert I T) : Set (Set R)), J) ∨
      HoldsNearZero (⋃ J ∈ (↑(insert I T) : Set (Set R)), J)ᶜ
    rw [Finset.coe_insert, Set.biUnion_insert]
    rcases interval_decides (hT I (Finset.mem_insert_self I T)) with hI | hI
    · rcases hI with ⟨ε, hε, h⟩
      exact Or.inl ⟨ε, hε, fun t ht hlt => Or.inl (h t ht hlt)⟩
    rcases ih (fun J hJ => hT J (Finset.mem_insert_of_mem hJ)) with hU | hU
    · rcases hU with ⟨ε, hε, h⟩
      exact Or.inl ⟨ε, hε, fun t ht hlt => Or.inr (h t ht hlt)⟩
    rcases hI with ⟨ε, hε, h⟩
    rcases hU with ⟨δ, hδ, h'⟩
    right
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    intro t ht hlt hm
    rcases hm with hm | hm
    · exact h t ht (hlt.trans_le (min_le_left _ _)) hm
    · exact h' t ht (hlt.trans_le (min_le_right _ _)) hm

theorem OMA.solution : type_of% @OMA.S_mo_91928.main := by
  intro R _ _ _ _ f hf S hS
  obtain ⟨T, hT, heq⟩ := hf _ (definable_on_graph f hS)
  have hm (t : R) : (t, f t) ∈ S ↔ t ∈ ⋃ I ∈ T, I :=
    Iff.of_eq (congrArg (fun A : Set (Fin 1 → R) => (fun _ => t) ∈ A) heq)
  rcases finite_union_decides T hT with ⟨ε, hε, h⟩ | ⟨ε, hε, h⟩
  · exact Or.inl ⟨ε, hε, fun t ht hlt => (hm t).mpr (h t ht hlt)⟩
  · exact Or.inr ⟨ε, hε, fun t ht hlt hmem => h t ht hlt ((hm t).mp hmem)⟩

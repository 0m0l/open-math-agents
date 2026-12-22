import OMAStatements.S_mo_507683

theorem OMA.solution : type_of% @OMA.S_mo_507683.main := by
  refine ⟨PUnit, inferInstance, inferInstance, ∅, ⊤, by simp, ?_, ?_, 1, 0, Nat.one_pos, ?_⟩
  · intro g
    exact ⟨0, [], by simp, Subsingleton.elim _ _, rfl⟩
  · intro g
    exact Set.toFinite _
  · intro n hn
    have : {g : PUnit | OMA.S_mo_507683.wordLength (∅ : Finset PUnit) g = n} = ∅ := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      have h0 : OMA.S_mo_507683.wordLength (∅ : Finset PUnit) g = 0 := by
        unfold OMA.S_mo_507683.wordLength
        apply Nat.sInf_eq_zero.mpr
        left
        exact ⟨[], by simp, Subsingleton.elim _ _, rfl⟩
      omega
    unfold OMA.S_mo_507683.growth
    rw [this]
    simp

import OMAStatements.S_mo_467094

theorem OMA.solution : type_of% @OMA.S_mo_467094.main := by
  intro G _ _ _
  have key : ∀ g : G, Subgroup.closure {x : G | IsConj g x} = Subgroup.normalClosure {g} := by
    intro g
    rw [Subgroup.normalClosure]
    congr 1
    ext x
    simp [Group.conjugatesOfSet, conjugatesOf]
  constructor
  · intro hs g hg
    rw [key]
    rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.normalClosure {g}) Subgroup.normalClosure_normal with h | h
    · exfalso
      apply hg
      have : g ∈ Subgroup.normalClosure {g} := Subgroup.subset_normalClosure rfl
      rw [h] at this
      exact this
    · exact h
  · intro h
    refine ⟨fun N hN => ?_⟩
    rcases Subgroup.bot_or_exists_ne_one N with hb | ⟨g, hgN, hg1⟩
    · exact Or.inl hb
    · right
      rw [eq_top_iff, ← h g hg1, key]
      exact Subgroup.normalClosure_le_normal (by simpa using hgN)

import OMAStatements.S_mo_424900

open OMA.S_mo_424900

theorem OMA.solution : type_of% @OMA.S_mo_424900.main := by
  intro α β r
  have left (A : Set α) : A ⊆ perpL r (perpR r A) := by
    intro a ha b hb
    exact hb a ha
  have right (B : Set β) : B ⊆ perpR r (perpL r B) := by
    intro b hb a ha
    exact ha b hb
  have anti (A A' : Set α) (h : A ⊆ A') : perpR r A' ⊆ perpR r A := by
    intro b hb a ha
    exact hb a (h ha)
  refine ⟨?_, left, right, anti, ?_⟩
  · intro A B
    constructor
    · intro h a ha b hb
      exact h hb a ha
    · intro h b hb a ha
      exact h ha b hb
  · intro A
    exact Set.Subset.antisymm (anti _ _ (left A)) (right (perpR r A))

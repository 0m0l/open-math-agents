import OMAStatements.S_mo_384037

theorem OMA.solution : type_of% @OMA.S_mo_384037.main := by
  intro R _ q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp
  · intro x; ext <;> simp
  · intro x y; ext <;> dsimp <;> ring
  · intro x y z; ext <;> dsimp <;> ring
  · intro x y z; ext <;> dsimp <;> ring

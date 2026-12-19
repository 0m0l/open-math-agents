import OMAStatements.S_mo_252607

-- Problem: mo-252607
-- Upstream: formal-conjectures statements/mo-252607.lean (declaration OMA.S_mo_252607.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. union bound over the d coordinates.
-/

theorem OMA.solution : type_of% @OMA.S_mo_252607.main := by
  intro Ω _ μ _ d X t B h
  rw [Set.setOf_exists]
  calc _ ≤ ∑ i, μ.real {ω | t ≤ |X i ω|} := MeasureTheory.measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ => h i
    _ = d * B := by simp

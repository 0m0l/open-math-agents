import OMAStatements.S_mo_415252

theorem OMA.solution : type_of% @OMA.S_mo_415252.main := by
  intro t ht _
  have eqn : {u : ℝ | u ∈ Set.Icc 0 1 ∧ t ≤ min u (1-u)} = Set.Icc t (1-t) := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_Icc, le_min_iff]
    constructor <;> grind
  rw [eqn, Real.volume_Icc]
  congr 1
  ring

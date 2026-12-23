import OMAStatements.S_mo_150125

-- Problem: mo-150125
-- Statement: statements/mo-150125.lean (declaration OMA.S_mo_150125.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_150125.main := by
  intro E _ _ O
  refine ⟨contDiff_const.smul contDiff_id, contDiff_const.smul contDiff_id, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [norm_smul]
    simp only [Real.norm_ofNat]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · intro x; simp [smul_smul]
  · intro x; simp [smul_smul]
  · intro x; simp


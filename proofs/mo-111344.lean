import OMAStatements.S_mo_111344

-- Problem: When is $A^*A$ invertible for Banach space?
-- Upstream: formal-conjectures statements/mo-111344.lean:0 (declaration OMA.S_mo_111344.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_111344.main := by
  intro n A
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_transpose]; ring
  · rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_self_ne_zero

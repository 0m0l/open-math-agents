import OMAStatements.S_mo_284765

-- Problem: Ramanujan conjecture in terms of representations
-- Upstream: formal-conjectures statements/mo-284765.lean:0 (declaration OMA.S_mo_284765.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_284765.main := by
  intro a b R n ha hb
  calc ‖a ^ n + b ^ n‖ ≤ ‖a ^ n‖ + ‖b ^ n‖ := norm_add_le _ _
    _ = ‖a‖ ^ n + ‖b‖ ^ n := by rw [norm_pow, norm_pow]
    _ ≤ R ^ n + R ^ n := by gcongr
    _ = 2 * R ^ n := by ring

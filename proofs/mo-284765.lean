import OMAStatements.S_mo_284765

-- Problem: bounds for powers of two Satake parameters
-- Upstream: formal-conjectures statements/mo-284765.lean (declaration OMA.S_mo_284765.main)
-- Credit: @<your GitHub handle>
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_284765.main := by
  intro a b R n ha hb
  have hRa : 0 ≤ R := le_trans (norm_nonneg a) ha
  calc ‖a ^ n + b ^ n‖ ≤ ‖a ^ n‖ + ‖b ^ n‖ := norm_add_le _ _
    _ = ‖a‖ ^ n + ‖b‖ ^ n := by rw [norm_pow, norm_pow]
    _ ≤ R ^ n + R ^ n := by gcongr
    _ = 2 * R ^ n := by ring

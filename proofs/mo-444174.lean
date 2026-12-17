import OMAStatements.S_mo_444174

-- Problem: Is there a co-Stokes theorem? (MathOverflow 444174)
-- Upstream: statements/mo-444174.lean (declaration OMA.S_mo_444174.main)
-- Disproof: f = id on [0, 1] gives -1 on the left and 1 on the right.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444174.main) := by
  intro h
  have := h 0 1 one_pos id contDiff_id
  simp only [deriv_id', intervalIntegral.integral_neg, intervalIntegral.integral_const, id] at this
  norm_num at this

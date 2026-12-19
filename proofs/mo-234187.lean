import OMAStatements.S_mo_234187

-- Problem: Lower Frobenius-norm bound for SL_2(R)
-- Upstream: statements/mo-234187.lean (declaration OMA.S_mo_234187.main)
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_234187.main :=
  ⟨fun a b c d h => by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)], by norm_num⟩

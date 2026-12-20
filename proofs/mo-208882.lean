import OMAStatements.S_mo_208882
-- Credit: @loeforte (shortening)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf61b617a8d040c62af8f7cbbda72a65a07179bd/proofs/mo-208882.lean

open Matrix OMA.S_mo_208882

theorem OMA.solution : type_of% @OMA.S_mo_208882.main := by
  intro E R _ _ _ r x y
  unfold border
  erw [det_fromBlocks_one₁₁]
  rw [det_unique]
  simp only [zero_sub]
  change -(∑ s : Finset E, (-left r x s) * right r y s) = _
  simp [tutte, Finset.sum_neg_distrib]

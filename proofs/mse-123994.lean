import OMAStatements.S_mse_123994

-- Shorter proof by @MMexicann. Each divisibility follows from its constant coefficient.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mse-123994.lean#L6-L12 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mse_123994.main := by
  refine ⟨fun p h => by norm_num [h.neg_one_pow, OMA.S_mse_123994.primitive],
    fun a => ⟨by ring, ?_, ?_, ?_⟩⟩ <;> exact dvd_mul_of_dvd_left (by decide) _

import OMAStatements.S_oeis_a001845

-- Credit: @MMexicann
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a001845.lean#L3-L7 (via LTS Wiki)
-- After the initial terms, the fourth difference of the cubic is zero.
open OMA.S_oeis_a001845 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a001845.main := by
  ext (_ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, a] <;> ring

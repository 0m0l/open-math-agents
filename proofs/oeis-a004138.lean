import OMAStatements.S_oeis_a004138

-- Credit: @MMexicann
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a004138.lean#L4-L9 (via LTS Wiki)
-- Multiplication by X shifts coefficients, so the recurrence cancels past degree four.
open OMA.S_oeis_a004138 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a004138.main := by
  ext (_ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℚ →+* _), a] <;> ring

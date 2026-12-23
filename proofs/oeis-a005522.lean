import OMAStatements.S_oeis_a005522

-- Credit: @MMexicann
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a005522.lean#L4-L15 (via LTS Wiki)
-- Compare coefficients, splitting off the numerator's five terms.
open OMA.S_oeis_a005522 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a005522.main := by
  ext (_ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, add_mul, sub_mul, ← mul_assoc, coeff_succ_mul_X,
      coeff_X, coeff_mul_C, ← map_ofNat (C : ℚ →+* _), a, lucas, Nat.mul_succ,
      Nat.fib_add_two] <;> ring

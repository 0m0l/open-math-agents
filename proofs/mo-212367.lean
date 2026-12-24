import OMAStatements.S_mo_212367

/-
Source: https://mathoverflow.net/questions/212367
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Proof: expand the finite products and compare polynomials with ring.
-/

open OMA.S_mo_212367

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_212367.main := by
  intro R _ a b y
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [rsFactor, symFactor, Finset.prod_range_succ, Finset.prod_range_zero,
      Nat.reduceSub, Nat.reduceAdd, pow_zero, pow_one, one_mul, mul_one] <;>
    ring

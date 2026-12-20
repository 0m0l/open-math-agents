import OMAReductions.R_mo_515626_R1

-- Agent: codex
-- Model: gpt-6


/-! Proof adapted from the reduction by @bigdegenenergy. -/

open Filter PowerSeries


open Polynomial

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem OMA.solution : OMA.R_mo_515626_R1.H3 := by
  intro u d
  constructor
  · rw [hilbertPoly_succ]
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_smul_le _ _).trans (natDegree_preHilbertPoly ℚ d i).le
  · rw [hilbertPoly_succ, eval_eq_sum]
    simp only [finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul, coeff_preHilbertPoly_self, sum_def,
      one_pow, mul_one, Finset.sum_mul, div_eq_mul_inv]



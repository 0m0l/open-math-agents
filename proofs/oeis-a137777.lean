import OMAStatements.S_oeis_a137777

-- Sum of coefficients of B_(n+1) is its value at 1 (eval_eq_sum_range'), which is bernoulli' (n+1); then simp per case.
open Polynomial OMA.S_oeis_a137777 in
theorem OMA.solution : type_of% @OMA.S_oeis_a137777.main := fun n => by
  have := eval_eq_sum_range' (p := bernoulli (n+1)) (n := n+2) (Nat.lt_succ_of_le <| natDegree_le_iff_coeff_eq_zero.2 fun i h => by simp [coeff_bernoulli]; omega) 1
  simp at this
  simp only [derivativeEntry, ← Finset.mul_sum, ← this]
  cases n <;> simp [targetSequence, bernoulli_eq_bernoulli'_of_ne_one]; ring

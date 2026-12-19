import OMAStatements.S_mo_15671
open Matrix Kronecker OMA.S_mo_15671
-- One simp: inline Kronecker power lemma, split product sums, expand products, AC-normalize.
theorem OMA.solution : type_of% @OMA.S_mo_15671.main := fun _ _ _ _ a b n => by
  simp [coeff, Fintype.sum_prod_type, Finset.sum_mul_sum, mul_comm, mul_assoc, mul_left_comm,
    show (a ⊗ₖ b)^n = (a^n) ⊗ₖ (b^n) by induction n <;> simp [pow_succ, *, mul_kronecker_mul]]

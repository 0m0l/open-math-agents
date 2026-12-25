import OMAStatements.S_mo_500857

/-!
Source: https://mathoverflow.net/questions/500857
Credit: @Kay0k1

Weight zero finite matrix model: conjugation covariance up to an additive operator defect gives exactly its trace as the modular discrepancy. Applies pointwise to each transformation, without constructing a Maass or heat operator.
-/

theorem OMA.solution : type_of% @OMA.S_mo_500857.main := by
  intro n U V A B D h e
  rw [e, Matrix.trace_add, Matrix.trace_mul_comm (U*A) V, ← mul_assoc, h, one_mul]
  ring

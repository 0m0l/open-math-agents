import OMAStatements.S_oeis_a058227

-- Induction on n for both the closed form and the recurrence; Finset.sum_Icc_succ_top peels off the last term.
theorem OMA.solution : type_of% @OMA.S_oeis_a058227.main := by
  refine ⟨?_, rfl, ?_⟩ <;> intro n <;> induction n <;>
    simp_all [OMA.S_oeis_a058227.a, Finset.sum_Icc_succ_top, mul_add] <;> ring

import OMAStatements.S_arxiv_2610_14893

-- Credit: @SulkBash
-- The statement is Mathlib add_pow with the factors of each summand reordered.
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_14893.main := by simp [add_pow, mul_comm, mul_assoc, mul_left_comm]

import OMAStatements.S_mo_423769

theorem OMA.solution : type_of% @OMA.S_mo_423769.main := by
  intro n b c
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

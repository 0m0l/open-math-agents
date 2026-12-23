import OMAStatements.S_mo_330312

theorem OMA.solution : type_of% @OMA.S_mo_330312.main := by
  intro n R _ _ u hu h j
  have h1 := congrFun (congrFun h j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  rw [← h1]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.conjTranspose_apply, (hu i j).1, (hu i j).2]

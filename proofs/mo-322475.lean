import OMAStatements.S_mo_322475

open OMA.S_mo_322475

theorem OMA.solution : type_of% @OMA.S_mo_322475.main := by
  intro R L _ _ _ b
  simp only [deformedBracket, lie_self, zero_add, lie_add, map_add]
  refine and_congr_right fun _ => forall_congr' fun x =>
    forall_congr' fun y => forall_congr' fun z => ?_
  apply iff_of_eq
  congr 1
  rw [← sub_eq_zero]
  abel_nf
  simpa only [add_assoc] using lie_jacobi x y z

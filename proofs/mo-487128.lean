import OMAStatements.S_mo_487128

open OMA.S_mo_487128

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_487128.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?adjoint⟩
  case adjoint =>
    rintro ⟨Q, hLocal, hAdjoint⟩
    have hDisjoint : ¬ shareOpenStar 0 2 := by
      unfold shareOpenStar
      decide
    have hZero := hLocal 0 2 hDisjoint
    have hEntry := congrArg (fun M : Matrix (Fin 3) (Fin 5) ℝ => M 0 2) hAdjoint
    have hOne : Q 0 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_succ, i0, oldVertex, p0, collapse] using hEntry
    linarith
  all_goals
    ext v e
    fin_cases v <;> fin_cases e <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.one_apply,
        Matrix.sub_apply, boundary, coarseNext, fineNext, i0, i1, p0, p1, homotopy,
        oldVertex, edgePath, collapse] <;>
      (try dsimp) <;>
      (try simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]) <;>
      norm_num [Fin.val_succ, Fin.val_zero, Fin.val_add])

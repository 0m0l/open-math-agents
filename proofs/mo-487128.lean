import OMAStatements.S_mo_487128

open OMA.S_mo_487128

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_487128.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_7 =>
    rintro ⟨Q, hloc, heq⟩
    have hz : Q 0 2 = 0 := hloc 0 2 (by
      unfold shareOpenStar fineNext
      decide)
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 5) ℝ => M 0 2) heq
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
      i0, oldVertex, p0, collapse, hz] at h
    <;> try simp (disch := decide) only [if_pos, if_neg] at h
    <;> norm_num [hz] at h
  all_goals
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.sub_apply,
        Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
      norm_num [boundary, coarseNext, fineNext, i0, i1,
        oldVertex, edgePath, collapse, p0, p1, homotopy,
        Fin.ext_iff, Fin.val_add, Fin.val_succ, Fin.val_natCast]

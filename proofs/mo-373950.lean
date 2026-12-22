-- Credit: @zhibuzhibu
import OMAStatements.S_mo_373950

theorem OMA.solution : type_of% @OMA.S_mo_373950.main := by
  classical
  refine ⟨![0, 1], ![0, 2],
    (fun _ => (1 / 2 : ℝ)), (fun _ => (1 / 2 : ℝ)),
    ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *
  · intro i
    norm_num
  · intro i
    norm_num
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]
  · rintro ⟨e, _, hd⟩
    have h := hd (0 : Fin 2) (1 : Fin 2)
    generalize ha : e (0 : Fin 2) = a at h
    generalize hb : e (1 : Fin 2) = b at h
    fin_cases a <;> fin_cases b <;> norm_num at h

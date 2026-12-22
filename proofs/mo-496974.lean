import OMAStatements.S_mo_496974

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A hA h2
  have hdet : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hA).2
  rw [Matrix.det_fin_two] at hdet
  have e00 := congrFun (congrFun h2 0) 0
  have e01 := congrFun (congrFun h2 0) 1
  have e10 := congrFun (congrFun h2 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10
  have ht : A 0 0 + A 1 1 ≠ 0 := by
    intro h
    have : (2 : ℂ) = 0 := by linear_combination -e00 - hdet + A 0 0 * h
    norm_num at this
  have hb : A 0 1 = 0 := by
    have : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination e01
    exact (mul_eq_zero.mp this).resolve_right ht
  have hc : A 1 0 = 0 := by
    have : A 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination e10
    exact (mul_eq_zero.mp this).resolve_right ht
  rw [hb] at e00 hdet
  simp at e00 hdet
  rcases mul_self_eq_one_iff.mp e00 with ha | ha
  · left
    have hd : A 1 1 = 1 := by rw [ha] at hdet; simpa using hdet
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · right
    have hd : A 1 1 = -1 := by rw [ha] at hdet; linear_combination -hdet
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

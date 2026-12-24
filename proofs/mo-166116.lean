import OMAStatements.S_mo_166116

open OMA.S_mo_166116

theorem OMA.solution : type_of% @OMA.S_mo_166116.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [u, v]
  · simp [u, v, Fin.sum_univ_two]
  · rintro ⟨s, hs, q, hu, hv⟩
    have hu1 := hu 1
    have hv1 := hv 1
    simp [u, v] at hu1 hv1
    have hq1 : q 1 = 0 := hu1.resolve_left hs
    rw [hq1, mul_zero] at hv1
    norm_num at hv1

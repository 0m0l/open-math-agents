import OMAStatements.S_mo_328742

theorem OMA.solution : type_of% @OMA.S_mo_328742.main := by
  intro n m A x y I
  refine ⟨by simp only [I]; push_cast; rfl, ?_⟩
  intro b hI hb hd
  have h1 : |I - b| < (m : ℤ) := by
    have := abs_sub I b
    omega
  have := Int.eq_zero_of_abs_lt_dvd hd h1
  omega

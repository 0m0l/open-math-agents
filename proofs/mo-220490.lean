import OMAStatements.S_mo_220490

theorem OMA.solution : type_of% @OMA.S_mo_220490.main := by
  intro n P Q hP hQ
  have h : (P + Q) * (P + Q) = (P + Q) + (P * Q + Q * P) := by
    rw [add_mul, mul_add, mul_add, hP, hQ]
    abel
  rw [h]
  simp

import OMAStatements.S_mo_286840

theorem OMA.solution : type_of% @OMA.S_mo_286840.main := by
  intro p a₁ a₂ b₁ b₂ hp hp1
  have hq : 0 < 1 - p := by linarith
  simp only [Real.rpow_eq_pow]
  rw [show a₁ + b₂ - 2 = (a₁ - 1) + (b₂ - 1) by ring, show b₁ + a₂ - 2 = (b₁ - 1) + (a₂ - 1) by ring,
    Real.rpow_add hp, Real.rpow_add hq]
  ring

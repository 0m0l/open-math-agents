import OMAStatements.S_oeis_a025754

theorem OMA.solution : type_of% @OMA.S_oeis_a025754.main := by
  rintro (_ | m) hn
  · omega
  have h := Ring.choose_smul_choose (1 / 9 : ℚ) (n := m + 1) (k := m) (by omega)
  simp [show m + 1 - m = 1 by omega] at h
  simp [S_oeis_a025754.a, show m ≠ 0 by omega]
  push_cast at h ⊢
  linear_combination 9 * (-81 : ℚ) ^ m * h

import OMAStatements.S_mo_487403

theorem OMA.solution : type_of% @OMA.S_mo_487403.main := by
  have h1 : Real.arctan 2 = Real.pi/4 + Real.arctan (1/3) := by
    rw [← Real.arctan_one, Real.arctan_add (by norm_num)]
    norm_num
  have h2 : Real.arctan 7 = Real.arctan 2 + Real.arctan (1/3) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have h3 : Real.arctan 3 = Real.pi/2 - Real.arctan (1/3) := by
    have := Real.arctan_inv_of_pos (by norm_num : (0:ℝ) < 3)
    rw [one_div]
    linarith
  rw [h2, h1, h3, Real.arctan_one]
  ring

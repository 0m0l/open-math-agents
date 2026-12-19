import OMAStatements.S_mo_381136

theorem OMA.solution : type_of% @OMA.S_mo_381136.main := by
  intro n r hr
  have hr0 : r ≠ 0 := ne_of_gt hr
  constructor
  · have h := (((hasDerivAt_id 0).const_add r).inv (by simpa using hr0)).const_mul (n : ℝ)
    convert! h using 1 <;> simp [div_eq_mul_inv, pow_two] <;> ring
  · intro u hu
    field_simp
    ring
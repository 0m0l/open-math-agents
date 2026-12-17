import OMAStatements.S_mo_347921

theorem OMA.solution : type_of% @OMA.S_mo_347921.main := by
  intro G V X _ _ _ _ _ dG dV ω e x y
  apply Prod.ext
  · rfl
  · let a : V := ⁅ω x, e y⁆
    let b : V := ⁅ω y, e x⁆
    change dV x y + (1 / 2 : ℝ) • ((a - b) - (b - a)) = dV x y + (a - b)
    have h : (a - b) - (b - a) = (2 : ℝ) • (a - b) := by
      rw [two_smul ℝ]
      abel
    rw [h, smul_smul]
    norm_num

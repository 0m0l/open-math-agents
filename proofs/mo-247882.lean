import OMAStatements.S_mo_247882

theorem OMA.solution : type_of% @OMA.S_mo_247882.main := by
  refine ⟨fun x y u v hx hx1 hy hy1 hu hu1 hv hv1 => ?_, by norm_num⟩
  have h1 : (x - u) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - (x - u)) (by linarith : (0:ℝ) ≤ (x - u) + 1)]
  have h2 : (y - v) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - (y - v)) (by linarith : (0:ℝ) ≤ (y - v) + 1)]
  linarith

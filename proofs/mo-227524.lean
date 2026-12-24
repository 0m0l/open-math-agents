import OMAStatements.S_mo_227524

/-!
Source: https://mathoverflow.net/questions/227524
Credit: @Kay0k1

Imaginary quadratic CM, prime conductor. Assuming the Nakkajima–Taguchi height correction, the nonmaximal order height strictly exceeds the maximal one for all three splitting types. The height formula itself is an input.
-/

theorem OMA.solution : type_of% @OMA.S_mo_227524.main := by
  intro p χ H h hp hc formula
  have a : 0 < p-χ := by linarith
  have b : (1-χ)/(p-χ) < 1 := (div_lt_one a).2 (by linarith)
  rw [formula]
  exact lt_add_of_pos_right _ (mul_pos (half_pos (Real.log_pos (by linarith))) (sub_pos.mpr b))

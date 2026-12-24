import OMAStatements.S_mo_358769

open Complex
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358769.main) := by
  intro h
  specialize h (1/2) (fun w => exp ((1/2) * w)) (by fun_prop) (by
    intro w _
    rw [mul_add, exp_add, mul_comm])
  obtain ⟨f, m, r, _, hr, _, hf⟩ := h.mp
    ⟨fun _ => 1, 1, MeromorphicAt.const 1 0, by norm_num, le_rfl, by simp⟩
  let w : ℂ := (Real.log (r/2) : ℝ)
  specialize hf
  obtain base := hf w (by
    rw [Complex.norm_exp]
    change Real.exp (Real.log (r/2)) < r
    rw [Real.exp_log (by positivity)]
    linarith)
  obtain shifted := hf (w + 2 * Real.pi * I) (by
    simpa only [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one] using
      (show ‖exp w‖ < r by
        rw [Complex.norm_exp]
        change Real.exp (Real.log (r/2)) < r
        rw [Real.exp_log (by positivity)]
        linarith))
  simp only [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one] at shifted
  rw [mul_add, exp_add, show (1/2:ℂ)*(2*Real.pi*I) = Real.pi*I by ring,
    exp_pi_mul_I, mul_neg_one, ← base] at shifted
  exact exp_ne_zero _ (by linear_combination -shifted / 2)

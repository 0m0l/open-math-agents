import OMAStatements.S_mo_285531

theorem OMA.solution : type_of% @OMA.S_mo_285531.main := by
  intro u
  have hd : ∀ s : ℝ, deriv (deriv (u s)) 0 = 2 * s := by
    intro s
    have h1 : deriv (u s) = fun x => s * (2 * x) := by
      ext x
      have := (hasDerivAt_pow 2 x).const_mul s
      rw [show u s = fun x => s * x ^ 2 from rfl, this.deriv]
      norm_num
    rw [h1]
    have := ((hasDerivAt_id' (0:ℝ)).const_mul 2).const_mul s
    rw [this.deriv]
    ring
  simp only [hd]
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num

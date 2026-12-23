import OMAStatements.S_mo_454834

-- Refines @marcusbuffett's proof (PR #60028).
theorem OMA.solution : type_of% @OMA.S_mo_454834.main := by
  intro a b c d h
  have pos (x y : ℝ) (hne : ¬ (x = 0 ∧ y = 0)) : 0 < x ^ 2 + y ^ 2 := by
    rcases not_and_or.mp hne with hx | hy <;> positivity
  have ha := pos a b (fun e => by simp [e.1, e.2] at h)
  have hc := pos c d (fun e => by simp [e.1, e.2] at h)
  have rowNorm (x y : ℝ) : ‖(x : ℂ) * Complex.I + y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [add_comm, Complex.norm_add_mul_I, add_comm]
  rw [norm_div, rowNorm, rowNorm, Real.sqrt_div hc.le]
  field_simp [(Real.sqrt_pos.2 ha).ne', (Real.sqrt_pos.2 hc).ne']

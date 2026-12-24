import OMAStatements.S_mo_237897

-- Problem: mo-237897
-- Upstream: formal-conjectures statements/mo-237897.lean:0 (declaration OMA.S_mo_237897.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Counterexample: a = b = sigma = alpha = 1, v0 = 0, w = 0, v = 0 (a constant solution), t = 1.
-- The claimed formula would give (1 + J)^(1/2) = e^2 with J the integral of exp over [0,1],
-- but 0 <= J <= e, so 1 + J <= 1 + e < e^4.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237897.main) := by
  intro h
  have h1 := h 1 1 1 1 0 one_pos one_pos one_pos (fun _ => 0) (fun _ => 0)
    continuous_const rfl continuous_const (by intro t _; simp) 1 zero_le_one
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one, add_zero, Real.one_rpow] at h1
  have hJ0 : 0 ≤ ∫ s in (0 : ℝ)..1, Real.exp s :=
    intervalIntegral.integral_nonneg zero_le_one (fun s _ => (Real.exp_pos s).le)
  have hJ1 : (∫ s in (0 : ℝ)..1, Real.exp s) ≤ Real.exp 1 := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := Real.exp) (C := Real.exp 1) (by
        intro s hs
        rw [Set.uIoc_of_le zero_le_one] at hs
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
        exact Real.exp_le_exp.2 hs.2)
    rw [Real.norm_eq_abs, abs_of_nonneg hJ0] at hb
    simpa using hb
  generalize (∫ s in (0 : ℝ)..1, Real.exp s) = J at h1 hJ0 hJ1
  have hpos : 0 < (1 + J) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  have h2 : (1 + J) ^ ((1 : ℝ) / 2) = Real.exp 2 := by
    field_simp at h1
    linarith
  have h3 : ((1 + J) ^ ((1 : ℝ) / 2)) ^ 2 = 1 + J := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [h2] at h3
  have h4 : (2 : ℝ) + 1 ≤ Real.exp 2 := Real.add_one_le_exp 2
  have h5 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.2 (by norm_num)
  nlinarith

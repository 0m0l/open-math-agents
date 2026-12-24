import OMAStatements.S_mo_253087

-- Problem: mo-253087
-- Statement: statements/mo-253087.lean (declaration OMA.S_mo_253087.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_253087.main := by
  intro θ t
  have e1 : deriv (fun s => Real.sin s * Real.cos θ) = fun u => Real.cos u * Real.cos θ := by
    funext u; simp
  have e2 : deriv (fun s => Real.sin s * Real.sin θ) = fun u => Real.cos u * Real.sin θ := by
    funext u; simp
  have e3 : deriv Real.cos = fun u => - Real.sin u := by
    funext u; simp
  refine ⟨?_, by simp, by simp, ?_, ?_, ?_⟩
  · have := Real.sin_sq_add_cos_sq θ
    have := Real.sin_sq_add_cos_sq t
    nlinarith [mul_pow (Real.sin t) (Real.cos θ) 2, mul_pow (Real.sin t) (Real.sin θ) 2]
  · rw [e1]; simp
  · rw [e2]; simp
  · rw [e3]; simp

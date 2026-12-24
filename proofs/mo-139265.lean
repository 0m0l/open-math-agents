import OMAStatements.S_mo_139265

theorem OMA.solution : type_of% @OMA.S_mo_139265.main := by
  intro r y
  have h : deriv (fun t : ℝ => t ^ (r + 2)) =
      fun t : ℝ => ((r : ℝ) + 2) * t ^ (r + 1) := by
    funext t
    simpa [Nat.cast_add] using (hasDerivAt_pow (r + 2) t).deriv
  rw [h]
  have hd := ((hasDerivAt_pow (r + 1) y).const_mul ((r : ℝ) + 2)).deriv
  rw [hd]
  push_cast
  rw [pow_add]
  ring

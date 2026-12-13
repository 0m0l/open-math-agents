import OMAStatements.S_mo_337202

theorem OMA.solution : type_of% @OMA.S_mo_337202.main := by
  intro a b c d hc hd h
  have hcd : c*d = a*b := by linarith
  have h4 : c^2*d^2 = a^2*b^2 := by rw [← mul_pow, ← mul_pow, hcd]
  have hc' : c^2 = 1 + a^2 := by linarith
  have hd' : d^2 = 1 + b^2 := by linarith
  rw [hc', hd'] at h4
  nlinarith [sq_nonneg a, sq_nonneg b]

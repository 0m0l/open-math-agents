import OMAStatements.S_mo_249509

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_249509.main := by
  intro p h1 h2
  refine ⟨fun x hx => (contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt,
    fun x hx => ⟨rpow_pos_of_pos hx p, ?_⟩⟩
  rw [show deriv (· ^ p) = (fun y : ℝ => p * y ^ (p - 1)) from
    funext (Real.deriv_rpow_const · p), deriv_const_mul_field']
  simp only [Real.deriv_rpow_const, rpow_sub hx, rpow_one]
  calc
    0 ≤ x ^ p * (1 - p ^ 2) := mul_nonneg (rpow_pos_of_pos hx p).le (by nlinarith)
    _ = _ := by field_simp; ring

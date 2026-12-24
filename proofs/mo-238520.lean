import OMAStatements.S_mo_238520

open OMA.S_mo_238520

theorem OMA.solution : type_of% @OMA.S_mo_238520.main := by
  intro R k φ x hd
  have hv : ∀ t, deriv (fun v => L R k (φ t) v) (deriv φ t) = 6*deriv φ t := by
    intro t
    simp (disch := fun_prop) [L, deriv_fun_add, deriv_fun_sub, deriv_fun_mul, deriv_fun_pow]
    <;> ring
  simp_rw [hv]
  rw [deriv_const_mul _ hd]
  simp (disch := fun_prop) [L, deriv_fun_add, deriv_fun_sub, deriv_fun_mul, deriv_fun_pow]
  <;> ring
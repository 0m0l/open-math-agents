import OMAStatements.S_mo_147345

theorem OMA.solution : type_of% @OMA.S_mo_147345.main := by
  intro n H p hcol hdiff hode t
  have hsum_diff : Differentiable ℝ (fun s => ∑ i : Fin n, p s i) :=
    Differentiable.fun_sum fun i _ => hdiff i
  have hsum_deriv : ∀ s : ℝ, deriv (fun u => ∑ i : Fin n, p u i) s = 0 := by
    intro s
    rw [deriv_fun_sum fun i _ => hdiff i s]
    simp_rw [hode s, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
  exact is_const_of_deriv_eq_zero hsum_diff hsum_deriv t 0

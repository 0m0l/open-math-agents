import OMAStatements.S_mo_129814
open MvPolynomial

-- Counterexample Q = X0^2 + X1 X2, t = (1, 0); all side conditions are discharged inline by simp,
-- and evaluating the first horizontality equation of any extension at (0, 1, 1) gives 2 = 0.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_129814.main) := by
  intro h
  have ⟨s, a, b, _⟩ := h (X 0 ^ 2 + X 1 * X 2) (((isHomogeneous_X _ 0).pow 2).add ((isHomogeneous_X _ 1).mul (isHomogeneous_X _ 2))) (fun v _ _ => by simp_all [funext_iff, Fin.forall_fin_succ, Fin.exists_fin_succ, pderiv_X]; tauto) (by simp) ![1, 0] (fun i => by fin_cases i <;> simp [Fin.sum_univ_two, pderiv_X]; ring)
  simpa [b, pderiv_X] using congrArg (eval ![0, 1, 1]) (a 0)

import OMAStatements.S_mo_461266

open OMA.S_mo_461266

-- simp unfolds liftOp and both parts, Finset.sum_comm gives adjointness, grind kills each term.
theorem OMA.solution : type_of% @OMA.S_mo_461266.main := by
  intros
  simp [funext_iff, liftOp, mul_comm]
  exact ⟨fun _ _ => Finset.sum_comm, fun _ _ _ _ => Finset.sum_eq_zero (by simp; grind)⟩

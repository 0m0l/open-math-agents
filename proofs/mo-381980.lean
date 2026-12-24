import OMAStatements.S_mo_381980

-- Shortens the evaluation proof by @cclyles.

open OMA.S_mo_381980 in
theorem OMA.solution : type_of% @OMA.S_mo_381980.main := by
  intro R _ _ _ n
  refine ⟨{ (evalHom R n).rangeRestrict,
    Equiv.ofInjective (evalHom R n) (fun _ _ h => MvPolynomial.funext (congrFun h)) with }, fun _ => rfl⟩

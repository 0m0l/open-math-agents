import OMAStatements.S_mo_231489

open OMA.S_mo_231489

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231489.main) := by
  intro complete
  have closed : IsClosed (Set.Ioi (0 : ℝ)) :=
    complete.isClosed.preimage <|
      (WithLp.prod_continuous_toLp 2 _ _).comp
        (continuous_const.prodMk continuous_id :
          Continuous fun t : ℝ => ((0 : AddCircle (1 : ℝ)), t))
  have boundary := closed.closure_subset
  rw [closure_Ioi] at boundary
  exact lt_irrefl (0 : ℝ) (boundary Set.self_mem_Ici)

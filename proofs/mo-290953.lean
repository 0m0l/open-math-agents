import OMAStatements.S_mo_290953

theorem OMA.solution : type_of% @OMA.S_mo_290953.main := by
  intro I J _ r q α hα0 hα1 hr hq hsr hsq i
  refine ⟨fun j => by nlinarith [hr j, hq i j], ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsr, hsq i]
  ring

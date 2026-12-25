import OMAStatements.S_mo_368759

theorem OMA.solution : type_of% @OMA.S_mo_368759.main := by
  intro I _ L
  classical
  exact ⟨fun i => L fun j => if i = j then 1 else 0, LinearMap.pi_apply_eq_sum_univ L,
    fun w hw => funext fun i => by simp [hw]⟩

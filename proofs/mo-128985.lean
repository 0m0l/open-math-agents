import OMAStatements.S_mo_128985

theorem OMA.solution : type_of% @OMA.S_mo_128985.main := by
  intro X _ c hc
  exact ⟨fun x y => add_pos_of_nonneg_of_pos dist_nonneg hc, fun x y => by rw [dist_comm],
    fun x y z => by linarith [dist_triangle x y z], fun x => by simp⟩

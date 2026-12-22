import OMAStatements.S_mo_326864

-- X = Fin 2, K f = (f 0 - f 1) • 1, ξ = ![1, 2]: constants are fixed with s = 0, but ξ is not.
open ContinuousMap in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326864.main) := fun h => by
  obtain ⟨_, _, h⟩ := h (Fin 2) (.smulRight (evalCLM ℝ 0 - evalCLM ℝ 1) 1) (fun f => by ext; simp) {toFun := ![1, 2]} 1 2 one_pos (by simp [Fin.forall_fin_two]) ⟨1, 0, by simp⟩ ⟨const _ 4, 0, by norm_num⟩
  simp [Fin.forall_fin_two] at h
  nlinarith

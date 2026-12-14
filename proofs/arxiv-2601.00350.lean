import OMAStatements.S_arxiv_2601_00350
-- Bool cells, constant budget 1, d x u = min u 1: optimality against the plan putting all effort on x
-- forces both cells to get at least 1 at time 0, but the two efforts sum to 1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_00350.main) := fun h ↦ by
  obtain ⟨ψ, ⟨-, hψ⟩, H⟩ := h.1 Bool inferInstance inferInstance 1 (fun _ u => min u 1) monotone_const (fun _ _ => one_pos) fun _ _ => by simp
  have := fun x ↦ H x 0 (fun y _ => if y = x then 1 else 0) ⟨fun _ => monotone_const, fun _ => ⟨.of_finite, by cases x <;> simp⟩⟩
  have h0 := (hψ 0).2
  simp at this h0
  linarith [NNReal.one_le_coe.2 this.1, NNReal.one_le_coe.2 this.2]


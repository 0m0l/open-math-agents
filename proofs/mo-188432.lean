import OMAStatements.S_mo_188432

open OMA.S_mo_188432

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188432.main) := by
  intro h
  obtain ⟨_, hc⟩ := h 2 1 one_pos one_lt_two
  have hu : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by simp
  have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by simp
  obtain ⟨δ, hδ, H⟩ := hc _ (@dist_pos (SubspaceK 2 1) _ ⟨_, finrank_span_singleton hu⟩
    ⟨_, finrank_span_singleton hv⟩ |>.2 fun e => by
      obtain ⟨z, hz⟩ := Submodule.span_singleton_eq_span_singleton.1 (congrArg Subtype.val e)
      simpa [Units.smul_def] using congrFun hz 0)
  exact lt_irrefl _ (H 1 1 _ _ (by simpa) (fun v hv => by simpa) fun v hv => by simpa)

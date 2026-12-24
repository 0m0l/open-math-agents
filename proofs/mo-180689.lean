import OMAStatements.S_mo_180689

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180689.main) := by
  intro h
  obtain ⟨v, hv, -⟩ := h 0 1 0 0 0 ⟨0, by simp [OMA.S_mo_180689.feasible], fun y _ => by simp⟩
  have hx : v - 1 = v := hv.2 (x₁ := v - 1) (by simp [OMA.S_mo_180689.feasible]) (x₂ := v + 1)
    (by simp [OMA.S_mo_180689.feasible]) (by
      convert midpoint_mem_openSegment (𝕜 := ℝ) (v - 1) (v + 1) using 1
      rw [midpoint_eq_smul_add]; ext i; simp; ring)
  have := congrFun hx 0
  simp at this

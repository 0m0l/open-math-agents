import OMAStatements.S_mo_184588

theorem OMA.solution : type_of% @OMA.S_mo_184588.main := by
  intro E _ _ x ε hε
  refine ⟨min (ε/2) (1/(‖x‖+1)), lt_min (by linarith) (by positivity), ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_min (by linarith) (by positivity))]
    calc min (ε/2) (1/(‖x‖+1)) * ‖x‖ ≤ 1/(‖x‖+1) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ ≤ 1 := by
          rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith

import OMAStatements.S_mo_279679

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hr hs
  apply le_min
  · calc _ ≤ ‖x‖ * ‖g‖ := real_inner_le_norm x g
      _ ≤ r * ‖g‖ := by gcongr
  · have h1 : inner ℝ x g = inner ℝ c g + inner ℝ (x - c) g := by
      rw [← inner_add_left]; simp
    rw [h1]
    have := real_inner_le_norm (x - c) g
    have h2 : ‖x - c‖ * ‖g‖ ≤ s * ‖g‖ := by gcongr
    linarith

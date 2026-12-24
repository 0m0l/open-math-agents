import OMAStatements.S_mo_261343

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by
  intro a₀ a₁ r ha
  have hpos : 0 < |a₁| := abs_pos.mpr ha
  constructor
  · rintro ⟨x, hx, hax⟩
    have : a₀ = -(a₁ * x) := by linarith
    rw [this, abs_neg, abs_mul]
    nlinarith [abs_nonneg x]
  · intro h
    refine ⟨-a₀ / a₁, ?_, by field_simp; ring⟩
    rw [abs_div, abs_neg, div_lt_iff₀ hpos]
    linarith

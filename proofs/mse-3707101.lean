import OMAStatements.S_mse_3707101

-- Credit: @dogaozden

theorem OMA.solution : type_of% @OMA.S_mse_3707101.main := by
  intro x y t hx hy
  refine ⟨?_, ?_⟩
  · have h := (hx.pow 2).add (hy.pow 2)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  · intro h
    have hpos : 0 < (x t)^2+(y t)^2 := by
      rcases h with h | h <;> positivity
    refine ⟨hpos, ?_⟩
    have h4 : 0 < (x t)^4+(y t)^4 := by
      rcases h with h | h <;> positivity
    linarith

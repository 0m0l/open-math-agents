import OMAStatements.S_mo_185665

theorem OMA.solution : type_of% @OMA.S_mo_185665.main := by
  intro k
  refine ⟨fun r hr => ?_, ?_⟩
  · rw [show deriv (fun x : ℝ => x ^ 2 + k) = (2 * ·) by ext; simp]
    simp
    field_simp; simp
  · have := (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := k)).div_atTop (Filter.tendsto_pow_atTop two_ne_zero))
    simp only [add_zero] at this
    exact this.congr' ((Filter.eventually_ne_atTop 0).mono fun r hr => by simp [add_div, hr])

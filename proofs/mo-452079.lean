import OMAStatements.S_mo_452079

theorem OMA.solution : type_of% @OMA.S_mo_452079.main := by
  intro a z haz
  have hne : z - a ≠ 0 := by linarith
  refine ⟨by simp, fun t => ?_, ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ => (a - z) * t) (a - z) t := by
      simpa using (hasDerivAt_id t).const_mul (a - z)
    have h2 := (h1.exp.const_sub 1).div_const (z - a)
    have e : Real.exp (-z * t) * Real.exp (a * t) = -(Real.exp ((a - z) * t) * (a - z)) / (z - a) := by
      rw [← Real.exp_add]
      field_simp
      ring_nf
    rw [e]
    exact h2
  · have h1 : Filter.Tendsto (fun t : ℝ => (a - z) * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    have h2 := (Real.tendsto_exp_atBot.comp h1)
    have h3 := ((h2.const_sub 1).div_const (z - a))
    simpa using h3

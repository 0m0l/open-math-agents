import OMAStatements.S_mo_447122

/-!
Source: https://mathoverflow.net/questions/447122
Credit: @Kay0k1

Local scalar regularization of a logarithmic pole with smooth positive background: log(u+e) decreases to log u off the pole and the radial Levi coefficient stays above the background. No global gluing or singular-space current theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_447122.main := by
  intro u c hu hc
  constructor
  · have h : ContinuousAt (fun e : ℝ => Real.log (u+e)) 0 :=
      (continuousAt_const.add continuousAt_id).log (by simpa using hu.ne')
    simpa using h.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  · intro e he
    refine ⟨fun d hd hde => Real.log_lt_log (by positivity) (by linarith), ?_, by
      exact lt_add_of_pos_right _ (by positivity)⟩
    have h := (hasDerivAt_id' u).div ((hasDerivAt_id' u).add_const e) (by positivity)
    have hh := ((hasDerivAt_id' u).const_mul c).add h
    simp only [one_mul, mul_one, add_sub_cancel_left] at hh
    exact hh

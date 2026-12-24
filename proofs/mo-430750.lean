import OMAStatements.S_mo_430750

-- Problem: Definition of the category QMet of metric spaces and quasi-isometries
-- Upstream: formal-conjectures statements/mo-430750.lean:0 (declaration OMA.S_mo_430750.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  refine ⟨?_, ?_⟩
  · intro W X Y _ _ f g h ⟨_, A, B, hA, hB, hh⟩ ⟨C, hC⟩
    refine ⟨A * C + B, fun x => ?_⟩
    have h1 := hh (f x) (g x)
    have h2 := hC x
    simp only [Function.comp] at h2
    nlinarith
  · refine ⟨id, fun _ => 0, fun _ => 0, ⟨1, 0, le_rfl, le_rfl, by simp⟩,
      ⟨1, 0, le_rfl, le_rfl, by simp⟩, ⟨1, 0, le_rfl, le_rfl, by simp⟩, ⟨0, by simp⟩, ?_⟩
    rintro ⟨C, hC⟩
    have := hC (|C| + 1)
    simp only [id, dist_zero_right, Real.norm_eq_abs] at this
    rw [abs_of_nonneg (by positivity)] at this
    linarith [le_abs_self C]

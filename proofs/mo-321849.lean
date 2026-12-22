import OMAStatements.S_mo_321849

-- Problem: mo-321849
-- Upstream: formal-conjectures statements/mo-321849.lean (declaration OMA.S_mo_321849.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. X^2 does not divide X (degree), but X^2 lies in the ideal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_321849.main := by
  dsimp only
  refine ⟨fun h => ?_, ?_⟩
  · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    have := Polynomial.natDegree_le_of_dvd h Polynomial.X_ne_zero
    simp at this
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl

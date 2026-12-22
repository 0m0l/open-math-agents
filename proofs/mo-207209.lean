import OMAStatements.S_mo_207209

-- Problem: mo-207209
-- Upstream: formal-conjectures statements/mo-207209.lean (declaration OMA.S_mo_207209.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. exp > 0 gives the zero set; product rule, and the f - c term vanishes at x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_207209.main := by
  intro f g c x a b hf hg hfx ha
  refine ⟨fun z => ⟨fun h => ?_, fun h => by rw [h]; ring⟩, ?_,
    mul_ne_zero ha (Real.exp_pos _).ne'⟩
  · have : (f z - c) * Real.exp (g z) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact absurd h' (Real.exp_pos _).ne'
  · exact (((hf.sub_const c).mul hg.exp).const_add c).congr_deriv (by rw [hfx]; ring)

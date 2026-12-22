import OMAStatements.S_mo_220359

-- Problem: mo-220359
-- Upstream: formal-conjectures statements/mo-220359.lean (declaration OMA.S_mo_220359.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (v/u).im = (u.re v.im - u.im v.re)/|u|^2; conversely that cross term for v = u tau is |u|^2 tau.im.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220359.main := by
  refine ⟨fun u v h => ?_, fun u τ hu hτ => ⟨?_, mul_div_cancel_left₀ τ hu⟩⟩
  · have hu : u ≠ 0 := by
      rintro rfl
      simp at h
    refine ⟨hu, ?_, by field_simp⟩
    rw [Complex.div_im, ← sub_div]
    apply div_pos _ (Complex.normSq_pos.mpr hu)
    linarith
  · simp only [Complex.mul_im, Complex.mul_re]
    have h := Complex.normSq_pos.mpr hu
    rw [Complex.normSq_apply] at h
    nlinarith [mul_pos h hτ]

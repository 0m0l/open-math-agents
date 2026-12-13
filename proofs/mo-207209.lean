import OMAStatements.S_mo_207209
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_207209.main := by
  intro f g c x a b hf hg hfx ha
  refine ⟨fun z => ?_, ?_, mul_ne_zero ha (Real.exp_pos _).ne'⟩
  · constructor
    · intro h
      have h1 : (f z - c) * Real.exp (g z) = 0 := by linarith
      have h2 := (mul_eq_zero.mp h1).resolve_right (Real.exp_pos _).ne'
      linarith
    · intro h
      rw [h]
      ring
  · have := ((hf.sub_const c).mul hg.exp).const_add c
    exact this.congr_deriv (by rw [hfx]; ring)

import OMAStatements.S_mo_376903
import Mathlib
-- Credit: @pankajarm

open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_376903.main := by
  refine ⟨Real.exp, Real.contDiff_exp, fun x => by simp [Real.exp_ne_zero],
    fun ⟨x, hx⟩ => Real.exp_ne_zero x hx, fun ε hε => ?_⟩
  refine ⟨fun x => Real.exp x - ε / 2, Real.contDiff_exp.sub contDiff_const, ?_,
    ⟨ε / 2, by linarith, by linarith, fun x => ?_⟩, ⟨Real.log (ε / 2), ?_⟩, ?_⟩
  · intro x
    rw [deriv_sub_const, Real.deriv_exp]
    exact Real.exp_ne_zero x
  · rw [Real.dist_eq]; rw [show Real.exp x - (Real.exp x - ε / 2) = ε / 2 by ring]
    exact abs_of_pos (by linarith)
  · simp [Real.exp_log (by linarith : (0:ℝ) < ε / 2)]
  · rintro ⟨e⟩
    obtain ⟨y, hy⟩ := e.symm ⟨Real.log (ε / 2), by simp [Real.exp_log (by linarith : (0:ℝ) < ε / 2)]⟩
    exact Real.exp_ne_zero y hy

import OMAStatements.S_mo_7106
import Mathlib
open Complex

theorem OMA.solution : type_of% @OMA.S_mo_7106.main := by
  have l w := isCoveringMapOn_exp.isLocalHomeomorphOn w w.exp_ne_zero
  refine ⟨l, fun w => ?_, fun w => ⟨w + 2 * Real.pi * I, by simp [Real.pi_ne_zero], exp_periodic w⟩⟩
  obtain ⟨e, h, i⟩ := l w
  rw [i]
  refine ⟨_, e.symm, e.open_target, e.map_source h, e.left_inv h, fun z => e.right_inv, fun z j => ?_⟩
  have n := (e.symm z).exp_ne_zero
  have d := hasDerivAt_exp (e.symm z)
  rw [i, e.right_inv j] at n d
  have := e.hasDerivAt_symm j n d
  exact ⟨this, by simp [this.deriv, n]⟩

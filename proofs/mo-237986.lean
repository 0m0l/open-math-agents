import OMAStatements.S_mo_237986
import Mathlib

open OMA.S_mo_237986

lemma leftD : deriv L = fun x => Real.exp (2*x) := by
  funext x
  unfold L
  rw [(((hasDerivAt_const_mul (x := x) (2:ℝ)).exp).div_const 2).deriv]
  ring

lemma rightD : deriv R = fun x => Real.exp (-2*x) := by
  funext x
  unfold R
  rw [(((((hasDerivAt_const_mul (x := x) (-2:ℝ)).exp).div_const 2).const_sub 1)).deriv]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_237986.main := by
  intro x
  rw [leftD, rightD]
  simp only [(hasDerivAt_const_mul (2:ℝ)).exp.deriv, (hasDerivAt_const_mul (-2:ℝ)).exp.deriv, L, R]
  norm_num <;> constructor <;> ring

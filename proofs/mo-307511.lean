import OMAStatements.S_mo_307511
import Mathlib
open OMA.S_mo_307511
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307511.main) := by
  intro h
  have := h (.id _) 1 continuous_const (by simp [equator, Circle.coe_exp]; exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp) (by simp; exact contDiff_const)
  have d (t : ℝ) := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp.deriv
  simp at d
  simp [chernNumber, equator, Circle.coe_exp, d, Complex.exp_ne_zero, Real.pi_ne_zero] at this

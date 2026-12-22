import OMAStatements.S_mo_89044
import Mathlib

private lemma firstD (a : ℝ) : deriv (fun x : ℝ => a / Real.cosh x) = fun x => (0 * Real.cosh x - a * Real.sinh x) / Real.cosh x ^ 2 := by
  funext x
  exact ((hasDerivAt_const x a).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').deriv

private lemma secondD (a : ℝ) : deriv (deriv (fun x : ℝ => a / Real.cosh x)) 0 = -a := by
  rw [firstD]
  have h := ((((Real.hasDerivAt_cosh 0).const_mul 0).sub ((Real.hasDerivAt_sinh 0).const_mul a)).div ((Real.hasDerivAt_cosh 0).pow 2) (by simp)).deriv
  simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_89044.main := by
  dsimp only
  rw [secondD]
  simp only [Real.cosh_zero, div_one]
  intro h
  field_simp at h
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

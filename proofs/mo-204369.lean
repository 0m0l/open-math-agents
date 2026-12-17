import OMAStatements.S_mo_204369
import Mathlib

open MeasureTheory OMA.S_mo_204369

private lemma value (s : ℝ) : gaussianLaplace s = Real.sqrt Real.pi * Real.exp (s^2/4) := by
  unfold gaussianLaplace
  have e (t : ℝ) : -t^2 - s*t = -(t+s/2)^2 + s^2/4 := by ring
  simp_rw [e, Real.exp_add]
  rw [integral_mul_const, integral_add_right_eq_self (fun y : ℝ => Real.exp (-y^2))]
  congr 1
  simpa using integral_gaussian (1 : ℝ)

theorem OMA.solution : type_of% @OMA.S_mo_204369.main := by
  refine ⟨value, ?_⟩
  have L : (fun x => Real.log (gaussianLaplace x)) = fun x : ℝ => Real.log (Real.sqrt Real.pi) + x^2/4 := by
    funext x
    rw [value, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  rw [L]
  have D : deriv (fun x : ℝ => Real.log (Real.sqrt Real.pi) + x^2/4) = fun x => x/2 := by
    funext x
    simp [gaussianLaplace, L] at *; field_simp
    ring
  rw [D]
  have E : deriv (fun x : ℝ => x/2) = fun _ => 1/2 := by
    funext x
    exact ((hasDerivAt_id x).div_const 2).deriv
  rw [E]
  have Z : deriv (fun _ : ℝ => (1/2 : ℝ)) = fun _ => 0 := by
    funext x
    simp
  rw [Z]
  constructor
  · intro s
    rfl
  · intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; funext x; simp

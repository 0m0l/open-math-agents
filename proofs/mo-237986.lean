import OMAStatements.S_mo_237986

open OMA.S_mo_237986

theorem OMA.solution : type_of% @OMA.S_mo_237986.main := by
  intro x
  have hL : deriv L = fun x => Real.exp (2*x) := by
    funext x
    change deriv (fun y : ℝ => Real.exp (2*y)/2) x = _
    simp (disch := fun_prop) [deriv_exp]
  have hR : deriv R = fun x => Real.exp (-2*x) := by
    funext x
    change deriv (fun y : ℝ => 1-Real.exp (-2*y)/2) x = _
    simp (disch := fun_prop) [deriv_fun_sub, deriv_exp]
    ring
  rw [hL, hR]
  simp (disch := fun_prop) [L, R, deriv_exp]
  <;> try ring
  <;> tauto
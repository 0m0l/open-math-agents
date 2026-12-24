import OMAStatements.S_mo_467019
import Mathlib

open OMA.S_mo_467019 in
theorem OMA.solution : type_of% @OMA.S_mo_467019.main := by
  have h1 : deriv u = fun x => 2 * x * Real.exp (x^2) := by
    funext x
    have : HasDerivAt u (Real.exp (x^2) * (2 * x)) x := by
      have := (hasDerivAt_pow 2 x).exp
      exact this.congr_deriv (by simp)
    rw [this.deriv]; ring
  have h2 : deriv (deriv u) = fun x => (2 + 4 * x^2) * Real.exp (x^2) := by
    funext x
    rw [h1]
    have h3 : HasDerivAt (fun x : ℝ => 2 * x * Real.exp (x^2))
        (2 * Real.exp (x^2) + 2 * x * (Real.exp (x^2) * (2 * x))) x := by
      have a := ((hasDerivAt_id x).const_mul 2)
      have b := (hasDerivAt_pow 2 x).exp
      exact (a.mul b).congr_deriv (by simp)
    rw [h3.deriv]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Real.contDiff_exp.comp (contDiff_id.pow 2))
  · fun_prop
  · intro x; rw [h2]; simp only [u]; ring
  · rintro ⟨c, hc⟩
    have e0 := hc 0
    have e1 := hc 1
    rw [h2] at e0 e1
    simp [u] at e0 e1
    have p := Real.exp_pos 1
    nlinarith

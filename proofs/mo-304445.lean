import OMAStatements.S_mo_304445
import Mathlib

/-!
The statement is false. By the chain rule, the derivative of `s ↦ 2 ζ(2s)` at `0` is
`4 ζ'(0) = -2 log(2π)` (Mathlib's `deriv_riemannZeta_zero`), so the left side equals
`exp(2 log(2π)) = (2π)^2`, which is not `2π` since `π > 3`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304445.main) := by
  intro h
  have hz : HasDerivAt riemannZeta (deriv riemannZeta (2 * (0:ℂ))) (2 * (0:ℂ)) :=
    (differentiableAt_riemannZeta (by norm_num)).hasDerivAt
  have h2 : HasDerivAt (fun s : ℂ => 2 * s) 2 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).const_mul (2:ℂ)
  have hd : HasDerivAt (fun s : ℂ => 2 * riemannZeta (2 * s))
      (2 * (deriv riemannZeta (2 * (0:ℂ)) * 2)) 0 :=
    (hz.comp 0 h2).const_mul 2
  rw [hd.deriv, mul_zero, deriv_riemannZeta_zero] at h
  have hne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  have e : -(2 * (-Complex.log (2 * Real.pi) / 2 * 2))
      = Complex.log (2 * Real.pi) + Complex.log (2 * Real.pi) := by ring
  rw [e, Complex.exp_add, Complex.exp_log hne] at h
  have h' : (2 * Real.pi) * (2 * Real.pi) = 2 * Real.pi := by exact_mod_cast h
  nlinarith [Real.pi_gt_three]

import OMAStatements.S_arxiv_2610_36841
import Mathlib

open OMA.S_arxiv_2610_36841

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_36841.main := by
  intro f h n r s ρ xk xl yk yl _ _ hf _
  have d1 : ∀ u, deriv (fun v => f u * v ^ 2 + h u) = fun v => f u * (2 * v) := by
    intro u; funext v
    have : HasDerivAt (fun v => f u * v ^ 2 + h u) (f u * (2 * v)) v := by
      have := ((hasDerivAt_pow 2 v).const_mul (f u)).add_const (h u)
      simpa using this
    exact this.deriv
  have d2 : ∀ u, deriv (fun v => f u * (2 * v)) = fun _ => f u * 2 := by
    intro u; funext v
    have : HasDerivAt (fun v => f u * (2 * v)) (f u * 2) v := by
      have := ((hasDerivAt_id v).const_mul 2).const_mul (f u)
      simpa using this
    exact this.deriv
  simp only [antisymmetricCoeff, d1, d2, deriv_const]
  have d3 : deriv (fun u => f u * (2 * s)) r = deriv f r * (2 * s) := by
    exact (hf.hasDerivAt.mul_const (2 * s)).deriv
  have d4 : deriv (fun u => f u * 2) r = deriv f r * 2 := by
    exact (hf.hasDerivAt.mul_const 2).deriv
  rw [d3, d4]
  ring

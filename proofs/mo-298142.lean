import OMAStatements.S_mo_298142
import Mathlib

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298142.main) := by
  intro h
  have h1 := h 1 (fun _ => 0) one_pos (fun a b _ => Subsingleton.elim a b) 1
  simp only [OMA.S_mo_298142.g, OMA.S_mo_298142.formula, OMA.S_mo_298142.partialG,
    OMA.S_mo_298142.G, Fin.prod_univ_one, Fin.sum_univ_one, map_sub, MvPolynomial.pderiv_X,
    map_zero, sub_zero, modByMonic_X, eval_one, derivative_X] at h1
  have h2 := congrArg (fun p : ℚ[X] => p.eval 0) h1
  simp at h2
  norm_num at h2

import OMAStatements.S_mo_323251
import Mathlib.Analysis.Calculus.Deriv.Add

open OMA.S_mo_323251

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323251.main) := by
  intro h
  have he := h id id differentiable_id rfl differentiable_id
    (by rw [deriv_id']; exact differentiable_const _)
    (by rw [deriv_id', deriv_const']; exact differentiable_const _)
  have h₂ : covDeriv2 id id = fun x => -x := by
    funext x
    unfold covDeriv2 covDeriv1
    simp [deriv_id']
  simp [covDeriv3, h₂, deriv_id', deriv_const'] at he

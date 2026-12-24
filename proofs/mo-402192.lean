-- Upstream: statements/mo-402192.lean (declaration OMA.S_mo_402192.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_402192
import Mathlib

open OMA.S_mo_402192

theorem OMA.solution : type_of% @OMA.S_mo_402192.main := by
  intro A B C _ _ _
  refine ⟨{ toFun := fun φ => AddMonoidHom.mk' (fun a => φ.comp (TensorProduct.mk ℤ A B a).toAddMonoidHom)
              (fun a a' => AddMonoidHom.ext fun b => by simp [TensorProduct.add_tmul])
            invFun := fun ψ => (TensorProduct.lift (LinearMap.mk₂ ℤ (fun a b => ψ a b)
              (fun a a' b => by simp) (fun c a b => by simp) (fun a b b' => by simp)
              (fun c a b => by simp))).toAddMonoidHom
            left_inv := fun φ => by
              refine AddMonoidHom.ext fun t => ?_
              refine TensorProduct.induction_on t (by simp) (fun a b => ?_) (fun x y hx hy => ?_)
              · simp
              · simp only [map_add] at hx hy ⊢; rw [hx, hy]
            right_inv := fun ψ => by
              refine AddMonoidHom.ext fun a => AddMonoidHom.ext fun b => ?_
              simp }, fun φ a b => ?_⟩
  simp

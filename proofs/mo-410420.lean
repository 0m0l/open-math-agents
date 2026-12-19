import OMAStatements.S_mo_410420
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410420.main := by
  intro Γ A B C
  refine ⟨{ toFun := fun d γ x y => d ⟨⟨γ, x⟩, y⟩
            invFun := fun e p => e p.1.1 p.1.2 p.2
            left_inv := fun d => rfl
            right_inv := fun e => rfl }, fun d γ x y => rfl, fun d => ?_⟩
  refine ⟨fun Δ σ c δ => d ⟨⟨σ δ, (c δ).1⟩, (c δ).2⟩, fun Δ σ a b δ => rfl, ?_⟩
  intro elim h
  funext Δ σ c δ
  exact h Δ σ (fun i => (c i).1) (fun i => (c i).2) δ

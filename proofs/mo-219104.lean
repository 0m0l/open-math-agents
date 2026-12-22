import OMAStatements.S_mo_219104
import Mathlib

namespace OMA.MO219104

open OMA.S_mo_219104

open OMA.S_mo_219104

open scoped TensorProduct

theorem main' : 
    ∀ (G k V W : Type) [Group G] [Field k]
      [AddCommGroup V] [Module k V] [Module.Finite k V]
      [AddCommGroup W] [Module k W] [Module.Finite k W]
      (ρ : G →* (V ≃ₗ[k] V)) (σ : G →* (W ≃ₗ[k] W)),
      (∀ g h : G, repChar ρ (h * g * h⁻¹) = repChar ρ g) ∧
      (∀ g : G,
        LinearMap.trace k (V × W) ((ρ g : V →ₗ[k] V).prodMap (σ g : W →ₗ[k] W)) =
          repChar ρ g + repChar σ g) ∧
      (∀ g : G,
        LinearMap.trace k (V ⊗[k] W)
          (TensorProduct.map (ρ g : V →ₗ[k] V) (σ g : W →ₗ[k] W)) =
          repChar ρ g * repChar σ g)
    := by
  intro G k V W _ _ _ _ _ _ _ _ ρ σ
  have hmul : ∀ a b : G, ((ρ (a * b) : V ≃ₗ[k] V) : V →ₗ[k] V)
      = ((ρ a : V ≃ₗ[k] V) : V →ₗ[k] V) * ((ρ b : V ≃ₗ[k] V) : V →ₗ[k] V) := by
    intro a b
    rw [map_mul]
    rfl
  have hone : ((ρ 1 : V ≃ₗ[k] V) : V →ₗ[k] V) = 1 := by
    rw [map_one]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro g h
    show LinearMap.trace k V ((ρ (h * g * h⁻¹) : V ≃ₗ[k] V) : V →ₗ[k] V)
      = LinearMap.trace k V ((ρ g : V ≃ₗ[k] V) : V →ₗ[k] V)
    rw [hmul, hmul, mul_assoc, LinearMap.trace_mul_comm, mul_assoc, ← hmul, inv_mul_cancel, hone,
      mul_one]
  · intro g
    rw [LinearMap.trace_prodMap']
    rfl
  · intro g
    rw [LinearMap.trace_tensorProduct']
    rfl

end OMA.MO219104

theorem OMA.solution : type_of% @OMA.S_mo_219104.main := by
  exact OMA.MO219104.main'

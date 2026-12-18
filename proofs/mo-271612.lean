import OMAStatements.S_mo_271612
import Mathlib

namespace OMA.MO271612

open OMA.S_mo_271612

open OMA.S_mo_271612

open Module
theorem main' : 
    ∀ (K V₀ V₁ V₂ V₃ V₄ : Type) [Field K]
      [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
      [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
      [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
      [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₃]
      [AddCommGroup V₄] [Module K V₄] [FiniteDimensional K V₄]
      (d₀ : V₀ →ₗ[K] V₁) (d₁ : V₁ →ₗ[K] V₂) (d₂ : V₂ →ₗ[K] V₃) (d₃ : V₃ →ₗ[K] V₄),
      Function.Injective d₀ → LinearMap.range d₀ = LinearMap.ker d₁ →
      LinearMap.range d₁ = LinearMap.ker d₂ → LinearMap.range d₂ = LinearMap.ker d₃ →
      Function.Surjective d₃ →
      finrank K V₀ = 6 → finrank K V₁ = 24 → finrank K V₂ = 36 → finrank K V₃ = 24 →
      finrank K V₄ = 6 →
        finrank K (LinearMap.ker d₁) = 6 ∧ finrank K (LinearMap.range d₁) = 18 ∧
          finrank K (LinearMap.range d₂) = 18
    := by
  intro K V₀ V₁ V₂ V₃ V₄ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d₀ d₁ d₂ _ h0 h01 h12 _ _ e0 e1 e2 _ _
  have a : finrank K (LinearMap.ker d₁) = 6 := by
    rw [← h01, LinearMap.finrank_range_of_inj h0, e0]
  have b := LinearMap.finrank_range_add_finrank_ker d₁
  have c := LinearMap.finrank_range_add_finrank_ker d₂
  rw [← h12] at c
  refine ⟨a, ?_, ?_⟩ <;> omega

end OMA.MO271612

theorem OMA.solution : type_of% @OMA.S_mo_271612.main := by
  exact OMA.MO271612.main'

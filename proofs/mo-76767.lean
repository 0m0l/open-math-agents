import OMAStatements.S_mo_76767
import Mathlib

namespace OMA.MO76767

open OMA.S_mo_76767

open OMA.S_mo_76767

theorem main' : 
    ∀ (K : Type) [Field K]
      (TX : Type) [AddCommGroup TX] [Module K TX] [Module.Finite K TX]
      (TY : Type) [AddCommGroup TY] [Module K TY] [Module.Finite K TY]
      (dπ : TX →ₗ[K] TY),
      ((∃ ds : TY →ₗ[K] TX, dπ ∘ₗ ds = LinearMap.id) →
        Function.Surjective dπ ∧
        Module.finrank K (LinearMap.ker dπ) + Module.finrank K TY = Module.finrank K TX ∧
        Module.finrank K (LinearMap.ker dπ) = Module.finrank K TX - Module.finrank K TY) ∧
      (Module.finrank K TX - Module.finrank K TY < Module.finrank K (LinearMap.ker dπ) →
        ¬ Function.Surjective dπ ∧ ¬ ∃ ds : TY →ₗ[K] TX, dπ ∘ₗ ds = LinearMap.id)
    := by
  intro K _ TX _ _ _ TY _ _ _ dπ
  have hrn := LinearMap.finrank_range_add_finrank_ker dπ
  have hsurj : Function.Surjective dπ →
      Module.finrank K (LinearMap.ker dπ) + Module.finrank K TY = Module.finrank K TX := by
    intro hs
    have hr : LinearMap.range dπ = ⊤ := LinearMap.range_eq_top.mpr hs
    rw [hr, finrank_top] at hrn
    omega
  have hinv : (∃ ds : TY →ₗ[K] TX, dπ ∘ₗ ds = LinearMap.id) → Function.Surjective dπ := by
    rintro ⟨ds, hds⟩ y
    have h := congrArg (fun f : TY →ₗ[K] TY => f y) hds
    exact ⟨ds y, h⟩
  constructor
  · intro h
    have hs := hinv h
    have h1 := hsurj hs
    exact ⟨hs, h1, by omega⟩
  · intro hlt
    have hns : ¬ Function.Surjective dπ := by
      intro hs
      have h1 := hsurj hs
      omega
    exact ⟨hns, fun h => hns (hinv h)⟩

end OMA.MO76767

theorem OMA.solution : type_of% @OMA.S_mo_76767.main := by
  exact OMA.MO76767.main'

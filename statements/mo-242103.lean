import Mathlib

/-!
# quasi-nilpotent part of a dual operator

Source: https://mathoverflow.net/questions/242103
Credit: @marcusbuffett
-/

namespace OMA.S_mo_242103

open scoped BigOperators

open Filter Set
open scoped Topology

def QuasiNilpotentFunctional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (φ : X →L[ℂ] ℂ) : Prop :=
  Tendsto (fun n : ℕ => ‖φ.comp (T ^ n)‖ ^ (1 / (n : ℝ))) atTop (𝓝 0)

theorem main : ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : X →L[ℂ] X),
    0 ∈ frontier (spectrum ℂ T) →
    (∀ μ ∈ frontier (spectrum ℂ T), Module.End.HasEigenvalue T.toLinearMap μ) →
    (∀ (μ : ℂ) (φ : X →L[ℂ] ℂ), φ.comp T = μ • φ → φ = 0) →
    IsConnected (spectrum ℂ T) → (spectrum ℂ T).Infinite →
    (∀ n : ℕ, Module.Finite ℂ (T ^ n).ker) →
    (∀ n : ℕ, Module.finrank ℂ (T ^ n).ker < Module.finrank ℂ (T ^ (n + 1)).ker) →
    Dense (⋃ n : ℕ, ((T ^ n).ker : Set X)) →
    (∀ x : X, Module.Finite ℂ
      (Submodule.span ℂ (range fun n : ℕ => (T ^ n) x)).topologicalClosure ∨
      (Submodule.span ℂ (range fun n : ℕ => (T ^ n) x)).topologicalClosure = ⊤) →
    (∀ u : ℕ → X, LinearIndependent ℂ u →
      (∀ n, ∃ μ, Module.End.HasEigenvector T.toLinearMap μ (u n)) →
      (Submodule.span ℂ (range u)).topologicalClosure = ⊤) →
    ¬ ∃ φ : X →L[ℂ] ℂ, φ ≠ 0 ∧ QuasiNilpotentFunctional T φ := by
  sorry

end OMA.S_mo_242103

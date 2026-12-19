import Mathlib

open Metric
open scoped ContDiff

namespace OMA.S_mo_292136

theorem main :
    ∀ K : Set ℂ, IsCompact K → K.Nonempty →
    K = (fun z => z / 3) '' K
      ∪ (fun z => 1 / 3 + (1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) * z / 3) '' K
      ∪ (fun z => 1 / 2 + (Real.sqrt 3 : ℂ) / 6 * Complex.I
          + (1 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I) * z / 3) '' K
      ∪ (fun z => 2 / 3 + z / 3) '' K →
    ∀ S : Set ℂ,
    S = K ∪ (fun z => 1 + (1 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I - 1) * z) '' K
      ∪ (fun z => (1 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I) * (1 - z)) '' K →
    ∀ U : Set ℂ,
    U = connectedComponentIn Sᶜ (1 / 2 - (Real.sqrt 3 : ℂ) / 6 * Complex.I) →
    ∃ ν μ : ℂ → ℂ,
      ContDiffOn ℝ ∞ ν (ball 0 1) ∧ ContDiffOn ℝ ∞ μ U ∧
      Set.MapsTo ν (ball 0 1) U ∧ Set.MapsTo μ U (ball 0 1) ∧
      Set.LeftInvOn μ ν (ball 0 1) ∧ Set.LeftInvOn ν μ U ∧
      (∀ F : ℂ → ℝ, ContDiff ℝ ∞ F → (∀ z ∉ U, ∀ n : ℕ, iteratedFDeriv ℝ n F z = 0) →
        ∃ G : ℂ → ℝ, ContDiff ℝ ∞ G ∧
          (∀ z ∉ ball (0 : ℂ) 1, ∀ n : ℕ, iteratedFDeriv ℝ n G z = 0) ∧
          ∀ z ∈ ball (0 : ℂ) 1, G z = F (ν z)) ∧
      ∀ G : ℂ → ℝ, ContDiff ℝ ∞ G → (∀ z ∉ ball (0 : ℂ) 1, ∀ n : ℕ, iteratedFDeriv ℝ n G z = 0) →
        ∃ F : ℂ → ℝ, ContDiff ℝ ∞ F ∧ (∀ z ∉ U, ∀ n : ℕ, iteratedFDeriv ℝ n F z = 0) ∧
          ∀ z ∈ U, F z = G (μ z) := by
  sorry

end OMA.S_mo_292136

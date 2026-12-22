import Mathlib

/- Source: https://mathoverflow.net/questions/327142 -/

namespace OMA.S_mo_327142

universe u

theorem main :
    ∀ (n : ℕ) (A B : Type u) [TopologicalSpace A] [TopologicalSpace B]
  [T2Space A] [T2Space B] [FirstCountableTopology B]
  [ChartedSpace (Fin n → ℝ) A] [ChartedSpace (Fin n → ℝ) B]
  (f : A → B), Continuous f → Function.Injective f →
  (∀ b : B, ∃ a : A, f a ∈ connectedComponent b) →
  (∀ (a : ℕ → A) (b : B),
    Filter.Tendsto (f ∘ a) Filter.atTop (nhds b) →
    ∃ (a₀ : A) (s : ℕ → ℕ), f a₀ = b ∧ StrictMono s ∧
      Filter.Tendsto (a ∘ s) Filter.atTop (nhds a₀)) →
  Function.Surjective f := by
  sorry

end OMA.S_mo_327142

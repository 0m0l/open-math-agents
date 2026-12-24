import Mathlib

/-!
# Error bounds for a Romberg-style improvement of a non-linear approximation

Source: https://mathoverflow.net/questions/464394
Credit: @marcusbuffett
-/

namespace OMA.S_mo_464394

open scoped BigOperators

/-- Fourth-order Romberg extrapolation from the values at step sizes h and h/2. -/
noncomputable def romberg {A : Type*} (approx : ℝ → A → ℝ) (h : ℝ) (x : A) : ℝ :=
  (4 / 3) * approx (h / 2) x - (1 / 3) * approx h x

/-- A bounded fourth-order remainder gives an explicit fourth-order estimate.
A uniform second-order estimate and pointwise expansions alone give no uniform
fourth-order estimate in terms of the same error functional. The counterexample
has two free parameters on its exact family, where the error functional vanishes. -/
theorem main :
    (∀ {A : Type*} (F : A → ℝ) (approx : ℝ → A → ℝ) (c : A → ℝ)
      (x : A) (h K : ℝ), 0 < h →
      (∀ s : ℝ, 0 < s → s ≤ h → |approx s x - F x - c x * s ^ 2| ≤ K * s ^ 4) →
      |romberg approx h x - F x| ≤ (5 / 12) * K * h ^ 4) ∧
    (∃ (F : (ℝ × ℝ × ℝ) → ℝ) (approx : ℝ → (ℝ × ℝ × ℝ) → ℝ)
      (G : (ℝ × ℝ × ℝ) → ℝ),
      (∀ x, G x = 0 ↔ x.1 = 0) ∧
      (∀ (x : ℝ × ℝ × ℝ) (h : ℝ), 0 < h → |approx h x - F x| ≤ h ^ 2 * |G x|) ∧
      (∀ x : ℝ × ℝ × ℝ, ∃ c₂ c₄ δ : ℝ, 0 < δ ∧
        ∀ h : ℝ, 0 < h → h < δ → approx h x = F x + c₂ * h ^ 2 + c₄ * h ^ 4) ∧
      ¬ ∃ K δ : ℝ, 0 < δ ∧ ∀ (x : ℝ × ℝ × ℝ) (h : ℝ), 0 < h → h < δ →
        |romberg approx h x - F x| ≤ K * h ^ 4 * |G x|) := by
  sorry

end OMA.S_mo_464394

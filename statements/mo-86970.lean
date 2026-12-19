import Mathlib

/-!
# Problem of moments. Some generalisation.

Source: https://mathoverflow.net/questions/86970
Credit: @marcusbuffett

The reconstruction data include the integrals at all positive parameters
and all moment orders. The positive orthant is taken with strictly positive
coordinates, the domain on which smoothness is required.
-/

open MeasureTheory Set

namespace OMA.S_mo_86970

def positiveOrthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i}

noncomputable def moment (n k : ℕ) (g : (Fin n → ℝ) → ℝ)
    (μ : Measure (positiveOrthant n)) (p : positiveOrthant n) : ℝ :=
  ∫ x : positiveOrthant n, let y := g (fun i => x.val i * p.val i)
    y ^ k * Real.exp (-y) ∂μ

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ g : (Fin n → ℝ) → ℝ,
      (∀ x ∈ positiveOrthant n, 0 < g x) →
      (∀ (t : ℝ), 0 < t → ∀ x ∈ positiveOrthant n, g (t • x) = t * g x) →
      ConcaveOn ℝ (positiveOrthant n) g → ContDiffOn ℝ (⊤ : ℕ∞) g (positiveOrthant n) →
      ∀ (μ ν : Measure (positiveOrthant n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        (∀ k : ℕ, ∀ p : positiveOrthant n, moment n k g μ p = moment n k g ν p) →
        μ = ν := by
  sorry

end OMA.S_mo_86970

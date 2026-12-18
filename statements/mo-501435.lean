import Mathlib

/-! Monge‒Ampère equation with gradient term and measure-valued right-hand side: Aleksandrov estimate and comparison principle.
Source: https://mathoverflow.net/questions/501435 -/
namespace OMA.S_mo_501435

open Set MeasureTheory

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Relative subgradient image of a test set. -/
def subgradImage {n : ℕ} (Ω : Set (Point n)) (u : Point n → ℝ)
    (E : Set (Point n)) : Set (Point n) :=
  {p | ∃ x ∈ E, ∀ y ∈ Ω, u x + inner ℝ p (y - x) ≤ u y}

/-- Comparison, with the measure inequality read by taking roots of densities
with respect to a common locally finite dominating measure. The gradient
term is weighted by the root of the Lebesgue density, so the comparison
agrees with the pointwise one for absolutely continuous Aleksandrov measures. -/
theorem main :
    ∀ (n : ℕ) (_ : 0 < n) (Ω : Set (Point n)) (_ : IsOpen Ω)
      (K : ℝ) (u v : Point n → ℝ),
      ConvexOn ℝ Ω u → ConvexOn ℝ Ω v →
      ContinuousOn u (closure Ω) → ContinuousOn v (closure Ω) →
      (∀ x ∈ frontier Ω, u x ≤ v x) →
      ∀ (μu μv m : Measure (Point n)),
      IsLocallyFiniteMeasure μu → IsLocallyFiniteMeasure μv →
      IsLocallyFiniteMeasure m →
      (∀ E ⊆ Ω, MeasurableSet E → μu E = volume (subgradImage Ω u E)) →
      (∀ E ⊆ Ω, MeasurableSet E → μv E = volume (subgradImage Ω v E)) →
      μu ≪ m → μv ≪ m → volume.restrict Ω ≪ m →
      (∀ᵐ x ∂m.restrict Ω,
        Real.rpow (μu.rnDeriv m x).toReal (1 / (n : ℝ)) -
          K * ‖gradient u x‖ * Real.rpow ((volume.restrict Ω).rnDeriv m x).toReal (1 / (n : ℝ)) ≥
        Real.rpow (μv.rnDeriv m x).toReal (1 / (n : ℝ)) -
          K * ‖gradient v x‖ * Real.rpow ((volume.restrict Ω).rnDeriv m x).toReal (1 / (n : ℝ))) →
      ∀ x ∈ Ω, u x ≤ v x := by sorry

end OMA.S_mo_501435

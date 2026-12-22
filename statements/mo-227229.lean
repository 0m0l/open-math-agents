import Mathlib

/-!
# Failure of fixed-phase normalization for an admissible radial potential

Source: https://mathoverflow.net/questions/227229/is-the-wave-function-a-smooth-function-of-the-potential

The charge limits in the question do not by themselves guarantee that the
normalized wave is defined. The example uses the equation as printed, with
angular momentum zero and positive energy one. It excludes a unit sinusoidal
asymptote of every positive frequency, including the natural free frequency.
-/

open Filter Set
open scoped Topology

namespace OMA.S_mo_227229

noncomputable def screenedPotential (Z : ℝ → ℝ) (d r : ℝ) :=
  -Z r / r + 1 / r - Real.exp (-r / d) / r

theorem main :
    ∃ Z : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) Z (Ioi 0) ∧ Tendsto Z (𝓝[>] (0 : ℝ)) (𝓝 2) ∧ Tendsto Z atTop (𝓝 1) ∧
      (∀ d > 0, ∀ r > 0, screenedPotential Z d r < 0) ∧
      ∀ u : ℝ → ℝ, (∀ r > 0, DifferentiableAt ℝ u r ∧
        HasDerivAt (deriv u) ((screenedPotential Z 1 r - 1) * u r) r) →
        ∀ k > 0, ∀ δ, ¬ Tendsto (fun r => u r - Real.sin (k * r + δ)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_227229

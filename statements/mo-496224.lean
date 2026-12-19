import Mathlib

/-!
# The time derivative in a quasi-static limit on a moving domain

Source: https://mathoverflow.net/questions/496224

This addresses the second question, about obtaining the moving-domain Poisson
problem from the heat equation by letting the unscaled time derivative tend to
zero. In every positive dimension, take the smoothly expanding balls of radius
sqrt(1+t), on the time interval [0,1], with zero boundary data and unit forcing.
The exact heat solutions with heat capacity ε converge uniformly to a Poisson
profile as ε tends to zero, while their unscaled time derivatives are bounded
below by a positive number on a common interior line. In fact any smooth trace
on this line that is close to the Poisson trace at both endpoint times has
a positive time derivative somewhere. Thus one cannot generally use vanishing
of the unscaled time derivative as the justification for the quasi-static limit.
-/

namespace OMA.S_mo_496224

open scoped ContDiff Laplacian
open Set

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main : ∀ n : ℕ, 0 < n →
    ∃ U : ℝ → ℝ → Space n → ℝ,
      (∀ ε, ContDiff ℝ ∞ (Function.uncurry (U ε))) ∧
      (∀ ε : ℝ, 0 ≤ ε → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Space n,
        ‖x‖ ^ 2 < 1 + t →
          ε * deriv (fun s => U ε s x) t - (Δ (U ε t)) x = 1) ∧
      (∀ ε : ℝ, 0 ≤ ε → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Space n,
        ‖x‖ ^ 2 = 1 + t → U ε t x = 0) ∧
      (∀ ε ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Space n,
        ‖x‖ ^ 2 ≤ 1 + t → |U ε t x - U 0 t x| ≤ ε) ∧
      (∀ ε ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (2 * (n : ℝ) + 1)⁻¹ ≤ deriv (fun s => U ε s 0) t) ∧
      (∀ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) → DifferentiableOn ℝ v (Ioo 0 1) →
        |v 0 - U 0 0 0| ≤ (8 * (n : ℝ))⁻¹ → |v 1 - U 0 1 0| ≤ (8 * (n : ℝ))⁻¹ →
        ∃ t ∈ Ioo (0 : ℝ) 1, (4 * (n : ℝ))⁻¹ ≤ deriv v t) := by
  sorry

end OMA.S_mo_496224

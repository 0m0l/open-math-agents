import Mathlib

/-!
# The wrong-sign spectral problem on the Poincaré disk
Source: https://mathoverflow.net/questions/427459

The asker considers the Poincaré disk `D` with the metric `g = 4|dz|^2/(1-|z|^2)^2` of
curvature `-1`, whose Laplace-Beltrami operator is `Δ_g = ((1-|z|^2)^2/4) (∂_x^2 + ∂_y^2)`
and whose Riemannian volume is `4/(1-|z|^2)^2 dx dy`, and the equation `Δ_g f = μ^2 f + κ`
with `μ` real. They believe that for `κ = 0` there is no (nonzero) `L^2` solution and that the
solution is unique (asking whether this is correct), and they ask what happens for functions
that are not `L^2`.

The theorem proves, for every real `μ` (including `μ = 0`) and every right-hand side `κ`:
1. Uniqueness in `L^2(D, dvol_g)`: two `C^2` solutions on `D` that are both square integrable
   for the hyperbolic volume agree on `D`. In particular for `κ = 0` the only `L^2` solution is
   `0`. This confirms the asker's belief (uniqueness part; existence of an `L^2` solution for
   `κ ∈ L^2` is not part of the statement).
2. Beyond `L^2` uniqueness fails for every `μ` and every `κ`: there is a nonzero smooth function
   `h` on `D` with `Δ_g h = μ^2 h` (explicitly `h = P^s`, where `P(z) = (1-|z|^2)/|1-z|^2` is the
   Poisson kernel at the boundary point `1` and `s(s-1) = μ^2`), `h` is not in `L^2(D, dvol_g)`,
   and adding any multiple of `h` to a solution gives another solution. So the problem has no
   well-defined solution operator (resolvent) on functions without a growth condition.

The operator below uses Mathlib's Euclidean Laplacian on `ℂ = ℝ^2`, and the measure is the
Lebesgue measure on `D` with density `4/(1-|z|^2)^2`.
-/

namespace OMA.S_mo_427459

open MeasureTheory
open scoped ContDiff

/-- The Poincaré disk. -/
def D : Set ℂ := Metric.ball 0 1

/-- The Laplace-Beltrami operator of the Poincaré metric `4|dz|^2/(1-|z|^2)^2`. -/
noncomputable def hypLap (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1 - ‖z‖ ^ 2) ^ 2 / 4 * Laplacian.laplacian f z

/-- The Riemannian volume measure of the Poincaré metric, carried by `D`. -/
noncomputable def hypVol : Measure ℂ :=
  (volume.restrict D).withDensity (fun z => ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2))

theorem main : ∀ (μ : ℝ) (κ : ℂ → ℝ),
    (∀ f₁ f₂ : ℂ → ℝ, ContDiffOn ℝ 2 f₁ D → ContDiffOn ℝ 2 f₂ D →
      MemLp f₁ 2 hypVol → MemLp f₂ 2 hypVol →
      (∀ z ∈ D, hypLap f₁ z = μ ^ 2 * f₁ z + κ z) →
      (∀ z ∈ D, hypLap f₂ z = μ ^ 2 * f₂ z + κ z) → ∀ z ∈ D, f₁ z = f₂ z) ∧
    (∃ h : ℂ → ℝ, ContDiffOn ℝ ∞ h D ∧ (∃ z ∈ D, h z ≠ 0) ∧ ¬ MemLp h 2 hypVol ∧
      (∀ z ∈ D, hypLap h z = μ ^ 2 * h z) ∧
      ∀ f : ℂ → ℝ, ContDiffOn ℝ 2 f D → (∀ z ∈ D, hypLap f z = μ ^ 2 * f z + κ z) →
        ∀ t : ℝ, ∀ z ∈ D, hypLap (fun w => f w + t * h w) z = μ ^ 2 * (f z + t * h z) + κ z) := by
  sorry

end OMA.S_mo_427459

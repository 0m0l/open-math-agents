import Mathlib

/-!
# Quadratic characteristic and constancy

Source: https://mathoverflow.net/questions/237843
Credit: @bufoproover

Let `P` and `Q = Q(θ)` be probability measures on a filtered measurable space,
at a fixed real parameter `θ`. Time ranges over the nonnegative reals. For
every `t > 0`, the restriction `Qₜ` to `𝓕ₜ` is absolutely continuous with
respect to `Pₜ`, with Radon–Nikodym derivative
`exp (θ Aₜ − κ(θ) Sₜ)`, where the equality is `Pₜ`-almost everywhere.

The real-valued clock `S` has continuous nondecreasing paths, starts at zero,
and tends to infinity `Q`-almost surely. The real-valued process `A` has
càdlàg paths: it is right-continuous at every time and has a finite left limit
at each positive time. For a nonnegative level `u`, set
`σᵤ = inf {t ≥ 0 : Sₜ > u}` pathwise, with the infimum of the empty set taken
to be infinity. The clock divergence makes these times finite almost surely,
so the arbitrary value used by `stoppedValue` at an infinite time is immaterial.

Suppose the score `Mₜ = Aₜ − κ′(θ) Sₜ` is a square-integrable, mean-zero
martingale under `Q`, with predictable quadratic characteristic `κ″(θ) Sₜ`.
Here the characteristic is expressed by requiring `Mₜ² − κ″(θ) Sₜ` to be a
martingale as well. The question is whether `Aₜ = A_{σ_{Sₜ}}` even when the
clock is not strictly increasing, including both endpoints of its flat
intervals. The affirmative statement requires one `Q`-almost sure event on
which the equality holds simultaneously for every `t ≥ 0`.
-/

namespace OMA.S_mo_237843

open MeasureTheory Filter
open scoped NNReal

variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem main :
    ∀ (𝓕 : Filtration ℝ≥0 m) (P Q : Measure Ω)
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      (θ : ℝ) (κ : ℝ → ℝ) (κ₁ κ₂ : ℝ) (A S : ℝ≥0 → Ω → ℝ),
      HasDerivAt κ κ₁ θ →
      HasDerivAt (deriv κ) κ₂ θ →
      (∀ t : ℝ≥0, 0 < t →
        let Pₜ := P.trim (𝓕.le t)
        let Qₜ := Q.trim (𝓕.le t)
        Qₜ.AbsolutelyContinuous Pₜ ∧
          (∀ᵐ ω ∂Pₜ, Qₜ.rnDeriv Pₜ ω =
            ENNReal.ofReal (Real.exp (θ * A t ω - κ θ * S t ω)))) →
      (∀ ω, Continuous (fun t => S t ω) ∧
        Monotone (fun t => S t ω) ∧ S 0 ω = 0) →
      (∀ᵐ ω ∂Q, Tendsto (fun t => S t ω) atTop atTop) →
      (∀ ω (t : ℝ≥0), ContinuousWithinAt (fun s => A s ω) (Set.Ici t) t) →
      (∀ ω (t : ℝ≥0), 0 < t → ∃ a : ℝ,
        Tendsto (fun s => A s ω) (nhdsWithin t (Set.Iio t)) (nhds a)) →
      let M : ℝ≥0 → Ω → ℝ := fun t ω => A t ω - κ₁ * S t ω
      Martingale M 𝓕 Q →
      (∀ t, Integrable (fun ω => M t ω ^ (2 : ℕ)) Q) →
      (∀ t, (∫ ω, M t ω ∂Q) = 0) →
      Martingale (fun t ω => M t ω ^ (2 : ℕ) - κ₂ * S t ω) 𝓕 Q →
      ∀ᵐ ω ∂Q, ∀ t : ℝ≥0,
        A t ω = stoppedValue A (hittingAfter S (Set.Ioi (S t ω)) 0) ω := by
  sorry

end OMA.S_mo_237843

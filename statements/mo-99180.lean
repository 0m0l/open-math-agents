import Mathlib

/-!
# The ergodic theorem and Lorentz norms

Source: https://mathoverflow.net/questions/99180/the-ergodic-theorem-and-lorentz-norms
Credit: @bufoproover

Let d be a positive integer and let (Ω, μ) be a probability space with a
jointly measurable, ergodic, measure-preserving action τ of the additive group
ℝᵈ. Here ℝᵈ has its Euclidean metric and Lebesgue measure. Ergodicity means
that every null-measurable set invariant almost everywhere under each τ_y
is null or conull.

For a real-valued f in L¹(Ω), put f̂(y, ω) = f(τ_y ω). The pointwise ergodic
theorem gives convergence of ball averages and hence the corresponding
normalized Lᵖ norm convergence for f in Lᵖ, p ≥ 1. Does the analogous
convergence hold for the Lorentz norm L^{d,1}?

On a finite measure space (X, ν), the Lorentz functional of g : X → ℝ is
d times the integral, over real t in [0, ∞) with Lebesgue measure, of
ν({x : |g(x)| ≥ t})^(1/d). The integral and the limit are taken in the extended
nonnegative reals, without adding a finiteness hypothesis on the Lorentz
functional of f. For a positive real radius R, B_R is the open ball centered
at 0, and the functional on B_R uses Lebesgue measure restricted to that ball.

The proposed identity is that for μ-almost every ω, as R tends to infinity
through real radii, R⁻¹ times the Lorentz functional of f̂(·, ω) on B_R
converges to c_d times the Lorentz functional of f on Ω. The statement retains
the source's c_d = |B_1|, the volume of the unit ball, rather than replacing it
with |B_1|^(1/d).
-/

namespace OMA.S_mo_99180

open MeasureTheory Filter
open scoped ENNReal

noncomputable def lorentzNorm (d : ℕ) {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (g : X → ℝ) : ℝ≥0∞ :=
  (d : ℝ≥0∞) *
    (∫⁻ t in Set.Ici (0 : ℝ), (ν {x | t ≤ |g x|}) ^ (1 / (d : ℝ)))

theorem main :
    ∀ (d : ℕ), 0 < d →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      [AddAction (EuclideanSpace ℝ (Fin d)) Ω],
      Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω => p.1 +ᵥ p.2) →
      (∀ y : EuclideanSpace ℝ (Fin d), MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ) →
      ErgodicVAdd (EuclideanSpace ℝ (Fin d)) Ω μ →
      ∀ f : Ω → ℝ, Integrable f μ →
        ∀ᵐ ω ∂μ,
          Tendsto
            (fun R : ℝ =>
              ENNReal.ofReal (R⁻¹) *
                lorentzNorm d
                  (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))
                  (fun y => f (y +ᵥ ω)))
            atTop
            (nhds (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
              lorentzNorm d μ f)) := by
  sorry

end OMA.S_mo_99180

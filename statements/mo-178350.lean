import Mathlib

/-!
# Almost sure transversality of smooth random maps

Source: https://mathoverflow.net/questions/178350 (Liviu Nicolaescu, 2014-08-12; CC BY-SA).
Credit: @Toolbloxindex

For positive integers $N\geq n$, let $\bu$ be a Gaussian random map
$\bR^N\to\bR^n$ whose sample maps are almost surely smooth and whose
evaluation at each point has nondegenerate covariance.
“I claim that under the above assumptions one can conclude that $0\in\bR^n$ is almost surely a regular value of $\bu$.”

Conventions: The dimensions are positive natural numbers and the real Euclidean spaces are
indexed by `Fin N` and `Fin n`. The process is represented by measurable point evaluations
on an arbitrary probability space. `IsGaussianProcess` requires joint Gaussian laws for finite
sets of evaluations and allows arbitrary means. Almost sure statements use the measure's
almost-everywhere filter. Smoothness is `ContDiff ℝ ∞`. The covariance hypothesis uses its
equivalent absolute-continuity formulation for the evaluation law, with `volume` the Lebesgue
measure on the target. For every zero of a sample map, regularity requires a surjective
Fréchet derivative, expressed using `HasFDerivAt`.

Not stated here: The proper-vector-subspace characterization of 0-jet ampleness, the
equal-dimension reference, the result under 1-jet ampleness, and the finite-dimensional
ample-family argument.
-/

namespace OMA.S_mo_178350

open MeasureTheory ProbabilityTheory
open scoped ContDiff

theorem main :
    ∀ (N n : ℕ) (_ : 0 < N) (_ : 0 < n) (_ : n ≤ N)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (u : EuclideanSpace ℝ (Fin N) → Ω → EuclideanSpace ℝ (Fin n)),
        ((∀ x, Measurable (u x)) →
          (IsGaussianProcess u μ →
            ((∀ᵐ sample ∂μ, ContDiff ℝ ∞ (fun x => u x sample)) →
              ((∀ x, (Measure.map (u x) μ).AbsolutelyContinuous volume) →
                ∀ᵐ sample ∂μ, ∀ x, (u x sample = 0 →
                  ∃ D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n),
                    HasFDerivAt (fun y => u y sample) D x ∧ Function.Surjective D))))) := by
  sorry

end OMA.S_mo_178350

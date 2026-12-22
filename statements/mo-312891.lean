import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
For every positive eigenvalue, including multiplicities, an explicit
uniform lower bound with the Weyl growth exponent. The squared form
avoids fractional powers. Equivalently the bound is

  λ_k ≥ ((exp(-5/2) (k+1)^2)^(1/n) - 1) / π².

Use the usual geometric inputs for a closed connected n-manifold,
n ≥ 2, Ric ≥ n-1: the Bonnet-Myers diameter bound and the Li-Yau
parabolic Harnack inequality for the heat kernel (nonnegative Ricci
suffices for the latter). Use probability-normalized Riemannian volume
and the heat kernel with respect to this measure. The other inputs are
conservation of mass, positivity, and the classical spectral heat trace
identity with λ₀=0. These background results are stated in the precise
analytic forms used below. We derive the counting estimate here,
without assuming a counting, heat trace upper or packing estimate.
-/
namespace OMA.S_mo_312891

open MeasureTheory

theorem main :
    ∀ (n : ℕ) (X : Type) [MetricSpace X] [MeasurableSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ] (K : ℝ → X → X → ℝ)
      (e : ℕ → ℝ),
    (∀ x y : X, dist x y ≤ Real.pi) →
    (∀ t : ℝ, 0 < t → ∀ x y, 0 ≤ K t x y) →
    (∀ t : ℝ, 0 < t → ∀ x, Integrable (K t x) μ ∧ (∫ y, K t x y ∂μ) = 1) →
    (∀ t s : ℝ, 0 < t → 0 < s → ∀ x y,
      K t x x ≤ Real.sqrt ((1 + s / t)^n) *
        Real.exp (dist x y ^ 2 / (4 * s)) * K (t + s) x y) →
    (∀ t : ℝ, 0 < t → Integrable (fun x => K t x x) μ ∧
      HasSum (fun j => Real.exp (-(t * e j))) (∫ x, K t x x ∂μ)) →
    Monotone e → e 0 = 0 → 0 < e 1 →
    ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) + 1)^2 ≤ Real.exp (5/2) * (1 + Real.pi^2 * e k)^n := by
  sorry

end OMA.S_mo_312891

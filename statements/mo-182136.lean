import Mathlib

/-!
# Removable sets of zero Hausdorff (n - 2)-measure for simply connected domains in R^n

Source: https://mathoverflow.net/questions/182136 (background remark in the question body)

The question body notes that if M is a simply connected domain in R^n and A is a set with
Hausdorff (n - 2)-measure zero (for the standard Euclidean distance), then M \ A is simply
connected.

Formalization conventions:
- R^n is `EuclideanSpace ℝ (Fin n)` with its standard Euclidean metric.
- A simply connected domain is represented by `IsOpen M` together with `SimplyConnectedSpace M`
  (which in Mathlib includes nonemptiness and path-connectedness, hence connectedness).
- The condition `H^{n-2}(A) = 0` is `μH[(n : ℝ) - 2] A = 0` (`Measure.hausdorffMeasure`).
- Matching the preceding sentence of the question (which considers a closed set E), `A` is
  assumed closed, and `2 ≤ n` so that the exponent `n - 2` is nonnegative.

Not stated: the main open question about optimal Hausdorff dimension or measure conditions on
Ahlfors Q-regular length spaces and equi-regular subRiemannian manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_182136

open scoped MeasureTheory

/-- If `M` is an open simply connected subset of `ℝ^n` (`n ≥ 2`) and `A` is a closed subset
with Hausdorff `(n - 2)`-measure zero, then `M \ A` is simply connected. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (M A : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen M → SimplyConnectedSpace M → IsClosed A →
      μH[(n : ℝ) - 2] A = 0 →
      SimplyConnectedSpace (M \ A : Set (EuclideanSpace ℝ (Fin n))) := by
  sorry

end OMA.S_mo_182136

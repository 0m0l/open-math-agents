import Mathlib

/-!
# lower volume bound of submanifolds with small mean curvature integral data

Source: https://mathoverflow.net/questions/343613
Credit: @bufoproover

Let `(M^n, g)` be a smooth submanifold of `ℝ^p`, and let `B₁` be the
open unit ball centered at the origin. For fixed dimensions `n` and `p`,
is there a real `ε > 0`, independent of `M`, such that if `0 ∈ M` and
the integral of `‖H‖^n` over `M ∩ B₁` is at most `ε`, then
`vol(M ∩ B₁) ≥ 2^(-2019) ω_n`? Here `ω_n` is the Lebesgue volume of
the unit ball in `ℝ^n`. Or is there a counterexample, namely such a
submanifold with volume strictly below the proposed bound? The theorem
states the affirmative alternative.

Dimensions are natural numbers, and coordinates are indexed by `Fin n`
and `Fin p`, starting at zero. Submanifolds are smoothly embedded without
manifold boundary, with the induced Euclidean metric `g`. No closedness,
properness, or completeness is assumed. The induced volume is represented
by normalized `n`-dimensional Euclidean Hausdorff measure, and the curvature
integral is the nonnegative integral for that measure.

The mean curvature vector `H` is the trace of the second fundamental form
without division by `n`. In a local graph over the tangent plane, it is the
sum of the second derivatives of the normal graph function in the standard
orthonormal coordinate directions at the base point. In dimension zero the
trace is the empty sum and the zeroth power is one.
-/

namespace OMA.S_mo_343613

open MeasureTheory
open scoped BigOperators ContDiff

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def HasMeanCurvatureAt (n : ℕ) {p : ℕ} (M : Set (E p)) (x H : E p) : Prop :=
  ∃ (U : Set (E n)) (V : Set (E p)) (L : E n →ₗᵢ[ℝ] E p) (f : E n → E p),
    IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ x ∈ V ∧
    ContDiffOn ℝ ∞ f U ∧ f 0 = 0 ∧ fderivWithin ℝ f U 0 = 0 ∧
    (∀ u ∈ U, ∀ v : E n, inner ℝ (f u) (L v) = 0) ∧
    ((fun u : E n => x + L u + f u) '' U = M ∩ V) ∧
    H = ∑ i : Fin n, iteratedFDerivWithin ℝ 2 f U 0
      (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i)

def IsSmoothSubmanifold (n : ℕ) {p : ℕ} (M : Set (E p)) : Prop :=
  ∀ x ∈ M, ∃ H : E p, HasMeanCurvatureAt n M x H

noncomputable def meanCurvature (n : ℕ) {p : ℕ} (M : Set (E p)) (x : E p) : E p := by
  classical
  exact if h : ∃ H : E p, HasMeanCurvatureAt n M x H then Classical.choose h else 0

theorem main :
    ∀ n p : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ M : Set (E p), IsSmoothSubmanifold n M → (0 : E p) ∈ M →
        let D := M ∩ Metric.ball (0 : E p) 1
        let μ : Measure (E p) := Measure.euclideanHausdorffMeasure n
        (∫⁻ x in D, ENNReal.ofReal (‖meanCurvature n M x‖ ^ n) ∂μ) ≤
          ENNReal.ofReal ε →
        ((2 : ENNReal) ^ (2019 : ℕ))⁻¹ * volume (Metric.ball (0 : E n) 1) ≤ μ D := by
  sorry

end OMA.S_mo_343613

import Mathlib

/-!
# Normal-like coordinates for weakly differentiable metrics
-/

namespace OMA.S_mo_180749

open MeasureTheory Set
open scoped ContDiff Manifold

abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def axis {n : ℕ} (i : Fin n) : Coord n := EuclideanSpace.basisFun (Fin n) ℝ i

/-- The distributional partial derivative in coordinate direction `i`. -/
def HasWeakPartial {n : ℕ} (U : Set (Coord n)) (i : Fin n)
    (f d : Coord n → ℝ) : Prop :=
  LocallyIntegrableOn f U volume ∧ LocallyIntegrableOn d U volume ∧
    ∀ φ : Coord n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * fderiv ℝ φ x (axis i)) = -(∫ x in U, d x * φ x)

/-- Sobolev regularity on a coordinate ball, expressed using weak partial derivatives. -/
def W2pOn {n : ℕ} (p : ℝ) (U : Set (Coord n)) (f : Coord n → ℝ) : Prop :=
  MemLp f (ENNReal.ofReal p) (volume.restrict U) ∧
    ∃ d : Fin n → Coord n → ℝ,
      (∀ i, HasWeakPartial U i f (d i) ∧
        MemLp (d i) (ENNReal.ofReal p) (volume.restrict U)) ∧
      ∀ i j, ∃ dd : Coord n → ℝ,
        HasWeakPartial U j (d i) dd ∧ MemLp dd (ENNReal.ofReal p) (volume.restrict U)

section Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord n) M]
  [IsManifold 𝓘(ℝ, Coord n) ∞ M]

noncomputable def metricCoeff
    (g : Bundle.ContinuousRiemannianMetric (Coord n) (TangentSpace 𝓘(ℝ, Coord n) : M → Type))
    (e : OpenPartialHomeomorph M (Coord n)) (i j : Fin n) (x : Coord n) : ℝ :=
  let D := mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (e.symm : Coord n → M) x
  let basis := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
  g.inner (e.symm x) (D (basis (axis i))) (D (basis (axis j)))

def IsW2pMetric (p : ℝ)
    (g : Bundle.ContinuousRiemannianMetric (Coord n) (TangentSpace 𝓘(ℝ, Coord n) : M → Type)) :
    Prop :=
  ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord n) ∞ M, ∀ x ∈ e.target,
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ e.target ∧
      ∀ i j, W2pOn p (Metric.ball x r) (metricCoeff g e i j)

end Manifold

/--
James Dilts asked this question on MathOverflow. <https://mathoverflow.net/questions/180749>
Formalization credit goes to @evnsnclr.

At each point of an `n`-dimensional manifold with a Riemannian `W^{2,p}` metric
and `p > n/2`, ask for local coordinates centered at the point in which the
difference from the identity metric divided by the squared radius and its first
weak partials divided by the radius are in `L^p`.

* In the opening sentence, Riemannian uses a smooth Hausdorff second-countable
  manifold without boundary and a positive definite symmetric metric tensor.
  Its stated continuity is built into the metric type. The Sobolev condition is
  local in smooth charts, with the usual finite real Sobolev exponent `p ≥ 1`.
* In the question about local coordinates and the following expansion at `P`,
  the coordinates are smooth charts of the given manifold with `P` at their
  origin. The estimates are on a coordinate ball about that origin. The inverse
  chart differential gives the coordinate components of the metric.
* The weights in the question use Euclidean radius and Lebesgue measure in the
  chart. The identities and estimates are componentwise, and the partials in
  the estimate are distributional. Lean's divisions are zero at the origin,
  which has measure zero in positive dimension. In dimension zero there are no
  components.

For the flat metric the difference is zero. For a quadratic coefficient
`k(x) = x₁²` in dimension two, both weighted expressions are bounded by comparing
`|x₁|` with `‖x‖`. The numerical control at `n = p = 2` used the radial
factors for `k(x) = x₁ log log (1/‖x‖)`. Midpoint quadrature on `2 ≤ t ≤ T` for
`t = log (1/‖x‖)` at `T = 10, 100, 1000` was compared with antiderivatives
for `t⁻²` (the Hessian bound squared with radial measure) and `(log t)²`
(the squared weighted coefficient with radial measure).
-/
theorem main :
    ∀ (n : ℕ) (p : ℝ), 1 ≤ p → (n : ℝ) / 2 < p →
    ∀ (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (Coord n) M] [IsManifold 𝓘(ℝ, Coord n) ∞ M]
      (g : Bundle.ContinuousRiemannianMetric (Coord n) (TangentSpace 𝓘(ℝ, Coord n) : M → Type)),
    IsW2pMetric (n := n) (M := M) p g → ∀ P : M,
    ∃ e : OpenPartialHomeomorph M (Coord n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord n) ∞ M ∧ P ∈ e.source ∧ e P = 0 ∧
      ∃ r : ℝ, 0 < r ∧ Metric.ball 0 r ⊆ e.target ∧
        ∀ i j : Fin n,
          let U := Metric.ball (0 : Coord n) r
          let k := fun x => metricCoeff g e i j x - (if i = j then 1 else 0)
          MemLp (fun x => k x / ‖x‖ ^ 2) (ENNReal.ofReal p) (volume.restrict U) ∧
            ∀ l : Fin n, ∃ d : Coord n → ℝ,
              HasWeakPartial U l k d ∧
                MemLp (fun x => d x / ‖x‖) (ENNReal.ofReal p) (volume.restrict U) := by
  sorry

end OMA.S_mo_180749

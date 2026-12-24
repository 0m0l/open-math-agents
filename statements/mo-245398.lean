import Mathlib

/-!
# Monge-Ampère measures and Kazarnovskii pseudovolume

Source: https://mathoverflow.net/questions/245398, asked by James Silipo.
Resolution: https://mathoverflow.net/a/426315.

For a nonempty convex polytope in positive complex dimension, the mass on the unit ball
of the mixed measure ddᶜhΓ ∧ (ddᶜhB)^(n−1) equals the sum of the
edge lengths times the truncated dual cone volumes, multiplied by
2^(n−1) (n−1)!. In the normalized sum of the opening paragraph the coefficient
also includes the unit (2n−1)-ball volume.

The first paragraph uses the real part of the standard Hermitian product, so the
ambient space uses interleaved real and imaginary coordinates and the Euclidean
inner product. A nonempty finite generating set presents the polytope by its convex
hull. The edit explicitly includes the segment itself as its edge. The ordered
endpoint sum counts every exposed one-dimensional face twice and is divided by two.
The dual cones use closed maximizer inequalities. This includes the boundary of the
relatively open dual cones in the edit, which has zero (2n−1)-volume. The ball is
closed, as in the edit's cutoff which is one for norm at most one. Cone volume is
Euclidean Hausdorff measure, normalized to Lebesgue measure on the normal hyperplane.

Here hΓ is the polytope support function and hB is the Euclidean norm.
The edit gives the convolution limit of smooth mixed masses as a way of computing
the current's ball mass. The statement uses that representation, with a fixed
smooth radial unit-integral mollifier dilated by the positive parameter ε.
For the convention dᶜ = i(∂̄ − ∂), the smooth coefficient matrix relative to
the forms (i/2) dz_j ∧ d̄z_k is four times the complex
Hessian. Replacing one column at a time and summing takes the coefficient linear
in the polytope potential in the determinant. The factorial implements the wedge
power without normalization, as in the question. The answer's derivation takes the
intersection with the ambient ball, as in the question. Positive complex dimension
comes from the first-degree wedge and the (n−1)-fold ball factor. Homogeneity
of the mixed measure makes the unit sphere a null set for the ball-mass limit.

Midpoint quadrature of the radial mollifier at ε = 0.2, 0.05,
and 0.01 gave masses approaching the independently computed edge sums. At
ε = 0.01 the segment from −1 to 1 gave 3.99997 in complex dimension one,
against 4. In complex dimension two the same
segment and the real coordinate cube [−1,1]^4 gave 16.75467 and 67.01868,
against 16π/3 and 64π/3 respectively.

Not stated here: the higher mixed measures with k greater than one are a separate
part. The per-cone calculation in the edit is an attempted proof of the edge sum.
-/

namespace OMA.S_mo_245398

open scoped BigOperators
open Filter MeasureTheory

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 2)

noncomputable def support {n : ℕ} (vertices : Finset (Space n)) (x : Space n) : ℝ :=
  sSup ((fun v => inner ℝ x v) '' (vertices : Set (Space n)))

def unitBall (n : ℕ) : Set (Space n) :=
  Metric.closedBall 0 1

noncomputable def exposedFace {n : ℕ} (vertices : Finset (Space n)) (x : Space n) :
    Set (Space n) :=
  {v ∈ convexHull ℝ (vertices : Set (Space n)) | inner ℝ x v = support vertices x}

def IsEdge {n : ℕ} (vertices : Finset (Space n)) (a b : Space n) : Prop :=
  a ≠ b ∧ ∃ x : Space n, exposedFace vertices x = segment ℝ a b

def dualCone {n : ℕ} (vertices : Finset (Space n)) (a b : Space n) :
    Set (Space n) :=
  {x | inner ℝ x a = inner ℝ x b ∧ ∀ v ∈ vertices, inner ℝ x v ≤ inner ℝ x a}

noncomputable def edgeSum {n : ℕ} (vertices : Finset (Space n)) : ℝ := by
  classical
  exact (∑ p ∈ (vertices ×ˢ vertices).filter (fun p => IsEdge vertices p.1 p.2),
    dist p.1 p.2 *
      (Measure.euclideanHausdorffMeasure (2 * n - 1)
        (dualCone vertices p.1 p.2 ∩ unitBall n)).toReal) / 2

noncomputable def bump {n : ℕ} (y : Space n) : ℝ :=
  expNegInvGlue (1 - ‖y‖ ^ 2)

noncomputable def mollify {n : ℕ} (f : Space n → ℝ) (ε : ℝ) (x : Space n) : ℝ :=
  (∫ y : Space n, bump y * f (x - ε • y)) / (∫ y : Space n, bump y)

noncomputable def mixedPartial {n : ℕ} (f : Space n → ℝ)
    (x : Space n) (i j : Fin n × Fin 2) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin n × Fin 2) ℝ
  fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e i)

noncomputable def ddcMatrix {n : ℕ} (f : Space n → ℝ) (x : Space n) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun j k => ⟨mixedPartial f x (j, 0) (k, 0) + mixedPartial f x (j, 1) (k, 1),
    mixedPartial f x (j, 0) (k, 1) - mixedPartial f x (j, 1) (k, 0)⟩

noncomputable def mixedDensity {n : ℕ} (f g : Space n → ℝ) (x : Space n) : ℝ :=
  let A := ddcMatrix f x
  let B := ddcMatrix g x
  ((n - 1).factorial : ℝ) *
    ∑ j : Fin n, (Matrix.det (fun i k => if k = j then A i k else B i k :
      Matrix (Fin n) (Fin n) ℂ)).re

noncomputable def regularizedMass {n : ℕ} (vertices : Finset (Space n)) (ε : ℝ) : ℝ :=
  ∫ x in unitBall n, mixedDensity (mollify (support vertices) ε) (mollify (fun y => ‖y‖) ε) x

theorem main :
    ∀ (n : ℕ) (vertices : Finset (Space n)), 0 < n → vertices.Nonempty →
      Tendsto (regularizedMass vertices) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((2 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) * edgeSum vertices)) := by
  sorry

end OMA.S_mo_245398

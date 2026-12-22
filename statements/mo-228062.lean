import Mathlib

/-!
# The projection of density $1$ point on a rectifiable set

Source: https://mathoverflow.net/questions/228062 (JumpJump, 10 January 2016)
Credit: @sobrien032

Question. “Fix $x\in \Gamma$ satisfies above. Let $T_x$ denote the hyperplane normal to
$\nu(x)$ and passing through $x$. Then, do we have
$$
\lim_{r\to 0}\frac{\mathcal H^{N-1}(\mathbb P_x[Q(x,r)\cap \Gamma])}{r^{N-1}}=1?
$$”

`main` states the affirmative answer at an arbitrary fixed point with the given tangent
hyperplane and cube density.

* The ambient space is real Euclidean space in dimension `d + 1`, with `d = N - 1`.
  Hausdorff measure is calibrated by the unit Euclidean `d`-cube so that its restriction
  to a `d`-plane agrees with Lebesgue measure. In dimension zero it is counting measure.
* Hausdorff-rectifiable means Hausdorff-measurable, covered up to a Hausdorff-null set by
  countably many Lipschitz images of subsets of Euclidean `d`-space, with locally finite
  Hausdorff measure, as in the question's discussion.
* An orthonormal basis describes a centered closed cube with side length `r`. Its last
  vector is the unit normal. The tangent is the approximate tangent hyperplane, expressed
  by the vanishing of the normalized mass outside every cone about that hyperplane.
  The cube-density hypothesis supplies positive upper density. Orthogonal projection is
  Mathlib's subspace orthogonal projection translated to the affine plane through `x`.
* The limits use positive real side lengths tending to zero and extended nonnegative
  Hausdorff measures. The preliminary almost-everywhere density assertion and the postscript
  on weak convergence are background for the fixed-point question.
-/

namespace OMA.S_mo_228062

open MeasureTheory Filter Set
open scoped MeasureTheory Topology ENNReal NNReal RealInnerProductSpace

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The unit cube of the Euclidean space used to calibrate Hausdorff measure. -/
def unitCube (d : ℕ) : Set (E d) := {y | ∀ i, y i ∈ Icc (0 : ℝ) 1}

/-- Hausdorff measure with the Euclidean normalization in dimension `d`. -/
noncomputable def hausdorff (d N : ℕ) : Measure (E N) :=
  ((μH[(d : ℝ)] (unitCube d))⁻¹) • μH[(d : ℝ)]

def rectifiable (d N : ℕ) (Γ : Set (E N)) : Prop :=
  NullMeasurableSet Γ (hausdorff d N) ∧
    IsLocallyFiniteMeasure ((hausdorff d N).restrict Γ) ∧
    ∃ (ι : Type) (_ : Countable ι) (s : ι → Set (E d)) (f : ι → E d → E N),
      (∀ k, ∃ K : ℝ≥0, LipschitzOnWith K (f k) (s k)) ∧
      hausdorff d N (Γ \ ⋃ k, f k '' s k) = 0

def cube (d : ℕ) (b : OrthonormalBasis (Fin (d + 1)) ℝ (E (d + 1)))
    (x : E (d + 1)) (r : ℝ) : Set (E (d + 1)) :=
  {y | ∀ i, |b.repr (y - x) i| ≤ r / 2}

noncomputable def project (N : ℕ) (x ν y : E N) : E N :=
  x + (Submodule.span ℝ {ν}).orthogonal.starProjection (y - x)

def approxTangent (d : ℕ) (Γ : Set (E (d + 1))) (x ν : E (d + 1)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun r : ℝ =>
      hausdorff d (d + 1)
        (Γ ∩ Metric.closedBall x r ∩ {y | ε * ‖y - x‖ < |⟪ν, y - x⟫|}) /
        ENNReal.ofReal (r ^ d)) (𝓝[>] 0) (𝓝 0)

def densityOne (d : ℕ) (s : ℝ → Set (E (d + 1))) : Prop :=
  Tendsto (fun r : ℝ => hausdorff d (d + 1) (s r) / ENNReal.ofReal (r ^ d))
    (𝓝[>] 0) (𝓝 1)

theorem main : ∀ (d : ℕ) (Γ : Set (E (d + 1))) (x : E (d + 1))
    (b : OrthonormalBasis (Fin (d + 1)) ℝ (E (d + 1))),
    rectifiable d (d + 1) Γ →
    x ∈ Γ →
    approxTangent d Γ x (b (Fin.last d)) →
    densityOne d (fun r => cube d b x r ∩ Γ) →
    densityOne d (fun r => project (d + 1) x (b (Fin.last d)) '' (cube d b x r ∩ Γ)) := by
  sorry

end OMA.S_mo_228062

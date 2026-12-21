import Mathlib

/-!
https://mathoverflow.net/questions/43050

The spectrum of the derivative-weighted composition operator of a
C² expanding circle map on the Lebesgue-mean-zero subspace of L² of
its invariant probability is a closed disk. The radius is obtained
from a sum of absolute derivatives of iterates over a single fiber.

The circle is ℝ modulo the integers. The covering is described by a
smooth lift, its degree, uniform contraction of inverse iterates of
the lift, and the inverse branches over a half-open period. These
branches partition the circle for every iterate. The two integral
identities are the one-dimensional change of variables on a branch:
for the invariant probability the Jacobian is adjusted by the
density ratio, and for the signed derivative in Lebesgue measure
the absolute Jacobian cancels up to the constant orientation sign.
The invariant probability has a positive bounded density, and the
logarithm of the absolute derivative is Lipschitz because its C¹
lift is periodic. The operator acts on the kernel of Lebesgue
integration in the complex L² space of the invariant probability.
In the model case x ↦ d x each fiber sum is d^(2n), so the radius is d,
which matches the closed disk of radius d computed in the question.
There is no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

open Function MeasureTheory Set
open scoped BigOperators Topology NNReal

namespace OMA.S_mo_43050

abbrev Circle := AddCircle (1 : ℝ)
noncomputable abbrev SquareSpace (μ : Measure Circle) := Lp ℂ 2 μ
noncomputable abbrev MeanZero {μ : Measure Circle} (mean : SquareSpace μ →L[ℂ] ℂ) := mean.ker

def signedWeight (φ : Circle → Circle) (w : Circle → ℝ) (n : ℕ) (x : Circle) : ℝ :=
  ∏ j ∈ Finset.range n, w ((φ^[j]) x)

structure Covering (μ : Measure Circle) (d : ℕ) where
  lift : ℝ → ℝ
  degree : ℤ
  degree_abs : degree.natAbs = d
  lift_period : ∀ x, lift (x + 1) = lift x + degree
  smooth : ContDiff ℝ 2 lift
  circleMap : Circle → Circle
  map_lift : ∀ x : ℝ, circleMap (x : Circle) = (lift x : Circle)
  invariant : MeasurePreserving circleMap μ μ
  coordinate : Circle → ℝ
  coordinate_range : ∀ y, coordinate y ∈ Ico (0 : ℝ) 1
  coordinate_coe : ∀ y, ((coordinate y : ℝ) : Circle) = y
  derivative : Circle → ℝ
  derivative_lift : ∀ x : ℝ, derivative (x : Circle) = deriv lift x
  derivative_nonzero : ∀ x, derivative x ≠ 0
  contraction : ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
    ∀ n : ℕ, ∀ x y : ℝ, |x - y| ≤ C * q ^ n * |(lift^[n]) x - (lift^[n]) y|
  log_lipschitz : ∃ K : ℝ≥0, LipschitzWith K (fun x : ℝ => Real.log |deriv lift x|)
  density : Circle → ℝ
  density_measure : μ = (volume : Measure Circle).withDensity (ENNReal.ofReal ∘ density)
  density_bounds : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ y, a ≤ density y ∧ density y ≤ b
  haar_ac : (volume : Measure Circle) ≪ μ
  branchLift : (n : ℕ) → Fin (d ^ n) → ℝ → ℝ
  branchShift : ∀ n i, ∃ k : ℤ, ∀ x ∈ Ico (0 : ℝ) 1, (lift^[n]) (branchLift n i x) = x + k
  region : (n : ℕ) → Fin (d ^ n) → Set Circle
  region_measurable : ∀ n i, MeasurableSet (region n i)
  region_disjoint : ∀ n, Pairwise (Disjoint on region n)
  region_cover : ∀ n, ⋃ i, region n i = univ
  branch_ac : ∀ n i, Measure.QuasiMeasurePreserving
    (fun y => (branchLift n i (coordinate y) : Circle)) μ μ
  branch_subst : ∀ n i (F : Circle → ℝ), Integrable F μ →
    (∫ x in region n i, F x ∂μ) =
      ∫ y, F (branchLift n i (coordinate y) : Circle) *
        (density (branchLift n i (coordinate y) : Circle) /
          (density y * |signedWeight circleMap derivative n (branchLift n i (coordinate y) : Circle)|)) ∂μ
  branch_subst_integrable : ∀ n i (F : Circle → ℝ), Integrable F μ →
    Integrable (fun y => F (branchLift n i (coordinate y) : Circle) *
      (density (branchLift n i (coordinate y) : Circle) /
        (density y * |signedWeight circleMap derivative n (branchLift n i (coordinate y) : Circle)|))) μ
  branch_mean : ∀ i (F : Circle → ℂ), Integrable F (volume : Measure Circle) →
    (∫ x in region 1 i, (derivative x : ℂ) * F (circleMap x)) =
      (SignType.sign (degree : ℝ) : ℂ) * ∫ y, F y

def branch {μ : Measure Circle} {d : ℕ} (D : Covering μ d) (n : ℕ) (i : Fin (d ^ n))
    (y : Circle) : Circle :=
  (D.branchLift n i (D.coordinate y) : Circle)

noncomputable def derivativeSum {μ : Measure Circle} {d : ℕ} (D : Covering μ d)
    (n : ℕ) (y : Circle) : ℝ :=
  ∑ i : Fin (d ^ n), |signedWeight D.circleMap D.derivative n (branch D n i y)|

theorem main : ∀ (μ : Measure Circle) [IsProbabilityMeasure μ] (d : ℕ) (_ : 2 ≤ d)
    (D : Covering μ d) (mean : SquareSpace μ →L[ℂ] ℂ)
    (_ : ∀ f : SquareSpace μ, Integrable f (volume : Measure Circle) ∧ mean f = ∫ x, f x)
    (_ : Nontrivial (MeanZero mean))
    (T : MeanZero mean →L[ℂ] MeanZero mean)
    (_ : ∀ u : MeanZero mean, ∀ᵐ x ∂μ,
      ((T u : MeanZero mean) : SquareSpace μ) x =
        (D.derivative x : ℂ) * (u : SquareSpace μ) (D.circleMap x)),
    ∃ R : ℝ, 0 < R ∧ spectrum ℂ T = Metric.closedBall 0 R ∧
      ∀ y : Circle, Filter.Tendsto
        (fun n : ℕ => (derivativeSum D n y) ^ (1 / (2 * (n : ℝ)))) Filter.atTop (𝓝 R) := by
  sorry

end OMA.S_mo_43050

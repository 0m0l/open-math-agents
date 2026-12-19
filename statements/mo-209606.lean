import Mathlib

/-!
# Fourier coefficients of positive polynomials on the sphere

Source: https://mathoverflow.net/questions/209606

At fixed maximum degree, there are uniform improvements over the supremum
bounds for the individual Fourier coefficients and for each positive-degree
projection kernel. The theorem works for any full-support probability measure
with respect to which the given harmonic system is orthonormal.

For normalized spherical surface measure, the addition theorem identifies
the complete degree block's projection kernel with the zonal kernel. Taking
the input bound to be the maximum absolute value of that kernel gives the
strict improvement over the Gegenbauer bound. The finite expansion is fixed
before choosing the improved constants.
-/

namespace OMA.S_mo_209606

open MeasureTheory Set
open scoped BigOperators

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Sphere (n : ℕ) := ↥(Metric.sphere (0 : Ambient n) 1)

noncomputable def evalAt {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Ambient n) : ℝ :=
  MvPolynomial.eval (fun i => x i) P

/-- The polynomial representatives of a real orthonormal spherical harmonic system. -/
structure Harmonics (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] (μ : Measure (Sphere n)) where
  poly : ι → MvPolynomial (Fin n) ℝ
  degree : ι → ℕ
  constant : ι
  constant_degree : degree constant = 0
  constant_value : ∀ x : Sphere n, evalAt (poly constant) x = 1
  homogeneous : ∀ i, (poly i).IsHomogeneous (degree i)
  laplace_zero : ∀ i, ∑ k, MvPolynomial.pderiv k (MvPolynomial.pderiv k (poly i)) = 0
  orthonormal : ∀ i j,
    (∫ x : Sphere n, evalAt (poly i) x * evalAt (poly j) x ∂μ) =
      if i = j then 1 else 0

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (Sphere n)}

/-- The spherical polynomial with the given Fourier coefficients. -/
noncomputable def expansion (H : Harmonics n ι μ) (c : ι → ℝ) (x : Sphere n) : ℝ :=
  ∑ i, c i * evalAt (H.poly i) x

def Admissible (H : Harmonics n ι μ) (c : ι → ℝ) : Prop :=
  (∀ x, 0 ≤ expansion H c x) ∧ ∫ x, expansion H c x ∂μ = 1

noncomputable def component (H : Harmonics n ι μ) (j : ℕ) (c : ι → ℝ)
    (x : Sphere n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => H.degree i = j), c i * evalAt (H.poly i) x

/-- The kernel of the degree-j orthogonal projection, independent of basis. -/
noncomputable def kernel (H : Harmonics n ι μ) (j : ℕ) (x y : Sphere n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => H.degree i = j),
    evalAt (H.poly i) x * evalAt (H.poly i) y

/-- The improvement is uniform over normalized nonnegative polynomials in the given
finite harmonic expansion, and over evaluation points for the degree component. -/
theorem main : ∀ {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (Sphere n)} (hn : 2 ≤ n) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (H : Harmonics n ι μ),
    (∀ i : ι, i ≠ H.constant → ∀ M : ℝ, 0 < M →
      (∀ x : Sphere n, |evalAt (H.poly i) x| ≤ M) →
      ∃ B < M, ∀ c, Admissible H c → |c i| ≤ B) ∧
    (∀ j : ℕ, j ≠ 0 → ∀ M : ℝ, 0 < M →
      (∀ x y : Sphere n, |kernel H j x y| ≤ M) →
      ∃ B < M, ∀ c, Admissible H c → ∀ x, |component H j c x| ≤ B) ∧
    (∀ c, Admissible H c → c H.constant = 1) := by
  sorry

end OMA.S_mo_209606

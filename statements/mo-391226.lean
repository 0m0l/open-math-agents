import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Spherical harmonic coefficients of a power

Source: https://mathoverflow.net/questions/391226

Use a real orthonormal spherical harmonic basis for surface measure on the
unit sphere. The result in fact works for any continuous realization of an
orthonormal basis of this (L^2) space, and for all continuous functions,
including even functions. The requested power is obtained by setting the
positive exponent equal to the ambient dimension.

Truncate the input coefficient vector to a finite set. Clip the resulting
function to a fixed interval before taking its power and integrating against
the output basis function. For radii at least the supremum norm of the input,
the limits over finite sets give the desired coefficients. Taking the radius
to infinity removes the need to know that norm from the original function.
For each sufficiently large fixed radius, the coefficient error is bounded by
the Lipschitz constant of the clipped power times the square root of the
sum of squares of the discarded coefficients.
-/

namespace OMA.S_mo_391226

open Filter MeasureTheory
open scoped BigOperators Topology

abbrev Sphere (d : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

noncomputable abbrev surface (d : ℕ) : Measure (Sphere d) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

noncomputable abbrev SphereL2 (d : ℕ) := Lp ℝ 2 (surface d)

/-- The coefficient of a real function against one normalized basis function. -/
noncomputable def coefficient {d : ℕ} (f y : C(Sphere d, ℝ)) : ℝ :=
  ∫ x, f x * y x ∂surface d

/-- Clipping keeps the pointwise power stable under (L^2) approximation. -/
def clip (R x : ℝ) : ℝ := max (-R) (min x R)

/-- The approximation uses only finitely many input coefficients and the chosen basis. -/
noncomputable def approximation {d : ℕ} {ι : Type*} (Y : ι → C(Sphere d, ℝ))
    (a : ι → ℝ) (p : ℕ) (k : ι) (R : ℕ) (s : Finset ι) : ℝ :=
  ∫ x, (clip R (∑ i ∈ s, a i * Y i x)) ^ p * Y k x ∂surface d

/-- The (L^2) size of the omitted coefficients. -/
noncomputable def tailNorm {ι : Type*} (a : ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact Real.sqrt (∑' i, if i ∈ s then 0 else a i ^ 2)

theorem main :
    ∀ {d : ℕ} {ι : Type*} (Y : ι → C(Sphere d, ℝ))
      (basis : HilbertBasis ι ℝ (SphereL2 d)),
      (∀ i, basis i = ContinuousMap.toLp 2 (surface d) ℝ (Y i)) →
      ∀ (f : C(Sphere d, ℝ)) (p : ℕ), 0 < p → ∀ k : ι,
        (∀ R : ℕ, ‖f‖ ≤ R →
          Tendsto (approximation Y (fun i => coefficient f (Y i)) p k R)
            atTop (𝓝 (coefficient (f ^ p) (Y k))) ∧
          ∀ s : Finset ι,
            |approximation Y (fun i => coefficient f (Y i)) p k R s -
                coefficient (f ^ p) (Y k)| ≤
              (p : ℝ) * (R : ℝ) ^ (p - 1) * tailNorm (fun i => coefficient f (Y i)) s) ∧
        Tendsto (fun R : ℕ => limUnder atTop
          (approximation Y (fun i => coefficient f (Y i)) p k R))
          atTop (𝓝 (coefficient (f ^ p) (Y k))) := by sorry

end OMA.S_mo_391226

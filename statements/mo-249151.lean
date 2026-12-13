import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Trace

/-!
# Mean curvature of a hypersurface in Finsler geometry

Source: https://mathoverflow.net/questions/249151
Credit: @yuanli19960805

Use the volume-divergence convention for oriented hypersurfaces and
Busemann–Hausdorff volume. In a coordinate chart the hypersurface is a
regular level of ρ. The chosen unit normal maximizes dρ on the tangent
unit ball. Positive homogeneity suffices, so reversibility is unnecessary.
The density is the Euclidean unit-ball volume divided by the coordinate
volume of the tangent unit ball. The mean is div(N)/(n−1) with this volume,
using the outward-positive convention for a round sphere.

We prove that the normal exists uniquely for each nonzero covector and
give the change-of-frame rules for the normal and volume density. For the
comparison write an arbitrary Riemannian metric in a local orthonormal
coframe L, so g(v,w) = ⟨Lv,Lw⟩. Independently the Riemannian formula uses
the normalized metric dual of dρ and the density √det(g).

The local identity only needs agreement in a neighborhood of the point,
so ρ and the coordinate fields may be extended arbitrarily off the chart.
The geometric interpretation is at regular levels with differentiable
flux. The equality of the coordinate expressions holds without additional
regularity hypotheses, using Mathlib's conventions for fderiv.
-/

namespace OMA.S_mo_249151

open MeasureTheory Metric Set Filter
open scoped Topology Classical

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Covec (n : ℕ) := Vec n →L[ℝ] ℝ
abbrev Frame (n : ℕ) := Vec n ≃L[ℝ] Vec n

variable {n : ℕ}

def body (f : Vec n → ℝ) : Set (Vec n) := {v | f v ≤ 1}

def Gauge (f : Vec n → ℝ) : Prop :=
  Continuous f ∧ f 0 = 0 ∧
  (∀ t : ℝ, 0 ≤ t → ∀ v, f (t • v) = t * f v) ∧
  IsCompact (body f) ∧ StrictConvex ℝ (body f)

def Supports (f : Vec n → ℝ) (p : Covec n) (v : Vec n) : Prop :=
  v ∈ body f ∧ ∀ w ∈ body f, p w ≤ p v

noncomputable def normal (f : Vec n → ℝ) (p : Covec n) : Vec n :=
  if h : p ≠ 0 ∧ ∃ v, Supports f p v then h.2.choose else 0

noncomputable def density (f : Vec n → ℝ) : ℝ :=
  volume.real (closedBall (0 : Vec n) 1) / volume.real (body f)

noncomputable def rNorm (L : Frame n) (v : Vec n) : ℝ := ‖L v‖

noncomputable def rDensity (L : Frame n) : ℝ :=
  let A : Vec n →ₗ[ℝ] Vec n := L.toLinearEquiv.toLinearMap
  Real.sqrt (LinearMap.det (A.adjoint ∘ₗ A))

noncomputable def rNormal (L : Frame n) (p : Covec n) : Vec n :=
  let z := (InnerProductSpace.toDual ℝ (Vec n)).symm (p.comp L.symm.toContinuousLinearMap)
  L.symm (‖z‖⁻¹ • z)

noncomputable def divergence (W : Vec n → Vec n) (x : Vec n) : ℝ :=
  LinearMap.trace ℝ (Vec n) (fderiv ℝ W x).toLinearMap

noncomputable def meanF (F : Vec n → Vec n → ℝ) (ρ : Vec n → ℝ) (x : Vec n) : ℝ :=
  divergence (fun y => density (F y) • normal (F y) (fderiv ℝ ρ y)) x /
    ((n - 1 : ℝ) * density (F x))

noncomputable def meanR (L : Vec n → Frame n) (ρ : Vec n → ℝ) (x : Vec n) : ℝ :=
  divergence (fun y => rDensity (L y) • rNormal (L y) (fderiv ℝ ρ y)) x /
    ((n - 1 : ℝ) * rDensity (L x))

theorem main :
    (∀ (n : ℕ) (f : Vec n → ℝ), Gauge f → 0 < density f ∧
      ∀ p : Covec n, p ≠ 0 → f (normal f p) = 1 ∧
        ∀ v, Supports f p v ↔ v = normal f p) ∧
    (∀ (n : ℕ) (f : Vec n → ℝ) (A : Frame n), Gauge f →
      Gauge (f ∘ A) ∧ density (f ∘ A) =
        |LinearMap.det A.toLinearEquiv.toLinearMap| * density f ∧
      ∀ p : Covec n, A (normal (f ∘ A) (p.comp A.toContinuousLinearMap)) = normal f p) ∧
    (∀ (n : ℕ) (L : Frame n), Gauge (rNorm L) ∧ density (rNorm L) = rDensity L ∧
      ∀ p, normal (rNorm L) p = rNormal L p) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (F : Vec n → Vec n → ℝ) (L : Vec n → Frame n)
      (ρ : Vec n → ℝ) (x : Vec n),
      (∀ᶠ y in 𝓝 x, F y = rNorm (L y)) → meanF F ρ x = meanR L ρ x) := by
  sorry

end OMA.S_mo_249151

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Minkowski existence for mixed causal facet conormals

Source https://mathoverflow.net/questions/514288
Credit @deepqntm

The statement takes the three-dimensional case with Lorentz form of
signature $(-,+,+)$. A conormal is given by its Lorentz-dual vector.
The vectors are distinct, span the space, are unit spacelike or unit
timelike, and include both types. The weights are positive and satisfy
the closure relation.

A realization is a compact full-dimensional intersection of the prescribed
supporting half-spaces. Its face in each listed support plane has the given
weight as its area. To compute area, an affine Euclidean isometry identifies
the supporting plane with the Euclidean coordinate plane. Its Lebesgue area
is multiplied by the square root of the absolute Lorentz Gram determinant
of the two orthonormal tangent directions. This gives the positive
intrinsic area density on either kind of non-null facet.

The claim asks for a convex realization and uniqueness up to affine
Lorentz isometry. Translations are included because the conormals and
areas do not fix the origin of the polytope.
-/

namespace OMA.S_mo_514288

open MeasureTheory
open scoped BigOperators

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def lorentz (x y : Space) : ℝ :=
  -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2

def supportingPlane (n : Space) (b : ℝ) : Set Space :=
  {x | lorentz n x = b}

noncomputable def facetArea (e : Plane →ᵃⁱ[ℝ] Space) (F : Set Space) : ℝ :=
  let u := e.toAffineMap.linear (EuclideanSpace.single (0 : Fin 2) 1)
  let v := e.toAffineMap.linear (EuclideanSpace.single (1 : Fin 2) 1)
  (volume (e ⁻¹' F)).toReal *
    Real.sqrt |lorentz u u * lorentz v v - lorentz u v ^ 2|

def Realizes {k : ℕ} (n : Fin k → Space) (w : Fin k → ℝ) (P : Set Space) : Prop :=
  IsCompact P ∧ (interior P).Nonempty ∧
    ∃ b : Fin k → ℝ,
      P = (⋂ i, {x | lorentz (n i) x ≤ b i}) ∧
      ∀ i : Fin k, ∃ e : Plane →ᵃⁱ[ℝ] Space,
        Set.range e = supportingPlane (n i) (b i) ∧
        facetArea e (P ∩ supportingPlane (n i) (b i)) = w i

theorem main :
    ∀ (k : ℕ) (n : Fin k → Space) (w : Fin k → ℝ),
      Function.Injective n → Submodule.span ℝ (Set.range n) = ⊤ →
      (∀ i, lorentz (n i) (n i) = 1 ∨ lorentz (n i) (n i) = -1) →
      (∃ i, lorentz (n i) (n i) = 1) → (∃ i, lorentz (n i) (n i) = -1) →
      (∀ i, 0 < w i) → (∑ i, w i • n i) = 0 →
      ∃ P : Set Space, Realizes n w P ∧ ∀ Q : Set Space, Realizes n w Q →
        ∃ (T : Space ≃ₗ[ℝ] Space) (t : Space),
          (∀ x y, lorentz (T x) (T y) = lorentz x y) ∧ Q = (fun x => t + T x) '' P := by
  sorry

end OMA.S_mo_514288


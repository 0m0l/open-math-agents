import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# A global obstruction to brackets of orthonormal frames on surfaces

Source: https://mathoverflow.net/questions/75390#comment198181_75390

This answers the author's separate question about a global constraint for
orthonormal frames. The surface is the product of the two embedded unit circles
with its flat product metric. The squared norm uses the differential of the
circle inclusion in the Euclidean plane. The normalization of a frame is
expressed by the squared lengths of its two vectors and of their sum.

There is a smooth horizontal field of constant length 1/2 that is never such a
bracket, even on the complement of every finite set of points. Sections on the
complement can be extended arbitrarily on the deleted points because all the
regularity and bracket conditions are local and are imposed only off that set.
-/

open scoped Manifold ContDiff Bundle

namespace Slot5Torus

noncomputable abbrev circleProduct := (𝓡 1).prod (𝓡 1)

noncomputable def circleTangentInclusion (z : Circle) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
  mfderiv (𝓡 1) (𝓘(ℝ, ℂ)) (fun z : Circle => z.val) z

noncomputable def torusTangentSq (z : Circle × Circle)
    (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ‖circleTangentInclusion z.1 v.1‖ ^ 2 + ‖circleTangentInclusion z.2 v.2‖ ^ 2

abbrev TorusField := (z : Circle × Circle) → TangentSpace circleProduct z

end Slot5Torus

namespace OMA.S_mo_75390

open Slot5Torus

theorem main :
    ∃ Z : TorusField,
      ContMDiff circleProduct
        (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) ∞
        (fun q => (⟨q, Z q⟩ : TangentBundle circleProduct (Circle × Circle))) ∧
      (∀ q, torusTangentSq q (Z q) = 1 / 4) ∧
      ∀ (S : Set (Circle × Circle)) (_ : S.Finite) (A B : TorusField),
        (∀ q ∉ S, ContMDiffAt circleProduct
          (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) 1
          (fun q => (⟨q, A q⟩ : TangentBundle circleProduct (Circle × Circle))) q) →
        (∀ q ∉ S, ContMDiffAt circleProduct
          (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) 1
          (fun q => (⟨q, B q⟩ : TangentBundle circleProduct (Circle × Circle))) q) →
        (∀ q ∉ S, torusTangentSq q (A q) = 1 ∧ torusTangentSq q (B q) = 1 ∧
          torusTangentSq q (A q + B q) = 2) →
        ¬ (∀ q ∉ S, VectorField.mlieBracket circleProduct A B q = Z q) := by
  sorry

end OMA.S_mo_75390

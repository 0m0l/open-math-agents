import Mathlib

/-!
# An embedded PL disk bounding a null-homotopic PL circle in an open subset of ℝ⁴

Source [MathOverflow 458290](https://mathoverflow.net/questions/458290).
-/

namespace OMA.S_mo_458290

open Set
open scoped Affine

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Ambient := EuclideanSpace ℝ (Fin 4)

/-- A standard closed triangle models the PL disk. Its frontier models the PL circle. -/
noncomputable def disk : Set Plane :=
  convexHull ℝ {0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1}

/-- A map is PL on the indicated domain if it is affine on a finite polytopal cover.
Such a cover admits a common triangulation. -/
def PiecewiseAffineOn (s : Set Plane) (f : Plane → Ambient) : Prop :=
  ∃ pieces : Finset (Finset Plane),
    s = (⋃ P ∈ pieces, convexHull ℝ (P : Set Plane)) ∧
    ∀ P ∈ pieces, ∃ a : Plane →ᵃ[ℝ] Ambient,
      EqOn f a (convexHull ℝ (P : Set Plane))

/-- Does every embedded PL circle in an open subset of $\mathbb R^4$ that is null-homotopic
there bound an embedded PL disk in the same open set? Null-homotopy is expressed as a
continuous disk extension of the boundary parametrization. A PL reparametrization of the
triangle boundary extends to a PL self-homeomorphism of the triangle by coning. -/
theorem main :
    ∀ U : Set Ambient, IsOpen U → ∀ γ : Plane → Ambient,
      PiecewiseAffineOn (frontier disk) γ → InjOn γ (frontier disk) →
      (∃ h : Plane → Ambient, ContinuousOn h disk ∧ MapsTo h disk U ∧ EqOn h γ (frontier disk)) →
      ∃ F : Plane → Ambient, PiecewiseAffineOn disk F ∧ InjOn F disk ∧
        MapsTo F disk U ∧ EqOn F γ (frontier disk) := by
  sorry

end OMA.S_mo_458290

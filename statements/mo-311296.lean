import Mathlib

/-!
# Invariant lifts of a closed curve on a surface of genus > 1

Source: https://mathoverflow.net/questions/311296
Asked by TheSilverDoe.
Credit: @evnsnclr

On a compact orientable surface of genus at least two, a closed curve has only finitely
many distinct lift images in the universal cover that a given nonidentity deck
transformation preserves setwise.

In the sentence introducing the compact orientable surface of genus g, surface uses the
closed, connected convention. Its standard polygon has 4g sides, with each successive
group of four glued in the commutator pattern. We model the polygon as the cone on the
circle of period 4g. The universal covering space in the next sentence is given by a
surjective covering map with simply connected domain. A deck transformation is a
homeomorphism whose composition with the covering projection equals that projection.

The answer at https://mathoverflow.net/a/311432 says that only one of the geodesics
will be fixed by the deck transformation. This uses a nonidentity transformation,
which is the convention here. The identity would preserve every lift image.

The parenthetical definition of lift specifies the image of a map from ℝ lifting the
curve from ℝ/ℤ. Both maps are continuous, and the commuting equation uses the
canonical quotient ℝ → ℝ/ℤ. Lift images are compared as subsets of the cover,
and invariance means equality with their image under the deck transformation.
The curve may be constant, null-homotopic, or a proper power.

Controls run: for genera 2 and 3, exact integer samples at quarter-edge intervals
checked the reversed boundary pairings, one glued vertex, and Euler characteristic
2 − 2g. These checks concern the surface model.
-/

namespace OMA.S_mo_311296

abbrev PolygonCoordinates (g : ℕ) := unitInterval × AddCircle (4 * (g : ℝ))

def boundaryPoint (g : ℕ) (s : ℝ) : PolygonCoordinates g :=
  (1, (s : AddCircle (4 * (g : ℝ))))

inductive PolygonGluing (g : ℕ) : PolygonCoordinates g → PolygonCoordinates g → Prop
  | center (a b : AddCircle (4 * (g : ℝ))) : PolygonGluing g (0, a) (0, b)
  | first (i : Fin g) (t : unitInterval) :
      PolygonGluing g
        (boundaryPoint g (4 * (i.val : ℝ) + (t : ℝ)))
        (boundaryPoint g (4 * (i.val : ℝ) + 3 - (t : ℝ)))
  | second (i : Fin g) (t : unitInterval) :
      PolygonGluing g
        (boundaryPoint g (4 * (i.val : ℝ) + 1 + (t : ℝ)))
        (boundaryPoint g (4 * (i.val : ℝ) + 4 - (t : ℝ)))

abbrev GenusSurface (g : ℕ) := Quot (PolygonGluing g)

theorem main :
    ∀ (g : ℕ), 2 ≤ g →
    ∀ (S : Type*) [TopologicalSpace S], Nonempty (S ≃ₜ GenusSurface g) →
    ∀ (X : Type*) [TopologicalSpace X] [SimplyConnectedSpace X]
      (p : X → S), IsCoveringMap p → Function.Surjective p →
    ∀ (c : C(AddCircle (1 : ℝ), S)) (f : X ≃ₜ X),
      (∀ x : X, p (f x) = p x) → f ≠ Homeomorph.refl X →
    {A : Set X | (∃ lift : C(ℝ, X),
      (∀ t : ℝ, p (lift t) = c (t : AddCircle (1 : ℝ))) ∧ Set.range lift = A) ∧
      f '' A = A}.Finite := by
  sorry

end OMA.S_mo_311296

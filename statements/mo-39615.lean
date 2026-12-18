import Mathlib

/-!
# The Mapping Cylinder of a Pullback Square

Source: https://mathoverflow.net/questions/39615 (Jeff Strom, 2010-09-22; CC BY-SA).
Credit: @Toolbloxindex

Given a pullback square from the fibration $q:X\to A$ to the fibration $p:Y\to B$,
let $m:M\to N$ be the induced map from the mapping cylinder of $X\to Y$ to
the mapping cylinder of $A\to B$. Is $m$ a fibration?

Conventions: Spaces and continuous maps are in Mathlib's ordinary category `TopCat`
at an arbitrary common universe level. The square is a categorical pullback via
`IsPullback`. The cylinder of $f:X\to Y$ is the topological pushout attaching
$(x,1)$ in $X\times[0,1]$ to $f(x)$ in $Y$, with Mathlib's real `unitInterval`
and product topology. The induced map is given by $q\times\mathrm{id}$ and $p$
on the two pushout legs. A Hurewicz fibration has Mathlib's `HasLiftingProperty`
against $Z\to Z\times[0,1]$, $z\mapsto(z,0)$, for every test space $Z$
in the same universe.

Not stated here: The claims about the collapse to $B$ and the comparison with the
pullback of $p$ along that collapse, the compactly generated variant, and the
discussion of weak fibrations and Mather's First Cube Theorem.
-/

namespace OMA.S_mo_39615

open CategoryTheory CategoryTheory.Limits

universe u

/-- Include a space into its product with the unit interval at the specified time. -/
def intervalInclusion (Z : TopCat.{u}) (t : unitInterval) :
    Z ⟶ TopCat.of (Z × unitInterval) :=
  TopCat.ofHom ((ContinuousMap.id Z).prodMk (ContinuousMap.const Z t))

/-- The product of a continuous map with the identity on the unit interval. -/
def intervalProductMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    TopCat.of (X × unitInterval) ⟶ TopCat.of (Y × unitInterval) :=
  TopCat.ofHom (f.hom.prodMap (ContinuousMap.id unitInterval))

/-- A Hurewicz fibration has the homotopy lifting property for all test spaces. -/
def IsHurewiczFibration {X Y : TopCat.{u}} (p : X ⟶ Y) : Prop :=
  ∀ Z : TopCat.{u}, HasLiftingProperty (intervalInclusion Z 0) p

/-- Attach the time-one end of the cylinder on the domain to the codomain along the map. -/
noncomputable def mappingCylinder {X Y : TopCat.{u}} (f : X ⟶ Y) : TopCat.{u} :=
  pushout (intervalInclusion X 1) f

/-- The map of mapping cylinders induced by a commutative square of continuous maps. -/
noncomputable def mappingCylinderMap {X A Y B : TopCat.{u}}
    {f : X ⟶ Y} {g : A ⟶ B} {q : X ⟶ A} {p : Y ⟶ B}
    (square : CommSq f q p g) :
    mappingCylinder f ⟶ mappingCylinder g :=
  pushout.map (intervalInclusion X 1) f (intervalInclusion A 1) g
    (intervalProductMap q) p q (Eq.refl _) square.w

theorem main :
    ∀ (X A Y B : TopCat.{u}) (q : X ⟶ A) (p : Y ⟶ B) (f : X ⟶ Y) (g : A ⟶ B)
      (square : IsPullback f q p g),
      (IsHurewiczFibration q → IsHurewiczFibration p →
        IsHurewiczFibration (mappingCylinderMap square.toCommSq)) := by
  sorry

end OMA.S_mo_39615

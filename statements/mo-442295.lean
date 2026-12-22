import Mathlib

/-!
# Fibrations and Euler characteristics with bad fundamental group

Source: https://mathoverflow.net/questions/442295
Asked by Neil Strickland.
Credit: @evnsnclr

For a fibration over a connected base, if the rational cohomology of the fiber and the
base has finite total dimension, is the rational Euler characteristic of the total
space the product of those of the fiber and the base?

In the opening sentence, a fibration is read as a Serre fibration, using homotopy
lifting for every finite-dimensional cube. The fiber is the inverse image of the chosen
basepoint with its subspace topology. The condition that B is connected uses
`ConnectedSpace`.
The same sentence specifies rational cohomology. We use unreduced singular cohomology
in natural-number degrees, realized by the rational linear dual of singular homology
via the universal coefficient isomorphism over a field. Finite total dimension means
that every degree has finite dimension and that all degrees at or above some bound
vanish, as in the opening sentence.

In the final sentence of the first paragraph, Euler characteristic is the integer
alternating sum of the rational cohomology dimensions. `Option ℤ` represents this
partially defined invariant, with a value precisely when that cohomology has finite
total dimension. The hypotheses give values on the fiber and base, so the equality
requires the total space to have the specified integer value.

Not stated here: the standalone finite-total-dimension question for the total space.
The statement selects multiplicativity, with definedness implicit in the equality.

Gregory Arone's comment gives finite-group actions on the fiber as counterexamples:
https://mathoverflow.net/questions/442295#comment1141586_442295
As numerical controls, averaging the identity and involution traces in each degree
gave `χ(E) = 2` and `χ(F)χ(B) = 2` for the trivial action of the cyclic group of order
two on two points. For the transitive action on two points and the antipodal action
on the two-sphere, the same calculation gave `χ(E) = 1` and `χ(F)χ(B) = 2` in each case.
-/

namespace OMA.S_mo_442295

open AlgebraicTopology
open scoped unitInterval

universe u

abbrev UnitCube (n : ℕ) := Fin n → I

def IsSerreFibration {E B : TopCat.{u}} (p : C(E, B)) : Prop :=
  ∀ (n : ℕ) (g : C(UnitCube n, E)) (H : C(I × UnitCube n, B)),
    (∀ x, H (0, x) = p (g x)) →
      ∃ L : C(I × UnitCube n, E),
        (∀ x, L (0, x) = g x) ∧ ∀ t x, p (L (t, x)) = H (t, x)

abbrev Fiber {E B : TopCat.{u}} (p : C(E, B)) (b : B) : TopCat.{u} :=
  TopCat.of {x : E // p x = b}

noncomputable abbrev RationalCohomology (X : TopCat.{u}) (n : ℕ) :=
  Module.Dual ℚ (((singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj
    (ModuleCat.of ℚ (ULift.{u} ℚ))).obj X)

def HasFiniteRationalCohomology (X : TopCat.{u}) : Prop :=
  (∀ n, Module.Finite ℚ (RationalCohomology X n)) ∧
    ∃ N : ℕ, ∀ n ≥ N, Subsingleton (RationalCohomology X n)

open Classical in
noncomputable def rationalEulerCharacteristic (X : TopCat.{u}) : Option ℤ :=
  if HasFiniteRationalCohomology X then
    some (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank ℚ (RationalCohomology X n) : ℤ))
  else none

theorem main : ∀ (E B : TopCat.{u}) [ConnectedSpace B]
    (p : C(E, B)) (b : B) (hp : IsSerreFibration p)
    (hF : HasFiniteRationalCohomology (Fiber p b))
    (hB : HasFiniteRationalCohomology B),
    rationalEulerCharacteristic E =
      Option.map₂ (· * ·) (rationalEulerCharacteristic (Fiber p b))
        (rationalEulerCharacteristic B) := by
  sorry

end OMA.S_mo_442295

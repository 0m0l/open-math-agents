import Mathlib

/-!
# Existence of regular hypersurface sections

Source: https://mathoverflow.net/questions/328089
Credit: @qadmium
Arithmetic varieties are integral and flat over the indicated ring of integers
(Wang, arXiv:2002.11179, §1.1, over ℤ). Regularity is absolute, as in
Poonen, arXiv:math/0204002, Theorem 5.1. No irreducibility of the cut is imposed.
The author permits changing the embedding. Append the cutting polynomial to
the degree-d Veronese coordinates: the same section is then cut by X₀ = 0.
That hyperplane is reduced over the ring of integers. The scheme pullback
retains multiplicities; a point off the hyperplane makes the cut Cartier
on integral X, hence of pure codimension one (Stacks Project, Tag 01WQ).
-/

namespace OMA.S_mo_328089

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

def Regular (X : Scheme.{0}) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

variable (R : Type) [CommRing R]

noncomputable abbrev Space (n : ℕ) : Scheme.{0} :=
  let A := homogeneousSubmodule (Fin (n + 1)) R
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  Proj A

noncomputable def projection (n : ℕ) : Space R n ⟶ Spec (CommRingCat.of R) :=
  let A := homogeneousSubmodule (Fin (n + 1)) R
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap R ↥(A 0)))

noncomputable def chartZero (n : ℕ) : (Space R n).Opens :=
  let A := homogeneousSubmodule (Fin (n + 1)) R
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  Proj.basicOpen A (MvPolynomial.X 0)

def ProjectiveOver {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of R)) : Prop :=
  ∃ (n : ℕ) (j : X ⟶ Space R n), IsClosedImmersion j ∧ j ≫ projection R n = p

def HasRegularSection {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of R)) : Prop :=
  ∃ (n : ℕ) (j : X ⟶ Space R n), IsClosedImmersion j ∧ j ≫ projection R n = p ∧
    (∃ x : X, j x ∈ chartZero R n) ∧
    let H := Scheme.IdealSheafData.vanishingIdeal (X := Space R n) (chartZero R n).compl
    let D := pullback j H.subschemeι
    Nonempty D ∧ Regular D

theorem main :
    ∀ (K : Type) [Field K] [NumberField K],
      let S := NumberField.RingOfIntegers K
      ∀ (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of S)),
        IsIntegral X → Flat p → ProjectiveOver S p → Regular X →
          HasRegularSection S p := by
  sorry

end OMA.S_mo_328089

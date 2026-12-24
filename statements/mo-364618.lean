import Mathlib

/-!
# Full measure properties for Zariski open subsets in $p$-adic situation

Source: https://mathoverflow.net/questions/364618 (Alex Youcis, 1 July 2020)
Credit: @sobrien032

> Claim: The subset $Z(F)$ of $X(F)$ has measure zero.

`main` states that the rational points of the complement of any nonempty Zariski open
in a smooth integral variety over a p-adic field are Serre–Oesterlé null.

* A p-adic field is a finite extension of the field of p-adic numbers for some prime.
  Equivalently it is a characteristic-zero, locally compact, nontrivially normed field
  with an ultrametric norm, as used here.
* A variety is a separated finite-type scheme over the field. The morphism `f` is
  smooth and quasi-compact, and `X` is integral over `F`. An `F`-point is a section of
  `f`. It lies in the closed complement when the image of the unique point of
  `Spec F` lies outside `U`. Nonemptiness refers to the Zariski open `U` in the scheme.
* `SerreOesterleNull` uses the standard local description of null sets in étale
  coordinates. On an affine open `Spec A`, an étale map to affine n-space comes from
  the algebra map `c` out of the polynomial ring in n variables. The coordinate
  map evaluates those variables at the given rational point. Smoothness gives such
  coordinates around every point. On rational points the maps are local analytic
  isomorphisms by the p-adic inverse function theorem. In an injective chart, a local
  generator of the top forms gives a strictly positive density times product additive
  Haar measure, so both have the same null sets. The rational points of an affine
  variety are second countable, so a countable cover by injective chart domains
  suffices to test the whole coordinate image. We use Borel Haar measure on `F`,
  with any choice of normalization. The test includes dimension zero and the empty
  set of rational points.
* The request for a simple proof or reference and the stated interest in reductive
  groups are context. The quantified claim concerns general smooth integral varieties.
-/

open AlgebraicGeometry CategoryTheory MeasureTheory

universe u

namespace OMA.S_mo_364618

noncomputable abbrev FieldSpec (F : Type u) [Field F] : Scheme.{u} := Spec (CommRingCat.of F)

/-- A section over the base field. -/
def RationalPoint {F : Type u} [Field F] {X : Scheme.{u}} (f : X ⟶ FieldSpec F) :=
  {x : FieldSpec F ⟶ X // x ≫ f = 𝟙 (FieldSpec F)}

/-- Rational points lying in the closed complement of a Zariski open. -/
def closedComplementPoints {F : Type u} [Field F] {X : Scheme.{u}} {f : X ⟶ FieldSpec F}
    (U : X.Opens) : Set (RationalPoint f) :=
  {x | x.val ⟨⊥, inferInstance⟩ ∉ U}

/-- Product additive Haar measure on the coordinate space. -/
noncomputable def coordinateMeasure {F : Type u} [NontriviallyNormedField F]
    [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F] (n : ℕ) :
    Measure (Fin n → F) :=
  Measure.pi (fun _ : Fin n => (Measure.addHaar : Measure F))

/-- Image in affine coordinates of the points of the set on the affine open. -/
def chartImage {F A : Type u} [Field F] [CommRing A] [Algebra F A]
    {X : Scheme.{u}} {f : X ⟶ FieldSpec F}
    (j : Spec (CommRingCat.of A) ⟶ X) {n : ℕ}
    (c : MvPolynomial (Fin n) F →ₐ[F] A) (S : Set (RationalPoint f)) : Set (Fin n → F) :=
  {y | ∃ (a : A →ₐ[F] F) (x : RationalPoint f), x ∈ S ∧
    x.val = Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j ∧
    y = fun i => a (c (MvPolynomial.X i))}

/-- Nullity in the Serre–Oesterlé measure class on a smooth integral variety. -/
def SerreOesterleNull {F : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
    {X : Scheme.{u}} {f : X ⟶ FieldSpec F} (S : Set (RationalPoint f)) : Prop :=
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra F A]
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j],
    j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F A)) →
    ∀ (n : ℕ) (c : MvPolynomial (Fin n) F →ₐ[F] A), c.toRingHom.Etale →
      coordinateMeasure (F := F) n (chartImage j c S) = 0

/-- A nonempty Zariski open has null complement on rational points. -/
theorem main : ∀ (F : Type u) [NontriviallyNormedField F] [IsUltrametricDist F]
    [LocallyCompactSpace F] [CharZero F] (X : Scheme.{u}) (f : X ⟶ FieldSpec F)
    [IsIntegral X] [Smooth f] [QuasiCompact f] [IsSeparated f]
    (U : X.Opens), (U : Set X).Nonempty →
      SerreOesterleNull (closedComplementPoints (f := f) U) := by
  sorry

end OMA.S_mo_364618

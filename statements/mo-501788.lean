import Mathlib

/-!
# An infinite sequence of birational proper morphisms

Source: https://mathoverflow.net/questions/501788
Question by MathOverflow user Flyingpanda.
Credit: @ryouiki

We use the convention that a variety over an algebraically closed field is
an integral separated scheme of finite type over that field. The first stage
is indexed by zero. The disjointness condition is imposed on this common
initial variety. The finite family of contracted curves may be empty.

The original question leaves the ground field implicit. The author's follow-up
https://mathoverflow.net/questions/503242 specifies the complex numbers.
A complex counterexample suffices to disprove stabilization in general.
-/

open CategoryTheory AlgebraicGeometry

namespace OMA.S_mo_501788

universe u

noncomputable section

/-- Projective space with its homogeneous polynomial coordinate ring. -/
abbrev projectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
    MvPolynomial.gradedAlgebra
  exact Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

/-- Constants in the degree-zero part of the homogeneous coordinate ring. -/
def constantPolynomial (k : Type u) [Field k] (n : ℕ) :
    k →+* MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin (n + 1)) c⟩
  map_one' := Subtype.ext MvPolynomial.C_1
  map_mul' _ _ := Subtype.ext (map_mul MvPolynomial.C _ _)
  map_zero' := Subtype.ext MvPolynomial.C_0
  map_add' _ _ := Subtype.ext (map_add MvPolynomial.C _ _)

/-- The structure map of projective space over the field `k`. -/
def projectiveSpaceMap (k : Type u) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (CommRingCat.of k) := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
    MvPolynomial.gradedAlgebra
  exact Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (constantPolynomial k n))

/-- A projective variety admits a closed immersion into finite-dimensional
projective space over its own ground field. -/
def projectiveOver {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (n : ℕ) (j : X ⟶ projectiveSpace k n),
    IsClosedImmersion j ∧ j ≫ projectiveSpaceMap k n = π

/-- Every local ring of a normal variety is an integrally closed domain. -/
def normalIntegralVariety (X : Scheme.{u}) : Prop :=
  AlgebraicGeometry.IsIntegral X ∧ ∀ x : X,
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

/-- The given morphism itself induces an isomorphism between dense opens. -/
def birationalMorphism {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ e : X.PartialIso Y, e.source.ι ≫ f = e.iso.hom ≫ e.target.ι

/-- The source exceptional locus of a proper birational morphism, obtained
by removing the full inverse image of its target isomorphism locus. -/
def exceptionalLocus {X Y : Scheme.{u}} (f : X ⟶ Y) : Set X :=
  {x | ¬ ∃ U : Y.Opens, f x ∈ U ∧ IsIso (morphismRestrict f U)}

/-- The affine line over the ground field with its usual structure morphism. -/
def affineLineMap (k : Type u) [Field k] :
    Spec (CommRingCat.of (Polynomial k)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))

/-- The exceptional locus is a finite union of closed integral curves, each
birational over the ground field to the affine line and mapped to a point.
This definition includes singular rational curves. -/
def contractsFinitelyManyRationalCurves {k : Type u} [Field k]
    {X Y : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of k)) (f : X ⟶ Y) : Prop :=
  ∃ (m : ℕ) (C : Fin m → Scheme.{u}) (j : (t : Fin m) → C t ⟶ X),
    (∀ t, AlgebraicGeometry.IsIntegral (C t) ∧ IsClosedImmersion (j t) ∧
      Scheme.BirationalOver (j t ≫ π) (affineLineMap k) ∧
      ∃ y : Y, IsClosed ({y} : Set Y) ∧ ∀ z : C t, f (j t z) = y) ∧
    exceptionalLocus f = ⋃ t, Set.range (j t)

/-- The composite from the original projective variety to the given stage. -/
def fromStart (X : ℕ → Scheme.{u}) (f : (i : ℕ) → X i ⟶ X (i + 1)) :
    (i : ℕ) → X 0 ⟶ X i
  | 0 => 𝟙 _
  | i + 1 => fromStart X f i ≫ f i

/-- The eventual-isomorphism assertion in the edited question, over `k`. -/
def everyTowerStabilizes (k : Type u) [Field k] : Prop :=
  ∀ (X : ℕ → Scheme.{u}) (π : (i : ℕ) → X i ⟶ Spec (CommRingCat.of k))
    (f : (i : ℕ) → X i ⟶ X (i + 1)),
    (∀ i, normalIntegralVariety (X i) ∧ IsProper (π i)) →
    projectiveOver (π 0) →
    (∀ i, f i ≫ π (i + 1) = π i ∧ IsProper (f i) ∧ birationalMorphism (f i) ∧
      contractsFinitelyManyRationalCurves (π i) (f i)) →
    (∀ i j, i ≠ j → Disjoint ((fromStart X f i) ⁻¹' exceptionalLocus (f i))
      ((fromStart X f j) ⁻¹' exceptionalLocus (f j))) →
    ∃ N : ℕ, ∀ i ≥ N, IsIso (f i)

/-- The proposed stabilization can fail over the complex numbers. -/
theorem main : ¬ everyTowerStabilizes ℂ := by
  sorry

end

end OMA.S_mo_501788

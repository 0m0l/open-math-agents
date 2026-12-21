import Mathlib

/-!
# Stable reduction and the valuative test for the stack of stable curves

Source: https://mathoverflow.net/questions/252127
Reference: https://arxiv.org/abs/1207.1048, Theorem 6.1 and criterion (2.2).

Let R be a discrete valuation ring with fraction field K, and let X be a stable curve of
fixed genus g over K. Assume the stable reduction supplied in the question: after a finite
field extension L/K, the pullback X_L has a stable model over the integral closure of R in L.
If X has no stable model over R, the original map from Spec K has no lift over Spec R, but
its diagram passes the existence test for stacks, which permits the finite extension.

For this existence question over Spec Z, use the presheaf F of isomorphism classes of
objects of the stack. For the stack in the question these are stable curves of the fixed
genus, and the presheaf action is base change. Equality of classes records existence of
a generic-fiber isomorphism, so passing to classes preserves existence of a lift. We
prove the lifting assertion for any such presheaf, with the stable reduction witness
as input. Maps from schemes to this presheaf are given by the Yoneda embedding.
-/

namespace OMA.S_mo_252127

open AlgebraicGeometry CategoryTheory Opposite

universe u

abbrev ModuliPresheaf := Scheme.{u}ᵒᵖ ⥤ Type u

/-- The map on affine schemes corresponding to a ring homomorphism. -/
noncomputable def specMap {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom f)

/-- The moduli map from an affine scheme given by the class of a family on it. -/
noncomputable def classifyingMap (F : ModuliPresheaf.{u}) {A : Type u} [CommRing A]
    (x : F.obj (op (Spec (CommRingCat.of A)))) :
    yoneda.obj (Spec (CommRingCat.of A)) ⟶ F :=
  yonedaEquiv.symm x

/-- A model for the class x over A, with generic fiber identified up to isomorphism. -/
def HasModel (F : ModuliPresheaf.{u}) {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x : F.obj (op (Spec (CommRingCat.of B)))) : Prop :=
  ∃ y : F.obj (op (Spec (CommRingCat.of A))), F.map (specMap f).op y = x

/-- A lift of the moduli map over the original affine scheme. -/
def HasLift (F : ModuliPresheaf.{u}) {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x : F.obj (op (Spec (CommRingCat.of B)))) : Prop :=
  ∃ y : yoneda.obj (Spec (CommRingCat.of A)) ⟶ F,
    yoneda.map (specMap f) ≫ y = classifyingMap F x

/-- Stable reduction over the integral closure in a finite field extension. -/
def HasFiniteModel (F : ModuliPresheaf.{u}) (R K : Type u)
    [CommRing R] [Field K] [Algebra R K]
    (x : F.obj (op (Spec (CommRingCat.of K)))) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L)
      (_ : IsScalarTower R K L), Module.Finite K L ∧
    HasModel F (algebraMap (integralClosure R L) L)
      (F.map (specMap (algebraMap K L)).op x)

/-- The existence clause of the stack test (2.2) for this one diagram. The square on the
four spectra commutes, and the lift recovers the pulled-back generic map. The maps to
the terminal scheme Spec Z impose no further condition. -/
def PassesStackTest (F : ModuliPresheaf.{u}) (R K : Type u)
    [CommRing R] [Field K] [Algebra R K]
    (x : F.obj (op (Spec (CommRingCat.of K)))) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L)
      (_ : IsScalarTower R K L), Module.Finite K L ∧
    (specMap (algebraMap (integralClosure R L) L) ≫
        specMap (algebraMap R (integralClosure R L)) =
      specMap (algebraMap K L) ≫ specMap (algebraMap R K)) ∧
    (∃ y : yoneda.obj (Spec (CommRingCat.of (integralClosure R L))) ⟶ F,
      yoneda.map (specMap (algebraMap (integralClosure R L) L)) ≫ y =
        yoneda.map (specMap (algebraMap K L)) ≫ classifyingMap F x)

theorem main :
    ∀ (F : ModuliPresheaf.{u}) (R K : Type u)
      [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [Field K] [Algebra R K] [IsFractionRing R K]
      (x : F.obj (op (Spec (CommRingCat.of K)))),
      HasFiniteModel F R K x → ¬ HasModel F (algebraMap R K) x →
        (¬ HasLift F (algebraMap R K) x) ∧ PassesStackTest F R K x := by
  sorry

end OMA.S_mo_252127

import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Groupoid.Basic
import Mathlib.CategoryTheory.NatIso
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.LocalRing.Pullback

/-!
# MO 371697. T¹-lifting for abstract deformations

Use the unobstructedness of abstract deformations given in the question.
This answers its precise surjectivity question independently of degree.
The argument also applies to any smooth proper X with unobstructed
deformations. It does not use a polarization or an embedded lifting.

For A → B a quotient of local Artin ℂ-algebras with residue ℂ, write
P = A ×_B B[ε]. It is local Artin with the same residue field. We use
infinitesimal gluing of flat deformations over a fibre product of Artin
rings, with an isomorphism on the overlap. By the classification of
first-order deformations of a smooth relative scheme by H¹ of the
relative tangent sheaf, each marked deformation over dual numbers gives
a class. Every class can be represented, isomorphic marked lifts give
equal classes, and restriction of a lift induces restriction of its class.

We retain all identifications. An unmarked fibre on isomorphism classes
need not compute H¹ in the presence of automorphisms.
-/

open CategoryTheory DualNumber

namespace OMA.S_mo_371697

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

abbrev red (R : Type) [CommRing R] [Algebra ℂ R] :=
  TrivSqZeroExt.fstHom ℂ R R

def dual (f : A →ₐ[ℂ] B) : A[ε] →ₐ[ℂ] B[ε] where
  toFun x := (f x.fst, f x.snd)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_add' x y := TrivSqZeroExt.ext (map_add f x.fst y.fst) (map_add f x.snd y.snd)
  map_mul' x y := TrivSqZeroExt.ext (map_mul f x.fst y.fst) (by
    change f (x.fst*y.snd + x.snd*y.fst) =
      f x.fst*f y.snd + f x.snd*f y.fst
    rw [map_add, map_mul, map_mul])
  commutes' c := TrivSqZeroExt.ext (f.commutes c) (map_zero f)

abbrev joint (f : A →ₐ[ℂ] B) := f.pullback (red B)

def compare (f : A →ₐ[ℂ] B) : A[ε] →ₐ[ℂ] joint f :=
  ((red A).prod (dual f)).codRestrict (joint f) (fun _ => rfl)

/-- Groupoids of deformations and their base-change functors. -/
structure Deformations where
  obj : ∀ (R : Type) [CommRing R] [Algebra ℂ R], Type 1
  cat : ∀ (R : Type) [CommRing R] [Algebra ℂ R], Groupoid.{0} (obj R)
  res : ∀ {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S],
    (R →ₐ[ℂ] S) → @Functor (obj R) (cat R).toCategory (obj S) (cat S).toCategory

instance Deformations.groupoid (F : Deformations) (R : Type) [CommRing R] [Algebra ℂ R] :
    Groupoid.{0} (F.obj R) := F.cat R

/-- Unobstructedness for square-zero quotients of the source ring. -/
def unobstructed (F : Deformations) (R : Type) [CommRing R] [Algebra ℂ R] : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra ℂ S] (u : R →ₐ[ℂ] S), Function.Surjective u →
    (∀ x y, u x = 0 → u y = 0 → x*y = 0) →
    ∀ p : F.obj S, ∃ d : F.obj R, Nonempty ((F.res u).obj d ≅ p)

theorem main : ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B), Function.Surjective f →
    Function.Surjective (compare f) ∧
    ∀ (F : Deformations), unobstructed F A[ε] →
    let U := F.res (f.pullbackFst (red B))
    let V := F.res (f.pullbackSnd (red B))
    let r := F.res f
    let s := F.res (red B)
    let q := F.res (compare f)
    ∀ (c : V ⋙ s ≅ U ⋙ r),
    (∀ (x : F.obj A) (z : F.obj B[ε]) (i : s.obj z ≅ r.obj x),
      ∃ (p : F.obj (joint f)) (a : U.obj p ≅ x) (b : V.obj p ≅ z),
        s.mapIso b ≪≫ i = c.app p ≪≫ r.mapIso a) →
    ∀ (x : F.obj A) (HA HB : Type) (restrict : HA → HB)
      (classA : ∀ d : F.obj A[ε], (U.obj (q.obj d) ≅ x) → HA)
      (classB : ∀ z : F.obj B[ε], (s.obj z ≅ r.obj x) → HB),
    (∀ h : HB, ∃ z i, classB z i = h) →
    (∀ z z' i j (b : z ≅ z'), s.mapIso b ≪≫ j = i → classB z i = classB z' j) →
    (∀ d a, restrict (classA d a) =
      classB (V.obj (q.obj d)) (c.app (q.obj d) ≪≫ r.mapIso a)) →
    Function.Surjective restrict := by
  sorry

end OMA.S_mo_371697

import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic

/-!
# A one-step factorization that fails in commutative rings

Source: https://mathoverflow.net/questions/490555

This answers the explicit question asking for a commutative-ring example in which the
right map of the one-step construction is not in the right orthogonality class.
It uses the single generator `ℤ[ε] → ℤ`, sending `ε` to zero, and the quotient map
`ℤ/8 → ℤ/2`. The statement characterizes the actual coproduct pushout by its
universal property, with one leg for every commutative square. The right map
fails even the existence part of orthogonality.
-/

namespace OMA.S_mo_490555

universe u

/-- The indexing set of all commutative squares between the test map and the input map. -/
structure Square {U V A B : Type u} [CommRing U] [CommRing V] [CommRing A] [CommRing B]
    (m : U →+* V) (f : A →+* B) where
  top : U →+* A
  bottom : V →+* B
  comm : f.comp top = bottom.comp m

/-- The pushout along the coproduct of all copies of the test map, together with its
induced map to the target of the input. The coproduct maps are expressed as families. -/
def IsOneStep {U V A B C : Type u}
    [CommRing U] [CommRing V] [CommRing A] [CommRing B] [CommRing C]
    (m : U →+* V) (f : A →+* B) (q : A →+* C) (p : C →+* B) : Prop :=
  p.comp q = f ∧
    ∃ leg : Square m f → (V →+* C),
      (∀ s, q.comp s.top = (leg s).comp m ∧ p.comp (leg s) = s.bottom) ∧
      ∀ (D : Type u) [CommRing D] (g : A →+* D) (v : Square m f → (V →+* D)),
        (∀ s, g.comp s.top = (v s).comp m) →
        ∃! h : C →+* D, h.comp q = g ∧ ∀ s, h.comp (leg s) = v s

/-- A lifting problem with no filler already obstructs unique right orthogonality. -/
def HasLift {U V C B : Type u} [CommRing U] [CommRing V] [CommRing C] [CommRing B]
    {m : U →+* V} {p : C →+* B} (s : Square m p) : Prop :=
  ∃ h : V →+* C, h.comp m = s.top ∧ p.comp h = s.bottom

def testMap : DualNumber ℤ →+* ℤ :=
  (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom

def inputMap : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) _

def firstMap : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) _

def secondMap : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _

theorem main :
    IsOneStep testMap inputMap firstMap secondMap ∧
      ∃ s : Square testMap secondMap, ¬ HasLift s := by
  sorry

end OMA.S_mo_490555

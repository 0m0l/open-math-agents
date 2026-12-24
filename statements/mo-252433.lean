import Mathlib

/-!
# Can representable presheaves be made injectively fibrant?

Source: https://mathoverflow.net/questions/252433
Credit: @qadmium
Conventions: Meadows, arXiv:1809.00592v4, p. 7 (DK equivalences). Shulman, arXiv:1904.07004v2, Definition 8.1 and Example 8.4 (injective model structure). Riehl, arXiv:1904.00886v3, Theorem 3.5.1. Realizations are CW complexes, so Whitehead’s theorem applies.
-/

namespace OMA.S_mo_252433

open CategoryTheory MonoidalCategory
open scoped Simplicial

abbrev SimplicialCat := EnrichedCat.{0, 1, 0} SSet.{0}

def WeakEquivalence {X Y : SSet.{0}} (i : X ⟶ Y) : Prop :=
  let f := (SSet.toTop.map i).hom
  ∃ g : C(SSet.toTop.obj Y, SSet.toTop.obj X),
    ContinuousMap.Homotopic (g.comp f) (ContinuousMap.id _) ∧
    ContinuousMap.Homotopic (f.comp g) (ContinuousMap.id _)

def IsoInPiZero {A : Type} [EnrichedCategory SSet.{0} A] (x y : A) : Prop :=
  ∃ (f : (x ⟶[SSet.{0}] y) _⦋0⦌) (g : (y ⟶[SSet.{0}] x) _⦋0⦌),
    SSet.π₀.mk ((eComp SSet.{0} x y x).app (.op ⦋0⦌) (f, g)) =
      SSet.π₀.mk ((eId SSet.{0} x).app (.op ⦋0⦌) PUnit.unit) ∧
    SSet.π₀.mk ((eComp SSet.{0} y x y).app (.op ⦋0⦌) (g, f)) =
      SSet.π₀.mk ((eId SSet.{0} y).app (.op ⦋0⦌) PUnit.unit)

def DKMapExists (A B : SimplicialCat) : Prop :=
  ∃ F : EnrichedFunctor SSet.{0} A B,
    (∀ x y : A, WeakEquivalence (F.map x y)) ∧
    ∀ y : B, ∃ x : A, IsoInPiZero (F.obj x) y

structure SPre (A : SimplicialCat) where
  obj : A → SSet.{0}
  act (x y : A) : ((x ⟶[SSet.{0}] y) ⊗ obj y) ⟶ obj x
  unit (x : A) : (λ_ (obj x)).inv ≫ eId SSet.{0} x ▷ obj x ≫ act x x = 𝟙 _
  assoc (x y z : A) :
    (α_ _ _ _).inv ≫ eComp SSet.{0} x y z ▷ obj z ≫ act x z =
      (x ⟶[SSet.{0}] y) ◁ act y z ≫ act x y

variable {A : SimplicialCat}

noncomputable def representable (A : SimplicialCat) (a : A) : SPre A where
  obj x := x ⟶[SSet.{0}] a
  act x y := eComp SSet.{0} x y a
  unit x := e_id_comp SSet.{0} x a
  assoc x y z := e_assoc SSet.{0} x y z a

structure Transformation (P Q : SPre A) where
  app (x : A) : P.obj x ⟶ Q.obj x
  naturality (x y : A) :
    P.act x y ≫ app x = (x ⟶[SSet.{0}] y) ◁ app y ≫ Q.act x y

def InjectivelyFibrant (R : SPre A) : Prop :=
  ∀ (P Q : SPre A) (i : Transformation P Q),
    (∀ x : A, Mono (i.app x) ∧ WeakEquivalence (i.app x)) →
    ∀ f : Transformation P R, ∃ g : Transformation Q R,
      ∀ x : A, i.app x ≫ g.app x = f.app x

theorem main :
    ∀ C : SimplicialCat, ∃ D : SimplicialCat,
      Relation.EqvGen DKMapExists C D ∧
      ∀ a : D, InjectivelyFibrant (representable D a) := by
  sorry

end OMA.S_mo_252433

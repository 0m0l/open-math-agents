import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_301951

/-!
# Formalization of MathOverflow 301951: Extending a functor up to homotopy

Consider a functor between small categories i : A -> B which is faithful, not full, and
bijective on objects, and a functor F : A -> M into a category M equipped with a homotopy
congruence ~ and canonical localization/homotopy category functor gamma : M -> Ho(M).

We formalize:
1. Homotopy rectification / transport theorem: if i : A -> B is bijective on objects and
   F : A -> M is levelwise homotopy-equivalent (natural in Ho(M)) to Gbar o i for a strict
   functor Gbar : B -> M, then gamma o F extends strictly to a functor Fbar' : B -> Ho(M)
   with Fbar' o i = gamma o F.
2. Strict-extension functoriality and square-root obstruction: every strict extension
   Fbar : B -> M induces a homotopy extension gamma o Fbar : B -> Ho(M), and any strict
   extension forces every endomorphism square-root relation g o g = i(f) in B to admit a
   strict square-root witness h o h = F(f) in M.
3. Positive witness of the exact MO-301951 phenomenon: there exist small categories A, B,
   a faithful, non-full, bijective-on-objects functor i : A -> B, a homotopy category (M, ~)
   with non-trivial homotopy relation and non-collapsed Ho(M), and a functor F : A -> M such
   that F admits NO strict extension to B, yet gamma o F admits a non-constant extension
   Fbar' : B -> Ho(M) with Fbar' o i = gamma o F.
4. Negative / sharpness witness: for a faithful, non-full, bijective-on-objects functor
   i : A -> B and non-trivial (M, ~), there exists a functor G : A -> M that admits NO
   extension even to Ho(M).
-/

/-! ### Part A: Small Categories, Functors, and Extension Predicates -/

/-- Small category (objects and morphisms in Type). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Composition of functors G o F. -/
def funComp {C D E : SmallCat} (G : CatFunctor D E) (F : CatFunctor C D) : CatFunctor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- A functor i : A -> B is faithful if it is injective on every Hom-set. -/
def IsFaithful {A B : SmallCat} (i : CatFunctor A B) : Prop :=
  ∀ {X Y : A.Obj} (f g : A.Hom X Y), i.map f = i.map g → f = g

/-- A functor i : A -> B is full if it is surjective on every Hom-set. -/
def IsFull {A B : SmallCat} (i : CatFunctor A B) : Prop :=
  ∀ {X Y : A.Obj} (g : B.Hom (i.obj X) (i.obj Y)), ∃ f : A.Hom X Y, i.map f = g

/-- A functor i : A -> B is bijective on objects if i.obj has a two-sided inverse. -/
def IsBijectiveOnObj {A B : SmallCat} (i : CatFunctor A B) : Prop :=
  ∃ inv : B.Obj → A.Obj,
    (∀ a : A.Obj, inv (i.obj a) = a) ∧
    (∀ b : B.Obj, i.obj (inv b) = b)

/-! ### Part B: Homotopy Categories via Categorical Congruences -/

/-- A homotopy congruence on a small category M (as on bifibrant objects of a model category). -/
structure HomotopyRel (M : SmallCat) where
  rel : ∀ {X Y : M.Obj}, M.Hom X Y → M.Hom X Y → Prop
  refl : ∀ {X Y : M.Obj} (f : M.Hom X Y), rel f f
  symm : ∀ {X Y : M.Obj} {f g : M.Hom X Y}, rel f g → rel g f
  trans : ∀ {X Y : M.Obj} {f g h : M.Hom X Y}, rel f g → rel g h → rel f h
  comp_compat : ∀ {X Y Z : M.Obj} {g1 g2 : M.Hom Y Z} {f1 f2 : M.Hom X Y},
    rel g1 g2 → rel f1 f2 → rel (M.comp g1 f1) (M.comp g2 f2)

def htpySetoid (M : SmallCat) (H : HomotopyRel M) (X Y : M.Obj) : Setoid (M.Hom X Y) where
  r := H.rel
  iseqv := ⟨H.refl, H.symm, H.trans⟩

/-- Homotopy category Ho(M) = M / ~ obtained by quotienting Hom-sets by homotopy. -/
def HoCat (M : SmallCat) (H : HomotopyRel M) : SmallCat where
  Obj := M.Obj
  Hom := fun X Y => Quotient (htpySetoid M H X Y)
  id := fun X => Quotient.mk (htpySetoid M H X X) (M.id X)
  comp := fun {X Y Z} =>
    Quotient.lift₂
      (fun (g : M.Hom Y Z) (f : M.Hom X Y) => Quotient.mk (htpySetoid M H X Z) (M.comp g f))
      (fun _ _ _ _ hg hf => Quotient.sound (H.comp_compat hg hf))
  id_comp := fun f =>
    Quotient.inductionOn f (fun f0 => by
      change Quotient.mk (htpySetoid M H _ _) (M.comp (M.id _) f0) =
             Quotient.mk (htpySetoid M H _ _) f0
      rw [M.id_comp])
  comp_id := fun f =>
    Quotient.inductionOn f (fun f0 => by
      change Quotient.mk (htpySetoid M H _ _) (M.comp f0 (M.id _)) =
             Quotient.mk (htpySetoid M H _ _) f0
      rw [M.comp_id])
  comp_assoc := fun h g f =>
    Quotient.inductionOn₃ h g f (fun h0 g0 f0 => by
      change Quotient.mk (htpySetoid M H _ _) (M.comp (M.comp h0 g0) f0) =
             Quotient.mk (htpySetoid M H _ _) (M.comp h0 (M.comp g0 f0))
      rw [M.comp_assoc])

/-- Canonical homotopy-category projection functor gamma : M -> Ho(M). -/
def hoProj (M : SmallCat) (H : HomotopyRel M) : CatFunctor M (HoCat M H) where
  obj := fun X => X
  map := fun f => Quotient.mk (htpySetoid M H _ _) f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Levelwise homotopy equivalence F => Gbar o i, natural in Ho(M). -/
structure LevelwiseHtpyEquiv {A B M : SmallCat} (H : HomotopyRel M)
    (i : CatFunctor A B) (F : CatFunctor A M) (Gbar : CatFunctor B M) where
  toHom : ∀ a : A.Obj, M.Hom (F.obj a) (Gbar.obj (i.obj a))
  invHom : ∀ a : A.Obj, M.Hom (Gbar.obj (i.obj a)) (F.obj a)
  inv_comp_to : ∀ a : A.Obj, H.rel (M.comp (invHom a) (toHom a)) (M.id (F.obj a))
  to_comp_inv : ∀ a : A.Obj, H.rel (M.comp (toHom a) (invHom a)) (M.id (Gbar.obj (i.obj a)))
  natural_ho : ∀ {a1 a2 : A.Obj} (f : A.Hom a1 a2),
    H.rel (M.comp (toHom a2) (F.map f)) (M.comp (Gbar.map (i.map f)) (toHom a1))

/-- Non-triviality of a homotopy category (M, H): the homotopy relation identifies at least two
    distinct parallel morphisms, yet does not collapse all parallel morphisms in Ho(M). -/
def IsNonTrivialHtpyCat (M : SmallCat) (H : HomotopyRel M) : Prop :=
  (∃ (X Y : M.Obj) (u v : M.Hom X Y), u ≠ v ∧ H.rel u v) ∧
  (∃ (X Y : M.Obj) (u v : M.Hom X Y), ¬ H.rel u v)

/-- Main theorem of MathOverflow 301951 (Extending a functor up to homotopy):
    (1) Homotopy rectification / transport theorem: for any bijective-on-objects functor
        i : A -> B, any homotopy category (M, H), any functor F : A -> M, and any strict
        functor Gbar : B -> M connected to F by a levelwise homotopy equivalence
        eta : F => Gbar o i natural in Ho(M), the composite hoProj M H o F extends strictly
        to a functor Fbar' : B -> Ho(M) with Fbar' o i = hoProj M H o F.
    (2) Strict-extension functoriality and square-root obstruction: every strict extension
        Fbar : B -> M of F induces a homotopy extension hoProj M H o Fbar of hoProj M H o F,
        and any strict extension forces every endomorphism square-root equation g o g = i(f)
        in B to admit a strict square-root witness h o h = F(f) in M.
    (3) Positive witness of the MO-301951 phenomenon: there exist small categories A, B,
        a faithful, non-full, bijective-on-objects functor i : A -> B, a non-trivial homotopy
        category (M, H), and a functor F : A -> M such that NO strict extension Fbar : B -> M
        satisfies Fbar o i = F, yet there EXISTS a non-constant homotopy extension
        Fbar' : B -> Ho(M) satisfying Fbar' o i = hoProj M H o F.
    (4) Negative / sharpness witness: there exist small categories A, B, a faithful, non-full,
        bijective-on-objects functor i : A -> B, a non-trivial homotopy category (M, H), and a
        functor G : A -> M that admits NO extension even to Ho(M). -/
theorem main :
    -- (1) Homotopy rectification / transport along bijective-on-objects i : A -> B
    (∀ (A B M : SmallCat) (H : HomotopyRel M) (i : CatFunctor A B)
      (F : CatFunctor A M) (Gbar : CatFunctor B M),
      IsBijectiveOnObj i →
      LevelwiseHtpyEquiv H i F Gbar →
      ∃ Fbar' : CatFunctor B (HoCat M H),
        funComp Fbar' i = funComp (hoProj M H) F) ∧
    -- (2) Strict extension induces homotopy extension, and obeys strict square-root obstruction
    (∀ (A B M : SmallCat) (H : HomotopyRel M) (i : CatFunctor A B) (F : CatFunctor A M),
      (∀ Fbar : CatFunctor B M, funComp Fbar i = F →
        funComp (funComp (hoProj M H) Fbar) i = funComp (hoProj M H) F) ∧
      (∀ (Fbar : CatFunctor B M), funComp Fbar i = F →
        ∀ (a : A.Obj) (f : A.Hom a a) (g : B.Hom (i.obj a) (i.obj a)),
          B.comp g g = i.map f →
          ∃ h : M.Hom (F.obj a) (F.obj a), M.comp h h = F.map f)) ∧
    -- (3) Positive witness of MO-301951: no strict extension, yet non-constant Ho(M) extension
    (∃ (A B M : SmallCat) (H : HomotopyRel M) (i : CatFunctor A B) (F : CatFunctor A M),
      IsFaithful i ∧ ¬ IsFull i ∧ IsBijectiveOnObj i ∧
      IsNonTrivialHtpyCat M H ∧
      (¬ ∃ Fbar : CatFunctor B M, funComp Fbar i = F) ∧
      (∃ Fbar' : CatFunctor B (HoCat M H),
        funComp Fbar' i = funComp (hoProj M H) F ∧
        ∃ (X Y : B.Obj) (g1 g2 : B.Hom X Y), Fbar'.map g1 ≠ Fbar'.map g2)) ∧
    -- (4) Negative witness: obstruction even in Ho(M)
    (∃ (A B M : SmallCat) (H : HomotopyRel M) (i : CatFunctor A B) (G : CatFunctor A M),
      IsFaithful i ∧ ¬ IsFull i ∧ IsBijectiveOnObj i ∧
      IsNonTrivialHtpyCat M H ∧
      (¬ ∃ Gbar' : CatFunctor B (HoCat M H),
        funComp Gbar' i = funComp (hoProj M H) G)) := by
  sorry

end OMA.S_mo_301951

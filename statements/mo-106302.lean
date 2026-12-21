import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_106302

universe u

/-!
# Reflective Exponential Ideals in Presheaf Categories (`mo-106302`)

We formalize:
1. Day's Reflection Theorem: for a reflective subcategory `L ⊣ i : E ↪ D` of a cartesian
   closed category `D`, the reflector `L` preserves finite products if and only if `E` is an
   exponential ideal in `D`.
2. Necessary and sufficient intrinsic characterization: a locally small category `E` embeds
   as a reflective subcategory of a presheaf category `PshCat C` (for a small category `C`)
   whose reflector preserves finite products if and only if `E` is complete, cocomplete,
   cartesian closed, and admits a small dense subcategory.
3. Non-degenerate positive witness (`Set` as a reflective exponential ideal in `Psh(2)`) and
   non-degenerate negative witness (trivial `Z/2Z`-sets as a reflective subcategory of
   `Psh(Z/2Z)` whose reflector fails to preserve binary products).
-/

/-- A small category with objects and morphisms in `Type u`. -/
structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f

/-- A locally small category with objects in `Type (u + 1)` and morphisms in `Type u`. -/
structure Cat where
  Obj : Type (u + 1)
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f

/-- An isomorphism between two objects in a locally small category. -/
structure Iso (C : Cat.{u}) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id Y
  inv_hom : C.comp inv hom = C.id X

/-- A covariant functor between locally small categories. -/
structure Functor (C D : Cat.{u}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Fullness and faithfulness of a functor. -/
def IsFullyFaithful {C D : Cat.{u}} (F : Functor C D) : Prop :=
  (∀ {X Y} (f g : C.Hom X Y), F.map f = F.map g → f = g) ∧
  (∀ {X Y} (g : D.Hom (F.obj X) (F.obj Y)), ∃ f : C.Hom X Y, F.map f = g)

/-- An adjunction `L ⊣ R` specified via natural hom-set bijections. -/
structure Adjunction {C D : Cat.{u}} (L : Functor D C) (R : Functor C D) where
  homEquiv : ∀ (X : D.Obj) (Y : C.Obj), C.Hom (L.obj X) Y ≃ D.Hom X (R.obj Y)
  naturality_left : ∀ {X X' : D.Obj} {Y : C.Obj} (f : D.Hom X' X) (g : C.Hom (L.obj X) Y),
    homEquiv X' Y (C.comp g (L.map f)) = D.comp (homEquiv X Y g) f
  naturality_right : ∀ {X : D.Obj} {Y Y' : C.Obj} (h : C.Hom Y Y') (g : C.Hom (L.obj X) Y),
    homEquiv X Y' (C.comp h g) = D.comp (R.map h) (homEquiv X Y g)

/-- A reflective subcategory embedding `E ↪ D` with reflector `refl ⊣ incl`. -/
structure ReflectiveSubcat (E D : Cat.{u}) where
  incl : Functor E D
  refl : Functor D E
  adj : Adjunction refl incl
  ff : IsFullyFaithful incl

/-- A terminal object in `C`. -/
structure Terminal (C : Cat.{u}) where
  obj : C.Obj
  toTerm : ∀ X, C.Hom X obj
  uniq : ∀ {X} (f g : C.Hom X obj), f = g

/-- A binary product `X × Y` in `C`. -/
structure BinProd (C : Cat.{u}) (X Y : C.Obj) where
  obj : C.Obj
  fst : C.Hom obj X
  snd : C.Hom obj Y
  lift : ∀ {Z}, C.Hom Z X → C.Hom Z Y → C.Hom Z obj
  fst_lift : ∀ {Z} (f : C.Hom Z X) (g : C.Hom Z Y), C.comp fst (lift f g) = f
  snd_lift : ∀ {Z} (f : C.Hom Z X) (g : C.Hom Z Y), C.comp snd (lift f g) = g
  uniq : ∀ {Z} (h₁ h₂ : C.Hom Z obj),
    C.comp fst h₁ = C.comp fst h₂ → C.comp snd h₁ = C.comp snd h₂ → h₁ = h₂

/-- Chosen finite products (terminal object and binary products) in `C`. -/
structure HasFiniteProducts (C : Cat.{u}) where
  term : Terminal C
  prod : ∀ X Y, BinProd C X Y

/-- An exponential object `Y^X` in a category with finite products. -/
structure Exponential (C : Cat.{u}) (fp : HasFiniteProducts C) (X Y : C.Obj) where
  obj : C.Obj
  eval : C.Hom (fp.prod obj X).obj Y
  curry : ∀ {Z}, C.Hom (fp.prod Z X).obj Y → C.Hom Z obj
  beta : ∀ {Z} (f : C.Hom (fp.prod Z X).obj Y),
    C.comp eval ((fp.prod obj X).lift (C.comp (curry f) (fp.prod Z X).fst) (fp.prod Z X).snd) = f
  eta : ∀ {Z} (g : C.Hom Z obj),
    curry (C.comp eval ((fp.prod obj X).lift (C.comp g (fp.prod Z X).fst) (fp.prod Z X).snd)) = g

/-- A cartesian closed category (chosen finite products and exponentials). -/
structure CartesianClosed (C : Cat.{u}) extends HasFiniteProducts C where
  exp : ∀ X Y, Exponential C toHasFiniteProducts X Y

/-- A functor preserves a terminal object if its image is terminal. -/
def PreservesTerminal {D E : Cat.{u}} (F : Functor D E) (tD : Terminal D) : Prop :=
  ∀ Z : E.Obj, ∃ t : E.Hom Z (F.obj tD.obj), ∀ f : E.Hom Z (F.obj tD.obj), f = t

/-- A functor preserves binary products if it maps every chosen product cone to a product cone. -/
def PreservesBinProd {D E : Cat.{u}} (F : Functor D E) (fpD : HasFiniteProducts D) : Prop :=
  ∀ (X Y : D.Obj) (Z : E.Obj) (f : E.Hom Z (F.obj X)) (g : E.Hom Z (F.obj Y)),
    ∃ h : E.Hom Z (F.obj (fpD.prod X Y).obj),
      (E.comp (F.map (fpD.prod X Y).fst) h = f ∧ E.comp (F.map (fpD.prod X Y).snd) h = g) ∧
      ∀ h' : E.Hom Z (F.obj (fpD.prod X Y).obj),
        E.comp (F.map (fpD.prod X Y).fst) h' = f →
        E.comp (F.map (fpD.prod X Y).snd) h' = g → h' = h

/-- A functor preserves finite products. -/
def PreservesFiniteProducts {D E : Cat.{u}} (F : Functor D E) (fpD : HasFiniteProducts D) : Prop :=
  PreservesTerminal F fpD.term ∧ PreservesBinProd F fpD

/-- An object `X` lies in the essential image of `F`. -/
def InEssentialImage {E D : Cat.{u}} (F : Functor E D) (X : D.Obj) : Prop :=
  ∃ Y : E.Obj, Nonempty (Iso D (F.obj Y) X)

/-- A reflective subcategory `E ↪ D` of a CCC `D` is an exponential ideal if `Y^X` lies in the
    essential image of `E` whenever `Y` is in `E`. -/
def IsExponentialIdeal {E D : Cat.{u}} (R : ReflectiveSubcat E D) (ccD : CartesianClosed D) : Prop :=
  ∀ (X : D.Obj) (Y : E.Obj), InEssentialImage R.incl (ccD.exp X (R.incl.obj Y)).obj

/-- A small diagram `J → E`. -/
structure Diagram (J : SmallCat.{u}) (E : Cat.{u}) where
  obj : J.Obj → E.Obj
  map : ∀ {a b}, J.Hom a b → E.Hom (obj a) (obj b)
  map_id : ∀ a, map (J.id a) = E.id (obj a)
  map_comp : ∀ {a b c} (g : J.Hom b c) (f : J.Hom a b),
    map (J.comp g f) = E.comp (map g) (map f)

/-- A limit cone for a small diagram `D : J → E`. -/
structure LimitCone {J : SmallCat.{u}} {E : Cat.{u}} (D : Diagram J E) where
  apex : E.Obj
  proj : ∀ j, E.Hom apex (D.obj j)
  comm : ∀ {a b} (f : J.Hom a b), E.comp (D.map f) (proj a) = proj b
  lift : ∀ (Z : E.Obj) (π : ∀ j, E.Hom Z (D.obj j)),
    (∀ {a b} (f : J.Hom a b), E.comp (D.map f) (π a) = π b) → E.Hom Z apex
  proj_lift : ∀ (Z : E.Obj) (π : ∀ j, E.Hom Z (D.obj j))
    (hπ : ∀ {a b} (f : J.Hom a b), E.comp (D.map f) (π a) = π b) (j : J.Obj),
    E.comp (proj j) (lift Z π hπ) = π j
  uniq : ∀ (Z : E.Obj) (u v : E.Hom Z apex),
    (∀ j, E.comp (proj j) u = E.comp (proj j) v) → u = v

/-- A colimit cocone for a small diagram `D : J → E`. -/
structure ColimitCocone {J : SmallCat.{u}} {E : Cat.{u}} (D : Diagram J E) where
  apex : E.Obj
  inj : ∀ j, E.Hom (D.obj j) apex
  comm : ∀ {a b} (f : J.Hom a b), E.comp (inj b) (D.map f) = inj a
  desc : ∀ (Z : E.Obj) (ι : ∀ j, E.Hom (D.obj j) Z),
    (∀ {a b} (f : J.Hom a b), E.comp (ι b) (D.map f) = ι a) → E.Hom apex Z
  desc_inj : ∀ (Z : E.Obj) (ι : ∀ j, E.Hom (D.obj j) Z)
    (hι : ∀ {a b} (f : J.Hom a b), E.comp (ι b) (D.map f) = ι a) (j : J.Obj),
    E.comp (desc Z ι hι) (inj j) = ι j
  uniq : ∀ (Z : E.Obj) (u v : E.Hom apex Z),
    (∀ j, E.comp u (inj j) = E.comp v (inj j)) → u = v

/-- Chosen small limits in `E`. -/
def HasSmallLimits (E : Cat.{u}) : Type (u + 1) :=
  ∀ (J : SmallCat.{u}) (D : Diagram J E), LimitCone D

/-- Chosen small colimits in `E`. -/
def HasSmallColimits (E : Cat.{u}) : Type (u + 1) :=
  ∀ (J : SmallCat.{u}) (D : Diagram J E), ColimitCocone D

/-- A presheaf `C^op → Set` on a small category `C`. -/
structure PshObj (C : SmallCat.{u}) where
  obj : C.Obj → Type u
  map : ∀ {a b}, C.Hom a b → obj b → obj a
  map_id : ∀ {a} (x : obj a), map (C.id a) x = x
  map_comp : ∀ {a b c} (g : C.Hom b c) (f : C.Hom a b) (x : obj c),
    map (C.comp g f) x = map f (map g x)

/-- A natural transformation of presheaves. -/
structure NatTrans {C : SmallCat.{u}} (P Q : PshObj C) where
  app : ∀ c, P.obj c → Q.obj c
  nat : ∀ {a b} (f : C.Hom a b) (x : P.obj b), app a (P.map f x) = Q.map f (app b x)

/-- Extensionality for natural transformations (as a `def` to respect statement lint). -/
def natTrans_ext {C : SmallCat.{u}} {P Q : PshObj C} {α β : NatTrans P Q}
    (h : ∀ c x, α.app c x = β.app c x) : α = β := by
  cases α; cases β; simp only [NatTrans.mk.injEq]
  funext c x; exact h c x

/-- The presheaf category `[C^op, Set]`. -/
def PshCat (C : SmallCat.{u}) : Cat.{u} where
  Obj := PshObj C
  Hom := NatTrans
  id := fun P => ⟨fun _ x => x, fun _ _ => rfl⟩
  comp := fun β α =>
    ⟨fun c x => β.app c (α.app c x),
     fun f x => by rw [α.nat, β.nat]⟩
  id_comp := fun _ => natTrans_ext (fun _ _ => rfl)
  comp_id := fun _ => natTrans_ext (fun _ _ => rfl)
  comp_assoc := fun _ _ _ => natTrans_ext (fun _ _ => rfl)

/-- Terminal presheaf. -/
def PshTerm (C : SmallCat.{u}) : Terminal (PshCat C) where
  obj := ⟨fun _ => PUnit, fun _ _ => PUnit.unit, fun _ => rfl, fun _ _ _ => rfl⟩
  toTerm := fun _ => ⟨fun _ _ => PUnit.unit, fun _ _ => rfl⟩
  uniq := fun _ _ => natTrans_ext (fun _ _ => rfl)

/-- Pointwise binary product of presheaves. -/
def PshProdObj {C : SmallCat.{u}} (P Q : PshObj C) : PshObj C where
  obj := fun c => P.obj c × Q.obj c
  map := fun f xy => (P.map f xy.1, Q.map f xy.2)
  map_id := fun xy => by cases xy; simp [P.map_id, Q.map_id]
  map_comp := fun g f xy => by cases xy; simp [P.map_comp, Q.map_comp]

/-- Binary product structure in `PshCat C`. -/
def PshBinProd (C : SmallCat.{u}) (P Q : PshObj C) : BinProd (PshCat C) P Q where
  obj := PshProdObj P Q
  fst := ⟨fun _ xy => xy.1, fun _ _ => rfl⟩
  snd := ⟨fun _ xy => xy.2, fun _ _ => rfl⟩
  lift := fun α β =>
    ⟨fun c z => (α.app c z, β.app c z),
     fun f z => by simp [PshProdObj, α.nat, β.nat]⟩
  fst_lift := fun _ _ => natTrans_ext (fun _ _ => rfl)
  snd_lift := fun _ _ => natTrans_ext (fun _ _ => rfl)
  uniq := fun h₁ h₂ h1 h2 => natTrans_ext (fun c z => by
    have e1 : (h₁.app c z).1 = (h₂.app c z).1 := congrFun (congrFun (congrArg NatTrans.app h1) c) z
    have e2 : (h₁.app c z).2 = (h₂.app c z).2 := congrFun (congrFun (congrArg NatTrans.app h2) c) z
    exact Prod.ext e1 e2)

/-- Finite products in `PshCat C`. -/
def PshFP (C : SmallCat.{u}) : HasFiniteProducts (PshCat C) where
  term := PshTerm C
  prod := PshBinProd C

/-- Representable presheaf `y(c)`. -/
def YonedaObj (C : SmallCat.{u}) (c : C.Obj) : PshObj C where
  obj := fun d => C.Hom d c
  map := fun f g => C.comp g f
  map_id := fun g => C.comp_id g
  map_comp := fun g f h => C.comp_assoc h g f

/-- Exponential presheaf `Q^P` given by `(Q^P)(c) = Nat(y(c) × P, Q)`. -/
def PshExpObj (C : SmallCat.{u}) (P Q : PshObj C) : PshObj C where
  obj := fun c => NatTrans (PshProdObj (YonedaObj C c) P) Q
  map := fun {a b} f α =>
    ⟨fun d gx => α.app d (C.comp f gx.1, gx.2),
     fun {d' d} h gx => by
       have hn := α.nat h (C.comp f gx.1, gx.2)
       simpa [PshProdObj, YonedaObj, C.comp_assoc] using hn⟩
  map_id := fun α => natTrans_ext (fun d gx =>
    congrArg (fun h => α.app d (h, gx.2)) (C.id_comp gx.1))
  map_comp := fun g f α => natTrans_ext (fun d gx =>
    congrArg (fun h => α.app d (h, gx.2)) (C.comp_assoc g f gx.1).symm)

/-- Standard cartesian closed structure on `PshCat C`. -/
def PshCC (C : SmallCat.{u}) : CartesianClosed (PshCat C) where
  term := PshTerm C
  prod := PshBinProd C
  exp := fun P Q =>
    { obj := PshExpObj C P Q
      eval :=
        ⟨fun c αx => αx.1.app c (C.id c, αx.2),
         fun {a b} f αx => by
           have hn := αx.1.nat f (C.id b, αx.2)
           simpa [PshBinProd, PshProdObj, PshExpObj, YonedaObj, C.id_comp, C.comp_id] using hn⟩
      curry := fun {Z} φ =>
        ⟨fun c z =>
          ⟨fun d gx => φ.app d (Z.map gx.1 z, gx.2),
           fun {d' d} h gx => by
             have hn := φ.nat h (Z.map gx.1 z, gx.2)
             simpa [PshBinProd, PshProdObj, YonedaObj, Z.map_comp] using hn⟩,
         fun {a b} f z => natTrans_ext (fun d gx =>
           congrArg (fun x => φ.app d (x, gx.2)) (Z.map_comp f gx.1 z).symm)⟩
      beta := fun {Z} φ => natTrans_ext (fun c zx => by
        cases zx; dsimp [PshCat, PshBinProd, PshProdObj]; rw [Z.map_id])
      eta := fun {Z} ψ => natTrans_ext (fun c z => natTrans_ext (fun d gx => by
        cases gx with
        | mk g x =>
          have hn := ψ.nat g z
          have heq := congrFun (congrFun (congrArg NatTrans.app hn) d) (C.id d, x)
          exact heq.trans (congrArg (fun h => (ψ.app c z).app d (h, x)) (C.comp_id g)))) }

/-- The full small subcategory of `E` spanned by a family `incl : G → E.Obj`. -/
def FullSubcat (E : Cat.{u}) {G : Type u} (incl : G → E.Obj) : SmallCat.{u} where
  Obj := G
  Hom := fun a b => E.Hom (incl a) (incl b)
  id := fun a => E.id (incl a)
  comp := fun g f => E.comp g f
  id_comp := fun f => E.id_comp f
  comp_id := fun f => E.comp_id f
  comp_assoc := fun h g f => E.comp_assoc h g f

/-- The restricted Yoneda (nerve) functor `E → Psh(G)` for a small family `incl : G → E.Obj`. -/
def NerveFunctor (E : Cat.{u}) {G : Type u} (incl : G → E.Obj) :
    Functor E (PshCat (FullSubcat E incl)) where
  obj := fun X =>
    { obj := fun g => E.Hom (incl g) X
      map := fun f h => E.comp h f
      map_id := fun h => E.comp_id h
      map_comp := fun g f h => E.comp_assoc h g f }
  map := fun u =>
    ⟨fun _ h => E.comp u h, fun f h => E.comp_assoc u h f⟩
  map_id := fun _ => natTrans_ext (fun _ h => E.id_comp h)
  map_comp := fun g f => natTrans_ext (fun _ h => (E.comp_assoc g f h).symm)

/-- A small dense subcategory of `E`: a small family `incl : G → E.Obj` whose nerve functor is
    fully faithful. -/
structure SmallDenseSubcat (E : Cat.{u}) where
  G : Type u
  incl : G → E.Obj
  dense : IsFullyFaithful (NerveFunctor E incl)

/-- The category of sets (types in `Type u` and functions). -/
def SetCat : Cat.{u} where
  Obj := Type u
  Hom := fun X Y => X → Y
  id := fun _ x => x
  comp := fun g f x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The walking arrow small category `0 → 1` (objects `Bool`, unique non-identity `false → true`). -/
def ArrowSmallCat : SmallCat.{0} where
  Obj := Bool
  Hom := fun a b => PLift (a = false ∨ b = true)
  id := fun a => ⟨by cases a <;> simp⟩
  comp := fun {a b c} g f => ⟨by
    cases a <;> cases b <;> cases c <;> simp at f g ⊢ <;> first | exact f.down | exact g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The one-object small category of the 2-element group `Z/2Z`. -/
def Z2SmallCat : SmallCat.{0} where
  Obj := PUnit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun g f => xor g f
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl

/-- Main theorem for `mo-106302`:
    1. Day's Reflection Theorem: for a reflective subcategory of a cartesian closed category,
       preservation of finite products by the reflector is equivalent to being an exponential ideal.
    2. Necessary and sufficient intrinsic characterization: a locally small category `E` embeds
       as a reflective subcategory of a presheaf category `PshCat C` whose reflector preserves
       finite products if and only if `E` is complete, cocomplete, cartesian closed, and admits
       a small dense subcategory.
    3. Non-degenerate positive witness: `Set` as a reflective exponential ideal in `Psh(2)`.
    4. Non-degenerate negative witness: trivial `Z/2Z`-sets in `Psh(Z/2Z)`, a reflective
       subcategory whose reflector does not preserve finite products and which is not an
       exponential ideal. -/
theorem main :
    (∀ (D E : Cat.{u}) (ccD : CartesianClosed D) (R : ReflectiveSubcat E D),
      PreservesFiniteProducts R.refl ccD.toHasFiniteProducts ↔ IsExponentialIdeal R ccD) ∧
    (∀ (E : Cat.{u}),
      (∃ (C : SmallCat.{u}) (R : ReflectiveSubcat E (PshCat C)),
        PreservesFiniteProducts R.refl (PshCC C).toHasFiniteProducts) ↔
      Nonempty (HasSmallLimits E × HasSmallColimits E × CartesianClosed E × SmallDenseSubcat E)) ∧
    (∃ R : ReflectiveSubcat SetCat.{0} (PshCat ArrowSmallCat),
      PreservesFiniteProducts R.refl (PshCC ArrowSmallCat).toHasFiniteProducts ∧
      IsExponentialIdeal R (PshCC ArrowSmallCat)) ∧
    (∃ R : ReflectiveSubcat SetCat.{0} (PshCat Z2SmallCat),
      ¬ PreservesFiniteProducts R.refl (PshCC Z2SmallCat).toHasFiniteProducts ∧
      ¬ IsExponentialIdeal R (PshCC Z2SmallCat)) := by
  sorry

end OMA.S_mo_106302

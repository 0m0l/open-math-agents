import Mathlib.Init

/-!
# MathOverflow 245484: "2-Sheafification" with Values in Non-Cat 2-Categories

This file formalizes a four-part first-principles theory answering MathOverflow 245484
on 2-sheafification (stackification) for 2-presheaves valued in 2-categories other than `Cat`,
including 2-categories with extra algebraic structure (such as monoidal categories) and
general target 2-categories satisfying 2-categorical descent-limit and exactness conditions:

1. **General 2-Monadic Lifting of 2-Sheafification**: Given a reflective sub-2-category
   (2-sheafification reflection `L ⊣ i`) on a 2-category `K` and a strict 2-monad `M` on `K`
   equipped with a compatible lifting `T ∘ L ⇒ L ∘ T`, the reflection lifts to a
   genuine 2-sheafification reflection `L^M ⊣ i^M` on the 2-category `AlgTwoCat M` of `M`-algebras
   whose underlying sheafification agrees on the nose with `L`.
2. **Monoidal-Category-Valued 2-Presheaves (`MonCat2`)**: For any Grothendieck site `S`:
   - The forgetful 2-functor `MonCat2 → Cat2` creates 2-sheaves (a `MonCat2`-valued 2-presheaf
     is a `MonCat2`-sheaf iff its underlying `Cat2`-valued 2-presheaf is a `Cat2`-sheaf).
   - Any finite-product-preserving 2-sheafification reflection on `PshvTwoCat S.base Cat2`
     canonically lifts to a genuine 2-sheafification reflection on `PshvTwoCat S.base MonCat2`
     whose underlying `Cat2`-valued 2-sheaf agrees on the nose with `L`.
3. **General Target 2-Categories and Exactness (nLab Conditions)**:
   - On any 2-category `A` with binary products, the canonical 2-point cover site `TwoPointCat`
     admits an explicit 2-sheafification reflection `L_A` satisfying the full 2-categorical
     universal property and preserving binary products.
   - For a general target 2-category `A` equipped with an exact descent-limit plus-construction,
     2-sheaves are fixed points of the plus-construction, and exactness (colimits commuting with
     binary products) implies that the plus-construction preserves binary products.
4. **Sharp Necessity of Target-Category Descent Limits (`LinOrd2` Obstruction)**:
   - On `TwoPointCat`, there is an explicit linearly-ordered-category-valued 2-presheaf whose
     `Cat2`-sheafification fails to be linearly ordered, and no linearly-ordered-category-valued
     2-sheaf on `TwoPointCat` can agree with it on the covering pieces.
-/

namespace OMA.S_mo_245484

/-! ### Core 1-Categorical and 2-Categorical Foundations -/

structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

structure CatNatTrans {C D : SmallCat} (F G : CatFunctor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (G.map f) (app X) = D.comp (app Y) (F.map f)

def catFunctorId (C : SmallCat) : CatFunctor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def catFunctorComp {C D E : SmallCat} (G : CatFunctor D E) (F : CatFunctor C D) :
    CatFunctor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => (congrArg G.map (F.map_id X)).trans (G.map_id (F.obj X))
  map_comp := fun g f => (congrArg G.map (F.map_comp g f)).trans (G.map_comp (F.map g) (F.map f))

def catNatTransId {C D : SmallCat} (F : CatFunctor C D) : CatNatTrans F F where
  app := fun X => D.id (F.obj X)
  naturality := fun f => (D.comp_id (F.map f)).trans (D.id_comp (F.map f)).symm

def catNatTransVComp {C D : SmallCat} {F G H : CatFunctor C D}
    (β : CatNatTrans G H) (α : CatNatTrans F G) : CatNatTrans F H where
  app := fun X => D.comp (β.app X) (α.app X)
  naturality := fun f =>
    (D.assoc (H.map f) (β.app _) (α.app _)).symm.trans
      ((congrArg (fun k => D.comp k (α.app _)) (β.naturality f)).trans
        ((D.assoc (β.app _) (G.map f) (α.app _)).trans
          ((congrArg (D.comp (β.app _)) (α.naturality f)).trans
            (D.assoc (β.app _) (α.app _) (F.map f)).symm)))

def catWhiskerL {C D E : SmallCat} (G : CatFunctor D E) {F₁ F₂ : CatFunctor C D}
    (α : CatNatTrans F₁ F₂) : CatNatTrans (catFunctorComp G F₁) (catFunctorComp G F₂) where
  app := fun X => G.map (α.app X)
  naturality := fun f =>
    (G.map_comp (F₂.map f) (α.app _)).symm.trans
      ((congrArg G.map (α.naturality f)).trans (G.map_comp (α.app _) (F₁.map f)))

def catWhiskerR {C D E : SmallCat} {G₁ G₂ : CatFunctor D E}
    (β : CatNatTrans G₁ G₂) (F : CatFunctor C D) :
    CatNatTrans (catFunctorComp G₁ F) (catFunctorComp G₂ F) where
  app := fun X => β.app (F.obj X)
  naturality := fun f => β.naturality (F.map f)

structure TwoCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  TwoCell : ∀ {A B : Obj}, Hom A B → Hom A B → Type
  id1 : ∀ A : Obj, Hom A A
  comp1 : ∀ {A B C : Obj}, Hom B C → Hom A B → Hom A C
  id1_comp1 : ∀ {A B : Obj} (f : Hom A B), comp1 (id1 B) f = f
  comp1_id1 : ∀ {A B : Obj} (f : Hom A B), comp1 f (id1 A) = f
  assoc1 : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  id2 : ∀ {A B : Obj} (f : Hom A B), TwoCell f f
  vcomp : ∀ {A B : Obj} {f g h : Hom A B}, TwoCell g h → TwoCell f g → TwoCell f h
  id2_vcomp : ∀ {A B : Obj} {f g : Hom A B} (α : TwoCell f g), vcomp (id2 g) α = α
  vcomp_id2 : ∀ {A B : Obj} {f g : Hom A B} (α : TwoCell f g), vcomp α (id2 f) = α
  vassoc : ∀ {A B : Obj} {f g h k : Hom A B}
    (γ : TwoCell h k) (β : TwoCell g h) (α : TwoCell f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  whiskerL : ∀ {A B C : Obj} (g : Hom B C) {f₁ f₂ : Hom A B},
    TwoCell f₁ f₂ → TwoCell (comp1 g f₁) (comp1 g f₂)
  whiskerR : ∀ {A B C : Obj} {g₁ g₂ : Hom B C},
    TwoCell g₁ g₂ → ∀ (f : Hom A B), TwoCell (comp1 g₁ f) (comp1 g₂ f)
  whiskerL_id2 : ∀ {A B C : Obj} (g : Hom B C) (f : Hom A B),
    whiskerL g (id2 f) = id2 (comp1 g f)
  whiskerR_id2 : ∀ {A B C : Obj} (g : Hom B C) (f : Hom A B),
    whiskerR (id2 g) f = id2 (comp1 g f)
  whiskerL_vcomp : ∀ {A B C : Obj} (g : Hom B C) {f₁ f₂ f₃ : Hom A B}
    (β : TwoCell f₂ f₃) (α : TwoCell f₁ f₂),
    whiskerL g (vcomp β α) = vcomp (whiskerL g β) (whiskerL g α)
  whiskerR_vcomp : ∀ {A B C : Obj} {g₁ g₂ g₃ : Hom B C}
    (β : TwoCell g₂ g₃) (α : TwoCell g₁ g₂) (f : Hom A B),
    whiskerR (vcomp β α) f = vcomp (whiskerR β f) (whiskerR α f)
  interchange : ∀ {A B C : Obj} {g₁ g₂ : Hom B C} {f₁ f₂ : Hom A B}
    (β : TwoCell g₁ g₂) (α : TwoCell f₁ f₂),
    vcomp (whiskerR β f₂) (whiskerL g₁ α) = vcomp (whiskerL g₂ α) (whiskerR β f₁)
  whiskerL_id1 : ∀ {A B : Obj} {f₁ f₂ : Hom A B} (α : TwoCell f₁ f₂),
    HEq (whiskerL (id1 B) α) α
  whiskerR_id1 : ∀ {A B : Obj} {g₁ g₂ : Hom A B} (β : TwoCell g₁ g₂),
    HEq (whiskerR β (id1 A)) β
  whiskerL_comp1 : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) {f₁ f₂ : Hom A B}
    (α : TwoCell f₁ f₂),
    HEq (whiskerL (comp1 h g) α) (whiskerL h (whiskerL g α))
  whiskerR_comp1 : ∀ {A B C D : Obj} {h₁ h₂ : Hom C D} (γ : TwoCell h₁ h₂)
    (g : Hom B C) (f : Hom A B),
    HEq (whiskerR γ (comp1 g f)) (whiskerR (whiskerR γ g) f)
  whisker_assoc : ∀ {A B C D : Obj} (h : Hom C D) {g₁ g₂ : Hom B C}
    (β : TwoCell g₁ g₂) (f : Hom A B),
    HEq (whiskerR (whiskerL h β) f) (whiskerL h (whiskerR β f))

structure TwoFunctor (K L : TwoCat) where
  obj : K.Obj → L.Obj
  map1 : ∀ {A B : K.Obj}, K.Hom A B → L.Hom (obj A) (obj B)
  map2 : ∀ {A B : K.Obj} {f g : K.Hom A B}, K.TwoCell f g → L.TwoCell (map1 f) (map1 g)
  map1_id : ∀ A : K.Obj, map1 (K.id1 A) = L.id1 (obj A)
  map1_comp : ∀ {A B C : K.Obj} (g : K.Hom B C) (f : K.Hom A B),
    map1 (K.comp1 g f) = L.comp1 (map1 g) (map1 f)
  map2_id : ∀ {A B : K.Obj} (f : K.Hom A B), map2 (K.id2 f) = L.id2 (map1 f)
  map2_vcomp : ∀ {A B : K.Obj} {f g h : K.Hom A B}
    (β : K.TwoCell g h) (α : K.TwoCell f g),
    map2 (K.vcomp β α) = L.vcomp (map2 β) (map2 α)
  map2_whiskerL : ∀ {A B C : K.Obj} (g : K.Hom B C) {f₁ f₂ : K.Hom A B}
    (α : K.TwoCell f₁ f₂),
    HEq (map2 (K.whiskerL g α)) (L.whiskerL (map1 g) (map2 α))
  map2_whiskerR : ∀ {A B C : K.Obj} {g₁ g₂ : K.Hom B C}
    (β : K.TwoCell g₁ g₂) (f : K.Hom A B),
    HEq (map2 (K.whiskerR β f)) (L.whiskerR (map2 β) (map1 f))

structure TwoNatTrans {K L : TwoCat} (F G : TwoFunctor K L) where
  app : ∀ A : K.Obj, L.Hom (F.obj A) (G.obj A)
  nat1 : ∀ {A B : K.Obj} (f : K.Hom A B),
    L.comp1 (G.map1 f) (app A) = L.comp1 (app B) (F.map1 f)
  nat2 : ∀ {A B : K.Obj} {f g : K.Hom A B} (α : K.TwoCell f g),
    HEq (L.whiskerR (G.map2 α) (app A)) (L.whiskerL (app B) (F.map2 α))

structure Iso1 (K : TwoCat) (A B : K.Obj) where
  hom : K.Hom A B
  inv : K.Hom B A
  inv_hom : K.comp1 inv hom = K.id1 A
  hom_inv : K.comp1 hom inv = K.id1 B

def idTwoFunctor (K : TwoCat) : TwoFunctor K K where
  obj := fun A => A
  map1 := fun f => f
  map2 := fun α => α
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_whiskerL := fun {_ _ _} _ {_ _} _ => HEq.rfl
  map2_whiskerR := fun {_ _ _ _ _} _ _ => HEq.rfl

def compTwoFunctor {K L M : TwoCat} (G : TwoFunctor L M) (F : TwoFunctor K L) :
    TwoFunctor K M where
  obj := fun A => G.obj (F.obj A)
  map1 := fun f => G.map1 (F.map1 f)
  map2 := fun α => G.map2 (F.map2 α)
  map1_id := fun A => (congrArg G.map1 (F.map1_id A)).trans (G.map1_id (F.obj A))
  map1_comp := fun g f => (congrArg G.map1 (F.map1_comp g f)).trans (G.map1_comp (F.map1 g) (F.map1 f))
  map2_id := fun f => (congrArg G.map2 (F.map2_id f)).trans (G.map2_id (F.map1 f))
  map2_vcomp := fun β α => (congrArg G.map2 (F.map2_vcomp β α)).trans (G.map2_vcomp (F.map2 β) (F.map2 α))
  map2_whiskerL := fun {A B C} g {f₁ f₂} α => by
    have h1 := F.map2_whiskerL g α
    have h2 := G.map2_whiskerL (F.map1 g) (F.map2 α)
    have haux : ∀ {u1 u2 v1 v2 : L.Hom (F.obj A) (F.obj C)}
        (hu : u1 = u2) (hv : v1 = v2) (x : L.TwoCell u1 v1) (y : L.TwoCell u2 v2),
        HEq x y → HEq (G.map2 x) (G.map2 y) := by
      intro u1 u2 v1 v2 hu hv x y hxy
      cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
    exact (haux (F.map1_comp g f₁) (F.map1_comp g f₂) _ _ h1).trans h2
  map2_whiskerR := fun {A B C} {g₁ g₂} β f => by
    have h1 := F.map2_whiskerR β f
    have h2 := G.map2_whiskerR (F.map2 β) (F.map1 f)
    have haux : ∀ {u1 u2 v1 v2 : L.Hom (F.obj A) (F.obj C)}
        (hu : u1 = u2) (hv : v1 = v2) (x : L.TwoCell u1 v1) (y : L.TwoCell u2 v2),
        HEq x y → HEq (G.map2 x) (G.map2 y) := by
      intro u1 u2 v1 v2 hu hv x y hxy
      cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
    exact (haux (F.map1_comp g₁ f) (F.map1_comp g₂ f) _ _ h1).trans h2

/-! ### Reflective Sub-2-Categories (2-Sheafification Reflections) -/

structure ReflectiveSubTwoCat (K : TwoCat) where
  IsSheaf : K.Obj → Prop
  L : TwoFunctor K K
  η : TwoNatTrans (idTwoFunctor K) L
  L_is_sheaf : ∀ X : K.Obj, IsSheaf (L.obj X)
  extend1 : ∀ {X Y : K.Obj}, IsSheaf Y → K.Hom X Y → K.Hom (L.obj X) Y
  extend1_comp : ∀ {X Y : K.Obj} (hY : IsSheaf Y) (f : K.Hom X Y),
    K.comp1 (extend1 hY f) (η.app X) = f
  extend1_uniq : ∀ {X Y : K.Obj} (_hY : IsSheaf Y) (g₁ g₂ : K.Hom (L.obj X) Y),
    K.comp1 g₁ (η.app X) = K.comp1 g₂ (η.app X) → g₁ = g₂
  extend2 : ∀ {X Y : K.Obj} (_hY : IsSheaf Y) {g₁ g₂ : K.Hom (L.obj X) Y},
    K.TwoCell (K.comp1 g₁ (η.app X)) (K.comp1 g₂ (η.app X)) → K.TwoCell g₁ g₂
  extend2_whisker : ∀ {X Y : K.Obj} (hY : IsSheaf Y) {g₁ g₂ : K.Hom (L.obj X) Y}
    (α : K.TwoCell (K.comp1 g₁ (η.app X)) (K.comp1 g₂ (η.app X))),
    K.whiskerR (extend2 hY α) (η.app X) = α
  extend2_uniq : ∀ {X Y : K.Obj} (_hY : IsSheaf Y) {g₁ g₂ : K.Hom (L.obj X) Y}
    (β₁ β₂ : K.TwoCell g₁ g₂),
    K.whiskerR β₁ (η.app X) = K.whiskerR β₂ (η.app X) → β₁ = β₂

/-! ### Part 1 Definitions: 2-Monads, Algebras, and Lifting Data -/

structure TwoMonad (K : TwoCat) where
  T : TwoFunctor K K
  unit : TwoNatTrans (idTwoFunctor K) T
  mult : TwoNatTrans (compTwoFunctor T T) T
  mult_unit_left : ∀ A : K.Obj, K.comp1 (mult.app A) (unit.app (T.obj A)) = K.id1 (T.obj A)
  mult_unit_right : ∀ A : K.Obj, K.comp1 (mult.app A) (T.map1 (unit.app A)) = K.id1 (T.obj A)
  mult_assoc : ∀ A : K.Obj,
    K.comp1 (mult.app A) (mult.app (T.obj A)) = K.comp1 (mult.app A) (T.map1 (mult.app A))

structure AlgObj {K : TwoCat} (M : TwoMonad K) where
  carrier : K.Obj
  act : K.Hom (M.T.obj carrier) carrier
  act_unit : K.comp1 act (M.unit.app carrier) = K.id1 carrier
  act_mult : K.comp1 act (M.mult.app carrier) = K.comp1 act (M.T.map1 act)

structure AlgHom {K : TwoCat} {M : TwoMonad K} (A B : AlgObj M) where
  hom : K.Hom A.carrier B.carrier
  comm : K.comp1 hom A.act = K.comp1 B.act (M.T.map1 hom)

structure AlgTwoCell {K : TwoCat} {M : TwoMonad K} {A B : AlgObj M} (f g : AlgHom A B) where
  cell : K.TwoCell f.hom g.hom
  comm : HEq (K.whiskerR cell A.act) (K.whiskerL B.act (M.T.map2 cell))

def AlgTwoCat {K : TwoCat} (M : TwoMonad K) : TwoCat where
  Obj := AlgObj M
  Hom := AlgHom
  TwoCell := AlgTwoCell
  id1 := fun A =>
    { hom := K.id1 A.carrier
      comm := (K.id1_comp1 A.act).trans ((K.comp1_id1 A.act).symm.trans
        (congrArg (K.comp1 A.act) (M.T.map1_id A.carrier).symm)) }
  comp1 := fun g f =>
    { hom := K.comp1 g.hom f.hom
      comm := (K.assoc1 g.hom f.hom _).trans
        ((congrArg (K.comp1 g.hom) f.comm).trans
          ((K.assoc1 g.hom _ _).symm.trans
            ((congrArg (fun k => K.comp1 k _) g.comm).trans
              ((K.assoc1 _ (M.T.map1 g.hom) (M.T.map1 f.hom)).trans
                (congrArg (K.comp1 _) (M.T.map1_comp g.hom f.hom).symm))))) }
  id1_comp1 := fun {A B} f => by
    have hmk : ∀ {x y : AlgHom A B}, x.hom = y.hom → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (K.id1_comp1 f.hom)
  comp1_id1 := fun {A B} f => by
    have hmk : ∀ {x y : AlgHom A B}, x.hom = y.hom → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (K.comp1_id1 f.hom)
  assoc1 := fun {A B C D} h g f => by
    have hmk : ∀ {x y : AlgHom A D}, x.hom = y.hom → x = y := by
      intro x y hx; cases x; cases y; cases hx; rfl
    exact hmk (K.assoc1 h.hom g.hom f.hom)
  id2 := fun {A B} f =>
    { cell := K.id2 f.hom
      comm := by
        have h1 : K.whiskerR (K.id2 f.hom) A.act = K.id2 (K.comp1 f.hom A.act) :=
          K.whiskerR_id2 f.hom A.act
        have h2 : K.whiskerL B.act (M.T.map2 (K.id2 f.hom)) = K.id2 (K.comp1 B.act (M.T.map1 f.hom)) :=
          (congrArg (K.whiskerL B.act) (M.T.map2_id f.hom)).trans (K.whiskerL_id2 B.act (M.T.map1 f.hom))
        have haux : ∀ {u v : K.Hom (M.T.obj A.carrier) B.carrier}, u = v → HEq (K.id2 u) (K.id2 v) := by
          intro u v huv; cases huv; exact HEq.rfl
        exact (heq_of_eq h1).trans ((haux f.comm).trans (heq_of_eq h2).symm) }
  vcomp := fun {A B f g h} β α =>
    { cell := K.vcomp β.cell α.cell
      comm := by
        have h1 : K.whiskerR (K.vcomp β.cell α.cell) A.act =
            K.vcomp (K.whiskerR β.cell A.act) (K.whiskerR α.cell A.act) :=
          K.whiskerR_vcomp β.cell α.cell A.act
        have h2 : K.whiskerL B.act (M.T.map2 (K.vcomp β.cell α.cell)) =
            K.vcomp (K.whiskerL B.act (M.T.map2 β.cell)) (K.whiskerL B.act (M.T.map2 α.cell)) :=
          (congrArg (K.whiskerL B.act) (M.T.map2_vcomp β.cell α.cell)).trans
            (K.whiskerL_vcomp B.act (M.T.map2 β.cell) (M.T.map2 α.cell))
        have hcomp : ∀ {a1 b1 c1 a2 b2 c2 : K.Hom (M.T.obj A.carrier) B.carrier}
            (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2)
            {u1 : K.TwoCell b1 c1} {u2 : K.TwoCell b2 c2}
            {v1 : K.TwoCell a1 b1} {v2 : K.TwoCell a2 b2},
            HEq u1 u2 → HEq v1 v2 → HEq (K.vcomp u1 v1) (K.vcomp u2 v2) := by
          intro a1 b1 c1 a2 b2 c2 ha hb hc u1 u2 v1 v2 hu hv
          cases ha; cases hb; cases hc; cases eq_of_heq hu; cases eq_of_heq hv; exact HEq.rfl
        exact (heq_of_eq h1).trans ((hcomp f.comm g.comm h.comm β.comm α.comm).trans (heq_of_eq h2).symm) }
  id2_vcomp := fun {A B f g} α => by
    have hmk : ∀ {x y : AlgTwoCell f g}, x.cell = y.cell → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (K.id2_vcomp α.cell)
  vcomp_id2 := fun {A B f g} α => by
    have hmk : ∀ {x y : AlgTwoCell f g}, x.cell = y.cell → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (K.vcomp_id2 α.cell)
  vassoc := fun {A B f g h k} γ β α => by
    have hmk : ∀ {x y : AlgTwoCell f k}, x.cell = y.cell → x = y := by
      intro x y hx; cases x; cases y; cases hx; rfl
    exact hmk (K.vassoc γ.cell β.cell α.cell)
  whiskerL := fun {A B C} g {f₁ f₂} α =>
    { cell := K.whiskerL g.hom α.cell
      comm := by
        have h1 : HEq (K.whiskerR (K.whiskerL g.hom α.cell) A.act)
            (K.whiskerL g.hom (K.whiskerR α.cell A.act)) := K.whisker_assoc g.hom α.cell A.act
        have h2 : HEq (K.whiskerL g.hom (K.whiskerR α.cell A.act))
            (K.whiskerL g.hom (K.whiskerL B.act (M.T.map2 α.cell))) := by
          have haux : ∀ {u1 u2 v1 v2 : K.Hom (M.T.obj A.carrier) B.carrier}
              (hu : u1 = u2) (hv : v1 = v2) (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2),
              HEq x y → HEq (K.whiskerL g.hom x) (K.whiskerL g.hom y) := by
            intro u1 u2 v1 v2 hu hv x y hxy
            cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
          exact haux f₁.comm f₂.comm _ _ α.comm
        have h3 : HEq (K.whiskerL g.hom (K.whiskerL B.act (M.T.map2 α.cell)))
            (K.whiskerL (K.comp1 g.hom B.act) (M.T.map2 α.cell)) :=
          (K.whiskerL_comp1 g.hom B.act (M.T.map2 α.cell)).symm
        have h4 : HEq (K.whiskerL (K.comp1 g.hom B.act) (M.T.map2 α.cell))
            (K.whiskerL (K.comp1 C.act (M.T.map1 g.hom)) (M.T.map2 α.cell)) := by
          have haux : ∀ {u v : K.Hom (M.T.obj B.carrier) C.carrier}, u = v →
              HEq (K.whiskerL u (M.T.map2 α.cell)) (K.whiskerL v (M.T.map2 α.cell)) := by
            intro u v huv; cases huv; exact HEq.rfl
          exact haux g.comm
        have h5 : HEq (K.whiskerL (K.comp1 C.act (M.T.map1 g.hom)) (M.T.map2 α.cell))
            (K.whiskerL C.act (K.whiskerL (M.T.map1 g.hom) (M.T.map2 α.cell))) :=
          K.whiskerL_comp1 C.act (M.T.map1 g.hom) (M.T.map2 α.cell)
        have h6 : HEq (K.whiskerL C.act (K.whiskerL (M.T.map1 g.hom) (M.T.map2 α.cell)))
            (K.whiskerL C.act (M.T.map2 (K.whiskerL g.hom α.cell))) := by
          have haux : ∀ {u1 u2 v1 v2 : K.Hom (M.T.obj A.carrier) (M.T.obj C.carrier)}
              (hu : u1 = u2) (hv : v1 = v2) (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2),
              HEq x y → HEq (K.whiskerL C.act x) (K.whiskerL C.act y) := by
            intro u1 u2 v1 v2 hu hv x y hxy
            cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
          exact haux (M.T.map1_comp g.hom f₁.hom).symm (M.T.map1_comp g.hom f₂.hom).symm _ _
            (M.T.map2_whiskerL g.hom α.cell).symm
        exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))) }
  whiskerR := fun {A B C} {g₁ g₂} β f =>
    { cell := K.whiskerR β.cell f.hom
      comm := by
        have h1 : HEq (K.whiskerR (K.whiskerR β.cell f.hom) A.act)
            (K.whiskerR β.cell (K.comp1 f.hom A.act)) :=
          (K.whiskerR_comp1 β.cell f.hom A.act).symm
        have h2 : HEq (K.whiskerR β.cell (K.comp1 f.hom A.act))
            (K.whiskerR β.cell (K.comp1 B.act (M.T.map1 f.hom))) := by
          have haux : ∀ {u v : K.Hom (M.T.obj A.carrier) B.carrier}, u = v →
              HEq (K.whiskerR β.cell u) (K.whiskerR β.cell v) := by
            intro u v huv; cases huv; exact HEq.rfl
          exact haux f.comm
        have h3 : HEq (K.whiskerR β.cell (K.comp1 B.act (M.T.map1 f.hom)))
            (K.whiskerR (K.whiskerR β.cell B.act) (M.T.map1 f.hom)) :=
          K.whiskerR_comp1 β.cell B.act (M.T.map1 f.hom)
        have h4 : HEq (K.whiskerR (K.whiskerR β.cell B.act) (M.T.map1 f.hom))
            (K.whiskerR (K.whiskerL C.act (M.T.map2 β.cell)) (M.T.map1 f.hom)) := by
          have haux : ∀ {u1 u2 v1 v2 : K.Hom (M.T.obj B.carrier) C.carrier}
              (hu : u1 = u2) (hv : v1 = v2) (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2),
              HEq x y → HEq (K.whiskerR x (M.T.map1 f.hom)) (K.whiskerR y (M.T.map1 f.hom)) := by
            intro u1 u2 v1 v2 hu hv x y hxy
            cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
          exact haux g₁.comm g₂.comm _ _ β.comm
        have h5 : HEq (K.whiskerR (K.whiskerL C.act (M.T.map2 β.cell)) (M.T.map1 f.hom))
            (K.whiskerL C.act (K.whiskerR (M.T.map2 β.cell) (M.T.map1 f.hom))) :=
          K.whisker_assoc C.act (M.T.map2 β.cell) (M.T.map1 f.hom)
        have h6 : HEq (K.whiskerL C.act (K.whiskerR (M.T.map2 β.cell) (M.T.map1 f.hom)))
            (K.whiskerL C.act (M.T.map2 (K.whiskerR β.cell f.hom))) := by
          have haux : ∀ {u1 u2 v1 v2 : K.Hom (M.T.obj A.carrier) (M.T.obj C.carrier)}
              (hu : u1 = u2) (hv : v1 = v2) (x : K.TwoCell u1 v1) (y : K.TwoCell u2 v2),
              HEq x y → HEq (K.whiskerL C.act x) (K.whiskerL C.act y) := by
            intro u1 u2 v1 v2 hu hv x y hxy
            cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
          exact haux (M.T.map1_comp g₁.hom f.hom).symm (M.T.map1_comp g₂.hom f.hom).symm _ _
            (M.T.map2_whiskerR β.cell f.hom).symm
        exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))) }
  whiskerL_id2 := fun {A B C} g f => by
    have hmk : ∀ {u : AlgHom A C} {x y : AlgTwoCell u u}, x.cell = y.cell → x = y := by
      intro u x y h; cases x; cases y; cases h; rfl
    exact hmk (K.whiskerL_id2 g.hom f.hom)
  whiskerR_id2 := fun {A B C} g f => by
    have hmk : ∀ {u : AlgHom A C} {x y : AlgTwoCell u u}, x.cell = y.cell → x = y := by
      intro u x y h; cases x; cases y; cases h; rfl
    exact hmk (K.whiskerR_id2 g.hom f.hom)
  whiskerL_vcomp := fun {A B C} g {f₁ f₂ f₃} β α => by
    have hmk : ∀ {u v : AlgHom A C} {x y : AlgTwoCell u v}, x.cell = y.cell → x = y := by
      intro u v x y h; cases x; cases y; cases h; rfl
    exact hmk (K.whiskerL_vcomp g.hom β.cell α.cell)
  whiskerR_vcomp := fun {A B C} {g₁ g₂ g₃} β α f => by
    have hmk : ∀ {u v : AlgHom A C} {x y : AlgTwoCell u v}, x.cell = y.cell → x = y := by
      intro u v x y h; cases x; cases y; cases h; rfl
    exact hmk (K.whiskerR_vcomp β.cell α.cell f.hom)
  interchange := fun {A B C} {g₁ g₂} {f₁ f₂} β α => by
    have hmk : ∀ {u v : AlgHom A C} {x y : AlgTwoCell u v}, x.cell = y.cell → x = y := by
      intro u v x y h; cases x; cases y; cases h; rfl
    exact hmk (K.interchange β.cell α.cell)
  whiskerL_id1 := fun {A B} {f₁ f₂} α => by
    have hmk : ∀ {u1 u2 v1 v2 : AlgHom A B} (hu : u1 = u2) (hv : v1 = v2)
        (x : AlgTwoCell u1 v1) (y : AlgTwoCell u2 v2), HEq x.cell y.cell → HEq x y := by
      intro u1 u2 v1 v2 hu hv x y hxy
      cases hu; cases hv; cases x; cases y; cases eq_of_heq hxy; exact HEq.rfl
    have heq_hom : ∀ {u v : AlgHom A B}, u.hom = v.hom → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    exact hmk (heq_hom (K.id1_comp1 f₁.hom)) (heq_hom (K.id1_comp1 f₂.hom)) _ _ (K.whiskerL_id1 α.cell)
  whiskerR_id1 := fun {A B} {g₁ g₂} β => by
    have hmk : ∀ {u1 u2 v1 v2 : AlgHom A B} (hu : u1 = u2) (hv : v1 = v2)
        (x : AlgTwoCell u1 v1) (y : AlgTwoCell u2 v2), HEq x.cell y.cell → HEq x y := by
      intro u1 u2 v1 v2 hu hv x y hxy
      cases hu; cases hv; cases x; cases y; cases eq_of_heq hxy; exact HEq.rfl
    have heq_hom : ∀ {u v : AlgHom A B}, u.hom = v.hom → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    exact hmk (heq_hom (K.comp1_id1 g₁.hom)) (heq_hom (K.comp1_id1 g₂.hom)) _ _ (K.whiskerR_id1 β.cell)
  whiskerL_comp1 := fun {A B C D} h g {f₁ f₂} α => by
    have hmk : ∀ {u1 u2 v1 v2 : AlgHom A D} (hu : u1 = u2) (hv : v1 = v2)
        (x : AlgTwoCell u1 v1) (y : AlgTwoCell u2 v2), HEq x.cell y.cell → HEq x y := by
      intro u1 u2 v1 v2 hu hv x y hxy
      cases hu; cases hv; cases x; cases y; cases eq_of_heq hxy; exact HEq.rfl
    have heq_hom : ∀ {u v : AlgHom A D}, u.hom = v.hom → u = v := by
      intro u v hx; cases u; cases v; cases hx; rfl
    exact hmk (heq_hom (K.assoc1 h.hom g.hom f₁.hom)) (heq_hom (K.assoc1 h.hom g.hom f₂.hom))
      _ _ (K.whiskerL_comp1 h.hom g.hom α.cell)
  whiskerR_comp1 := fun {A B C D} {h₁ h₂} γ g f => by
    have hmk : ∀ {u1 u2 v1 v2 : AlgHom A D} (hu : u1 = u2) (hv : v1 = v2)
        (x : AlgTwoCell u1 v1) (y : AlgTwoCell u2 v2), HEq x.cell y.cell → HEq x y := by
      intro u1 u2 v1 v2 hu hv x y hxy
      cases hu; cases hv; cases x; cases y; cases eq_of_heq hxy; exact HEq.rfl
    have heq_hom : ∀ {u v : AlgHom A D}, u.hom = v.hom → u = v := by
      intro u v hx; cases u; cases v; cases hx; rfl
    exact hmk (heq_hom (K.assoc1 h₁.hom g.hom f.hom).symm) (heq_hom (K.assoc1 h₂.hom g.hom f.hom).symm)
      _ _ (K.whiskerR_comp1 γ.cell g.hom f.hom)
  whisker_assoc := fun {A B C D} h {g₁ g₂} β f => by
    have hmk : ∀ {u1 u2 v1 v2 : AlgHom A D} (hu : u1 = u2) (hv : v1 = v2)
        (x : AlgTwoCell u1 v1) (y : AlgTwoCell u2 v2), HEq x.cell y.cell → HEq x y := by
      intro u1 u2 v1 v2 hu hv x y hxy
      cases hu; cases hv; cases x; cases y; cases eq_of_heq hxy; exact HEq.rfl
    have heq_hom : ∀ {u v : AlgHom A D}, u.hom = v.hom → u = v := by
      intro u v hx; cases u; cases v; cases hx; rfl
    exact hmk (heq_hom (K.assoc1 h.hom g₁.hom f.hom)) (heq_hom (K.assoc1 h.hom g₂.hom f.hom))
      _ _ (K.whisker_assoc h.hom β.cell f.hom)

/-- Compatibility data for lifting a 2-sheafification reflection `R` along a 2-monad `M`:
a 2-natural lifting `λ : T ∘ L ⇒ L ∘ T` compatible with the reflection unit `η` and monad operations. -/
structure MonadReflectionLift {K : TwoCat} (R : ReflectiveSubTwoCat K) (M : TwoMonad K) where
  lift : TwoNatTrans (compTwoFunctor M.T R.L) (compTwoFunctor R.L M.T)
  liftInv : ∀ X : K.Obj, K.Hom (R.L.obj (M.T.obj X)) (M.T.obj (R.L.obj X))
  lift_inv_hom : ∀ X : K.Obj, K.comp1 (liftInv X) (lift.app X) = K.id1 (M.T.obj (R.L.obj X))
  lift_hom_inv : ∀ X : K.Obj, K.comp1 (lift.app X) (liftInv X) = K.id1 (R.L.obj (M.T.obj X))
  lift_η : ∀ X : K.Obj, K.comp1 (lift.app X) (M.T.map1 (R.η.app X)) = R.η.app (M.T.obj X)
  lift_unit : ∀ X : K.Obj,
    K.comp1 (lift.app X) (M.unit.app (R.L.obj X)) = R.L.map1 (M.unit.app X)
  lift_mult : ∀ X : K.Obj,
    K.comp1 (lift.app X) (M.mult.app (R.L.obj X)) =
      K.comp1 (R.L.map1 (M.mult.app X)) (K.comp1 (lift.app (M.T.obj X)) (M.T.map1 (lift.app X)))

/-! ### `Cat2`, `MonCat2`, and 2-Presheaves `PshvTwoCat` -/

def Cat2 : TwoCat where
  Obj := SmallCat
  Hom := CatFunctor
  TwoCell := CatNatTrans
  id1 := catFunctorId
  comp1 := catFunctorComp
  id1_comp1 := fun _ => rfl
  comp1_id1 := fun _ => rfl
  assoc1 := fun _ _ _ => rfl
  id2 := catNatTransId
  vcomp := catNatTransVComp
  id2_vcomp := fun {C D F G} α => by
    have hmk : ∀ {x y : CatNatTrans F G}, x.app = y.app → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun X => D.id_comp (α.app X)))
  vcomp_id2 := fun {C D F G} α => by
    have hmk : ∀ {x y : CatNatTrans F G}, x.app = y.app → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun X => D.comp_id (α.app X)))
  vassoc := fun {C D F G H K} γ β α => by
    have hmk : ∀ {x y : CatNatTrans F K}, x.app = y.app → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun X => D.assoc (γ.app X) (β.app X) (α.app X)))
  whiskerL := catWhiskerL
  whiskerR := catWhiskerR
  whiskerL_id2 := fun {C D E} G F => by
    have hmk : ∀ {x y : CatNatTrans (catFunctorComp G F) (catFunctorComp G F)}, x.app = y.app → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun X => G.map_id (F.obj X)))
  whiskerR_id2 := fun _ _ => rfl
  whiskerL_vcomp := fun {C D E} G {F₁ F₂ F₃} β α => by
    have hmk : ∀ {x y : CatNatTrans (catFunctorComp G F₁) (catFunctorComp G F₃)}, x.app = y.app → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun X => G.map_comp (β.app X) (α.app X)))
  whiskerR_vcomp := fun _ _ _ => rfl
  interchange := fun {C D E} {G₁ G₂} {F₁ F₂} β α => by
    have hmk : ∀ {x y : CatNatTrans (catFunctorComp G₁ F₁) (catFunctorComp G₂ F₂)}, x.app = y.app → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun X => (β.naturality (α.app X)).symm))
  whiskerL_id1 := fun {_ _ _ _} _ => HEq.rfl
  whiskerR_id1 := fun {_ _ _ _} _ => HEq.rfl
  whiskerL_comp1 := fun {_ _ _ _} _ _ {_ _} _ => HEq.rfl
  whiskerR_comp1 := fun {_ _ _ _ _ _} _ _ _ => HEq.rfl
  whisker_assoc := fun {_ _ _ _} _ {_ _} _ _ => HEq.rfl

structure StrictMonCat where
  cat : SmallCat
  tensorObj : cat.Obj → cat.Obj → cat.Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : cat.Obj},
    cat.Hom X₁ Y₁ → cat.Hom X₂ Y₂ → cat.Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  unit : cat.Obj
  tensor_id : ∀ X Y : cat.Obj, tensorHom (cat.id X) (cat.id Y) = cat.id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : cat.Obj}
    (g₁ : cat.Hom Y₁ Z₁) (f₁ : cat.Hom X₁ Y₁) (g₂ : cat.Hom Y₂ Z₂) (f₂ : cat.Hom X₂ Y₂),
    tensorHom (cat.comp g₁ f₁) (cat.comp g₂ f₂) =
      cat.comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  tensor_assoc_obj : ∀ X Y Z : cat.Obj,
    tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z)
  tensor_assoc_hom : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : cat.Obj}
    (f₁ : cat.Hom X₁ Y₁) (f₂ : cat.Hom X₂ Y₂) (f₃ : cat.Hom X₃ Y₃),
    HEq (tensorHom (tensorHom f₁ f₂) f₃) (tensorHom f₁ (tensorHom f₂ f₃))
  tensor_unit_left_obj : ∀ X : cat.Obj, tensorObj unit X = X
  tensor_unit_left_hom : ∀ {X Y : cat.Obj} (f : cat.Hom X Y),
    HEq (tensorHom (cat.id unit) f) f
  tensor_unit_right_obj : ∀ X : cat.Obj, tensorObj X unit = X
  tensor_unit_right_hom : ∀ {X Y : cat.Obj} (f : cat.Hom X Y),
    HEq (tensorHom f (cat.id unit)) f

structure StrictMonFunctor (C D : StrictMonCat) where
  toFunctor : CatFunctor C.cat D.cat
  preserves_unit : toFunctor.obj C.unit = D.unit
  preserves_tensor_obj : ∀ X Y : C.cat.Obj,
    toFunctor.obj (C.tensorObj X Y) = D.tensorObj (toFunctor.obj X) (toFunctor.obj Y)
  preserves_tensor_hom : ∀ {X₁ Y₁ X₂ Y₂ : C.cat.Obj}
    (f₁ : C.cat.Hom X₁ Y₁) (f₂ : C.cat.Hom X₂ Y₂),
    HEq (toFunctor.map (C.tensorHom f₁ f₂)) (D.tensorHom (toFunctor.map f₁) (toFunctor.map f₂))

structure StrictMonNatTrans {C D : StrictMonCat} (F G : StrictMonFunctor C D) where
  toNatTrans : CatNatTrans F.toFunctor G.toFunctor
  unit_app : HEq (toNatTrans.app C.unit) (D.cat.id D.unit)
  tensor_app : ∀ X Y : C.cat.Obj,
    HEq (toNatTrans.app (C.tensorObj X Y)) (D.tensorHom (toNatTrans.app X) (toNatTrans.app Y))

def MonCat2 : TwoCat where
  Obj := StrictMonCat
  Hom := StrictMonFunctor
  TwoCell := StrictMonNatTrans
  id1 := fun C =>
    { toFunctor := catFunctorId C.cat
      preserves_unit := rfl
      preserves_tensor_obj := fun _ _ => rfl
      preserves_tensor_hom := fun _ _ => HEq.rfl }
  comp1 := fun {C D E} G F =>
    { toFunctor := catFunctorComp G.toFunctor F.toFunctor
      preserves_unit := (congrArg G.toFunctor.obj F.preserves_unit).trans G.preserves_unit
      preserves_tensor_obj := fun X Y =>
        (congrArg G.toFunctor.obj (F.preserves_tensor_obj X Y)).trans
          (G.preserves_tensor_obj (F.toFunctor.obj X) (F.toFunctor.obj Y))
      preserves_tensor_hom := fun f₁ f₂ => by
        have h1 := F.preserves_tensor_hom f₁ f₂
        have h2 := G.preserves_tensor_hom (F.toFunctor.map f₁) (F.toFunctor.map f₂)
        have haux : ∀ {A₁ A₂ B₁ B₂ : D.cat.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂)
            (u : D.cat.Hom A₁ B₁) (v : D.cat.Hom A₂ B₂),
            HEq u v → HEq (G.toFunctor.map u) (G.toFunctor.map v) := by
          intro A₁ A₂ B₁ B₂ hA hB u v huv
          cases hA; cases hB; cases eq_of_heq huv; exact HEq.rfl
        exact (haux (F.preserves_tensor_obj _ _) (F.preserves_tensor_obj _ _) _ _ h1).trans h2 }
  id1_comp1 := fun F => by cases F; rfl
  comp1_id1 := fun F => by cases F; rfl
  assoc1 := fun H G F => by cases H; cases G; cases F; rfl
  id2 := fun {C D} F =>
    { toNatTrans := catNatTransId F.toFunctor
      unit_app := by
        have haux : ∀ {A B : D.cat.Obj}, A = B → HEq (D.cat.id A) (D.cat.id B) := by
          intro A B hab; cases hab; exact HEq.rfl
        exact haux F.preserves_unit
      tensor_app := fun X Y => by
        have haux : ∀ {A B : D.cat.Obj}, A = B → HEq (D.cat.id A) (D.cat.id B) := by
          intro A B hab; cases hab; exact HEq.rfl
        exact (haux (F.preserves_tensor_obj X Y)).trans (heq_of_eq (D.tensor_id _ _).symm) }
  vcomp := fun {C D F G H} β α =>
    { toNatTrans := catNatTransVComp β.toNatTrans α.toNatTrans
      unit_app := by
        have haux : ∀ {A B C' : D.cat.Obj} (hA : A = D.unit) (hB : B = D.unit) (hC : C' = D.unit)
            (u : D.cat.Hom B C') (v : D.cat.Hom A B),
            HEq u (D.cat.id D.unit) → HEq v (D.cat.id D.unit) →
            HEq (D.cat.comp u v) (D.cat.id D.unit) := by
          intro A B C' hA hB hC u v hu hv
          cases hA; cases hB; cases hC; cases eq_of_heq hu; cases eq_of_heq hv
          exact heq_of_eq (D.cat.id_comp (D.cat.id D.unit))
        exact haux F.preserves_unit G.preserves_unit H.preserves_unit _ _ β.unit_app α.unit_app
      tensor_app := fun X Y => by
        have haux : ∀ {A B C' A' B' C'' : D.cat.Obj}
            (hA : A = A') (hB : B = B') (hC : C' = C'')
            (u : D.cat.Hom B C') (u' : D.cat.Hom B' C'')
            (v : D.cat.Hom A B) (v' : D.cat.Hom A' B'),
            HEq u u' → HEq v v' → HEq (D.cat.comp u v) (D.cat.comp u' v') := by
          intro A B C' A' B' C'' hA hB hC u u' v v' hu hv
          cases hA; cases hB; cases hC; cases eq_of_heq hu; cases eq_of_heq hv; exact HEq.rfl
        exact (haux (F.preserves_tensor_obj X Y) (G.preserves_tensor_obj X Y) (H.preserves_tensor_obj X Y)
          _ _ _ _ (β.tensor_app X Y) (α.tensor_app X Y)).trans
          (heq_of_eq (D.tensor_comp (β.toNatTrans.app X) (α.toNatTrans.app X)
            (β.toNatTrans.app Y) (α.toNatTrans.app Y)).symm) }
  id2_vcomp := fun {C D F G} α => by
    have hmk : ∀ {x y : StrictMonNatTrans F G}, x.toNatTrans = y.toNatTrans → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (Cat2.id2_vcomp α.toNatTrans)
  vcomp_id2 := fun {C D F G} α => by
    have hmk : ∀ {x y : StrictMonNatTrans F G}, x.toNatTrans = y.toNatTrans → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (Cat2.vcomp_id2 α.toNatTrans)
  vassoc := fun {C D F G H K} γ β α => by
    have hmk : ∀ {x y : StrictMonNatTrans F K}, x.toNatTrans = y.toNatTrans → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (Cat2.vassoc γ.toNatTrans β.toNatTrans α.toNatTrans)
  whiskerL := fun {C D E} G {F₁ F₂} α =>
    { toNatTrans := catWhiskerL G.toFunctor α.toNatTrans
      unit_app := by
        have haux : ∀ {A B : D.cat.Obj} (hA : A = D.unit) (hB : B = D.unit)
            (u : D.cat.Hom A B), HEq u (D.cat.id D.unit) →
            HEq (G.toFunctor.map u) (E.cat.id E.unit) := by
          intro A B hA hB u hu
          cases hA; cases hB; cases eq_of_heq hu
          have hm : G.toFunctor.map (D.cat.id D.unit) = E.cat.id (G.toFunctor.obj D.unit) :=
            G.toFunctor.map_id D.unit
          have h2 : ∀ {P Q : E.cat.Obj}, P = Q → HEq (E.cat.id P) (E.cat.id Q) := by
            intro P Q hpq; cases hpq; exact HEq.rfl
          exact (heq_of_eq hm).trans (h2 G.preserves_unit)
        exact haux F₁.preserves_unit F₂.preserves_unit _ α.unit_app
      tensor_app := fun X Y => by
        have haux : ∀ {A B A' B' : D.cat.Obj} (hA : A = A') (hB : B = B')
            (u : D.cat.Hom A B) (v : D.cat.Hom A' B'),
            HEq u v → HEq (G.toFunctor.map u) (G.toFunctor.map v) := by
          intro A B A' B' hA hB u v huv
          cases hA; cases hB; cases eq_of_heq huv; exact HEq.rfl
        exact (haux (F₁.preserves_tensor_obj X Y) (F₂.preserves_tensor_obj X Y) _ _ (α.tensor_app X Y)).trans
          (G.preserves_tensor_hom (α.toNatTrans.app X) (α.toNatTrans.app Y)) }
  whiskerR := fun {C D E} {G₁ G₂} β F =>
    { toNatTrans := catWhiskerR β.toNatTrans F.toFunctor
      unit_app := by
        have haux : ∀ {A : D.cat.Obj}, A = D.unit → HEq (β.toNatTrans.app A) (E.cat.id E.unit) := by
          intro A hA; cases hA; exact β.unit_app
        exact haux F.preserves_unit
      tensor_app := fun X Y => by
        have haux : ∀ {A : D.cat.Obj}, A = D.tensorObj (F.toFunctor.obj X) (F.toFunctor.obj Y) →
            HEq (β.toNatTrans.app A)
              (E.tensorHom (β.toNatTrans.app (F.toFunctor.obj X)) (β.toNatTrans.app (F.toFunctor.obj Y))) := by
          intro A hA; cases hA; exact β.tensor_app (F.toFunctor.obj X) (F.toFunctor.obj Y)
        exact haux (F.preserves_tensor_obj X Y) }
  whiskerL_id2 := fun {C D E} G F => by
    have hmk : ∀ {u : StrictMonFunctor C E} {x y : StrictMonNatTrans u u},
        x.toNatTrans = y.toNatTrans → x = y := by
      intro u x y h; cases x; cases y; cases h; rfl
    exact hmk (Cat2.whiskerL_id2 G.toFunctor F.toFunctor)
  whiskerR_id2 := fun _ _ => rfl
  whiskerL_vcomp := fun {C D E} G {F₁ F₂ F₃} β α => by
    have hmk : ∀ {u v : StrictMonFunctor C E} {x y : StrictMonNatTrans u v},
        x.toNatTrans = y.toNatTrans → x = y := by
      intro u v x y h; cases x; cases y; cases h; rfl
    exact hmk (Cat2.whiskerL_vcomp G.toFunctor β.toNatTrans α.toNatTrans)
  whiskerR_vcomp := fun _ _ _ => rfl
  interchange := fun {C D E} {G₁ G₂} {F₁ F₂} β α => by
    have hmk : ∀ {u v : StrictMonFunctor C E} {x y : StrictMonNatTrans u v},
        x.toNatTrans = y.toNatTrans → x = y := by
      intro u v x y h; cases x; cases y; cases h; rfl
    exact hmk (Cat2.interchange β.toNatTrans α.toNatTrans)
  whiskerL_id1 := fun {_ _ _ _} _ => HEq.rfl
  whiskerR_id1 := fun {_ _ _ _} _ => HEq.rfl
  whiskerL_comp1 := fun {_ _ _ _} _ _ {_ _} _ => HEq.rfl
  whiskerR_comp1 := fun {_ _ _ _ _ _} _ _ _ => HEq.rfl
  whisker_assoc := fun {_ _ _ _} _ {_ _} _ _ => HEq.rfl

/-- Contravariant 2-presheaves on a small category `X` valued in a 2-category `A`. -/
structure Pshv2Obj (X : SmallCat) (A : TwoCat) where
  obj : X.Obj → A.Obj
  map : ∀ {U V : X.Obj}, X.Hom V U → A.Hom (obj U) (obj V)
  map_id : ∀ U : X.Obj, map (X.id U) = A.id1 (obj U)
  map_comp : ∀ {U V W : X.Obj} (g : X.Hom V U) (f : X.Hom W V),
    map (X.comp g f) = A.comp1 (map f) (map g)

structure Pshv2Hom {X : SmallCat} {A : TwoCat} (F G : Pshv2Obj X A) where
  app : ∀ U : X.Obj, A.Hom (F.obj U) (G.obj U)
  nat : ∀ {U V : X.Obj} (f : X.Hom V U),
    A.comp1 (G.map f) (app U) = A.comp1 (app V) (F.map f)

structure Pshv2Cell {X : SmallCat} {A : TwoCat} {F G : Pshv2Obj X A}
    (η θ : Pshv2Hom F G) where
  app : ∀ U : X.Obj, A.TwoCell (η.app U) (θ.app U)
  nat : ∀ {U V : X.Obj} (f : X.Hom V U),
    HEq (A.whiskerL (G.map f) (app U)) (A.whiskerR (app V) (F.map f))

def PshvTwoCat (X : SmallCat) (A : TwoCat) : TwoCat where
  Obj := Pshv2Obj X A
  Hom := Pshv2Hom
  TwoCell := Pshv2Cell
  id1 := fun F =>
    { app := fun U => A.id1 (F.obj U)
      nat := fun f => (A.comp1_id1 (F.map f)).trans (A.id1_comp1 (F.map f)).symm }
  comp1 := fun {F G H} β α =>
    { app := fun U => A.comp1 (β.app U) (α.app U)
      nat := fun f =>
        (A.assoc1 (H.map f) (β.app _) (α.app _)).symm.trans
          ((congrArg (fun k => A.comp1 k (α.app _)) (β.nat f)).trans
            ((A.assoc1 (β.app _) (G.map f) (α.app _)).trans
              ((congrArg (A.comp1 (β.app _)) (α.nat f)).trans
                (A.assoc1 (β.app _) (α.app _) (F.map f)).symm))) }
  id1_comp1 := fun {F G} α => by
    have hmk : ∀ {x y : Pshv2Hom F G}, x.app = y.app → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun U => A.id1_comp1 (α.app U)))
  comp1_id1 := fun {F G} α => by
    have hmk : ∀ {x y : Pshv2Hom F G}, x.app = y.app → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun U => A.comp1_id1 (α.app U)))
  assoc1 := fun {F G H K} γ β α => by
    have hmk : ∀ {x y : Pshv2Hom F K}, x.app = y.app → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun U => A.assoc1 (γ.app U) (β.app U) (α.app U)))
  id2 := fun {F G} η =>
    { app := fun U => A.id2 (η.app U)
      nat := fun {U V} f => by
        have h1 := A.whiskerL_id2 (G.map f) (η.app U)
        have h2 := A.whiskerR_id2 (η.app V) (F.map f)
        have haux : ∀ {u v : A.Hom (F.obj U) (G.obj V)}, u = v → HEq (A.id2 u) (A.id2 v) := by
          intro u v huv; cases huv; exact HEq.rfl
        exact (heq_of_eq h1).trans ((haux (η.nat f)).trans (heq_of_eq h2).symm) }
  vcomp := fun {F G η θ κ} m₂ m₁ =>
    { app := fun U => A.vcomp (m₂.app U) (m₁.app U)
      nat := fun {U V} f => by
        have h1 := A.whiskerL_vcomp (G.map f) (m₂.app U) (m₁.app U)
        have h2 := A.whiskerR_vcomp (m₂.app V) (m₁.app V) (F.map f)
        have hcomp : ∀ {a1 b1 c1 a2 b2 c2 : A.Hom (F.obj U) (G.obj V)}
            (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2)
            {u1 : A.TwoCell b1 c1} {u2 : A.TwoCell b2 c2}
            {v1 : A.TwoCell a1 b1} {v2 : A.TwoCell a2 b2},
            HEq u1 u2 → HEq v1 v2 → HEq (A.vcomp u1 v1) (A.vcomp u2 v2) := by
          intro a1 b1 c1 a2 b2 c2 ha hb hc u1 u2 v1 v2 hu hv
          cases ha; cases hb; cases hc; cases eq_of_heq hu; cases eq_of_heq hv; exact HEq.rfl
        exact (heq_of_eq h1).trans ((hcomp (η.nat f) (θ.nat f) (κ.nat f) (m₂.nat f) (m₁.nat f)).trans (heq_of_eq h2).symm) }
  id2_vcomp := fun {F G η θ} m => by
    have hmk : ∀ {x y : Pshv2Cell η θ}, x.app = y.app → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun U => A.id2_vcomp (m.app U)))
  vcomp_id2 := fun {F G η θ} m => by
    have hmk : ∀ {x y : Pshv2Cell η θ}, x.app = y.app → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun U => A.vcomp_id2 (m.app U)))
  vassoc := fun {F G η θ κ μ} m₃ m₂ m₁ => by
    have hmk : ∀ {x y : Pshv2Cell η μ}, x.app = y.app → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun U => A.vassoc (m₃.app U) (m₂.app U) (m₁.app U)))
  whiskerL := fun {F G H} β {α₁ α₂} m =>
    { app := fun U => A.whiskerL (β.app U) (m.app U)
      nat := fun {U V} f => by
        have h1 : HEq (A.whiskerL (H.map f) (A.whiskerL (β.app U) (m.app U)))
            (A.whiskerL (A.comp1 (H.map f) (β.app U)) (m.app U)) :=
          (A.whiskerL_comp1 (H.map f) (β.app U) (m.app U)).symm
        have h2 : HEq (A.whiskerL (A.comp1 (H.map f) (β.app U)) (m.app U))
            (A.whiskerL (A.comp1 (β.app V) (G.map f)) (m.app U)) := by
          have haux : ∀ {u v : A.Hom (G.obj U) (H.obj V)}, u = v →
              HEq (A.whiskerL u (m.app U)) (A.whiskerL v (m.app U)) := by
            intro u v huv; cases huv; exact HEq.rfl
          exact haux (β.nat f)
        have h3 : HEq (A.whiskerL (A.comp1 (β.app V) (G.map f)) (m.app U))
            (A.whiskerL (β.app V) (A.whiskerL (G.map f) (m.app U))) :=
          A.whiskerL_comp1 (β.app V) (G.map f) (m.app U)
        have h4 : HEq (A.whiskerL (β.app V) (A.whiskerL (G.map f) (m.app U)))
            (A.whiskerL (β.app V) (A.whiskerR (m.app V) (F.map f))) := by
          have haux : ∀ {u1 u2 v1 v2 : A.Hom (F.obj U) (G.obj V)}
              (hu : u1 = u2) (hv : v1 = v2) (x : A.TwoCell u1 v1) (y : A.TwoCell u2 v2),
              HEq x y → HEq (A.whiskerL (β.app V) x) (A.whiskerL (β.app V) y) := by
            intro u1 u2 v1 v2 hu hv x y hxy
            cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
          exact haux (α₁.nat f) (α₂.nat f) _ _ (m.nat f)
        have h5 : HEq (A.whiskerL (β.app V) (A.whiskerR (m.app V) (F.map f)))
            (A.whiskerR (A.whiskerL (β.app V) (m.app V)) (F.map f)) :=
          (A.whisker_assoc (β.app V) (m.app V) (F.map f)).symm
        exact h1.trans (h2.trans (h3.trans (h4.trans h5))) }
  whiskerR := fun {F G H} {β₁ β₂} m α =>
    { app := fun U => A.whiskerR (m.app U) (α.app U)
      nat := fun {U V} f => by
        have h1 : HEq (A.whiskerL (H.map f) (A.whiskerR (m.app U) (α.app U)))
            (A.whiskerR (A.whiskerL (H.map f) (m.app U)) (α.app U)) :=
          (A.whisker_assoc (H.map f) (m.app U) (α.app U)).symm
        have h2 : HEq (A.whiskerR (A.whiskerL (H.map f) (m.app U)) (α.app U))
            (A.whiskerR (A.whiskerR (m.app V) (G.map f)) (α.app U)) := by
          have haux : ∀ {u1 u2 v1 v2 : A.Hom (G.obj U) (H.obj V)}
              (hu : u1 = u2) (hv : v1 = v2) (x : A.TwoCell u1 v1) (y : A.TwoCell u2 v2),
              HEq x y → HEq (A.whiskerR x (α.app U)) (A.whiskerR y (α.app U)) := by
            intro u1 u2 v1 v2 hu hv x y hxy
            cases hu; cases hv; cases eq_of_heq hxy; exact HEq.rfl
          exact haux (β₁.nat f) (β₂.nat f) _ _ (m.nat f)
        have h3 : HEq (A.whiskerR (A.whiskerR (m.app V) (G.map f)) (α.app U))
            (A.whiskerR (m.app V) (A.comp1 (G.map f) (α.app U))) :=
          (A.whiskerR_comp1 (m.app V) (G.map f) (α.app U)).symm
        have h4 : HEq (A.whiskerR (m.app V) (A.comp1 (G.map f) (α.app U)))
            (A.whiskerR (m.app V) (A.comp1 (α.app V) (F.map f))) := by
          have haux : ∀ {u v : A.Hom (F.obj U) (G.obj V)}, u = v →
              HEq (A.whiskerR (m.app V) u) (A.whiskerR (m.app V) v) := by
            intro u v huv; cases huv; exact HEq.rfl
          exact haux (α.nat f)
        have h5 : HEq (A.whiskerR (m.app V) (A.comp1 (α.app V) (F.map f)))
            (A.whiskerR (A.whiskerR (m.app V) (α.app V)) (F.map f)) :=
          A.whiskerR_comp1 (m.app V) (α.app V) (F.map f)
        exact h1.trans (h2.trans (h3.trans (h4.trans h5))) }
  whiskerL_id2 := fun {F G H} β α => by
    have hmk : ∀ {u : Pshv2Hom F H} {x y : Pshv2Cell u u}, x.app = y.app → x = y := by
      intro u x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun U => A.whiskerL_id2 (β.app U) (α.app U)))
  whiskerR_id2 := fun {F G H} β α => by
    have hmk : ∀ {u : Pshv2Hom F H} {x y : Pshv2Cell u u}, x.app = y.app → x = y := by
      intro u x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun U => A.whiskerR_id2 (β.app U) (α.app U)))
  whiskerL_vcomp := fun {F G H} β {α₁ α₂ α₃} m₂ m₁ => by
    have hmk : ∀ {u v : Pshv2Hom F H} {x y : Pshv2Cell u v}, x.app = y.app → x = y := by
      intro u v x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun U => A.whiskerL_vcomp (β.app U) (m₂.app U) (m₁.app U)))
  whiskerR_vcomp := fun {F G H} {β₁ β₂ β₃} m₂ m₁ α => by
    have hmk : ∀ {u v : Pshv2Hom F H} {x y : Pshv2Cell u v}, x.app = y.app → x = y := by
      intro u v x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun U => A.whiskerR_vcomp (m₂.app U) (m₁.app U) (α.app U)))
  interchange := fun {F G H} {β₁ β₂} {α₁ α₂} m₂ m₁ => by
    have hmk : ∀ {u v : Pshv2Hom F H} {x y : Pshv2Cell u v}, x.app = y.app → x = y := by
      intro u v x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun U => A.interchange (m₂.app U) (m₁.app U)))
  whiskerL_id1 := fun {F G} {η θ} m => by
    have heq_hom : ∀ {u v : Pshv2Hom F G}, u.app = v.app → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    have hmk : ∀ {η1 η2 θ1 θ2 : Pshv2Hom F G} (h1 : η1 = η2) (h2 : θ1 = θ2)
        (a : Pshv2Cell η1 θ1) (b : Pshv2Cell η2 θ2),
        (∀ U, HEq (a.app U) (b.app U)) → HEq a b := by
      intro η1 η2 θ1 θ2 h1 h2 a b hab
      cases h1; cases h2; cases a; cases b
      have h : ∀ U, _ = _ := fun U => eq_of_heq (hab U)
      have hf := funext h
      cases hf; exact HEq.rfl
    exact hmk (heq_hom (funext (fun U => A.id1_comp1 (η.app U))))
              (heq_hom (funext (fun U => A.id1_comp1 (θ.app U))))
              _ _ (fun U => A.whiskerL_id1 (m.app U))
  whiskerR_id1 := fun {F G} {η θ} m => by
    have heq_hom : ∀ {u v : Pshv2Hom F G}, u.app = v.app → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    have hmk : ∀ {η1 η2 θ1 θ2 : Pshv2Hom F G} (h1 : η1 = η2) (h2 : θ1 = θ2)
        (a : Pshv2Cell η1 θ1) (b : Pshv2Cell η2 θ2),
        (∀ U, HEq (a.app U) (b.app U)) → HEq a b := by
      intro η1 η2 θ1 θ2 h1 h2 a b hab
      cases h1; cases h2; cases a; cases b
      have hf := funext (fun U => eq_of_heq (hab U))
      cases hf; exact HEq.rfl
    exact hmk (heq_hom (funext (fun U => A.comp1_id1 (η.app U))))
              (heq_hom (funext (fun U => A.comp1_id1 (θ.app U))))
              _ _ (fun U => A.whiskerR_id1 (m.app U))
  whiskerL_comp1 := fun {F G H K} γ β {α₁ α₂} m => by
    have heq_hom : ∀ {u v : Pshv2Hom F K}, u.app = v.app → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    have hmk : ∀ {η1 η2 θ1 θ2 : Pshv2Hom F K} (h1 : η1 = η2) (h2 : θ1 = θ2)
        (a : Pshv2Cell η1 θ1) (b : Pshv2Cell η2 θ2),
        (∀ U, HEq (a.app U) (b.app U)) → HEq a b := by
      intro η1 η2 θ1 θ2 h1 h2 a b hab
      cases h1; cases h2; cases a; cases b
      have hf := funext (fun U => eq_of_heq (hab U))
      cases hf; exact HEq.rfl
    exact hmk (heq_hom (funext (fun U => A.assoc1 (γ.app U) (β.app U) (α₁.app U))))
              (heq_hom (funext (fun U => A.assoc1 (γ.app U) (β.app U) (α₂.app U))))
              _ _ (fun U => A.whiskerL_comp1 (γ.app U) (β.app U) (m.app U))
  whiskerR_comp1 := fun {F G H K} {γ₁ γ₂} m β α => by
    have heq_hom : ∀ {u v : Pshv2Hom F K}, u.app = v.app → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    have hmk : ∀ {η1 η2 θ1 θ2 : Pshv2Hom F K} (h1 : η1 = η2) (h2 : θ1 = θ2)
        (a : Pshv2Cell η1 θ1) (b : Pshv2Cell η2 θ2),
        (∀ U, HEq (a.app U) (b.app U)) → HEq a b := by
      intro η1 η2 θ1 θ2 h1 h2 a b hab
      cases h1; cases h2; cases a; cases b
      have hf := funext (fun U => eq_of_heq (hab U))
      cases hf; exact HEq.rfl
    exact hmk (heq_hom (funext (fun U => (A.assoc1 (γ₁.app U) (β.app U) (α.app U)).symm)))
              (heq_hom (funext (fun U => (A.assoc1 (γ₂.app U) (β.app U) (α.app U)).symm)))
              _ _ (fun U => A.whiskerR_comp1 (m.app U) (β.app U) (α.app U))
  whisker_assoc := fun {F G H K} γ {β₁ β₂} m α => by
    have heq_hom : ∀ {u v : Pshv2Hom F K}, u.app = v.app → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    have hmk : ∀ {η1 η2 θ1 θ2 : Pshv2Hom F K} (h1 : η1 = η2) (h2 : θ1 = θ2)
        (a : Pshv2Cell η1 θ1) (b : Pshv2Cell η2 θ2),
        (∀ U, HEq (a.app U) (b.app U)) → HEq a b := by
      intro η1 η2 θ1 θ2 h1 h2 a b hab
      cases h1; cases h2; cases a; cases b
      have hf := funext (fun U => eq_of_heq (hab U))
      cases hf; exact HEq.rfl
    exact hmk (heq_hom (funext (fun U => A.assoc1 (γ.app U) (β₁.app U) (α.app U))))
              (heq_hom (funext (fun U => A.assoc1 (γ.app U) (β₂.app U) (α.app U))))
              _ _ (fun U => A.whisker_assoc (γ.app U) (m.app U) (α.app U))

/-! ### Part 2 Definitions: Grothendieck Sites, 2-Sheaves, Products, and Monoidal Lifting -/

structure CoveringFamily (X : SmallCat) (U : X.Obj) where
  Idx : Type
  dom : Idx → X.Obj
  mor : ∀ i : Idx, X.Hom (dom i) U

structure GrothendieckSite where
  base : SmallCat
  Cov : ∀ _U : base.Obj, Type
  family : ∀ {U : base.Obj}, Cov U → CoveringFamily base U

/-- Forgetful map sending a `MonCat2`-valued 2-presheaf to its underlying `Cat2`-valued 2-presheaf. -/
def forgetMonPshv (X : SmallCat) (F : Pshv2Obj X MonCat2) : Pshv2Obj X Cat2 where
  obj := fun U => (F.obj U).cat
  map := fun f => (F.map f).toFunctor
  map_id := fun U => congrArg StrictMonFunctor.toFunctor (F.map_id U)
  map_comp := fun g f => congrArg StrictMonFunctor.toFunctor (F.map_comp g f)

/-- Strict matching family in a `Cat2`-valued 2-presheaf over a covering family `cov`. -/
structure CatMatchingObj {X : SmallCat} (F : Pshv2Obj X Cat2) {U : X.Obj}
    (cov : CoveringFamily X U) where
  sec : ∀ i : cov.Idx, (F.obj (cov.dom i)).Obj
  compat : ∀ (i j : cov.Idx) (W : X.Obj) (p₁ : X.Hom W (cov.dom i)) (p₂ : X.Hom W (cov.dom j)),
    X.comp (cov.mor i) p₁ = X.comp (cov.mor j) p₂ →
    (F.map p₁).obj (sec i) = (F.map p₂).obj (sec j)

structure CatMatchingHom {X : SmallCat} {F : Pshv2Obj X Cat2} {U : X.Obj}
    {cov : CoveringFamily X U} (x y : CatMatchingObj F cov) where
  sec : ∀ i : cov.Idx, (F.obj (cov.dom i)).Hom (x.sec i) (y.sec i)
  compat : ∀ (i j : cov.Idx) (W : X.Obj) (p₁ : X.Hom W (cov.dom i)) (p₂ : X.Hom W (cov.dom j)),
    X.comp (cov.mor i) p₁ = X.comp (cov.mor j) p₂ →
    HEq ((F.map p₁).map (sec i)) ((F.map p₂).map (sec j))

/-- A `Cat2`-valued 2-presheaf is a strict 2-sheaf when objects and morphisms glue uniquely along covers. -/
def IsCatTwoSheaf (S : GrothendieckSite) (F : Pshv2Obj S.base Cat2) : Prop :=
  ∀ (U : S.base.Obj) (c : S.Cov U),
    (∀ m : CatMatchingObj F (S.family c),
      ∃ x : (F.obj U).Obj,
        (∀ i, (F.map ((S.family c).mor i)).obj x = m.sec i) ∧
        (∀ y : (F.obj U).Obj, (∀ i, (F.map ((S.family c).mor i)).obj y = m.sec i) → y = x)) ∧
    (∀ (x y : (F.obj U).Obj)
       (m : CatMatchingHom (F := F) (cov := S.family c)
         { sec := fun i => (F.map ((S.family c).mor i)).obj x
           compat := fun i j W p₁ p₂ h => by
             have h1 : (F.map p₁).obj ((F.map ((S.family c).mor i)).obj x) =
                 (F.map (S.base.comp ((S.family c).mor i) p₁)).obj x :=
               congrArg (fun (k : CatFunctor _ _) => k.obj x) (F.map_comp ((S.family c).mor i) p₁).symm
             have h2 : (F.map p₂).obj ((F.map ((S.family c).mor j)).obj x) =
                 (F.map (S.base.comp ((S.family c).mor j) p₂)).obj x :=
               congrArg (fun (k : CatFunctor _ _) => k.obj x) (F.map_comp ((S.family c).mor j) p₂).symm
             exact h1.trans ((congrArg (fun k => (F.map k).obj x) h).trans h2.symm) }
         { sec := fun i => (F.map ((S.family c).mor i)).obj y
           compat := fun i j W p₁ p₂ h => by
             have h1 : (F.map p₁).obj ((F.map ((S.family c).mor i)).obj y) =
                 (F.map (S.base.comp ((S.family c).mor i) p₁)).obj y :=
               congrArg (fun (k : CatFunctor _ _) => k.obj y) (F.map_comp ((S.family c).mor i) p₁).symm
             have h2 : (F.map p₂).obj ((F.map ((S.family c).mor j)).obj y) =
                 (F.map (S.base.comp ((S.family c).mor j) p₂)).obj y :=
               congrArg (fun (k : CatFunctor _ _) => k.obj y) (F.map_comp ((S.family c).mor j) p₂).symm
             exact h1.trans ((congrArg (fun k => (F.map k).obj y) h).trans h2.symm) }),
      ∃ f : (F.obj U).Hom x y,
        (∀ i, (F.map ((S.family c).mor i)).map f = m.sec i) ∧
        (∀ g : (F.obj U).Hom x y, (∀ i, (F.map ((S.family c).mor i)).map g = m.sec i) → g = f))

/-- A `MonCat2`-valued 2-presheaf is a `MonCat2`-sheaf when for every cover, the restriction cone
`F(U) → {F(U_i)}` is a strict 2-descent limit in `MonCat2` (universal among `MonCat2`-cones). -/
def IsMonTwoSheaf (S : GrothendieckSite) (F : Pshv2Obj S.base MonCat2) : Prop :=
  ∀ (U : S.base.Obj) (c : S.Cov U) (T : StrictMonCat),
    (∀ (k : ∀ i : (S.family c).Idx, StrictMonFunctor T (F.obj ((S.family c).dom i))),
      (∀ (i j : (S.family c).Idx) (W : S.base.Obj)
         (p₁ : S.base.Hom W ((S.family c).dom i)) (p₂ : S.base.Hom W ((S.family c).dom j)),
         S.base.comp ((S.family c).mor i) p₁ = S.base.comp ((S.family c).mor j) p₂ →
         MonCat2.comp1 (F.map p₁) (k i) = MonCat2.comp1 (F.map p₂) (k j)) →
      ∃ h : StrictMonFunctor T (F.obj U),
        (∀ i, MonCat2.comp1 (F.map ((S.family c).mor i)) h = k i) ∧
        (∀ h' : StrictMonFunctor T (F.obj U),
          (∀ i, MonCat2.comp1 (F.map ((S.family c).mor i)) h' = k i) → h' = h)) ∧
    (∀ (h₁ h₂ : StrictMonFunctor T (F.obj U))
       (α : ∀ i : (S.family c).Idx,
         StrictMonNatTrans (MonCat2.comp1 (F.map ((S.family c).mor i)) h₁)
           (MonCat2.comp1 (F.map ((S.family c).mor i)) h₂)),
      (∀ (i j : (S.family c).Idx) (W : S.base.Obj)
         (p₁ : S.base.Hom W ((S.family c).dom i)) (p₂ : S.base.Hom W ((S.family c).dom j)),
         S.base.comp ((S.family c).mor i) p₁ = S.base.comp ((S.family c).mor j) p₂ →
         HEq (MonCat2.whiskerL (F.map p₁) (α i)) (MonCat2.whiskerL (F.map p₂) (α j))) →
      ∃ β : StrictMonNatTrans h₁ h₂,
        (∀ i, MonCat2.whiskerL (F.map ((S.family c).mor i)) β = α i) ∧
        (∀ β' : StrictMonNatTrans h₁ h₂,
          (∀ i, MonCat2.whiskerL (F.map ((S.family c).mor i)) β' = α i) → β' = β))

/-! ### Binary Products and Terminal Objects in a 2-Category -/

structure HasBinaryProducts2 (K : TwoCat) where
  prod : K.Obj → K.Obj → K.Obj
  fst : ∀ A B : K.Obj, K.Hom (prod A B) A
  snd : ∀ A B : K.Obj, K.Hom (prod A B) B
  pair1 : ∀ {X A B : K.Obj}, K.Hom X A → K.Hom X B → K.Hom X (prod A B)
  fst_pair1 : ∀ {X A B : K.Obj} (f : K.Hom X A) (g : K.Hom X B),
    K.comp1 (fst A B) (pair1 f g) = f
  snd_pair1 : ∀ {X A B : K.Obj} (f : K.Hom X A) (g : K.Hom X B),
    K.comp1 (snd A B) (pair1 f g) = g
  pair1_uniq : ∀ {X A B : K.Obj} (h₁ h₂ : K.Hom X (prod A B)),
    K.comp1 (fst A B) h₁ = K.comp1 (fst A B) h₂ →
    K.comp1 (snd A B) h₁ = K.comp1 (snd A B) h₂ → h₁ = h₂
  pair2 : ∀ {X A B : K.Obj} {h₁ h₂ : K.Hom X (prod A B)},
    K.TwoCell (K.comp1 (fst A B) h₁) (K.comp1 (fst A B) h₂) →
    K.TwoCell (K.comp1 (snd A B) h₁) (K.comp1 (snd A B) h₂) →
    K.TwoCell h₁ h₂
  fst_pair2 : ∀ {X A B : K.Obj} {h₁ h₂ : K.Hom X (prod A B)}
    (α : K.TwoCell (K.comp1 (fst A B) h₁) (K.comp1 (fst A B) h₂))
    (β : K.TwoCell (K.comp1 (snd A B) h₁) (K.comp1 (snd A B) h₂)),
    K.whiskerL (fst A B) (pair2 α β) = α
  snd_pair2 : ∀ {X A B : K.Obj} {h₁ h₂ : K.Hom X (prod A B)}
    (α : K.TwoCell (K.comp1 (fst A B) h₁) (K.comp1 (fst A B) h₂))
    (β : K.TwoCell (K.comp1 (snd A B) h₁) (K.comp1 (snd A B) h₂)),
    K.whiskerL (snd A B) (pair2 α β) = β
  pair2_uniq : ∀ {X A B : K.Obj} {h₁ h₂ : K.Hom X (prod A B)}
    (γ₁ γ₂ : K.TwoCell h₁ h₂),
    K.whiskerL (fst A B) γ₁ = K.whiskerL (fst A B) γ₂ →
    K.whiskerL (snd A B) γ₁ = K.whiskerL (snd A B) γ₂ → γ₁ = γ₂

structure HasTerminal2 (K : TwoCat) where
  term : K.Obj
  toTerm : ∀ X : K.Obj, K.Hom X term
  toTerm_uniq : ∀ {X : K.Obj} (f g : K.Hom X term), f = g
  toTerm_cell_uniq : ∀ {X : K.Obj} {f g : K.Hom X term} (α β : K.TwoCell f g), α = β

def PreservesBinProd2 (K : TwoCat) (P : HasBinaryProducts2 K) (F : TwoFunctor K K) : Prop :=
  ∀ A B : K.Obj,
    ∃ inv : K.Hom (P.prod (F.obj A) (F.obj B)) (F.obj (P.prod A B)),
      K.comp1 inv (P.pair1 (F.map1 (P.fst A B)) (F.map1 (P.snd A B))) = K.id1 (F.obj (P.prod A B)) ∧
      K.comp1 (P.pair1 (F.map1 (P.fst A B)) (F.map1 (P.snd A B))) inv = K.id1 (P.prod (F.obj A) (F.obj B))

def PreservesTerm2 (K : TwoCat) (T : HasTerminal2 K) (F : TwoFunctor K K) : Prop :=
  ∃ inv : K.Hom T.term (F.obj T.term),
    K.comp1 inv (T.toTerm (F.obj T.term)) = K.id1 (F.obj T.term) ∧
    K.comp1 (T.toTerm (F.obj T.term)) inv = K.id1 T.term

def prodSmallCat (C D : SmallCat) : SmallCat where
  Obj := C.Obj × D.Obj
  Hom := fun x y => C.Hom x.1 y.1 × D.Hom x.2 y.2
  id := fun x => (C.id x.1, D.id x.2)
  comp := fun g f => (C.comp g.1 f.1, D.comp g.2 f.2)
  id_comp := fun f => Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_id := fun f => Prod.ext (C.comp_id f.1) (D.comp_id f.2)
  assoc := fun h g f => Prod.ext (C.assoc h.1 g.1 f.1) (D.assoc h.2 g.2 f.2)

def unitSmallCat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

def cat2BinProd : HasBinaryProducts2 Cat2 where
  prod := prodSmallCat
  fst := fun C D =>
    { obj := Prod.fst, map := Prod.fst, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  snd := fun C D =>
    { obj := Prod.snd, map := Prod.snd, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  pair1 := fun f g =>
    { obj := fun x => (f.obj x, g.obj x)
      map := fun u => (f.map u, g.map u)
      map_id := fun x => Prod.ext (f.map_id x) (g.map_id x)
      map_comp := fun v u => Prod.ext (f.map_comp v u) (g.map_comp v u) }
  fst_pair1 := fun _ _ => rfl
  snd_pair1 := fun _ _ => rfl
  pair1_uniq := fun {X C D} h₁ h₂ hfst hsnd => by
    cases h₁ with | mk o1 m1 _ _ =>
    cases h₂ with | mk o2 m2 _ _ =>
    have ho : o1 = o2 := funext (fun x =>
      Prod.ext (congrArg (fun (k : CatFunctor X C) => k.obj x) hfst)
               (congrArg (fun (k : CatFunctor X D) => k.obj x) hsnd))
    cases ho
    have hfst_m : ∀ {a b : X.Obj} (u : X.Hom a b), (m1 u).1 = (m2 u).1 := by
      have h1 : (fun {a b : X.Obj} (u : X.Hom a b) => (m1 u).1) = (fun {a b : X.Obj} (u : X.Hom a b) => (m2 u).1) :=
        by injection hfst
      intro a b u; exact congrFun (congrFun (congrFun h1 a) b) u
    have hsnd_m : ∀ {a b : X.Obj} (u : X.Hom a b), (m1 u).2 = (m2 u).2 := by
      have h2 : (fun {a b : X.Obj} (u : X.Hom a b) => (m1 u).2) = (fun {a b : X.Obj} (u : X.Hom a b) => (m2 u).2) :=
        by injection hsnd
      intro a b u; exact congrFun (congrFun (congrFun h2 a) b) u
    have hm' : @m1 = @m2 := funext (fun a => funext (fun b => funext (fun u => Prod.ext (hfst_m u) (hsnd_m u))))
    cases hm'; rfl
  pair2 := fun α β =>
    { app := fun x => (α.app x, β.app x)
      naturality := fun u => Prod.ext (α.naturality u) (β.naturality u) }
  fst_pair2 := fun _ _ => rfl
  snd_pair2 := fun _ _ => rfl
  pair2_uniq := fun γ₁ γ₂ hfst hsnd => by
    cases γ₁ with | mk a1 _ =>
    cases γ₂ with | mk a2 _ =>
    have ha : a1 = a2 := funext (fun x =>
      Prod.ext (congrArg (fun (k : CatNatTrans _ _) => k.app x) hfst)
               (congrArg (fun (k : CatNatTrans _ _) => k.app x) hsnd))
    cases ha; rfl

def cat2Terminal : HasTerminal2 Cat2 where
  term := unitSmallCat
  toTerm := fun _ =>
    { obj := fun _ => (), map := fun _ => (), map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  toTerm_uniq := fun f g => by
    cases f with | mk o1 m1 _ _ =>
    cases g with | mk o2 m2 _ _ =>
    have ho : o1 = o2 := funext (fun _ => rfl)
    cases ho
    have hm : @m1 = @m2 := funext (fun _ => funext (fun _ => funext (fun _ => rfl)))
    cases hm; rfl
  toTerm_cell_uniq := fun α β => by
    cases α with | mk a1 _ =>
    cases β with | mk a2 _ =>
    have ha : a1 = a2 := funext (fun _ => rfl)
    cases ha; rfl

/-- Pointwise binary products in `PshvTwoCat X A` whenever `A` has binary products. -/
def pshvBinProd (X : SmallCat) (A : TwoCat) (P : HasBinaryProducts2 A) :
    HasBinaryProducts2 (PshvTwoCat X A) where
  prod := fun F G =>
    { obj := fun U => P.prod (F.obj U) (G.obj U)
      map := fun f => P.pair1 (A.comp1 (F.map f) (P.fst _ _)) (A.comp1 (G.map f) (P.snd _ _))
      map_id := fun U =>
        P.pair1_uniq _ _
          ((P.fst_pair1 _ _).trans ((congrArg (fun k => A.comp1 k _) (F.map_id U)).trans
            ((A.id1_comp1 _).trans (A.comp1_id1 _).symm)))
          ((P.snd_pair1 _ _).trans ((congrArg (fun k => A.comp1 k _) (G.map_id U)).trans
            ((A.id1_comp1 _).trans (A.comp1_id1 _).symm)))
      map_comp := fun g f =>
        P.pair1_uniq _ _
          ((P.fst_pair1 _ _).trans ((congrArg (fun k => A.comp1 k _) (F.map_comp g f)).trans
            ((A.assoc1 _ _ _).trans ((congrArg (A.comp1 _) (P.fst_pair1 _ _).symm).trans
              ((A.assoc1 _ _ _).symm.trans ((congrArg (fun k => A.comp1 k _) (P.fst_pair1 _ _).symm).trans
                (A.assoc1 _ _ _)))))))
          ((P.snd_pair1 _ _).trans ((congrArg (fun k => A.comp1 k _) (G.map_comp g f)).trans
            ((A.assoc1 _ _ _).trans ((congrArg (A.comp1 _) (P.snd_pair1 _ _).symm).trans
              ((A.assoc1 _ _ _).symm.trans ((congrArg (fun k => A.comp1 k _) (P.snd_pair1 _ _).symm).trans
                (A.assoc1 _ _ _))))))) }
  fst := fun F G =>
    { app := fun U => P.fst (F.obj U) (G.obj U)
      nat := fun f => (P.fst_pair1 _ _).symm }
  snd := fun F G =>
    { app := fun U => P.snd (F.obj U) (G.obj U)
      nat := fun f => (P.snd_pair1 _ _).symm }
  pair1 := fun {H F G} η θ =>
    { app := fun U => P.pair1 (η.app U) (θ.app U)
      nat := fun f =>
        P.pair1_uniq _ _
          ((A.assoc1 _ _ _).symm.trans ((congrArg (fun k => A.comp1 k _) (P.fst_pair1 _ _)).trans
            ((A.assoc1 _ _ _).trans ((congrArg (A.comp1 _) (P.fst_pair1 _ _)).trans
              ((η.nat f).trans ((congrArg (fun k => A.comp1 k _) (P.fst_pair1 _ _).symm).trans
                (A.assoc1 _ _ _)))))))
          ((A.assoc1 _ _ _).symm.trans ((congrArg (fun k => A.comp1 k _) (P.snd_pair1 _ _)).trans
            ((A.assoc1 _ _ _).trans ((congrArg (A.comp1 _) (P.snd_pair1 _ _)).trans
              ((θ.nat f).trans ((congrArg (fun k => A.comp1 k _) (P.snd_pair1 _ _).symm).trans
                (A.assoc1 _ _ _))))))) }
  fst_pair1 := fun {H F G} η θ => by
    have hmk : ∀ {x y : Pshv2Hom H F}, x.app = y.app → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun U => P.fst_pair1 (η.app U) (θ.app U)))
  snd_pair1 := fun {H F G} η θ => by
    have hmk : ∀ {x y : Pshv2Hom H G}, x.app = y.app → x = y := by
      intro x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun U => P.snd_pair1 (η.app U) (θ.app U)))
  pair1_uniq := fun h₁ h₂ hfst hsnd => by
    cases h₁ with | mk a1 _ =>
    cases h₂ with | mk a2 _ =>
    have ha : a1 = a2 := funext (fun U =>
      P.pair1_uniq (a1 U) (a2 U)
        (congrArg (fun (k : Pshv2Hom _ _) => k.app U) hfst)
        (congrArg (fun (k : Pshv2Hom _ _) => k.app U) hsnd))
    cases ha; rfl
  pair2 := fun {H F G} {h₁ h₂} m₁ m₂ =>
    { app := fun U => P.pair2 (m₁.app U) (m₂.app U)
      nat := fun {U V} f => by
        have hcomp_eq : ∀ {u1 u2 v1 v2 : A.Hom (H.obj U) (P.prod (F.obj V) (G.obj V))}
            (hu : u1 = u2) (hv : v1 = v2) (x : A.TwoCell u1 v1) (y : A.TwoCell u2 v2),
            HEq (A.whiskerL (P.fst (F.obj V) (G.obj V)) x) (A.whiskerL (P.fst (F.obj V) (G.obj V)) y) →
            HEq (A.whiskerL (P.snd (F.obj V) (G.obj V)) x) (A.whiskerL (P.snd (F.obj V) (G.obj V)) y) →
            HEq x y := by
          intro u1 u2 v1 v2 hu hv x y h1 h2
          cases hu; cases hv
          exact heq_of_eq (P.pair2_uniq x y (eq_of_heq h1) (eq_of_heq h2))
        apply hcomp_eq (h₁.nat f) (h₂.nat f)
        · have l1 : HEq (A.whiskerL (P.fst (F.obj V) (G.obj V))
              (A.whiskerL (P.pair1 (A.comp1 (F.map f) (P.fst _ _)) (A.comp1 (G.map f) (P.snd _ _)))
                (P.pair2 (m₁.app U) (m₂.app U))))
              (A.whiskerL (A.comp1 (F.map f) (P.fst _ _)) (P.pair2 (m₁.app U) (m₂.app U))) := by
            have ha := (A.whiskerL_comp1 (P.fst (F.obj V) (G.obj V))
              (P.pair1 (A.comp1 (F.map f) (P.fst _ _)) (A.comp1 (G.map f) (P.snd _ _)))
              (P.pair2 (m₁.app U) (m₂.app U))).symm
            have haux : ∀ {u v : A.Hom (P.prod (F.obj U) (G.obj U)) (F.obj V)}, u = v →
                HEq (A.whiskerL u (P.pair2 (m₁.app U) (m₂.app U)))
                    (A.whiskerL v (P.pair2 (m₁.app U) (m₂.app U))) := by
              intro u v huv; cases huv; exact HEq.rfl
            exact ha.trans (haux (P.fst_pair1 _ _))
          have l2 : HEq (A.whiskerL (A.comp1 (F.map f) (P.fst _ _)) (P.pair2 (m₁.app U) (m₂.app U)))
              (A.whiskerL (F.map f) (m₁.app U)) := by
            exact (A.whiskerL_comp1 (F.map f) (P.fst (F.obj U) (G.obj U)) (P.pair2 (m₁.app U) (m₂.app U))).trans (heq_of_eq (congrArg (A.whiskerL (F.map f)) (P.fst_pair2 (m₁.app U) (m₂.app U))))
          have r1 : HEq (A.whiskerL (P.fst (F.obj V) (G.obj V))
              (A.whiskerR (P.pair2 (m₁.app V) (m₂.app V)) (H.map f)))
              (A.whiskerR (m₁.app V) (H.map f)) := by
            exact (A.whisker_assoc (P.fst (F.obj V) (G.obj V)) (P.pair2 (m₁.app V) (m₂.app V)) (H.map f)).symm.trans (heq_of_eq (congrArg (fun k => A.whiskerR k (H.map f)) (P.fst_pair2 (m₁.app V) (m₂.app V))))
          exact l1.trans (l2.trans ((m₁.nat f).trans r1.symm))
        · have l1 : HEq (A.whiskerL (P.snd (F.obj V) (G.obj V))
              (A.whiskerL (P.pair1 (A.comp1 (F.map f) (P.fst _ _)) (A.comp1 (G.map f) (P.snd _ _)))
                (P.pair2 (m₁.app U) (m₂.app U))))
              (A.whiskerL (A.comp1 (G.map f) (P.snd _ _)) (P.pair2 (m₁.app U) (m₂.app U))) := by
            have ha := (A.whiskerL_comp1 (P.snd (F.obj V) (G.obj V))
              (P.pair1 (A.comp1 (F.map f) (P.fst _ _)) (A.comp1 (G.map f) (P.snd _ _)))
              (P.pair2 (m₁.app U) (m₂.app U))).symm
            have haux : ∀ {u v : A.Hom (P.prod (F.obj U) (G.obj U)) (G.obj V)}, u = v →
                HEq (A.whiskerL u (P.pair2 (m₁.app U) (m₂.app U)))
                    (A.whiskerL v (P.pair2 (m₁.app U) (m₂.app U))) := by
              intro u v huv; cases huv; exact HEq.rfl
            exact ha.trans (haux (P.snd_pair1 _ _))
          have l2 : HEq (A.whiskerL (A.comp1 (G.map f) (P.snd _ _)) (P.pair2 (m₁.app U) (m₂.app U)))
              (A.whiskerL (G.map f) (m₂.app U)) := by
            exact (A.whiskerL_comp1 (G.map f) (P.snd (F.obj U) (G.obj U)) (P.pair2 (m₁.app U) (m₂.app U))).trans (heq_of_eq (congrArg (A.whiskerL (G.map f)) (P.snd_pair2 (m₁.app U) (m₂.app U))))
          have r1 : HEq (A.whiskerL (P.snd (F.obj V) (G.obj V))
              (A.whiskerR (P.pair2 (m₁.app V) (m₂.app V)) (H.map f)))
              (A.whiskerR (m₂.app V) (H.map f)) := by
            exact (A.whisker_assoc (P.snd (F.obj V) (G.obj V)) (P.pair2 (m₁.app V) (m₂.app V)) (H.map f)).symm.trans (heq_of_eq (congrArg (fun k => A.whiskerR k (H.map f)) (P.snd_pair2 (m₁.app V) (m₂.app V))))
          exact l1.trans (l2.trans ((m₂.nat f).trans r1.symm)) }
  fst_pair2 := fun {H F G h₁ h₂} m₁ m₂ => by
    have hmk : ∀ {u v : Pshv2Hom H F} {x y : Pshv2Cell u v}, x.app = y.app → x = y := by
      intro u v x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun U => P.fst_pair2 (m₁.app U) (m₂.app U)))
  snd_pair2 := fun {H F G h₁ h₂} m₁ m₂ => by
    have hmk : ∀ {u v : Pshv2Hom H G} {x y : Pshv2Cell u v}, x.app = y.app → x = y := by
      intro u v x y h; cases x; cases y; cases h; rfl
    exact hmk (funext (fun U => P.snd_pair2 (m₁.app U) (m₂.app U)))
  pair2_uniq := fun γ₁ γ₂ hfst hsnd => by
    cases γ₁ with | mk a1 _ =>
    cases γ₂ with | mk a2 _ =>
    have ha : a1 = a2 := funext (fun U =>
      P.pair2_uniq (a1 U) (a2 U)
        (congrArg (fun (k : Pshv2Cell _ _) => k.app U) hfst)
        (congrArg (fun (k : Pshv2Cell _ _) => k.app U) hsnd))
    cases ha; rfl

def pshvTerm (X : SmallCat) (A : TwoCat) (T : HasTerminal2 A) :
    HasTerminal2 (PshvTwoCat X A) where
  term :=
    { obj := fun _ => T.term
      map := fun _ => T.toTerm T.term
      map_id := fun _ => T.toTerm_uniq _ _
      map_comp := fun _ _ => T.toTerm_uniq _ _ }
  toTerm := fun _ =>
    { app := fun _ => T.toTerm _
      nat := fun _ => T.toTerm_uniq _ _ }
  toTerm_uniq := fun f g => by
    cases f with | mk a1 _ =>
    cases g with | mk a2 _ =>
    have ha : a1 = a2 := funext (fun U => T.toTerm_uniq (a1 U) (a2 U))
    cases ha; rfl
  toTerm_cell_uniq := fun α β => by
    cases α with | mk a1 _ =>
    cases β with | mk a2 _ =>
    have ha : a1 = a2 := funext (fun U => T.toTerm_cell_uniq (a1 U) (a2 U))
    cases ha; rfl

/-! ### Part 3 Definitions: Canonical Two-Point Cover Site and Plus-Construction Exactness -/

inductive TwoPointObj : Type
  | left
  | right
  | mid

def TwoPointHom : TwoPointObj → TwoPointObj → Type
  | .left, .left => Unit
  | .right, .right => Unit
  | .mid, .mid => Unit
  | .left, .mid => Unit
  | .right, .mid => Unit
  | _, _ => Empty

def TwoPointCat : SmallCat where
  Obj := TwoPointObj
  Hom := TwoPointHom
  id := fun u => match u with | .left => () | .right => () | .mid => ()
  comp := fun {u v w} g f =>
    match u, v, w, g, f with
    | .left, .left, .left, (), () => ()
    | .right, .right, .right, (), () => ()
    | .mid, .mid, .mid, (), () => ()
    | .left, .left, .mid, (), () => ()
    | .left, .mid, .mid, (), () => ()
    | .right, .right, .mid, (), () => ()
    | .right, .mid, .mid, (), () => ()
    | .left, .right, _, _, f => Empty.elim f
    | .right, .left, _, _, f => Empty.elim f
    | .mid, .left, _, _, f => Empty.elim f
    | .mid, .right, _, _, f => Empty.elim f
    | .left, .left, .right, g, _ => Empty.elim g
    | .left, .mid, .left, g, _ => Empty.elim g
    | .left, .mid, .right, g, _ => Empty.elim g
    | .right, .right, .left, g, _ => Empty.elim g
    | .right, .mid, .left, g, _ => Empty.elim g
    | .right, .mid, .right, g, _ => Empty.elim g
    | .mid, .mid, .left, g, _ => Empty.elim g
    | .mid, .mid, .right, g, _ => Empty.elim g
  id_comp := fun {u v} f => by cases u <;> cases v <;> cases f <;> rfl
  comp_id := fun {u v} f => by cases u <;> cases v <;> cases f <;> rfl
  assoc := fun {a b c d} h g f => by
    cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> cases h <;> rfl

/-- On `TwoPointCat` (the disjoint union cover `mid = left ⊔ right`), a 2-presheaf `F` valued in
a 2-category `A` with binary products is a 2-sheaf iff `⟨F(left → mid), F(right → mid)⟩ : F(mid) → F(left) × F(right)`
is an isomorphism in `A`. -/
def IsTwoPointSheaf (A : TwoCat) (P : HasBinaryProducts2 A)
    (F : Pshv2Obj TwoPointCat A) : Prop :=
  ∃ inv : A.Hom (P.prod (F.obj .left) (F.obj .right)) (F.obj .mid),
    A.comp1 inv (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())) =
      A.id1 (F.obj .mid) ∧
    A.comp1 (P.pair1 (F.map (U := .mid) (V := .left) ()) (F.map (U := .mid) (V := .right) ())) inv =
      A.id1 (P.prod (F.obj .left) (F.obj .right))

/-- Abstract plus-construction package on a target 2-category `A` over a site `S`, capturing
the nLab conditions: descent objects `desc F c`, colimit `plus F` over covers, and exactness. -/
structure PlusSystem (S : GrothendieckSite) (A : TwoCat) (P : HasBinaryProducts2 A) where
  IsSheaf : Pshv2Obj S.base A → Prop
  desc : Pshv2Obj S.base A → ∀ U : S.base.Obj, S.Cov U → A.Obj
  descProj : ∀ (F : Pshv2Obj S.base A) (U : S.base.Obj) (c : S.Cov U),
    A.Hom (F.obj U) (desc F U c)
  sheaf_desc_iso : ∀ (G : Pshv2Obj S.base A), IsSheaf G →
    ∀ (U : S.base.Obj) (c : S.Cov U),
      ∃ inv : A.Hom (desc G U c) (G.obj U),
        A.comp1 inv (descProj G U c) = A.id1 (G.obj U) ∧
        A.comp1 (descProj G U c) inv = A.id1 (desc G U c)
  plus : TwoFunctor (PshvTwoCat S.base A) (PshvTwoCat S.base A)
  toPlus : TwoNatTrans (idTwoFunctor (PshvTwoCat S.base A)) plus
  colimInj : ∀ (F : Pshv2Obj S.base A) (U : S.base.Obj) (c : S.Cov U),
    A.Hom (desc F U c) ((plus.obj F).obj U)
  colimInj_comm : ∀ (F : Pshv2Obj S.base A) (U : S.base.Obj) (c : S.Cov U),
    A.comp1 (colimInj F U c) (descProj F U c) = (toPlus.app F).app U
  colimUniv : ∀ (F : Pshv2Obj S.base A) (U : S.base.Obj) (T : A.Obj)
    (cocone : ∀ c : S.Cov U, A.Hom (desc F U c) T),
    (∀ c₁ c₂ : S.Cov U,
      A.comp1 (cocone c₁) (descProj F U c₁) = A.comp1 (cocone c₂) (descProj F U c₂)) →
    ∃ h : A.Hom ((plus.obj F).obj U) T,
      (∀ c : S.Cov U, A.comp1 h (colimInj F U c) = cocone c) ∧
      (∀ h' : A.Hom ((plus.obj F).obj U) T,
        (∀ c : S.Cov U, A.comp1 h' (colimInj F U c) = cocone c) → h' = h)
  covNonempty : ∀ U : S.base.Obj, Nonempty (S.Cov U)
  desc_prod_iso : ∀ (F G : Pshv2Obj S.base A) (U : S.base.Obj) (c : S.Cov U),
    Iso1 A (desc ((pshvBinProd S.base A P).prod F G) U c) (P.prod (desc F U c) (desc G U c))
  exact_colim_prod : ∀ (F G : Pshv2Obj S.base A) (U : S.base.Obj),
    ∃ inv : A.Hom (P.prod ((plus.obj F).obj U) ((plus.obj G).obj U))
      ((plus.obj ((pshvBinProd S.base A P).prod F G)).obj U),
      ∀ c : S.Cov U,
        A.comp1 inv (P.pair1 (A.comp1 (colimInj F U c) (P.fst _ _))
                             (A.comp1 (colimInj G U c) (P.snd _ _))) =
          A.comp1 (colimInj ((pshvBinProd S.base A P).prod F G) U c) (desc_prod_iso F G U c).inv
  exact_colim_prod_nat : ∀ (F G : Pshv2Obj S.base A) (U : S.base.Obj) (c : S.Cov U),
    A.comp1 (P.pair1 ((plus.map1 ((pshvBinProd S.base A P).fst F G)).app U)
                     ((plus.map1 ((pshvBinProd S.base A P).snd F G)).app U))
      (colimInj ((pshvBinProd S.base A P).prod F G) U c) =
      A.comp1 (P.pair1 (A.comp1 (colimInj F U c) (P.fst _ _))
                       (A.comp1 (colimInj G U c) (P.snd _ _)))
        (desc_prod_iso F G U c).hom
  exact_colim_prod_epic : ∀ (F G : Pshv2Obj S.base A) (U : S.base.Obj) (T : A.Obj)
    (u v : A.Hom (P.prod ((plus.obj F).obj U) ((plus.obj G).obj U)) T),
    (∀ c : S.Cov U,
      A.comp1 u (P.pair1 (A.comp1 (colimInj F U c) (P.fst _ _))
                         (A.comp1 (colimInj G U c) (P.snd _ _))) =
      A.comp1 v (P.pair1 (A.comp1 (colimInj F U c) (P.fst _ _))
                         (A.comp1 (colimInj G U c) (P.snd _ _)))) →
    u = v

/-! ### Part 4 Definitions: Linearly Ordered Categories (`LinOrd2`) Obstruction -/

/-- A small category is linearly ordered if it is thin and total. -/
def IsLinOrdCat (C : SmallCat) : Prop :=
  (∀ {x y : C.Obj} (f g : C.Hom x y), f = g) ∧
  (∀ x y : C.Obj, Nonempty (C.Hom x y) ∨ Nonempty (C.Hom y x))

/-- The walking arrow category `{0 ≤ 1}` as a small linearly ordered category. -/
def arrowCat : SmallCat where
  Obj := Bool
  Hom := fun a b =>
    match a, b with
    | false, false => Unit
    | false, true => Unit
    | true, true => Unit
    | true, false => Empty
  id := fun a => match a with | false => () | true => ()
  comp := fun {a b c} g f =>
    match a, b, c, g, f with
    | false, false, false, (), () => ()
    | false, false, true, (), () => ()
    | false, true, true, (), () => ()
    | true, true, true, (), () => ()
    | true, false, _, _, f => Empty.elim f
    | false, true, false, g, _ => Empty.elim g
    | true, true, false, g, _ => Empty.elim g
  id_comp := fun {a b} f => by cases a <;> cases b <;> cases f <;> rfl
  comp_id := fun {a b} f => by cases a <;> cases b <;> cases f <;> rfl
  assoc := fun {a b c d} h g f => by
    cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> cases h <;> rfl

/-- Explicit `LinOrd2`-valued 2-presheaf on `TwoPointCat`: `{0 ≤ 1}` on `left` and `right`, `{0}` on `mid`. -/
def linOrdObstructionPshv : Pshv2Obj TwoPointCat Cat2 where
  obj := fun u =>
    match u with
    | .left => arrowCat
    | .right => arrowCat
    | .mid => unitSmallCat
  map := fun {u v} f =>
    match u, v, f with
    | .left, .left, () => catFunctorId arrowCat
    | .right, .right, () => catFunctorId arrowCat
    | .mid, .mid, () => catFunctorId unitSmallCat
    | .mid, .left, () =>
      { obj := fun _ => false, map := fun _ => (), map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
    | .mid, .right, () =>
      { obj := fun _ => false, map := fun _ => (), map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
    | .left, .right, f => Empty.elim f
    | .right, .left, f => Empty.elim f
    | .left, .mid, f => Empty.elim f
    | .right, .mid, f => Empty.elim f
  map_id := fun u => by cases u <;> rfl
  map_comp := fun {u v w} g f => by
    cases u <;> cases v <;> cases w <;> cases f <;> cases g <;> rfl

/-! ### Main Theorem -/

/-- **Main Theorem (MathOverflow 245484: 2-Sheafification in Non-`Cat` 2-Categories)**:
1. **2-Monadic Lifting**: Any 2-sheafification reflection `R` on a 2-category `K` compatible with
   a strict 2-monad `M` lifts to a genuine 2-sheafification reflection on `AlgTwoCat M` agreeing
   with `R` on underlying carriers.
2. **Monoidal Categories (`MonCat2`)**: For every Grothendieck site `S`,
   (a) `MonCat2 → Cat2` creates 2-sheaves, and
   (b) any finite-product-preserving 2-sheafification reflection on `PshvTwoCat S.base Cat2`
       canonically lifts to a 2-sheafification reflection on `PshvTwoCat S.base MonCat2`
       computed on the underlying `Cat2`-valued 2-presheaf.
3. **General Target 2-Categories & Exactness**:
   (a) For every 2-category `A` with binary products, `TwoPointCat` admits an explicit
       binary-product-preserving 2-sheafification reflection `R_A` on `PshvTwoCat TwoPointCat A`.
   (b) For every exact descent-limit `PlusSystem` over a site `S` and target 2-category `A`,
       2-sheaves are fixed points of `plus`, and `plus` preserves binary products.
4. **Necessity of Descent Limits (`LinOrd2` Obstruction)**:
   `linOrdObstructionPshv` is everywhere linearly ordered, yet no `Cat2`-valued 2-sheaf on
   `TwoPointCat` whose values at `left` and `right` are isomorphic to `arrowCat` can be
   linearly ordered at `mid`. -/
theorem main :
    (∀ (K : TwoCat) (R : ReflectiveSubTwoCat K) (M : TwoMonad K)
        (_L : MonadReflectionLift R M),
      ∃ R_alg : ReflectiveSubTwoCat (AlgTwoCat M),
        (∀ A : AlgObj M, R_alg.IsSheaf A ↔ R.IsSheaf A.carrier) ∧
        (∀ A : AlgObj M, (R_alg.L.obj A).carrier = R.L.obj A.carrier) ∧
        (∀ A : AlgObj M, HEq (R_alg.η.app A).hom (R.η.app A.carrier))) ∧
    (∀ (S : GrothendieckSite) (F : Pshv2Obj S.base MonCat2),
      IsMonTwoSheaf S F ↔ IsCatTwoSheaf S (forgetMonPshv S.base F)) ∧
    (∀ (S : GrothendieckSite) (R : ReflectiveSubTwoCat (PshvTwoCat S.base Cat2)),
      (∀ F, R.IsSheaf F ↔ IsCatTwoSheaf S F) →
      PreservesBinProd2 (PshvTwoCat S.base Cat2) (pshvBinProd S.base Cat2 cat2BinProd) R.L →
      PreservesTerm2 (PshvTwoCat S.base Cat2) (pshvTerm S.base Cat2 cat2Terminal) R.L →
      ∃ R_mon : ReflectiveSubTwoCat (PshvTwoCat S.base MonCat2),
        (∀ F, R_mon.IsSheaf F ↔ IsMonTwoSheaf S F) ∧
        (∀ F, forgetMonPshv S.base (R_mon.L.obj F) = R.L.obj (forgetMonPshv S.base F))) ∧
    (∀ (A : TwoCat) (P : HasBinaryProducts2 A),
      ∃ R_A : ReflectiveSubTwoCat (PshvTwoCat TwoPointCat A),
        (∀ F, R_A.IsSheaf F ↔ IsTwoPointSheaf A P F) ∧
        PreservesBinProd2 (PshvTwoCat TwoPointCat A) (pshvBinProd TwoPointCat A P) R_A.L) ∧
    (∀ (S : GrothendieckSite) (A : TwoCat) (P : HasBinaryProducts2 A)
        (Pl : PlusSystem S A P),
      (∀ G : Pshv2Obj S.base A, Pl.IsSheaf G →
        Nonempty (Iso1 (PshvTwoCat S.base A) G (Pl.plus.obj G))) ∧
      PreservesBinProd2 (PshvTwoCat S.base A) (pshvBinProd S.base A P) Pl.plus) ∧
    ((∀ u : TwoPointObj, IsLinOrdCat (linOrdObstructionPshv.obj u)) ∧
      (∀ G : Pshv2Obj TwoPointCat Cat2,
        IsTwoPointSheaf Cat2 cat2BinProd G →
        Iso1 Cat2 (G.obj .left) arrowCat →
        Iso1 Cat2 (G.obj .right) arrowCat →
        ¬ IsLinOrdCat (G.obj .mid))) := by
  sorry

end OMA.S_mo_245484

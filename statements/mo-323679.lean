import Mathlib.Init

/-!
# What category of toposes is monadic over the 2-category of groupoids? (MathOverflow 323679)

We formalize a complete categorical and 2-categorical answer to MathOverflow 323679:

1. **The (2,1)-Category Obstruction for 2-Monads over `Gpd`**:
   For every strict 2-monad `T` on the 2-category `Gpd2Cat` of small groupoids,
   functors, and natural transformations (which is a (2,1)-category: every 2-cell
   is invertible), both the strict Eilenberg-Moore 2-category `EM2Cat T` and the
   pseudo-morphism 2-cells `EMPsCell` have every 2-cell invertible. Moreover,
   being a (2,1)-category is invariant under 2-equivalence. Hence any 2-category
   of toposes that is 2-monadic over `Gpd2Cat` must be a (2,1)-category.

2. **Non-2-Monadicity of the 2-Category of Toposes with Geometric Morphisms**:
   The 2-category `ToposGeom2Cat` of presheaf Grothendieck toposes, geometric
   morphisms (`f* ⊣ f_*` with `f*` preserving terminal objects, binary products,
   and equalizers), and natural transformations between inverse image functors
   is *not* a (2,1)-category: the Sierpinski topos `PSh(2)` admits two geometric
   points `p₀, p₁ : Set → PSh(2)` with a non-invertible specialization 2-cell
   `p₁* ⇒ p₀*`. Consequently, `ToposGeom2Cat` is not 2-equivalent to `EM2Cat T`
   for any 2-monad `T` on `Gpd2Cat`.

3. **Positive 2-Monadic Topos Example over `Gpd`**:
   Restricting to (2,1)-categories of toposes removes the obstruction. Explicitly,
   the non-trivial free-basepoint 2-monad `pointedGpdMonad` (`G ↦ G ⊔ 1`) on
   `Gpd2Cat` has Eilenberg-Moore 2-category `EM2Cat pointedGpdMonad` 2-equivalent
   to the (2,1)-category `PointedGpd2Cat` of pointed groupoids, and every pointed
   groupoid `(G, x₀)` realizes a pointed atomic presheaf topos `PSh(G)` equipped
   with a canonical geometric point `Set → PSh(G)`.

4. **1-Categorical Beck Conservativity Obstruction for `Core : Cat → Gpd`**:
   Even at the 1-categorical level (contrasting with Lambek's monadicity of
   elementary toposes over `Cat`), for every 1-monad `M` on a category `C`, the
   Eilenberg-Moore forgetful functor `emForget M : EMCat M → C` is conservative
   (reflects isomorphisms). Yet the groupoid-core functor `coreFunctor : Cat → Gpd`
   fails to be conservative (witnessed by `1 ⊔ 1 ↪ 2`), and cannot be monadic.
-/

namespace OMA.S_mo_323679

universe u u₁ u₂

/-! ## Section 1: 1-Categories, Functors, Monads, and Conservativity -/

/-- A 1-category with objects and morphisms in `Type u'`. -/
structure Cat.{u'} where
  Obj : Type u'
  Hom : Obj → Obj → Type u'
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between 1-categories. -/
structure Functor (C : Cat.{u₁}) (D : Cat.{u₂}) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- A natural transformation between parallel functors. -/
structure NatTrans {C : Cat.{u₁}} {D : Cat.{u₂}} (F G : Functor C D) where
  app : (X : C.Obj) → D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (G.map f) (app X) = D.comp (app Y) (F.map f)

/-- An isomorphism in a 1-category. -/
def IsIso {C : Cat.{u}} {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- A functor is conservative if it reflects isomorphisms. -/
def IsConservative {C : Cat.{u₁}} {D : Cat.{u₂}} (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso (F.map f) → IsIso f

/-- A 1-monad on a 1-category `C`. -/
structure Monad1 (C : Cat.{u}) where
  T : Functor C C
  eta : (X : C.Obj) → C.Hom X (T.obj X)
  eta_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (T.map f) (eta X) = C.comp (eta Y) f
  mu : (X : C.Obj) → C.Hom (T.obj (T.obj X)) (T.obj X)
  mu_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (T.map f) (mu X) = C.comp (mu Y) (T.map (T.map f))
  left_unit : ∀ X : C.Obj, C.comp (mu X) (eta (T.obj X)) = C.id (T.obj X)
  right_unit : ∀ X : C.Obj, C.comp (mu X) (T.map (eta X)) = C.id (T.obj X)
  assoc : ∀ X : C.Obj, C.comp (mu X) (mu (T.obj X)) = C.comp (mu X) (T.map (mu X))

/-- An Eilenberg-Moore algebra for a 1-monad `M`. -/
structure EMAlg {C : Cat.{u}} (M : Monad1 C) where
  carrier : C.Obj
  act : C.Hom (M.T.obj carrier) carrier
  unit : C.comp act (M.eta carrier) = C.id carrier
  assoc : C.comp act (M.mu carrier) = C.comp act (M.T.map act)

/-- A morphism of Eilenberg-Moore algebras for `M`. -/
structure EMHom {C : Cat.{u}} {M : Monad1 C} (A B : EMAlg M) where
  hom : C.Hom A.carrier B.carrier
  comm : C.comp hom A.act = C.comp B.act (M.T.map hom)

/-- The Eilenberg-Moore category of algebras for a 1-monad `M`. -/
def EMCat {C : Cat.{u}} (M : Monad1 C) : Cat.{u} where
  Obj := EMAlg M
  Hom := EMHom
  id := fun A => ⟨C.id A.carrier, by rw [C.id_comp, M.T.map_id, C.comp_id]⟩
  comp := fun g f => ⟨C.comp g.hom f.hom, by
    rw [C.assoc, f.comm, ← C.assoc, g.comm, C.assoc, M.T.map_comp]⟩
  id_comp := fun f => by
    cases f with
    | mk h hc =>
      have hh : C.comp (C.id _) h = h := C.id_comp h
      simp only [hh]
  comp_id := fun f => by
    cases f with
    | mk h hc =>
      have hh : C.comp h (C.id _) = h := C.comp_id h
      simp only [hh]
  assoc := fun h g f => by
    have hh : C.comp (C.comp h.hom g.hom) f.hom = C.comp h.hom (C.comp g.hom f.hom) :=
      C.assoc h.hom g.hom f.hom
    cases h; cases g; cases f
    simp only [hh]

/-- The Eilenberg-Moore forgetful functor `EMCat M → C`. -/
def emForget {C : Cat.{u}} (M : Monad1 C) : Functor (EMCat M) C where
  obj := fun A => A.carrier
  map := fun f => f.hom
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-! ## Section 2: Small Categories, Small Groupoids, and the Core Functor -/

/-- A small 1-category (objects and morphisms in `Type 0`). -/
abbrev SmallCat := Cat.{0}

/-- A small groupoid: a small category in which every morphism has a chosen inverse. -/
structure Groupoid where
  toCat : SmallCat
  inv : {X Y : toCat.Obj} → toCat.Hom X Y → toCat.Hom Y X
  inv_comp : ∀ {X Y : toCat.Obj} (f : toCat.Hom X Y), toCat.comp (inv f) f = toCat.id X
  comp_inv : ∀ {X Y : toCat.Obj} (f : toCat.Hom X Y), toCat.comp f (inv f) = toCat.id Y

/-- The 1-category `SmallCat1` of small categories and functors (universe-lifted homs). -/
def SmallCat1 : Cat.{1} where
  Obj := SmallCat
  Hom := fun C D => ULift.{1} (Functor C D)
  id := fun _ => ULift.up ⟨fun X => X, fun f => f, fun _ => rfl, fun _ _ => rfl⟩
  comp := fun G F =>
    ULift.up
      ⟨fun X => G.down.obj (F.down.obj X), fun f => G.down.map (F.down.map f),
       fun X => by rw [F.down.map_id, G.down.map_id],
       fun g f => by rw [F.down.map_comp, G.down.map_comp]⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The 1-category `Gpd1` of small groupoids and functors (universe-lifted homs). -/
def Gpd1 : Cat.{1} where
  Obj := Groupoid
  Hom := fun G H => ULift.{1} (Functor G.toCat H.toCat)
  id := fun _ => ULift.up ⟨fun X => X, fun f => f, fun _ => rfl, fun _ _ => rfl⟩
  comp := fun G F =>
    ULift.up
      ⟨fun X => G.down.obj (F.down.obj X), fun f => G.down.map (F.down.map f),
       fun X => by rw [F.down.map_id, G.down.map_id],
       fun g f => by rw [F.down.map_comp, G.down.map_comp]⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- An explicit isomorphism in a small category `C`, used as morphisms of `coreGpd C`. -/
structure CatIso (C : SmallCat) (X Y : C.Obj) where
  toHom : C.Hom X Y
  invHom : C.Hom Y X
  left_inv : C.comp invHom toHom = C.id X
  right_inv : C.comp toHom invHom = C.id Y

/-- The maximal subgroupoid (groupoid core) of a small category `C`. -/
def coreGpd (C : SmallCat) : Groupoid where
  toCat :=
    { Obj := C.Obj
      Hom := CatIso C
      id := fun X => ⟨C.id X, C.id X, C.id_comp (C.id X), C.id_comp (C.id X)⟩
      comp := fun g f =>
        ⟨C.comp g.toHom f.toHom, C.comp f.invHom g.invHom,
         by rw [C.assoc, ← C.assoc g.invHom, g.left_inv, C.id_comp, f.left_inv],
         by rw [C.assoc, ← C.assoc f.toHom, f.right_inv, C.id_comp, g.right_inv]⟩
      id_comp := fun f => by
        cases f with
        | mk t i hl hr =>
          have ht : C.comp (C.id _) t = t := C.id_comp t
          have hi : C.comp i (C.id _) = i := C.comp_id i
          simp only [ht, hi]
      comp_id := fun f => by
        cases f with
        | mk t i hl hr =>
          have ht : C.comp t (C.id _) = t := C.comp_id t
          have hi : C.comp (C.id _) i = i := C.id_comp i
          simp only [ht, hi]
      assoc := fun h g f => by
        have ht : C.comp (C.comp h.toHom g.toHom) f.toHom =
            C.comp h.toHom (C.comp g.toHom f.toHom) := C.assoc h.toHom g.toHom f.toHom
        have hi : C.comp f.invHom (C.comp g.invHom h.invHom) =
            C.comp (C.comp f.invHom g.invHom) h.invHom := (C.assoc f.invHom g.invHom h.invHom).symm
        cases h; cases g; cases f
        simp only [ht, hi] }
  inv := fun e => ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩
  inv_comp := fun e => by
    cases e with
    | mk t i hl hr => simp only [hl]
  comp_inv := fun e => by
    cases e with
    | mk t i hl hr => simp only [hr]

/-- The groupoid-core functor `coreFunctor : SmallCat1 → Gpd1`. -/
def coreFunctor : Functor SmallCat1 Gpd1 where
  obj := coreGpd
  map := fun {C D} F =>
    ULift.up
      { obj := F.down.obj
        map := fun e =>
          ⟨F.down.map e.toHom, F.down.map e.invHom,
           (F.down.map_comp e.invHom e.toHom).symm.trans
             ((congrArg F.down.map e.left_inv).trans (F.down.map_id _)),
           (F.down.map_comp e.toHom e.invHom).symm.trans
             ((congrArg F.down.map e.right_inv).trans (F.down.map_id _))⟩
        map_id := fun X => by
          have h := F.down.map_id X
          simp only [coreGpd, h]
        map_comp := fun g f => by
          have h1 := F.down.map_comp g.toHom f.toHom
          have h2 := F.down.map_comp f.invHom g.invHom
          simp only [coreGpd, h1, h2] }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The terminal small category `1` (one object, one identity morphism). -/
def UnitCat : SmallCat where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-! ## Section 3: Strict 2-Categories, 2-Monads, Eilenberg-Moore 2-Categories, and (2,1)-Categories -/

/-- A strict 2-category with objects, 1-cells, and 2-cells in `Type u'`. -/
structure TwoCat.{u'} where
  Obj : Type u'
  Hom : Obj → Obj → Type u'
  id1 : (X : Obj) → Hom X X
  comp1 : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id1_comp1 : ∀ {X Y : Obj} (f : Hom X Y), comp1 (id1 Y) f = f
  comp1_id1 : ∀ {X Y : Obj} (f : Hom X Y), comp1 f (id1 X) = f
  assoc1 : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  TwoCell : {X Y : Obj} → Hom X Y → Hom X Y → Type u'
  id2 : {X Y : Obj} → (f : Hom X Y) → TwoCell f f
  vcomp : {X Y : Obj} → {f g h : Hom X Y} → TwoCell g h → TwoCell f g → TwoCell f h
  id2_vcomp : ∀ {X Y : Obj} {f g : Hom X Y} (α : TwoCell f g), vcomp (id2 g) α = α
  vcomp_id2 : ∀ {X Y : Obj} {f g : Hom X Y} (α : TwoCell f g), vcomp α (id2 f) = α
  vcomp_assoc : ∀ {X Y : Obj} {f g h k : Hom X Y}
    (γ : TwoCell h k) (β : TwoCell g h) (α : TwoCell f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  whiskerL : {X Y Z : Obj} → (g : Hom Y Z) → {f₁ f₂ : Hom X Y} →
    TwoCell f₁ f₂ → TwoCell (comp1 g f₁) (comp1 g f₂)
  whiskerR : {X Y Z : Obj} → {g₁ g₂ : Hom Y Z} →
    TwoCell g₁ g₂ → (f : Hom X Y) → TwoCell (comp1 g₁ f) (comp1 g₂ f)
  whiskerL_id2 : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y),
    whiskerL g (id2 f) = id2 (comp1 g f)
  whiskerL_vcomp : ∀ {X Y Z : Obj} (g : Hom Y Z) {f₁ f₂ f₃ : Hom X Y}
    (β : TwoCell f₂ f₃) (α : TwoCell f₁ f₂),
    whiskerL g (vcomp β α) = vcomp (whiskerL g β) (whiskerL g α)
  whiskerR_id2 : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y),
    whiskerR (id2 g) f = id2 (comp1 g f)
  whiskerR_vcomp : ∀ {X Y Z : Obj} {g₁ g₂ g₃ : Hom Y Z}
    (β : TwoCell g₂ g₃) (α : TwoCell g₁ g₂) (f : Hom X Y),
    whiskerR (vcomp β α) f = vcomp (whiskerR β f) (whiskerR α f)
  whiskerL_comp1 : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) {f₁ f₂ : Hom W X}
    (α : TwoCell f₁ f₂),
    whiskerL (comp1 h g) α =
      cast (by rw [assoc1 h g f₁, assoc1 h g f₂]) (whiskerL h (whiskerL g α))
  whiskerR_comp1 : ∀ {W X Y Z : Obj} {h₁ h₂ : Hom Y Z} (β : TwoCell h₁ h₂)
    (g : Hom X Y) (f : Hom W X),
    whiskerR β (comp1 g f) =
      cast (by rw [assoc1 h₁ g f, assoc1 h₂ g f]) (whiskerR (whiskerR β g) f)
  whisker_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) {g₁ g₂ : Hom X Y}
    (α : TwoCell g₁ g₂) (f : Hom W X),
    whiskerR (whiskerL h α) f =
      cast (by rw [assoc1 h g₁ f, assoc1 h g₂ f]) (whiskerL h (whiskerR α f))
  interchange : ∀ {X Y Z : Obj} {g₁ g₂ : Hom Y Z} {f₁ f₂ : Hom X Y}
    (β : TwoCell g₁ g₂) (α : TwoCell f₁ f₂),
    vcomp (whiskerR β f₂) (whiskerL g₁ α) = vcomp (whiskerL g₂ α) (whiskerR β f₁)

/-- A 2-cell is invertible if it admits a two-sided vertical inverse. -/
def IsTwoIso {K : TwoCat.{u}} {X Y : K.Obj} {f g : K.Hom X Y}
    (α : K.TwoCell f g) : Prop :=
  ∃ β : K.TwoCell g f, K.vcomp β α = K.id2 f ∧ K.vcomp α β = K.id2 g

/-- A (2,1)-category is a 2-category in which every 2-cell is invertible. -/
def IsTwoOneCat (K : TwoCat.{u}) : Prop :=
  ∀ {X Y : K.Obj} {f g : K.Hom X Y} (α : K.TwoCell f g), IsTwoIso α

/-- A strict 2-functor between strict 2-categories. -/
structure TwoFunctor (K : TwoCat.{u₁}) (L : TwoCat.{u₂}) where
  obj : K.Obj → L.Obj
  map1 : {X Y : K.Obj} → K.Hom X Y → L.Hom (obj X) (obj Y)
  map1_id : ∀ X : K.Obj, map1 (K.id1 X) = L.id1 (obj X)
  map1_comp : ∀ {X Y Z : K.Obj} (g : K.Hom Y Z) (f : K.Hom X Y),
    map1 (K.comp1 g f) = L.comp1 (map1 g) (map1 f)
  map2 : {X Y : K.Obj} → {f g : K.Hom X Y} → K.TwoCell f g → L.TwoCell (map1 f) (map1 g)
  map2_id : ∀ {X Y : K.Obj} (f : K.Hom X Y), map2 (K.id2 f) = L.id2 (map1 f)
  map2_vcomp : ∀ {X Y : K.Obj} {f g h : K.Hom X Y}
    (β : K.TwoCell g h) (α : K.TwoCell f g),
    map2 (K.vcomp β α) = L.vcomp (map2 β) (map2 α)
  map2_whiskerL : ∀ {X Y Z : K.Obj} (g : K.Hom Y Z) {f₁ f₂ : K.Hom X Y}
    (α : K.TwoCell f₁ f₂),
    map2 (K.whiskerL g α) =
      cast (by rw [map1_comp g f₁, map1_comp g f₂]) (L.whiskerL (map1 g) (map2 α))
  map2_whiskerR : ∀ {X Y Z : K.Obj} {g₁ g₂ : K.Hom Y Z}
    (β : K.TwoCell g₁ g₂) (f : K.Hom X Y),
    map2 (K.whiskerR β f) =
      cast (by rw [map1_comp g₁ f, map1_comp g₂ f]) (L.whiskerR (map2 β) (map1 f))

/-- A strict 2-functor is locally fully faithful on 2-cells if each hom-category map is
    bijective on 2-cells. -/
def IsLocallyFF2 {K : TwoCat.{u₁}} {L : TwoCat.{u₂}} (F : TwoFunctor K L) : Prop :=
  ∀ {X Y : K.Obj} {f g : K.Hom X Y},
    (∀ (α₁ α₂ : K.TwoCell f g), F.map2 α₁ = F.map2 α₂ → α₁ = α₂) ∧
    (∀ (β : L.TwoCell (F.map1 f) (F.map1 g)), ∃ α : K.TwoCell f g, F.map2 α = β)

/-- An internal equivalence between two objects in a 2-category. -/
def ObjEquiv {K : TwoCat.{u}} (X Y : K.Obj) : Prop :=
  ∃ (f : K.Hom X Y) (g : K.Hom Y X),
    (∃ α : K.TwoCell (K.comp1 g f) (K.id1 X), IsTwoIso α) ∧
    (∃ β : K.TwoCell (K.comp1 f g) (K.id1 Y), IsTwoIso β)

/-- A strict 2-functor is locally essentially surjective on 1-cells if every 1-cell
    between image objects is 2-isomorphic to the image of a 1-cell. -/
def IsLocallyEssSurj1 {K : TwoCat.{u₁}} {L : TwoCat.{u₂}} (F : TwoFunctor K L) : Prop :=
  ∀ {X Y : K.Obj} (h : L.Hom (F.obj X) (F.obj Y)),
    ∃ (f : K.Hom X Y) (α : L.TwoCell (F.map1 f) h), IsTwoIso α

/-- A 2-equivalence between 2-categories: strict 2-functors in both directions that are
    locally fully faithful on 2-cells, locally essentially surjective on 1-cells, and
    mutually quasi-inverse on objects. -/
structure TwoEquiv (K : TwoCat.{u₁}) (L : TwoCat.{u₂}) where
  toFun : TwoFunctor K L
  invFun : TwoFunctor L K
  toFF : IsLocallyFF2 toFun
  invFF : IsLocallyFF2 invFun
  toEssSurj1 : IsLocallyEssSurj1 toFun
  invEssSurj1 : IsLocallyEssSurj1 invFun
  unitObj : ∀ X : K.Obj, ObjEquiv (invFun.obj (toFun.obj X)) X
  counitObj : ∀ Y : L.Obj, ObjEquiv (toFun.obj (invFun.obj Y)) Y

/-- A strict 2-monad on a strict 2-category `K`. -/
structure TwoMonad (K : TwoCat.{u}) where
  T : TwoFunctor K K
  eta : (X : K.Obj) → K.Hom X (T.obj X)
  eta_nat1 : ∀ {X Y : K.Obj} (f : K.Hom X Y),
    K.comp1 (T.map1 f) (eta X) = K.comp1 (eta Y) f
  eta_nat2 : ∀ {X Y : K.Obj} {f g : K.Hom X Y} (α : K.TwoCell f g),
    K.whiskerR (T.map2 α) (eta X) =
      cast (by rw [eta_nat1 f, eta_nat1 g]) (K.whiskerL (eta Y) α)
  mu : (X : K.Obj) → K.Hom (T.obj (T.obj X)) (T.obj X)
  mu_nat1 : ∀ {X Y : K.Obj} (f : K.Hom X Y),
    K.comp1 (T.map1 f) (mu X) = K.comp1 (mu Y) (T.map1 (T.map1 f))
  mu_nat2 : ∀ {X Y : K.Obj} {f g : K.Hom X Y} (α : K.TwoCell f g),
    K.whiskerR (T.map2 α) (mu X) =
      cast (by rw [mu_nat1 f, mu_nat1 g]) (K.whiskerL (mu Y) (T.map2 (T.map2 α)))
  left_unit : ∀ X : K.Obj, K.comp1 (mu X) (eta (T.obj X)) = K.id1 (T.obj X)
  right_unit : ∀ X : K.Obj, K.comp1 (mu X) (T.map1 (eta X)) = K.id1 (T.obj X)
  assoc : ∀ X : K.Obj, K.comp1 (mu X) (mu (T.obj X)) = K.comp1 (mu X) (T.map1 (mu X))

/-- A strict algebra for a 2-monad `M` on `K`. -/
structure EM2Alg {K : TwoCat.{u}} (M : TwoMonad K) where
  carrier : K.Obj
  act : K.Hom (M.T.obj carrier) carrier
  unit : K.comp1 act (M.eta carrier) = K.id1 carrier
  assoc : K.comp1 act (M.mu carrier) = K.comp1 act (M.T.map1 act)

/-- A strict 1-cell of `M`-algebras. -/
structure EM2Hom {K : TwoCat.{u}} {M : TwoMonad K} (A B : EM2Alg M) where
  hom : K.Hom A.carrier B.carrier
  comm : K.comp1 hom A.act = K.comp1 B.act (M.T.map1 hom)

/-- A 2-cell between strict `M`-algebra 1-cells. -/
structure EM2Cell {K : TwoCat.{u}} {M : TwoMonad K} {A B : EM2Alg M}
    (f g : EM2Hom A B) where
  cell : K.TwoCell f.hom g.hom
  comm2 : K.whiskerR cell A.act =
    cast (by rw [f.comm, g.comm]) (K.whiskerL B.act (M.T.map2 cell))

/-- A pseudo-morphism of strict `M`-algebras (commuting up to an invertible 2-cell). -/
structure EMPsHom {K : TwoCat.{u}} {M : TwoMonad K} (A B : EM2Alg M) where
  hom : K.Hom A.carrier B.carrier
  coh : K.TwoCell (K.comp1 B.act (M.T.map1 hom)) (K.comp1 hom A.act)
  cohInv : K.TwoCell (K.comp1 hom A.act) (K.comp1 B.act (M.T.map1 hom))
  coh_left : K.vcomp cohInv coh = K.id2 (K.comp1 B.act (M.T.map1 hom))
  coh_right : K.vcomp coh cohInv = K.id2 (K.comp1 hom A.act)

/-- A 2-cell between pseudo-morphisms of `M`-algebras. -/
structure EMPsCell {K : TwoCat.{u}} {M : TwoMonad K} {A B : EM2Alg M}
    (f g : EMPsHom A B) where
  cell : K.TwoCell f.hom g.hom
  comm2 : K.vcomp (K.whiskerR cell A.act) f.coh =
    K.vcomp g.coh (K.whiskerL B.act (M.T.map2 cell))

/-- The strict Eilenberg-Moore 2-category `EM2Cat M` of strict `M`-algebras,
    strict 1-cells, and algebra 2-cells. -/
def EM2Cat {K : TwoCat.{u}} (M : TwoMonad K) : TwoCat.{u} where
  Obj := EM2Alg M
  Hom := EM2Hom
  id1 := fun A => ⟨K.id1 A.carrier, by rw [K.id1_comp1, M.T.map1_id, K.comp1_id1]⟩
  comp1 := fun g f => ⟨K.comp1 g.hom f.hom, by
    rw [K.assoc1, f.comm, ← K.assoc1, g.comm, K.assoc1, M.T.map1_comp]⟩
  id1_comp1 := fun f => by
    cases f with
    | mk h hc =>
      have hh : K.comp1 (K.id1 _) h = h := K.id1_comp1 h
      simp only [hh]
  comp1_id1 := fun f => by
    cases f with
    | mk h hc =>
      have hh : K.comp1 h (K.id1 _) = h := K.comp1_id1 h
      simp only [hh]
  assoc1 := fun h g f => by
    have hh : K.comp1 (K.comp1 h.hom g.hom) f.hom = K.comp1 h.hom (K.comp1 g.hom f.hom) :=
      K.assoc1 h.hom g.hom f.hom
    cases h; cases g; cases f
    simp only [hh]
  TwoCell := EM2Cell
  id2 := fun {A B} f => ⟨K.id2 f.hom, by
    have h1 : K.whiskerR (K.id2 f.hom) A.act = K.id2 (K.comp1 f.hom A.act) :=
      K.whiskerR_id2 f.hom A.act
    have h2 : K.whiskerL B.act (M.T.map2 (K.id2 f.hom)) = K.id2 (K.comp1 B.act (M.T.map1 f.hom)) := by
      rw [M.T.map2_id, K.whiskerL_id2]
    rw [h1, h2]
    have haux : ∀ {p q : K.Hom (M.T.obj A.carrier) B.carrier} (hpq : p = q),
        K.id2 p = cast (by rw [hpq]) (K.id2 q) := by
      intro p q hpq; subst hpq; rfl
    exact haux f.comm⟩
  vcomp := fun {A B} {f g h} β α => ⟨K.vcomp β.cell α.cell, by
    rw [K.whiskerR_vcomp, β.comm2, α.comm2, M.T.map2_vcomp, K.whiskerL_vcomp]
    have haux : ∀ {p₁ p₂ q₁ q₂ r₁ r₂ : K.Hom (M.T.obj A.carrier) B.carrier}
        (hp : p₁ = p₂) (hq : q₁ = q₂) (hr : r₁ = r₂)
        (δ₂ : K.TwoCell q₂ r₂) (δ₁ : K.TwoCell p₂ q₂),
        K.vcomp (cast (by rw [hq, hr]) δ₂ : K.TwoCell q₁ r₁)
                (cast (by rw [hp, hq]) δ₁ : K.TwoCell p₁ q₁) =
          cast (by rw [hp, hr]) (K.vcomp δ₂ δ₁) := by
      intro p₁ p₂ q₁ q₂ r₁ r₂ hp hq hr δ₂ δ₁
      subst hp; subst hq; subst hr; rfl
    exact haux f.comm g.comm h.comm _ _⟩
  id2_vcomp := fun {_ _} {_ _} α => by
    cases α with
    | mk c hc =>
      have h := K.id2_vcomp c
      simp only [h]
  vcomp_id2 := fun {_ _} {_ _} α => by
    cases α with
    | mk c hc =>
      have h := K.vcomp_id2 c
      simp only [h]
  vcomp_assoc := fun {_ _} {_ _ _ _} γ β α => by
    have h := K.vcomp_assoc γ.cell β.cell α.cell
    cases γ; cases β; cases α
    simp only [h]
  whiskerL := fun {A B C} g {f₁ f₂} α => ⟨K.whiskerL g.hom α.cell, by
    have h1 : HEq (K.whiskerR (K.whiskerL g.hom α.cell) A.act)
        (K.whiskerL g.hom (K.whiskerR α.cell A.act)) := by
      rw [K.whisker_assoc]
      exact cast_heq _ _
    have h2 : HEq (K.whiskerR α.cell A.act) (K.whiskerL B.act (M.T.map2 α.cell)) := by
      rw [α.comm2]
      exact cast_heq _ _
    have hcastL : ∀ {X Y Z : K.Obj} (u : K.Hom Y Z) {p₁ p₂ q₁ q₂ : K.Hom X Y}
        (hp : p₁ = p₂) (hq : q₁ = q₂) (δ₁ : K.TwoCell p₁ q₁) (δ₂ : K.TwoCell p₂ q₂),
        HEq δ₁ δ₂ → HEq (K.whiskerL u δ₁) (K.whiskerL u δ₂) := by
      intro X Y Z u p₁ p₂ q₁ q₂ hp hq δ₁ δ₂ hδ
      subst hp; subst hq; cases eq_of_heq hδ; exact HEq.rfl
    have h3 : HEq (K.whiskerL g.hom (K.whiskerR α.cell A.act))
        (K.whiskerL g.hom (K.whiskerL B.act (M.T.map2 α.cell))) :=
      hcastL g.hom f₁.comm f₂.comm _ _ h2
    have h4 : HEq (K.whiskerL (K.comp1 g.hom B.act) (M.T.map2 α.cell))
        (K.whiskerL g.hom (K.whiskerL B.act (M.T.map2 α.cell))) := by
      rw [K.whiskerL_comp1]
      exact cast_heq _ _
    have h5 : HEq (K.whiskerL (K.comp1 g.hom B.act) (M.T.map2 α.cell))
        (K.whiskerL (K.comp1 C.act (M.T.map1 g.hom)) (M.T.map2 α.cell)) := by
      have haux : ∀ {u₁ u₂ : K.Hom (M.T.obj B.carrier) C.carrier} (hu : u₁ = u₂),
          HEq (K.whiskerL u₁ (M.T.map2 α.cell)) (K.whiskerL u₂ (M.T.map2 α.cell)) := by
        intro u₁ u₂ hu; subst hu; exact HEq.rfl
      exact haux g.comm
    have h6 : HEq (K.whiskerL (K.comp1 C.act (M.T.map1 g.hom)) (M.T.map2 α.cell))
        (K.whiskerL C.act (K.whiskerL (M.T.map1 g.hom) (M.T.map2 α.cell))) := by
      rw [K.whiskerL_comp1]
      exact cast_heq _ _
    have h7 : HEq (M.T.map2 (K.whiskerL g.hom α.cell))
        (K.whiskerL (M.T.map1 g.hom) (M.T.map2 α.cell)) := by
      rw [M.T.map2_whiskerL]
      exact cast_heq _ _
    have h8 : HEq (K.whiskerL C.act (M.T.map2 (K.whiskerL g.hom α.cell)))
        (K.whiskerL C.act (K.whiskerL (M.T.map1 g.hom) (M.T.map2 α.cell))) :=
      hcastL C.act (M.T.map1_comp g.hom f₁.hom) (M.T.map1_comp g.hom f₂.hom) _ _ h7
    have h9 : HEq (K.whiskerR (K.whiskerL g.hom α.cell) A.act)
        (K.whiskerL C.act (M.T.map2 (K.whiskerL g.hom α.cell))) :=
      h1.trans (h3.trans (h4.symm.trans (h5.trans (h6.trans h8.symm))))
    exact eq_of_heq (h9.trans (cast_heq _ _).symm)⟩
  whiskerR := fun {A B C} {g₁ g₂} β f => ⟨K.whiskerR β.cell f.hom, by
    have h1 : HEq (K.whiskerR β.cell (K.comp1 f.hom A.act))
        (K.whiskerR (K.whiskerR β.cell f.hom) A.act) := by
      rw [K.whiskerR_comp1]
      exact cast_heq _ _
    have h2 : HEq (K.whiskerR β.cell (K.comp1 f.hom A.act))
        (K.whiskerR β.cell (K.comp1 B.act (M.T.map1 f.hom))) := by
      have haux : ∀ {u₁ u₂ : K.Hom (M.T.obj A.carrier) B.carrier} (hu : u₁ = u₂),
          HEq (K.whiskerR β.cell u₁) (K.whiskerR β.cell u₂) := by
        intro u₁ u₂ hu; subst hu; exact HEq.rfl
      exact haux f.comm
    have h3 : HEq (K.whiskerR β.cell (K.comp1 B.act (M.T.map1 f.hom)))
        (K.whiskerR (K.whiskerR β.cell B.act) (M.T.map1 f.hom)) := by
      rw [K.whiskerR_comp1]
      exact cast_heq _ _
    have h4 : HEq (K.whiskerR β.cell B.act) (K.whiskerL C.act (M.T.map2 β.cell)) := by
      rw [β.comm2]
      exact cast_heq _ _
    have hcastR : ∀ {X Y Z : K.Obj} {p₁ p₂ q₁ q₂ : K.Hom Y Z}
        (hp : p₁ = p₂) (hq : q₁ = q₂) (δ₁ : K.TwoCell p₁ q₁) (δ₂ : K.TwoCell p₂ q₂)
        (u : K.Hom X Y),
        HEq δ₁ δ₂ → HEq (K.whiskerR δ₁ u) (K.whiskerR δ₂ u) := by
      intro X Y Z p₁ p₂ q₁ q₂ hp hq δ₁ δ₂ u hδ
      subst hp; subst hq; cases eq_of_heq hδ; exact HEq.rfl
    have h5 : HEq (K.whiskerR (K.whiskerR β.cell B.act) (M.T.map1 f.hom))
        (K.whiskerR (K.whiskerL C.act (M.T.map2 β.cell)) (M.T.map1 f.hom)) :=
      hcastR g₁.comm g₂.comm _ _ (M.T.map1 f.hom) h4
    have h6 : HEq (K.whiskerR (K.whiskerL C.act (M.T.map2 β.cell)) (M.T.map1 f.hom))
        (K.whiskerL C.act (K.whiskerR (M.T.map2 β.cell) (M.T.map1 f.hom))) := by
      rw [K.whisker_assoc]
      exact cast_heq _ _
    have h7 : HEq (M.T.map2 (K.whiskerR β.cell f.hom))
        (K.whiskerR (M.T.map2 β.cell) (M.T.map1 f.hom)) := by
      rw [M.T.map2_whiskerR]
      exact cast_heq _ _
    have hcastL : ∀ {X Y Z : K.Obj} (u : K.Hom Y Z) {p₁ p₂ q₁ q₂ : K.Hom X Y}
        (hp : p₁ = p₂) (hq : q₁ = q₂) (δ₁ : K.TwoCell p₁ q₁) (δ₂ : K.TwoCell p₂ q₂),
        HEq δ₁ δ₂ → HEq (K.whiskerL u δ₁) (K.whiskerL u δ₂) := by
      intro X Y Z u p₁ p₂ q₁ q₂ hp hq δ₁ δ₂ hδ
      subst hp; subst hq; cases eq_of_heq hδ; exact HEq.rfl
    have h8 : HEq (K.whiskerL C.act (M.T.map2 (K.whiskerR β.cell f.hom)))
        (K.whiskerL C.act (K.whiskerR (M.T.map2 β.cell) (M.T.map1 f.hom))) :=
      hcastL C.act (M.T.map1_comp g₁.hom f.hom) (M.T.map1_comp g₂.hom f.hom) _ _ h7
    have h9 : HEq (K.whiskerR (K.whiskerR β.cell f.hom) A.act)
        (K.whiskerL C.act (M.T.map2 (K.whiskerR β.cell f.hom))) :=
      h1.symm.trans (h2.trans (h3.trans (h5.trans (h6.trans h8.symm))))
    exact eq_of_heq (h9.trans (cast_heq _ _).symm)⟩
  whiskerL_id2 := fun {_ _ _} g f => by
    have h := K.whiskerL_id2 g.hom f.hom
    simp only [h]
  whiskerL_vcomp := fun {_ _ _} g {_ _ _} β α => by
    have h := K.whiskerL_vcomp g.hom β.cell α.cell
    simp only [h]
  whiskerR_id2 := fun {_ _ _} g f => by
    have h := K.whiskerR_id2 g.hom f.hom
    simp only [h]
  whiskerR_vcomp := fun {_ _ _} {_ _ _} β α f => by
    have h := K.whiskerR_vcomp β.cell α.cell f.hom
    simp only [h]
  whiskerL_comp1 := fun {A B C D} h g {f₁ f₂} α => by
    have hcast : ∀ {p₁ p₂ q₁ q₂ : EM2Hom A D} (hp : p₁ = p₂) (hq : q₁ = q₂)
        (δ₁ : EM2Cell p₁ q₁) (δ₂ : EM2Cell p₂ q₂),
        HEq δ₁.cell δ₂.cell → δ₁ = cast (by rw [hp, hq]) δ₂ := by
      intro p₁ p₂ q₁ q₂ hp hq δ₁ δ₂ hδ
      subst hp; subst hq
      cases δ₁; cases δ₂
      cases eq_of_heq hδ; rfl
    refine hcast (by have := K.assoc1 h.hom g.hom f₁.hom; cases h; cases g; cases f₁; simp only [this])
      (by have := K.assoc1 h.hom g.hom f₂.hom; cases h; cases g; cases f₂; simp only [this]) _ _ ?_
    dsimp
    rw [K.whiskerL_comp1]
    exact cast_heq _ _
  whiskerR_comp1 := fun {A B C D} {h₁ h₂} β g f => by
    have hcast : ∀ {p₁ p₂ q₁ q₂ : EM2Hom A D} (hp : p₁ = p₂) (hq : q₁ = q₂)
        (δ₁ : EM2Cell p₁ q₁) (δ₂ : EM2Cell p₂ q₂),
        HEq δ₁.cell δ₂.cell → δ₁ = cast (by rw [hp, hq]) δ₂ := by
      intro p₁ p₂ q₁ q₂ hp hq δ₁ δ₂ hδ
      subst hp; subst hq
      cases δ₁; cases δ₂
      cases eq_of_heq hδ; rfl
    refine hcast (by have := (K.assoc1 h₁.hom g.hom f.hom).symm; cases h₁; cases g; cases f; simp only [this])
      (by have := (K.assoc1 h₂.hom g.hom f.hom).symm; cases h₂; cases g; cases f; simp only [this]) _ _ ?_
    dsimp
    rw [K.whiskerR_comp1]
    exact cast_heq _ _
  whisker_assoc := fun {A B C D} h {g₁ g₂} α f => by
    have hcast : ∀ {p₁ p₂ q₁ q₂ : EM2Hom A D} (hp : p₁ = p₂) (hq : q₁ = q₂)
        (δ₁ : EM2Cell p₁ q₁) (δ₂ : EM2Cell p₂ q₂),
        HEq δ₁.cell δ₂.cell → δ₁ = cast (by rw [hp, hq]) δ₂ := by
      intro p₁ p₂ q₁ q₂ hp hq δ₁ δ₂ hδ
      subst hp; subst hq
      cases δ₁; cases δ₂
      cases eq_of_heq hδ; rfl
    refine hcast (by have := K.assoc1 h.hom g₁.hom f.hom; cases h; cases g₁; cases f; simp only [this])
      (by have := K.assoc1 h.hom g₂.hom f.hom; cases h; cases g₂; cases f; simp only [this]) _ _ ?_
    dsimp
    rw [K.whisker_assoc]
    exact cast_heq _ _
  interchange := fun {_ _ _} {_ _} {_ _} β α => by
    have h := K.interchange β.cell α.cell
    simp only [h]

/-! ## Section 4: The 2-Category `Gpd2Cat` of Small Groupoids -/

/-- The strict 2-category `Gpd2Cat` of small groupoids, functors, and natural transformations. -/
def Gpd2Cat : TwoCat.{1} where
  Obj := Groupoid
  Hom := fun G H => ULift.{1} (Functor G.toCat H.toCat)
  id1 := fun _ => ULift.up ⟨fun X => X, fun f => f, fun _ => rfl, fun _ _ => rfl⟩
  comp1 := fun G F =>
    ULift.up
      ⟨fun X => G.down.obj (F.down.obj X), fun f => G.down.map (F.down.map f),
       fun X => by rw [F.down.map_id, G.down.map_id],
       fun g f => by rw [F.down.map_comp, G.down.map_comp]⟩
  id1_comp1 := fun _ => rfl
  comp1_id1 := fun _ => rfl
  assoc1 := fun _ _ _ => rfl
  TwoCell := fun F G => ULift.{1} (NatTrans F.down G.down)
  id2 := fun {_ B} F =>
    ULift.up ⟨fun X => B.toCat.id (F.down.obj X),
      fun f => by rw [B.toCat.id_comp, B.toCat.comp_id]⟩
  vcomp := fun {_ B} {_ _ _} β α =>
    ULift.up
      ⟨fun X => B.toCat.comp (β.down.app X) (α.down.app X),
       fun f => by
         rw [← B.toCat.assoc, β.down.naturality, B.toCat.assoc, α.down.naturality, ← B.toCat.assoc]⟩
  id2_vcomp := fun {_ B} {_ _} α => by
    cases α with
    | up a =>
      cases a with
      | mk app nat =>
        have h : (fun X => B.toCat.comp (B.toCat.id _) (app X)) = app :=
          funext (fun X => B.toCat.id_comp (app X))
        simp only [h]
  vcomp_id2 := fun {_ B} {_ _} α => by
    cases α with
    | up a =>
      cases a with
      | mk app nat =>
        have h : (fun X => B.toCat.comp (app X) (B.toCat.id _)) = app :=
          funext (fun X => B.toCat.comp_id (app X))
        simp only [h]
  vcomp_assoc := fun {_ B} {_ _ _ _} γ β α => by
    have h : (fun X => B.toCat.comp (B.toCat.comp (γ.down.app X) (β.down.app X)) (α.down.app X)) =
        (fun X => B.toCat.comp (γ.down.app X) (B.toCat.comp (β.down.app X) (α.down.app X))) :=
      funext (fun X => B.toCat.assoc (γ.down.app X) (β.down.app X) (α.down.app X))
    cases γ; cases β; cases α
    simp only [h]
  whiskerL := fun {_ _ _} G {_ _} α =>
    ULift.up
      ⟨fun X => G.down.map (α.down.app X),
       fun f => by rw [← G.down.map_comp, α.down.naturality, G.down.map_comp]⟩
  whiskerR := fun {_ _ _} {_ _} β F =>
    ULift.up
      ⟨fun X => β.down.app (F.down.obj X),
       fun f => β.down.naturality (F.down.map f)⟩
  whiskerL_id2 := fun {_ B C} G F => by
    have h : (fun X => G.down.map (B.toCat.id (F.down.obj X))) =
        (fun X => C.toCat.id (G.down.obj (F.down.obj X))) :=
      funext (fun X => G.down.map_id (F.down.obj X))
    simp only [h]
  whiskerL_vcomp := fun {_ B C} G {_ _ _} β α => by
    have h : (fun X => G.down.map (B.toCat.comp (β.down.app X) (α.down.app X))) =
        (fun X => C.toCat.comp (G.down.map (β.down.app X)) (G.down.map (α.down.app X))) :=
      funext (fun X => G.down.map_comp (β.down.app X) (α.down.app X))
    simp only [h]
  whiskerR_id2 := fun {_ _ _} _ _ => rfl
  whiskerR_vcomp := fun {_ _ _} {_ _ _} _ _ _ => rfl
  whiskerL_comp1 := fun {_ _ _ _} _ _ {_ _} _ => rfl
  whiskerR_comp1 := fun {_ _ _ _} {_ _} _ _ _ => rfl
  whisker_assoc := fun {_ _ _ _} _ {_ _} _ _ => rfl
  interchange := fun {_ _ C} {g₁ g₂} {f₁ f₂} β α => by
    have hnat : (fun X => C.toCat.comp (β.down.app (f₂.down.obj X)) (g₁.down.map (α.down.app X))) =
        (fun X => C.toCat.comp (g₂.down.map (α.down.app X)) (β.down.app (f₁.down.obj X))) :=
      funext (fun X => (β.down.naturality (α.down.app X)).symm)
    simp only [hnat]

/-! ## Section 5: Presheaf Grothendieck Toposes and `ToposGeom2Cat` -/

/-- A presheaf `C^op → Set` on a small category `C`. -/
structure Presheaf (C : SmallCat) where
  obj : C.Obj → Type 0
  map : {X Y : C.Obj} → C.Hom X Y → obj Y → obj X
  map_id : ∀ (X : C.Obj) (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (z : obj Z),
    map (C.comp g f) z = map f (map g z)

/-- A natural transformation of presheaves on `C`. -/
structure PShHom {C : SmallCat} (F G : Presheaf C) where
  app : (X : C.Obj) → F.obj X → G.obj X
  nat : ∀ {X Y : C.Obj} (f : C.Hom X Y) (y : F.obj Y),
    app X (F.map f y) = G.map f (app Y y)

/-- Identity presheaf morphism. -/
def pshId {C : SmallCat} (F : Presheaf C) : PShHom F F where
  app := fun _ x => x
  nat := fun _ _ => rfl

/-- Composition of presheaf morphisms. -/
def pshComp {C : SmallCat} {F G H : Presheaf C} (β : PShHom G H) (α : PShHom F G) :
    PShHom F H where
  app := fun X x => β.app X (α.app X x)
  nat := fun f y => by rw [α.nat, β.nat]

/-- The terminal presheaf on `C`. -/
def pshTerm (C : SmallCat) : Presheaf C where
  obj := fun _ => PUnit
  map := fun _ _ => PUnit.unit
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Binary product of presheaves on `C`. -/
def pshProd {C : SmallCat} (F G : Presheaf C) : Presheaf C where
  obj := fun X => Prod (F.obj X) (G.obj X)
  map := fun f p => (F.map f p.1, G.map f p.2)
  map_id := fun X p => by cases p; rw [F.map_id, G.map_id]
  map_comp := fun g f p => by cases p; rw [F.map_comp, G.map_comp]

/-- Equalizer of two parallel presheaf morphisms on `C`. -/
def pshEq {C : SmallCat} {F G : Presheaf C} (α β : PShHom F G) : Presheaf C where
  obj := fun X => { x : F.obj X // α.app X x = β.app X x }
  map := fun f x => ⟨F.map f x.1, by rw [α.nat, β.nat, x.2]⟩
  map_id := fun X x => Subtype.ext (F.map_id X x.1)
  map_comp := fun g f x => Subtype.ext (F.map_comp g f x.1)

/-- A functor between presheaf toposes `PSh(D) → PSh(C)`. -/
structure PShFunctor (D C : SmallCat) where
  obj : Presheaf D → Presheaf C
  map : {F G : Presheaf D} → PShHom F G → PShHom (obj F) (obj G)
  map_id : ∀ F : Presheaf D, map (pshId F) = pshId (obj F)
  map_comp : ∀ {F G H : Presheaf D} (β : PShHom G H) (α : PShHom F G),
    map (pshComp β α) = pshComp (map β) (map α)

/-- A presheaf isomorphism. -/
structure PShIso {C : SmallCat} (F G : Presheaf C) where
  toHom : PShHom F G
  invHom : PShHom G F
  left_inv : pshComp invHom toHom = pshId F
  right_inv : pshComp toHom invHom = pshId G

/-- Composition of presheaf isomorphisms. -/
def pshIsoTrans {C : SmallCat} {F G H : Presheaf C} (e₁ : PShIso F G) (e₂ : PShIso G H) :
    PShIso F H where
  toHom := pshComp e₂.toHom e₁.toHom
  invHom := pshComp e₁.invHom e₂.invHom
  left_inv := by
    have happ : (fun X x => e₁.invHom.app X (e₂.invHom.app X (e₂.toHom.app X (e₁.toHom.app X x)))) =
        (fun _ x => x) := funext fun X => funext fun x => by
      have h2 : e₂.invHom.app X (e₂.toHom.app X (e₁.toHom.app X x)) = e₁.toHom.app X x :=
        congrFun (congrArg (fun φ => φ.app X) e₂.left_inv) (e₁.toHom.app X x)
      have h1 : e₁.invHom.app X (e₁.toHom.app X x) = x :=
        congrFun (congrArg (fun φ => φ.app X) e₁.left_inv) x
      exact (congrArg (e₁.invHom.app X) h2).trans h1
    cases e₁; cases e₂
    dsimp [pshComp, pshId] at happ ⊢
    simp only [happ]
  right_inv := by
    have happ : (fun X x => e₂.toHom.app X (e₁.toHom.app X (e₁.invHom.app X (e₂.invHom.app X x)))) =
        (fun _ x => x) := funext fun X => funext fun x => by
      have h1 : e₁.toHom.app X (e₁.invHom.app X (e₂.invHom.app X x)) = e₂.invHom.app X x :=
        congrFun (congrArg (fun φ => φ.app X) e₁.right_inv) (e₂.invHom.app X x)
      have h2 : e₂.toHom.app X (e₂.invHom.app X x) = x :=
        congrFun (congrArg (fun φ => φ.app X) e₂.right_inv) x
      exact (congrArg (e₂.toHom.app X) h1).trans h2
    cases e₁; cases e₂
    dsimp [pshComp, pshId] at happ ⊢
    simp only [happ]

/-- Image of a presheaf isomorphism under a `PShFunctor`. -/
def pshFunctorMapIso {D C : SmallCat} (F : PShFunctor D C) {X Y : Presheaf D}
    (e : PShIso X Y) : PShIso (F.obj X) (F.obj Y) where
  toHom := F.map e.toHom
  invHom := F.map e.invHom
  left_inv := by rw [← F.map_comp, e.left_inv, F.map_id]
  right_inv := by rw [← F.map_comp, e.right_inv, F.map_id]

/-- A geometric morphism `PSh(C) → PSh(D)`: an adjoint pair `invImg ⊣ dirImg`
    where the inverse image functor `invImg : PSh(D) → PSh(C)` preserves finite limits
    (terminal objects, binary products, and equalizers). -/
structure GeomMorphP (C D : SmallCat) where
  invImg : PShFunctor D C
  dirImg : PShFunctor C D
  homEquivTo : {X : Presheaf D} → {Y : Presheaf C} → PShHom (invImg.obj X) Y → PShHom X (dirImg.obj Y)
  homEquivInv : {X : Presheaf D} → {Y : Presheaf C} → PShHom X (dirImg.obj Y) → PShHom (invImg.obj X) Y
  homEquiv_left : ∀ {X : Presheaf D} {Y : Presheaf C} (f : PShHom (invImg.obj X) Y),
    homEquivInv (homEquivTo f) = f
  homEquiv_right : ∀ {X : Presheaf D} {Y : Presheaf C} (g : PShHom X (dirImg.obj Y)),
    homEquivTo (homEquivInv g) = g
  homEquiv_nat : ∀ {X₁ X₂ : Presheaf D} {Y₁ Y₂ : Presheaf C}
    (u : PShHom X₁ X₂) (f : PShHom (invImg.obj X₂) Y₁) (v : PShHom Y₁ Y₂),
    homEquivTo (pshComp v (pshComp f (invImg.map u))) =
      pshComp (dirImg.map v) (pshComp (homEquivTo f) u)
  presTerm : Nonempty (PShIso (invImg.obj (pshTerm D)) (pshTerm C))
  presProd : ∀ (F G : Presheaf D),
    Nonempty (PShIso (invImg.obj (pshProd F G)) (pshProd (invImg.obj F) (invImg.obj G)))
  presEq : ∀ {F G : Presheaf D} (α β : PShHom F G),
    Nonempty (PShIso (invImg.obj (pshEq α β)) (pshEq (invImg.map α) (invImg.map β)))

/-- A 2-cell between geometric morphisms `f, g : GeomMorphP C D` is a natural
    transformation `f* ⇒ g*`. -/
structure GeomNatTransP {C D : SmallCat} (f g : GeomMorphP C D) where
  app : (X : Presheaf D) → PShHom (f.invImg.obj X) (g.invImg.obj X)
  nat : ∀ {X Y : Presheaf D} (u : PShHom X Y),
    pshComp (g.invImg.map u) (app X) = pshComp (app Y) (f.invImg.map u)

/-- Composition of geometric morphisms `g ∘ f : PSh(C) → PSh(E)`. -/
def geomCompP {C D E : SmallCat} (g : GeomMorphP D E) (f : GeomMorphP C D) : GeomMorphP C E where
  invImg :=
    { obj := fun X => f.invImg.obj (g.invImg.obj X)
      map := fun u => f.invImg.map (g.invImg.map u)
      map_id := fun X => by rw [g.invImg.map_id, f.invImg.map_id]
      map_comp := fun β α => by rw [g.invImg.map_comp, f.invImg.map_comp] }
  dirImg :=
    { obj := fun Y => g.dirImg.obj (f.dirImg.obj Y)
      map := fun v => g.dirImg.map (f.dirImg.map v)
      map_id := fun Y => by rw [f.dirImg.map_id, g.dirImg.map_id]
      map_comp := fun β α => by rw [f.dirImg.map_comp, g.dirImg.map_comp] }
  homEquivTo := fun h => g.homEquivTo (f.homEquivTo h)
  homEquivInv := fun h => f.homEquivInv (g.homEquivInv h)
  homEquiv_left := fun h => by rw [g.homEquiv_left, f.homEquiv_left]
  homEquiv_right := fun h => by rw [f.homEquiv_right, g.homEquiv_right]
  homEquiv_nat := fun u h v => by
    rw [f.homEquiv_nat (g.invImg.map u) h v, g.homEquiv_nat u (f.homEquivTo h) (f.dirImg.map v)]
  presTerm :=
    match g.presTerm, f.presTerm with
    | ⟨e₁⟩, ⟨e₂⟩ => ⟨pshIsoTrans (pshFunctorMapIso f.invImg e₁) e₂⟩
  presProd := fun X Y =>
    match g.presProd X Y, f.presProd (g.invImg.obj X) (g.invImg.obj Y) with
    | ⟨e₁⟩, ⟨e₂⟩ => ⟨pshIsoTrans (pshFunctorMapIso f.invImg e₁) e₂⟩
  presEq := fun α β =>
    match g.presEq α β, f.presEq (g.invImg.map α) (g.invImg.map β) with
    | ⟨e₁⟩, ⟨e₂⟩ => ⟨pshIsoTrans (pshFunctorMapIso f.invImg e₁) e₂⟩

/-- Vertical composition of 2-cells between geometric morphisms. -/
def geomVcompP {C D : SmallCat} {f g h : GeomMorphP C D}
    (β : GeomNatTransP g h) (α : GeomNatTransP f g) : GeomNatTransP f h where
  app := fun X => pshComp (β.app X) (α.app X)
  nat := fun {X Y} u => by
    have h1 : (fun Z z =>
        (h.invImg.map u).app Z ((β.app X).app Z ((α.app X).app Z z))) =
        (fun Z z =>
        (β.app Y).app Z ((α.app Y).app Z ((f.invImg.map u).app Z z))) :=
      funext fun Z => funext fun z => by
        have ha := congrFun (congrArg (fun φ => φ.app Z) (α.nat u)) z
        have hb := congrFun (congrArg (fun φ => φ.app Z) (β.nat u)) ((α.app X).app Z z)
        exact hb.trans (congrArg ((β.app Y).app Z) ha)
    dsimp [pshComp]
    simp only [h1]

/-- The strict 2-category `ToposGeom2Cat` of presheaf Grothendieck toposes,
    geometric morphisms (`f* ⊣ f_*` with `f*` left exact), and natural transformations
    between inverse image functors. -/
def ToposGeom2Cat : TwoCat.{1} where
  Obj := SmallCat
  Hom := GeomMorphP
  id1 := fun C =>
    { invImg := ⟨fun F => F, fun u => u, fun _ => rfl, fun _ _ => rfl⟩
      dirImg := ⟨fun F => F, fun u => u, fun _ => rfl, fun _ _ => rfl⟩
      homEquivTo := fun f => f
      homEquivInv := fun g => g
      homEquiv_left := fun _ => rfl
      homEquiv_right := fun _ => rfl
      homEquiv_nat := fun _ _ _ => rfl
      presTerm := ⟨⟨pshId _, pshId _, rfl, rfl⟩⟩
      presProd := fun _ _ => ⟨⟨pshId _, pshId _, rfl, rfl⟩⟩
      presEq := fun _ _ => ⟨⟨pshId _, pshId _, rfl, rfl⟩⟩ }
  comp1 := geomCompP
  id1_comp1 := fun _ => rfl
  comp1_id1 := fun _ => rfl
  assoc1 := fun _ _ _ => rfl
  TwoCell := GeomNatTransP
  id2 := fun {_ _} f => ⟨fun X => pshId (f.invImg.obj X), fun _ => rfl⟩
  vcomp := geomVcompP
  id2_vcomp := fun {_ _} {_ _} _ => rfl
  vcomp_id2 := fun {_ _} {_ _} _ => rfl
  vcomp_assoc := fun {_ _} {_ _ _ _} _ _ _ => rfl
  whiskerL := fun {_ _ _} g {_ _} α =>
    ⟨fun X => α.app (g.invImg.obj X),
     fun u => α.nat (g.invImg.map u)⟩
  whiskerR := fun {_ _ _} {_ _} β f =>
    ⟨fun X => f.invImg.map (β.app X),
     fun u => (f.invImg.map_comp _ _).symm.trans
       ((congrArg f.invImg.map (β.nat u)).trans (f.invImg.map_comp _ _))⟩
  whiskerL_id2 := fun {_ _ _} _ _ => rfl
  whiskerL_vcomp := fun {_ _ _} _ {_ _ _} _ _ => rfl
  whiskerR_id2 := fun {A _ C} g f => by
    have hmk : ∀ {p q : GeomMorphP A C} {δ₁ δ₂ : GeomNatTransP p q},
        δ₁.app = δ₂.app → δ₁ = δ₂ := by
      intro p q δ₁ δ₂ h; cases δ₁; cases δ₂; cases h; rfl
    exact hmk (funext fun X => f.invImg.map_id (g.invImg.obj X))
  whiskerR_vcomp := fun {A _ C} {_ _ _} β α f => by
    have hmk : ∀ {p q : GeomMorphP A C} {δ₁ δ₂ : GeomNatTransP p q},
        δ₁.app = δ₂.app → δ₁ = δ₂ := by
      intro p q δ₁ δ₂ h; cases δ₁; cases δ₂; cases h; rfl
    exact hmk (funext fun X => f.invImg.map_comp (β.app X) (α.app X))
  whiskerL_comp1 := fun {_ _ _ _} _ _ {_ _} _ => rfl
  whiskerR_comp1 := fun {_ _ _ _} {_ _} _ _ _ => rfl
  whisker_assoc := fun {_ _ _ _} _ {_ _} _ _ => rfl
  interchange := fun {A _ C} {g₁ g₂} {f₁ f₂} β α => by
    have hmk : ∀ {p q : GeomMorphP A C}
        {δ₁ δ₂ : GeomNatTransP p q},
        δ₁.app = δ₂.app → δ₁ = δ₂ := by
      intro p q δ₁ δ₂ h; cases δ₁; cases δ₂; cases h; rfl
    exact hmk (funext fun X => α.nat (β.app X))

/-! ## Section 6: The Free-Basepoint 2-Monad `pointedGpdMonad` and `PointedGpd2Cat` -/

/-- Morphisms in `G ⊔ 1` (`Option G.toCat.Obj`). -/
def OptionGpdHom (G : Groupoid) : Option G.toCat.Obj → Option G.toCat.Obj → Type 0
  | none, none => PUnit
  | some X, some Y => G.toCat.Hom X Y
  | none, some _ => Empty
  | some _, none => Empty

/-- Composition in `G ⊔ 1`. -/
def optionGpdComp (G : Groupoid) :
    {X Y Z : Option G.toCat.Obj} → OptionGpdHom G Y Z → OptionGpdHom G X Y → OptionGpdHom G X Z
  | none, none, none, _, _ => PUnit.unit
  | some _, some _, some _, g, f => G.toCat.comp g f
  | none, none, some _, g, _ => Empty.elim g
  | none, some _, _, _, f => Empty.elim f
  | some _, none, _, _, f => Empty.elim f
  | some _, some _, none, g, _ => Empty.elim g

/-- Inverses in `G ⊔ 1`. -/
def optionGpdInv (G : Groupoid) :
    {X Y : Option G.toCat.Obj} → OptionGpdHom G X Y → OptionGpdHom G Y X
  | none, none, _ => PUnit.unit
  | some _, some _, f => G.inv f
  | none, some _, f => Empty.elim f
  | some _, none, f => Empty.elim f

/-- The groupoid `G ⊔ 1` freely adjoining a disjoint basepoint `none` to `G`. -/
def optionGpd (G : Groupoid) : Groupoid where
  toCat :=
    { Obj := Option G.toCat.Obj
      Hom := OptionGpdHom G
      id := fun X => match X with | none => PUnit.unit | some X => G.toCat.id X
      comp := optionGpdComp G
      id_comp := fun {X Y} f => by
        cases X <;> cases Y
        · cases f; rfl
        · exact Empty.elim f
        · exact Empty.elim f
        · exact G.toCat.id_comp f
      comp_id := fun {X Y} f => by
        cases X <;> cases Y
        · cases f; rfl
        · exact Empty.elim f
        · exact Empty.elim f
        · exact G.toCat.comp_id f
      assoc := fun {W X Y Z} h g f => by
        cases W <;> cases X <;> cases Y <;> cases Z
        · rfl
        · exact Empty.elim h
        · exact Empty.elim g
        · exact Empty.elim g
        · exact Empty.elim f
        · exact Empty.elim f
        · exact Empty.elim f
        · exact Empty.elim f
        · exact Empty.elim f
        · exact Empty.elim f
        · exact Empty.elim f
        · exact Empty.elim f
        · exact Empty.elim g
        · exact Empty.elim g
        · exact Empty.elim h
        · exact G.toCat.assoc h g f }
  inv := optionGpdInv G
  inv_comp := fun {X Y} f => by
    cases X <;> cases Y
    · rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · exact G.inv_comp f
  comp_inv := fun {X Y} f => by
    cases X <;> cases Y
    · rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · exact G.comp_inv f

/-- Action of `G ↦ G ⊔ 1` on functors. -/
def optionGpdMap1 {G H : Groupoid} (F : Functor G.toCat H.toCat) :
    Functor (optionGpd G).toCat (optionGpd H).toCat where
  obj := fun X => match X with | none => none | some X => some (F.obj X)
  map := fun {X Y} f =>
    match X, Y, f with
    | none, none, _ => PUnit.unit
    | some _, some _, f => F.map f
    | none, some _, f => Empty.elim f
    | some _, none, f => Empty.elim f
  map_id := fun X => by cases X with | none => rfl | some X => exact F.map_id X
  map_comp := fun {X Y Z} g f => by
    cases X <;> cases Y <;> cases Z
    · rfl
    · exact Empty.elim g
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim g
    · exact F.map_comp g f

/-- Action of `G ↦ G ⊔ 1` on natural transformations. -/
def optionGpdMap2 {G H : Groupoid} {F₁ F₂ : Functor G.toCat H.toCat} (α : NatTrans F₁ F₂) :
    NatTrans (optionGpdMap1 F₁) (optionGpdMap1 F₂) where
  app := fun X => match X with | none => PUnit.unit | some X => α.app X
  naturality := fun {X Y} f => by
    cases X <;> cases Y
    · rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · exact α.naturality f

/-- Multiplication functor `optionGpd (optionGpd G) → optionGpd G` collapsing the two basepoints. -/
def optionGpdMu (G : Groupoid) :
    Functor (optionGpd (optionGpd G)).toCat (optionGpd G).toCat where
  obj := fun X => match X with | none => none | some x => x
  map := fun {X Y} f =>
    match X, Y, f with
    | none, none, _ => PUnit.unit
    | some _, some _, f => f
    | none, some _, f => Empty.elim f
    | some _, none, f => Empty.elim f
  map_id := fun X => by cases X with | none => rfl | some x => cases x <;> rfl
  map_comp := fun {X Y Z} g f => by
    cases X <;> cases Y <;> cases Z
    · rfl
    · exact Empty.elim g
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim g
    · rfl

/-- The free-basepoint strict 2-monad `pointedGpdMonad` (`G ↦ G ⊔ 1`) on `Gpd2Cat`. -/
def pointedGpdMonad : TwoMonad Gpd2Cat where
  T :=
    { obj := optionGpd
      map1 := fun F => ULift.up (optionGpdMap1 F.down)
      map1_id := fun G => by
        apply congrArg ULift.up
        have hfun : ∀ {F₁ F₂ : Functor (optionGpd G).toCat (optionGpd G).toCat}
            (ho : F₁.obj = F₂.obj)
            (hm : ∀ (X Y : Option G.toCat.Obj) (u : OptionGpdHom G X Y),
              HEq (F₁.map u) (F₂.map u)), F₁ = F₂ := by
          intro F₁ F₂ ho hm
          cases F₁; cases F₂; dsimp at ho hm; subst ho
          have hmeq : ∀ X Y u, _ = _ := fun X Y u => eq_of_heq (hm X Y u)
          have hmfun : _ = _ := funext fun X => funext fun Y => funext (hmeq X Y)
          subst hmfun; rfl
        refine hfun (funext fun X => by cases X <;> rfl) ?_
        intro X Y u; cases X <;> cases Y
        · cases u; exact HEq.rfl
        · exact Empty.elim u
        · exact Empty.elim u
        · exact HEq.rfl
      map1_comp := fun {A B C} g f => by
        apply congrArg ULift.up
        have hfun : ∀ {F₁ F₂ : Functor (optionGpd A).toCat (optionGpd C).toCat}
            (ho : F₁.obj = F₂.obj)
            (hm : ∀ (X Y : Option A.toCat.Obj) (u : OptionGpdHom A X Y),
              HEq (F₁.map u) (F₂.map u)), F₁ = F₂ := by
          intro F₁ F₂ ho hm
          cases F₁; cases F₂; dsimp at ho hm; subst ho
          have hmeq : ∀ X Y u, _ = _ := fun X Y u => eq_of_heq (hm X Y u)
          have hmfun : _ = _ := funext fun X => funext fun Y => funext (hmeq X Y)
          subst hmfun; rfl
        refine hfun (funext fun X => by cases X <;> rfl) ?_
        intro X Y u; cases X <;> cases Y
        · cases u; exact HEq.rfl
        · exact Empty.elim u
        · exact Empty.elim u
        · exact HEq.rfl
      map2 := fun α => ULift.up (optionGpdMap2 α.down)
      map2_id := fun {_ _} F => by
        have hex : ∀ {A B : Groupoid} {p q : Functor A.toCat B.toCat} {δ₁ δ₂ : NatTrans p q},
            δ₁.app = δ₂.app → ULift.up δ₁ = ULift.up δ₂ := by
          intro A B p q δ₁ δ₂ h; cases δ₁; cases δ₂; cases h; rfl
        exact hex (funext fun X => by cases X <;> rfl)
      map2_vcomp := fun {_ _} {_ _ _} β α => by
        have hex : ∀ {A B : Groupoid} {p q : Functor A.toCat B.toCat} {δ₁ δ₂ : NatTrans p q},
            δ₁.app = δ₂.app → ULift.up δ₁ = ULift.up δ₂ := by
          intro A B p q δ₁ δ₂ h; cases δ₁; cases δ₂; cases h; rfl
        exact hex (funext fun X => by cases X <;> rfl)
      map2_whiskerL := fun {A B C} g {f₁ f₂} α => by
        have hcomp : ∀ (u : Gpd2Cat.Hom B C) (v : Gpd2Cat.Hom A B),
            (ULift.up (optionGpdMap1 (Gpd2Cat.comp1 u v).down) : Gpd2Cat.Hom (optionGpd A) (optionGpd C)) =
              Gpd2Cat.comp1 (ULift.up (optionGpdMap1 u.down)) (ULift.up (optionGpdMap1 v.down)) := by
          intro u v; apply congrArg ULift.up
          have hfun : ∀ {F₁ F₂ : Functor (optionGpd A).toCat (optionGpd C).toCat}
              (ho : F₁.obj = F₂.obj)
              (hm : ∀ (X Y : Option A.toCat.Obj) (w : OptionGpdHom A X Y),
                HEq (F₁.map w) (F₂.map w)), F₁ = F₂ := by
            intro F₁ F₂ ho hm; cases F₁; cases F₂; dsimp at ho hm; subst ho
            have hmfun : _ = _ := funext fun X => funext fun Y => funext fun w => eq_of_heq (hm X Y w)
            subst hmfun; rfl
          refine hfun (funext fun X => by cases X <;> rfl) fun X Y w => ?_
          cases X <;> cases Y
          · cases w; exact HEq.rfl
          · exact Empty.elim w
          · exact Empty.elim w
          · exact HEq.rfl
        have hcast : ∀ {F₁ F₂ G₁ G₂ : Gpd2Cat.Hom (optionGpd A) (optionGpd C)}
            (hF : F₁ = F₂) (hG : G₁ = G₂)
            (δ₁ : Gpd2Cat.TwoCell F₁ G₁) (δ₂ : Gpd2Cat.TwoCell F₂ G₂),
            (∀ X : Option A.toCat.Obj, HEq (δ₁.down.app X) (δ₂.down.app X)) →
            δ₁ = cast (by rw [hF, hG]) δ₂ := by
          intro F₁ F₂ G₁ G₂ hF hG δ₁ δ₂ hδ
          subst hF; subst hG
          cases δ₁ with
          | up d1 =>
            cases δ₂ with
            | up d2 =>
              cases d1; cases d2
              have ha : _ = _ := funext fun X => eq_of_heq (hδ X)
              subst ha; rfl
        exact hcast (hcomp g f₁) (hcomp g f₂) _ _ fun X => by cases X <;> exact HEq.rfl
      map2_whiskerR := fun {A B C} {g₁ g₂} β f => by
        have hcomp : ∀ (u : Gpd2Cat.Hom B C) (v : Gpd2Cat.Hom A B),
            (ULift.up (optionGpdMap1 (Gpd2Cat.comp1 u v).down) : Gpd2Cat.Hom (optionGpd A) (optionGpd C)) =
              Gpd2Cat.comp1 (ULift.up (optionGpdMap1 u.down)) (ULift.up (optionGpdMap1 v.down)) := by
          intro u v; apply congrArg ULift.up
          have hfun : ∀ {F₁ F₂ : Functor (optionGpd A).toCat (optionGpd C).toCat}
              (ho : F₁.obj = F₂.obj)
              (hm : ∀ (X Y : Option A.toCat.Obj) (w : OptionGpdHom A X Y),
                HEq (F₁.map w) (F₂.map w)), F₁ = F₂ := by
            intro F₁ F₂ ho hm; cases F₁; cases F₂; dsimp at ho hm; subst ho
            have hmfun : _ = _ := funext fun X => funext fun Y => funext fun w => eq_of_heq (hm X Y w)
            subst hmfun; rfl
          refine hfun (funext fun X => by cases X <;> rfl) fun X Y w => ?_
          cases X <;> cases Y
          · cases w; exact HEq.rfl
          · exact Empty.elim w
          · exact Empty.elim w
          · exact HEq.rfl
        have hcast : ∀ {F₁ F₂ G₁ G₂ : Gpd2Cat.Hom (optionGpd A) (optionGpd C)}
            (hF : F₁ = F₂) (hG : G₁ = G₂)
            (δ₁ : Gpd2Cat.TwoCell F₁ G₁) (δ₂ : Gpd2Cat.TwoCell F₂ G₂),
            (∀ X : Option A.toCat.Obj, HEq (δ₁.down.app X) (δ₂.down.app X)) →
            δ₁ = cast (by rw [hF, hG]) δ₂ := by
          intro F₁ F₂ G₁ G₂ hF hG δ₁ δ₂ hδ
          subst hF; subst hG
          cases δ₁ with
          | up d1 =>
            cases δ₂ with
            | up d2 =>
              cases d1; cases d2
              have ha : _ = _ := funext fun X => eq_of_heq (hδ X)
              subst ha; rfl
        exact hcast (hcomp g₁ f) (hcomp g₂ f) _ _ fun X => by cases X <;> exact HEq.rfl }
  eta := fun _ =>
    ULift.up
      { obj := some
        map := fun f => f
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
  eta_nat1 := fun _ => rfl
  eta_nat2 := fun {_ _} {_ _} _ => rfl
  mu := fun G => ULift.up (optionGpdMu G)
  mu_nat1 := fun {A B} f => by
    apply congrArg ULift.up
    have hfun : ∀ {F₁ F₂ : Functor (optionGpd (optionGpd A)).toCat (optionGpd B).toCat}
        (ho : F₁.obj = F₂.obj)
        (hm : ∀ (X Y : Option (Option A.toCat.Obj)) (u : OptionGpdHom (optionGpd A) X Y),
          HEq (F₁.map u) (F₂.map u)), F₁ = F₂ := by
      intro F₁ F₂ ho hm
      cases F₁; cases F₂; dsimp at ho hm; subst ho
      have hmeq : ∀ X Y u, _ = _ := fun X Y u => eq_of_heq (hm X Y u)
      have hmfun : _ = _ := funext fun X => funext fun Y => funext (hmeq X Y)
      subst hmfun; rfl
    refine hfun (funext fun X => by cases X with | none => rfl | some x => cases x <;> rfl) ?_
    intro X Y u
    cases X <;> cases Y
    · cases u; exact HEq.rfl
    · exact Empty.elim u
    · exact Empty.elim u
    · rename_i x y; cases x <;> cases y
      · cases u; exact HEq.rfl
      · exact Empty.elim u
      · exact Empty.elim u
      · exact HEq.rfl
  mu_nat2 := fun {A B} {f g} α => by
    have hnat : ∀ (u : Gpd2Cat.Hom A B),
        Gpd2Cat.comp1 (ULift.up (optionGpdMap1 u.down)) (ULift.up (optionGpdMu A)) =
          Gpd2Cat.comp1 (ULift.up (optionGpdMu B))
            (ULift.up (optionGpdMap1 (optionGpdMap1 u.down))) := by
      intro u; apply congrArg ULift.up
      have hfun : ∀ {F₁ F₂ : Functor (optionGpd (optionGpd A)).toCat (optionGpd B).toCat}
          (ho : F₁.obj = F₂.obj)
          (hm : ∀ (X Y : Option (Option A.toCat.Obj)) (w : OptionGpdHom (optionGpd A) X Y),
            HEq (F₁.map w) (F₂.map w)), F₁ = F₂ := by
        intro F₁ F₂ ho hm; cases F₁; cases F₂; dsimp at ho hm; subst ho
        have hmfun : _ = _ := funext fun X => funext fun Y => funext fun w => eq_of_heq (hm X Y w)
        subst hmfun; rfl
      refine hfun (funext fun X => by cases X with | none => rfl | some x => cases x <;> rfl) fun X Y w => ?_
      cases X <;> cases Y
      · cases w; exact HEq.rfl
      · exact Empty.elim w
      · exact Empty.elim w
      · rename_i x y; cases x <;> cases y
        · cases w; exact HEq.rfl
        · exact Empty.elim w
        · exact Empty.elim w
        · exact HEq.rfl
    have hcast : ∀ {F₁ F₂ G₁ G₂ : Gpd2Cat.Hom (optionGpd (optionGpd A)) (optionGpd B)}
        (hF : F₁ = F₂) (hG : G₁ = G₂)
        (δ₁ : Gpd2Cat.TwoCell F₁ G₁) (δ₂ : Gpd2Cat.TwoCell F₂ G₂),
        (∀ X : Option (Option A.toCat.Obj), HEq (δ₁.down.app X) (δ₂.down.app X)) →
        δ₁ = cast (by rw [hF, hG]) δ₂ := by
      intro F₁ F₂ G₁ G₂ hF hG δ₁ δ₂ hδ
      subst hF; subst hG
      cases δ₁ with
      | up d1 =>
        cases δ₂ with
        | up d2 =>
          cases d1; cases d2
          have ha : _ = _ := funext fun X => eq_of_heq (hδ X)
          subst ha; rfl
    exact hcast (hnat f) (hnat g) _ _ fun X => by
      cases X with | none => exact HEq.rfl | some x => cases x <;> exact HEq.rfl
  left_unit := fun G => by
    apply congrArg ULift.up
    have hfun : ∀ {F₁ F₂ : Functor (optionGpd G).toCat (optionGpd G).toCat}
        (ho : F₁.obj = F₂.obj)
        (hm : ∀ (X Y : Option G.toCat.Obj) (u : OptionGpdHom G X Y),
          HEq (F₁.map u) (F₂.map u)), F₁ = F₂ := by
      intro F₁ F₂ ho hm
      cases F₁; cases F₂; dsimp at ho hm; subst ho
      have hmeq : ∀ X Y u, _ = _ := fun X Y u => eq_of_heq (hm X Y u)
      have hmfun : _ = _ := funext fun X => funext fun Y => funext (hmeq X Y)
      subst hmfun; rfl
    refine hfun (funext fun X => by cases X <;> rfl) ?_
    intro X Y u; cases X <;> cases Y
    · cases u; exact HEq.rfl
    · exact Empty.elim u
    · exact Empty.elim u
    · exact HEq.rfl
  right_unit := fun G => by
    apply congrArg ULift.up
    have hfun : ∀ {F₁ F₂ : Functor (optionGpd G).toCat (optionGpd G).toCat}
        (ho : F₁.obj = F₂.obj)
        (hm : ∀ (X Y : Option G.toCat.Obj) (u : OptionGpdHom G X Y),
          HEq (F₁.map u) (F₂.map u)), F₁ = F₂ := by
      intro F₁ F₂ ho hm
      cases F₁; cases F₂; dsimp at ho hm; subst ho
      have hmeq : ∀ X Y u, _ = _ := fun X Y u => eq_of_heq (hm X Y u)
      have hmfun : _ = _ := funext fun X => funext fun Y => funext (hmeq X Y)
      subst hmfun; rfl
    refine hfun (funext fun X => by cases X <;> rfl) ?_
    intro X Y u; cases X <;> cases Y
    · cases u; exact HEq.rfl
    · exact Empty.elim u
    · exact Empty.elim u
    · exact HEq.rfl
  assoc := fun G => by
    apply congrArg ULift.up
    have hfun : ∀ {F₁ F₂ : Functor (optionGpd (optionGpd (optionGpd G))).toCat (optionGpd G).toCat}
        (ho : F₁.obj = F₂.obj)
        (hm : ∀ (X Y : Option (Option (Option G.toCat.Obj)))
            (u : OptionGpdHom (optionGpd (optionGpd G)) X Y),
          HEq (F₁.map u) (F₂.map u)), F₁ = F₂ := by
      intro F₁ F₂ ho hm
      cases F₁; cases F₂; dsimp at ho hm; subst ho
      have hmeq : ∀ X Y u, _ = _ := fun X Y u => eq_of_heq (hm X Y u)
      have hmfun : _ = _ := funext fun X => funext fun Y => funext (hmeq X Y)
      subst hmfun; rfl
    refine hfun (funext fun X => by cases X with | none => rfl | some x => cases x <;> rfl) ?_
    intro X Y u
    cases X <;> cases Y
    · cases u; exact HEq.rfl
    · exact Empty.elim u
    · exact Empty.elim u
    · rename_i x y; cases x <;> cases y
      · cases u; exact HEq.rfl
      · exact Empty.elim u
      · exact Empty.elim u
      · exact HEq.rfl

/-- A pointed small groupoid `(G, pt)`. -/
structure PointedGpd where
  gpd : Groupoid
  pt : gpd.toCat.Obj

/-- A pointed functor between pointed groupoids. -/
structure PointedGpdHom (P Q : PointedGpd) where
  functor : Functor P.gpd.toCat Q.gpd.toCat
  map_pt : functor.obj P.pt = Q.pt

/-- A pointed natural transformation between pointed groupoid functors. -/
structure PointedGpdCell {P Q : PointedGpd} (f g : PointedGpdHom P Q) where
  natTrans : NatTrans f.functor g.functor
  app_pt : natTrans.app P.pt = cast (by rw [f.map_pt, g.map_pt]) (Q.gpd.toCat.id Q.pt)

/-- The strict (2,1)-category `PointedGpd2Cat` of pointed small groupoids,
    pointed functors, and pointed natural transformations. -/
def PointedGpd2Cat : TwoCat.{1} where
  Obj := PointedGpd
  Hom := fun P Q => ULift.{1} (PointedGpdHom P Q)
  id1 := fun _ => ULift.up ⟨⟨fun X => X, fun f => f, fun _ => rfl, fun _ _ => rfl⟩, rfl⟩
  comp1 := fun {P _ _} g f =>
    ULift.up
      ⟨⟨fun X => g.down.functor.obj (f.down.functor.obj X),
        fun u => g.down.functor.map (f.down.functor.map u),
        fun X => by rw [f.down.functor.map_id, g.down.functor.map_id],
        fun u v => by rw [f.down.functor.map_comp, g.down.functor.map_comp]⟩,
       by change g.down.functor.obj (f.down.functor.obj P.pt) = _; rw [f.down.map_pt, g.down.map_pt]⟩
  id1_comp1 := fun _ => rfl
  comp1_id1 := fun _ => rfl
  assoc1 := fun _ _ _ => rfl
  TwoCell := fun f g => ULift.{1} (PointedGpdCell f.down g.down)
  id2 := fun {P Q} f =>
    ULift.up
      ⟨⟨fun X => Q.gpd.toCat.id (f.down.functor.obj X),
        fun u => by rw [Q.gpd.toCat.id_comp, Q.gpd.toCat.comp_id]⟩,
       by
         have haux : ∀ (x y : Q.gpd.toCat.Obj) (h : x = y),
             Q.gpd.toCat.id x = cast (by rw [h]) (Q.gpd.toCat.id y) := by
           intro x y h; subst h; rfl
         exact haux (f.down.functor.obj P.pt) Q.pt f.down.map_pt⟩
  vcomp := fun {P Q} {f g h} β α =>
    ULift.up
      ⟨⟨fun X => Q.gpd.toCat.comp (β.down.natTrans.app X) (α.down.natTrans.app X),
        fun u => by
          rw [← Q.gpd.toCat.assoc, β.down.natTrans.naturality, Q.gpd.toCat.assoc,
              α.down.natTrans.naturality, ← Q.gpd.toCat.assoc]⟩,
       by
         change Q.gpd.toCat.comp (β.down.natTrans.app P.pt) (α.down.natTrans.app P.pt) = _
         rw [β.down.app_pt, α.down.app_pt]
         have haux : ∀ (x y z w : Q.gpd.toCat.Obj) (hx : x = w) (hy : y = w) (hz : z = w),
             Q.gpd.toCat.comp
               (cast (by rw [hy, hz]) (Q.gpd.toCat.id w) : Q.gpd.toCat.Hom y z)
               (cast (by rw [hx, hy]) (Q.gpd.toCat.id w) : Q.gpd.toCat.Hom x y) =
               cast (by rw [hx, hz]) (Q.gpd.toCat.id w) := by
           intro x y z w hx hy hz; subst hx; subst hy; subst hz; exact Q.gpd.toCat.id_comp _
         exact haux _ _ _ Q.pt f.down.map_pt g.down.map_pt h.down.map_pt⟩
  id2_vcomp := fun {_ Q} {_ _} α => by
    have hex : ∀ {P Q : PointedGpd} {p q : PointedGpdHom P Q} {δ₁ δ₂ : PointedGpdCell p q},
        δ₁.natTrans.app = δ₂.natTrans.app → ULift.up δ₁ = ULift.up δ₂ := by
      intro P Q p q δ₁ δ₂ h
      cases δ₁ with | mk n1 _ => cases δ₂ with | mk n2 _ => cases n1; cases n2; cases h; rfl
    exact hex (funext fun X => Q.gpd.toCat.id_comp (α.down.natTrans.app X))
  vcomp_id2 := fun {_ Q} {_ _} α => by
    have hex : ∀ {P Q : PointedGpd} {p q : PointedGpdHom P Q} {δ₁ δ₂ : PointedGpdCell p q},
        δ₁.natTrans.app = δ₂.natTrans.app → ULift.up δ₁ = ULift.up δ₂ := by
      intro P Q p q δ₁ δ₂ h
      cases δ₁ with | mk n1 _ => cases δ₂ with | mk n2 _ => cases n1; cases n2; cases h; rfl
    exact hex (funext fun X => Q.gpd.toCat.comp_id (α.down.natTrans.app X))
  vcomp_assoc := fun {_ Q} {_ _ _ _} γ β α => by
    have hex : ∀ {P Q : PointedGpd} {p q : PointedGpdHom P Q} {δ₁ δ₂ : PointedGpdCell p q},
        δ₁.natTrans.app = δ₂.natTrans.app → ULift.up δ₁ = ULift.up δ₂ := by
      intro P Q p q δ₁ δ₂ h
      cases δ₁ with | mk n1 _ => cases δ₂ with | mk n2 _ => cases n1; cases n2; cases h; rfl
    exact hex (funext fun X => Q.gpd.toCat.assoc _ _ _)
  whiskerL := fun {P Q R} g {f₁ f₂} α =>
    ULift.up
      ⟨⟨fun X => g.down.functor.map (α.down.natTrans.app X),
        fun u => by
          rw [← g.down.functor.map_comp, α.down.natTrans.naturality, g.down.functor.map_comp]⟩,
       by
         change g.down.functor.map (α.down.natTrans.app P.pt) = _
         rw [α.down.app_pt]
         have haux : ∀ (x y w : Q.gpd.toCat.Obj) (hx : x = w) (hy : y = w)
             (z : R.gpd.toCat.Obj) (hz : g.down.functor.obj w = z),
             g.down.functor.map (cast (by rw [hx, hy]) (Q.gpd.toCat.id w) : Q.gpd.toCat.Hom x y) =
               cast (by rw [hx, hy, hz]) (R.gpd.toCat.id z) := by
           intro x y w hx hy z hz; subst hx; subst hy; subst hz; exact g.down.functor.map_id _
         exact haux _ _ Q.pt f₁.down.map_pt f₂.down.map_pt R.pt g.down.map_pt⟩
  whiskerR := fun {P Q R} {g₁ g₂} β f =>
    ULift.up
      ⟨⟨fun X => β.down.natTrans.app (f.down.functor.obj X),
        fun u => β.down.natTrans.naturality (f.down.functor.map u)⟩,
       by
         change β.down.natTrans.app (f.down.functor.obj P.pt) = _
         have haux : ∀ (x w : Q.gpd.toCat.Obj) (hx : x = w)
             (h1 : g₁.down.functor.obj w = R.pt) (h2 : g₂.down.functor.obj w = R.pt),
             β.down.natTrans.app w = cast (by rw [h1, h2]) (R.gpd.toCat.id R.pt) →
             β.down.natTrans.app x = cast (by rw [hx, h1, h2]) (R.gpd.toCat.id R.pt) := by
           intro x w hx h1 h2 hw; subst hx; exact hw
         exact haux (f.down.functor.obj P.pt) Q.pt f.down.map_pt g₁.down.map_pt g₂.down.map_pt
           β.down.app_pt⟩
  whiskerL_id2 := fun {_ _ _} g f => by
    have hex : ∀ {P Q : PointedGpd} {p q : PointedGpdHom P Q} {δ₁ δ₂ : PointedGpdCell p q},
        δ₁.natTrans.app = δ₂.natTrans.app → ULift.up δ₁ = ULift.up δ₂ := by
      intro P Q p q δ₁ δ₂ h
      cases δ₁ with | mk n1 _ => cases δ₂ with | mk n2 _ => cases n1; cases n2; cases h; rfl
    exact hex (funext fun X => g.down.functor.map_id (f.down.functor.obj X))
  whiskerL_vcomp := fun {_ _ _} g {_ _ _} β α => by
    have hex : ∀ {P Q : PointedGpd} {p q : PointedGpdHom P Q} {δ₁ δ₂ : PointedGpdCell p q},
        δ₁.natTrans.app = δ₂.natTrans.app → ULift.up δ₁ = ULift.up δ₂ := by
      intro P Q p q δ₁ δ₂ h
      cases δ₁ with | mk n1 _ => cases δ₂ with | mk n2 _ => cases n1; cases n2; cases h; rfl
    exact hex (funext fun X => g.down.functor.map_comp (β.down.natTrans.app X) (α.down.natTrans.app X))
  whiskerR_id2 := fun {_ _ _} _ _ => rfl
  whiskerR_vcomp := fun {_ _ _} {_ _ _} _ _ _ => rfl
  whiskerL_comp1 := fun {_ _ _ _} _ _ {_ _} _ => rfl
  whiskerR_comp1 := fun {_ _ _ _} {_ _} _ _ _ => rfl
  whisker_assoc := fun {_ _ _ _} _ {_ _} _ _ => rfl
  interchange := fun {_ _ _} {_ _} {_ _} β α => by
    have hex : ∀ {P Q : PointedGpd} {p q : PointedGpdHom P Q} {δ₁ δ₂ : PointedGpdCell p q},
        δ₁.natTrans.app = δ₂.natTrans.app → ULift.up δ₁ = ULift.up δ₂ := by
      intro P Q p q δ₁ δ₂ h
      cases δ₁ with | mk n1 _ => cases δ₂ with | mk n2 _ => cases n1; cases n2; cases h; rfl
    exact hex (funext fun X => (β.down.natTrans.naturality (α.down.natTrans.app X)).symm)

/-! ## Section 7: Main Theorem -/

/-- **Main Theorem (MathOverflow 323679 — What category of toposes is monadic over the
    2-category of groupoids?)**:
    1. Every 2-category 2-monadic over `Gpd2Cat` (strict or pseudo-morphism 2-cells, or any
       2-category 2-equivalent to `EM2Cat T`) must be a (2,1)-category (all 2-cells invertible).
    2. The standard 2-category `ToposGeom2Cat` of presheaf Grothendieck toposes, geometric
       morphisms, and natural transformations is *not* a (2,1)-category (witnessed by the
       Sierpinski topos `PSh(2)`), hence is not 2-equivalent to `EM2Cat T` for any 2-monad `T`
       on `Gpd2Cat`.
    3. Restricting to (2,1)-categories removes the obstruction: the non-trivial free-basepoint
       2-monad `pointedGpdMonad` on `Gpd2Cat` has `EM2Cat pointedGpdMonad` 2-equivalent to
       `PointedGpd2Cat`, and every pointed groupoid canonically defines a geometric point
       `Set → PSh(G)` of the atomic presheaf topos `PSh(G)`.
    4. Even at the 1-categorical level, every Eilenberg-Moore forgetful functor `emForget M`
       is conservative (Beck's necessary condition), whereas `coreFunctor : SmallCat1 → Gpd1`
       fails conservativity and therefore is not monadic. -/
theorem main :
    (IsTwoOneCat Gpd2Cat ∧
      (∀ (T : TwoMonad Gpd2Cat), IsTwoOneCat (EM2Cat T)) ∧
      (∀ (T : TwoMonad Gpd2Cat) (A B : EM2Alg T) (f g : EMPsHom A B) (α : EMPsCell f g),
        ∃ β : EMPsCell g f,
          Gpd2Cat.vcomp β.cell α.cell = Gpd2Cat.id2 f.hom ∧
          Gpd2Cat.vcomp α.cell β.cell = Gpd2Cat.id2 g.hom) ∧
      (∀ (K : TwoCat.{1}) (T : TwoMonad Gpd2Cat),
        Nonempty (TwoEquiv K (EM2Cat T)) → IsTwoOneCat K)) ∧
    (¬ IsTwoOneCat ToposGeom2Cat ∧
      (∀ (T : TwoMonad Gpd2Cat), ¬ Nonempty (TwoEquiv ToposGeom2Cat (EM2Cat T)))) ∧
    (Nonempty (TwoEquiv (EM2Cat pointedGpdMonad) PointedGpd2Cat) ∧
      (∃ G : Groupoid, ¬ IsIso (C := Gpd1) (pointedGpdMonad.eta G)) ∧
      (∀ (P : PointedGpd2Cat.Obj), Nonempty (GeomMorphP UnitCat P.gpd.toCat))) ∧
    ((∀ (C : Cat.{1}) (M : Monad1 C), IsConservative (emForget M)) ∧
      ¬ IsConservative coreFunctor) := by
  sorry

end OMA.S_mo_323679

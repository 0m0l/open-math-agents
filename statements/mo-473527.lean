import Mathlib.Logic.Equiv.Defs

/-!
# Universal Property of 2-Presheaves and Pseudo/Lax/Colax Natural Transformations (MathOverflow 473527)

For a small strict 2-category `K`, the Yoneda embedding `y : K -> [K^op, Cat]` behaves
fundamentally differently across the four standard 2-categories of 2-presheaves:
1. **Strict 2-natural transformations** `[K^op, Cat]_s`: The Yoneda lemma gives a strict
   isomorphism `[K^op, Cat]_s(y X, F) ~= F(X)` (both on objects and on modifications).
2. **Pseudonatural transformations** `[K^op, Cat]_p`: The evaluation functor
   `ev_X : [K^op, Cat]_p(y X, F) -> F(X)` is an equivalence of categories (with section
   `yon_p` satisfying `ev_X (yon_p x) = x` and an invertible modification `yon_p (ev_X α) ~= α`).
   Hence the Yoneda embedding remains locally an equivalence (exhibiting the pseudo/bicolimit
   cocompletion).
3. **Lax natural transformations** `[K^op, Cat]_l`: The Yoneda embedding `yon_l` is a left
   adjoint left inverse (lali) to evaluation `ev_X`, witnessed by an explicit hom-set bijection
   `LaxMod(yon_l x, α) ≃ Hom_{F(X)}(x, α_X(id_X))` for all `x` and `α`.
4. **Colax natural transformations** `[K^op, Cat]_c`: The Yoneda embedding `yon_c` is a right
   adjoint left inverse (rali) to evaluation `ev_X`, witnessed by an explicit hom-set bijection
   `ColaxMod(α, yon_c x) ≃ Hom_{F(X)}(α_X(id_X), x)` for all `x` and `α`.
5. **Non-degenerate counterexample witness (`walkingTwoCell`)**: On the walking 2-cell
   2-category `K` (objects `false, true`, parallel 1-cells `f, g : false -> true`, unique
   non-identity 2-cell `θ : f => g` and no 2-cell `g => f`), every pseudonatural transformation
   `y(true) =>_p y(true)` is isomorphic via an invertible modification to `id_{y(true)}`, whereas:
   - there exists a lax natural transformation `α : y(true) =>_l y(true)` admitting NO lax
     modification `α ==> id_{y(true)}` (hence not isomorphic to `id_{y(true)}`);
   - there exists a colax natural transformation `β : y(true) =>_c y(true)` admitting NO colax
     modification `id_{y(true)} ==> β` (hence not isomorphic to `id_{y(true)}`).
   Thus the Yoneda embedding into `[K^op, Cat]_l` and `[K^op, Cat]_c` is NOT locally an
   equivalence in general.
-/

namespace OMA.S_mo_473527

/-! ## Section 1: Small Categories, Functors, and Strict 2-Categories -/

structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

def SmallCat.castHom (C : SmallCat) {X Y X' Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) : C.Hom X' Y' :=
  hX ▸ hY ▸ f

structure SmallFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

structure StrictTwoCat where
  Obj : Type
  HomCat : Obj → Obj → SmallCat
  id1 : (A : Obj) → (HomCat A A).Obj
  comp1 : {A B C : Obj} → (HomCat B C).Obj → (HomCat A B).Obj → (HomCat A C).Obj
  id1_comp1 : ∀ {A B} (f : (HomCat A B).Obj), comp1 (id1 B) f = f
  comp1_id1 : ∀ {A B} (f : (HomCat A B).Obj), comp1 f (id1 A) = f
  comp1_assoc : ∀ {A B C D} (h : (HomCat C D).Obj) (g : (HomCat B C).Obj) (f : (HomCat A B).Obj),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  whiskerLeft : {A B C : Obj} → (g : (HomCat B C).Obj) →
    {f f' : (HomCat A B).Obj} → (HomCat A B).Hom f f' →
    (HomCat A C).Hom (comp1 g f) (comp1 g f')
  whiskerRight : {A B C : Obj} → {g g' : (HomCat B C).Obj} →
    (HomCat B C).Hom g g' → (f : (HomCat A B).Obj) →
    (HomCat A C).Hom (comp1 g f) (comp1 g' f)
  whiskerLeft_id : ∀ {A B C} (g : (HomCat B C).Obj) (f : (HomCat A B).Obj),
    whiskerLeft g ((HomCat A B).id f) = (HomCat A C).id (comp1 g f)
  whiskerLeft_comp : ∀ {A B C} (g : (HomCat B C).Obj) {f₁ f₂ f₃ : (HomCat A B).Obj}
    (β : (HomCat A B).Hom f₂ f₃) (α : (HomCat A B).Hom f₁ f₂),
    whiskerLeft g ((HomCat A B).comp β α) =
      (HomCat A C).comp (whiskerLeft g β) (whiskerLeft g α)
  whiskerRight_id : ∀ {A B C} (g : (HomCat B C).Obj) (f : (HomCat A B).Obj),
    whiskerRight ((HomCat B C).id g) f = (HomCat A C).id (comp1 g f)
  whiskerRight_comp : ∀ {A B C} {g₁ g₂ g₃ : (HomCat B C).Obj}
    (β : (HomCat B C).Hom g₂ g₃) (α : (HomCat B C).Hom g₁ g₂) (f : (HomCat A B).Obj),
    whiskerRight ((HomCat B C).comp β α) f =
      (HomCat A C).comp (whiskerRight β f) (whiskerRight α f)
  interchange : ∀ {A B C} {g g' : (HomCat B C).Obj} {f f' : (HomCat A B).Obj}
    (β : (HomCat B C).Hom g g') (α : (HomCat A B).Hom f f'),
    (HomCat A C).comp (whiskerLeft g' α) (whiskerRight β f) =
      (HomCat A C).comp (whiskerRight β f') (whiskerLeft g α)
  whiskerRight_id1 : ∀ {A B} {g g' : (HomCat A B).Obj} (β : (HomCat A B).Hom g g'),
    (HomCat A B).castHom (comp1_id1 g) (comp1_id1 g') (whiskerRight β (id1 A)) = β
  whiskerRight_comp1 : ∀ {A B C D} {h h' : (HomCat C D).Obj}
    (γ : (HomCat C D).Hom h h') (g : (HomCat B C).Obj) (f : (HomCat A B).Obj),
    (HomCat A D).castHom (comp1_assoc h g f) (comp1_assoc h' g f)
      (whiskerRight (whiskerRight γ g) f) =
    whiskerRight γ (comp1 g f)
  whiskerLeft_id1 : ∀ {A B} {f f' : (HomCat A B).Obj} (α : (HomCat A B).Hom f f'),
    (HomCat A B).castHom (id1_comp1 f) (id1_comp1 f') (whiskerLeft (id1 B) α) = α
  whiskerLeft_comp1 : ∀ {A B C D} (h : (HomCat C D).Obj) (g : (HomCat B C).Obj)
    {f f' : (HomCat A B).Obj} (α : (HomCat A B).Hom f f'),
    (HomCat A D).castHom (comp1_assoc h g f).symm (comp1_assoc h g f').symm
      (whiskerLeft h (whiskerLeft g α)) =
    whiskerLeft (comp1 h g) α
  whisker_assoc : ∀ {A B C D} (h : (HomCat C D).Obj) {g g' : (HomCat B C).Obj}
    (β : (HomCat B C).Hom g g') (f : (HomCat A B).Obj),
    (HomCat A D).castHom (comp1_assoc h g f).symm (comp1_assoc h g' f).symm
      (whiskerLeft h (whiskerRight β f)) =
    whiskerRight (whiskerLeft h β) f

/-! ## Section 2: Strict 2-Presheaves `K^op -> Cat` and Representables -/

structure TwoPresheaf (K : StrictTwoCat) where
  obj : K.Obj → SmallCat
  map1 : {A B : K.Obj} → (K.HomCat A B).Obj → SmallFunctor (obj B) (obj A)
  map2 : {A B : K.Obj} → {f g : (K.HomCat A B).Obj} →
    (K.HomCat A B).Hom f g → (x : (obj B).Obj) →
    (obj A).Hom ((map1 f).obj x) ((map1 g).obj x)
  map2_nat : ∀ {A B} {f g : (K.HomCat A B).Obj} (θ : (K.HomCat A B).Hom f g)
    {x y : (obj B).Obj} (u : (obj B).Hom x y),
    (obj A).comp (map2 θ y) ((map1 f).map u) =
      (obj A).comp ((map1 g).map u) (map2 θ x)
  map2_id : ∀ {A B} (f : (K.HomCat A B).Obj) (x : (obj B).Obj),
    map2 ((K.HomCat A B).id f) x = (obj A).id ((map1 f).obj x)
  map2_comp : ∀ {A B} {f₁ f₂ f₃ : (K.HomCat A B).Obj}
    (θ₂ : (K.HomCat A B).Hom f₂ f₃) (θ₁ : (K.HomCat A B).Hom f₁ f₂) (x : (obj B).Obj),
    map2 ((K.HomCat A B).comp θ₂ θ₁) x =
      (obj A).comp (map2 θ₂ x) (map2 θ₁ x)
  map1_id_obj : ∀ (A : K.Obj) (x : (obj A).Obj), (map1 (K.id1 A)).obj x = x
  map1_id_map : ∀ (A : K.Obj) {x y : (obj A).Obj} (u : (obj A).Hom x y),
    (obj A).castHom (map1_id_obj A x) (map1_id_obj A y) ((map1 (K.id1 A)).map u) = u
  map1_comp_obj : ∀ {A B C : K.Obj} (g : (K.HomCat B C).Obj) (f : (K.HomCat A B).Obj)
    (x : (obj C).Obj),
    (map1 (K.comp1 g f)).obj x = (map1 f).obj ((map1 g).obj x)
  map1_comp_map : ∀ {A B C : K.Obj} (g : (K.HomCat B C).Obj) (f : (K.HomCat A B).Obj)
    {x y : (obj C).Obj} (u : (obj C).Hom x y),
    (obj A).castHom (map1_comp_obj g f x) (map1_comp_obj g f y) ((map1 (K.comp1 g f)).map u) =
      (map1 f).map ((map1 g).map u)
  map2_whiskerRight : ∀ {A B C : K.Obj} {g g' : (K.HomCat B C).Obj}
    (β : (K.HomCat B C).Hom g g') (f : (K.HomCat A B).Obj) (x : (obj C).Obj),
    (obj A).castHom (map1_comp_obj g f x) (map1_comp_obj g' f x) (map2 (K.whiskerRight β f) x) =
      (map1 f).map (map2 β x)
  map2_whiskerLeft : ∀ {A B C : K.Obj} (g : (K.HomCat B C).Obj) {f f' : (K.HomCat A B).Obj}
    (α : (K.HomCat A B).Hom f f') (x : (obj C).Obj),
    (obj A).castHom (map1_comp_obj g f x) (map1_comp_obj g f' x) (map2 (K.whiskerLeft g α) x) =
      map2 α ((map1 g).obj x)

abbrev yonedaObj (K : StrictTwoCat) (X : K.Obj) : TwoPresheaf K where
  obj A := K.HomCat A X
  map1 f := {
    obj := fun g => K.comp1 g f
    map := fun β => K.whiskerRight β f
    map_id := fun g => K.whiskerRight_id g f
    map_comp := fun β α => K.whiskerRight_comp β α f
  }
  map2 θ g := K.whiskerLeft g θ
  map2_nat := by intro A B f g θ x y u; exact K.interchange u θ
  map2_id := by intro A B f g; exact K.whiskerLeft_id g f
  map2_comp := by intro A B f₁ f₂ f₃ θ₂ θ₁ g; exact K.whiskerLeft_comp g θ₂ θ₁
  map1_id_obj A g := K.comp1_id1 g
  map1_id_map := by intro A x y u; exact K.whiskerRight_id1 u
  map1_comp_obj := by intro A B C g f h; exact (K.comp1_assoc h g f).symm
  map1_comp_map := by
    intro A B C g f h h' u
    have h1 := K.whiskerRight_comp1 u g f
    have hEq : ∀ {a b a' b' : (K.HomCat A X).Obj} (ha : a = a') (hb : b = b')
        (p : (K.HomCat A X).Hom a b) (q : (K.HomCat A X).Hom a' b'),
        (K.HomCat A X).castHom ha hb p = q → (K.HomCat A X).castHom ha.symm hb.symm q = p := by
      intro _ _ _ _ ha hb p q hpq
      cases ha; cases hb; exact hpq.symm
    exact hEq (K.comp1_assoc h g f) (K.comp1_assoc h' g f) _ _ h1
  map2_whiskerRight := by intro A B C g g' β f h; exact K.whisker_assoc h β f
  map2_whiskerLeft := by intro A B C g f f' α h; exact K.whiskerLeft_comp1 h g α

/-! ## Section 3: Strict, Pseudo, Lax, and Colax Natural Transformations & Modifications -/

structure StrictNatTrans {K : StrictTwoCat} (F G : TwoPresheaf K) where
  comp : (A : K.Obj) → SmallFunctor (F.obj A) (G.obj A)
  nat_obj : ∀ {A B : K.Obj} (f : (K.HomCat A B).Obj) (x : (F.obj B).Obj),
    (G.map1 f).obj ((comp B).obj x) = (comp A).obj ((F.map1 f).obj x)
  nat_map : ∀ {A B : K.Obj} (f : (K.HomCat A B).Obj) {x y : (F.obj B).Obj}
    (u : (F.obj B).Hom x y),
    (G.obj A).castHom (nat_obj f x) (nat_obj f y) ((G.map1 f).map ((comp B).map u)) =
      (comp A).map ((F.map1 f).map u)
  nat_map2 : ∀ {A B : K.Obj} {f g : (K.HomCat A B).Obj} (θ : (K.HomCat A B).Hom f g)
    (x : (F.obj B).Obj),
    (G.obj A).castHom (nat_obj f x) (nat_obj g x) (G.map2 θ ((comp B).obj x)) =
      (comp A).map (F.map2 θ x)

structure StrictMod {K : StrictTwoCat} {F G : TwoPresheaf K}
    (α β : StrictNatTrans F G) where
  comp : (A : K.Obj) → (x : (F.obj A).Obj) →
    (G.obj A).Hom ((α.comp A).obj x) ((β.comp A).obj x)
  nat : ∀ (A : K.Obj) {x y : (F.obj A).Obj} (u : (F.obj A).Hom x y),
    (G.obj A).comp (comp A y) ((α.comp A).map u) =
      (G.obj A).comp ((β.comp A).map u) (comp A x)
  mod_coh : ∀ {A B : K.Obj} (f : (K.HomCat A B).Obj) (x : (F.obj B).Obj),
    (G.obj A).castHom (α.nat_obj f x) (β.nat_obj f x) ((G.map1 f).map (comp B x)) =
      comp A ((F.map1 f).obj x)

structure LaxNatTrans {K : StrictTwoCat} (F G : TwoPresheaf K) where
  comp : (A : K.Obj) → SmallFunctor (F.obj A) (G.obj A)
  nat : ∀ {A B : K.Obj} (f : (K.HomCat A B).Obj) (x : (F.obj B).Obj),
    (G.obj A).Hom ((G.map1 f).obj ((comp B).obj x)) ((comp A).obj ((F.map1 f).obj x))
  nat_nat : ∀ {A B : K.Obj} (f : (K.HomCat A B).Obj) {x y : (F.obj B).Obj}
    (u : (F.obj B).Hom x y),
    (G.obj A).comp ((comp A).map ((F.map1 f).map u)) (nat f x) =
      (G.obj A).comp (nat f y) ((G.map1 f).map ((comp B).map u))
  nat_map2 : ∀ {A B : K.Obj} {f g : (K.HomCat A B).Obj} (θ : (K.HomCat A B).Hom f g)
    (x : (F.obj B).Obj),
    (G.obj A).comp ((comp A).map (F.map2 θ x)) (nat f x) =
      (G.obj A).comp (nat g x) (G.map2 θ ((comp B).obj x))
  nat_id : ∀ (A : K.Obj) (x : (F.obj A).Obj),
    (G.obj A).castHom (G.map1_id_obj A ((comp A).obj x))
      (congrArg (comp A).obj (F.map1_id_obj A x)) (nat (K.id1 A) x) =
    (G.obj A).id ((comp A).obj x)
  nat_comp : ∀ {A B C : K.Obj} (g : (K.HomCat B C).Obj) (f : (K.HomCat A B).Obj)
    (x : (F.obj C).Obj),
    (G.obj A).castHom (G.map1_comp_obj g f ((comp C).obj x))
      (congrArg (comp A).obj (F.map1_comp_obj g f x)) (nat (K.comp1 g f) x) =
    (G.obj A).comp (nat f ((F.map1 g).obj x)) ((G.map1 f).map (nat g x))

structure LaxMod {K : StrictTwoCat} {F G : TwoPresheaf K}
    (α β : LaxNatTrans F G) where
  comp : (A : K.Obj) → (x : (F.obj A).Obj) →
    (G.obj A).Hom ((α.comp A).obj x) ((β.comp A).obj x)
  nat : ∀ (A : K.Obj) {x y : (F.obj A).Obj} (u : (F.obj A).Hom x y),
    (G.obj A).comp (comp A y) ((α.comp A).map u) =
      (G.obj A).comp ((β.comp A).map u) (comp A x)
  mod_coh : ∀ {A B : K.Obj} (f : (K.HomCat A B).Obj) (x : (F.obj B).Obj),
    (G.obj A).comp (comp A ((F.map1 f).obj x)) (α.nat f x) =
      (G.obj A).comp (β.nat f x) ((G.map1 f).map (comp B x))

structure PseudoNatTrans {K : StrictTwoCat} (F G : TwoPresheaf K) extends LaxNatTrans F G where
  natInv : ∀ {A B : K.Obj} (f : (K.HomCat A B).Obj) (x : (F.obj B).Obj),
    (G.obj A).Hom ((comp A).obj ((F.map1 f).obj x)) ((G.map1 f).obj ((comp B).obj x))
  nat_inv_left : ∀ {A B : K.Obj} (f : (K.HomCat A B).Obj) (x : (F.obj B).Obj),
    (G.obj A).comp (natInv f x) (nat f x) =
      (G.obj A).id ((G.map1 f).obj ((comp B).obj x))
  nat_inv_right : ∀ {A B : K.Obj} (f : (K.HomCat A B).Obj) (x : (F.obj B).Obj),
    (G.obj A).comp (nat f x) (natInv f x) =
      (G.obj A).id ((comp A).obj ((F.map1 f).obj x))

structure PseudoModIso {K : StrictTwoCat} {F G : TwoPresheaf K}
    (α β : PseudoNatTrans F G) where
  toMod : LaxMod α.toLaxNatTrans β.toLaxNatTrans
  invMod : LaxMod β.toLaxNatTrans α.toLaxNatTrans
  left_inv : ∀ (A : K.Obj) (x : (F.obj A).Obj),
    (G.obj A).comp (invMod.comp A x) (toMod.comp A x) = (G.obj A).id ((α.comp A).obj x)
  right_inv : ∀ (A : K.Obj) (x : (F.obj A).Obj),
    (G.obj A).comp (toMod.comp A x) (invMod.comp A x) = (G.obj A).id ((β.comp A).obj x)

structure ColaxNatTrans {K : StrictTwoCat} (F G : TwoPresheaf K) where
  comp : (A : K.Obj) → SmallFunctor (F.obj A) (G.obj A)
  nat : ∀ {A B : K.Obj} (f : (K.HomCat A B).Obj) (x : (F.obj B).Obj),
    (G.obj A).Hom ((comp A).obj ((F.map1 f).obj x)) ((G.map1 f).obj ((comp B).obj x))
  nat_nat : ∀ {A B : K.Obj} (f : (K.HomCat A B).Obj) {x y : (F.obj B).Obj}
    (u : (F.obj B).Hom x y),
    (G.obj A).comp ((G.map1 f).map ((comp B).map u)) (nat f x) =
      (G.obj A).comp (nat f y) ((comp A).map ((F.map1 f).map u))
  nat_map2 : ∀ {A B : K.Obj} {f g : (K.HomCat A B).Obj} (θ : (K.HomCat A B).Hom f g)
    (x : (F.obj B).Obj),
    (G.obj A).comp (G.map2 θ ((comp B).obj x)) (nat f x) =
      (G.obj A).comp (nat g x) ((comp A).map (F.map2 θ x))
  nat_id : ∀ (A : K.Obj) (x : (F.obj A).Obj),
    (G.obj A).castHom (congrArg (comp A).obj (F.map1_id_obj A x))
      (G.map1_id_obj A ((comp A).obj x)) (nat (K.id1 A) x) =
    (G.obj A).id ((comp A).obj x)
  nat_comp : ∀ {A B C : K.Obj} (g : (K.HomCat B C).Obj) (f : (K.HomCat A B).Obj)
    (x : (F.obj C).Obj),
    (G.obj A).castHom (congrArg (comp A).obj (F.map1_comp_obj g f x))
      (G.map1_comp_obj g f ((comp C).obj x)) (nat (K.comp1 g f) x) =
    (G.obj A).comp ((G.map1 f).map (nat g x)) (nat f ((F.map1 g).obj x))

structure ColaxMod {K : StrictTwoCat} {F G : TwoPresheaf K}
    (α β : ColaxNatTrans F G) where
  comp : (A : K.Obj) → (x : (F.obj A).Obj) →
    (G.obj A).Hom ((α.comp A).obj x) ((β.comp A).obj x)
  nat : ∀ (A : K.Obj) {x y : (F.obj A).Obj} (u : (F.obj A).Hom x y),
    (G.obj A).comp (comp A y) ((α.comp A).map u) =
      (G.obj A).comp ((β.comp A).map u) (comp A x)
  mod_coh : ∀ {A B : K.Obj} (f : (K.HomCat A B).Obj) (x : (F.obj B).Obj),
    (G.obj A).comp ((G.map1 f).map (comp B x)) (α.nat f x) =
      (G.obj A).comp (β.nat f x) (comp A ((F.map1 f).obj x))

/-! ## Section 4: Canonical Yoneda Sections and Identity Transformations -/

def strictToLax {K : StrictTwoCat} {F G : TwoPresheaf K}
    (α : StrictNatTrans F G) : LaxNatTrans F G where
  comp := α.comp
  nat {A B} f x := (G.obj A).castHom rfl (α.nat_obj f x) ((G.obj A).id ((G.map1 f).obj ((α.comp B).obj x)))
  nat_nat := by
    intro A B f x y u
    have haux : ∀ {a b a' b' : (G.obj A).Obj} (ha : a = a') (hb : b = b')
        (p : (G.obj A).Hom a b) (q : (G.obj A).Hom a' b'),
        (G.obj A).castHom ha hb p = q →
        (G.obj A).comp q ((G.obj A).castHom rfl ha ((G.obj A).id a)) =
        (G.obj A).comp ((G.obj A).castHom rfl hb ((G.obj A).id b)) p := by
      intro _ _ _ _ ha hb p q hpq
      cases ha; cases hb; cases hpq
      dsimp only [SmallCat.castHom]
      rw [(G.obj A).comp_id, (G.obj A).id_comp]
    exact haux (α.nat_obj f x) (α.nat_obj f y) _ _ (α.nat_map f u)
  nat_map2 := by
    intro A B f g θ x
    have haux : ∀ {a b a' b' : (G.obj A).Obj} (ha : a = a') (hb : b = b')
        (p : (G.obj A).Hom a b) (q : (G.obj A).Hom a' b'),
        (G.obj A).castHom ha hb p = q →
        (G.obj A).comp q ((G.obj A).castHom rfl ha ((G.obj A).id a)) =
        (G.obj A).comp ((G.obj A).castHom rfl hb ((G.obj A).id b)) p := by
      intro _ _ _ _ ha hb p q hpq
      cases ha; cases hb; cases hpq
      dsimp only [SmallCat.castHom]
      rw [(G.obj A).comp_id, (G.obj A).id_comp]
    exact haux (α.nat_obj f x) (α.nat_obj g x) _ _ (α.nat_map2 θ x)
  nat_id := by
    intro A x
    have haux : ∀ {a b c : (G.obj A).Obj} (hab : a = b) (hac : a = c) (hbc : b = c),
        (G.obj A).castHom hac hbc ((G.obj A).castHom rfl hab ((G.obj A).id a)) = (G.obj A).id c := by
      intro _ _ _ hab hac hbc
      cases hab; cases hac; rfl
    exact haux (α.nat_obj (K.id1 A) x) (G.map1_id_obj A ((α.comp A).obj x))
      (congrArg (α.comp A).obj (F.map1_id_obj A x))
  nat_comp := by
    intro A B C g f x
    have haux : ∀ {a b c d e : (G.obj A).Obj}
        (hab : a = b) (hac : a = c) (hbe : b = e) (hcd : c = d) (hde : d = e)
        (m : (G.obj A).Hom c d),
        m = (G.obj A).castHom rfl hcd ((G.obj A).id c) →
        (G.obj A).castHom hac hbe ((G.obj A).castHom rfl hab ((G.obj A).id a)) =
        (G.obj A).comp ((G.obj A).castHom rfl hde ((G.obj A).id d)) m := by
      intro _ _ _ _ _ hab hac hbe hcd hde m hm
      cases hab; cases hac; cases hcd; cases hde; cases hm
      exact ((G.obj A).id_comp _).symm
    have hmap : ∀ {u v : (G.obj B).Obj} (huv : u = v),
        (G.map1 f).map ((G.obj B).castHom rfl huv ((G.obj B).id u)) =
        (G.obj A).castHom rfl (congrArg (G.map1 f).obj huv) ((G.obj A).id ((G.map1 f).obj u)) := by
      intro _ _ huv; cases huv; exact (G.map1 f).map_id _
    exact haux (α.nat_obj (K.comp1 g f) x) (G.map1_comp_obj g f ((α.comp C).obj x))
      (congrArg (α.comp A).obj (F.map1_comp_obj g f x))
      (congrArg (G.map1 f).obj (α.nat_obj g x)) (α.nat_obj f ((F.map1 g).obj x)) _
      (hmap (α.nat_obj g x))

def strictToPseudo {K : StrictTwoCat} {F G : TwoPresheaf K}
    (α : StrictNatTrans F G) : PseudoNatTrans F G where
  toLaxNatTrans := strictToLax α
  natInv {A B} f x :=
    (G.obj A).castHom (α.nat_obj f x) rfl ((G.obj A).id ((G.map1 f).obj ((α.comp B).obj x)))
  nat_inv_left := by
    intro A B f x
    have haux : ∀ {a b : (G.obj A).Obj} (hab : a = b),
        (G.obj A).comp ((G.obj A).castHom hab rfl ((G.obj A).id a))
          ((G.obj A).castHom rfl hab ((G.obj A).id a)) = (G.obj A).id a := by
      intro _ _ hab; cases hab; exact (G.obj A).id_comp _
    exact haux (α.nat_obj f x)
  nat_inv_right := by
    intro A B f x
    have haux : ∀ {a b : (G.obj A).Obj} (hab : a = b),
        (G.obj A).comp ((G.obj A).castHom rfl hab ((G.obj A).id a))
          ((G.obj A).castHom hab rfl ((G.obj A).id a)) = (G.obj A).id b := by
      intro _ _ hab; cases hab; exact (G.obj A).id_comp _
    exact haux (α.nat_obj f x)

def strictToColax {K : StrictTwoCat} {F G : TwoPresheaf K}
    (α : StrictNatTrans F G) : ColaxNatTrans F G where
  comp := α.comp
  nat {A B} f x := (G.obj A).castHom (α.nat_obj f x) rfl ((G.obj A).id ((G.map1 f).obj ((α.comp B).obj x)))
  nat_nat := by
    intro A B f x y u
    have haux : ∀ {a b a' b' : (G.obj A).Obj} (ha : a = a') (hb : b = b')
        (p : (G.obj A).Hom a b) (q : (G.obj A).Hom a' b'),
        (G.obj A).castHom ha hb p = q →
        (G.obj A).comp p ((G.obj A).castHom ha rfl ((G.obj A).id a)) =
        (G.obj A).comp ((G.obj A).castHom hb rfl ((G.obj A).id b)) q := by
      intro _ _ _ _ ha hb p q hpq
      cases ha; cases hb; cases hpq
      dsimp only [SmallCat.castHom]
      rw [(G.obj A).comp_id, (G.obj A).id_comp]
    exact haux (α.nat_obj f x) (α.nat_obj f y) _ _ (α.nat_map f u)
  nat_map2 := by
    intro A B f g θ x
    have haux : ∀ {a b a' b' : (G.obj A).Obj} (ha : a = a') (hb : b = b')
        (p : (G.obj A).Hom a b) (q : (G.obj A).Hom a' b'),
        (G.obj A).castHom ha hb p = q →
        (G.obj A).comp p ((G.obj A).castHom ha rfl ((G.obj A).id a)) =
        (G.obj A).comp ((G.obj A).castHom hb rfl ((G.obj A).id b)) q := by
      intro _ _ _ _ ha hb p q hpq
      cases ha; cases hb; cases hpq
      dsimp only [SmallCat.castHom]
      rw [(G.obj A).comp_id, (G.obj A).id_comp]
    exact haux (α.nat_obj f x) (α.nat_obj g x) _ _ (α.nat_map2 θ x)
  nat_id := by
    intro A x
    have haux : ∀ {a b c : (G.obj A).Obj} (hab : a = b) (hbc : b = c) (hac : a = c),
        (G.obj A).castHom hbc hac ((G.obj A).castHom hab rfl ((G.obj A).id a)) = (G.obj A).id c := by
      intro _ _ _ hab hbc hac
      cases hab; cases hac; rfl
    exact haux (α.nat_obj (K.id1 A) x) (congrArg (α.comp A).obj (F.map1_id_obj A x))
      (G.map1_id_obj A ((α.comp A).obj x))
  nat_comp := by
    intro A B C g f x
    have haux : ∀ {a b c d e : (G.obj A).Obj}
        (hab : a = b) (hbe : b = e) (hac : a = c) (hcd : c = d) (hde : d = e)
        (m : (G.obj A).Hom d c),
        m = (G.obj A).castHom hcd rfl ((G.obj A).id c) →
        (G.obj A).castHom hbe hac ((G.obj A).castHom hab rfl ((G.obj A).id a)) =
        (G.obj A).comp m ((G.obj A).castHom hde rfl ((G.obj A).id d)) := by
      intro _ _ _ _ _ hab hbe hac hcd hde m hm
      cases hab; cases hac; cases hcd; cases hde; cases hm
      exact ((G.obj A).id_comp _).symm
    have hmap : ∀ {u v : (G.obj B).Obj} (huv : u = v),
        (G.map1 f).map ((G.obj B).castHom huv rfl ((G.obj B).id u)) =
        (G.obj A).castHom (congrArg (G.map1 f).obj huv) rfl ((G.obj A).id ((G.map1 f).obj u)) := by
      intro _ _ huv; cases huv; exact (G.map1 f).map_id _
    exact haux (α.nat_obj (K.comp1 g f) x) (congrArg (α.comp A).obj (F.map1_comp_obj g f x))
      (G.map1_comp_obj g f ((α.comp C).obj x))
      (congrArg (G.map1 f).obj (α.nat_obj g x)) (α.nat_obj f ((F.map1 g).obj x)) _
      (hmap (α.nat_obj g x))

def yonStrict {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K)
    (x : (F.obj X).Obj) : StrictNatTrans (yonedaObj K X) F where
  comp A := {
    obj := fun f => (F.map1 f).obj x
    map := fun θ => F.map2 θ x
    map_id := fun f => F.map2_id f x
    map_comp := fun θ₂ θ₁ => F.map2_comp θ₂ θ₁ x
  }
  nat_obj := by intro A B f g; exact (F.map1_comp_obj g f x).symm
  nat_map := by
    intro A B f g g' u
    have h := F.map2_whiskerRight u f x
    have hEq : ∀ {a b a' b' : (F.obj A).Obj} (ha : a = a') (hb : b = b')
        (p : (F.obj A).Hom a b) (q : (F.obj A).Hom a' b'),
        (F.obj A).castHom ha hb p = q → (F.obj A).castHom ha.symm hb.symm q = p := by
      intro _ _ _ _ ha hb p q hpq
      cases ha; cases hb; exact hpq.symm
    exact hEq (F.map1_comp_obj g f x) (F.map1_comp_obj g' f x) _ _ h
  nat_map2 := by
    intro A B f f' θ g
    have h := F.map2_whiskerLeft g θ x
    have hEq : ∀ {a b a' b' : (F.obj A).Obj} (ha : a = a') (hb : b = b')
        (p : (F.obj A).Hom a b) (q : (F.obj A).Hom a' b'),
        (F.obj A).castHom ha hb p = q → (F.obj A).castHom ha.symm hb.symm q = p := by
      intro _ _ _ _ ha hb p q hpq
      cases ha; cases hb; exact hpq.symm
    exact hEq (F.map1_comp_obj g f x) (F.map1_comp_obj g f' x) _ _ h

def yonPseudo {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K)
    (x : (F.obj X).Obj) : PseudoNatTrans (yonedaObj K X) F :=
  strictToPseudo (yonStrict X F x)

def yonLax {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K)
    (x : (F.obj X).Obj) : LaxNatTrans (yonedaObj K X) F :=
  strictToLax (yonStrict X F x)

def yonColax {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K)
    (x : (F.obj X).Obj) : ColaxNatTrans (yonedaObj K X) F :=
  strictToColax (yonStrict X F x)

def idStrictNat {K : StrictTwoCat} (F : TwoPresheaf K) : StrictNatTrans F F where
  comp A := {
    obj := fun x => x
    map := fun u => u
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  nat_obj := by intro A B f x; rfl
  nat_map := by intro A B f x y u; rfl
  nat_map2 := by intro A B f g θ x; rfl

/-! ## Section 5: The Walking 2-Cell 2-Category `walkingTwoCell` -/

def W1 : Bool → Bool → Type
  | false, false => Unit
  | true, true => Unit
  | false, true => Bool
  | true, false => Empty

def W2 : {A B : Bool} → W1 A B → W1 A B → Type
  | false, false, _, _ => Unit
  | true, true, _, _ => Unit
  | false, true, b₁, b₂ => if !b₁ || b₂ then Unit else Empty
  | true, false, e, _ => Empty.elim e

def w2Id : {A B : Bool} → (f : W1 A B) → W2 f f
  | false, false, _ => ()
  | true, true, _ => ()
  | false, true, false => ()
  | false, true, true => ()
  | true, false, e => Empty.elim e

def w2Comp : {A B : Bool} → {f g h : W1 A B} → W2 g h → W2 f g → W2 f h
  | false, false, _, _, _, _, _ => ()
  | true, true, _, _, _, _, _ => ()
  | false, true, false, false, false, _, _ => ()
  | false, true, false, false, true, _, _ => ()
  | false, true, false, true, false, e, _ => Empty.elim e
  | false, true, false, true, true, _, _ => ()
  | false, true, true, false, _, _, e => Empty.elim e
  | false, true, true, true, false, e, _ => Empty.elim e
  | false, true, true, true, true, _, _ => ()
  | true, false, e, _, _, _, _ => Empty.elim e

def wHomCat (A B : Bool) : SmallCat where
  Obj := W1 A B
  Hom := W2
  id := w2Id
  comp := w2Comp
  id_comp {f g} α := by
    cases A <;> cases B
    · cases α; rfl
    · cases f <;> cases g
      · cases α; rfl
      · cases α; rfl
      · exact Empty.elim α
      · cases α; rfl
    · exact Empty.elim f
    · cases α; rfl
  comp_id {f g} α := by
    cases A <;> cases B
    · cases α; rfl
    · cases f <;> cases g
      · cases α; rfl
      · cases α; rfl
      · exact Empty.elim α
      · cases α; rfl
    · exact Empty.elim f
    · cases α; rfl
  assoc {w x y z} γ β α := by
    cases A <;> cases B
    · rfl
    · cases w <;> cases z
      · rfl
      · rfl
      · exact Empty.elim (w2Comp γ (w2Comp β α))
      · rfl
    · exact Empty.elim w
    · rfl

def wId1 : (A : Bool) → W1 A A
  | false => ()
  | true => ()

def wComp1 : {A B C : Bool} → W1 B C → W1 A B → W1 A C
  | false, false, false, _, _ => ()
  | false, false, true, g, _ => g
  | false, true, true, _, f => f
  | true, true, true, _, _ => ()
  | false, true, false, e, _ => Empty.elim e
  | true, false, false, _, e => Empty.elim e
  | true, false, true, _, e => Empty.elim e
  | true, true, false, e, _ => Empty.elim e

def wWhiskerLeft : {A B C : Bool} → (g : W1 B C) → {f f' : W1 A B} →
    W2 f f' → W2 (wComp1 g f) (wComp1 g f')
  | false, false, false, _, _, _, _ => ()
  | false, false, true, g, _, _, _ => w2Id g
  | false, true, true, _, _, _, α => α
  | true, true, true, _, _, _, _ => ()
  | false, true, false, e, _, _, _ => Empty.elim e
  | true, false, false, _, e, _, _ => Empty.elim e
  | true, false, true, _, e, _, _ => Empty.elim e
  | true, true, false, e, _, _, _ => Empty.elim e

def wWhiskerRight : {A B C : Bool} → {g g' : W1 B C} → W2 g g' →
    (f : W1 A B) → W2 (wComp1 g f) (wComp1 g' f)
  | false, false, false, _, _, _, _ => ()
  | false, false, true, _, _, β, _ => β
  | false, true, true, _, _, _, f => w2Id f
  | true, true, true, _, _, _, _ => ()
  | false, true, false, e, _, _, _ => Empty.elim e
  | true, false, false, _, _, _, e => Empty.elim e
  | true, false, true, _, _, _, e => Empty.elim e
  | true, true, false, e, _, _, _ => Empty.elim e

def walkingTwoCell : StrictTwoCat where
  Obj := Bool
  HomCat := wHomCat
  id1 := wId1
  comp1 := wComp1
  id1_comp1 {A B} f := by
    cases A <;> cases B
    · cases f; rfl
    · rfl
    · exact Empty.elim f
    · cases f; rfl
  comp1_id1 {A B} f := by
    cases A <;> cases B
    · cases f; rfl
    · rfl
    · exact Empty.elim f
    · cases f; rfl
  comp1_assoc {A B C D} h g f := by
    cases A <;> cases B <;> cases C <;> cases D
    all_goals first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h
  whiskerLeft := wWhiskerLeft
  whiskerRight := wWhiskerRight
  whiskerLeft_id {A B C} g f := by
    cases A <;> cases B <;> cases C
    all_goals first | rfl | exact Empty.elim f | exact Empty.elim g
  whiskerLeft_comp {A B C} g {f₁ f₂ f₃} β α := by
    cases A <;> cases B <;> cases C
    all_goals try exact Empty.elim f₁
    all_goals try exact Empty.elim g
    all_goals try rfl
    cases g <;> rfl
  whiskerRight_id {A B C} g f := by
    cases A <;> cases B <;> cases C
    all_goals try exact Empty.elim f
    all_goals try exact Empty.elim g
    all_goals rfl
  whiskerRight_comp {A B C} {g₁ g₂ g₃} β α f := by
    cases A <;> cases B <;> cases C
    all_goals try exact Empty.elim f
    all_goals try exact Empty.elim g₁
    all_goals try rfl
    cases f <;> rfl
  interchange {A B C} {g g'} {f f'} β α := by
    cases A <;> cases B <;> cases C
    all_goals try exact Empty.elim f
    all_goals try exact Empty.elim g
    all_goals try rfl
    · cases g <;> cases g'
      · rfl
      · rfl
      · exact Empty.elim β
      · rfl
    · cases f <;> cases f'
      · rfl
      · rfl
      · exact Empty.elim α
      · rfl
  whiskerRight_id1 {A B} {g g'} β := by
    cases A <;> cases B
    · cases g; cases g'; cases β; rfl
    · cases g <;> cases g'
      · cases β; rfl
      · cases β; rfl
      · exact Empty.elim β
      · cases β; rfl
    · exact Empty.elim g
    · cases g; cases g'; cases β; rfl
  whiskerRight_comp1 {A B C D} {h h'} γ g f := by
    cases A <;> cases B <;> cases C <;> cases D
    all_goals first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h
  whiskerLeft_id1 {A B} {f f'} α := by
    cases A <;> cases B
    · cases f; cases f'; cases α; rfl
    · cases f <;> cases f'
      · cases α; rfl
      · cases α; rfl
      · exact Empty.elim α
      · cases α; rfl
    · exact Empty.elim f
    · cases f; cases f'; cases α; rfl
  whiskerLeft_comp1 {A B C D} h g {f f'} α := by
    cases A <;> cases B <;> cases C <;> cases D
    all_goals first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h
  whisker_assoc {A B C D} h {g g'} β f := by
    cases A <;> cases B <;> cases C <;> cases D
    all_goals first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h

/-! ## Main Theorem -/

theorem main :
    -- (1) Strict 2-Yoneda isomorphism `[K^op, Cat]_s(y X, F) ~= F(X)`:
    --     strict object-level inverse and modification-level bijection.
    (∀ (K : StrictTwoCat) (X : K.Obj) (F : TwoPresheaf K),
      (∀ (x : (F.obj X).Obj),
        ((yonStrict X F x).comp X).obj (K.id1 X) = (F.map1 (K.id1 X)).obj x) ∧
      (∀ (α : StrictNatTrans (yonedaObj K X) F) (A : K.Obj) (f : (K.HomCat A X).Obj),
        ((yonStrict X F ((α.comp X).obj (K.id1 X))).comp A).obj f = (α.comp A).obj f) ∧
      (∀ (x y : (F.obj X).Obj),
        Nonempty (StrictMod (yonStrict X F x) (yonStrict X F y) ≃ (F.obj X).Hom x y))) ∧
    -- (2) Pseudo 2-Yoneda equivalence `[K^op, Cat]_p(y X, F) ~= F(X)`:
    --     every pseudonatural transformation `α : y X =>_p F` is isomorphic via an
    --     invertible modification to `yonPseudo X F (α_X(id_X))`.
    (∀ (K : StrictTwoCat) (X : K.Obj) (F : TwoPresheaf K)
        (α : PseudoNatTrans (yonedaObj K X) F),
      Nonempty (PseudoModIso (yonPseudo X F ((α.comp X).obj (K.id1 X))) α)) ∧
    -- (3) Lax Yoneda left-adjoint-left-inverse (lali): `yonLax X F ⊣ ev_X`.
    (∀ (K : StrictTwoCat) (X : K.Obj) (F : TwoPresheaf K)
        (x : (F.obj X).Obj) (α : LaxNatTrans (yonedaObj K X) F),
      Nonempty (LaxMod (yonLax X F x) α ≃ (F.obj X).Hom x ((α.comp X).obj (K.id1 X)))) ∧
    -- (4) Colax Yoneda right-adjoint-left-inverse (rali): `ev_X ⊣ yonColax X F`.
    (∀ (K : StrictTwoCat) (X : K.Obj) (F : TwoPresheaf K)
        (α : ColaxNatTrans (yonedaObj K X) F) (x : (F.obj X).Obj),
      Nonempty (ColaxMod α (yonColax X F x) ≃ (F.obj X).Hom ((α.comp X).obj (K.id1 X)) x)) ∧
    -- (5) Non-degenerate counterexample witness (`walkingTwoCell`):
    --     (a) `walkingTwoCell` has a genuine non-identity 2-cell `false => true`;
    --     (b) every pseudo endomorphism of `y(true)` is isomorphic to `id_{y(true)}`;
    --     (c) there is a lax endomorphism `α` of `y(true)` with NO lax modification `α ==> id`;
    --     (d) there is a colax endomorphism `β` of `y(true)` with NO colax modification `id ==> β`.
    ((∃ (f g : (walkingTwoCell.HomCat false true).Obj),
        f ≠ g ∧ Nonempty ((walkingTwoCell.HomCat false true).Hom f g) ∧
        IsEmpty ((walkingTwoCell.HomCat false true).Hom g f)) ∧
     (∀ (α : PseudoNatTrans (yonedaObj walkingTwoCell true) (yonedaObj walkingTwoCell true)),
        Nonempty (PseudoModIso (strictToPseudo (idStrictNat (yonedaObj walkingTwoCell true))) α)) ∧
     (∃ (α : LaxNatTrans (yonedaObj walkingTwoCell true) (yonedaObj walkingTwoCell true)),
        IsEmpty (LaxMod α (strictToLax (idStrictNat (yonedaObj walkingTwoCell true))))) ∧
     (∃ (β : ColaxNatTrans (yonedaObj walkingTwoCell true) (yonedaObj walkingTwoCell true)),
        IsEmpty (ColaxMod (strictToColax (idStrictNat (yonedaObj walkingTwoCell true))) β))) := by
  sorry

end OMA.S_mo_473527

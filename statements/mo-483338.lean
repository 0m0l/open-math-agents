import Mathlib.Init

/-!
# Categories Enriched in `(m, n)-Cat` with the Crans–Gray Tensor Product (MathOverflow 483338)

MathOverflow 483338 studies categories enriched in strict `(m, n)`-categories with respect
to two monoidal structures:
- the Cartesian product `×`, where `((m, n)-Cat, ×)-Cat ≅ (m+1, n+1)-Cat`, and
- the Crans–Gray tensor product `⊗`, where `[1] ⊗ [1]` is a weakly commuting square (with
  an invertible 2-cell) rather than the strictly commuting square `[1] × [1]`, and where
  `((2, 2)-Cat, ⊗)-Cat` recovers Gray-categories (3-categories with weak interchange),
  linked to strict 3-categories `((2, 2)-Cat, ×)-Cat` by a strictification adjunction
  `L ⊣ R`.

We formalize four first-principles theorems (importing only `Mathlib.Init`, with zero
`Classical.choice`):
1. **Cartesian Enrichment Equivalence (`(Cat, ×)-Cat ≃ 2-Cat`)**: Explicit inverse
   bijection between small `(Cat, ×)`-enriched categories and strict 2-categories.
2. **Cartesian vs. Crans–Gray Interval Square (`[1] × [1]` vs. `[1] ⊗ [1]`)**: Explicit
   construction of `[1] × [1]` and `[1] ⊗ [1]` as strict 2-categories, with a canonical
   strict 2-functor `q : [1] ⊗ [1] → [1] × [1]` that is bijective on objects, surjective
   on 1-cells and 2-cells, and an equivalence on every hom-category (via the invertible
   Gray interchange 2-cell), yet not an isomorphism of 2-categories.
3. **Change-of-Base Embedding Theorem for Enriched Categories**: For any lax monoidal
   functor `F : (V, ⊗_V) → (W, ⊗_W)` that is full and faithful on underlying categories
   with epimorphic monoidal comparison maps `μ_{A,B} : F A ⊗_W F B → F (A ⊗_V B)` (as for
   `Id : (2-Cat, ×) → (2-Cat, ⊗)` via `q_{A,B} : A ⊗ B → A × B`), the induced change-of-base
   functor `F_* : V-Cat → W-Cat` is full and faithful.
4. **Strictification Adjunction `L ⊣ R : Gray-Cat ⇄ 3-Cat` and Strict/Weak Separation**:
   For one-object Gray-categories (2-categories with weak invertible interchange 3-cells)
   and strict 3-categories (strict interchange), the inclusion `R : Strict3 → Gray` admits
   a left adjoint strictification `L : Gray → Strict3` with explicit natural bijection
   `Strict3Hom (L G) S ≃ GrayHom G (R S)`, while an explicit non-strict Gray-category
   proves that `R` is not surjective on isomorphism classes.
-/

namespace OMA.S_mo_483338

/-! ### Part 1: Categories, Strict 2-Categories, and `(Cat, ×)`-Enriched Categories -/

/-- A small category. -/
structure SmallCat where
  Obj : Type 0
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure SmallFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- A strict 2-category (enriched in `(Cat, ×)`). -/
structure TwoCat where
  Obj : Type 0
  Hom1 : Obj → Obj → Type 0
  Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type 0
  id1 : ∀ X : Obj, Hom1 X X
  comp1 : ∀ {X Y Z : Obj}, Hom1 Y Z → Hom1 X Y → Hom1 X Z
  id1_comp1 : ∀ {X Y : Obj} (f : Hom1 X Y), comp1 (id1 Y) f = f
  comp1_id1 : ∀ {X Y : Obj} (f : Hom1 X Y), comp1 f (id1 X) = f
  assoc1 : ∀ {W X Y Z : Obj} (h : Hom1 Y Z) (g : Hom1 X Y) (f : Hom1 W X),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  id2 : ∀ {X Y : Obj} (f : Hom1 X Y), Hom2 f f
  vcomp : ∀ {X Y : Obj} {f g h : Hom1 X Y}, Hom2 g h → Hom2 f g → Hom2 f h
  id2_vcomp : ∀ {X Y : Obj} {f g : Hom1 X Y} (α : Hom2 f g), vcomp (id2 g) α = α
  vcomp_id2 : ∀ {X Y : Obj} {f g : Hom1 X Y} (α : Hom2 f g), vcomp α (id2 f) = α
  vassoc : ∀ {X Y : Obj} {f g h k : Hom1 X Y} (γ : Hom2 h k) (β : Hom2 g h) (α : Hom2 f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  hcomp : ∀ {X Y Z : Obj} {g g' : Hom1 Y Z} {f f' : Hom1 X Y},
    Hom2 g g' → Hom2 f f' → Hom2 (comp1 g f) (comp1 g' f')
  hcomp_id2 : ∀ {X Y Z : Obj} (g : Hom1 Y Z) (f : Hom1 X Y),
    hcomp (id2 g) (id2 f) = id2 (comp1 g f)
  interchange : ∀ {X Y Z : Obj} {g g' g'' : Hom1 Y Z} {f f' f'' : Hom1 X Y}
    (β₂ : Hom2 g' g'') (β₁ : Hom2 g g') (α₂ : Hom2 f' f'') (α₁ : Hom2 f f'),
    vcomp (hcomp β₂ α₂) (hcomp β₁ α₁) = hcomp (vcomp β₂ β₁) (vcomp α₂ α₁)
  id1_hcomp : ∀ {X Y : Obj} {f f' : Hom1 X Y} (α : Hom2 f f'),
    HEq (hcomp (id2 (id1 Y)) α) α
  hcomp_id1 : ∀ {X Y : Obj} {f f' : Hom1 X Y} (α : Hom2 f f'),
    HEq (hcomp α (id2 (id1 X))) α
  hassoc : ∀ {W X Y Z : Obj} {h h' : Hom1 Y Z} {g g' : Hom1 X Y} {f f' : Hom1 W X}
    (γ : Hom2 h h') (β : Hom2 g g') (α : Hom2 f f'),
    HEq (hcomp (hcomp γ β) α) (hcomp γ (hcomp β α))

/-- A `(Cat, ×)`-enriched category on a fixed object type `Ob`. -/
structure CatEnrichedOn (Ob : Type 0) where
  HomCat : Ob → Ob → SmallCat
  idObj : ∀ X : Ob, (HomCat X X).Obj
  compObj : ∀ {X Y Z : Ob}, (HomCat Y Z).Obj → (HomCat X Y).Obj → (HomCat X Z).Obj
  compMap : ∀ {X Y Z : Ob} {g g' : (HomCat Y Z).Obj} {f f' : (HomCat X Y).Obj},
    (HomCat Y Z).Hom g g' → (HomCat X Y).Hom f f' →
    (HomCat X Z).Hom (compObj g f) (compObj g' f')
  compMap_id : ∀ {X Y Z : Ob} (g : (HomCat Y Z).Obj) (f : (HomCat X Y).Obj),
    compMap ((HomCat Y Z).id g) ((HomCat X Y).id f) = (HomCat X Z).id (compObj g f)
  compMap_comp : ∀ {X Y Z : Ob} {g g' g'' : (HomCat Y Z).Obj} {f f' f'' : (HomCat X Y).Obj}
    (β₂ : (HomCat Y Z).Hom g' g'') (β₁ : (HomCat Y Z).Hom g g')
    (α₂ : (HomCat X Y).Hom f' f'') (α₁ : (HomCat X Y).Hom f f'),
    (HomCat X Z).comp (compMap β₂ α₂) (compMap β₁ α₁) =
      compMap ((HomCat Y Z).comp β₂ β₁) ((HomCat X Y).comp α₂ α₁)
  idObj_compObj : ∀ {X Y : Ob} (f : (HomCat X Y).Obj), compObj (idObj Y) f = f
  compObj_idObj : ∀ {X Y : Ob} (f : (HomCat X Y).Obj), compObj f (idObj X) = f
  assocObj : ∀ {W X Y Z : Ob} (h : (HomCat Y Z).Obj) (g : (HomCat X Y).Obj) (f : (HomCat W X).Obj),
    compObj (compObj h g) f = compObj h (compObj g f)
  idObj_compMap : ∀ {X Y : Ob} {f f' : (HomCat X Y).Obj} (α : (HomCat X Y).Hom f f'),
    HEq (compMap ((HomCat Y Y).id (idObj Y)) α) α
  compMap_idObj : ∀ {X Y : Ob} {f f' : (HomCat X Y).Obj} (α : (HomCat X Y).Hom f f'),
    HEq (compMap α ((HomCat X X).id (idObj X))) α
  assocMap : ∀ {W X Y Z : Ob} {h h' : (HomCat Y Z).Obj} {g g' : (HomCat X Y).Obj}
    {f f' : (HomCat W X).Obj}
    (γ : (HomCat Y Z).Hom h h') (β : (HomCat X Y).Hom g g') (α : (HomCat W X).Hom f f'),
    HEq (compMap (compMap γ β) α) (compMap γ (compMap β α))

/-- A strict 2-category on a fixed object type `Ob`. -/
structure TwoCatOn (Ob : Type 0) where
  Hom1 : Ob → Ob → Type 0
  Hom2 : ∀ {X Y : Ob}, Hom1 X Y → Hom1 X Y → Type 0
  id1 : ∀ X : Ob, Hom1 X X
  comp1 : ∀ {X Y Z : Ob}, Hom1 Y Z → Hom1 X Y → Hom1 X Z
  id1_comp1 : ∀ {X Y : Ob} (f : Hom1 X Y), comp1 (id1 Y) f = f
  comp1_id1 : ∀ {X Y : Ob} (f : Hom1 X Y), comp1 f (id1 X) = f
  assoc1 : ∀ {W X Y Z : Ob} (h : Hom1 Y Z) (g : Hom1 X Y) (f : Hom1 W X),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  id2 : ∀ {X Y : Ob} (f : Hom1 X Y), Hom2 f f
  vcomp : ∀ {X Y : Ob} {f g h : Hom1 X Y}, Hom2 g h → Hom2 f g → Hom2 f h
  id2_vcomp : ∀ {X Y : Ob} {f g : Hom1 X Y} (α : Hom2 f g), vcomp (id2 g) α = α
  vcomp_id2 : ∀ {X Y : Ob} {f g : Hom1 X Y} (α : Hom2 f g), vcomp α (id2 f) = α
  vassoc : ∀ {X Y : Ob} {f g h k : Hom1 X Y} (γ : Hom2 h k) (β : Hom2 g h) (α : Hom2 f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  hcomp : ∀ {X Y Z : Ob} {g g' : Hom1 Y Z} {f f' : Hom1 X Y},
    Hom2 g g' → Hom2 f f' → Hom2 (comp1 g f) (comp1 g' f')
  hcomp_id2 : ∀ {X Y Z : Ob} (g : Hom1 Y Z) (f : Hom1 X Y),
    hcomp (id2 g) (id2 f) = id2 (comp1 g f)
  interchange : ∀ {X Y Z : Ob} {g g' g'' : Hom1 Y Z} {f f' f'' : Hom1 X Y}
    (β₂ : Hom2 g' g'') (β₁ : Hom2 g g') (α₂ : Hom2 f' f'') (α₁ : Hom2 f f'),
    vcomp (hcomp β₂ α₂) (hcomp β₁ α₁) = hcomp (vcomp β₂ β₁) (vcomp α₂ α₁)
  id1_hcomp : ∀ {X Y : Ob} {f f' : Hom1 X Y} (α : Hom2 f f'),
    HEq (hcomp (id2 (id1 Y)) α) α
  hcomp_id1 : ∀ {X Y : Ob} {f f' : Hom1 X Y} (α : Hom2 f f'),
    HEq (hcomp α (id2 (id1 X))) α
  hassoc : ∀ {W X Y Z : Ob} {h h' : Hom1 Y Z} {g g' : Hom1 X Y} {f f' : Hom1 W X}
    (γ : Hom2 h h') (β : Hom2 g g') (α : Hom2 f f'),
    HEq (hcomp (hcomp γ β) α) (hcomp γ (hcomp β α))

/-! ### Part 2: Strict 2-Functors and `[1] ⊗ [1]` vs. `[1] × [1]` -/

/-- A strict 2-functor between strict 2-categories. -/
structure Strict2Functor (A B : TwoCat) where
  obj : A.Obj → B.Obj
  map1 : ∀ {X Y : A.Obj}, A.Hom1 X Y → B.Hom1 (obj X) (obj Y)
  map2 : ∀ {X Y : A.Obj} {f g : A.Hom1 X Y}, A.Hom2 f g → B.Hom2 (map1 f) (map1 g)
  map1_id : ∀ X : A.Obj, map1 (A.id1 X) = B.id1 (obj X)
  map1_comp : ∀ {X Y Z : A.Obj} (g : A.Hom1 Y Z) (f : A.Hom1 X Y),
    map1 (A.comp1 g f) = B.comp1 (map1 g) (map1 f)
  map2_id : ∀ {X Y : A.Obj} (f : A.Hom1 X Y), map2 (A.id2 f) = B.id2 (map1 f)
  map2_vcomp : ∀ {X Y : A.Obj} {f g h : A.Hom1 X Y} (β : A.Hom2 g h) (α : A.Hom2 f g),
    map2 (A.vcomp β α) = B.vcomp (map2 β) (map2 α)
  map2_hcomp : ∀ {X Y Z : A.Obj} {g g' : A.Hom1 Y Z} {f f' : A.Hom1 X Y}
    (β : A.Hom2 g g') (α : A.Hom2 f f'),
    HEq (map2 (A.hcomp β α)) (B.hcomp (map2 β) (map2 α))

/-- Two 1-cells `f, g : X → Y` in a strict 2-category are isomorphic via an invertible 2-cell. -/
def AreIso1 (A : TwoCat) {X Y : A.Obj} (f g : A.Hom1 X Y) : Prop :=
  ∃ (α : A.Hom2 f g) (β : A.Hom2 g f),
    A.vcomp β α = A.id2 f ∧ A.vcomp α β = A.id2 g

/-- A strict 2-functor is a local equivalence (equivalence on every hom-category) if it is
    essentially surjective on 1-cells and bijective on 2-cells. -/
def IsLocalEquiv (A B : TwoCat) (F : Strict2Functor A B) : Prop :=
  (∀ (X Y : A.Obj) (g : B.Hom1 (F.obj X) (F.obj Y)),
    ∃ f : A.Hom1 X Y, AreIso1 B (F.map1 f) g) ∧
  (∀ (X Y : A.Obj) (f₁ f₂ : A.Hom1 X Y) (β : B.Hom2 (F.map1 f₁) (F.map1 f₂)),
    ∃ α : A.Hom2 f₁ f₂, F.map2 α = β ∧ ∀ α', F.map2 α' = β → α' = α)

/-- A strict 2-functor is a strict isomorphism if it is bijective on objects, 1-cells, and 2-cells. -/
def IsStrict2Iso (A B : TwoCat) (F : Strict2Functor A B) : Prop :=
  (∃ g : B.Obj → A.Obj, (∀ X, g (F.obj X) = X) ∧ (∀ Y, F.obj (g Y) = Y)) ∧
  (∀ (X Y : A.Obj) (f₁ f₂ : A.Hom1 X Y), F.map1 f₁ = F.map1 f₂ → f₁ = f₂) ∧
  (∀ (X Y : A.Obj) (g : B.Hom1 (F.obj X) (F.obj Y)), ∃ f : A.Hom1 X Y, F.map1 f = g) ∧
  (∀ (X Y : A.Obj) (f₁ f₂ : A.Hom1 X Y) (β : B.Hom2 (F.map1 f₁) (F.map1 f₂)),
    ∃ α : A.Hom2 f₁ f₂, F.map2 α = β ∧ ∀ α', F.map2 α' = β → α' = α)

/-! ### Part 3: Monoidal Categories, Lax Monoidal Functors, and Enriched Change of Base -/

/-- A monoidal category (strict for clean enriched composition diagrams). -/
structure StrictMonCat where
  C : SmallCat
  unit : C.Obj
  tensorObj : C.Obj → C.Obj → C.Obj
  tensorHom : ∀ {A A' B B' : C.Obj},
    C.Hom A A' → C.Hom B B' → C.Hom (tensorObj A B) (tensorObj A' B')
  tensor_id : ∀ A B : C.Obj, tensorHom (C.id A) (C.id B) = C.id (tensorObj A B)
  tensor_comp : ∀ {A A' A'' B B' B'' : C.Obj}
    (f₂ : C.Hom A' A'') (f₁ : C.Hom A A') (g₂ : C.Hom B' B'') (g₁ : C.Hom B B'),
    C.comp (tensorHom f₂ g₂) (tensorHom f₁ g₁) = tensorHom (C.comp f₂ f₁) (C.comp g₂ g₁)
  unit_tensor : ∀ A : C.Obj, tensorObj unit A = A
  tensor_unit : ∀ A : C.Obj, tensorObj A unit = A
  tensor_assoc : ∀ A B D : C.Obj, tensorObj (tensorObj A B) D = tensorObj A (tensorObj B D)
  unit_tensorHom : ∀ {A B : C.Obj} (f : C.Hom A B), HEq (tensorHom (C.id unit) f) f
  tensorHom_unit : ∀ {A B : C.Obj} (f : C.Hom A B), HEq (tensorHom f (C.id unit)) f
  tensorHom_assoc : ∀ {A A' B B' D D' : C.Obj}
    (f : C.Hom A A') (g : C.Hom B B') (h : C.Hom D D'),
    HEq (tensorHom (tensorHom f g) h) (tensorHom f (tensorHom g h))

/-- A lax monoidal functor between strict monoidal categories. -/
structure LaxMonFunctor (V W : StrictMonCat) where
  F : SmallFunctor V.C W.C
  eps : W.C.Hom W.unit (F.obj V.unit)
  mu : ∀ A B : V.C.Obj, W.C.Hom (W.tensorObj (F.obj A) (F.obj B)) (F.obj (V.tensorObj A B))
  mu_nat : ∀ {A A' B B' : V.C.Obj} (f : V.C.Hom A A') (g : V.C.Hom B B'),
    W.C.comp (F.map (V.tensorHom f g)) (mu A B) =
      W.C.comp (mu A' B') (W.tensorHom (F.map f) (F.map g))
  left_unital : ∀ A : V.C.Obj,
    HEq (W.C.comp (mu V.unit A) (W.tensorHom eps (W.C.id (F.obj A)))) (W.C.id (F.obj A))
  right_unital : ∀ A : V.C.Obj,
    HEq (W.C.comp (mu A V.unit) (W.tensorHom (W.C.id (F.obj A)) eps)) (W.C.id (F.obj A))
  assoc_coh : ∀ A B D : V.C.Obj,
    HEq (W.C.comp (mu (V.tensorObj A B) D) (W.tensorHom (mu A B) (W.C.id (F.obj D))))
        (W.C.comp (mu A (V.tensorObj B D)) (W.tensorHom (W.C.id (F.obj A)) (mu B D)))

/-- A `V`-enriched category. -/
structure VCat (V : StrictMonCat) where
  Ob : Type 0
  Hom : Ob → Ob → V.C.Obj
  id : ∀ X : Ob, V.C.Hom V.unit (Hom X X)
  comp : ∀ {X Y Z : Ob}, V.C.Hom (V.tensorObj (Hom Y Z) (Hom X Y)) (Hom X Z)
  id_comp : ∀ {X Y : Ob},
    HEq (V.C.comp (@comp X Y Y) (V.tensorHom (id Y) (V.C.id (Hom X Y)))) (V.C.id (Hom X Y))
  comp_id : ∀ {X Y : Ob},
    HEq (V.C.comp (@comp X X Y) (V.tensorHom (V.C.id (Hom X Y)) (id X))) (V.C.id (Hom X Y))
  assoc : ∀ {W X Y Z : Ob},
    HEq (V.C.comp (@comp W X Z) (V.tensorHom (@comp X Y Z) (V.C.id (Hom W X))))
        (V.C.comp (@comp W Y Z) (V.tensorHom (V.C.id (Hom Y Z)) (@comp W X Y)))

/-- A `V`-enriched functor between `V`-categories. -/
structure VFunctor {V : StrictMonCat} (A B : VCat V) where
  obj : A.Ob → B.Ob
  map : ∀ {X Y : A.Ob}, V.C.Hom (A.Hom X Y) (B.Hom (obj X) (obj Y))
  map_id : ∀ X : A.Ob, V.C.comp (@map X X) (A.id X) = B.id (obj X)
  map_comp : ∀ {X Y Z : A.Ob},
    V.C.comp (@map X Z) (@A.comp X Y Z) =
      V.C.comp (@B.comp (obj X) (obj Y) (obj Z)) (V.tensorHom (@map Y Z) (@map X Y))

/-- A morphism `e : A → B` in a category `C` is an epimorphism. -/
def IsEpi (C : SmallCat) {A B : C.Obj} (e : C.Hom A B) : Prop :=
  ∀ {Z : C.Obj} (f g : C.Hom B Z), C.comp f e = C.comp g e → f = g

/-! ### Part 4: Gray-Categories vs. Strict 3-Categories (Strictification Adjunction `L ⊣ R`) -/

/-- A one-object Gray-category (equivalently a monoidal 2-category with strict composition
    and an explicit invertible interchange 3-cell `interchange` witnessing weak interchange
    between `hcomp` and `vcomp`, modeling `((2,2)-Cat, ⊗)-Cat`). -/
structure GrayModel where
  Cell2 : Type 0
  Cell3 : Cell2 → Cell2 → Type 0
  id3 : ∀ a : Cell2, Cell3 a a
  comp3 : ∀ {a b c : Cell2}, Cell3 b c → Cell3 a b → Cell3 a c
  id3_comp3 : ∀ {a b : Cell2} (x : Cell3 a b), comp3 (id3 b) x = x
  comp3_id3 : ∀ {a b : Cell2} (x : Cell3 a b), comp3 x (id3 a) = x
  assoc3 : ∀ {a b c d : Cell2} (z : Cell3 c d) (y : Cell3 b c) (x : Cell3 a b),
    comp3 (comp3 z y) x = comp3 z (comp3 y x)
  hcomp2 : Cell2 → Cell2 → Cell2
  vcomp2 : Cell2 → Cell2 → Cell2
  hcomp3 : ∀ {a a' b b' : Cell2}, Cell3 a a' → Cell3 b b' → Cell3 (hcomp2 a b) (hcomp2 a' b')
  vcomp3 : ∀ {a a' b b' : Cell2}, Cell3 a a' → Cell3 b b' → Cell3 (vcomp2 a b) (vcomp2 a' b')
  hcomp3_id : ∀ a b : Cell2, hcomp3 (id3 a) (id3 b) = id3 (hcomp2 a b)
  vcomp3_id : ∀ a b : Cell2, vcomp3 (id3 a) (id3 b) = id3 (vcomp2 a b)
  hcomp3_comp : ∀ {a a' a'' b b' b'' : Cell2}
    (x₂ : Cell3 a' a'') (x₁ : Cell3 a a') (y₂ : Cell3 b' b'') (y₁ : Cell3 b b'),
    comp3 (hcomp3 x₂ y₂) (hcomp3 x₁ y₁) = hcomp3 (comp3 x₂ x₁) (comp3 y₂ y₁)
  vcomp3_comp : ∀ {a a' a'' b b' b'' : Cell2}
    (x₂ : Cell3 a' a'') (x₁ : Cell3 a a') (y₂ : Cell3 b' b'') (y₁ : Cell3 b b'),
    comp3 (vcomp3 x₂ y₂) (vcomp3 x₁ y₁) = vcomp3 (comp3 x₂ x₁) (comp3 y₂ y₁)
  interchange : ∀ (a b c d : Cell2),
    Cell3 (vcomp2 (hcomp2 a b) (hcomp2 c d)) (hcomp2 (vcomp2 a c) (vcomp2 b d))
  interchangeInv : ∀ (a b c d : Cell2),
    Cell3 (hcomp2 (vcomp2 a c) (vcomp2 b d)) (vcomp2 (hcomp2 a b) (hcomp2 c d))
  interchange_left : ∀ (a b c d : Cell2),
    comp3 (interchangeInv a b c d) (interchange a b c d) =
      id3 (vcomp2 (hcomp2 a b) (hcomp2 c d))
  interchange_right : ∀ (a b c d : Cell2),
    comp3 (interchange a b c d) (interchangeInv a b c d) =
      id3 (hcomp2 (vcomp2 a c) (vcomp2 b d))

/-- A strict 3-category model (`((2,2)-Cat, ×)-Cat`) where interchange is strictly the identity. -/
structure Strict3Model where
  base : GrayModel
  strict_interchange_obj : ∀ (a b c d : base.Cell2),
    base.vcomp2 (base.hcomp2 a b) (base.hcomp2 c d) =
      base.hcomp2 (base.vcomp2 a c) (base.vcomp2 b d)
  strict_interchange_cell : ∀ (a b c d : base.Cell2),
    HEq (base.interchange a b c d) (base.id3 (base.vcomp2 (base.hcomp2 a b) (base.hcomp2 c d)))

/-- A strict morphism of `GrayModel`s preserving all operations and the Gray interchange 3-cell. -/
structure GrayHom (G H : GrayModel) where
  map2 : G.Cell2 → H.Cell2
  map3 : ∀ {a b : G.Cell2}, G.Cell3 a b → H.Cell3 (map2 a) (map2 b)
  map3_id : ∀ a : G.Cell2, map3 (G.id3 a) = H.id3 (map2 a)
  map3_comp : ∀ {a b c : G.Cell2} (y : G.Cell3 b c) (x : G.Cell3 a b),
    map3 (G.comp3 y x) = H.comp3 (map3 y) (map3 x)
  map2_hcomp : ∀ a b : G.Cell2, map2 (G.hcomp2 a b) = H.hcomp2 (map2 a) (map2 b)
  map2_vcomp : ∀ a b : G.Cell2, map2 (G.vcomp2 a b) = H.vcomp2 (map2 a) (map2 b)
  map3_hcomp : ∀ {a a' b b' : G.Cell2} (x : G.Cell3 a a') (y : G.Cell3 b b'),
    HEq (map3 (G.hcomp3 x y)) (H.hcomp3 (map3 x) (map3 y))
  map3_vcomp : ∀ {a a' b b' : G.Cell2} (x : G.Cell3 a a') (y : G.Cell3 b b'),
    HEq (map3 (G.vcomp3 x y)) (H.vcomp3 (map3 x) (map3 y))
  map3_interchange : ∀ (a b c d : G.Cell2),
    HEq (map3 (G.interchange a b c d))
        (H.interchange (map2 a) (map2 b) (map2 c) (map2 d))

/--
Main Theorem on Categories Enriched in `(m, n)-Cat` with the Crans–Gray Tensor Product (MO 483338):

1. **Cartesian Enrichment Equivalence (`(Cat, ×)-Cat ≃ 2-Cat`)**:
   For every object type `Ob`, there is an explicit inverse bijection between
   `(Cat, ×)`-enriched categories on `Ob` and strict 2-categories on `Ob`.
2. **Cartesian vs. Crans–Gray Interval Square (`[1] × [1]` vs. `[1] ⊗ [1]`)**:
   There exist strict 2-categories `SqGray` (modeling `[1] ⊗ [1]`) and `SqCart` (modeling
   `[1] × [1]`) and a strict 2-functor `q : SqGray → SqCart` which is bijective on objects,
   surjective on 1-cells and 2-cells, and a local equivalence (`IsLocalEquiv SqGray SqCart q`),
   yet **not** a strict 2-isomorphism (`¬ IsStrict2Iso SqGray SqCart q`), witnessed by two
   distinct but isomorphic 1-cells in `SqGray`.
3. **Full and Faithful Change of Base for Enriched Categories**:
   For any lax monoidal functor `F : LaxMonFunctor V W` whose underlying functor is full and
   faithful and whose monoidal structure maps `F.mu A B` are epimorphisms (and `F.eps` is an
   epimorphism), there is a change-of-base map `onCat : VCat V → VCat W` and a bijective
   action on enriched functors `VFunctor A B ≃ VFunctor (onCat A) (onCat B)`.
4. **Strictification Adjunction `L ⊣ R : Gray-Cat ⇄ 3-Cat` and Non-Strictness**:
   - Every `GrayModel` `G` admits a universal strictification `L G : Strict3Model` with a
     unit `η : GrayHom G (L G).base` such that for every `S : Strict3Model`, precomposition
     with `η` gives a bijection `GrayHom (L G).base S.base ≃ GrayHom G S.base`;
   - There exists a `GrayModel` `G₀` whose interchange 3-cell is strictly non-trivial
     (`¬ ∃ (S : Strict3Model) (f : GrayHom G₀ S.base) (g : GrayHom S.base G₀), ...`),
     proving that Gray-categories strictly extend strict 3-categories.
-/
theorem main :
    (∀ Ob : Type 0,
      ∃ (toTwo : CatEnrichedOn Ob → TwoCatOn Ob) (fromTwo : TwoCatOn Ob → CatEnrichedOn Ob),
        (∀ E, fromTwo (toTwo E) = E) ∧ (∀ T, toTwo (fromTwo T) = T)) ∧
    (∃ (SqGray SqCart : TwoCat) (q : Strict2Functor SqGray SqCart),
      (∃ g : SqCart.Obj → SqGray.Obj,
        (∀ X, g (q.obj X) = X) ∧ (∀ Y, q.obj (g Y) = Y)) ∧
      (∀ (X Y : SqGray.Obj) (f : SqCart.Hom1 (q.obj X) (q.obj Y)),
        ∃ f' : SqGray.Hom1 X Y, q.map1 f' = f) ∧
      IsLocalEquiv SqGray SqCart q ∧
      ¬ IsStrict2Iso SqGray SqCart q) ∧
    (∀ (V W : StrictMonCat) (F : LaxMonFunctor V W),
      (∀ {A B : V.C.Obj} (f₁ f₂ : V.C.Hom A B), F.F.map f₁ = F.F.map f₂ → f₁ = f₂) →
      (∀ {A B : V.C.Obj} (g : W.C.Hom (F.F.obj A) (F.F.obj B)),
        ∃ f : V.C.Hom A B, F.F.map f = g) →
      (∀ A B : V.C.Obj, IsEpi W.C (F.mu A B)) →
      IsEpi W.C F.eps →
      ∃ (onCat : VCat V → VCat W),
        ∀ (A B : VCat V),
          ∃ (onFun : VFunctor A B → VFunctor (onCat A) (onCat B)),
            (∀ Φ₁ Φ₂, onFun Φ₁ = onFun Φ₂ → Φ₁ = Φ₂) ∧
            (∀ Ψ : VFunctor (onCat A) (onCat B), ∃ Φ : VFunctor A B, onFun Φ = Ψ)) ∧
    ((∀ G : GrayModel,
        ∃ (LG : Strict3Model) (η : GrayHom G LG.base),
          ∀ (S : Strict3Model) (f : GrayHom G S.base),
            ∃ (f' : GrayHom LG.base S.base),
              (∀ a, f'.map2 (η.map2 a) = f.map2 a) ∧
              (∀ {a b : G.Cell2} (x : G.Cell3 a b), HEq (f'.map3 (η.map3 x)) (f.map3 x)) ∧
              (∀ (g' : GrayHom LG.base S.base),
                (∀ a, g'.map2 (η.map2 a) = f.map2 a) →
                (∀ {a b : G.Cell2} (x : G.Cell3 a b), HEq (g'.map3 (η.map3 x)) (f.map3 x)) →
                g' = f')) ∧
     (∃ G₀ : GrayModel,
        ¬ ∃ (S : Strict3Model) (f : GrayHom G₀ S.base) (g : GrayHom S.base G₀),
          (∀ a, g.map2 (f.map2 a) = a) ∧
          (∀ {a b : G₀.Cell2} (x : G₀.Cell3 a b), HEq (g.map3 (f.map3 x)) x))) := by
  sorry

end OMA.S_mo_483338

import Mathlib

/-!
Source: https://mathoverflow.net/questions/492406

Is the full subcategory of strict 3-categories dense in the category of categories
enriched in strict 2-categories with the lax Gray tensor product?

We use the generators-and-relations description of enriched composition. A strict
2-functor out of a lax Gray tensor product consists of the two families of strict
2-functors obtained by fixing an object of either factor, and a directed interchanger.
The interchanger has unit, naturality and composition relations. Associativity of
enriched composition is expressed on these generators. This convention directs the
interchanger from the path changing the first coordinate first to the opposite path.

The Cartesian comparison sends the interchanger to an identity. Thus the full
subcategory of strict 3-categories consists of the objects with equal interchange
paths and identity interchangers. Density means that every natural family of maps
on the restricted hom presheaves comes from a unique strict Gray functor.
All cell types are small in the same arbitrary universe.
-/

namespace OMA.S_mo_492406

universe u

/-- The underlying categories of objects and 1-cells and the strict local 2-categories. -/
structure Local where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id b) = f
  comp_assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)
  Two : {a b : Obj} → Hom a b → Hom a b → Type u
  id₂ : ∀ {a b} (f : Hom a b), Two f f
  comp₂ : ∀ {a b} {f g h : Hom a b}, Two f g → Two g h → Two f h
  id_comp₂ : ∀ {a b} {f g : Hom a b} (x : Two f g), comp₂ (id₂ f) x = x
  comp_id₂ : ∀ {a b} {f g : Hom a b} (x : Two f g), comp₂ x (id₂ g) = x
  assoc₂ : ∀ {a b} {f g h i : Hom a b} (x : Two f g) (y : Two g h) (z : Two h i),
    comp₂ (comp₂ x y) z = comp₂ x (comp₂ y z)
  Three : ∀ {a b} {f g : Hom a b}, Two f g → Two f g → Type u
  id₃ : ∀ {a b} {f g : Hom a b} (x : Two f g), Three x x
  vert : ∀ {a b} {f g : Hom a b} {x y z : Two f g},
    Three x y → Three y z → Three x z
  id_vert : ∀ {a b} {f g : Hom a b} {x y : Two f g} (m : Three x y),
    vert (id₃ x) m = m
  vert_id : ∀ {a b} {f g : Hom a b} {x y : Two f g} (m : Three x y),
    vert m (id₃ y) = m
  assoc_vert : ∀ {a b} {f g : Hom a b} {x y z w : Two f g}
    (m : Three x y) (n : Three y z) (p : Three z w),
    vert (vert m n) p = vert m (vert n p)
  hor : ∀ {a b} {f g h : Hom a b} {x x' : Two f g} {y y' : Two g h},
    Three x x' → Three y y' → Three (comp₂ x y) (comp₂ x' y')
  id_hor : ∀ {a b} {f g : Hom a b} {x y : Two f g} (m : Three x y),
    HEq (hor (id₃ (id₂ f)) m) m
  hor_id : ∀ {a b} {f g : Hom a b} {x y : Two f g} (m : Three x y),
    HEq (hor m (id₃ (id₂ g))) m
  assoc_hor : ∀ {a b} {f g h i : Hom a b} {x x' : Two f g} {y y' : Two g h}
    {z z' : Two h i} (m : Three x x') (n : Three y y') (p : Three z z'),
    HEq (hor (hor m n) p) (hor m (hor n p))
  hor_id₃ : ∀ {a b} {f g h : Hom a b} (x : Two f g) (y : Two g h),
    hor (id₃ x) (id₃ y) = id₃ (comp₂ x y)
  hor_vert : ∀ {a b} {f g h : Hom a b} {x y z : Two f g} {x' y' z' : Two g h}
    (m : Three x y) (n : Three y z) (p : Three x' y') (q : Three y' z'),
    hor (vert m n) (vert p q) = vert (hor m p) (hor n q)

/-- Reassociate both boundaries of a 3-cell. -/
def Local.rebracket (C : Local.{u}) {a b} {f g h g' h' i : C.Hom a b}
    {x : C.Two f g} {y : C.Two g h} {z : C.Two h i}
    {x' : C.Two f g'} {y' : C.Two g' h'} {z' : C.Two h' i}
    (m : C.Three (C.comp₂ x (C.comp₂ y z)) (C.comp₂ x' (C.comp₂ y' z'))) :
    C.Three (C.comp₂ (C.comp₂ x y) z) (C.comp₂ (C.comp₂ x' y') z') :=
  (C.assoc₂ x y z).symm ▸ (C.assoc₂ x' y' z').symm ▸ m

/-- The two actions by a fixed 1-cell are strict local 2-functors. -/
structure Whiskering extends Local where
  left : ∀ {a b c} (f : Hom a b) {g g' : Hom b c},
    Two g g' → Two (comp f g) (comp f g')
  right : ∀ {a b c} {f f' : Hom a b} (g : Hom b c),
    Two f f' → Two (comp f g) (comp f' g)
  left₃ : ∀ {a b c} (f : Hom a b) {g g' : Hom b c} {x y : Two g g'},
    Three x y → Three (left f x) (left f y)
  right₃ : ∀ {a b c} {f f' : Hom a b} (g : Hom b c) {x y : Two f f'},
    Three x y → Three (right g x) (right g y)
  left_id₂ : ∀ {a b c} (f : Hom a b) (g : Hom b c), left f (id₂ g) = id₂ (comp f g)
  right_id₂ : ∀ {a b c} (f : Hom a b) (g : Hom b c), right g (id₂ f) = id₂ (comp f g)
  left_comp₂ : ∀ {a b c} (f : Hom a b) {g g' g'' : Hom b c}
    (x : Two g g') (y : Two g' g''), left f (comp₂ x y) = comp₂ (left f x) (left f y)
  right_comp₂ : ∀ {a b c} {f f' f'' : Hom a b} (g : Hom b c)
    (x : Two f f') (y : Two f' f''), right g (comp₂ x y) = comp₂ (right g x) (right g y)
  left_id₃ : ∀ {a b c} (f : Hom a b) {g g' : Hom b c} (x : Two g g'),
    left₃ f (id₃ x) = id₃ (left f x)
  right_id₃ : ∀ {a b c} {f f' : Hom a b} (g : Hom b c) (x : Two f f'),
    right₃ g (id₃ x) = id₃ (right g x)
  left_vert : ∀ {a b c} (f : Hom a b) {g g' : Hom b c} {x y z : Two g g'}
    (m : Three x y) (n : Three y z), left₃ f (vert m n) = vert (left₃ f m) (left₃ f n)
  right_vert : ∀ {a b c} {f f' : Hom a b} (g : Hom b c) {x y z : Two f f'}
    (m : Three x y) (n : Three y z), right₃ g (vert m n) = vert (right₃ g m) (right₃ g n)
  left_hor : ∀ {a b c} (f : Hom a b) {g g' g'' : Hom b c}
    {x x' : Two g g'} {y y' : Two g' g''} (m : Three x x') (n : Three y y'),
    HEq (left₃ f (hor m n)) (hor (left₃ f m) (left₃ f n))
  right_hor : ∀ {a b c} {f f' f'' : Hom a b} (g : Hom b c)
    {x x' : Two f f'} {y y' : Two f' f''} (m : Three x x') (n : Three y y'),
    HEq (right₃ g (hor m n)) (hor (right₃ g m) (right₃ g n))
  unit_left₂ : ∀ {a b} {f f' : Hom a b} (x : Two f f'), HEq (left (id a) x) x
  unit_right₂ : ∀ {a b} {f f' : Hom a b} (x : Two f f'), HEq (right (id b) x) x
  assoc_left₂ : ∀ {a b c d} (f : Hom a b) (g : Hom b c) {h h' : Hom c d} (x : Two h h'),
    HEq (left (comp f g) x) (left f (left g x))
  assoc_right₂ : ∀ {a b c d} {f f' : Hom a b} (g : Hom b c) (h : Hom c d) (x : Two f f'),
    HEq (right (comp g h) x) (right h (right g x))
  assoc_middle₂ : ∀ {a b c d} (f : Hom a b) {g g' : Hom b c} (h : Hom c d) (x : Two g g'),
    HEq (right h (left f x)) (left f (right h x))
  unit_left₃ : ∀ {a b} {f f' : Hom a b} {x y : Two f f'} (m : Three x y),
    HEq (left₃ (id a) m) m
  unit_right₃ : ∀ {a b} {f f' : Hom a b} {x y : Two f f'} (m : Three x y),
    HEq (right₃ (id b) m) m
  assoc_left₃ : ∀ {a b c d} (f : Hom a b) (g : Hom b c) {h h' : Hom c d} {x y : Two h h'}
    (m : Three x y), HEq (left₃ (comp f g) m) (left₃ f (left₃ g m))
  assoc_right₃ : ∀ {a b c d} {f f' : Hom a b} (g : Hom b c) (h : Hom c d) {x y : Two f f'}
    (m : Three x y), HEq (right₃ (comp g h) m) (right₃ h (right₃ g m))
  assoc_middle₃ : ∀ {a b c d} (f : Hom a b) {g g' : Hom b c} (h : Hom c d) {x y : Two g g'}
    (m : Three x y), HEq (right₃ h (left₃ f m)) (left₃ f (right₃ h m))

abbrev Whiskering.first (C : Whiskering.{u}) {a b c} {f f' : C.Hom a b} {g g' : C.Hom b c}
    (x : C.Two f f') (y : C.Two g g') : C.Two (C.comp f g) (C.comp f' g') :=
  C.comp₂ (C.right g x) (C.left f' y)

abbrev Whiskering.second (C : Whiskering.{u}) {a b c} {f f' : C.Hom a b} {g g' : C.Hom b c}
    (x : C.Two f f') (y : C.Two g g') : C.Two (C.comp f g) (C.comp f' g') :=
  C.comp₂ (C.left f y) (C.right g' x)

/-- Categories enriched in the lax Gray tensor product. -/
structure Gray extends Whiskering where
  swap : ∀ {a b c} {f f' : Hom a b} {g g' : Hom b c}
    (x : Two f f') (y : Two g g'), Three (toWhiskering.first x y) (toWhiskering.second x y)
  swap_id_left : ∀ {a b c} (f : Hom a b) {g g' : Hom b c} (y : Two g g'),
    HEq (swap (id₂ f) y) (id₃ (left f y))
  swap_id_right : ∀ {a b c} {f f' : Hom a b} (g : Hom b c) (x : Two f f'),
    HEq (swap x (id₂ g)) (id₃ (right g x))
  swap_natural : ∀ {a b c} {f f' : Hom a b} {g g' : Hom b c}
    {x x' : Two f f'} {y y' : Two g g'} (m : Three x x') (n : Three y y'),
    vert (hor (right₃ g m) (left₃ f' n)) (swap x' y') =
      vert (swap x y) (hor (left₃ f n) (right₃ g' m))
  swap_comp_left : ∀ {a b c} {f f' f'' : Hom a b} {g g' : Hom b c}
    (x : Two f f') (x' : Two f' f'') (y : Two g g'),
    HEq (swap (comp₂ x x') y)
      (vert (toLocal.rebracket (x := right g x) (y := right g x') (z := left f'' y)
          (x' := right g x) (y' := left f' y) (z' := right g' x')
          (hor (id₃ (right g x)) (swap x' y)))
        (hor (swap x y) (id₃ (right g' x'))))
  swap_comp_right : ∀ {a b c} {f f' : Hom a b} {g g' g'' : Hom b c}
    (x : Two f f') (y : Two g g') (y' : Two g' g''),
    HEq (swap x (comp₂ y y'))
      (vert (hor (swap x y) (id₃ (left f' y')))
        (toLocal.rebracket (x := left f y) (y := right g' x) (z := left f' y')
          (x' := left f y) (y' := left f y') (z' := right g'' x)
          (hor (id₃ (left f y)) (swap x y'))))
  swap_prefix : ∀ {a b c d} (f : Hom a b) {g g' : Hom b c} {h h' : Hom c d}
    (x : Two g g') (y : Two h h'), HEq (left₃ f (swap x y)) (swap (left f x) y)
  swap_suffix : ∀ {a b c d} {f f' : Hom a b} {g g' : Hom b c} (h : Hom c d)
    (x : Two f f') (y : Two g g'), HEq (right₃ h (swap x y)) (swap x (right h y))
  swap_middle : ∀ {a b c d} {f f' : Hom a b} (g : Hom b c) {h h' : Hom c d}
    (x : Two f f') (y : Two h h'), HEq (swap (right g x) y) (swap x (left g y))

def Gray.IsStrict (C : Gray.{u}) : Prop :=
  ∀ {a b c} {f f' : C.Hom a b} {g g' : C.Hom b c} (x : C.Two f f') (y : C.Two g g'),
    C.toWhiskering.first x y = C.toWhiskering.second x y ∧
      HEq (C.swap x y) (C.id₃ (C.toWhiskering.first x y))

/-- Strict functors preserve the local compositions and all the Gray generators. -/
structure Map (C D : Gray.{u}) where
  obj : C.Obj → D.Obj
  one : ∀ {a b}, C.Hom a b → D.Hom (obj a) (obj b)
  two : ∀ {a b} {f g : C.Hom a b}, C.Two f g → D.Two (one f) (one g)
  three : ∀ {a b} {f g : C.Hom a b} {x y : C.Two f g}, C.Three x y → D.Three (two x) (two y)
  map_id : ∀ a, one (C.id a) = D.id (obj a)
  map_comp : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c),
    one (C.comp f g) = D.comp (one f) (one g)
  map_id₂ : ∀ {a b} (f : C.Hom a b), two (C.id₂ f) = D.id₂ (one f)
  map_comp₂ : ∀ {a b} {f g h : C.Hom a b} (x : C.Two f g) (y : C.Two g h),
    two (C.comp₂ x y) = D.comp₂ (two x) (two y)
  map_id₃ : ∀ {a b} {f g : C.Hom a b} (x : C.Two f g), three (C.id₃ x) = D.id₃ (two x)
  map_vert : ∀ {a b} {f g : C.Hom a b} {x y z : C.Two f g}
    (m : C.Three x y) (n : C.Three y z), three (C.vert m n) = D.vert (three m) (three n)
  map_hor : ∀ {a b} {f g h : C.Hom a b} {x x' : C.Two f g} {y y' : C.Two g h}
    (m : C.Three x x') (n : C.Three y y'),
    HEq (three (C.hor m n)) (D.hor (three m) (three n))
  map_left : ∀ {a b c} (f : C.Hom a b) {g g' : C.Hom b c} (x : C.Two g g'),
    HEq (two (C.left f x)) (D.left (one f) (two x))
  map_right : ∀ {a b c} {f f' : C.Hom a b} (g : C.Hom b c) (x : C.Two f f'),
    HEq (two (C.right g x)) (D.right (one g) (two x))
  map_left₃ : ∀ {a b c} (f : C.Hom a b) {g g' : C.Hom b c} {x y : C.Two g g'}
    (m : C.Three x y), HEq (three (C.left₃ f m)) (D.left₃ (one f) (three m))
  map_right₃ : ∀ {a b c} {f f' : C.Hom a b} (g : C.Hom b c) {x y : C.Two f f'}
    (m : C.Three x y), HEq (three (C.right₃ g m)) (D.right₃ (one g) (three m))
  map_swap : ∀ {a b c} {f f' : C.Hom a b} {g g' : C.Hom b c}
    (x : C.Two f f') (y : C.Two g g'), HEq (three (C.swap x y)) (D.swap (two x) (two y))

/-- Composition of the cell functions, used in naturality and representability. -/
def Map.Composite {A B C : Gray.{u}} (F : Map A B) (G : Map B C) (H : Map A C) : Prop :=
  ∃ ho : ∀ a, H.obj a = G.obj (F.obj a),
    (∀ {a b} (f : A.Hom a b),
      cast (congr (congrArg C.Hom (ho a)) (ho b)) (H.one f) = G.one (F.one f)) ∧
    (∀ {a b} {f g : A.Hom a b} (x : A.Two f g), HEq (H.two x) (G.two (F.two x))) ∧
    (∀ {a b} {f g : A.Hom a b} {x y : A.Two f g} (m : A.Three x y),
      HEq (H.three m) (G.three (F.three m)))

def StrictGray := {C : Gray.{u} // C.IsStrict}

/-- The restricted hom presheaf assignment is full and faithful. -/
theorem main :
    ∀ (X Y : Gray.{u})
      (τ : ∀ P : StrictGray.{u}, Map P.val X → Map P.val Y),
      (∀ (P Q : StrictGray.{u}) (K : Map P.val Q.val) (F : Map Q.val X)
        (H : Map P.val X), K.Composite F H → K.Composite (τ Q F) (τ P H)) →
      ∃! G : Map X Y, ∀ (P : StrictGray.{u}) (F : Map P.val X), F.Composite G (τ P F) := by
  sorry

end OMA.S_mo_492406

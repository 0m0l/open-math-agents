import Mathlib.Logic.Equiv.Defs

/-!
# Problem mo-352843: Promonoidal Categories as S-Algebras

Source: https://mathoverflow.net/questions/352843/promonoidal-categories-as-s-algebras

Let `S : Cat → Cat` be the free strict monoidal category 2-monad (`catList`) and `S̄ : Prof → Prof`
its canonical lifting (`profList`) to the monoidal bicategory of small categories and profunctors.
1. Every **pseudo** `S̄`-algebra in `Prof` (whose unit and multiplication 2-cells are invertible)
   induces a promonoidal category, and every pseudo `S̄`-algebra morphism induces a strong
   promonoidal profunctor.
2. For any two promonoidal categories `M_A, M_B` and any profunctor `p : A ⇸ B`, lax (resp. strong)
   promonoidal profunctor structures on `p` are in canonical bijection (`Equiv`) with lax (resp.
   strong) monoidal structures on the induced Day convolution functor `p̂ : Psh A → Psh B`.
3. Negative separation witness (answering why lax `S̄`-algebras are only multicategories): the
   odd-arity operad on `catUnit` is a lax `S̄`-algebra (even with invertible unit) that admits no
   pseudo `S̄`-algebra structure.
4. Positive non-degenerate witness: the `ℤ/2ℤ` (`xor`) pseudo `S̄`-algebra on `catDisc Bool` and
   the non-representable augmentation profunctor `augProf : catDisc Bool ⇸ catUnit` carrying a
   pseudo `S̄`-algebra morphism structure, hence a strong promonoidal and strong Day-monoidal
   structure.
-/

namespace OMA.S_mo_352843

/-- A small category (objects and morphisms in `Type`). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- The terminal small category `1`. -/
def catUnit : SmallCat where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The discrete small category on a type `α`. -/
def catDisc (α : Type) : SmallCat where
  Obj := α
  Hom x y := PLift (x = y)
  id _ := PLift.up rfl
  comp f g := PLift.up (f.down.trans g.down)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The product of two small categories. -/
def catProd (A B : SmallCat) : SmallCat where
  Obj := A.Obj × B.Obj
  Hom x y := A.Hom x.1 y.1 × B.Hom x.2 y.2
  id x := (A.id x.1, B.id x.2)
  comp f g := (A.comp f.1 g.1, B.comp f.2 g.2)
  id_comp f := Prod.ext (A.id_comp f.1) (B.id_comp f.2)
  comp_id f := Prod.ext (A.comp_id f.1) (B.comp_id f.2)
  comp_assoc f g h := Prod.ext (A.comp_assoc f.1 g.1 h.1) (B.comp_assoc f.2 g.2 h.2)

/-- Morphisms in the free strict monoidal category `S(A)`. -/
inductive ListHom (A : SmallCat) : List A.Obj → List A.Obj → Type where
  | nil : ListHom A [] []
  | cons : ∀ {x y xs ys}, A.Hom x y → ListHom A xs ys → ListHom A (x :: xs) (y :: ys)

def ListHom.id (A : SmallCat) : ∀ xs : List A.Obj, ListHom A xs xs
  | [] => .nil
  | x :: xs => .cons (A.id x) (ListHom.id A xs)

def ListHom.comp {A : SmallCat} :
    ∀ {xs ys zs}, ListHom A xs ys → ListHom A ys zs → ListHom A xs zs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons f fs, .cons g gs => .cons (A.comp f g) (ListHom.comp fs gs)

def listHomCompAssoc {A : SmallCat} :
    ∀ {ws xs ys zs} (f : ListHom A ws xs) (g : ListHom A xs ys) (h : ListHom A ys zs),
      PLift (ListHom.comp (ListHom.comp f g) h = ListHom.comp f (ListHom.comp g h))
  | _, _, _, _, .nil, .nil, .nil => PLift.up rfl
  | _, _, _, _, .cons f fs, .cons g gs, .cons h hs =>
      PLift.up (congrArg₂ ListHom.cons (A.comp_assoc f g h) (listHomCompAssoc fs gs hs).down)

/-- The free strict monoidal category `S(A)` on a small category `A`. -/
def catList (A : SmallCat) : SmallCat where
  Obj := List A.Obj
  Hom := ListHom A
  id := ListHom.id A
  comp := ListHom.comp
  id_comp f := by
    induction f with
    | nil => rfl
    | cons f fs ih => simp only [ListHom.id, ListHom.comp, A.id_comp, ih]
  comp_id f := by
    induction f with
    | nil => rfl
    | cons f fs ih => simp only [ListHom.id, ListHom.comp, A.comp_id, ih]
  comp_assoc f g h := (listHomCompAssoc f g h).down

def ListHom.append {A : SmallCat} :
    ∀ {xs₁ ys₁ xs₂ ys₂}, ListHom A xs₁ ys₁ → ListHom A xs₂ ys₂ →
      ListHom A (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | _, _, _, _, .nil, g => g
  | _, _, _, _, .cons f fs, g => .cons f (ListHom.append fs g)

def ListHom.flatten {A : SmallCat} :
    ∀ {xss yss : List (List A.Obj)}, ListHom (catList A) xss yss →
      ListHom A xss.flatten yss.flatten
  | _, _, .nil => .nil
  | _, _, .cons f fs => ListHom.append f (ListHom.flatten fs)

def listHomAppendId (A : SmallCat) :
    ∀ (xs ys : List A.Obj),
      PLift (ListHom.append (ListHom.id A xs) (ListHom.id A ys) = ListHom.id A (xs ++ ys))
  | [], _ => PLift.up rfl
  | x :: xs, ys => PLift.up (congrArg (ListHom.cons (A.id x)) (listHomAppendId A xs ys).down)

def listHomFlattenId (A : SmallCat) :
    ∀ (xss : List (List A.Obj)),
      PLift (ListHom.flatten (ListHom.id (catList A) xss) = ListHom.id A xss.flatten)
  | [] => PLift.up rfl
  | xs :: xss => PLift.up (by
      show ListHom.append (ListHom.id A xs) (ListHom.flatten (ListHom.id (catList A) xss)) =
        ListHom.id A (xs ++ xss.flatten)
      rw [(listHomFlattenId A xss).down]
      exact (listHomAppendId A xs xss.flatten).down)

def listHomAppendComp {A : SmallCat} :
    ∀ {u₁ v₁ w₁ u₂ v₂ w₂ : List A.Obj}
      (a₁ : ListHom A u₁ v₁) (b₁ : ListHom A v₁ w₁)
      (a₂ : ListHom A u₂ v₂) (b₂ : ListHom A v₂ w₂),
      PLift (ListHom.append (ListHom.comp a₁ b₁) (ListHom.comp a₂ b₂) =
        ListHom.comp (ListHom.append a₁ a₂) (ListHom.append b₁ b₂))
  | _, _, _, _, _, _, .nil, .nil, _, _ => PLift.up rfl
  | _, _, _, _, _, _, .cons x₁ xs₁, .cons y₁ ys₁, a₂, b₂ =>
      PLift.up (congrArg (ListHom.cons (A.comp x₁ y₁)) (listHomAppendComp xs₁ ys₁ a₂ b₂).down)

def listHomFlattenComp {A : SmallCat} :
    ∀ {xss yss zss : List (List A.Obj)}
      (f : ListHom (catList A) xss yss) (g : ListHom (catList A) yss zss),
      PLift (ListHom.flatten (ListHom.comp f g) =
        ListHom.comp (ListHom.flatten f) (ListHom.flatten g))
  | _, _, _, .nil, .nil => PLift.up rfl
  | _, _, _, .cons f₁ fs, .cons g₁ gs => PLift.up (by
      show ListHom.append (ListHom.comp f₁ g₁) (ListHom.flatten (ListHom.comp fs gs)) =
        ListHom.comp (ListHom.append f₁ (ListHom.flatten fs)) (ListHom.append g₁ (ListHom.flatten gs))
      rw [(listHomFlattenComp fs gs).down]
      exact (listHomAppendComp f₁ g₁ (ListHom.flatten fs) (ListHom.flatten gs)).down)

/-- A profunctor `A ⇸ B`, i.e., a functor `Bᵒᵖ × A → Type`. -/
structure Prof (A B : SmallCat) where
  rel : B.Obj → A.Obj → Type
  lmap : ∀ {b b' a}, B.Hom b' b → rel b a → rel b' a
  rmap : ∀ {b a a'}, A.Hom a a' → rel b a → rel b a'
  lmap_id : ∀ {b a} (x : rel b a), lmap (B.id b) x = x
  rmap_id : ∀ {b a} (x : rel b a), rmap (A.id a) x = x
  lmap_comp : ∀ {b'' b' b a} (g : B.Hom b'' b') (f : B.Hom b' b) (x : rel b a),
    lmap (B.comp g f) x = lmap g (lmap f x)
  rmap_comp : ∀ {b a a' a''} (f : A.Hom a a') (g : A.Hom a' a'') (x : rel b a),
    rmap (A.comp f g) x = rmap g (rmap f x)
  lmap_rmap : ∀ {b' b a a'} (g : B.Hom b' b) (f : A.Hom a a') (x : rel b a),
    lmap g (rmap f x) = rmap f (lmap g x)

/-- A 2-cell (natural transformation) between profunctors `P, Q : A ⇸ B`. -/
structure ProfHom {A B : SmallCat} (P Q : Prof A B) where
  app : ∀ b a, P.rel b a → Q.rel b a
  nat_l : ∀ {b' b a} (g : B.Hom b' b) (x : P.rel b a),
    app b' a (P.lmap g x) = Q.lmap g (app b a x)
  nat_r : ∀ {b a a'} (f : A.Hom a a') (x : P.rel b a),
    app b a' (P.rmap f x) = Q.rmap f (app b a x)

/-- An invertible 2-cell (natural isomorphism) between profunctors `P, Q : A ⇸ B`. -/
structure ProfIso {A B : SmallCat} (P Q : Prof A B) where
  toHom : ProfHom P Q
  invHom : ProfHom Q P
  left_inv : ∀ b a x, invHom.app b a (toHom.app b a x) = x
  right_inv : ∀ b a y, toHom.app b a (invHom.app b a y) = y

/-- The identity profunctor `A ⇸ A`, given by `Hom_A`. -/
def profId (A : SmallCat) : Prof A A where
  rel b a := A.Hom b a
  lmap g f := A.comp g f
  rmap f g := A.comp g f
  lmap_id f := A.id_comp f
  rmap_id f := A.comp_id f
  lmap_comp g f h := A.comp_assoc g f h
  rmap_comp f g h := (A.comp_assoc h f g).symm
  lmap_rmap g f h := (A.comp_assoc g h f).symm

/-- Raw coend relation for profunctor composition `Q ∘ P`. -/
inductive CompRel {A B C : SmallCat} (Q : Prof B C) (P : Prof A B) (c : C.Obj) (a : A.Obj) :
    (Sigma fun b : B.Obj => Q.rel c b × P.rel b a) →
    (Sigma fun b : B.Obj => Q.rel c b × P.rel b a) → Prop where
  | step : ∀ {b b' : B.Obj} (f : B.Hom b b') (q : Q.rel c b) (p : P.rel b' a),
      CompRel Q P c a ⟨b, q, P.lmap f p⟩ ⟨b', Q.rmap f q, p⟩

/-- Composition of profunctors `Q ∘ P : A ⇸ C` via the coend quotient `∫ᵇ Q(c, b) × P(b, a)`. -/
def profComp {A B C : SmallCat} (Q : Prof B C) (P : Prof A B) : Prof A C where
  rel c a := Quot (CompRel Q P c a)
  lmap g := Quot.lift (fun s => Quot.mk _ ⟨s.1, Q.lmap g s.2.1, s.2.2⟩) (by
    intro _ _ h
    cases h with
    | step f q p =>
      dsimp only
      rw [Q.lmap_rmap g f q]
      exact Quot.sound (CompRel.step f (Q.lmap g q) p))
  rmap f := Quot.lift (fun s => Quot.mk _ ⟨s.1, s.2.1, P.rmap f s.2.2⟩) (by
    intro _ _ h
    cases h with
    | step hB q p =>
      dsimp only
      rw [← P.lmap_rmap hB f p]
      exact Quot.sound (CompRel.step hB q (P.rmap f p)))
  lmap_id {b a} x := by
    revert x
    exact Quot.ind (fun s => show Quot.mk (CompRel Q P b a) ⟨s.1, Q.lmap (C.id b) s.2.1, s.2.2⟩ =
      Quot.mk (CompRel Q P b a) s by rw [Q.lmap_id])
  rmap_id {b a} x := by
    revert x
    exact Quot.ind (fun s => show Quot.mk (CompRel Q P b a) ⟨s.1, s.2.1, P.rmap (A.id a) s.2.2⟩ =
      Quot.mk (CompRel Q P b a) s by rw [P.rmap_id])
  lmap_comp {b'' b' b a} g f x := by
    revert x
    exact Quot.ind (fun s =>
      show Quot.mk (CompRel Q P b'' a) ⟨s.1, Q.lmap (C.comp g f) s.2.1, s.2.2⟩ =
        Quot.mk (CompRel Q P b'' a) ⟨s.1, Q.lmap g (Q.lmap f s.2.1), s.2.2⟩ by rw [Q.lmap_comp])
  rmap_comp {b a a' a''} f g x := by
    revert x
    exact Quot.ind (fun s =>
      show Quot.mk (CompRel Q P b a'') ⟨s.1, s.2.1, P.rmap (A.comp f g) s.2.2⟩ =
        Quot.mk (CompRel Q P b a'') ⟨s.1, s.2.1, P.rmap g (P.rmap f s.2.2)⟩ by rw [P.rmap_comp])
  lmap_rmap _ _ x := by
    revert x
    exact Quot.ind (fun _ => rfl)

/-- Constructor for elements of `(profComp Q P).rel c a`. -/
abbrev profCompMk {A B C : SmallCat} {Q : Prof B C} {P : Prof A B}
    {c : C.Obj} {a : A.Obj} (b : B.Obj) (q : Q.rel c b) (p : P.rel b a) :
    Quot (CompRel Q P c a) :=
  Quot.mk (CompRel Q P c a) ⟨b, q, p⟩

/-- Eliminator out of `(profComp Q P).rel c a`. -/
def profCompLift {A B C : SmallCat} {Q : Prof B C} {P : Prof A B}
    {c : C.Obj} {a : A.Obj} {β : Type}
    (f : (b : B.Obj) → Q.rel c b → P.rel b a → β)
    (h : ∀ {b b' : B.Obj} (k : B.Hom b b') (q : Q.rel c b) (p : P.rel b' a),
      f b q (P.lmap k p) = f b' (Q.rmap k q) p) :
    Quot (CompRel Q P c a) → β :=
  Quot.lift (fun s => f s.1 s.2.1 s.2.2) (by
    intro _ _ hr
    cases hr with
    | step k q p => exact h k q p)

/-- Product of two profunctors `P₁ × P₂ : A₁ × A₂ ⇸ B₁ × B₂`. -/
def profProd {A₁ B₁ A₂ B₂ : SmallCat} (P₁ : Prof A₁ B₁) (P₂ : Prof A₂ B₂) :
    Prof (catProd A₁ A₂) (catProd B₁ B₂) where
  rel b a := P₁.rel b.1 a.1 × P₂.rel b.2 a.2
  lmap g x := (P₁.lmap g.1 x.1, P₂.lmap g.2 x.2)
  rmap f x := (P₁.rmap f.1 x.1, P₂.rmap f.2 x.2)
  lmap_id x := Prod.ext (P₁.lmap_id x.1) (P₂.lmap_id x.2)
  rmap_id x := Prod.ext (P₁.rmap_id x.1) (P₂.rmap_id x.2)
  lmap_comp g f x := Prod.ext (P₁.lmap_comp g.1 f.1 x.1) (P₂.lmap_comp g.2 f.2 x.2)
  rmap_comp f g x := Prod.ext (P₁.rmap_comp f.1 g.1 x.1) (P₂.rmap_comp f.2 g.2 x.2)
  lmap_rmap g f x := Prod.ext (P₁.lmap_rmap g.1 f.1 x.1) (P₂.lmap_rmap g.2 f.2 x.2)

/-- Reassociate the domain of a profunctor `(A × B) × C ⇸ D` to `A × (B × C) ⇸ D`. -/
def profReassoc {A B C D : SmallCat} (Q : Prof (catProd (catProd A B) C) D) :
    Prof (catProd A (catProd B C)) D where
  rel d a := Q.rel d ((a.1, a.2.1), a.2.2)
  lmap g x := Q.lmap g x
  rmap {_ a a'} f x := Q.rmap (a := ((a.1, a.2.1), a.2.2)) (a' := ((a'.1, a'.2.1), a'.2.2)) ((f.1, f.2.1), f.2.2) x
  lmap_id x := Q.lmap_id x
  rmap_id x := Q.rmap_id x
  lmap_comp g f x := Q.lmap_comp g f x
  rmap_comp {_ a a' a''} f g x :=
    Q.rmap_comp (a := ((a.1, a.2.1), a.2.2)) (a' := ((a'.1, a'.2.1), a'.2.2)) (a'' := ((a''.1, a''.2.1), a''.2.2))
      ((f.1, f.2.1), f.2.2) ((g.1, g.2.1), g.2.2) x
  lmap_rmap {_ _ a a'} g f x :=
    Q.lmap_rmap (a := ((a.1, a.2.1), a.2.2)) (a' := ((a'.1, a'.2.1), a'.2.2)) g ((f.1, f.2.1), f.2.2) x

/-- Identity profunctor reindexed along `1 × A ≅ A`. -/
def profIdLUnit (A : SmallCat) : Prof (catProd catUnit A) A where
  rel b a := A.Hom b a.2
  lmap g f := A.comp g f
  rmap f g := A.comp g f.2
  lmap_id f := A.id_comp f
  rmap_id f := A.comp_id f
  lmap_comp g f h := A.comp_assoc g f h
  rmap_comp f g h := (A.comp_assoc h f.2 g.2).symm
  lmap_rmap g f h := (A.comp_assoc g h f.2).symm

/-- Identity profunctor reindexed along `A × 1 ≅ A`. -/
def profIdRUnit (A : SmallCat) : Prof (catProd A catUnit) A where
  rel b a := A.Hom b a.1
  lmap g f := A.comp g f
  rmap f g := A.comp g f.1
  lmap_id f := A.id_comp f
  rmap_id f := A.comp_id f
  lmap_comp g f h := A.comp_assoc g f h
  rmap_comp f g h := (A.comp_assoc h f.1 g.1).symm
  lmap_rmap g f h := (A.comp_assoc g h f.1).symm

/-- The canonical lifting `S̄(P) : S(A) ⇸ S(B)` of a profunctor `P : A ⇸ B`. -/
inductive ListRel {A B : SmallCat} (P : Prof A B) : List B.Obj → List A.Obj → Type where
  | nil : ListRel P [] []
  | cons : ∀ {b a bs as}, P.rel b a → ListRel P bs as → ListRel P (b :: bs) (a :: as)

def ListRel.lmap {A B : SmallCat} {P : Prof A B} :
    ∀ {bs' bs as}, ListHom B bs' bs → ListRel P bs as → ListRel P bs' as
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons g gs, .cons x xs => .cons (P.lmap g x) (ListRel.lmap gs xs)

def ListRel.rmap {A B : SmallCat} {P : Prof A B} :
    ∀ {bs as as'}, ListHom A as as' → ListRel P bs as → ListRel P bs as'
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons f fs, .cons x xs => .cons (P.rmap f x) (ListRel.rmap fs xs)

def listRelLmapId {A B : SmallCat} {P : Prof A B} :
    ∀ {bs as} (x : ListRel P bs as), PLift (ListRel.lmap (ListHom.id B bs) x = x)
  | _, _, .nil => PLift.up rfl
  | _, _, .cons x xs => PLift.up (congrArg₂ ListRel.cons (P.lmap_id x) (listRelLmapId xs).down)

def listRelRmapId {A B : SmallCat} {P : Prof A B} :
    ∀ {bs as} (x : ListRel P bs as), PLift (ListRel.rmap (ListHom.id A as) x = x)
  | _, _, .nil => PLift.up rfl
  | _, _, .cons x xs => PLift.up (congrArg₂ ListRel.cons (P.rmap_id x) (listRelRmapId xs).down)

def listRelLmapComp {A B : SmallCat} {P : Prof A B} :
    ∀ {bs'' bs' bs as} (g : ListHom B bs'' bs') (f : ListHom B bs' bs) (x : ListRel P bs as),
      PLift (ListRel.lmap (ListHom.comp g f) x = ListRel.lmap g (ListRel.lmap f x))
  | _, _, _, _, .nil, .nil, .nil => PLift.up rfl
  | _, _, _, _, .cons g gs, .cons f fs, .cons x xs =>
      PLift.up (congrArg₂ ListRel.cons (P.lmap_comp g f x) (listRelLmapComp gs fs xs).down)

def listRelRmapComp {A B : SmallCat} {P : Prof A B} :
    ∀ {bs as as' as''} (f : ListHom A as as') (g : ListHom A as' as'') (x : ListRel P bs as),
      PLift (ListRel.rmap (ListHom.comp f g) x = ListRel.rmap g (ListRel.rmap f x))
  | _, _, _, _, .nil, .nil, .nil => PLift.up rfl
  | _, _, _, _, .cons f fs, .cons g gs, .cons x xs =>
      PLift.up (congrArg₂ ListRel.cons (P.rmap_comp f g x) (listRelRmapComp fs gs xs).down)

def listRelLmapRmap {A B : SmallCat} {P : Prof A B} :
    ∀ {bs' bs as as'} (g : ListHom B bs' bs) (f : ListHom A as as') (x : ListRel P bs as),
      PLift (ListRel.lmap g (ListRel.rmap f x) = ListRel.rmap f (ListRel.lmap g x))
  | _, _, _, _, .nil, .nil, .nil => PLift.up rfl
  | _, _, _, _, .cons g gs, .cons f fs, .cons x xs =>
      PLift.up (congrArg₂ ListRel.cons (P.lmap_rmap g f x) (listRelLmapRmap gs fs xs).down)

def profList {A B : SmallCat} (P : Prof A B) : Prof (catList A) (catList B) where
  rel := ListRel P
  lmap := ListRel.lmap
  rmap := ListRel.rmap
  lmap_id x := (listRelLmapId x).down
  rmap_id x := (listRelRmapId x).down
  lmap_comp g f x := (listRelLmapComp g f x).down
  rmap_comp f g x := (listRelRmapComp f g x).down
  lmap_rmap g f x := (listRelLmapRmap g f x).down

/-- Restrict `α : S(A) ⇸ A` along the unit `η_A : A → S(A)` (`a ↦ [a]`). -/
def restrictEta {A : SmallCat} (α : Prof (catList A) A) : Prof A A where
  rel b a := α.rel b [a]
  lmap g x := α.lmap g x
  rmap f x := α.rmap (.cons f .nil) x
  lmap_id x := α.lmap_id x
  rmap_id x := α.rmap_id x
  lmap_comp g f x := α.lmap_comp g f x
  rmap_comp f g x := α.rmap_comp (.cons f .nil) (.cons g .nil) x
  lmap_rmap g f x := α.lmap_rmap g (.cons f .nil) x

/-- Restrict `α : S(A) ⇸ A` along the multiplication `μ_A : S(S(A)) → S(A)` (`flatten`). -/
def restrictMu {A : SmallCat} (α : Prof (catList A) A) : Prof (catList (catList A)) A where
  rel b xss := α.rel b xss.flatten
  lmap g x := α.lmap g x
  rmap f x := α.rmap (ListHom.flatten f) x
  lmap_id x := α.lmap_id x
  rmap_id {b xss} x := by
    change α.rmap (ListHom.flatten (ListHom.id (catList A) xss)) x = x
    rw [(listHomFlattenId A xss).down]
    exact α.rmap_id x
  lmap_comp g f x := α.lmap_comp g f x
  rmap_comp f g x := by
    change α.rmap (ListHom.flatten (ListHom.comp f g)) x =
      α.rmap (ListHom.flatten g) (α.rmap (ListHom.flatten f) x)
    rw [(listHomFlattenComp f g).down]
    exact α.rmap_comp (ListHom.flatten f) (ListHom.flatten g) x
  lmap_rmap g f x := α.lmap_rmap g (ListHom.flatten f) x

/-- Helper building the list of unary identity multimorphisms `ListRel act xs (xs.map ([·]))`. -/
def mkListRelUnit {A : SmallCat} (act : Prof (catList A) A)
    (unit : ProfHom (profId A) (restrictEta act)) :
    ∀ (xs : List A.Obj), ListRel act xs (xs.map (fun a => [a]))
  | [] => .nil
  | a :: rest => .cons (unit.app a a (A.id a)) (mkListRelUnit act unit rest)

def flattenMapSingleton {α : Type} : ∀ xs : List α, PLift ((xs.map (fun a => [a])).flatten = xs)
  | [] => PLift.up rfl
  | a :: tl => PLift.up (congrArg (List.cons a) (flattenMapSingleton tl).down)

/-- A lax `S̄`-algebra in `Prof` (= a multicategory / colored operad over `A`). -/
structure LaxSAlg (A : SmallCat) where
  act : Prof (catList A) A
  unit : ProfHom (profId A) (restrictEta act)
  mul : ProfHom (profComp act (profList act)) (restrictMu act)
  unit_left : ∀ (b : A.Obj) (as : List A.Obj) (x : act.rel b as),
    mul.app b [as] (profCompMk [b] (unit.app b b (A.id b)) (.cons x .nil)) =
      cast (congrArg (act.rel b) (List.append_nil as).symm) x
  unit_right : ∀ (b : A.Obj) (as : List A.Obj) (x : act.rel b as),
    mul.app b (as.map (fun a => [a]))
      (profCompMk as x (mkListRelUnit act unit as)) =
      cast (congrArg (act.rel b) (flattenMapSingleton as).down.symm) x

/-- A pseudo `S̄`-algebra in `Prof`: a lax `S̄`-algebra whose unit and multiplication 2-cells are
invertible (equivalently, a promonoidal category). -/
structure PseudoSAlg (A : SmallCat) extends LaxSAlg A where
  unitInv : ProfHom (restrictEta act) (profId A)
  unit_left_inv : ∀ b a f, unitInv.app b a (unit.app b a f) = f
  unit_right_inv : ∀ b a x, unit.app b a (unitInv.app b a x) = x
  mulInv : ProfHom (restrictMu act) (profComp act (profList act))
  mul_left_inv : ∀ b xss y, mulInv.app b xss (mul.app b xss y) = y
  mul_right_inv : ∀ b xss x, mul.app b xss (mulInv.app b xss x) = x

/-- A pseudo `S̄`-algebra morphism on a profunctor `p : A ⇸ B`. -/
structure PseudoSAlgMor {A B : SmallCat} (α : PseudoSAlg A) (β : PseudoSAlg B) (p : Prof A B) where
  phi : ProfIso (profComp β.act (profList p)) (profComp p α.act)

/-- A promonoidal category on `A` (pseudomonoid in `Prof`). -/
structure PromonoidalCat (A : SmallCat) where
  J : Prof catUnit A
  P : Prof (catProd A A) A
  assoc : ProfIso
    (profReassoc (profComp P (profProd P (profId A))))
    (profComp P (profProd (profId A) P))
  lunit : ProfIso (profComp P (profProd J (profId A))) (profIdLUnit A)
  runit : ProfIso (profComp P (profProd (profId A) J)) (profIdRUnit A)

/-- Presheaves on `A` as profunctors `1 ⇸ A`. -/
abbrev Psh (A : SmallCat) : Type 1 := Prof catUnit A

/-- External product of two presheaves `F, G : Psh A` as a profunctor `1 ⇸ A × A`. -/
def pshProd {A : SmallCat} (F G : Psh A) : Prof catUnit (catProd A A) where
  rel a u := F.rel a.1 u × G.rel a.2 u
  lmap g x := (F.lmap g.1 x.1, G.lmap g.2 x.2)
  rmap _ x := x
  lmap_id x := Prod.ext (F.lmap_id x.1) (G.lmap_id x.2)
  rmap_id _ := rfl
  lmap_comp g f x := Prod.ext (F.lmap_comp g.1 f.1 x.1) (G.lmap_comp g.2 f.2 x.2)
  rmap_comp _ _ _ := rfl
  lmap_rmap _ _ _ := rfl

/-- Day convolution tensor product of two presheaves on a promonoidal category `(A, M)`. -/
abbrev dayTensor {A : SmallCat} (M : PromonoidalCat A) (F G : Psh A) : Psh A :=
  profComp M.P (pshProd F G)

/-- Left Kan extension `p̂ : Psh A → Psh B` induced by a profunctor `p : A ⇸ B`. -/
abbrev pshMap {A B : SmallCat} (p : Prof A B) (F : Psh A) : Psh B :=
  profComp p F

/-- Action of `dayTensor` on presheaf morphisms. -/
def dayTensorMap {A : SmallCat} (M : PromonoidalCat A) {F₁ F₂ G₁ G₂ : Psh A}
    (α : ProfHom F₁ F₂) (β : ProfHom G₁ G₂) :
    ProfHom (dayTensor M F₁ G₁) (dayTensor M F₂ G₂) where
  app b u :=
    profCompLift
      (fun a q fg => profCompMk a q (α.app a.1 u fg.1, β.app a.2 u fg.2))
      (fun {a a'} f q fg => by
        change profCompMk (P := pshProd F₂ G₂) a q (α.app a.1 u (F₁.lmap f.1 fg.1), β.app a.2 u (G₁.lmap f.2 fg.2)) =
          profCompMk (P := pshProd F₂ G₂) a' (M.P.rmap f q) (α.app a'.1 u fg.1, β.app a'.2 u fg.2)
        rw [α.nat_l f.1 fg.1, β.nat_l f.2 fg.2]
        exact Quot.sound (CompRel.step (P := pshProd F₂ G₂) f q (α.app a'.1 u fg.1, β.app a'.2 u fg.2)))
  nat_l g x := by
    revert x
    exact Quot.ind (fun _ => rfl)
  nat_r f x := by
    revert x
    exact Quot.ind (fun _ => rfl)

/-- Action of `pshMap` on presheaf morphisms. -/
def pshMapHom {A B : SmallCat} (p : Prof A B) {F G : Psh A} (α : ProfHom F G) :
    ProfHom (pshMap p F) (pshMap p G) where
  app b u :=
    profCompLift
      (fun a q x => profCompMk a q (α.app a u x))
      (fun {a a'} f q x => by
        rw [α.nat_l f x]
        exact Quot.sound (CompRel.step (P := G) f q (α.app a' u x)))
  nat_l g x := by
    revert x
    exact Quot.ind (fun _ => rfl)
  nat_r f x := by
    revert x
    exact Quot.ind (fun s => by
      change profCompMk s.1 s.2.1 (α.app s.1 _ (F.rmap f s.2.2)) =
        profCompMk s.1 s.2.1 (G.rmap f (α.app s.1 _ s.2.2))
      rw [α.nat_r f s.2.2])

/-- A lax promonoidal profunctor structure on `p : A ⇸ B`. -/
structure LaxPromonProf {A B : SmallCat} (M_A : PromonoidalCat A) (M_B : PromonoidalCat B)
    (p : Prof A B) where
  phi0 : ProfHom M_B.J (profComp p M_A.J)
  phi2 : ProfHom (profComp M_B.P (profProd p p)) (profComp p M_A.P)

/-- A strong promonoidal profunctor structure on `p : A ⇸ B`. -/
structure StrongPromonProf {A B : SmallCat} (M_A : PromonoidalCat A) (M_B : PromonoidalCat B)
    (p : Prof A B) where
  phi0 : ProfIso M_B.J (profComp p M_A.J)
  phi2 : ProfIso (profComp M_B.P (profProd p p)) (profComp p M_A.P)

/-- A lax monoidal structure on the induced Day convolution functor `p̂ : Psh A → Psh B`. -/
structure LaxDayMonoidal {A B : SmallCat} (M_A : PromonoidalCat A) (M_B : PromonoidalCat B)
    (p : Prof A B) where
  psi0 : ProfHom M_B.J (pshMap p M_A.J)
  psi2 : ∀ F G : Psh A, ProfHom (dayTensor M_B (pshMap p F) (pshMap p G)) (pshMap p (dayTensor M_A F G))
  psi2_nat : ∀ {F₁ F₂ G₁ G₂ : Psh A} (α : ProfHom F₁ F₂) (β : ProfHom G₁ G₂) (b : B.Obj) (u : PUnit)
      (x : (dayTensor M_B (pshMap p F₁) (pshMap p G₁)).rel b u),
    (psi2 F₂ G₂).app b u ((dayTensorMap M_B (pshMapHom p α) (pshMapHom p β)).app b u x) =
    (pshMapHom p (dayTensorMap M_A α β)).app b u ((psi2 F₁ G₁).app b u x)

/-- A strong monoidal structure on the induced Day convolution functor `p̂ : Psh A → Psh B`. -/
structure StrongDayMonoidal {A B : SmallCat} (M_A : PromonoidalCat A) (M_B : PromonoidalCat B)
    (p : Prof A B) where
  psi0 : ProfIso M_B.J (pshMap p M_A.J)
  psi2 : ∀ F G : Psh A, ProfIso (dayTensor M_B (pshMap p F) (pshMap p G)) (pshMap p (dayTensor M_A F G))
  psi2_nat : ∀ {F₁ F₂ G₁ G₂ : Psh A} (α : ProfHom F₁ F₂) (β : ProfHom G₁ G₂) (b : B.Obj) (u : PUnit)
      (x : (dayTensor M_B (pshMap p F₁) (pshMap p G₁)).rel b u),
    (psi2 F₂ G₂).toHom.app b u ((dayTensorMap M_B (pshMapHom p α) (pshMapHom p β)).app b u x) =
    (pshMapHom p (dayTensorMap M_A α β)).app b u ((psi2 F₁ G₁).toHom.app b u x)

/-- Representable profunctor `A ⇸ 1` associated to an object `a₀ : A.Obj`. -/
def repProfToUnit (A : SmallCat) (a₀ : A.Obj) : Prof A catUnit where
  rel _ a := A.Hom a₀ a
  lmap _ f := f
  rmap f g := A.comp g f
  lmap_id _ := rfl
  rmap_id f := A.comp_id f
  lmap_comp _ _ _ := rfl
  rmap_comp f g h := (A.comp_assoc h f g).symm
  lmap_rmap _ _ _ := rfl

def listHomUnitLen : ∀ {xs ys : List PUnit}, ListHom catUnit xs ys → PLift (xs.length = ys.length)
  | _, _, .nil => PLift.up rfl
  | _, _, .cons _ fs => PLift.up (congrArg Nat.succ (listHomUnitLen fs).down)

def listHomBoolEq : ∀ {xs ys : List Bool}, ListHom (catDisc Bool) xs ys → PLift (xs = ys)
  | _, _, .nil => PLift.up rfl
  | _, _, .cons h fs => PLift.up (congrArg₂ List.cons h.down (listHomBoolEq fs).down)

/-- Negative witness profunctor: the odd-arity operad on `catUnit`. -/
def oddArityProf : Prof (catList catUnit) catUnit where
  rel _ xs := if xs.length % 2 = 1 then PUnit else PEmpty
  lmap _ x := x
  rmap f x := cast (congrArg (fun n => if n % 2 = 1 then PUnit else PEmpty) (listHomUnitLen f).down) x
  lmap_id _ := rfl
  rmap_id _ := rfl
  lmap_comp _ _ _ := rfl
  rmap_comp _ _ _ := (cast_cast _ _ _).symm
  lmap_rmap _ _ _ := rfl

/-- Positive witness profunctor: the `ℤ/2ℤ` (`xor`) action on `catDisc Bool`. -/
def xorProf : Prof (catList (catDisc Bool)) (catDisc Bool) where
  rel c xs := PLift (xs.foldl xor false = c)
  lmap g x := PLift.up (x.down.trans g.down.symm)
  rmap f x := PLift.up ((congrArg (fun l => l.foldl xor false) (listHomBoolEq f).down).symm.trans x.down)
  lmap_id _ := rfl
  rmap_id _ := rfl
  lmap_comp _ _ _ := rfl
  rmap_comp _ _ _ := rfl
  lmap_rmap _ _ _ := rfl

/-- Positive non-representable promonoidal profunctor: augmentation `catDisc Bool ⇸ catUnit`. -/
def augProf : Prof (catDisc Bool) catUnit where
  rel _ _ := PUnit
  lmap _ _ := PUnit.unit
  rmap _ _ := PUnit.unit
  lmap_id _ := rfl
  rmap_id _ := rfl
  lmap_comp _ _ _ := rfl
  rmap_comp _ _ _ := rfl
  lmap_rmap _ _ _ := rfl

/-- Main theorem for mo-352843:
1. Every pseudo `S̄`-algebra in `Prof` yields a promonoidal category, and every pseudo `S̄`-algebra
   morphism yields a strong promonoidal profunctor between the induced promonoidal categories.
2. For every pair of promonoidal categories `M_A, M_B` and every profunctor `p : A ⇸ B`, there are
   explicit equivalences `LaxPromonProf M_A M_B p ≃ LaxDayMonoidal M_A M_B p` and
   `StrongPromonProf M_A M_B p ≃ StrongDayMonoidal M_A M_B p`.
3. Negative separation witness: `oddArityProf` underlies a `LaxSAlg catUnit` whose unit is
   invertible, yet there is no `PseudoSAlg catUnit` with action `oddArityProf`.
4. Positive non-degenerate witness: `xorProf` underlies a `PseudoSAlg (catDisc Bool)` and
   `catUnit` carries a `PseudoSAlg`, while `augProf : catDisc Bool ⇸ catUnit` is not representable
   yet carries a `PseudoSAlgMor` structure, hence a `StrongPromonProf` and `StrongDayMonoidal`
   structure between the induced promonoidal categories. -/
theorem main :
    (∃ (toPromon : ∀ {A : SmallCat}, PseudoSAlg A → PromonoidalCat A),
      (∀ {A B : SmallCat} (α : PseudoSAlg A) (β : PseudoSAlg B) (p : Prof A B),
        PseudoSAlgMor α β p → Nonempty (StrongPromonProf (toPromon α) (toPromon β) p)) ∧
      (∃ (P_B : PseudoSAlg (catDisc Bool)) (P_U : PseudoSAlg catUnit),
        P_B.act = xorProf ∧
        (¬ ∃ a₀ : Bool, Nonempty (ProfIso augProf (repProfToUnit (catDisc Bool) a₀))) ∧
        Nonempty (PseudoSAlgMor P_B P_U augProf) ∧
        Nonempty (StrongDayMonoidal (toPromon P_B) (toPromon P_U) augProf))) ∧
    (∀ {A B : SmallCat} (M_A : PromonoidalCat A) (M_B : PromonoidalCat B) (p : Prof A B),
      Nonempty (LaxPromonProf M_A M_B p ≃ LaxDayMonoidal M_A M_B p) ∧
      Nonempty (StrongPromonProf M_A M_B p ≃ StrongDayMonoidal M_A M_B p)) ∧
    ((∃ L : LaxSAlg catUnit, L.act = oddArityProf ∧
        Nonempty (ProfIso (profId catUnit) (restrictEta L.act))) ∧
      ¬ ∃ P : PseudoSAlg catUnit, P.act = oddArityProf) := by
  sorry

end OMA.S_mo_352843

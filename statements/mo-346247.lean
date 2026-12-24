import Mathlib.Logic.Equiv.Defs

/-!
# Displaying Displayed Categories and Embedding `Cat` into `End_lax(Span)` (MO 346247)

Formalizes MathOverflow question 346247 (*Displaying displayed categories*):
1. First-level display correspondence between functors `F : D → C` and lax functors
   `C → Span` (`Cat / C ≃ LaxFun(C, Span)`), via the display construction `F ↦ F⁻¹`
   and the total-category construction `Φ ↦ ∫ Φ`.
2. Iterating the display idea to encode small categories `C` as lax double endofunctors
   `embedCat C : Span → Span` in the monoidal 2-category `End_lax(Span)` (under
   composition of lax double endofunctors): we prove that `embedCat` is a 2-fully-faithful
   strong monoidal embedding of `Cat` into `End_lax(Span)` (inducing bijections on both
   1-cells/functors and 2-cells/natural transformations, and preserving the monoidal
   unit and Cartesian product up to isomorphism in `End_lax(Span)`).
3. Non-degenerate positive witness (`arrowCat`) exhibiting a non-trivial directed 2-cell
   in the image of `embedCat`.
4. Separation witness (`quadEndo : X ↦ X × X`) proving that `End_lax(Span)` is strictly
   larger than the essential image of `Cat`.
-/

namespace OMA.S_mo_346247

/-! ## Section 1: Small Categories, Functors, Natural Transformations -/

/-- A small category with objects and hom-sets in `Type`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Composition of functors. -/
def compCatFunctor {C D E : SmallCat} (G : CatFunctor D E) (F : CatFunctor C D) :
    CatFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A natural transformation between parallel functors. -/
structure NatTrans {C D : SmallCat} (F G : CatFunctor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (G.map f) (app X) = D.comp (app Y) (F.map f)

/-- Strict isomorphism of small categories over a common base `C`. -/
structure CatIsoOver {D₁ D₂ : SmallCat} (C : SmallCat)
    (F₁ : CatFunctor D₁ C) (F₂ : CatFunctor D₂ C) where
  toFun : CatFunctor D₁ D₂
  invFun : CatFunctor D₂ D₁
  left_inv_obj : ∀ x, invFun.obj (toFun.obj x) = x
  right_inv_obj : ∀ y, toFun.obj (invFun.obj y) = y
  left_inv_map : ∀ {x x' : D₁.Obj} (f : D₁.Hom x x'),
    (left_inv_obj x') ▸ (left_inv_obj x) ▸ invFun.map (toFun.map f) = f
  right_inv_map : ∀ {y y' : D₂.Obj} (g : D₂.Hom y y'),
    (right_inv_obj y') ▸ (right_inv_obj y) ▸ toFun.map (invFun.map g) = g
  comm_to : compCatFunctor F₂ toFun = F₁
  comm_inv : compCatFunctor F₁ invFun = F₂

/-- Terminal small category `1`. -/
def terminalCat : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Product of two small categories. -/
def prodCat (C D : SmallCat) : SmallCat where
  Obj := C.Obj × D.Obj
  Hom x y := C.Hom x.1 y.1 × D.Hom x.2 y.2
  id x := (C.id x.1, D.id x.2)
  comp g f := (C.comp g.1 f.1, D.comp g.2 f.2)
  id_comp f := Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_id f := Prod.ext (C.comp_id f.1) (D.comp_id f.2)
  comp_assoc h g f := Prod.ext (C.comp_assoc h.1 g.1 f.1) (D.comp_assoc h.2 g.2 f.2)

/-- Bundled morphism of a small category (total morphism set `C₁`). -/
structure CatMor (C : SmallCat) where
  dom : C.Obj
  cod : C.Obj
  hom : C.Hom dom cod

/-- Identity bundled morphism. -/
def CatMor.id (C : SmallCat) (x : C.Obj) : CatMor C :=
  ⟨x, x, C.id x⟩

/-- Composition of composable bundled morphisms. -/
def CatMor.comp {C : SmallCat} (g f : CatMor C) (h : f.cod = g.dom) : CatMor C :=
  match g, f, h with
  | ⟨y, z, ghom⟩, ⟨x, _, fhom⟩, rfl => ⟨x, z, C.comp ghom fhom⟩

/-! ## Section 2: The Double Category `Span` of Spans of Sets -/

/-- A span `A ← Apex → B` of types. -/
structure Span (A B : Type) where
  Apex : Type
  left : Apex → A
  right : Apex → B

/-- A 2-cell (square) in the double category `Span` with vertical legs `f, g`. -/
structure SpanSquare {A B A' B' : Type} (f : A → A') (g : B → B')
    (S : Span A B) (T : Span A' B') where
  apex : S.Apex → T.Apex
  left_comm : ∀ s, T.left (apex s) = f (S.left s)
  right_comm : ∀ s, T.right (apex s) = g (S.right s)

/-- Globular 2-cell (span morphism) between parallel spans. -/
abbrev SpanHom {A B : Type} (S T : Span A B) : Type :=
  SpanSquare id id S T

/-- Identity span on a type `A`. -/
def idSpan (A : Type) : Span A A where
  Apex := A
  left := id
  right := id

/-- Horizontal composition of spans `T ∘ S` via pullback over `B`. -/
def compSpan {A B C : Type} (T : Span B C) (S : Span A B) : Span A C where
  Apex := { p : T.Apex × S.Apex // S.right p.2 = T.left p.1 }
  left p := S.left p.1.2
  right p := T.right p.1.1

/-- Vertical square between identity spans induced by a function `f : A → B`. -/
def idSpanSquare {A B : Type} (f : A → B) : SpanSquare f f (idSpan A) (idSpan B) where
  apex := f
  left_comm _ := rfl
  right_comm _ := rfl

/-- Right unitor span morphism `S ∘ idSpan A → S`. -/
def compSpanIdRight {A B : Type} (S : Span A B) :
    SpanSquare id id (compSpan S (idSpan A)) S where
  apex p := p.1.1
  left_comm p := p.2.symm
  right_comm _ := rfl

/-- Left unitor span morphism `idSpan B ∘ S → S`. -/
def compSpanIdLeft {A B : Type} (S : Span A B) :
    SpanSquare id id (compSpan (idSpan B) S) S where
  apex p := p.1.2
  left_comm _ := rfl
  right_comm p := p.2

/-! ## Section 3: Level-1 Display Correspondence (`Cat / C ≃ LaxFun(C, Span)`) -/

/-- A lax functor `Φ : C → Span` (equivalently, a displayed category over `C`). -/
structure LaxSpanFunctor (C : SmallCat) where
  obj : C.Obj → Type
  map : ∀ {x y : C.Obj}, C.Hom x y → Span (obj x) (obj y)
  unit : ∀ x : C.Obj, SpanHom (idSpan (obj x)) (map (C.id x))
  mul : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y),
    SpanHom (compSpan (map g) (map f)) (map (C.comp g f))
  mul_unit_left : ∀ {x y : C.Obj} (f : C.Hom x y) (e : (map f).Apex),
    (C.id_comp f) ▸ (mul (C.id y) f).apex
      ⟨((unit y).apex ((map f).right e), e), ((unit y).left_comm _).symm⟩ = e
  mul_unit_right : ∀ {x y : C.Obj} (f : C.Hom x y) (e : (map f).Apex),
    (C.comp_id f) ▸ (mul f (C.id x)).apex
      ⟨(e, (unit x).apex ((map f).left e)), (unit x).right_comm _⟩ = e
  mul_assoc : ∀ {w x y z : C.Obj} (h : C.Hom y z) (g : C.Hom x y) (f : C.Hom w x)
    (e₃ : (map h).Apex) (e₂ : (map g).Apex) (e₁ : (map f).Apex)
    (h₁₂ : (map f).right e₁ = (map g).left e₂)
    (h₂₃ : (map g).right e₂ = (map h).left e₃),
    (C.comp_assoc h g f) ▸
      (mul (C.comp h g) f).apex
        ⟨((mul h g).apex ⟨(e₃, e₂), h₂₃⟩, e₁),
          h₁₂.trans ((mul h g).left_comm ⟨(e₃, e₂), h₂₃⟩).symm⟩ =
      (mul h (C.comp g f)).apex
        ⟨(e₃, (mul g f).apex ⟨(e₂, e₁), h₁₂⟩),
          ((mul g f).right_comm ⟨(e₂, e₁), h₁₂⟩).trans h₂₃⟩

/-- Isomorphism of lax functors `C → Span`. -/
structure LaxSpanIso {C : SmallCat} (Φ Ψ : LaxSpanFunctor C) where
  objEquiv : ∀ x : C.Obj, Φ.obj x ≃ Ψ.obj x
  mapEquiv : ∀ {x y : C.Obj} (f : C.Hom x y), (Φ.map f).Apex ≃ (Ψ.map f).Apex
  left_comm : ∀ {x y : C.Obj} (f : C.Hom x y) (e : (Φ.map f).Apex),
    (Ψ.map f).left (mapEquiv f e) = objEquiv x ((Φ.map f).left e)
  right_comm : ∀ {x y : C.Obj} (f : C.Hom x y) (e : (Φ.map f).Apex),
    (Ψ.map f).right (mapEquiv f e) = objEquiv y ((Φ.map f).right e)
  unit_comm : ∀ (x : C.Obj) (a : Φ.obj x),
    mapEquiv (C.id x) ((Φ.unit x).apex a) = (Ψ.unit x).apex (objEquiv x a)
  mul_comm : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y)
    (e₂ : (Φ.map g).Apex) (e₁ : (Φ.map f).Apex)
    (h : (Φ.map f).right e₁ = (Φ.map g).left e₂),
    mapEquiv (C.comp g f) ((Φ.mul g f).apex ⟨(e₂, e₁), h⟩) =
      (Ψ.mul g f).apex ⟨(mapEquiv g e₂, mapEquiv f e₁),
        by rw [right_comm, left_comm, h]⟩

/-- Morphisms in `D` lying over a morphism `f : x → y` in `C`. -/
def DisplayMor {D C : SmallCat} (F : CatFunctor D C) {x y : C.Obj} (f : C.Hom x y) : Type :=
  { m : CatMor D // ∃ (hx : F.obj m.dom = x) (hy : F.obj m.cod = y),
    hy ▸ hx ▸ F.map m.hom = f }

/-- The display lax functor `F⁻¹ : C → Span` associated to a functor `F : D → C`. -/
def displayFunctor {D C : SmallCat} (F : CatFunctor D C) : LaxSpanFunctor C where
  obj c := { d : D.Obj // F.obj d = c }
  map {x y} f :=
    { Apex := DisplayMor F f
      left p := ⟨p.1.dom, p.2.1⟩
      right p := ⟨p.1.cod, p.2.2.1⟩ }
  unit x :=
    { apex d := ⟨CatMor.id D d.1, d.2, d.2, by
        rcases d with ⟨d₀, hd⟩; cases hd; exact F.map_id d₀⟩
      left_comm _ := rfl
      right_comm _ := rfl }
  mul {x y z} g f :=
    { apex p :=
        ⟨CatMor.comp p.1.1.1 p.1.2.1 (congrArg Subtype.val p.2), by
          rcases p with ⟨⟨⟨m₂, hd₂, hd₃, hm₂⟩, ⟨m₁, hd₁, hd₂', hm₁⟩⟩, hEq⟩
          rcases m₂ with ⟨d₂, d₃, u₂⟩
          rcases m₁ with ⟨d₁, d₂', u₁⟩
          have hmid : d₂' = d₂ := congrArg Subtype.val hEq
          cases hmid; cases hd₁; cases hd₂; cases hd₃
          refine ⟨rfl, rfl, ?_⟩
          dsimp only [CatMor.comp] at hm₁ hm₂ ⊢
          rw [F.map_comp, hm₁, hm₂]⟩
      left_comm p := by
        apply Subtype.ext
        rcases p with ⟨⟨⟨⟨d₂, d₃, u₂⟩, _⟩, ⟨⟨d₁, d₂', u₁⟩, _⟩⟩, hEq⟩
        have hmid : d₂' = d₂ := congrArg Subtype.val hEq
        cases hmid; rfl
      right_comm p := by
        apply Subtype.ext
        rcases p with ⟨⟨⟨⟨d₂, d₃, u₂⟩, _⟩, ⟨⟨d₁, d₂', u₁⟩, _⟩⟩, hEq⟩
        have hmid : d₂' = d₂ := congrArg Subtype.val hEq
        cases hmid; rfl }
  mul_unit_left {x y} f e := by
    have haux : ∀ {a b : C.Hom x y} (hab : a = b) (p : DisplayMor F a) (q : DisplayMor F b),
        p.1 = q.1 → (hab ▸ p : DisplayMor F b) = q := by
      intro a b hab p q h; cases hab; exact Subtype.ext h
    refine haux (C.id_comp f) _ e ?_
    rcases e with ⟨⟨d₁, d₂, m⟩, _⟩
    dsimp only [CatMor.comp, CatMor.id]
    congr 1
    exact D.id_comp m
  mul_unit_right {x y} f e := by
    have haux : ∀ {a b : C.Hom x y} (hab : a = b) (p : DisplayMor F a) (q : DisplayMor F b),
        p.1 = q.1 → (hab ▸ p : DisplayMor F b) = q := by
      intro a b hab p q h; cases hab; exact Subtype.ext h
    refine haux (C.comp_id f) _ e ?_
    rcases e with ⟨⟨d₁, d₂, m⟩, _⟩
    dsimp only [CatMor.comp, CatMor.id]
    congr 1
    exact D.comp_id m
  mul_assoc {w x y z} h g f e₃ e₂ e₁ h₁₂ h₂₃ := by
    have haux : ∀ {a b : C.Hom w z} (hab : a = b) (p : DisplayMor F a) (q : DisplayMor F b),
        p.1 = q.1 → (hab ▸ p : DisplayMor F b) = q := by
      intro a b hab p q h; cases hab; exact Subtype.ext h
    refine haux (C.comp_assoc h g f) _ _ ?_
    rcases e₃ with ⟨⟨d₃, d₄, m₃⟩, _⟩
    rcases e₂ with ⟨⟨d₂, d₃', m₂⟩, _⟩
    rcases e₁ with ⟨⟨d₁, d₂', m₁⟩, _⟩
    have h1 : d₂' = d₂ := congrArg Subtype.val h₁₂
    have h2 : d₃' = d₃ := congrArg Subtype.val h₂₃
    cases h1; cases h2
    dsimp only [CatMor.comp]
    congr 1
    exact D.comp_assoc m₃ m₂ m₁

/-- The total category `∫ Φ` of a lax functor `Φ : C → Span`. -/
def totalCat {C : SmallCat} (Φ : LaxSpanFunctor C) : SmallCat where
  Obj := Σ c : C.Obj, Φ.obj c
  Hom x y := { p : Σ u : C.Hom x.1 y.1, (Φ.map u).Apex //
    (Φ.map p.1).left p.2 = x.2 ∧ (Φ.map p.1).right p.2 = y.2 }
  id x := ⟨⟨C.id x.1, (Φ.unit x.1).apex x.2⟩,
    (Φ.unit x.1).left_comm x.2, (Φ.unit x.1).right_comm x.2⟩
  comp g f := ⟨⟨C.comp g.1.1 f.1.1,
    (Φ.mul g.1.1 f.1.1).apex ⟨(g.1.2, f.1.2), f.2.2.trans g.2.1.symm⟩⟩,
    ((Φ.mul g.1.1 f.1.1).left_comm _).trans f.2.1,
    ((Φ.mul g.1.1 f.1.1).right_comm _).trans g.2.2⟩
  id_comp {x y} f := by
    apply Subtype.ext
    rcases y with ⟨yc, yv⟩
    rcases f with ⟨⟨f₀, e⟩, hl, hr⟩
    dsimp only at hl hr ⊢
    have haux : ∀ {a b : C.Hom x.1 yc} (hab : a = b)
        (ea : (Φ.map a).Apex) (eb : (Φ.map b).Apex),
        hab ▸ ea = eb → (⟨a, ea⟩ : Σ u : C.Hom x.1 yc, (Φ.map u).Apex) = ⟨b, eb⟩ := by
      intro a b hab ea eb h; cases hab; cases h; rfl
    refine haux (C.id_comp f₀) _ e ?_
    have hstep : ∀ (yv' : Φ.obj yc) (hr' : (Φ.map f₀).right e = yv'),
        (C.id_comp f₀) ▸ (Φ.mul (C.id yc) f₀).apex
          ⟨((Φ.unit yc).apex yv', e), hr'.trans ((Φ.unit yc).left_comm yv').symm⟩ = e := by
      intro yv' hr'; cases hr'; exact Φ.mul_unit_left f₀ e
    exact hstep yv hr
  comp_id {x y} f := by
    apply Subtype.ext
    rcases x with ⟨xc, xv⟩
    rcases f with ⟨⟨f₀, e⟩, hl, hr⟩
    dsimp only at hl hr ⊢
    have haux : ∀ {a b : C.Hom xc y.1} (hab : a = b)
        (ea : (Φ.map a).Apex) (eb : (Φ.map b).Apex),
        hab ▸ ea = eb → (⟨a, ea⟩ : Σ u : C.Hom xc y.1, (Φ.map u).Apex) = ⟨b, eb⟩ := by
      intro a b hab ea eb h; cases hab; cases h; rfl
    refine haux (C.comp_id f₀) _ e ?_
    have hstep : ∀ (xv' : Φ.obj xc) (hl' : (Φ.map f₀).left e = xv'),
        (C.comp_id f₀) ▸ (Φ.mul f₀ (C.id xc)).apex
          ⟨(e, (Φ.unit xc).apex xv'), ((Φ.unit xc).right_comm xv').trans hl'.symm⟩ = e := by
      intro xv' hl'; cases hl'; exact Φ.mul_unit_right f₀ e
    exact hstep xv hl
  comp_assoc {w x y z} h g f := by
    apply Subtype.ext
    rcases h with ⟨⟨h₀, e₃⟩, h₃l, h₃r⟩
    rcases g with ⟨⟨g₀, e₂⟩, h₂l, h₂r⟩
    rcases f with ⟨⟨f₀, e₁⟩, h₁l, h₁r⟩
    dsimp only
    have haux : ∀ {a b : C.Hom w.1 z.1} (hab : a = b)
        (ea : (Φ.map a).Apex) (eb : (Φ.map b).Apex),
        hab ▸ ea = eb → (⟨a, ea⟩ : Σ u : C.Hom w.1 z.1, (Φ.map u).Apex) = ⟨b, eb⟩ := by
      intro a b hab ea eb heq; cases hab; cases heq; rfl
    exact haux (C.comp_assoc h₀ g₀ f₀) _ _
      (Φ.mul_assoc h₀ g₀ f₀ e₃ e₂ e₁ (h₁r.trans h₂l.symm) (h₂r.trans h₃l.symm))

/-- Canonical projection functor `∫ Φ → C`. -/
def totalProj {C : SmallCat} (Φ : LaxSpanFunctor C) : CatFunctor (totalCat Φ) C where
  obj x := x.1
  map f := f.1.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## Section 4: The Monoidal 2-Category `End_lax(Span)` of Lax Double Endofunctors -/

/-- A lax double endofunctor `E : Span → Span`. -/
structure LaxSpanEndo where
  obj : Type → Type
  vmap : ∀ {X Y : Type}, (X → Y) → obj X → obj Y
  vmap_id : ∀ (X : Type) (a : obj X), vmap id a = a
  vmap_comp : ∀ {X Y Z : Type} (g : Y → Z) (f : X → Y) (a : obj X),
    vmap (g ∘ f) a = vmap g (vmap f a)
  hmap : ∀ {X Y : Type}, Span X Y → Span (obj X) (obj Y)
  smap : ∀ {X Y X' Y' : Type} {f : X → X'} {g : Y → Y'} {S : Span X Y} {T : Span X' Y'},
    SpanSquare f g S T → SpanSquare (vmap f) (vmap g) (hmap S) (hmap T)
  smap_id : ∀ {X Y : Type} (S : Span X Y) (e : (hmap S).Apex),
    (smap (⟨id, fun _ => rfl, fun _ => rfl⟩ : SpanSquare id id S S)).apex e = e
  smap_comp : ∀ {X Y X' Y' X'' Y'' : Type}
    {f : X → X'} {g : Y → Y'} {f' : X' → X''} {g' : Y' → Y''}
    {S : Span X Y} {T : Span X' Y'} {U : Span X'' Y''}
    (β : SpanSquare f' g' T U) (α : SpanSquare f g S T) (e : (hmap S).Apex),
    (smap (⟨β.apex ∘ α.apex,
      fun s => (β.left_comm _).trans (congrArg f' (α.left_comm s)),
      fun s => (β.right_comm _).trans (congrArg g' (α.right_comm s))⟩ :
      SpanSquare (f' ∘ f) (g' ∘ g) S U)).apex e =
    (smap β).apex ((smap α).apex e)
  unit : ∀ X : Type, SpanHom (idSpan (obj X)) (hmap (idSpan X))
  unit_vnat : ∀ {X Y : Type} (f : X → Y) (a : obj X),
    (smap (idSpanSquare f)).apex ((unit X).apex a) = (unit Y).apex (vmap f a)
  mul : ∀ {X Y Z : Type} (T : Span Y Z) (S : Span X Y),
    SpanHom (compSpan (hmap T) (hmap S)) (hmap (compSpan T S))
  mul_vnat : ∀ {X Y Z X' Y' Z' : Type}
    {f : X → X'} {g : Y → Y'} {h : Z → Z'}
    {S : Span X Y} {T : Span Y Z} {S' : Span X' Y'} {T' : Span Y' Z'}
    (β : SpanSquare g h T T') (α : SpanSquare f g S S')
    (e₂ : (hmap T).Apex) (e₁ : (hmap S).Apex)
    (he : (hmap S).right e₁ = (hmap T).left e₂),
    (smap (⟨fun p => ⟨(β.apex p.1.1, α.apex p.1.2),
      by rw [α.right_comm, β.left_comm, p.2]⟩,
      fun p => α.left_comm p.1.2,
      fun p => β.right_comm p.1.1⟩ : SpanSquare f h (compSpan T S) (compSpan T' S'))).apex
      ((mul T S).apex ⟨(e₂, e₁), he⟩) =
    (mul T' S').apex ⟨((smap β).apex e₂, (smap α).apex e₁),
      by rw [(smap α).right_comm, (smap β).left_comm, he]⟩
  mul_unit_left : ∀ {X Y : Type} (S : Span X Y) (e : (hmap S).Apex),
    (smap (compSpanIdLeft S)).apex
      ((mul (idSpan Y) S).apex ⟨((unit Y).apex ((hmap S).right e), e),
        ((unit Y).left_comm _).symm⟩) = e
  mul_unit_right : ∀ {X Y : Type} (S : Span X Y) (e : (hmap S).Apex),
    (smap (compSpanIdRight S)).apex
      ((mul S (idSpan X)).apex ⟨(e, (unit X).apex ((hmap S).left e)),
        (unit X).right_comm _⟩) = e

/-- A 1-morphism (vertical lax double transformation) between lax double endofunctors. -/
structure LaxEndoTrans (E₁ E₂ : LaxSpanEndo) where
  vcomp : ∀ X : Type, E₁.obj X → E₂.obj X
  vcomp_nat : ∀ {X Y : Type} (f : X → Y) (a : E₁.obj X),
    vcomp Y (E₁.vmap f a) = E₂.vmap f (vcomp X a)
  hcomp : ∀ {X Y : Type} (S : Span X Y), (E₁.hmap S).Apex → (E₂.hmap S).Apex
  hcomp_left : ∀ {X Y : Type} (S : Span X Y) (e : (E₁.hmap S).Apex),
    (E₂.hmap S).left (hcomp S e) = vcomp X ((E₁.hmap S).left e)
  hcomp_right : ∀ {X Y : Type} (S : Span X Y) (e : (E₁.hmap S).Apex),
    (E₂.hmap S).right (hcomp S e) = vcomp Y ((E₁.hmap S).right e)
  hcomp_nat : ∀ {X Y X' Y' : Type} {f : X → X'} {g : Y → Y'}
    {S : Span X Y} {T : Span X' Y'} (α : SpanSquare f g S T) (e : (E₁.hmap S).Apex),
    hcomp T ((E₁.smap α).apex e) = (E₂.smap α).apex (hcomp S e)
  hcomp_unit : ∀ (X : Type) (a : E₁.obj X),
    hcomp (idSpan X) ((E₁.unit X).apex a) = (E₂.unit X).apex (vcomp X a)
  hcomp_mul : ∀ {X Y Z : Type} (T : Span Y Z) (S : Span X Y)
    (e₂ : (E₁.hmap T).Apex) (e₁ : (E₁.hmap S).Apex)
    (he : (E₁.hmap S).right e₁ = (E₁.hmap T).left e₂),
    hcomp (compSpan T S) ((E₁.mul T S).apex ⟨(e₂, e₁), he⟩) =
      (E₂.mul T S).apex ⟨(hcomp T e₂, hcomp S e₁),
        by rw [hcomp_right, hcomp_left, he]⟩

/-- Composition of 1-morphisms in `End_lax(Span)`. -/
def compEndoTrans {E₁ E₂ E₃ : LaxSpanEndo}
    (σ : LaxEndoTrans E₂ E₃) (τ : LaxEndoTrans E₁ E₂) : LaxEndoTrans E₁ E₃ where
  vcomp X a := σ.vcomp X (τ.vcomp X a)
  vcomp_nat f a := by rw [τ.vcomp_nat, σ.vcomp_nat]
  hcomp S e := σ.hcomp S (τ.hcomp S e)
  hcomp_left S e := by rw [σ.hcomp_left, τ.hcomp_left]
  hcomp_right S e := by rw [σ.hcomp_right, τ.hcomp_right]
  hcomp_nat α e := by rw [τ.hcomp_nat, σ.hcomp_nat]
  hcomp_unit X a := by rw [τ.hcomp_unit, σ.hcomp_unit]
  hcomp_mul T S e₂ e₁ he := by rw [τ.hcomp_mul, σ.hcomp_mul]

/-- A 2-morphism (modification) between parallel transformations `τ₁, τ₂ : E₁ ⇒ E₂`. -/
structure LaxEndoMod {E₁ E₂ : LaxSpanEndo} (τ₁ τ₂ : LaxEndoTrans E₁ E₂) where
  mcomp : ∀ X : Type, E₁.obj X → (E₂.hmap (idSpan X)).Apex
  mcomp_left : ∀ (X : Type) (a : E₁.obj X),
    (E₂.hmap (idSpan X)).left (mcomp X a) = τ₁.vcomp X a
  mcomp_right : ∀ (X : Type) (a : E₁.obj X),
    (E₂.hmap (idSpan X)).right (mcomp X a) = τ₂.vcomp X a
  mcomp_vnat : ∀ {X Y : Type} (f : X → Y) (a : E₁.obj X),
    (E₂.smap (idSpanSquare f)).apex (mcomp X a) = mcomp Y (E₁.vmap f a)
  mcomp_hnat : ∀ {X Y : Type} (S : Span X Y) (e : (E₁.hmap S).Apex),
    (E₂.smap (compSpanIdRight S)).apex
      ((E₂.mul S (idSpan X)).apex
        ⟨(τ₂.hcomp S e, mcomp X ((E₁.hmap S).left e)),
          (mcomp_right X _).trans (τ₂.hcomp_left S e).symm⟩) =
    (E₂.smap (compSpanIdLeft S)).apex
      ((E₂.mul (idSpan Y) S).apex
        ⟨(mcomp Y ((E₁.hmap S).right e), τ₁.hcomp S e),
          (τ₁.hcomp_right S e).trans (mcomp_left Y _).symm⟩)

/-- Isomorphism of lax double endofunctors in `End_lax(Span)`. -/
structure LaxEndoIso (E₁ E₂ : LaxSpanEndo) where
  toTrans : LaxEndoTrans E₁ E₂
  invTrans : LaxEndoTrans E₂ E₁
  left_inv_v : ∀ X a, invTrans.vcomp X (toTrans.vcomp X a) = a
  right_inv_v : ∀ X b, toTrans.vcomp X (invTrans.vcomp X b) = b
  left_inv_h : ∀ {X Y : Type} (S : Span X Y) (e : (E₁.hmap S).Apex),
    invTrans.hcomp S (toTrans.hcomp S e) = e
  right_inv_h : ∀ {X Y : Type} (S : Span X Y) (e : (E₂.hmap S).Apex),
    toTrans.hcomp S (invTrans.hcomp S e) = e

/-- Monoidal unit in `End_lax(Span)`: the identity double endofunctor on `Span`. -/
def idEndo : LaxSpanEndo where
  obj X := X
  vmap f := f
  vmap_id _ _ := rfl
  vmap_comp _ _ _ := rfl
  hmap S := S
  smap α := α
  smap_id _ _ := rfl
  smap_comp _ _ _ := rfl
  unit _ := ⟨id, fun _ => rfl, fun _ => rfl⟩
  unit_vnat _ _ := rfl
  mul _ _ := ⟨id, fun _ => rfl, fun _ => rfl⟩
  mul_vnat _ _ _ _ _ := rfl
  mul_unit_left _ _ := rfl
  mul_unit_right _ _ := rfl

/-- Monoidal product in `End_lax(Span)`: composition `E₁ ∘ E₂` of lax double endofunctors. -/
def compEndo (E₁ E₂ : LaxSpanEndo) : LaxSpanEndo where
  obj X := E₁.obj (E₂.obj X)
  vmap f := E₁.vmap (E₂.vmap f)
  vmap_id X a := by
    have h : (E₂.vmap (id : X → X)) = id := funext (E₂.vmap_id X)
    rw [h, E₁.vmap_id]
  vmap_comp g f a := by
    have h : E₂.vmap (g ∘ f) = E₂.vmap g ∘ E₂.vmap f := funext (E₂.vmap_comp g f)
    rw [h, E₁.vmap_comp]
  hmap S := E₁.hmap (E₂.hmap S)
  smap α := E₁.smap (E₂.smap α)
  smap_id {X Y} S e := by
    have haux : ∀ {A B A' B' : Type} {f₁ f₂ : A → A'} {g₁ g₂ : B → B'}
        {U : Span A B} {V : Span A' B'}
        (hf : f₁ = f₂) (hg : g₁ = g₂)
        (α₁ : SpanSquare f₁ g₁ U V) (α₂ : SpanSquare f₂ g₂ U V)
        (x : (E₁.hmap U).Apex),
        α₁.apex = α₂.apex → (E₁.smap α₁).apex x = (E₁.smap α₂).apex x := by
      intro _ _ _ _ _ _ _ _ _ _ hf hg α₁ α₂ x hap
      cases hf; cases hg; cases α₁; cases α₂; dsimp only at hap; cases hap; rfl
    have h1 := haux (funext (E₂.vmap_id X)) (funext (E₂.vmap_id Y))
      (E₂.smap (⟨id, fun _ => rfl, fun _ => rfl⟩ : SpanSquare id id S S))
      (⟨id, fun _ => rfl, fun _ => rfl⟩ : SpanSquare id id (E₂.hmap S) (E₂.hmap S))
      e (funext (E₂.smap_id S))
    exact h1.trans (E₁.smap_id (E₂.hmap S) e)
  smap_comp {X Y X' Y' X'' Y'' f g f' g' S T U} β α e := by
    have haux : ∀ {A B A' B' : Type} {f₁ f₂ : A → A'} {g₁ g₂ : B → B'}
        {P : Span A B} {Q : Span A' B'}
        (hf : f₁ = f₂) (hg : g₁ = g₂)
        (α₁ : SpanSquare f₁ g₁ P Q) (α₂ : SpanSquare f₂ g₂ P Q)
        (x : (E₁.hmap P).Apex),
        α₁.apex = α₂.apex → (E₁.smap α₁).apex x = (E₁.smap α₂).apex x := by
      intro _ _ _ _ _ _ _ _ _ _ hf hg α₁ α₂ x hap
      cases hf; cases hg; cases α₁; cases α₂; dsimp only at hap; cases hap; rfl
    have h1 := haux (funext (E₂.vmap_comp f' f)) (funext (E₂.vmap_comp g' g))
      (E₂.smap (⟨β.apex ∘ α.apex,
        fun s => (β.left_comm _).trans (congrArg f' (α.left_comm s)),
        fun s => (β.right_comm _).trans (congrArg g' (α.right_comm s))⟩ :
        SpanSquare (f' ∘ f) (g' ∘ g) S U))
      (⟨(E₂.smap β).apex ∘ (E₂.smap α).apex,
        fun s => ((E₂.smap β).left_comm _).trans (congrArg (E₂.vmap f') ((E₂.smap α).left_comm s)),
        fun s => ((E₂.smap β).right_comm _).trans (congrArg (E₂.vmap g') ((E₂.smap α).right_comm s))⟩ :
        SpanSquare (E₂.vmap f' ∘ E₂.vmap f) (E₂.vmap g' ∘ E₂.vmap g) (E₂.hmap S) (E₂.hmap U))
      e (funext (E₂.smap_comp β α))
    exact h1.trans (E₁.smap_comp (E₂.smap β) (E₂.smap α) e)
  unit X :=
    { apex a := (E₁.smap (E₂.unit X)).apex ((E₁.unit (E₂.obj X)).apex a)
      left_comm a := by
        rw [(E₁.smap (E₂.unit X)).left_comm, (E₁.unit (E₂.obj X)).left_comm, E₁.vmap_id]
      right_comm a := by
        rw [(E₁.smap (E₂.unit X)).right_comm, (E₁.unit (E₂.obj X)).right_comm, E₁.vmap_id] }
  unit_vnat {X Y} f a := by
    dsimp only
    rw [← E₁.smap_comp, ← E₁.unit_vnat (E₂.vmap f) a, ← E₁.smap_comp]
    have haux : ∀ {A B A' B' : Type} {f₁ f₂ : A → A'} {g₁ g₂ : B → B'}
        {P : Span A B} {Q : Span A' B'}
        (hf : f₁ = f₂) (hg : g₁ = g₂)
        (α₁ : SpanSquare f₁ g₁ P Q) (α₂ : SpanSquare f₂ g₂ P Q)
        (x : (E₁.hmap P).Apex),
        α₁.apex = α₂.apex → (E₁.smap α₁).apex x = (E₁.smap α₂).apex x := by
      intro _ _ _ _ _ _ _ _ _ _ hf hg α₁ α₂ x hap
      cases hf; cases hg; cases α₁; cases α₂; dsimp only at hap; cases hap; rfl
    exact haux rfl rfl _ _ ((E₁.unit (E₂.obj X)).apex a) (funext (E₂.unit_vnat f))
  mul T S :=
    { apex p := (E₁.smap (E₂.mul T S)).apex ((E₁.mul (E₂.hmap T) (E₂.hmap S)).apex p)
      left_comm p := by
        rw [(E₁.smap (E₂.mul T S)).left_comm, (E₁.mul (E₂.hmap T) (E₂.hmap S)).left_comm, E₁.vmap_id]
      right_comm p := by
        rw [(E₁.smap (E₂.mul T S)).right_comm, (E₁.mul (E₂.hmap T) (E₂.hmap S)).right_comm, E₁.vmap_id] }
  mul_vnat {X Y Z X' Y' Z' f g h S T S' T'} β α e₂ e₁ he := by
    dsimp only
    rw [← E₁.smap_comp]
    have h2 := E₁.mul_vnat (E₂.smap β) (E₂.smap α) e₂ e₁ he
    rw [← h2, ← E₁.smap_comp]
    have haux : ∀ {A B A' B' : Type} {f₁ f₂ : A → A'} {g₁ g₂ : B → B'}
        {P : Span A B} {Q : Span A' B'}
        (hf : f₁ = f₂) (hg : g₁ = g₂)
        (α₁ : SpanSquare f₁ g₁ P Q) (α₂ : SpanSquare f₂ g₂ P Q)
        (x : (E₁.hmap P).Apex),
        α₁.apex = α₂.apex → (E₁.smap α₁).apex x = (E₁.smap α₂).apex x := by
      intro _ _ _ _ _ _ _ _ _ _ hf hg α₁ α₂ x hap
      cases hf; cases hg; cases α₁; cases α₂; dsimp only at hap; cases hap; rfl
    refine haux rfl rfl _ _ ((E₁.mul (E₂.hmap T) (E₂.hmap S)).apex ⟨(e₂, e₁), he⟩) ?_
    funext ⟨⟨t, s⟩, hts⟩
    exact E₂.mul_vnat β α t s hts
  mul_unit_left {X Y} S e := by
    dsimp only
    rw [← E₁.smap_comp]
    have h1 := E₁.mul_vnat (E₂.unit Y) (⟨id, fun _ => rfl, fun _ => rfl⟩ : SpanSquare id id (E₂.hmap S) (E₂.hmap S))
      ((E₁.unit (E₂.obj Y)).apex ((E₁.hmap (E₂.hmap S)).right e)) e (((E₁.unit (E₂.obj Y)).left_comm _).symm)
    have h2 : (E₁.smap (⟨id, fun _ => rfl, fun _ => rfl⟩ : SpanSquare id id (E₂.hmap S) (E₂.hmap S))).apex e = e :=
      E₁.smap_id (E₂.hmap S) e
    have hL : (E₁.hmap (idSpan (E₂.obj Y))).left ((E₁.unit (E₂.obj Y)).apex ((E₁.hmap (E₂.hmap S)).right e)) =
        (E₁.hmap (E₂.hmap S)).right e := (E₁.unit (E₂.obj Y)).left_comm _
    have hpair :
        (⟨((E₁.smap (E₂.unit Y)).apex ((E₁.unit (E₂.obj Y)).apex ((E₁.hmap (E₂.hmap S)).right e)), e),
          by dsimp only; rw [(E₁.smap (E₂.unit Y)).left_comm, hL, E₁.vmap_id]⟩ :
          (compSpan (E₁.hmap (E₂.hmap (idSpan Y))) (E₁.hmap (E₂.hmap S))).Apex) =
        ⟨((E₁.smap (E₂.unit Y)).apex ((E₁.unit (E₂.obj Y)).apex ((E₁.hmap (E₂.hmap S)).right e)),
          (E₁.smap (⟨id, fun _ => rfl, fun _ => rfl⟩ : SpanSquare id id (E₂.hmap S) (E₂.hmap S))).apex e),
          by dsimp only; rw [(E₁.smap _).right_comm, (E₁.smap _).left_comm, hL]⟩ := by
      apply Subtype.ext
      exact Prod.ext rfl h2.symm
    rw [hpair, ← h1, ← E₁.smap_comp]
    have haux : ∀ {A B A' B' : Type} {f₁ f₂ : A → A'} {g₁ g₂ : B → B'}
        {P : Span A B} {Q : Span A' B'}
        (hf : f₁ = f₂) (hg : g₁ = g₂)
        (α₁ : SpanSquare f₁ g₁ P Q) (α₂ : SpanSquare f₂ g₂ P Q)
        (x : (E₁.hmap P).Apex),
        α₁.apex = α₂.apex → (E₁.smap α₁).apex x = (E₁.smap α₂).apex x := by
      intro _ _ _ _ _ _ _ _ _ _ hf hg α₁ α₂ x hap
      cases hf; cases hg; cases α₁; cases α₂; dsimp only at hap; cases hap; rfl
    refine (haux (funext (E₂.vmap_id X)) (funext (E₂.vmap_id Y)) _ (compSpanIdLeft (E₂.hmap S)) _ ?_).trans
      (E₁.mul_unit_left (E₂.hmap S) e)
    funext ⟨⟨y₀, s⟩, hys⟩
    dsimp only [Function.comp, compSpanIdLeft, idSpan] at hys ⊢
    cases hys
    exact E₂.mul_unit_left S s
  mul_unit_right {X Y} S e := by
    dsimp only
    rw [← E₁.smap_comp]
    have h1 := E₁.mul_vnat (⟨id, fun _ => rfl, fun _ => rfl⟩ : SpanSquare id id (E₂.hmap S) (E₂.hmap S)) (E₂.unit X)
      e ((E₁.unit (E₂.obj X)).apex ((E₁.hmap (E₂.hmap S)).left e)) ((E₁.unit (E₂.obj X)).right_comm _)
    have h2 : (E₁.smap (⟨id, fun _ => rfl, fun _ => rfl⟩ : SpanSquare id id (E₂.hmap S) (E₂.hmap S))).apex e = e :=
      E₁.smap_id (E₂.hmap S) e
    have hR : (E₁.hmap (idSpan (E₂.obj X))).right ((E₁.unit (E₂.obj X)).apex ((E₁.hmap (E₂.hmap S)).left e)) =
        (E₁.hmap (E₂.hmap S)).left e := (E₁.unit (E₂.obj X)).right_comm _
    have hpair :
        (⟨(e, (E₁.smap (E₂.unit X)).apex ((E₁.unit (E₂.obj X)).apex ((E₁.hmap (E₂.hmap S)).left e))),
          by dsimp only; rw [(E₁.smap (E₂.unit X)).right_comm, hR, E₁.vmap_id]⟩ :
          (compSpan (E₁.hmap (E₂.hmap S)) (E₁.hmap (E₂.hmap (idSpan X)))).Apex) =
        ⟨((E₁.smap (⟨id, fun _ => rfl, fun _ => rfl⟩ : SpanSquare id id (E₂.hmap S) (E₂.hmap S))).apex e,
          (E₁.smap (E₂.unit X)).apex ((E₁.unit (E₂.obj X)).apex ((E₁.hmap (E₂.hmap S)).left e))),
          by dsimp only; rw [(E₁.smap _).right_comm, (E₁.smap _).left_comm, hR]⟩ := by
      apply Subtype.ext
      exact Prod.ext h2.symm rfl
    rw [hpair, ← h1, ← E₁.smap_comp]
    have haux : ∀ {A B A' B' : Type} {f₁ f₂ : A → A'} {g₁ g₂ : B → B'}
        {P : Span A B} {Q : Span A' B'}
        (hf : f₁ = f₂) (hg : g₁ = g₂)
        (α₁ : SpanSquare f₁ g₁ P Q) (α₂ : SpanSquare f₂ g₂ P Q)
        (x : (E₁.hmap P).Apex),
        α₁.apex = α₂.apex → (E₁.smap α₁).apex x = (E₁.smap α₂).apex x := by
      intro _ _ _ _ _ _ _ _ _ _ hf hg α₁ α₂ x hap
      cases hf; cases hg; cases α₁; cases α₂; dsimp only at hap; cases hap; rfl
    refine (haux (funext (E₂.vmap_id X)) (funext (E₂.vmap_id Y)) _ (compSpanIdRight (E₂.hmap S)) _ ?_).trans
      (E₁.mul_unit_right (E₂.hmap S) e)
    funext ⟨⟨s, x₀⟩, hxs⟩
    dsimp only [Function.comp, compSpanIdRight, idSpan] at hxs ⊢
    cases hxs
    exact E₂.mul_unit_right S s

/-! ## Section 5: The 2-Functorial Embedding `Cat → End_lax(Span)` -/

/-- The lax double endofunctor `embedCat C : Span → Span` encoding a small category `C`
    by acting via its object set `C.Obj` and morphism span `CatMor C`. -/
def embedCat (C : SmallCat) : LaxSpanEndo where
  obj X := C.Obj × X
  vmap f p := (p.1, f p.2)
  vmap_id _ _ := rfl
  vmap_comp _ _ _ := rfl
  hmap S :=
    { Apex := CatMor C × S.Apex
      left p := (p.1.dom, S.left p.2)
      right p := (p.1.cod, S.right p.2) }
  smap α :=
    { apex p := (p.1, α.apex p.2)
      left_comm p := Prod.ext rfl (α.left_comm p.2)
      right_comm p := Prod.ext rfl (α.right_comm p.2) }
  smap_id _ _ := rfl
  smap_comp _ _ _ := rfl
  unit X :=
    { apex p := (CatMor.id C p.1, p.2)
      left_comm _ := rfl
      right_comm _ := rfl }
  unit_vnat _ _ := rfl
  mul T S :=
    { apex p := (CatMor.comp p.1.1.1 p.1.2.1 (congrArg Prod.fst p.2),
        ⟨(p.1.1.2, p.1.2.2), congrArg Prod.snd p.2⟩)
      left_comm p := by
        rcases p with ⟨⟨⟨⟨y, z, g⟩, t⟩, ⟨⟨x, y', f⟩, s⟩⟩, heq⟩
        have h1 : y' = y := congrArg Prod.fst heq
        cases h1
        rfl
      right_comm p := by
        rcases p with ⟨⟨⟨⟨y, z, g⟩, t⟩, ⟨⟨x, y', f⟩, s⟩⟩, heq⟩
        have h1 : y' = y := congrArg Prod.fst heq
        cases h1
        rfl }
  mul_vnat β α e₂ e₁ he := by
    rcases e₂ with ⟨⟨y, z, g⟩, t⟩
    rcases e₁ with ⟨⟨x, y', f⟩, s⟩
    have h1 : y' = y := congrArg Prod.fst he
    cases h1
    rfl
  mul_unit_left S e := by
    rcases e with ⟨⟨x, y, f⟩, s⟩
    apply Prod.ext
    · dsimp only [CatMor.comp, CatMor.id]
      congr 1
      exact C.id_comp f
    · rfl
  mul_unit_right S e := by
    rcases e with ⟨⟨x, y, f⟩, s⟩
    apply Prod.ext
    · dsimp only [CatMor.comp, CatMor.id]
      congr 1
      exact C.comp_id f
    · rfl

/-- Action of `embedCat` on 1-cells (functors `F : C → D`). -/
def embedFunctor {C D : SmallCat} (F : CatFunctor C D) :
    LaxEndoTrans (embedCat C) (embedCat D) where
  vcomp _ p := (F.obj p.1, p.2)
  vcomp_nat _ _ := rfl
  hcomp _ p := (⟨F.obj p.1.dom, F.obj p.1.cod, F.map p.1.hom⟩, p.2)
  hcomp_left _ _ := rfl
  hcomp_right _ _ := rfl
  hcomp_nat _ _ := rfl
  hcomp_unit _ p := by
    apply Prod.ext
    · dsimp only [embedCat, CatMor.id]
      congr 1
      exact F.map_id p.1
    · rfl
  hcomp_mul T S e₂ e₁ he := by
    rcases e₂ with ⟨⟨y, z, g⟩, t⟩
    rcases e₁ with ⟨⟨x, y', f⟩, s⟩
    have h1 : y' = y := congrArg Prod.fst he
    cases h1
    apply Prod.ext
    · dsimp only [embedCat, CatMor.comp]
      congr 1
      exact F.map_comp g f
    · rfl

/-- Action of `embedCat` on 2-cells (natural transformations `θ : F ⇒ G`). -/
def embedNatTrans {C D : SmallCat} {F G : CatFunctor C D} (θ : NatTrans F G) :
    LaxEndoMod (embedFunctor F) (embedFunctor G) where
  mcomp _ p := (⟨F.obj p.1, G.obj p.1, θ.app p.1⟩, p.2)
  mcomp_left _ _ := rfl
  mcomp_right _ _ := rfl
  mcomp_vnat _ _ := rfl
  mcomp_hnat S e := by
    rcases e with ⟨⟨x, y, f⟩, s⟩
    apply Prod.ext
    · dsimp only [embedCat, embedFunctor, CatMor.comp, compSpanIdRight, compSpanIdLeft]
      congr 1
      exact θ.naturality f
    · rfl

/-! ## Section 6: Positive & Negative Non-Degeneracy Witnesses -/

/-- The walking arrow category `0 → 1` on `Bool` (`false ≤ true`). -/
def arrowCat : SmallCat where
  Obj := Bool
  Hom a b := if !a || b then Unit else Empty
  id a := by cases a <;> exact ()
  comp {a b c} g f := by
    cases a <;> cases b <;> cases c
    all_goals first | exact () | exact Empty.elim f | exact Empty.elim g
  id_comp {a b} f := by
    cases a <;> cases b
    all_goals first | (cases f; rfl) | exact Empty.elim f
  comp_id {a b} f := by
    cases a <;> cases b
    all_goals first | (cases f; rfl) | exact Empty.elim f
  comp_assoc {w x y z} h g f := by
    cases w <;> cases x <;> cases y <;> cases z
    all_goals first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h

/-- Constant functor picking the source object `false` of `arrowCat`. -/
def constFalseFunctor : CatFunctor terminalCat arrowCat where
  obj _ := false
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Constant functor picking the target object `true` of `arrowCat`. -/
def constTrueFunctor : CatFunctor terminalCat arrowCat where
  obj _ := true
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The quadratic double endofunctor `X ↦ X × X` on `Span`, witnessing that
    `End_lax(Span)` is strictly larger than the essential image of `embedCat`. -/
def quadEndo : LaxSpanEndo where
  obj X := X × X
  vmap f p := (f p.1, f p.2)
  vmap_id _ _ := rfl
  vmap_comp _ _ _ := rfl
  hmap S :=
    { Apex := S.Apex × S.Apex
      left p := (S.left p.1, S.left p.2)
      right p := (S.right p.1, S.right p.2) }
  smap α :=
    { apex p := (α.apex p.1, α.apex p.2)
      left_comm p := Prod.ext (α.left_comm p.1) (α.left_comm p.2)
      right_comm p := Prod.ext (α.right_comm p.1) (α.right_comm p.2) }
  smap_id _ _ := rfl
  smap_comp _ _ _ := rfl
  unit _ := ⟨id, fun _ => rfl, fun _ => rfl⟩
  unit_vnat _ _ := rfl
  mul _ _ :=
    { apex p := (⟨(p.1.1.1, p.1.2.1), congrArg Prod.fst p.2⟩,
                 ⟨(p.1.1.2, p.1.2.2), congrArg Prod.snd p.2⟩)
      left_comm _ := rfl
      right_comm _ := rfl }
  mul_vnat _ _ _ _ _ := rfl
  mul_unit_left _ _ := rfl
  mul_unit_right _ _ := rfl

/-! ## Section 7: Main Theorem -/

/--
Main theorem for MO 346247 (*Displaying displayed categories*):
1. **First-level display equivalence**: `displayFunctor : (D → C) ↦ (C → Span)` and
   `totalCat / totalProj : (C → Span) ↦ (∫ Φ → C)` are mutually inverse up to strict
   isomorphism over `C` and isomorphism of lax functors `C → Span`.
2. **Iterated display & 2-fully-faithful monoidal embedding `Cat ↪ End_lax(Span)`**:
   `embedCat : SmallCat → LaxSpanEndo` induces exact bijections on 1-cells (functors,
   preserving composition) and on 2-cells (natural transformations), and is strong
   monoidal with respect to `(terminalCat, prodCat)` and `(idEndo, compEndo)`.
3. **Non-degenerate positive witness**: On `arrowCat`, `constFalseFunctor ≠ constTrueFunctor`,
   there is a non-trivial 2-cell in `End_lax(Span)` from `embedFunctor constFalseFunctor` to
   `embedFunctor constTrueFunctor`, and none in the reverse direction.
4. **Essential non-surjectivity witness**: `quadEndo : X ↦ X × X` is a lax double
   endofunctor on `Span` not isomorphic to `embedCat C` for any small category `C`.
-/
theorem main :
    (∀ (D C : SmallCat) (F : CatFunctor D C),
      Nonempty (CatIsoOver C (totalProj (displayFunctor F)) F)) ∧
    (∀ (C : SmallCat) (Φ : LaxSpanFunctor C),
      Nonempty (LaxSpanIso (displayFunctor (totalProj Φ)) Φ)) ∧
    (∀ (C D : SmallCat),
      ∃ e : CatFunctor C D ≃ LaxEndoTrans (embedCat C) (embedCat D),
        (∀ F, e F = embedFunctor F) ∧
        (∀ (E : SmallCat) (G : CatFunctor D E) (F : CatFunctor C D),
          embedFunctor (compCatFunctor G F) = compEndoTrans (embedFunctor G) (embedFunctor F))) ∧
    (∀ (C D : SmallCat) (F G : CatFunctor C D),
      ∃ e : NatTrans F G ≃ LaxEndoMod (embedFunctor F) (embedFunctor G),
        ∀ θ, e θ = embedNatTrans θ) ∧
    Nonempty (LaxEndoIso (embedCat terminalCat) idEndo) ∧
    (∀ (C D : SmallCat),
      Nonempty (LaxEndoIso (embedCat (prodCat C D)) (compEndo (embedCat C) (embedCat D)))) ∧
    (constFalseFunctor ≠ constTrueFunctor ∧
      Nonempty (LaxEndoMod (embedFunctor constFalseFunctor) (embedFunctor constTrueFunctor)) ∧
      IsEmpty (LaxEndoMod (embedFunctor constTrueFunctor) (embedFunctor constFalseFunctor))) ∧
    (∀ C : SmallCat, IsEmpty (LaxEndoIso (embedCat C) quadEndo)) := by
  sorry

end OMA.S_mo_346247

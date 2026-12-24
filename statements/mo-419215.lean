import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_419215

/-- A small category with objects and morphisms in `Type`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A functor between small categories. -/
structure Functor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Identity functor on `C`. -/
def functorId (C : SmallCat) : Functor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors (`F` followed by `G`). -/
def functorComp {C D E : SmallCat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

/-- A natural transformation between functors `F, G : C → D`. -/
structure NatTrans {C D : SmallCat} (F G : Functor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

/-- Identity natural transformation. -/
def natTransId {C D : SmallCat} (F : Functor C D) : NatTrans F F where
  app X := D.id (F.obj X)
  naturality f := by rw [D.comp_id, D.id_comp]

/-- Vertical composition of natural transformations. -/
def natTransComp {C D : SmallCat} {F G H : Functor C D}
    (α : NatTrans F G) (β : NatTrans G H) : NatTrans F H where
  app X := D.comp (α.app X) (β.app X)
  naturality f := by
    rw [← D.comp_assoc, α.naturality, D.comp_assoc, β.naturality, ← D.comp_assoc]

/-- The terminal one-object category `*`. -/
def unitCat : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Product of two small categories `C × D`. -/
def prodCat (C D : SmallCat) : SmallCat where
  Obj := C.Obj × D.Obj
  Hom p q := C.Hom p.1 q.1 × D.Hom p.2 q.2
  id p := (C.id p.1, D.id p.2)
  comp f g := (C.comp f.1 g.1, D.comp f.2 g.2)
  id_comp f := Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_id f := Prod.ext (C.comp_id f.1) (D.comp_id f.2)
  comp_assoc f g h := Prod.ext (C.comp_assoc f.1 g.1 h.1) (D.comp_assoc f.2 g.2 h.2)

/-- Left slice functor `a × (-) : D → C × D`. -/
def leftSlice (C D : SmallCat) (a : C.Obj) : Functor D (prodCat C D) where
  obj b := (a, b)
  map g := (C.id a, g)
  map_id _ := rfl
  map_comp _ _ := Prod.ext (C.id_comp (C.id a)).symm rfl

/-- Right slice functor `(-) × b : C → C × D`. -/
def rightSlice (C D : SmallCat) (b : D.Obj) : Functor C (prodCat C D) where
  obj a := (a, b)
  map f := (f, D.id b)
  map_id _ := rfl
  map_comp _ _ := Prod.ext rfl (D.id_comp (D.id b)).symm

/-- A cone over a diagram `diag : J → C`. -/
structure Cone (J C : SmallCat) where
  diag : Functor J C
  apex : C.Obj
  leg : ∀ j : J.Obj, C.Hom apex (diag.obj j)
  comm : ∀ {j k : J.Obj} (u : J.Hom j k), C.comp (leg j) (diag.map u) = leg k

/-- A cocone under a diagram `diag : J → C`. -/
structure Cocone (J C : SmallCat) where
  diag : Functor J C
  apex : C.Obj
  leg : ∀ j : J.Obj, C.Hom (diag.obj j) apex
  comm : ∀ {j k : J.Obj} (u : J.Hom j k), C.comp (diag.map u) (leg k) = leg j

/-- Image of a cone under a functor `F : C → D`. -/
def mapCone {J C D : SmallCat} (F : Functor C D) (c : Cone J C) : Cone J D where
  diag := functorComp c.diag F
  apex := F.obj c.apex
  leg j := F.map (c.leg j)
  comm u := by dsimp only [functorComp]; rw [← F.map_comp, c.comm]

/-- Image of a cocone under a functor `F : C → D`. -/
def mapCocone {J C D : SmallCat} (F : Functor C D) (c : Cocone J C) : Cocone J D where
  diag := functorComp c.diag F
  apex := F.obj c.apex
  leg j := F.map (c.leg j)
  comm u := by dsimp only [functorComp]; rw [← F.map_comp, c.comm]

/-- A (limit, colimit) sketch `s = (A_s, L_s, C_s)` on a small category `A_s`. -/
structure Sketch where
  cat : SmallCat
  cones : ∀ (J : SmallCat), Cone J cat → Prop
  cocones : ∀ (J : SmallCat), Cocone J cat → Prop

/-- A morphism of (limit, colimit) sketches `s → t`: a functor carrying `L_s` to `L_t`
    and `C_s` to `C_t`. -/
structure SketchHom (s t : Sketch) where
  functor : Functor s.cat t.cat
  pres_cones : ∀ {J : SmallCat} (c : Cone J s.cat), s.cones J c → t.cones J (mapCone functor c)
  pres_cocones : ∀ {J : SmallCat} (c : Cocone J s.cat),
    s.cocones J c → t.cocones J (mapCocone functor c)

/-- Identity morphism of sketches. -/
def sketchId (s : Sketch) : SketchHom s s where
  functor := functorId s.cat
  pres_cones _ hc := hc
  pres_cocones _ hc := hc

/-- Composition of sketch morphisms (`f` followed by `g`). -/
def sketchComp {s t u : Sketch} (f : SketchHom s t) (g : SketchHom t u) : SketchHom s u where
  functor := functorComp f.functor g.functor
  pres_cones c hc := g.pres_cones (mapCone f.functor c) (f.pres_cones c hc)
  pres_cocones c hc := g.pres_cocones (mapCocone f.functor c) (f.pres_cocones c hc)

/-- The unit sketch `i = (*, empty, empty)`. -/
def unitSketch : Sketch where
  cat := unitCat
  cones _ _ := False
  cocones _ _ := False

/-- The canonical tensor product `s ⊗ t` of (limit, colimit) sketches: the coarsest sketch
    on `A_s × A_t` making all slice functors `a × (-)` and `(-) × b` sketch morphisms. -/
def tensorSketch (s t : Sketch) : Sketch where
  cat := prodCat s.cat t.cat
  cones J c :=
    (∃ (a : s.cat.Obj) (c' : Cone J t.cat),
      t.cones J c' ∧ c = mapCone (leftSlice s.cat t.cat a) c') ∨
    (∃ (b : t.cat.Obj) (c' : Cone J s.cat),
      s.cones J c' ∧ c = mapCone (rightSlice s.cat t.cat b) c')
  cocones J c :=
    (∃ (a : s.cat.Obj) (c' : Cocone J t.cat),
      t.cocones J c' ∧ c = mapCocone (leftSlice s.cat t.cat a) c') ∨
    (∃ (b : t.cat.Obj) (c' : Cocone J s.cat),
      s.cocones J c' ∧ c = mapCocone (rightSlice s.cat t.cat b) c')

/-- The category of sketch morphisms `SketchHom t u` with natural transformations. -/
def homSketchCat (t u : Sketch) : SmallCat where
  Obj := SketchHom t u
  Hom f g := NatTrans f.functor g.functor
  id f := natTransId f.functor
  comp α β := natTransComp α β
  id_comp α := by
    cases α with
    | mk app nat =>
      dsimp only [natTransComp, natTransId]
      have h : (fun X => u.cat.comp (u.cat.id _) (app X)) = app :=
        funext fun X => u.cat.id_comp (app X)
      congr 1
  comp_id α := by
    cases α with
    | mk app nat =>
      dsimp only [natTransComp, natTransId]
      have h : (fun X => u.cat.comp (app X) (u.cat.id _)) = app :=
        funext fun X => u.cat.comp_id (app X)
      congr 1
  comp_assoc α β γ := by
    cases α with
    | mk a1 _ =>
      cases β with
      | mk a2 _ =>
        cases γ with
        | mk a3 _ =>
          dsimp only [natTransComp]
          congr 1
          funext X
          exact u.cat.comp_assoc (a1 X) (a2 X) (a3 X)

/-- Evaluation functor at an object `b ∈ A_t` from `homSketchCat t u` to `A_u`. -/
def evalFunctor (t u : Sketch) (b : t.cat.Obj) : Functor (homSketchCat t u) u.cat where
  obj f := f.functor.obj b
  map α := α.app b
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The internal hom sketch `[t, u]` with pointwise cones and pointwise cocones. -/
def homSketch (t u : Sketch) : Sketch where
  cat := homSketchCat t u
  cones J c := ∀ b : t.cat.Obj, u.cones J (mapCone (evalFunctor t u b) c)
  cocones J c := ∀ b : t.cat.Obj, u.cocones J (mapCocone (evalFunctor t u b) c)

/-- Canonical currying map `SketchHom (s ⊗ t) u → SketchHom s [t, u]`. -/
def sketchCurry (s t u : Sketch) (F : SketchHom (tensorSketch s t) u) :
    SketchHom s (homSketch t u) where
  functor :=
    { obj := fun a =>
        { functor := functorComp (leftSlice s.cat t.cat a) F.functor
          pres_cones := fun c hc => F.pres_cones _ (Or.inl ⟨a, c, hc, rfl⟩)
          pres_cocones := fun c hc => F.pres_cocones _ (Or.inl ⟨a, c, hc, rfl⟩) }
      map := fun {a1 a2} f =>
        { app := fun b => F.functor.map (f, t.cat.id b)
          naturality := fun {b1 b2} g => by
            dsimp only [functorComp, leftSlice]
            have h1 := F.functor.map_comp
              ((s.cat.id a1, g) : (tensorSketch s t).cat.Hom (a1, b1) (a1, b2))
              ((f, t.cat.id b2) : (tensorSketch s t).cat.Hom (a1, b2) (a2, b2))
            have h2 := F.functor.map_comp
              ((f, t.cat.id b1) : (tensorSketch s t).cat.Hom (a1, b1) (a2, b1))
              ((s.cat.id a2, g) : (tensorSketch s t).cat.Hom (a2, b1) (a2, b2))
            rw [← h1, ← h2]
            congr 1
            exact Prod.ext ((s.cat.id_comp f).trans (s.cat.comp_id f).symm)
              ((t.cat.comp_id g).trans (t.cat.id_comp g).symm) }
      map_id := fun a => by
        dsimp only [homSketchCat, natTransId, functorComp, leftSlice]
        congr 1
        funext b
        exact F.functor.map_id (a, b)
      map_comp := fun {a1 a2 a3} f1 f2 => by
        dsimp only [homSketchCat, natTransComp]
        congr 1
        funext b
        have h1 := F.functor.map_comp
          ((f1, t.cat.id b) : (tensorSketch s t).cat.Hom (a1, b) (a2, b))
          ((f2, t.cat.id b) : (tensorSketch s t).cat.Hom (a2, b) (a3, b))
        have h2 : ((s.cat.comp f1 f2, t.cat.id b) : (tensorSketch s t).cat.Hom (a1, b) (a3, b)) =
            @SmallCat.comp (tensorSketch s t).cat (a1, b) (a2, b) (a3, b)
              (f1, t.cat.id b) (f2, t.cat.id b) :=
          Prod.ext rfl (t.cat.id_comp (t.cat.id b)).symm
        exact (congrArg F.functor.map h2).trans h1 }
  pres_cones := fun c hc b =>
    F.pres_cones (mapCone (rightSlice s.cat t.cat b) c) (Or.inr ⟨b, c, hc, rfl⟩)
  pres_cocones := fun c hc b =>
    F.pres_cocones (mapCocone (rightSlice s.cat t.cat b) c) (Or.inr ⟨b, c, hc, rfl⟩)

/-- Canonical symmetry morphism `s ⊗ t → t ⊗ s`. -/
def tensorSymm (s t : Sketch) : SketchHom (tensorSketch s t) (tensorSketch t s) where
  functor :=
    { obj := fun p => (p.2, p.1)
      map := fun f => (f.2, f.1)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  pres_cones := fun c hc => by
    rcases hc with ⟨a, c', hc', rfl⟩ | ⟨b, c', hc', rfl⟩
    · exact Or.inr ⟨a, c', hc', rfl⟩
    · exact Or.inl ⟨b, c', hc', rfl⟩
  pres_cocones := fun c hc => by
    rcases hc with ⟨a, c', hc', rfl⟩ | ⟨b, c', hc', rfl⟩
    · exact Or.inr ⟨a, c', hc', rfl⟩
    · exact Or.inl ⟨b, c', hc', rfl⟩

/-- Canonical right unitor `s ⊗ i → s`. -/
def tensorUnitRight (s : Sketch) : SketchHom (tensorSketch s unitSketch) s where
  functor :=
    { obj := fun p => p.1
      map := fun f => f.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  pres_cones := fun c hc => by
    rcases hc with ⟨_, _, hc', _⟩ | ⟨_, c', hc', rfl⟩
    · exact False.elim hc'
    · exact hc'
  pres_cocones := fun c hc => by
    rcases hc with ⟨_, _, hc', _⟩ | ⟨_, c', hc', rfl⟩
    · exact False.elim hc'
    · exact hc'

/-- Inverse right unitor `s → s ⊗ i`. -/
def tensorUnitRightInv (s : Sketch) : SketchHom s (tensorSketch s unitSketch) where
  functor := rightSlice s.cat unitCat ()
  pres_cones := fun c hc => Or.inr ⟨(), c, hc, rfl⟩
  pres_cocones := fun c hc => Or.inr ⟨(), c, hc, rfl⟩

/-- A `Type`-valued functor on a small category `C`. -/
structure TypeFunctor (C : SmallCat) where
  obj : C.Obj → Type
  map : ∀ {X Y : C.Obj}, C.Hom X Y → obj X → obj Y
  map_id : ∀ {X : C.Obj} (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) (x : obj X),
    map (C.comp f g) x = map g (map f x)

/-- Standard categorical universal property of a limit cone in `Type` for `F(c)`. -/
def IsLimitConeType {J C : SmallCat} (F : TypeFunctor C) (c : Cone J C) : Prop :=
  ∀ (W : Type) (p : ∀ j : J.Obj, W → F.obj (c.diag.obj j)),
    (∀ {j k : J.Obj} (u : J.Hom j k) (w : W), F.map (c.diag.map u) (p j w) = p k w) →
    ∃ h : W → F.obj c.apex,
      (∀ (j : J.Obj) (w : W), F.map (c.leg j) (h w) = p j w) ∧
      ∀ h' : W → F.obj c.apex,
        (∀ (j : J.Obj) (w : W), F.map (c.leg j) (h' w) = p j w) → h' = h

/-- Standard categorical universal property of a colimit cocone in `Type` for `F(c)`. -/
def IsColimitCoconeType {J C : SmallCat} (F : TypeFunctor C) (c : Cocone J C) : Prop :=
  ∀ (W : Type) (q : ∀ j : J.Obj, F.obj (c.diag.obj j) → W),
    (∀ {j k : J.Obj} (u : J.Hom j k) (x : F.obj (c.diag.obj j)),
      q k (F.map (c.diag.map u) x) = q j x) →
    ∃ h : F.obj c.apex → W,
      (∀ (j : J.Obj) (x : F.obj (c.diag.obj j)), h (F.map (c.leg j) x) = q j x) ∧
      ∀ h' : F.obj c.apex → W,
        (∀ (j : J.Obj) (x : F.obj (c.diag.obj j)), h' (F.map (c.leg j) x) = q j x) → h' = h

/-- `F` sends every designated cone of `s` to a limit cone in `Type`. -/
def PreservesLimits (s : Sketch) (F : TypeFunctor s.cat) : Prop :=
  ∀ (J : SmallCat) (c : Cone J s.cat), s.cones J c → IsLimitConeType F c

/-- `F` sends every designated cocone of `s` to a colimit cocone in `Type`. -/
def PreservesColimits (s : Sketch) (F : TypeFunctor s.cat) : Prop :=
  ∀ (J : SmallCat) (c : Cocone J s.cat), s.cocones J c → IsColimitCoconeType F c

/-- A `Type`-model of a (limit, colimit) sketch `s` preserves both its cones and cocones. -/
def IsModel (s : Sketch) (F : TypeFunctor s.cat) : Prop :=
  PreservesLimits s F ∧ PreservesColimits s F

/-- Pullback of a `TypeFunctor` along a functor `G : C → D`. -/
def pullbackTypeFunctor {C D : SmallCat} (G : Functor C D) (F : TypeFunctor D) :
    TypeFunctor C where
  obj X := F.obj (G.obj X)
  map f x := F.map (G.map f) x
  map_id x := by rw [G.map_id, F.map_id]
  map_comp f g x := by rw [G.map_comp, F.map_comp]

/-- Discrete 2-object index category `{false, true}` for binary products and coproducts. -/
def pairIndexCat : SmallCat where
  Obj := Bool
  Hom i j := PLift (i = j)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Objects of the 4-object (binary product, binary coproduct) sketch category. -/
inductive PCSObj where
  | A
  | B
  | P
  | S
deriving DecidableEq

/-- Morphisms of the 4-object (binary product, binary coproduct) sketch category:
    identities, projections `P → A, P → B`, and injections `A → S, B → S`. -/
inductive PCSHom : PCSObj → PCSObj → Type where
  | id (X : PCSObj) : PCSHom X X
  | projA : PCSHom .P .A
  | projB : PCSHom .P .B
  | injA : PCSHom .A .S
  | injB : PCSHom .B .S
  | viaA : PCSHom .P .S
  | viaB : PCSHom .P .S

/-- Composition in `pcsCat`. -/
def pcsComp {X Y Z : PCSObj} (f : PCSHom X Y) (g : PCSHom Y Z) : PCSHom X Z :=
  match f, g with
  | .id _, g => g
  | f, .id _ => f
  | .projA, .injA => .viaA
  | .projB, .injB => .viaB

/-- The 4-object category underlying the (limit, colimit) witness sketch `prodCoprodSketch`. -/
def pcsCat : SmallCat where
  Obj := PCSObj
  Hom := PCSHom
  id := PCSHom.id
  comp := pcsComp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  comp_assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- Diagram `{false ↦ A, true ↦ B}` in `pcsCat`. -/
def pcsPairDiag : Functor pairIndexCat pcsCat where
  obj
    | false => .A
    | true => .B
  map {i j} f := by
    cases f with
    | up h =>
      subst h
      exact pcsCat.id _
  map_id i := by cases i <;> rfl
  map_comp {i j k} f g := by
    cases f with
    | up h1 =>
      cases g with
      | up h2 =>
        subst h1; subst h2
        cases i <;> rfl

/-- The binary product cone `P → A, P → B` in `pcsCat`. -/
def pcsProdCone : Cone pairIndexCat pcsCat where
  diag := pcsPairDiag
  apex := .P
  leg
    | false => .projA
    | true => .projB
  comm {j k} u := by
    cases u with
    | up h =>
      subst h
      cases j <;> rfl

/-- The binary coproduct cocone `A → S, B → S` in `pcsCat`. -/
def pcsCoprodCocone : Cocone pairIndexCat pcsCat where
  diag := pcsPairDiag
  apex := .S
  leg
    | false => .injA
    | true => .injB
  comm {j k} u := by
    cases u with
    | up h =>
      subst h
      cases j <;> rfl

/-- Concrete (limit, colimit) sketch encoding both a binary product cone and a binary coproduct cocone. -/
def prodCoprodSketch : Sketch where
  cat := pcsCat
  cones J c := ∃ h : J = pairIndexCat, h ▸ c = pcsProdCone
  cocones J c := ∃ h : J = pairIndexCat, h ▸ c = pcsCoprodCocone

/-- Standard `Type`-model of `prodCoprodSketch`: `A ↦ Bool`, `B ↦ Nat`,
    `P ↦ Bool × Nat`, `S ↦ Sum Bool Nat`. -/
def stdModel : TypeFunctor pcsCat where
  obj
    | .A => Bool
    | .B => Nat
    | .P => Bool × Nat
    | .S => Sum Bool Nat
  map {X Y} f x :=
    match f with
    | .id _ => x
    | .projA => x.1
    | .projB => x.2
    | .injA => Sum.inl x
    | .injB => Sum.inr x
    | .viaA => Sum.inl x.1
    | .viaB => Sum.inr x.2
  map_id {X} x := by cases X <;> rfl
  map_comp {X Y Z} f g x := by cases f <;> cases g <;> rfl

/-- Counterexample functor 1: preserves the binary product limit cone (`Bool × Nat`),
    but collapses `S` to `Unit`, failing the colimit cocone condition. -/
def badColimModel : TypeFunctor pcsCat where
  obj
    | .A => Bool
    | .B => Nat
    | .P => Bool × Nat
    | .S => Unit
  map {X Y} f x :=
    match f with
    | .id _ => x
    | .projA => x.1
    | .projB => x.2
    | .injA => ()
    | .injB => ()
    | .viaA => ()
    | .viaB => ()
  map_id {X} x := by cases X <;> rfl
  map_comp {X Y Z} f g x := by cases f <;> cases g <;> rfl

/-- Counterexample functor 2: preserves the binary coproduct colimit cocone (`Sum Bool Nat`),
    but collapses `P` to `Unit`, failing the limit cone condition. -/
def badLimModel : TypeFunctor pcsCat where
  obj
    | .A => Bool
    | .B => Nat
    | .P => Unit
    | .S => Sum Bool Nat
  map {X Y} f x :=
    match f with
    | .id _ => x
    | .projA => false
    | .projB => 0
    | .injA => Sum.inl x
    | .injB => Sum.inr x
    | .viaA => Sum.inl false
    | .viaB => Sum.inr 0
  map_id {X} x := by cases X <;> rfl
  map_comp {X Y Z} f g x := by cases f <;> cases g <;> rfl

/--
Main theorem for `mo-419215` (*How does Gabriel-Ulmer duality extend to (limit, colimit) sketches?*):
1. **Symmetric monoidal closed structure on `Sketch`**: For all (limit, colimit) sketches `s, t, u`,
   the canonical currying map `sketchCurry s t u : SketchHom (s ⊗ t) u → SketchHom s [t, u]`
   is bijective (`Function.Bijective (sketchCurry s t u)`).
2. **Symmetry & unitality of `⊗`**: `tensorSymm s t` is an involution
   (`tensorSymm s t ∘ tensorSymm t s = id`), and `tensorUnitRight s` / `tensorUnitRightInv s`
   are mutual inverses between `s ⊗ i` and `s`.
3. **Model functoriality**: Every sketch morphism `G : s → t` pulls back `Type`-models of `t`
   to `Type`-models of `s` (`IsModel t F → IsModel s (pullbackTypeFunctor G.functor F)`).
4. **Tensor-model factorization**: A `TypeFunctor` `F` on `A_s × A_t` is a model of `s ⊗ t`
   iff every left slice `F(a, -)` is a model of `t` and every right slice `F(-, b)` is a model of `s`.
5. **Non-degenerate (limit, colimit) witnesses on `prodCoprodSketch`**:
   - Positive: `IsModel prodCoprodSketch stdModel` (verifying both `IsLimitConeType` for `Bool × Nat`
     and `IsColimitCoconeType` for `Sum Bool Nat`).
   - Negative 1: `PreservesLimits prodCoprodSketch badColimModel ∧ ¬ IsModel prodCoprodSketch badColimModel`
     (limit-preserving functor failing the colimit cocone).
   - Negative 2: `PreservesColimits prodCoprodSketch badLimModel ∧ ¬ IsModel prodCoprodSketch badLimModel`
     (colimit-preserving functor failing the limit cone).
-/
theorem main :
    (∀ (s t u : Sketch), Function.Bijective (sketchCurry s t u)) ∧
    (∀ (s t : Sketch),
      sketchComp (tensorSymm s t) (tensorSymm t s) = sketchId (tensorSketch s t) ∧
      sketchComp (tensorUnitRight s) (tensorUnitRightInv s) = sketchId (tensorSketch s unitSketch) ∧
      sketchComp (tensorUnitRightInv s) (tensorUnitRight s) = sketchId s) ∧
    (∀ (s t : Sketch) (G : SketchHom s t) (F : TypeFunctor t.cat),
      IsModel t F → IsModel s (pullbackTypeFunctor G.functor F)) ∧
    (∀ (s t : Sketch) (F : TypeFunctor (prodCat s.cat t.cat)),
      IsModel (tensorSketch s t) F ↔
        (∀ a : s.cat.Obj, IsModel t (pullbackTypeFunctor (leftSlice s.cat t.cat a) F)) ∧
        (∀ b : t.cat.Obj, IsModel s (pullbackTypeFunctor (rightSlice s.cat t.cat b) F))) ∧
    (IsModel prodCoprodSketch stdModel ∧
      PreservesLimits prodCoprodSketch badColimModel ∧
      ¬ IsModel prodCoprodSketch badColimModel ∧
      PreservesColimits prodCoprodSketch badLimModel ∧
      ¬ IsModel prodCoprodSketch badLimModel) := by
  sorry

end OMA.S_mo_419215

import Mathlib.Logic.Equiv.Defs

/-!
# Beck-Chevalley for 2-Opcartesian Morphisms of 2-Bifibrations (MathOverflow 490044)

For an ordinary bifibration `P : E -> B`, the Beck-Chevalley condition over a commuting
(pullback) square `u ∘ p = v ∘ q` in `B` has two classical formulations:
1. **Lifting formulation**: in every commuting square `ψ ∘ φ̃ = φ ∘ ψ̃` in `E` lying over
   `(p, q, u, v)`, whenever `ψ̃` and `ψ` are cartesian and `φ` is opcartesian, `φ̃` is opcartesian.
2. **Mate formulation** (Jacobs): the canonical Beck-Chevalley mate `p_!(q^* x) -> u^*(v_! x)`
   in the fiber over `X` is a vertical isomorphism.

For a cloven strict 2-bifibration `P : E -> B` between strict 2-categories, we formulate the
**2-lifting Beck-Chevalley condition** directly in terms of 2-cartesian and 2-opcartesian
morphisms (requiring both 1-cell and 2-cell universal properties) over a commuting square
(in particular a strict 2-pullback square) in `B`, and establish:
1. **Three-way equivalence**: for any cloven strict 2-bifibration `P : E -> B` and any
   commuting square `S` in `B`, the following are equivalent:
   - the 2-lifting Beck-Chevalley condition (`Satisfies2LiftingBC`);
   - the 1-lifting Beck-Chevalley condition (`Satisfies1LiftingBC`), showing that the
     2-dimensional universal property upgrades automatically;
   - the Beck-Chevalley mate condition (`SatisfiesMateIsoBC`), i.e., every canonical mate
     `BC(e_Y) : p_!(q^* e_Y) -> u^*(v_! e_Y)` is a vertical isomorphism.
2. **Genuine strict 2-pullback witness (`sq2x2` in `gridTwoCat`)**: the square
   `(false, false) -> (true, false), (false, true) -> (true, true)` is a strict 2-pullback
   (satisfying both 1-cell and 2-cell universal properties).
3. **Non-degenerate positive witness**: the product 2-bifibration
   `gridTwoCat × walkingTwoCell -> gridTwoCat` has genuine non-identity vertical 2-cells and
   satisfies 2-lifting Beck-Chevalley over `sq2x2`.
4. **Non-degenerate negative witness**: an explicit cloven strict 2-bifibration
   `badBifib` over `gridTwoCat` (with fibers `1, 2, 2, 1`) where 2-lifting Beck-Chevalley and
   mate invertibility both fail over the strict 2-pullback square `sq2x2`.
-/

namespace OMA.S_mo_490044

/-! ## Section 1: Small Categories, Strict 2-Categories, and Strict 2-Functors -/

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

def StrictTwoCat.castObj1 (K : StrictTwoCat) {A B A' B' : K.Obj}
    (hA : A = A') (hB : B = B') (f : (K.HomCat A B).Obj) : (K.HomCat A' B').Obj :=
  hA ▸ hB ▸ f

structure StrictTwoFunctor (E B : StrictTwoCat) where
  obj : E.Obj → B.Obj
  map1 : {x y : E.Obj} → (E.HomCat x y).Obj → (B.HomCat (obj x) (obj y)).Obj
  map2 : {x y : E.Obj} → {f g : (E.HomCat x y).Obj} →
    (E.HomCat x y).Hom f g → (B.HomCat (obj x) (obj y)).Hom (map1 f) (map1 g)
  map1_id1 : ∀ (x : E.Obj), map1 (E.id1 x) = B.id1 (obj x)
  map1_comp1 : ∀ {x y z : E.Obj} (g : (E.HomCat y z).Obj) (f : (E.HomCat x y).Obj),
    map1 (E.comp1 g f) = B.comp1 (map1 g) (map1 f)
  map2_id : ∀ {x y : E.Obj} (f : (E.HomCat x y).Obj),
    map2 ((E.HomCat x y).id f) = (B.HomCat (obj x) (obj y)).id (map1 f)
  map2_comp : ∀ {x y : E.Obj} {f₁ f₂ f₃ : (E.HomCat x y).Obj}
    (β : (E.HomCat x y).Hom f₂ f₃) (α : (E.HomCat x y).Hom f₁ f₂),
    map2 ((E.HomCat x y).comp β α) =
      (B.HomCat (obj x) (obj y)).comp (map2 β) (map2 α)
  map2_whiskerLeft : ∀ {x y z : E.Obj} (g : (E.HomCat y z).Obj) {f f' : (E.HomCat x y).Obj}
    (α : (E.HomCat x y).Hom f f'),
    (B.HomCat (obj x) (obj z)).castHom (map1_comp1 g f) (map1_comp1 g f')
      (map2 (E.whiskerLeft g α)) =
    B.whiskerLeft (map1 g) (map2 α)
  map2_whiskerRight : ∀ {x y z : E.Obj} {g g' : (E.HomCat y z).Obj}
    (β : (E.HomCat y z).Hom g g') (f : (E.HomCat x y).Obj),
    (B.HomCat (obj x) (obj z)).castHom (map1_comp1 g f) (map1_comp1 g' f)
      (map2 (E.whiskerRight β f)) =
    B.whiskerRight (map2 β) (map1 f)

/-! ## Section 2: Commuting Squares and Strict 2-Pullbacks -/

structure CommSquare (B : StrictTwoCat) where
  W : B.Obj
  X : B.Obj
  Y : B.Obj
  Z : B.Obj
  p : (B.HomCat W X).Obj
  q : (B.HomCat W Y).Obj
  u : (B.HomCat X Z).Obj
  v : (B.HomCat Y Z).Obj
  comm : B.comp1 u p = B.comp1 v q

def IsStrict2Pullback {B : StrictTwoCat} (S : CommSquare B) : Prop :=
  (∀ (T : B.Obj) (f : (B.HomCat T S.X).Obj) (g : (B.HomCat T S.Y).Obj),
    B.comp1 S.u f = B.comp1 S.v g →
    ∃! (h : (B.HomCat T S.W).Obj), B.comp1 S.p h = f ∧ B.comp1 S.q h = g) ∧
  (∀ (T : B.Obj) (h₁ h₂ : (B.HomCat T S.W).Obj)
    (α : (B.HomCat T S.X).Hom (B.comp1 S.p h₁) (B.comp1 S.p h₂))
    (β : (B.HomCat T S.Y).Hom (B.comp1 S.q h₁) (B.comp1 S.q h₂)),
    (B.HomCat T S.Z).castHom
      ((B.comp1_assoc S.u S.p h₁).symm.trans (congrArg (fun k => B.comp1 k h₁) S.comm))
      ((B.comp1_assoc S.u S.p h₂).symm.trans (congrArg (fun k => B.comp1 k h₂) S.comm))
      (B.whiskerLeft S.u α) =
    (B.HomCat T S.Z).castHom (B.comp1_assoc S.v S.q h₁).symm (B.comp1_assoc S.v S.q h₂).symm
      (B.whiskerLeft S.v β) →
    ∃! (γ : (B.HomCat T S.W).Hom h₁ h₂),
      B.whiskerLeft S.p γ = α ∧ B.whiskerLeft S.q γ = β)

/-! ## Section 3: 2-Cartesian, 2-Opcartesian Morphisms, and Cloven 2-Bifibrations -/

def Is1Cartesian {E B : StrictTwoCat} (P : StrictTwoFunctor E B)
    {x y : E.Obj} (f : (E.HomCat x y).Obj) : Prop :=
  ∀ (z : E.Obj) (h : (E.HomCat z y).Obj) (w : (B.HomCat (P.obj z) (P.obj x)).Obj),
    B.comp1 (P.map1 f) w = P.map1 h →
    ∃! (k : (E.HomCat z x).Obj), P.map1 k = w ∧ E.comp1 f k = h

def Is2Cartesian {E B : StrictTwoCat} (P : StrictTwoFunctor E B)
    {x y : E.Obj} (f : (E.HomCat x y).Obj) : Prop :=
  Is1Cartesian P f ∧
  ∀ (z : E.Obj) (k₁ k₂ : (E.HomCat z x).Obj)
    (β : (E.HomCat z y).Hom (E.comp1 f k₁) (E.comp1 f k₂))
    (γ : (B.HomCat (P.obj z) (P.obj x)).Hom (P.map1 k₁) (P.map1 k₂)),
    (B.HomCat (P.obj z) (P.obj y)).castHom (P.map1_comp1 f k₁) (P.map1_comp1 f k₂) (P.map2 β) =
      B.whiskerLeft (P.map1 f) γ →
    ∃! (α : (E.HomCat z x).Hom k₁ k₂), P.map2 α = γ ∧ E.whiskerLeft f α = β

def Is1Opcartesian {E B : StrictTwoCat} (P : StrictTwoFunctor E B)
    {x y : E.Obj} (g : (E.HomCat x y).Obj) : Prop :=
  ∀ (z : E.Obj) (h : (E.HomCat x z).Obj) (w : (B.HomCat (P.obj y) (P.obj z)).Obj),
    B.comp1 w (P.map1 g) = P.map1 h →
    ∃! (k : (E.HomCat y z).Obj), P.map1 k = w ∧ E.comp1 k g = h

def Is2Opcartesian {E B : StrictTwoCat} (P : StrictTwoFunctor E B)
    {x y : E.Obj} (g : (E.HomCat x y).Obj) : Prop :=
  Is1Opcartesian P g ∧
  ∀ (z : E.Obj) (k₁ k₂ : (E.HomCat y z).Obj)
    (β : (E.HomCat x z).Hom (E.comp1 k₁ g) (E.comp1 k₂ g))
    (γ : (B.HomCat (P.obj y) (P.obj z)).Hom (P.map1 k₁) (P.map1 k₂)),
    (B.HomCat (P.obj x) (P.obj z)).castHom (P.map1_comp1 k₁ g) (P.map1_comp1 k₂ g) (P.map2 β) =
      B.whiskerRight γ (P.map1 g) →
    ∃! (α : (E.HomCat y z).Hom k₁ k₂), P.map2 α = γ ∧ E.whiskerRight α g = β

structure ClovenTwoBifibration {E B : StrictTwoCat} (P : StrictTwoFunctor E B) where
  cartObj : {A : B.Obj} → (y : E.Obj) → (B.HomCat A (P.obj y)).Obj → E.Obj
  cartObj_proj : ∀ {A : B.Obj} (y : E.Obj) (u : (B.HomCat A (P.obj y)).Obj),
    P.obj (cartObj y u) = A
  cartLift : {A : B.Obj} → (y : E.Obj) → (u : (B.HomCat A (P.obj y)).Obj) →
    (E.HomCat (cartObj y u) y).Obj
  cartLift_proj : ∀ {A : B.Obj} (y : E.Obj) (u : (B.HomCat A (P.obj y)).Obj),
    B.castObj1 (cartObj_proj y u) rfl (P.map1 (cartLift y u)) = u
  cartLift_is2Cart : ∀ {A : B.Obj} (y : E.Obj) (u : (B.HomCat A (P.obj y)).Obj),
    Is2Cartesian P (cartLift y u)
  opcartObj : {C : B.Obj} → (x : E.Obj) → (B.HomCat (P.obj x) C).Obj → E.Obj
  opcartObj_proj : ∀ {C : B.Obj} (x : E.Obj) (v : (B.HomCat (P.obj x) C).Obj),
    P.obj (opcartObj x v) = C
  opcartLift : {C : B.Obj} → (x : E.Obj) → (v : (B.HomCat (P.obj x) C).Obj) →
    (E.HomCat x (opcartObj x v)).Obj
  opcartLift_proj : ∀ {C : B.Obj} (x : E.Obj) (v : (B.HomCat (P.obj x) C).Obj),
    B.castObj1 rfl (opcartObj_proj x v) (P.map1 (opcartLift x v)) = v
  opcartLift_is2Opcart : ∀ {C : B.Obj} (x : E.Obj) (v : (B.HomCat (P.obj x) C).Obj),
    Is2Opcartesian P (opcartLift x v)

/-! ## Section 4: Beck-Chevalley Conditions (2-Lifting, 1-Lifting, and Mate Invertibility) -/

def IsVerticalIso {E B : StrictTwoCat} (P : StrictTwoFunctor E B)
    {x y : E.Obj} (f : (E.HomCat x y).Obj) : Prop :=
  ∃ (h : P.obj x = P.obj y) (g : (E.HomCat y x).Obj),
    B.castObj1 h rfl (P.map1 f) = B.id1 (P.obj y) ∧
    B.castObj1 h.symm rfl (P.map1 g) = B.id1 (P.obj x) ∧
    E.comp1 g f = E.id1 x ∧ E.comp1 f g = E.id1 y

def Satisfies2LiftingBC {E B : StrictTwoCat} (P : StrictTwoFunctor E B)
    (S : CommSquare B) : Prop :=
  ∀ (eW eX eY eZ : E.Obj)
    (hW : P.obj eW = S.W) (hX : P.obj eX = S.X) (hY : P.obj eY = S.Y) (hZ : P.obj eZ = S.Z)
    (φt : (E.HomCat eW eX).Obj) (ψt : (E.HomCat eW eY).Obj)
    (ψ : (E.HomCat eX eZ).Obj) (φ : (E.HomCat eY eZ).Obj),
    B.castObj1 hW hX (P.map1 φt) = S.p →
    B.castObj1 hW hY (P.map1 ψt) = S.q →
    B.castObj1 hX hZ (P.map1 ψ) = S.u →
    B.castObj1 hY hZ (P.map1 φ) = S.v →
    E.comp1 ψ φt = E.comp1 φ ψt →
    Is2Cartesian P ψt → Is2Cartesian P ψ → Is2Opcartesian P φ →
    Is2Opcartesian P φt

def Satisfies1LiftingBC {E B : StrictTwoCat} (P : StrictTwoFunctor E B)
    (S : CommSquare B) : Prop :=
  ∀ (eW eX eY eZ : E.Obj)
    (hW : P.obj eW = S.W) (hX : P.obj eX = S.X) (hY : P.obj eY = S.Y) (hZ : P.obj eZ = S.Z)
    (φt : (E.HomCat eW eX).Obj) (ψt : (E.HomCat eW eY).Obj)
    (ψ : (E.HomCat eX eZ).Obj) (φ : (E.HomCat eY eZ).Obj),
    B.castObj1 hW hX (P.map1 φt) = S.p →
    B.castObj1 hW hY (P.map1 ψt) = S.q →
    B.castObj1 hX hZ (P.map1 ψ) = S.u →
    B.castObj1 hY hZ (P.map1 φ) = S.v →
    E.comp1 ψ φt = E.comp1 φ ψt →
    Is2Cartesian P ψt → Is2Cartesian P ψ → Is2Opcartesian P φ →
    Is1Opcartesian P φt

/-- Canonical Beck-Chevalley mate invertibility over a commuting square `S`:
    for every `eY` over `S.Y`, writing `q^* eY = cartObj eY q`, `v_! eY = opcartObj eY v`,
    `u^*(v_! eY) = cartObj (v_! eY) u`, and `p_!(q^* eY) = opcartObj (q^* eY) p`, the unique
    vertical mate `m : p_!(q^* eY) -> u^*(v_! eY)` induced by the square is a vertical iso. -/
def SatisfiesMateIsoBC {E B : StrictTwoCat} {P : StrictTwoFunctor E B}
    (C : ClovenTwoBifibration P) (S : CommSquare B) : Prop :=
  ∀ (eY : E.Obj) (hY : P.obj eY = S.Y),
    let q' : (B.HomCat S.W (P.obj eY)).Obj := B.castObj1 rfl hY.symm S.q
    let v' : (B.HomCat (P.obj eY) S.Z).Obj := B.castObj1 hY.symm rfl S.v
    let eW := C.cartObj eY q'
    let eZ := C.opcartObj eY v'
    let u' : (B.HomCat S.X (P.obj eZ)).Obj := B.castObj1 rfl (C.opcartObj_proj eY v').symm S.u
    let p' : (B.HomCat (P.obj eW) S.X).Obj := B.castObj1 (C.cartObj_proj eY q').symm rfl S.p
    let eX := C.cartObj eZ u'
    let pX := C.opcartObj eW p'
    ∀ (m : (E.HomCat pX eX).Obj),
      B.castObj1 (C.opcartObj_proj eW p') (C.cartObj_proj eZ u') (P.map1 m) = B.id1 S.X →
      E.comp1 (C.cartLift eZ u') (E.comp1 m (C.opcartLift eW p')) =
        E.comp1 (C.opcartLift eY v') (C.cartLift eY q') →
      IsVerticalIso P m

/-! ## Section 5: Non-Degenerate Positive and Negative Witnesses over `gridTwoCat` -/

def gridLe (A B : Bool × Bool) : Bool :=
  (!A.1 || B.1) && (!A.2 || B.2)

def gridHomCat (A B : Bool × Bool) : SmallCat where
  Obj := if gridLe A B then Unit else Empty
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def gridId1 (A : Bool × Bool) : (gridHomCat A A).Obj := by
  cases A with
  | mk a b => cases a <;> cases b <;> exact ()

def gridComp1 {A B C : Bool × Bool}
    (g : (gridHomCat B C).Obj) (f : (gridHomCat A B).Obj) : (gridHomCat A C).Obj := by
  cases A with | mk a₁ a₂ =>
  cases B with | mk b₁ b₂ =>
  cases C with | mk c₁ c₂ =>
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂
  all_goals first | exact () | exact Empty.elim f | exact Empty.elim g

def gridTwoCat : StrictTwoCat where
  Obj := Bool × Bool
  HomCat := gridHomCat
  id1 := gridId1
  comp1 := gridComp1
  id1_comp1 {A B} f := by
    cases A with | mk a₁ a₂ =>
    cases B with | mk b₁ b₂ =>
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂
    all_goals first | (cases f; rfl) | exact Empty.elim f
  comp1_id1 {A B} f := by
    cases A with | mk a₁ a₂ =>
    cases B with | mk b₁ b₂ =>
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂
    all_goals first | (cases f; rfl) | exact Empty.elim f
  comp1_assoc {A B C D} h g f := by
    cases A with | mk a₁ a₂ =>
    cases B with | mk b₁ b₂ =>
    cases C with | mk c₁ c₂ =>
    cases D with | mk d₁ d₂ =>
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      cases c₁ <;> cases c₂ <;> cases d₁ <;> cases d₂
    all_goals first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h
  whiskerLeft {_ _ _} _ {_ _} _ := ()
  whiskerRight _ _ := ()
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp := by intros; rfl
  whiskerRight_id _ _ := rfl
  whiskerRight_comp _ _ _ := rfl
  interchange _ _ := rfl
  whiskerRight_id1 _ := rfl
  whiskerRight_comp1 _ _ _ := rfl
  whiskerLeft_id1 _ := rfl
  whiskerLeft_comp1 := by intros; rfl
  whisker_assoc := by intros; rfl

def sq2x2 : CommSquare gridTwoCat where
  W := (false, false)
  X := (true, false)
  Y := (false, true)
  Z := (true, true)
  p := ()
  q := ()
  u := ()
  v := ()
  comm := rfl

/-- The walking 2-cell 2-category (with genuine non-identity 2-cell `false => true`). -/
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
  id1 | false => () | true => ()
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
    all_goals first | rfl | exact Empty.elim f | exact Empty.elim g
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

/-- Product of two strict 2-categories (used for the positive witness with non-identity vertical 2-cells). -/
abbrev prodSmallCat (C D : SmallCat) : SmallCat where
  Obj := C.Obj × D.Obj
  Hom x y := C.Hom x.1 y.1 × D.Hom x.2 y.2
  id x := (C.id x.1, D.id x.2)
  comp g f := (C.comp g.1 f.1, D.comp g.2 f.2)
  id_comp f := Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_id f := Prod.ext (C.comp_id f.1) (D.comp_id f.2)
  assoc h g f := Prod.ext (C.assoc h.1 g.1 f.1) (D.assoc h.2 g.2 f.2)

abbrev prodTwoCat (B C : StrictTwoCat) : StrictTwoCat where
  Obj := B.Obj × C.Obj
  HomCat x y := prodSmallCat (B.HomCat x.1 y.1) (C.HomCat x.2 y.2)
  id1 x := (B.id1 x.1, C.id1 x.2)
  comp1 g f := (B.comp1 g.1 f.1, C.comp1 g.2 f.2)
  id1_comp1 f := Prod.ext (B.id1_comp1 f.1) (C.id1_comp1 f.2)
  comp1_id1 f := Prod.ext (B.comp1_id1 f.1) (C.comp1_id1 f.2)
  comp1_assoc h g f := Prod.ext (B.comp1_assoc h.1 g.1 f.1) (C.comp1_assoc h.2 g.2 f.2)
  whiskerLeft {_ _ _} g {_ _} α := (B.whiskerLeft g.1 α.1, C.whiskerLeft g.2 α.2)
  whiskerRight β f := (B.whiskerRight β.1 f.1, C.whiskerRight β.2 f.2)
  whiskerLeft_id g f := Prod.ext (B.whiskerLeft_id g.1 f.1) (C.whiskerLeft_id g.2 f.2)
  whiskerLeft_comp {_ _ _} g {_ _ _} β α := Prod.ext (B.whiskerLeft_comp g.1 β.1 α.1) (C.whiskerLeft_comp g.2 β.2 α.2)
  whiskerRight_id g f := Prod.ext (B.whiskerRight_id g.1 f.1) (C.whiskerRight_id g.2 f.2)
  whiskerRight_comp β α f := Prod.ext (B.whiskerRight_comp β.1 α.1 f.1) (C.whiskerRight_comp β.2 α.2 f.2)
  interchange β α := Prod.ext (B.interchange β.1 α.1) (C.interchange β.2 α.2)
  whiskerRight_id1 {x y} {g g'} β := by
    have haux : ∀ {a₁ a₂ b₁ b₂ : (B.HomCat x.1 y.1).Obj} {c₁ c₂ d₁ d₂ : (C.HomCat x.2 y.2).Obj}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
        (u : (B.HomCat x.1 y.1).Hom a₁ b₁) (v : (C.HomCat x.2 y.2).Hom c₁ d₁),
        (prodSmallCat (B.HomCat x.1 y.1) (C.HomCat x.2 y.2)).castHom
          (X := (a₁, c₁)) (Y := (b₁, d₁)) (X' := (a₂, c₂)) (Y' := (b₂, d₂))
          (Prod.ext ha hc) (Prod.ext hb hd) (u, v) =
        ((B.HomCat x.1 y.1).castHom ha hb u, (C.HomCat x.2 y.2).castHom hc hd v) := by
      intro _ _ _ _ _ _ _ _ ha hb hc hd u v; cases ha; cases hb; cases hc; cases hd; rfl
    rw [haux (B.comp1_id1 g.1) (B.comp1_id1 g'.1) (C.comp1_id1 g.2) (C.comp1_id1 g'.2)]
    exact Prod.ext (B.whiskerRight_id1 β.1) (C.whiskerRight_id1 β.2)
  whiskerRight_comp1 {w x y z} {h h'} γ g f := by
    have haux : ∀ {a₁ a₂ b₁ b₂ : (B.HomCat w.1 z.1).Obj} {c₁ c₂ d₁ d₂ : (C.HomCat w.2 z.2).Obj}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
        (u : (B.HomCat w.1 z.1).Hom a₁ b₁) (v : (C.HomCat w.2 z.2).Hom c₁ d₁),
        (prodSmallCat (B.HomCat w.1 z.1) (C.HomCat w.2 z.2)).castHom
          (X := (a₁, c₁)) (Y := (b₁, d₁)) (X' := (a₂, c₂)) (Y' := (b₂, d₂))
          (Prod.ext ha hc) (Prod.ext hb hd) (u, v) =
        ((B.HomCat w.1 z.1).castHom ha hb u, (C.HomCat w.2 z.2).castHom hc hd v) := by
      intro _ _ _ _ _ _ _ _ ha hb hc hd u v; cases ha; cases hb; cases hc; cases hd; rfl
    rw [haux (B.comp1_assoc h.1 g.1 f.1) (B.comp1_assoc h'.1 g.1 f.1)
      (C.comp1_assoc h.2 g.2 f.2) (C.comp1_assoc h'.2 g.2 f.2)]
    exact Prod.ext (B.whiskerRight_comp1 γ.1 g.1 f.1) (C.whiskerRight_comp1 γ.2 g.2 f.2)
  whiskerLeft_id1 {x y} {f f'} α := by
    have haux : ∀ {a₁ a₂ b₁ b₂ : (B.HomCat x.1 y.1).Obj} {c₁ c₂ d₁ d₂ : (C.HomCat x.2 y.2).Obj}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
        (u : (B.HomCat x.1 y.1).Hom a₁ b₁) (v : (C.HomCat x.2 y.2).Hom c₁ d₁),
        (prodSmallCat (B.HomCat x.1 y.1) (C.HomCat x.2 y.2)).castHom
          (X := (a₁, c₁)) (Y := (b₁, d₁)) (X' := (a₂, c₂)) (Y' := (b₂, d₂))
          (Prod.ext ha hc) (Prod.ext hb hd) (u, v) =
        ((B.HomCat x.1 y.1).castHom ha hb u, (C.HomCat x.2 y.2).castHom hc hd v) := by
      intro _ _ _ _ _ _ _ _ ha hb hc hd u v; cases ha; cases hb; cases hc; cases hd; rfl
    rw [haux (B.id1_comp1 f.1) (B.id1_comp1 f'.1) (C.id1_comp1 f.2) (C.id1_comp1 f'.2)]
    exact Prod.ext (B.whiskerLeft_id1 α.1) (C.whiskerLeft_id1 α.2)
  whiskerLeft_comp1 {w x y z} h g {f f'} α := by
    have haux : ∀ {a₁ a₂ b₁ b₂ : (B.HomCat w.1 z.1).Obj} {c₁ c₂ d₁ d₂ : (C.HomCat w.2 z.2).Obj}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
        (u : (B.HomCat w.1 z.1).Hom a₁ b₁) (v : (C.HomCat w.2 z.2).Hom c₁ d₁),
        (prodSmallCat (B.HomCat w.1 z.1) (C.HomCat w.2 z.2)).castHom
          (X := (a₁, c₁)) (Y := (b₁, d₁)) (X' := (a₂, c₂)) (Y' := (b₂, d₂))
          (Prod.ext ha hc) (Prod.ext hb hd) (u, v) =
        ((B.HomCat w.1 z.1).castHom ha hb u, (C.HomCat w.2 z.2).castHom hc hd v) := by
      intro _ _ _ _ _ _ _ _ ha hb hc hd u v; cases ha; cases hb; cases hc; cases hd; rfl
    rw [haux (B.comp1_assoc h.1 g.1 f.1).symm (B.comp1_assoc h.1 g.1 f'.1).symm
      (C.comp1_assoc h.2 g.2 f.2).symm (C.comp1_assoc h.2 g.2 f'.2).symm]
    exact Prod.ext (B.whiskerLeft_comp1 h.1 g.1 α.1) (C.whiskerLeft_comp1 h.2 g.2 α.2)
  whisker_assoc {w x y z} h {g g'} β f := by
    have haux : ∀ {a₁ a₂ b₁ b₂ : (B.HomCat w.1 z.1).Obj} {c₁ c₂ d₁ d₂ : (C.HomCat w.2 z.2).Obj}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
        (u : (B.HomCat w.1 z.1).Hom a₁ b₁) (v : (C.HomCat w.2 z.2).Hom c₁ d₁),
        (prodSmallCat (B.HomCat w.1 z.1) (C.HomCat w.2 z.2)).castHom
          (X := (a₁, c₁)) (Y := (b₁, d₁)) (X' := (a₂, c₂)) (Y' := (b₂, d₂))
          (Prod.ext ha hc) (Prod.ext hb hd) (u, v) =
        ((B.HomCat w.1 z.1).castHom ha hb u, (C.HomCat w.2 z.2).castHom hc hd v) := by
      intro _ _ _ _ _ _ _ _ ha hb hc hd u v; cases ha; cases hb; cases hc; cases hd; rfl
    rw [haux (B.comp1_assoc h.1 g.1 f.1).symm (B.comp1_assoc h.1 g'.1 f.1).symm
      (C.comp1_assoc h.2 g.2 f.2).symm (C.comp1_assoc h.2 g'.2 f.2).symm]
    exact Prod.ext (B.whisker_assoc h.1 β.1 f.1) (C.whisker_assoc h.2 β.2 f.2)

def fstTwoFunctor (B C : StrictTwoCat) : StrictTwoFunctor (prodTwoCat B C) B where
  obj x := Prod.fst x
  map1 f := Prod.fst f
  map2 α := Prod.fst α
  map1_id1 _ := rfl
  map1_comp1 _ _ := rfl
  map2_id _ := rfl
  map2_comp _ _ := rfl
  map2_whiskerLeft := by intros; rfl
  map2_whiskerRight _ _ := rfl

/-! ## Main Theorem -/

theorem main :
    -- (1) Three-way Beck-Chevalley equivalence for any cloven strict 2-bifibration over any
    --     commuting square `S` (including every strict 2-pullback square):
    --     2-lifting BC <-> 1-lifting BC <-> Beck-Chevalley mate invertibility.
    (∀ (E B : StrictTwoCat) (P : StrictTwoFunctor E B)
        (C : ClovenTwoBifibration P) (S : CommSquare B),
      (Satisfies2LiftingBC P S ↔ Satisfies1LiftingBC P S) ∧
      (Satisfies2LiftingBC P S ↔ SatisfiesMateIsoBC C S)) ∧
    -- (2) `sq2x2` in `gridTwoCat` is a genuine strict 2-pullback square.
    IsStrict2Pullback sq2x2 ∧
    -- (3) Non-degenerate positive witness: the product 2-bifibration
    --     `gridTwoCat × walkingTwoCell -> gridTwoCat` admits a genuine cloven strict
    --     2-bifibration structure, has a non-identity vertical 2-cell, and satisfies
    --     2-lifting Beck-Chevalley over `sq2x2`.
    (∃ (Cpos : ClovenTwoBifibration (fstTwoFunctor gridTwoCat walkingTwoCell)),
      (∃ (x y : (prodTwoCat gridTwoCat walkingTwoCell).Obj)
         (f g : ((prodTwoCat gridTwoCat walkingTwoCell).HomCat x y).Obj),
         Prod.fst x = Prod.fst y ∧ f ≠ g ∧
         Nonempty (((prodTwoCat gridTwoCat walkingTwoCell).HomCat x y).Hom f g) ∧
         IsEmpty (((prodTwoCat gridTwoCat walkingTwoCell).HomCat x y).Hom g f)) ∧
      Satisfies2LiftingBC (fstTwoFunctor gridTwoCat walkingTwoCell) sq2x2 ∧
      SatisfiesMateIsoBC Cpos sq2x2) ∧
    -- (4) Non-degenerate negative witness: there exists a cloven strict 2-bifibration over
    --     `gridTwoCat` for which BOTH 2-lifting Beck-Chevalley and mate invertibility FAIL
    --     over the strict 2-pullback square `sq2x2`.
    (∃ (Eneg : StrictTwoCat) (Pneg : StrictTwoFunctor Eneg gridTwoCat)
        (Cneg : ClovenTwoBifibration Pneg),
      ¬ Satisfies2LiftingBC Pneg sq2x2 ∧ ¬ SatisfiesMateIsoBC Cneg sq2x2) := by
  sorry

end OMA.S_mo_490044

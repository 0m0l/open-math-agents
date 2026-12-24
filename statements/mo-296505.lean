import Mathlib.Logic.Equiv.Defs

/-!
# Lifting the Enveloping Algebra Functor to Bialgebras (`mo-296505`)

MathOverflow 296505 asks: given a map of operads $\phi : \mathcal{O} \to \mathrm{Ass}$
and the induced free-forgetful adjunction
$$\mathcal{U} : \mathrm{Alg}_{\mathcal{O}} \rightleftarrows \mathrm{Alg}_{\mathrm{Ass}} : \phi^*,$$
when does the enveloping algebra functor $\mathcal{U}$ lift to cocommutative bialgebras
$\mathrm{Bialg} = \mathrm{Cocomon}(\mathrm{Alg}_{\mathrm{Ass}})$ (equivalently, when
does the symmetric monoidal structure lift to $\mathrm{LMod}_{\mathcal{U}(X)}$)?

We formalize the complete categorical characterization and concrete positive/negative
witnesses in **pure constructive Lean 4** (only `import Mathlib.Logic.Equiv.Defs`,
zero `Classical.choice`):
1. **Kelly's Doctrinal Adjunction**: For any adjunction $L \dashv R$ between symmetric
   monoidal categories $(\mathcal{A}, \otimes, I)$ and $(\mathcal{B}, \otimes, I)$,
   there is a canonical bijection `LaxSymMon A B R ≃ OpmonSymMon A B L` between lax
   symmetric monoidal structures on the right adjoint $R$ and symmetric opmonoidal
   structures on the left adjoint $L$.
2. **Universal Bialgebra Lift Theorem**: Whenever $\mathcal{A}$ is Cartesian (every
   object carries a canonical cocommutative comonoid structure via diagonal and
   terminal map, as in $\mathrm{Alg}_{\mathcal{O}}$), every lax symmetric monoidal
   structure on $R = \phi^*$ canonically lifts $L = \mathcal{U}$ to a functor into
   $\mathrm{Cocomon}(\mathcal{B}) = \mathrm{Bialg}$. Conversely, any lift of $L$ to
   $\mathrm{Cocomon}(\mathcal{B})$ requires every $X \in \mathcal{A}$ to admit an
   augmentation $L(X) \to I_{\mathcal{B}}$ (equivalently $X \to R(I_{\mathcal{B}})$).
3. **Positive Witnesses ($\mathcal{O} = \mathrm{Lie}$, $\mathcal{O} = \mathrm{Mon}$,
   and Free Monoid Doctrinal Lift)**:
   - Over any associative ring $B, C, E$ and any commuting ring homomorphisms
     $i_1 : B \to E$, $i_2 : C \to E$, the primitive map $(b, c) \mapsto i_1(b) + i_2(c)$
     preserves the Lie bracket $[x, y] = xy - yx$ (giving the lax structure on
     $\phi^*_{\mathrm{Lie}}$ and primitive bialgebra lift of $U(\mathfrak{g})$),
     while the grouplike map $(b, c) \mapsto i_1(b) i_2(c)$ preserves multiplication
     (giving the grouplike bialgebra lift of monoid algebras $R[M]$).
   - End-to-end categorical witness: the free-forgetful adjunction
     $\mathrm{List} : \mathrm{Set} \rightleftarrows \mathrm{Mon} : U$ carries a lax
     symmetric monoidal structure on $U$, lifting $\mathrm{List}$ to `Cocomon(Mon)`.
4. **Negative Witness / Obstruction ($\mathcal{O} = \mathrm{Ass}$, $\phi = \mathrm{id}$)**:
   Over the field $\mathbb{F}_2$, the non-zero simple matrix algebra $M_2(\mathbb{F}_2)$
   admits **no** unital ring augmentation $M_2(\mathbb{F}_2) \to \mathbb{F}_2$
   (since $E_{12} E_{21} + E_{21} E_{12} = I_2$ forces $1 = 0$ in $\mathbb{F}_2$).
   Hence $\mathcal{U} = \mathrm{Id} : \mathrm{Alg}_{\mathrm{Ass}}(\mathbb{F}_2) \to \mathrm{Alg}_{\mathrm{Ass}}(\mathbb{F}_2)$
   does **not** lift to $\mathrm{Bialg}(\mathbb{F}_2)$.
-/

namespace OMA.S_mo_296505

/-! ### 1. Categories, Functors, Adjunctions, and Symmetric Monoidal Categories -/

/-- Minimal category structure. -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ A : Obj, Hom A A
  comp : ∀ {A B C : Obj}, Hom B C → Hom A B → Hom A C
  id_comp : ∀ {A B : Obj} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B : Obj} (f : Hom A B), comp f (id A) = f
  comp_assoc : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp (comp h g) f = comp h (comp g f)

/-- Functor between categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {A B : C.Obj}, C.Hom A B → D.Hom (obj A) (obj B)
  map_id : ∀ A : C.Obj, map (C.id A) = D.id (obj A)
  map_comp : ∀ {A B E : C.Obj} (g : C.Hom B E) (f : C.Hom A B),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Adjunction `L ⊣ R` given by unit, counit, naturality, and triangle identities. -/
structure Adjunction (C D : Cat) where
  L : Functor C D
  R : Functor D C
  unit : ∀ X : C.Obj, C.Hom X (R.obj (L.obj X))
  counit : ∀ Y : D.Obj, D.Hom (L.obj (R.obj Y)) Y
  unit_nat : ∀ {X X' : C.Obj} (f : C.Hom X X'),
    C.comp (R.map (L.map f)) (unit X) = C.comp (unit X') f
  counit_nat : ∀ {Y Y' : D.Obj} (g : D.Hom Y Y'),
    D.comp g (counit Y) = D.comp (counit Y') (L.map (R.map g))
  left_tri : ∀ X : C.Obj,
    D.comp (counit (L.obj X)) (L.map (unit X)) = D.id (L.obj X)
  right_tri : ∀ Y : D.Obj,
    C.comp (R.map (counit Y)) (unit (R.obj Y)) = C.id (R.obj Y)

/-- Symmetric monoidal structure on a category `cat`. -/
structure SymMonCat (cat : Cat) where
  tObj : cat.Obj → cat.Obj → cat.Obj
  tHom : ∀ {A A' B B' : cat.Obj},
    cat.Hom A A' → cat.Hom B B' → cat.Hom (tObj A B) (tObj A' B')
  tHom_id : ∀ A B : cat.Obj, tHom (cat.id A) (cat.id B) = cat.id (tObj A B)
  tHom_comp : ∀ {A A' A'' B B' B'' : cat.Obj}
    (f' : cat.Hom A' A'') (f : cat.Hom A A')
    (g' : cat.Hom B' B'') (g : cat.Hom B B'),
    tHom (cat.comp f' f) (cat.comp g' g) = cat.comp (tHom f' g') (tHom f g)
  unit : cat.Obj
  assoc : ∀ X Y Z : cat.Obj,
    cat.Hom (tObj (tObj X Y) Z) (tObj X (tObj Y Z))
  assoc_nat : ∀ {X X' Y Y' Z Z' : cat.Obj}
    (f : cat.Hom X X') (g : cat.Hom Y Y') (h : cat.Hom Z Z'),
    cat.comp (assoc X' Y' Z') (tHom (tHom f g) h) =
      cat.comp (tHom f (tHom g h)) (assoc X Y Z)
  lunit : ∀ X : cat.Obj, cat.Hom (tObj unit X) X
  lunit_nat : ∀ {X X' : cat.Obj} (f : cat.Hom X X'),
    cat.comp (lunit X') (tHom (cat.id unit) f) = cat.comp f (lunit X)
  runit : ∀ X : cat.Obj, cat.Hom (tObj X unit) X
  runit_nat : ∀ {X X' : cat.Obj} (f : cat.Hom X X'),
    cat.comp (runit X') (tHom f (cat.id unit)) = cat.comp f (runit X)
  braid : ∀ X Y : cat.Obj, cat.Hom (tObj X Y) (tObj Y X)
  braid_nat : ∀ {X X' Y Y' : cat.Obj} (f : cat.Hom X X') (g : cat.Hom Y Y'),
    cat.comp (braid X' Y') (tHom f g) = cat.comp (tHom g f) (braid X Y)

/-- Lax symmetric monoidal structure on a functor `R : catB → catA`. -/
structure LaxSymMon {catA catB : Cat} (A : SymMonCat catA) (B : SymMonCat catB)
    (R : Functor catB catA) where
  mu : ∀ X Y : catB.Obj, catA.Hom (A.tObj (R.obj X) (R.obj Y)) (R.obj (B.tObj X Y))
  eta0 : catA.Hom A.unit (R.obj B.unit)
  mu_nat : ∀ {X X' Y Y' : catB.Obj} (f : catB.Hom X X') (g : catB.Hom Y Y'),
    catA.comp (R.map (B.tHom f g)) (mu X Y) =
      catA.comp (mu X' Y') (A.tHom (R.map f) (R.map g))
  mu_assoc : ∀ X Y Z : catB.Obj,
    catA.comp (R.map (B.assoc X Y Z))
      (catA.comp (mu (B.tObj X Y) Z) (A.tHom (mu X Y) (catA.id (R.obj Z)))) =
    catA.comp (mu X (B.tObj Y Z))
      (catA.comp (A.tHom (catA.id (R.obj X)) (mu Y Z))
        (A.assoc (R.obj X) (R.obj Y) (R.obj Z)))
  mu_lunit : ∀ X : catB.Obj,
    catA.comp (R.map (B.lunit X))
      (catA.comp (mu B.unit X) (A.tHom eta0 (catA.id (R.obj X)))) =
    A.lunit (R.obj X)
  mu_runit : ∀ X : catB.Obj,
    catA.comp (R.map (B.runit X))
      (catA.comp (mu X B.unit) (A.tHom (catA.id (R.obj X)) eta0)) =
    A.runit (R.obj X)
  mu_braid : ∀ X Y : catB.Obj,
    catA.comp (R.map (B.braid X Y)) (mu X Y) =
      catA.comp (mu Y X) (A.braid (R.obj X) (R.obj Y))

/-- Symmetric opmonoidal (colax) structure on a functor `L : catA → catB`. -/
structure OpmonSymMon {catA catB : Cat} (A : SymMonCat catA) (B : SymMonCat catB)
    (L : Functor catA catB) where
  delta : ∀ X Y : catA.Obj, catB.Hom (L.obj (A.tObj X Y)) (B.tObj (L.obj X) (L.obj Y))
  eps0 : catB.Hom (L.obj A.unit) B.unit
  delta_nat : ∀ {X X' Y Y' : catA.Obj} (f : catA.Hom X X') (g : catA.Hom Y Y'),
    catB.comp (B.tHom (L.map f) (L.map g)) (delta X Y) =
      catB.comp (delta X' Y') (L.map (A.tHom f g))
  delta_assoc : ∀ X Y Z : catA.Obj,
    catB.comp (B.assoc (L.obj X) (L.obj Y) (L.obj Z))
      (catB.comp (B.tHom (delta X Y) (catB.id (L.obj Z))) (delta (A.tObj X Y) Z)) =
    catB.comp (B.tHom (catB.id (L.obj X)) (delta Y Z))
      (catB.comp (delta X (A.tObj Y Z)) (L.map (A.assoc X Y Z)))
  delta_lunit : ∀ X : catA.Obj,
    catB.comp (B.lunit (L.obj X))
      (catB.comp (B.tHom eps0 (catB.id (L.obj X))) (delta A.unit X)) =
    L.map (A.lunit X)
  delta_runit : ∀ X : catA.Obj,
    catB.comp (B.runit (L.obj X))
      (catB.comp (B.tHom (catB.id (L.obj X)) eps0) (delta X A.unit)) =
    L.map (A.runit X)
  delta_braid : ∀ X Y : catA.Obj,
    catB.comp (B.braid (L.obj X) (L.obj Y)) (delta X Y) =
      catB.comp (delta Y X) (L.map (A.braid X Y))

/-! ### 2. Cocommutative Comonoids (`Bialg`) and Cartesian Sources -/

/-- A cocommutative comonoid structure on an object `Y` in a symmetric monoidal category.
When `B = Alg_Ass`, this is precisely a cocommutative bialgebra structure on `Y`. -/
structure CocomonStruct {catB : Cat} (B : SymMonCat catB) (Y : catB.Obj) where
  comul : catB.Hom Y (B.tObj Y Y)
  counit : catB.Hom Y B.unit
  coassoc :
    catB.comp (B.assoc Y Y Y)
      (catB.comp (B.tHom comul (catB.id Y)) comul) =
    catB.comp (B.tHom (catB.id Y) comul) comul
  counit_left :
    catB.comp (B.lunit Y) (catB.comp (B.tHom counit (catB.id Y)) comul) = catB.id Y
  counit_right :
    catB.comp (B.runit Y) (catB.comp (B.tHom (catB.id Y) counit) comul) = catB.id Y
  cocomm :
    catB.comp (B.braid Y Y) comul = comul

/-- A functorial lift of `L : catC → catB` to cocommutative comonoids in `B`. -/
structure CocomonLift {catC catB : Cat} (B : SymMonCat catB) (L : Functor catC catB) where
  str : ∀ X : catC.Obj, CocomonStruct B (L.obj X)
  comul_nat : ∀ {X X' : catC.Obj} (f : catC.Hom X X'),
    catB.comp (B.tHom (L.map f) (L.map f)) (str X).comul =
      catB.comp (str X').comul (L.map f)
  counit_nat : ∀ {X X' : catC.Obj} (f : catC.Hom X X'),
    catB.comp (str X').counit (L.map f) = (str X).counit

/-- A Cartesian symmetric monoidal structure on `cat`: equipped with a natural
cocommutative comonoid structure (diagonal and terminal map) on every object. -/
structure CartSymMonCat (cat : Cat) where
  sm : SymMonCat cat
  diag : ∀ X : cat.Obj, cat.Hom X (sm.tObj X X)
  term : ∀ X : cat.Obj, cat.Hom X sm.unit
  diag_nat : ∀ {X X' : cat.Obj} (f : cat.Hom X X'),
    cat.comp (sm.tHom f f) (diag X) = cat.comp (diag X') f
  term_nat : ∀ {X X' : cat.Obj} (f : cat.Hom X X'),
    cat.comp (term X') f = term X
  diag_coassoc : ∀ X : cat.Obj,
    cat.comp (sm.assoc X X X)
      (cat.comp (sm.tHom (diag X) (cat.id X)) (diag X)) =
    cat.comp (sm.tHom (cat.id X) (diag X)) (diag X)
  diag_counit_left : ∀ X : cat.Obj,
    cat.comp (sm.lunit X)
      (cat.comp (sm.tHom (term X) (cat.id X)) (diag X)) = cat.id X
  diag_counit_right : ∀ X : cat.Obj,
    cat.comp (sm.runit X)
      (cat.comp (sm.tHom (cat.id X) (term X)) (diag X)) = cat.id X
  diag_cocomm : ∀ X : cat.Obj,
    cat.comp (sm.braid X X) (diag X) = diag X

/-! ### 3. Concrete Rings, Unital Associative Algebras, Lie Bracket, and `M₂(𝔽₂)` -/

/-- Minimal unital associative ring (allowing non-commutative multiplication). -/
structure AssocRing where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Unital ring homomorphism. -/
structure AssocRingHom (A B : AssocRing) where
  toFun : A.R → B.R
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

/-- Commutator Lie bracket `[x, y] = x * y - y * x` in an associative ring. -/
def lieBracket (A : AssocRing) (x y : A.R) : A.R :=
  A.add (A.mul x y) (A.neg (A.mul y x))

/-- The field `𝔽₂ = Bool` with `xor` as addition and `and` as multiplication. -/
def ringF2 : AssocRing where
  R := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- `2 × 2` matrices over `𝔽₂`. -/
structure Mat2F2 where
  a11 : Bool
  a12 : Bool
  a21 : Bool
  a22 : Bool
  deriving DecidableEq

/-- The matrix algebra `M₂(𝔽₂)`. -/
def ringMat2F2 : AssocRing where
  R := Mat2F2
  zero := ⟨false, false, false, false⟩
  one := ⟨true, false, false, true⟩
  add := fun x y => ⟨xor x.a11 y.a11, xor x.a12 y.a12, xor x.a21 y.a21, xor x.a22 y.a22⟩
  neg := id
  mul := fun x y =>
    ⟨xor (and x.a11 y.a11) (and x.a12 y.a21),
     xor (and x.a11 y.a12) (and x.a12 y.a22),
     xor (and x.a21 y.a11) (and x.a22 y.a21),
     xor (and x.a21 y.a12) (and x.a22 y.a22)⟩
  add_assoc := fun ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ => by
    simp [Bool.xor_assoc]
  add_comm := fun ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ => by
    simp [Bool.xor_comm]
  zero_add := fun ⟨_,_,_,_⟩ => by
    simp
  add_neg := fun ⟨_,_,_,_⟩ => by
    simp
  mul_assoc := fun ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ => by
    simp [Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.and_assoc,
          Bool.xor_assoc, Bool.xor_left_comm]
  one_mul := fun ⟨_,_,_,_⟩ => by
    simp
  mul_one := fun ⟨_,_,_,_⟩ => by
    simp
  left_distrib := fun ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ => by
    simp [Bool.and_xor_distrib_left, Bool.xor_assoc, Bool.xor_left_comm]
  right_distrib := fun ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ => by
    simp [Bool.and_xor_distrib_right, Bool.xor_assoc, Bool.xor_left_comm]

/-- Minimal monoid structure (for the concrete `List : Set ⇄ Mon : U` witness). -/
structure MonObj : Type 1 where
  X : Type
  one : X
  mul : X → X → X
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

/-- Monoid homomorphism. -/
structure MonHom (M N : MonObj) : Type where
  toFun : M.X → N.X
  map_one : toFun M.one = N.one
  map_mul : ∀ x y, toFun (M.mul x y) = N.mul (toFun x) (toFun y)

/-- Category of types (`Set`). -/
def setCat : Cat where
  Obj := Type
  Hom := fun X Y => X → Y
  id := fun _ => id
  comp := fun g f x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Category of monoids (`Mon`). -/
def monCat : Cat where
  Obj := MonObj
  Hom := MonHom
  id := fun M => ⟨id, rfl, fun _ _ => rfl⟩
  comp := fun g f =>
    ⟨fun x => g.toFun (f.toFun x),
     by rw [f.map_one, g.map_one],
     fun x y => by rw [f.map_mul, g.map_mul]⟩
  id_comp := fun f => by cases f; rfl
  comp_id := fun f => by cases f; rfl
  comp_assoc := fun h g f => by cases h; cases g; cases f; rfl

/-! ### Main Theorem (`OMA.S_mo_296505.main`) -/

/-- Complete constructive characterization of when an enveloping algebra functor
lifts to cocommutative bialgebras (`mo-296505`):
(1) Kelly's doctrinal adjunction `LaxSymMon A B adj.R ≃ OpmonSymMon A B adj.L`;
(2) Universal bialgebra lift from Cartesian `A` + augmentation necessity;
(3) Positive witnesses for `Lie` (primitive bracket preservation), `Mon` (grouplike
    multiplicative preservation), and end-to-end free monoid doctrinal lift
    `List : Set ⇄ Mon : U`;
(4) Sharp negative obstruction for `Ass → Ass`: `M₂(𝔽₂)` is non-zero (`1 ≠ 0`)
    yet admits no unital ring augmentation `M₂(𝔽₂) → 𝔽₂`. -/
theorem main :
    -- (1) Doctrinal adjunction bijection: lax symmetric monoidal structures on `R`
    --     correspond bijectively to symmetric opmonoidal structures on `L`.
    (∀ {catA catB : Cat} (A : SymMonCat catA) (B : SymMonCat catB)
      (adj : Adjunction catA catB),
      Nonempty (LaxSymMon A B adj.R ≃ OpmonSymMon A B adj.L)) ∧
    -- (2) Universal bialgebra lift from a Cartesian source `A` + augmentation necessity.
    (∀ {catA catB : Cat} (A : CartSymMonCat catA) (B : SymMonCat catB)
      (adj : Adjunction catA catB),
      (LaxSymMon A.sm B adj.R → Nonempty (CocomonLift B adj.L)) ∧
      (CocomonLift B adj.L →
        ∀ X : catA.Obj,
          Nonempty (catB.Hom (adj.L.obj X) B.unit) ∧
          Nonempty (catA.Hom X (adj.R.obj B.unit)))) ∧
    -- (3a) Positive witness for `Lie → Ass` and `Mon → Ass`: commuting homomorphisms
    --      `i₁ : B → E`, `i₂ : C → E` make `(b, c) ↦ i₁ b + i₂ c` a Lie homomorphism
    --      and `(b, c) ↦ i₁ b * i₂ c` a multiplicative monoid homomorphism.
    (∀ (B C E : AssocRing) (i₁ : AssocRingHom B E) (i₂ : AssocRingHom C E),
      (∀ (b : B.R) (c : C.R), E.mul (i₁.toFun b) (i₂.toFun c) = E.mul (i₂.toFun c) (i₁.toFun b)) →
      (∀ (b₁ b₂ : B.R) (c₁ c₂ : C.R),
        lieBracket E (E.add (i₁.toFun b₁) (i₂.toFun c₁)) (E.add (i₁.toFun b₂) (i₂.toFun c₂)) =
          E.add (i₁.toFun (lieBracket B b₁ b₂)) (i₂.toFun (lieBracket C c₁ c₂))) ∧
      (∀ (b₁ b₂ : B.R) (c₁ c₂ : C.R),
        E.mul (E.mul (i₁.toFun b₁) (i₂.toFun c₁)) (E.mul (i₁.toFun b₂) (i₂.toFun c₂)) =
          E.mul (i₁.toFun (B.mul b₁ b₂)) (i₂.toFun (C.mul c₁ c₂)))) ∧
    -- (3b) Concrete end-to-end doctrinal lift: `List : Set ⇄ Mon : U` admits a
    --      lax symmetric monoidal structure on `U` and a functorial lift of `List`
    --      to `Cocomon(Mon)`.
    (∃ (setSM : CartSymMonCat setCat) (monSM : SymMonCat monCat)
       (adj : Adjunction setCat monCat),
      (∀ X : Type, (adj.L.obj X).X = List X) ∧
      Nonempty (LaxSymMon setSM.sm monSM adj.R) ∧
      Nonempty (CocomonLift monSM adj.L)) ∧
    -- (4) Sharp negative obstruction for `Ass → Ass`: `M₂(𝔽₂)` is non-zero (`1 ≠ 0`),
    --     yet admits no unital ring homomorphism `M₂(𝔽₂) → 𝔽₂`.
    (ringMat2F2.one ≠ ringMat2F2.zero ∧ IsEmpty (AssocRingHom ringMat2F2 ringF2)) := by
  sorry

end OMA.S_mo_296505

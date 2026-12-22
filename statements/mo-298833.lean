import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_298833

/-- A small category (with morphisms in `Type`). -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  id_comp : ∀ {x y} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id y) = f
  comp_assoc : ∀ {w x y z} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)

/-- A functor between categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z} (f : C.Hom x y) (g : C.Hom y z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- The identity functor on a category. -/
def Functor.id (C : Cat) : Functor C C where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- An adjunction `L ⊣ R` given by a natural bijection of hom-sets. -/
structure Adjunction {C D : Cat} (L : Functor C D) (R : Functor D C) where
  homEquiv : ∀ (x : C.Obj) (y : D.Obj), D.Hom (L.obj x) y ≃ C.Hom x (R.obj y)
  nat_left : ∀ {x' x : C.Obj} {y : D.Obj} (f : C.Hom x' x) (g : D.Hom (L.obj x) y),
    homEquiv x' y (D.comp (L.map f) g) = C.comp f (homEquiv x y g)
  nat_right : ∀ {x : C.Obj} {y y' : D.Obj} (g : D.Hom (L.obj x) y) (h : D.Hom y y'),
    homEquiv x y' (D.comp g h) = C.comp (homEquiv x y g) (R.map h)

/-- The homotopical structure of a Quillen model category: weak equivalences satisfying
    2-out-of-3, cofibrant and fibrant objects, and cofibrant/fibrant replacements. -/
structure HomotopyCat (C : Cat) where
  W : ∀ {x y : C.Obj}, C.Hom x y → Prop
  w_id : ∀ x, W (C.id x)
  w_comp : ∀ {x y z} {f : C.Hom x y} {g : C.Hom y z}, W f → W g → W (C.comp f g)
  w_of_comp_left : ∀ {x y z} {f : C.Hom x y} {g : C.Hom y z}, W g → W (C.comp f g) → W f
  w_of_comp_right : ∀ {x y z} {f : C.Hom x y} {g : C.Hom y z}, W f → W (C.comp f g) → W g
  Cof : C.Obj → Prop
  Fib : C.Obj → Prop
  Q : C.Obj → C.Obj
  q_cof : ∀ x, Cof (Q x)
  q_map : ∀ x, C.Hom (Q x) x
  q_weq : ∀ x, W (q_map x)
  R : C.Obj → C.Obj
  r_fib : ∀ x, Fib (R x)
  r_map : ∀ x, C.Hom x (R x)
  r_weq : ∀ x, W (r_map x)

/-- A Quillen adjunction `L ⊣ R` between categories with homotopical/model structure. -/
structure QuillenAdjunction {C D : Cat} (HC : HomotopyCat C) (HD : HomotopyCat D)
    (L : Functor C D) (R : Functor D C) where
  adj : Adjunction L R
  L_preserves_cof : ∀ {x}, HC.Cof x → HD.Cof (L.obj x)
  R_preserves_fib : ∀ {y}, HD.Fib y → HC.Fib (R.obj y)
  L_preserves_weq_cof : ∀ {x y} {f : C.Hom x y},
    HC.Cof x → HC.Cof y → HC.W f → HD.W (L.map f)
  R_preserves_weq_fib : ∀ {x y} {f : D.Hom x y},
    HD.Fib x → HD.Fib y → HD.W f → HC.W (R.map f)

/-- A Quillen adjunction `L ⊣ R` is a Quillen equivalence if for every cofibrant `x` and
    fibrant `y`, a morphism `L(x) → y` is a weak equivalence iff its adjoint `x → R(y)` is. -/
def IsQuillenEquiv {C D : Cat} {HC : HomotopyCat C} {HD : HomotopyCat D}
    {L : Functor C D} {R : Functor D C} (qa : QuillenAdjunction HC HD L R) : Prop :=
  ∀ {x : C.Obj} {y : D.Obj}, HC.Cof x → HD.Fib y →
    ∀ (f : D.Hom (L.obj x) y), HD.W f ↔ HC.W (qa.adj.homEquiv x y f)

/-- Objects of the Bergner–Toën homotopy pullback category of a cospan of right Quillen
    functors `M1 --(R1)--> M3 <--(R2)-- M2`: 5-tuples `(x1, x2, x3, u, v)` with
    `u : x3 → R1(x1)` and `v : x3 → R2(x2)` in `M3`. -/
structure HoPullbackObj {M1 M2 M3 : Cat} (R1 : Functor M1 M3) (R2 : Functor M2 M3) where
  x1 : M1.Obj
  x2 : M2.Obj
  x3 : M3.Obj
  u : M3.Hom x3 (R1.obj x1)
  v : M3.Hom x3 (R2.obj x2)

/-- Morphisms in the Bergner–Toën homotopy pullback category. -/
structure HoPullbackHom {M1 M2 M3 : Cat} {R1 : Functor M1 M3} {R2 : Functor M2 M3}
    (X Y : HoPullbackObj R1 R2) where
  f1 : M1.Hom X.x1 Y.x1
  f2 : M2.Hom X.x2 Y.x2
  f3 : M3.Hom X.x3 Y.x3
  comm_u : M3.comp f3 Y.u = M3.comp X.u (R1.map f1)
  comm_v : M3.comp f3 Y.v = M3.comp X.v (R2.map f2)

/-- Levelwise weak equivalence in the homotopy pullback category. -/
def HoPullbackWeq {M1 M2 M3 : Cat}
    (HM1 : HomotopyCat M1) (HM2 : HomotopyCat M2) (HM3 : HomotopyCat M3)
    {R1 : Functor M1 M3} {R2 : Functor M2 M3}
    {X Y : HoPullbackObj R1 R2} (f : HoPullbackHom X Y) : Prop :=
  HM1.W f.f1 ∧ HM2.W f.f2 ∧ HM3.W f.f3

/-- Localization condition in the homotopy pullback category: both `u` and `v` are
    weak equivalences in `M3`. -/
def HoPullbackLocal {M1 M2 M3 : Cat} (HM3 : HomotopyCat M3)
    {R1 : Functor M1 M3} {R2 : Functor M2 M3}
    (X : HoPullbackObj R1 R2) : Prop :=
  HM3.W X.u ∧ HM3.W X.v

/-- Levelwise fibrancy of the outer coordinates `(x1, x2)` in the homotopy pullback. -/
def HoPullbackFib {M1 M2 M3 : Cat} (HM1 : HomotopyCat M1) (HM2 : HomotopyCat M2)
    {R1 : Functor M1 M3} {R2 : Functor M2 M3}
    (X : HoPullbackObj R1 R2) : Prop :=
  HM1.Fib X.x1 ∧ HM2.Fib X.x2

/-- Objects of Bergner's homotopy pushout category of a span of left Quillen functors
    `M1 <--(F1)-- M3 --(F2)--> M2`: 5-tuples `(x1, x2, x3, u, v)` with
    `u : F1(x3) → x1` in `M1` and `v : F2(x3) → x2` in `M2`. -/
structure HoPushoutObj {M1 M2 M3 : Cat} (F1 : Functor M3 M1) (F2 : Functor M3 M2) where
  x1 : M1.Obj
  x2 : M2.Obj
  x3 : M3.Obj
  u : M1.Hom (F1.obj x3) x1
  v : M2.Hom (F2.obj x3) x2

/-- Morphisms in Bergner's homotopy pushout category. -/
structure HoPushoutHom {M1 M2 M3 : Cat} {F1 : Functor M3 M1} {F2 : Functor M3 M2}
    (X Y : HoPushoutObj F1 F2) where
  f1 : M1.Hom X.x1 Y.x1
  f2 : M2.Hom X.x2 Y.x2
  f3 : M3.Hom X.x3 Y.x3
  comm_u : M1.comp X.u f1 = M1.comp (F1.map f3) Y.u
  comm_v : M2.comp X.v f2 = M2.comp (F2.map f3) Y.v

/-- Levelwise weak equivalence in the homotopy pushout category. -/
def HoPushoutWeq {M1 M2 M3 : Cat}
    (HM1 : HomotopyCat M1) (HM2 : HomotopyCat M2) (HM3 : HomotopyCat M3)
    {F1 : Functor M3 M1} {F2 : Functor M3 M2}
    {X Y : HoPushoutObj F1 F2} (f : HoPushoutHom X Y) : Prop :=
  HM1.W f.f1 ∧ HM2.W f.f2 ∧ HM3.W f.f3

/-- Canonical object transpose from `HoPushoutObj F1 F2` to `HoPullbackObj G1 G2`
    under adjunctions `F1 ⊣ G1` and `F2 ⊣ G2`. -/
def hoPushoutToPullback {M1 M2 M3 : Cat}
    {F1 : Functor M3 M1} {G1 : Functor M1 M3} (adj1 : Adjunction F1 G1)
    {F2 : Functor M3 M2} {G2 : Functor M2 M3} (adj2 : Adjunction F2 G2)
    (X : HoPushoutObj F1 F2) : HoPullbackObj G1 G2 where
  x1 := X.x1
  x2 := X.x2
  x3 := X.x3
  u := adj1.homEquiv X.x3 X.x1 X.u
  v := adj2.homEquiv X.x3 X.x2 X.v

/-- Transposed localization condition for `HoPushoutObj F1 F2` under adjunctions
    `F1 ⊣ G1` and `F2 ⊣ G2`: both adjoint maps `x3 → G1(x1)` and `x3 → G2(x2)` are
    weak equivalences in `M3`. -/
def HoPushoutLocal {M1 M2 M3 : Cat} (HM3 : HomotopyCat M3)
    {F1 : Functor M3 M1} {G1 : Functor M1 M3} (adj1 : Adjunction F1 G1)
    {F2 : Functor M3 M2} {G2 : Functor M2 M3} (adj2 : Adjunction F2 G2)
    (X : HoPushoutObj F1 F2) : Prop :=
  HoPullbackLocal HM3 (hoPushoutToPullback adj1 adj2 X)

/-- The terminal category `1` (one object, one morphism). -/
def UnitCat : Cat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The trivial model structure on `UnitCat`. -/
def UnitHC : HomotopyCat UnitCat where
  W := fun _ => True
  w_id := fun _ => trivial
  w_comp := fun _ _ => trivial
  w_of_comp_left := fun _ _ => trivial
  w_of_comp_right := fun _ _ => trivial
  Cof := fun _ => True
  Fib := fun _ => True
  Q := fun x => x
  q_cof := fun _ => trivial
  q_map := fun _ => ()
  q_weq := fun _ => trivial
  R := fun x => x
  r_fib := fun _ => trivial
  r_map := fun _ => ()
  r_weq := fun _ => trivial

/-- The walking isomorphism (contractible groupoid on two objects `false, true`). -/
def Iso2Cat : Cat where
  Obj := Bool
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The indiscrete model structure on `Iso2Cat` where every morphism is a weak equivalence. -/
def Iso2HC : HomotopyCat Iso2Cat where
  W := fun _ => True
  w_id := fun _ => trivial
  w_comp := fun _ _ => trivial
  w_of_comp_left := fun _ _ => trivial
  w_of_comp_right := fun _ _ => trivial
  Cof := fun _ => True
  Fib := fun _ => True
  Q := fun x => x
  q_cof := fun _ => trivial
  q_map := fun _ => ()
  q_weq := fun _ => trivial
  R := fun x => x
  r_fib := fun _ => trivial
  r_map := fun _ => ()
  r_weq := fun _ => trivial

/-- Morphisms in the walking arrow category `false → true`. -/
def ArrowHom (a b : Bool) : Type :=
  if a && !b then Empty else Unit

/-- The walking arrow category `false → true`. -/
def ArrowCat : Cat where
  Obj := Bool
  Hom := ArrowHom
  id := fun a => by cases a <;> exact ()
  comp := fun {x y z} f g => by
    cases x <;> cases y <;> cases z <;>
      first | exact () | exact Empty.elim f | exact Empty.elim g
  id_comp := fun {x y} f => by
    cases x <;> cases y <;> first | (cases f; rfl) | exact Empty.elim f
  comp_id := fun {x y} f => by
    cases x <;> cases y <;> first | (cases f; rfl) | exact Empty.elim f
  comp_assoc := fun {w x y z} f g h => by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h

/-- The discrete (minimal) model structure on `ArrowCat`: only endomorphisms (`x = y`) are
    weak equivalences, and all objects are cofibrant and fibrant. -/
def ArrowHC : HomotopyCat ArrowCat where
  W := fun {x y} _ => x = y
  w_id := fun _ => rfl
  w_comp := fun h1 h2 => h1.trans h2
  w_of_comp_left := fun h2 h12 => h12.trans h2.symm
  w_of_comp_right := fun h1 h12 => h1.symm.trans h12
  Cof := fun _ => True
  Fib := fun _ => True
  Q := fun x => x
  q_cof := fun _ => trivial
  q_map := fun x => ArrowCat.id x
  q_weq := fun _ => rfl
  R := fun x => x
  r_fib := fun _ => trivial
  r_map := fun x => ArrowCat.id x
  r_weq := fun _ => rfl

/-- Unique functor `C → UnitCat`. -/
def toUnitFunctor (C : Cat) : Functor C UnitCat where
  obj := fun _ => ()
  map := fun _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Left adjoint `UnitCat → Iso2Cat` selecting `false`. -/
def unitToIso2 : Functor UnitCat Iso2Cat where
  obj := fun _ => false
  map := fun _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Left adjoint `UnitCat → ArrowCat` selecting the initial object `false`. -/
def unitToArrow : Functor UnitCat ArrowCat where
  obj := fun _ => false
  map := fun _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- **Homotopy pullback and homotopy pushout of Quillen equivalences (MO 298833).**

    1. *Right Quillen pullback*: Given Quillen adjunctions `L1 ⊣ R1 : M3 ⇄ M1` and
       `L2 ⊣ R2 : M3 ⇄ M2` with `L2 ⊣ R2` a Quillen equivalence:
       - (1a) The projection `π1 : HoPullback(R1, R2) → M1` preserves and reflects
         levelwise weak equivalences between fibrant local objects.
       - (1b) Every fibrant `x1 ∈ M1` lifts to a fibrant local object `X` with cofibrant
         `X.x3` and `X.x1 = x1` (essential surjectivity / derived section of `π1`).
       - (1c) For any fibrant local object `X` with cofibrant `X.x3`, the adjoint of `X.v`
         is a weak equivalence `L2(X.x3) → X.x2` recovering `X.x2` from `(X.x1, X.x3, X.u)`.
    2. *Left Quillen pushout*: Given Quillen adjunctions `F1 ⊣ G1 : M3 ⇄ M1` and
       `F2 ⊣ G2 : M3 ⇄ M2`:
       - (2a) Adjunction transposition gives a canonical isomorphism of categories
         `HoPushout(F1, F2) ≃ HoPullback(G1, G2)` on objects and morphisms preserving
         all three components `(f1, f2, f3)` and hence levelwise weak equivalences.
       - (2b) When `F1 ⊣ G1` is a Quillen equivalence, the projection `π2 : HoPushout(F1, F2) → M2`
         preserves and reflects weak equivalences between fibrant local objects, and every
         fibrant `x2 ∈ M2` lifts to a fibrant local object `X` with cofibrant `X.x3`,
         `HM1.W X.u`, and `X.x2 = x2`.
    3. *Non-degenerate positive and negative witnesses*:
       - (3a) Positive witness: `unitToIso2 ⊣ toUnitFunctor Iso2Cat` is a non-identity
         Quillen equivalence on the 2-object groupoid `Iso2Cat`, yielding distinct local
         objects over the same `x1` in `HoPullback(toUnitFunctor ArrowCat, toUnitFunctor Iso2Cat)`
         connected by a weak equivalence.
       - (3b) Negative witness (necessity of localization): even when `R2 = id` on `ArrowCat`
         is a Quillen equivalence, the unlocalized `HoPullback` has a morphism whose `π1`-image
         is a weak equivalence while the morphism is not a levelwise weak equivalence.
       - (3c) Negative witness (necessity of Quillen equivalence): `unitToArrow ⊣ toUnitFunctor ArrowCat`
         is a Quillen adjunction that is not a Quillen equivalence, and even on fibrant local
         objects `π1` fails to reflect weak equivalences. -/
theorem main :
    -- (1a) Right Quillen homotopy pullback: π1 preserves and reflects weak equivalences on fibrant local objects
    (∀ {M1 M2 M3 : Cat}
       {HM1 : HomotopyCat M1} {HM2 : HomotopyCat M2} {HM3 : HomotopyCat M3}
       {L1 : Functor M3 M1} {R1 : Functor M1 M3}
       {L2 : Functor M3 M2} {R2 : Functor M2 M3}
       (_qa1 : QuillenAdjunction HM3 HM1 L1 R1)
       (qa2 : QuillenAdjunction HM3 HM2 L2 R2),
       IsQuillenEquiv qa2 →
       ∀ {X Y : HoPullbackObj R1 R2},
         HoPullbackFib HM1 HM2 X → HoPullbackFib HM1 HM2 Y →
         HoPullbackLocal HM3 X → HoPullbackLocal HM3 Y →
         ∀ (f : HoPullbackHom X Y),
           HoPullbackWeq HM1 HM2 HM3 f ↔ HM1.W f.f1) ∧
    -- (1b) Derived section: every fibrant x1 lifts to a fibrant local object with cofibrant x3
    (∀ {M1 M2 M3 : Cat}
       {HM1 : HomotopyCat M1} {HM2 : HomotopyCat M2} {HM3 : HomotopyCat M3}
       {L1 : Functor M3 M1} {R1 : Functor M1 M3}
       {L2 : Functor M3 M2} {R2 : Functor M2 M3}
       (_qa1 : QuillenAdjunction HM3 HM1 L1 R1)
       (qa2 : QuillenAdjunction HM3 HM2 L2 R2),
       IsQuillenEquiv qa2 →
       ∀ (x1 : M1.Obj), HM1.Fib x1 →
         ∃ X : HoPullbackObj R1 R2,
           X.x1 = x1 ∧ HoPullbackFib HM1 HM2 X ∧ HoPullbackLocal HM3 X ∧ HM3.Cof X.x3) ∧
    -- (1c) Fiber recovery: for any fibrant local object with cofibrant x3, the adjoint of v is a weak equivalence
    (∀ {M1 M2 M3 : Cat}
       {HM2 : HomotopyCat M2} {HM3 : HomotopyCat M3}
       {R1 : Functor M1 M3} {L2 : Functor M3 M2} {R2 : Functor M2 M3}
       (qa2 : QuillenAdjunction HM3 HM2 L2 R2),
       IsQuillenEquiv qa2 →
       ∀ (X : HoPullbackObj R1 R2),
         HM2.Fib X.x2 → HM3.Cof X.x3 → HoPullbackLocal HM3 X →
         HM2.W ((qa2.adj.homEquiv X.x3 X.x2).symm X.v)) ∧
    -- (2a) Homotopy pushout ≃ homotopy pullback via adjunction transposition
    (∀ {M1 M2 M3 : Cat}
       {F1 : Functor M3 M1} {G1 : Functor M1 M3} (adj1 : Adjunction F1 G1)
       {F2 : Functor M3 M2} {G2 : Functor M2 M3} (adj2 : Adjunction F2 G2),
       ∃ (objEq : HoPushoutObj F1 F2 ≃ HoPullbackObj G1 G2),
         (∀ X, objEq X = hoPushoutToPullback adj1 adj2 X) ∧
         ∀ (X Y : HoPushoutObj F1 F2),
           ∃ (homEq : HoPushoutHom X Y ≃
                HoPullbackHom (hoPushoutToPullback adj1 adj2 X)
                              (hoPushoutToPullback adj1 adj2 Y)),
             ∀ (f : HoPushoutHom X Y),
               (homEq f).f1 = f.f1 ∧ (homEq f).f2 = f.f2 ∧ (homEq f).f3 = f.f3) ∧
    -- (2b) Left Quillen homotopy pushout along a Quillen equivalence F1 ⊣ G1:
    --      π2 preserves/reflects weak equivalences on fibrant local objects and admits a derived section
    (∀ {M1 M2 M3 : Cat}
       {HM1 : HomotopyCat M1} {HM2 : HomotopyCat M2} {HM3 : HomotopyCat M3}
       {F1 : Functor M3 M1} {G1 : Functor M1 M3}
       {F2 : Functor M3 M2} {G2 : Functor M2 M3}
       (qa1 : QuillenAdjunction HM3 HM1 F1 G1)
       (qa2 : QuillenAdjunction HM3 HM2 F2 G2),
       IsQuillenEquiv qa1 →
       (∀ {X Y : HoPushoutObj F1 F2},
          HM1.Fib X.x1 → HM2.Fib X.x2 → HM1.Fib Y.x1 → HM2.Fib Y.x2 →
          HoPushoutLocal HM3 qa1.adj qa2.adj X →
          HoPushoutLocal HM3 qa1.adj qa2.adj Y →
          ∀ (f : HoPushoutHom X Y),
            HoPushoutWeq HM1 HM2 HM3 f ↔ HM2.W f.f2) ∧
       (∀ (x2 : M2.Obj), HM2.Fib x2 →
          ∃ X : HoPushoutObj F1 F2,
            X.x2 = x2 ∧ HM1.Fib X.x1 ∧ HM2.Fib X.x2 ∧ HM3.Cof X.x3 ∧
            HM1.W X.u ∧ HoPushoutLocal HM3 qa1.adj qa2.adj X)) ∧
    -- (3a) Positive witness: non-identity Quillen equivalence UnitCat ⇄ Iso2Cat
    (∃ (qa2 : QuillenAdjunction UnitHC Iso2HC unitToIso2 (toUnitFunctor Iso2Cat)),
       IsQuillenEquiv qa2 ∧
       ∃ (X Y : HoPullbackObj (toUnitFunctor ArrowCat) (toUnitFunctor Iso2Cat))
         (f : HoPullbackHom X Y),
         X.x1 = Y.x1 ∧ X.x2 ≠ Y.x2 ∧
         HoPullbackLocal UnitHC X ∧ HoPullbackLocal UnitHC Y ∧
         HoPullbackWeq ArrowHC Iso2HC UnitHC f) ∧
    -- (3b) Negative witness 1: without localization, π1 fails to reflect weak equivalences even when R2 = id
    (∃ (qa2 : QuillenAdjunction ArrowHC ArrowHC (Functor.id ArrowCat) (Functor.id ArrowCat)),
       IsQuillenEquiv qa2 ∧
       ∃ (X Y : HoPullbackObj (Functor.id ArrowCat) (Functor.id ArrowCat))
         (f : HoPullbackHom X Y),
         HoPullbackFib ArrowHC ArrowHC X ∧ HoPullbackFib ArrowHC ArrowHC Y ∧
         ArrowHC.W f.f1 ∧ ¬ HoPullbackWeq ArrowHC ArrowHC ArrowHC f) ∧
    -- (3c) Negative witness 2: without Quillen equivalence on R2, π1 fails to reflect weak equivalences even on local objects
    (∃ (qa2 : QuillenAdjunction UnitHC ArrowHC unitToArrow (toUnitFunctor ArrowCat)),
       ¬ IsQuillenEquiv qa2 ∧
       ∃ (X Y : HoPullbackObj (Functor.id UnitCat) (toUnitFunctor ArrowCat))
         (f : HoPullbackHom X Y),
         HoPullbackFib UnitHC ArrowHC X ∧ HoPullbackFib UnitHC ArrowHC Y ∧
         HoPullbackLocal UnitHC X ∧ HoPullbackLocal UnitHC Y ∧
         UnitHC.W f.f1 ∧ ¬ HoPullbackWeq UnitHC ArrowHC UnitHC f) := by
  sorry

end OMA.S_mo_298833

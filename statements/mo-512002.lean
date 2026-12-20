import Mathlib.Logic.Equiv.Defs

/-!
Formalization of MathOverflow 512002:
Accessibility of small categories without choice.

We formalize:
1. Small categories, functors, natural transformations, presheaves, and the
   Yoneda embedding `yo : C -> PSh C`.
2. Split idempotents (`HasSplitIdempotents`), cones/cocones, and colimits
   expressed via explicit canonical bijections (`Equiv`) of hom-sets/cocone-sets
   rather than existential/non-canonical surrogates.
3. Constructive `K`-filteredness and `K`-presentability relative to an arbitrary
   shape class `K : SmallCat -> Type` (relaxing cardinal-linearity `< lambda`
   to closure-friendly shape classes without Axiom of Choice).
4. The category of elements `ElemCat X` of a presheaf `X`, the Yoneda colimit
   `yonedaColim D` of a diagram `D : J -> C`, and the constructive theorems:
   - `yonedaColim D` is the presheaf colimit of `yo ∘ D`;
   - `ElemCat (yonedaColim D)` is `K`-filtered whenever `D` is `K`-filtered and
     `K`-colimits of representables are `K`-presentable in `PSh C`;
   - whenever `ElemCat (yonedaColim D)` admits a self-cocone (e.g. from a
     choice-free `K`-smallness bound) and `C` has split idempotents, `D` admits
     a constructive colimit in `C` via splitting the induced idempotent;
   - hence every choice-free `K`-small idempotent-complete category is
     `K`-accessible.
5. Non-degenerate positive and negative witnesses:
   - `nonSplitCat` (the 2-element idempotent monoid as a 1-object category)
     has a non-identity idempotent that does not split and a filtered
     `Nat`-chain with no colimit;
   - `splitIdemCat` (its Karoubi splitting) has split idempotents and is
     constructively `FiniteShape`-accessible.
-/

namespace OMA.S_mo_512002

/-- A small category with explicit identity, composition, and laws. -/
structure SmallCat where
  Obj : Type
  Hom : Obj -> Obj -> Type
  id : (X : Obj) -> Hom X X
  comp : {X Y Z : Obj} -> Hom X Y -> Hom Y Z -> Hom X Z
  id_comp : {X Y : Obj} -> (f : Hom X Y) -> comp (id X) f = f
  comp_id : {X Y : Obj} -> (f : Hom X Y) -> comp f (id Y) = f
  comp_assoc : {W X Y Z : Obj} -> (f : Hom W X) -> (g : Hom X Y) -> (h : Hom Y Z) ->
    comp (comp f g) h = comp f (comp g h)

/-- A functor between small categories. -/
structure Functor (C D : SmallCat) where
  obj : C.Obj -> D.Obj
  map : {X Y : C.Obj} -> C.Hom X Y -> D.Hom (obj X) (obj Y)
  map_id : (X : C.Obj) -> map (C.id X) = D.id (obj X)
  map_comp : {X Y Z : C.Obj} -> (f : C.Hom X Y) -> (g : C.Hom Y Z) ->
    map (C.comp f g) = D.comp (map f) (map g)

/-- Identity functor on a small category. -/
def idFunctor (C : SmallCat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors. -/
def compFunctor {C D E : SmallCat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

/-- A natural transformation between functors. -/
structure NatTrans {C D : SmallCat} (F G : Functor C D) where
  app : (X : C.Obj) -> D.Hom (F.obj X) (G.obj X)
  naturality : {X Y : C.Obj} -> (f : C.Hom X Y) ->
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

/-- A natural isomorphism between functors. -/
structure NatIso {C D : SmallCat} (F G : Functor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv : (X : C.Obj) -> D.comp (hom.app X) (inv.app X) = D.id (F.obj X)
  inv_hom : (X : C.Obj) -> D.comp (inv.app X) (hom.app X) = D.id (G.obj X)

/-- A presheaf on a small category `C` (contravariant functor `C^op -> Type`). -/
structure Presheaf (C : SmallCat) where
  obj : C.Obj -> Type
  map : {X Y : C.Obj} -> C.Hom X Y -> obj Y -> obj X
  map_id : (X : C.Obj) -> (x : obj X) -> map (C.id X) x = x
  map_comp : {X Y Z : C.Obj} -> (f : C.Hom X Y) -> (g : C.Hom Y Z) -> (x : obj Z) ->
    map (C.comp f g) x = map f (map g x)

/-- Morphism of presheaves. -/
structure PShHom {C : SmallCat} (X Y : Presheaf C) where
  app : (A : C.Obj) -> X.obj A -> Y.obj A
  naturality : {A B : C.Obj} -> (f : C.Hom A B) -> (x : X.obj B) ->
    app A (X.map f x) = Y.map f (app B x)

/-- Identity morphism of presheaves. -/
def pshId {C : SmallCat} (X : Presheaf C) : PShHom X X where
  app := fun _ x => x
  naturality := fun _ _ => rfl

/-- Composition of presheaf morphisms. -/
def pshComp {C : SmallCat} {X Y Z : Presheaf C} (f : PShHom X Y) (g : PShHom Y Z) :
    PShHom X Z where
  app := fun A x => g.app A (f.app A x)
  naturality := fun u x => by rw [f.naturality, g.naturality]

/-- Isomorphism of presheaves. -/
structure PShIso {C : SmallCat} (X Y : Presheaf C) where
  hom : PShHom X Y
  inv : PShHom Y X
  hom_inv : pshComp hom inv = pshId X
  inv_hom : pshComp inv hom = pshId Y

/-- The Yoneda presheaf `yo(A) = C(-, A)`. -/
def yo (C : SmallCat) (A : C.Obj) : Presheaf C where
  obj := fun B => C.Hom B A
  map := fun f g => C.comp f g
  map_id := fun _ g => C.id_comp g
  map_comp := fun f g h => C.comp_assoc f g h

/-- Action of Yoneda on morphisms. -/
def yoMap {C : SmallCat} {A B : C.Obj} (f : C.Hom A B) : PShHom (yo C A) (yo C B) where
  app := fun _ g => C.comp g f
  naturality := fun u x => C.comp_assoc u x f

/-- Constructive representability of a presheaf `X`: an object `R` and an
explicit presheaf isomorphism `yo C R ≃ X`. -/
structure IsRepresentable {C : SmallCat} (X : Presheaf C) where
  rep : C.Obj
  iso : PShIso (yo C rep) X

/-- A splitting of an idempotent `e : C.Hom A A`. -/
structure IdempotentSplit {C : SmallCat} {A : C.Obj} (e : C.Hom A A) where
  target : C.Obj
  retract : C.Hom A target
  section_ : C.Hom target A
  sect_retr : C.comp section_ retract = C.id target
  retr_sect : C.comp retract section_ = e

/-- A category has split idempotents if every idempotent splits constructively. -/
def HasSplitIdempotents (C : SmallCat) : Type :=
  {A : C.Obj} -> (e : C.Hom A A) -> C.comp e e = e -> IdempotentSplit e

/-- A cocone over a diagram `D : J -> C` with apex `A : C.Obj`. -/
structure Cocone {J C : SmallCat} (D : Functor J C) (A : C.Obj) where
  leg : (j : J.Obj) -> C.Hom (D.obj j) A
  comm : {j k : J.Obj} -> (u : J.Hom j k) -> C.comp (D.map u) (leg k) = leg j

/-- Universal property of a colimit cocone `c : Cocone D A`: for every `B`,
precomposition with `c` gives an explicit bijection `C.Hom A B ≃ Cocone D B`. -/
structure IsColimit {J C : SmallCat} {D : Functor J C} {A : C.Obj} (c : Cocone D A) where
  factor : {B : C.Obj} -> Cocone D B -> C.Hom A B
  factor_comm : {B : C.Obj} -> (d : Cocone D B) -> (j : J.Obj) ->
    C.comp (c.leg j) (factor d) = d.leg j
  uniq : {B : C.Obj} -> (d : Cocone D B) -> (f : C.Hom A B) ->
    ((j : J.Obj) -> C.comp (c.leg j) f = d.leg j) -> f = factor d

/-- The canonical equivalence `C.Hom A B ≃ Cocone D B` induced by `IsColimit c`. -/
def colimitEquiv {J C : SmallCat} {D : Functor J C} {A : C.Obj}
    {c : Cocone D A} (hc : IsColimit c) (B : C.Obj) : C.Hom A B ≃ Cocone D B where
  toFun := fun f =>
    { leg := fun j => C.comp (c.leg j) f
      comm := fun u => by rw [← C.comp_assoc, c.comm u] }
  invFun := hc.factor
  left_inv := fun f => (hc.uniq _ f (fun _ => rfl)).symm
  right_inv := fun d => by
    cases d with
    | mk leg comm =>
      have hleg : (fun j => C.comp (c.leg j) (hc.factor { leg := leg, comm := comm })) = leg :=
        funext (hc.factor_comm { leg := leg, comm := comm })
      simp only [hleg]

/-- A colimit package for a diagram `D : J -> C`. -/
structure ColimitCocone {J C : SmallCat} (D : Functor J C) where
  apex : C.Obj
  cocone : Cocone D apex
  isColimit : IsColimit cocone

/-- A presheaf cocone over a diagram `D : J -> C` composed with Yoneda, with apex `X`. -/
structure PShCocone {J C : SmallCat} (D : Functor J C) (X : Presheaf C) where
  leg : (j : J.Obj) -> PShHom (yo C (D.obj j)) X
  comm : {j k : J.Obj} -> (u : J.Hom j k) -> pshComp (yoMap (D.map u)) (leg k) = leg j

/-- Equivalence between `PShHom (yo C A) X` and `X.obj A` (Yoneda lemma). -/
def yonedaEquiv {C : SmallCat} (A : C.Obj) (X : Presheaf C) : PShHom (yo C A) X ≃ X.obj A where
  toFun := fun phi => phi.app A (C.id A)
  invFun := fun x =>
    { app := fun _ f => X.map f x
      naturality := fun u f => by dsimp only [yo]; exact X.map_comp u f x }
  left_inv := fun phi => by
    cases phi with
    | mk app nat =>
      have happ : (fun (B : C.Obj) (f : (yo C A).obj B) => X.map f (app A (C.id A))) = app := by
        funext B f
        have hn := nat f (C.id A)
        dsimp only [yo] at hn
        erw [C.comp_id] at hn
        exact hn.symm
      simp only [happ]
  right_inv := fun x => X.map_id A x

/-- Universal property of a presheaf colimit over `yo ∘ D`. -/
structure IsPShColimit {J C : SmallCat} {D : Functor J C} {X : Presheaf C}
    (c : PShCocone D X) where
  factor : {Y : Presheaf C} -> PShCocone D Y -> PShHom X Y
  factor_comm : {Y : Presheaf C} -> (d : PShCocone D Y) -> (j : J.Obj) ->
    pshComp (c.leg j) (factor d) = d.leg j
  uniq : {Y : Presheaf C} -> (d : PShCocone D Y) -> (f : PShHom X Y) ->
    ((j : J.Obj) -> pshComp (c.leg j) f = d.leg j) -> f = factor d

/-- Equivalence relation generating the presheaf colimit `colim_j yo(D_j)` at object `A`. -/
inductive YonedaColimRel {J C : SmallCat} (D : Functor J C) (A : C.Obj) :
    ((j : J.Obj) × C.Hom A (D.obj j)) -> ((j : J.Obj) × C.Hom A (D.obj j)) -> Prop
  | step {j k : J.Obj} (u : J.Hom j k) (f : C.Hom A (D.obj j)) :
      YonedaColimRel D A ⟨j, f⟩ ⟨k, C.comp f (D.map u)⟩
  | symm {x y : (j : J.Obj) × C.Hom A (D.obj j)} :
      YonedaColimRel D A x y -> YonedaColimRel D A y x
  | trans {x y z : (j : J.Obj) × C.Hom A (D.obj j)} :
      YonedaColimRel D A x y -> YonedaColimRel D A y z -> YonedaColimRel D A x z

/-- Explicit Setoid for the presheaf colimit `colim_j yo(D_j)` at `A`. -/
def yonedaColimSetoid {J C : SmallCat} (D : Functor J C) (A : C.Obj) :
    Setoid ((j : J.Obj) × C.Hom A (D.obj j)) where
  r := YonedaColimRel D A
  iseqv :=
    { refl := fun x => YonedaColimRel.trans (YonedaColimRel.step (J.id x.1) x.2)
        (YonedaColimRel.symm (YonedaColimRel.step (J.id x.1) x.2))
      symm := fun h => YonedaColimRel.symm h
      trans := fun h1 h2 => YonedaColimRel.trans h1 h2 }

/-- Constructive presheaf colimit `X = colim_{j : J} yo(D_j)` in `PSh C`. -/
def yonedaColim {J C : SmallCat} (D : Functor J C) : Presheaf C where
  obj := fun A => Quotient (yonedaColimSetoid D A)
  map := fun {A B} f => Quotient.lift
    (fun p => Quotient.mk (yonedaColimSetoid D A) ⟨p.1, C.comp f p.2⟩)
    (fun p q h => by
      induction h with
      | step u g =>
        apply Quotient.sound
        rw [← C.comp_assoc]
        exact YonedaColimRel.step u (C.comp f g)
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2)
  map_id := fun A x => by
    induction x using Quotient.ind with
    | _ p =>
      apply Quotient.sound
      rw [C.id_comp]
      exact (yonedaColimSetoid D A).iseqv.refl p
  map_comp := fun f g x => by
    induction x using Quotient.ind with
    | _ p =>
      apply Quotient.sound
      rw [C.comp_assoc]
      exact (yonedaColimSetoid D _).iseqv.refl ⟨p.1, C.comp f (C.comp g p.2)⟩

/-- The canonical cocone `yo(D_j) -> yonedaColim D`. -/
def yonedaColimCocone {J C : SmallCat} (D : Functor J C) :
    PShCocone D (yonedaColim D) where
  leg := fun j =>
    { app := fun A f => Quotient.mk (yonedaColimSetoid D A) ⟨j, f⟩
      naturality := fun _ _ => rfl }
  comm := fun u => by
    dsimp only [pshComp, yoMap]
    congr
    funext A f
    exact Quotient.sound (YonedaColimRel.step u f).symm

/-- Category of elements `ElemCat X = ∫ X` of a presheaf `X : Presheaf C`. -/
def ElemCat {C : SmallCat} (X : Presheaf C) : SmallCat where
  Obj := (A : C.Obj) × X.obj A
  Hom := fun p q => { f : C.Hom p.1 q.1 // X.map f q.2 = p.2 }
  id := fun p => ⟨C.id p.1, X.map_id p.1 p.2⟩
  comp := fun f g => ⟨C.comp f.1 g.1, by rw [X.map_comp, g.2, f.2]⟩
  id_comp := fun f => by cases f; congr; exact C.id_comp _
  comp_id := fun f => by cases f; congr; exact C.comp_id _
  comp_assoc := fun f g h => by
    cases f; cases g; cases h
    congr 1
    exact C.comp_assoc _ _ _

/-- Projection functor `ElemCat X -> C`. -/
def elemProj {C : SmallCat} (X : Presheaf C) : Functor (ElemCat X) C where
  obj := fun p => p.1
  map := fun f => f.1
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- A shape class `K : SmallCat -> Type` (a constructive replacement for cardinals
`< kappa` without Choice). A category `J` is `K`-filtered if every `K`-shaped
diagram in `J` admits a cocone in `J`. -/
def IsFilteredBy (K : SmallCat -> Type) (J : SmallCat) :=
  {I : SmallCat} -> K I -> (D : Functor I J) -> (j : J.Obj) × Cocone D j

/-- A category `J` has a self-cocone if the identity diagram `idFunctor J` has a cocone. -/
def HasSelfCocone (J : SmallCat) : Type :=
  (j : J.Obj) × Cocone (idFunctor J) j

/-- Constructive `K`-presentability of an object `A` in `C`: for every
`K`-filtered diagram `D : J -> C` and colimit cocone `c : Cocone D L`, `C.Hom A -`
preserves the colimit constructively. -/
structure IsPresentableBy (K : SmallCat -> Type) {C : SmallCat} (A : C.Obj) where
  factor : {J : SmallCat} -> IsFilteredBy K J -> (D : Functor J C) ->
    {L : C.Obj} -> {c : Cocone D L} -> IsColimit c ->
    C.Hom A L -> (j : J.Obj) × C.Hom A (D.obj j)
  factor_eq : {J : SmallCat} -> (hJ : IsFilteredBy K J) -> (D : Functor J C) ->
    {L : C.Obj} -> {c : Cocone D L} -> (hc : IsColimit c) ->
    (f : C.Hom A L) ->
    C.comp (factor hJ D hc f).2 (c.leg (factor hJ D hc f).1) = f
  factor_uniq : {J : SmallCat} -> (hJ : IsFilteredBy K J) -> (D : Functor J C) ->
    {L : C.Obj} -> {c : Cocone D L} -> (hc : IsColimit c) ->
    (j : J.Obj) -> (g1 g2 : C.Hom A (D.obj j)) ->
    C.comp g1 (c.leg j) = C.comp g2 (c.leg j) ->
    (k : J.Obj) × (u : J.Hom j k) ×' (C.comp g1 (D.map u) = C.comp g2 (D.map u))

/-- A `K`-colimit condition on `PSh C`: every `K`-diagram `D' : I -> ElemCat X`
factors through some stage of a `K`-filtered Yoneda colimit `X = colim_J yo(D_j)`. -/
def YonedaColimPreservesFiltered (K : SmallCat -> Type) (C : SmallCat) :=
  {J : SmallCat} -> IsFilteredBy K J -> (D : Functor J C) ->
  {I : SmallCat} -> K I -> (D' : Functor I (ElemCat (yonedaColim D))) ->
  (j : J.Obj) × (legs : (i : I.Obj) -> C.Hom (D'.obj i).1 (D.obj j)) ×'
    ((i : I.Obj) ->
      Quotient.mk (yonedaColimSetoid D (D'.obj i).1) ⟨j, legs i⟩ = (D'.obj i).2) ×'
    ({i1 i2 : I.Obj} -> (u : I.Hom i1 i2) ->
      C.comp (D'.map u).1 (legs i2) = legs i1)

/-- Choice-free `K`-smallness condition on `C`: for any `K`-filtered diagram `D : J -> C`
such that `ElemCat (yonedaColim D)` is `K`-filtered, `ElemCat (yonedaColim D)`
admits a self-cocone constructively (replacing cardinal linearity `|D| </= lambda`). -/
def ChoiceFreeSmallBound (K : SmallCat -> Type) (C : SmallCat) :=
  {J : SmallCat} -> IsFilteredBy K J -> (D : Functor J C) ->
  IsFilteredBy K (ElemCat (yonedaColim D)) ->
  HasSelfCocone (ElemCat (yonedaColim D))

/-- Constructive `K`-accessibility of a small category `C`. -/
structure IsConstructivelyAccessible (K : SmallCat -> Type) (C : SmallCat) where
  hasColimit : {J : SmallCat} -> IsFilteredBy K J -> (D : Functor J C) -> ColimitCocone D
  presentable : (A : C.Obj) -> IsPresentableBy K A

/-- Non-degenerate negative witness: the 2-element idempotent monoid `{1, e}`
with `e * e = e` viewed as a 1-object category. -/
inductive Mon2 where
  | one : Mon2
  | idem : Mon2
  deriving DecidableEq

/-- Multiplication in `Mon2`. -/
def mon2Mul : Mon2 -> Mon2 -> Mon2
  | .one, x => x
  | x, .one => x
  | .idem, .idem => .idem

/-- `nonSplitCat`: the 1-object category with morphisms `Mon2`. -/
def nonSplitCat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Mon2
  id := fun _ => .one
  comp := mon2Mul
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun f g h => by cases f <;> cases g <;> cases h <;> rfl

/-- The `Nat`-ordered index category. -/
def natCat : SmallCat where
  Obj := Nat
  Hom := fun m n => PLift (m <= n)
  id := fun _ => ⟨Nat.le_refl _⟩
  comp := fun f g => ⟨Nat.le_trans f.down g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The constant-`idem` chain `natCat -> nonSplitCat`. -/
def nonSplitChain : Functor natCat nonSplitCat where
  obj := fun _ => ()
  map := fun {m n} _ => if Nat.beq m n then Mon2.one else Mon2.idem
  map_id := fun m => by
    change (if Nat.beq m m then Mon2.one else Mon2.idem) = Mon2.one
    erw [Nat.beq_refl]; rfl
  map_comp := fun {m n k} h1 h2 => by
    have hmn := h1.down
    have hnk := h2.down
    change (if Nat.beq m k then Mon2.one else Mon2.idem) =
      mon2Mul (if Nat.beq m n then Mon2.one else Mon2.idem) (if Nat.beq n k then Mon2.one else Mon2.idem)
    cases h1eq : Nat.beq m n <;> cases h2eq : Nat.beq n k
    · have hmeq : m ≠ n := fun h => by subst h; erw [Nat.beq_refl] at h1eq; cases h1eq
      have hmk : m ≠ k := fun h => hmeq (Nat.le_antisymm hmn (h ▸ hnk))
      have h3 : Nat.beq m k = false := by
        cases hb : Nat.beq m k
        · rfl
        · exact False.elim (hmk (Nat.eq_of_beq_eq_true hb))
      rw [h3]; rfl
    · have hn : n = k := Nat.eq_of_beq_eq_true h2eq
      subst hn; rw [h1eq]; rfl
    · have hm : m = n := Nat.eq_of_beq_eq_true h1eq
      subst hm; rw [h2eq]; rfl
    · have hm : m = n := Nat.eq_of_beq_eq_true h1eq
      have hn : n = k := Nat.eq_of_beq_eq_true h2eq
      subst hm; subst hn; erw [Nat.beq_refl]; rfl

/-- Positive witness: `SplitObj` has two objects (`unitObj` and `idemObj`),
representing the Karoubi envelope (idempotent splitting) of `Mon2`. -/
inductive SplitObj where
  | unitObj : SplitObj
  | idemObj : SplitObj
  deriving DecidableEq

/-- Morphisms in `splitIdemCat`:
- `unitObj -> unitObj`: `Mon2` (`one`, `idem`);
- `unitObj -> idemObj`, `idemObj -> unitObj`, and `idemObj -> idemObj`: `Unit`. -/
def SplitHom : SplitObj -> SplitObj -> Type
  | .unitObj, .unitObj => Mon2
  | _, _ => Unit

/-- Identity morphism in `splitIdemCat`. -/
def splitId : (X : SplitObj) -> SplitHom X X
  | .unitObj => .one
  | .idemObj => ()

/-- Composition in `splitIdemCat`. -/
def splitComp : {X Y Z : SplitObj} -> SplitHom X Y -> SplitHom Y Z -> SplitHom X Z
  | .unitObj, .unitObj, .unitObj, f, g => mon2Mul f g
  | .unitObj, .unitObj, .idemObj, _, _ => ()
  | .unitObj, .idemObj, .unitObj, _, _ => .idem
  | .unitObj, .idemObj, .idemObj, _, _ => ()
  | .idemObj, .unitObj, .unitObj, _, _ => ()
  | .idemObj, .unitObj, .idemObj, _, _ => ()
  | .idemObj, .idemObj, .unitObj, _, _ => ()
  | .idemObj, .idemObj, .idemObj, _, _ => ()

/-- `splitIdemCat`: the Karoubi envelope of `nonSplitCat`. -/
def splitIdemCat : SmallCat where
  Obj := SplitObj
  Hom := SplitHom
  id := splitId
  comp := splitComp
  id_comp := fun {X Y} f => by cases X <;> cases Y <;> cases f <;> rfl
  comp_id := fun {X Y} f => by cases X <;> cases Y <;> cases f <;> rfl
  comp_assoc := fun {W X Y Z} f g h => by
    cases W <;> cases X <;> cases Y <;> cases Z <;> cases f <;> cases g <;> cases h <;> rfl

/-- Inclusion of `nonSplitCat` into `splitIdemCat` sending `()` to `unitObj`. -/
def inclSplitCat : Functor nonSplitCat splitIdemCat where
  obj := fun _ => SplitObj.unitObj
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The constant-`idem` chain `natCat -> splitIdemCat`. -/
def splitChain : Functor natCat splitIdemCat :=
  compFunctor nonSplitChain inclSplitCat

/-- Finite shape class: categories whose objects are `Fin n` and hom-sets are `Fin (m a b)`. -/
structure FiniteShape (I : SmallCat) : Type where
  objCard : Nat
  objEquiv : I.Obj ≃ Fin objCard
  homCard : I.Obj -> I.Obj -> Nat
  homEquiv : (a b : I.Obj) -> I.Hom a b ≃ Fin (homCard a b)

/--
Main theorem for MO 512002 (Choice-free / constructive accessibility of small categories):
1. Constructive Yoneda colimit universality: `yonedaColim D` is the constructive
   presheaf colimit of `yo ∘ D`.
2. Filteredness transfer without Choice: if `J` is `K`-filtered and `PSh C`
   preserves `K`-filteredness of `yonedaColim`, then `ElemCat (yonedaColim D)` is
   `K`-filtered.
3. Constructive colimit from self-cocone + split idempotents: if `C` has split
   idempotents and `ElemCat (yonedaColim D)` has a self-cocone, then `yonedaColim D`
   is representable and its representing object is a constructive colimit of `D` in `C`.
4. Choice-free accessibility: if `C` has split idempotents, `YonedaColimPreservesFiltered K C`,
   `ChoiceFreeSmallBound K C`, and `K`-presentability of objects, then `C` is
   constructively `K`-accessible.
5. Non-degenerate witnesses:
   - `nonSplitCat` fails `HasSplitIdempotents` (its `idem` does not split) and
     `nonSplitChain : natCat -> nonSplitCat` has no colimit;
   - `splitIdemCat` has split idempotents, `splitChain : natCat -> splitIdemCat`
     admits a constructive colimit (`idemObj`), and every `FiniteShape`-filtered
     `FiniteShape` diagram in `splitIdemCat` admits a constructive colimit.
-/
theorem main :
    (∀ {J C : SmallCat} (D : Functor J C), Nonempty (IsPShColimit (yonedaColimCocone D))) ∧
    (∀ {K : SmallCat -> Type} {C : SmallCat},
      Nonempty (YonedaColimPreservesFiltered K C) ->
      ∀ {J : SmallCat}, Nonempty (IsFilteredBy K J) -> (D : Functor J C) ->
        Nonempty (IsFilteredBy K (ElemCat (yonedaColim D)))) ∧
    (∀ {J C : SmallCat} (D : Functor J C),
      Nonempty (HasSplitIdempotents C) ->
      Nonempty (HasSelfCocone (ElemCat (yonedaColim D))) ->
      Nonempty (IsRepresentable (yonedaColim D)) ∧ Nonempty (ColimitCocone D)) ∧
    (∀ {K : SmallCat -> Type} {C : SmallCat},
      Nonempty (HasSplitIdempotents C) ->
      Nonempty (YonedaColimPreservesFiltered K C) ->
      Nonempty (ChoiceFreeSmallBound K C) ->
      Nonempty ((A : C.Obj) -> IsPresentableBy K A) ->
      Nonempty (IsConstructivelyAccessible K C)) ∧
    ((HasSplitIdempotents nonSplitCat -> False) ∧
      (ColimitCocone nonSplitChain -> False) ∧
      Nonempty (HasSplitIdempotents splitIdemCat) ∧
      Nonempty (ColimitCocone splitChain) ∧
      (∀ {J : SmallCat}, Nonempty (FiniteShape J) -> Nonempty (IsFilteredBy FiniteShape J) ->
        (D : Functor J splitIdemCat) -> Nonempty (ColimitCocone D))) := by
  sorry

end OMA.S_mo_512002

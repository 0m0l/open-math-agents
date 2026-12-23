import Mathlib.Logic.Basic

/-!
# Functors Defined via Limits Right Adjoint to Functors Defined via Colimits (MO-514550)

We formalize the categorical characterization of pairs of diagram functors
`F : C → Fun(D, C)` and `G : C → Fun(D^op, C)` satisfying the cone–cocone
duality condition
  `(*)  Nat(Δ X, F Y) ≃ Nat(G X, Δ Y)` naturally in `X, Y ∈ C`:

1. **Equivalence with the limit–colimit adjunction**: Whenever `F` admits `D`-limits
   and `G` admits `D^op`-colimits, `(*)` holds naturally in `X, Y` if and only if
   `colim_{D^op} ∘ G ⊣ lim_D ∘ F`.
2. **The category of adjunctions and uniqueness of mates (Kelly–Street)**: Every
   diagram `D → Adj(C, C)` (pointwise adjunctions `G_d ⊣ F_d` with mate-compatible
   structure maps) induces a pair `(F, G)` satisfying `(*)`. Conversely, given any
   `F : C → Fun(D, C)` whose pointwise components `F_d` admit left adjoints `G_d`,
   there is a unique mate-compatible contravariant structure `mapD` on `G_d` turning
   `G` into an `OpDiagramFunctor D C`, automatically satisfying `(*)`.
3. **Exact characterization for shapes with an initial object and negative answer to
   the triviality question**: If `D` has an initial object `d₀`, then `(*)` holds iff
   `G_{d₀} ⊣ F_{d₀}` (with no constraint on non-initial objects). In particular, on
   the arrow category `{0 → 1}` over `Type`, non-trivial pairs `(F, G)` exist both as
   genuine adjunction diagrams (e.g. product–exponential adjunctions `(- × A) ⊣ (A → -)`)
   and as pairs satisfying `(*)` that are not pointwise adjoint at object `1`.
4. **Canonical examples and pointed rigidity**: The span diagram `0 → Id ← 0` /
   `0 ← Id → 0` on any pointed category (abstract loop–suspension adjunction) and the
   discrete diagonal `Δ` on `Bool` (coproduct–product adjunction) satisfy `(*)`;
   moreover, in any pointed category, `(*)` forces `Cone(X, F 0)` and `Cocone(G 0, Y)`
   to be subsingleton and inhabited (contractible) for all `X, Y`.
-/

namespace OMA.S_mo_514550

/-- Explicit bijection between two types. -/
structure Bijection (α β : Type) : Type where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a : α, invFun (toFun a) = a
  right_inv : ∀ b : β, toFun (invFun b) = b

/-- A small index category. -/
structure SmallCat : Type 1 where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ d : Obj, Hom d d
  comp : ∀ {a b c : Obj}, Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id b) = f
  comp_assoc : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

/-- A locally small category (with objects in `Type 1` and hom-sets in `Type`). -/
structure Cat : Type 2 where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An endofunctor `C → C`. -/
structure EndoFunctor (C : Cat) : Type 1 where
  obj : C.Obj → C.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = C.comp (map f) (map g)

/-- An adjunction `L ⊣ R` between endofunctors on `C`. -/
structure Adjunction {C : Cat} (L R : EndoFunctor C) : Type 1 where
  homEquiv : ∀ (X Y : C.Obj), Bijection (C.Hom (L.obj X) Y) (C.Hom X (R.obj Y))
  natural_left : ∀ {X' X Y : C.Obj} (f : C.Hom X' X) (h : C.Hom (L.obj X) Y),
    (homEquiv X' Y).toFun (C.comp (L.map f) h) = C.comp f ((homEquiv X Y).toFun h)
  natural_right : ∀ {X Y Y' : C.Obj} (h : C.Hom (L.obj X) Y) (g : C.Hom Y Y'),
    (homEquiv X Y').toFun (C.comp h g) = C.comp ((homEquiv X Y).toFun h) (R.map g)

/-- A covariant diagram functor `F : C → Fun(D, C)` presented as a bifunctor `D × C → C`. -/
structure DiagramFunctor (D : SmallCat) (C : Cat) : Type 1 where
  obj : D.Obj → C.Obj → C.Obj
  mapD : ∀ {d d' : D.Obj}, D.Hom d d' → ∀ X : C.Obj, C.Hom (obj d X) (obj d' X)
  mapC : ∀ (d : D.Obj) {X Y : C.Obj}, C.Hom X Y → C.Hom (obj d X) (obj d Y)
  mapD_id : ∀ (d : D.Obj) (X : C.Obj), mapD (D.id d) X = C.id (obj d X)
  mapD_comp : ∀ {a b c : D.Obj} (α : D.Hom a b) (β : D.Hom b c) (X : C.Obj),
    mapD (D.comp α β) X = C.comp (mapD α X) (mapD β X)
  mapC_id : ∀ (d : D.Obj) (X : C.Obj), mapC d (C.id X) = C.id (obj d X)
  mapC_comp : ∀ (d : D.Obj) {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    mapC d (C.comp f g) = C.comp (mapC d f) (mapC d g)
  interchange : ∀ {d d' : D.Obj} (α : D.Hom d d') {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (mapC d f) (mapD α Y) = C.comp (mapD α X) (mapC d' f)

/-- A contravariant diagram functor `G : C → Fun(D^op, C)` presented as a bifunctor `D^op × C → C`. -/
structure OpDiagramFunctor (D : SmallCat) (C : Cat) : Type 1 where
  obj : D.Obj → C.Obj → C.Obj
  mapD : ∀ {d d' : D.Obj}, D.Hom d d' → ∀ X : C.Obj, C.Hom (obj d' X) (obj d X)
  mapC : ∀ (d : D.Obj) {X Y : C.Obj}, C.Hom X Y → C.Hom (obj d X) (obj d Y)
  mapD_id : ∀ (d : D.Obj) (X : C.Obj), mapD (D.id d) X = C.id (obj d X)
  mapD_comp : ∀ {a b c : D.Obj} (α : D.Hom a b) (β : D.Hom b c) (X : C.Obj),
    mapD (D.comp α β) X = C.comp (mapD β X) (mapD α X)
  mapC_id : ∀ (d : D.Obj) (X : C.Obj), mapC d (C.id X) = C.id (obj d X)
  mapC_comp : ∀ (d : D.Obj) {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    mapC d (C.comp f g) = C.comp (mapC d f) (mapC d g)
  interchange : ∀ {d d' : D.Obj} (α : D.Hom d d') {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (mapD α X) (mapC d f) = C.comp (mapC d' f) (mapD α Y)

/-- Pointwise endofunctor `F_d : C → C` of a covariant diagram functor. -/
def DiagramFunctor.eval {D : SmallCat} {C : Cat} (F : DiagramFunctor D C) (d : D.Obj) :
    EndoFunctor C where
  obj := F.obj d
  map := fun f => F.mapC d f
  map_id := F.mapC_id d
  map_comp := fun f g => F.mapC_comp d f g

/-- Pointwise endofunctor `G_d : C → C` of a contravariant diagram functor. -/
def OpDiagramFunctor.eval {D : SmallCat} {C : Cat} (G : OpDiagramFunctor D C) (d : D.Obj) :
    EndoFunctor C where
  obj := G.obj d
  map := fun f => G.mapC d f
  map_id := G.mapC_id d
  map_comp := fun f g => G.mapC_comp d f g

/-- A cone `Δ X ⇒ F Y` in `Fun(D, C)`. -/
structure Cone {D : SmallCat} {C : Cat} (F : DiagramFunctor D C) (X Y : C.Obj) : Type where
  leg : ∀ d : D.Obj, C.Hom X (F.obj d Y)
  comm : ∀ {d d' : D.Obj} (α : D.Hom d d'), C.comp (leg d) (F.mapD α Y) = leg d'

/-- A cocone `G X ⇒ Δ Y` in `Fun(D^op, C)`. -/
structure Cocone {D : SmallCat} {C : Cat} (G : OpDiagramFunctor D C) (X Y : C.Obj) : Type where
  leg : ∀ d : D.Obj, C.Hom (G.obj d X) Y
  comm : ∀ {d d' : D.Obj} (α : D.Hom d d'), C.comp (G.mapD α X) (leg d) = leg d'

/-- Precomposition of a cone `Δ X ⇒ F Y` with `f : X' → X`. -/
def Cone.precomp {D : SmallCat} {C : Cat} {F : DiagramFunctor D C}
    {X' X Y : C.Obj} (f : C.Hom X' X) (θ : Cone F X Y) : Cone F X' Y where
  leg := fun d => C.comp f (θ.leg d)
  comm := fun α => by rw [C.comp_assoc, θ.comm α]

/-- Postcomposition of a cone `Δ X ⇒ F Y` with `g : Y → Y'`. -/
def Cone.postcomp {D : SmallCat} {C : Cat} {F : DiagramFunctor D C}
    {X Y Y' : C.Obj} (θ : Cone F X Y) (g : C.Hom Y Y') : Cone F X Y' where
  leg := fun d => C.comp (θ.leg d) (F.mapC d g)
  comm := fun α => by rw [C.comp_assoc, F.interchange α g, ← C.comp_assoc, θ.comm α]

/-- Precomposition of a cocone `G X ⇒ Δ Y` with `f : X' → X`. -/
def Cocone.precomp {D : SmallCat} {C : Cat} {G : OpDiagramFunctor D C}
    {X' X Y : C.Obj} (f : C.Hom X' X) (ψ : Cocone G X Y) : Cocone G X' Y where
  leg := fun d => C.comp (G.mapC d f) (ψ.leg d)
  comm := fun α => by rw [← C.comp_assoc, G.interchange α f, C.comp_assoc, ψ.comm α]

/-- Postcomposition of a cocone `G X ⇒ Δ Y` with `g : Y → Y'`. -/
def Cocone.postcomp {D : SmallCat} {C : Cat} {G : OpDiagramFunctor D C}
    {X Y Y' : C.Obj} (ψ : Cocone G X Y) (g : C.Hom Y Y') : Cocone G X Y' where
  leg := fun d => C.comp (ψ.leg d) g
  comm := fun α => by rw [← C.comp_assoc, ψ.comm α]

/-- The duality condition `(*)`: a natural bijection `Cocone G X Y ≃ Cone F X Y`
    natural in `X` and `Y`. -/
structure StarEquiv {D : SmallCat} {C : Cat}
    (F : DiagramFunctor D C) (G : OpDiagramFunctor D C) : Type 1 where
  equiv : ∀ (X Y : C.Obj), Bijection (Cocone G X Y) (Cone F X Y)
  natural_left : ∀ {X' X Y : C.Obj} (f : C.Hom X' X) (ψ : Cocone G X Y),
    (equiv X' Y).toFun (ψ.precomp f) = ((equiv X Y).toFun ψ).precomp f
  natural_right : ∀ {X Y Y' : C.Obj} (ψ : Cocone G X Y) (g : C.Hom Y Y'),
    (equiv X Y').toFun (ψ.postcomp g) = ((equiv X Y).toFun ψ).postcomp g

/-- Limit functor `lim_D ∘ F : C → C` together with the universal natural bijection
    `Hom(X, (lim_D F) Y) ≃ Cone F X Y`. -/
structure LimitData {D : SmallCat} {C : Cat} (F : DiagramFunctor D C) : Type 1 where
  limF : EndoFunctor C
  univ : ∀ (X Y : C.Obj), Bijection (C.Hom X (limF.obj Y)) (Cone F X Y)
  natural_left : ∀ {X' X Y : C.Obj} (f : C.Hom X' X) (h : C.Hom X (limF.obj Y)),
    (univ X' Y).toFun (C.comp f h) = ((univ X Y).toFun h).precomp f
  natural_right : ∀ {X Y Y' : C.Obj} (h : C.Hom X (limF.obj Y)) (g : C.Hom Y Y'),
    (univ X Y').toFun (C.comp h (limF.map g)) = ((univ X Y).toFun h).postcomp g

/-- Colimit functor `colim_{D^op} ∘ G : C → C` together with the universal natural bijection
    `Hom((colim_{D^op} G) X, Y) ≃ Cocone G X Y`. -/
structure ColimitData {D : SmallCat} {C : Cat} (G : OpDiagramFunctor D C) : Type 1 where
  colimG : EndoFunctor C
  univ : ∀ (X Y : C.Obj), Bijection (C.Hom (colimG.obj X) Y) (Cocone G X Y)
  natural_left : ∀ {X' X Y : C.Obj} (f : C.Hom X' X) (h : C.Hom (colimG.obj X) Y),
    (univ X' Y).toFun (C.comp (colimG.map f) h) = ((univ X Y).toFun h).precomp f
  natural_right : ∀ {X Y Y' : C.Obj} (h : C.Hom (colimG.obj X) Y) (g : C.Hom Y Y'),
    (univ X Y').toFun (C.comp h g) = ((univ X Y).toFun h).postcomp g

/-- Mate compatibility between `F : DiagramFunctor D C`, `G : OpDiagramFunctor D C`,
    and pointwise adjunctions `adj d : G_d ⊣ F_d`. -/
def IsMatePair {D : SmallCat} {C : Cat}
    (F : DiagramFunctor D C) (G : OpDiagramFunctor D C)
    (adj : ∀ d : D.Obj, Adjunction (G.eval d) (F.eval d)) : Prop :=
  ∀ {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom (G.obj d X) Y),
    ((adj d').homEquiv X Y).toFun (C.comp (G.mapD α X) h) =
      C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y)

/-- A diagram `D → Adj(C, C)` in the category of adjunctions with mate morphisms. -/
structure AdjDiagram (D : SmallCat) (C : Cat) : Type 1 where
  F : DiagramFunctor D C
  G : OpDiagramFunctor D C
  adj : ∀ d : D.Obj, Adjunction (G.eval d) (F.eval d)
  mate : IsMatePair F G adj

/-- An initial object `d₀` in a small category `D`. -/
structure InitialObj (D : SmallCat) : Type where
  init : D.Obj
  toObj : ∀ d : D.Obj, D.Hom init d
  unique : ∀ (d : D.Obj) (α : D.Hom init d), α = toObj d

/-- A pointed category (equipped with a zero object `zero`). -/
structure PointedCat : Type 2 where
  cat : Cat
  zero : cat.Obj
  toZero : ∀ X : cat.Obj, cat.Hom X zero
  fromZero : ∀ X : cat.Obj, cat.Hom zero X
  toZero_unique : ∀ (X : cat.Obj) (f : cat.Hom X zero), f = toZero X
  fromZero_unique : ∀ (X : cat.Obj) (f : cat.Hom zero X), f = fromZero X

/-- The category `Type` of small types and functions. -/
def typeCat : Cat where
  Obj := Type
  Hom := fun A B => A → B
  id := fun _ a => a
  comp := fun f g a => g (f a)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The walking arrow category `{0 → 1}`. -/
def arrowCat : SmallCat where
  Obj := Bool
  Hom := fun a b => PLift (a = false ∨ b = true)
  id := fun a => ⟨by cases a <;> simp⟩
  comp := fun {a b c} f g => ⟨by rcases f with ⟨hf⟩; rcases g with ⟨hg⟩; cases a <;> cases b <;> cases c <;> simp_all⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Objects of the span category `{1 → 3 ← 2}`. -/
inductive SpanObj : Type where
  | left | right | center
  deriving DecidableEq

/-- Morphisms of the span category `{1 → 3 ← 2}`. -/
inductive SpanHom : SpanObj → SpanObj → Type where
  | id (x : SpanObj) : SpanHom x x
  | leftToCenter : SpanHom SpanObj.left SpanObj.center
  | rightToCenter : SpanHom SpanObj.right SpanObj.center

/-- The span category `{1 → 3 ← 2}`. -/
def spanCat : SmallCat where
  Obj := SpanObj
  Hom := SpanHom
  id := SpanHom.id
  comp := fun f g =>
    match f, g with
    | SpanHom.id _, h => h
    | h, SpanHom.id _ => h
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun f g h => by cases f <;> cases g <;> cases h <;> rfl

/-- The 2-object discrete category `1 ⊔ 1`. -/
def discreteTwoCat : SmallCat where
  Obj := Bool
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun f g => ⟨f.down.trans g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The abstract span diagram `0 → Id ← 0` on a pointed category `P`. -/
def pointedSpanF (P : PointedCat) : DiagramFunctor spanCat P.cat where
  obj := fun d X =>
    match d with
    | SpanObj.center => X
    | SpanObj.left => P.zero
    | SpanObj.right => P.zero
  mapD := fun {_ _} α X =>
    match α with
    | SpanHom.id SpanObj.center => P.cat.id X
    | SpanHom.id SpanObj.left => P.cat.id P.zero
    | SpanHom.id SpanObj.right => P.cat.id P.zero
    | SpanHom.leftToCenter => P.fromZero X
    | SpanHom.rightToCenter => P.fromZero X
  mapC := fun d {_ _} f =>
    match d with
    | SpanObj.center => f
    | SpanObj.left => P.cat.id P.zero
    | SpanObj.right => P.cat.id P.zero
  mapD_id := fun d _ => by cases d <;> rfl
  mapD_comp := fun {a _ _} α β _ => by
    cases α with
    | id =>
        cases β with
        | id => cases a <;> exact (P.cat.id_comp _).symm
        | leftToCenter => exact (P.cat.id_comp _).symm
        | rightToCenter => exact (P.cat.id_comp _).symm
    | leftToCenter =>
        cases β with
        | id _ => exact (P.cat.comp_id _).symm
    | rightToCenter =>
        cases β with
        | id _ => exact (P.cat.comp_id _).symm
  mapC_id := fun d _ => by cases d <;> rfl
  mapC_comp := fun d {_ _ _} _ _ => by cases d <;> first | rfl | exact (P.cat.id_comp _).symm
  interchange := fun {d _} α {_ _} _ => by
    cases α with
    | id =>
        cases d <;> exact (P.cat.comp_id _).trans (P.cat.id_comp _).symm
    | leftToCenter =>
        rw [P.cat.id_comp]
        exact (P.fromZero_unique _ _).symm
    | rightToCenter =>
        rw [P.cat.id_comp]
        exact (P.fromZero_unique _ _).symm

/-- The opposite cospan diagram `0 ← Id → 0` on a pointed category `P`. -/
def pointedSpanG (P : PointedCat) : OpDiagramFunctor spanCat P.cat where
  obj := fun d X =>
    match d with
    | SpanObj.center => X
    | SpanObj.left => P.zero
    | SpanObj.right => P.zero
  mapD := fun {_ _} α X =>
    match α with
    | SpanHom.id SpanObj.center => P.cat.id X
    | SpanHom.id SpanObj.left => P.cat.id P.zero
    | SpanHom.id SpanObj.right => P.cat.id P.zero
    | SpanHom.leftToCenter => P.toZero X
    | SpanHom.rightToCenter => P.toZero X
  mapC := fun d {_ _} f =>
    match d with
    | SpanObj.center => f
    | SpanObj.left => P.cat.id P.zero
    | SpanObj.right => P.cat.id P.zero
  mapD_id := fun d _ => by cases d <;> rfl
  mapD_comp := fun {a _ _} α β _ => by
    cases α with
    | id =>
        cases β with
        | id => cases a <;> exact (P.cat.id_comp _).symm
        | leftToCenter => exact (P.cat.comp_id _).symm
        | rightToCenter => exact (P.cat.comp_id _).symm
    | leftToCenter =>
        cases β with
        | id _ => exact (P.cat.id_comp _).symm
    | rightToCenter =>
        cases β with
        | id _ => exact (P.cat.id_comp _).symm
  mapC_id := fun d _ => by cases d <;> rfl
  mapC_comp := fun d {_ _ _} _ _ => by cases d <;> first | rfl | exact (P.cat.id_comp _).symm
  interchange := fun {d _} α {_ _} _ => by
    cases α with
    | id =>
        cases d <;> exact (P.cat.id_comp _).trans (P.cat.comp_id _).symm
    | leftToCenter =>
        rw [P.cat.comp_id]
        exact (P.toZero_unique _ _).symm
    | rightToCenter =>
        rw [P.cat.comp_id]
        exact (P.toZero_unique _ _).symm

/-- The diagonal diagram `Δ = (Id, Id)` on the 2-object discrete category. -/
def discreteDiagF (C : Cat) : DiagramFunctor discreteTwoCat C where
  obj := fun _ X => X
  mapD := fun {_ _} _ X => C.id X
  mapC := fun _ {_ _} f => f
  mapD_id := fun _ _ => rfl
  mapD_comp := fun {_ _ _} _ _ _ => (C.id_comp _).symm
  mapC_id := fun _ _ => rfl
  mapC_comp := fun _ {_ _ _} _ _ => rfl
  interchange := fun {_ _} _ {_ _} f => (C.comp_id f).trans (C.id_comp f).symm

/-- The opposite diagonal diagram `Δ^op = (Id, Id)` on the 2-object discrete category. -/
def discreteDiagG (C : Cat) : OpDiagramFunctor discreteTwoCat C where
  obj := fun _ X => X
  mapD := fun {_ _} _ X => C.id X
  mapC := fun _ {_ _} f => f
  mapD_id := fun _ _ => rfl
  mapD_comp := fun {_ _ _} _ _ _ => (C.id_comp _).symm
  mapC_id := fun _ _ => rfl
  mapC_comp := fun _ {_ _ _} _ _ => rfl
  interchange := fun {_ _} _ {_ _} f => (C.id_comp f).trans (C.comp_id f).symm

/-- Main theorem (MO-514550): Complete characterization of limit–colimit adjoint diagram
    pairs `(F, G)` via the category of adjunctions with mates, initial-object reduction,
    non-trivial counterexamples on `{0 → 1}`, and canonical pointed/discrete examples. -/
theorem main :
    -- Part 1: Equivalence of (*) with the limit–colimit adjunction
    (∀ (D : SmallCat) (C : Cat) (F : DiagramFunctor D C) (G : OpDiagramFunctor D C)
       (L : LimitData F) (K : ColimitData G),
       Nonempty (StarEquiv F G) ↔ Nonempty (Adjunction K.colimG L.limF)) ∧
    -- Part 2: Adjunction diagrams (D → Adj(C, C)) always satisfy (*), and mates are unique
    ((∀ (D : SmallCat) (C : Cat) (A : AdjDiagram D C), Nonempty (StarEquiv A.F A.G)) ∧
     (∀ (D : SmallCat) (C : Cat) (F : DiagramFunctor D C)
        (Gobj : D.Obj → EndoFunctor C)
        (adj : ∀ d : D.Obj, Adjunction (Gobj d) (F.eval d)),
        ∃ (mapD : ∀ {d d' : D.Obj}, D.Hom d d' → ∀ X : C.Obj, C.Hom ((Gobj d').obj X) ((Gobj d).obj X)),
          (∀ (d : D.Obj) (X : C.Obj), mapD (D.id d) X = C.id ((Gobj d).obj X)) ∧
          (∀ {a b c : D.Obj} (α : D.Hom a b) (β : D.Hom b c) (X : C.Obj),
            mapD (D.comp α β) X = C.comp (mapD β X) (mapD α X)) ∧
          (∀ {d d' : D.Obj} (α : D.Hom d d') {X Y : C.Obj} (f : C.Hom X Y),
            C.comp (mapD α X) ((Gobj d).map f) = C.comp ((Gobj d').map f) (mapD α Y)) ∧
          (∀ {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
            ((adj d').homEquiv X Y).toFun (C.comp (mapD α X) h) =
              C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y)) ∧
          (∀ (mapD' : ∀ {d d' : D.Obj}, D.Hom d d' → ∀ X : C.Obj, C.Hom ((Gobj d').obj X) ((Gobj d).obj X)),
            (∀ {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
              ((adj d').homEquiv X Y).toFun (C.comp (mapD' α X) h) =
                C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y)) →
            ∀ {d d' : D.Obj} (α : D.Hom d d') (X : C.Obj),
              mapD' α X = mapD α X))) ∧
    -- Part 3: Initial-object characterization and non-trivial arrow examples on Type
    ((∀ (D : SmallCat) (I : InitialObj D) (C : Cat)
        (F : DiagramFunctor D C) (G : OpDiagramFunctor D C),
        Nonempty (StarEquiv F G) ↔ Nonempty (Adjunction (G.eval I.init) (F.eval I.init))) ∧
     (∃ (A : AdjDiagram arrowCat typeCat),
        (∃ X : Type, ¬Nonempty (Bijection (A.F.obj false X) X) ∧
          ¬Nonempty (Bijection (A.F.obj false X) Unit)) ∧
        Nonempty (StarEquiv A.F A.G)) ∧
     (∃ (F : DiagramFunctor arrowCat typeCat) (G : OpDiagramFunctor arrowCat typeCat),
        Nonempty (StarEquiv F G) ∧
        ¬Nonempty (Adjunction (G.eval true) (F.eval true)))) ∧
    -- Part 4: Span (loop-suspension) & discrete diagonal examples, plus pointed rigidity
    ((∀ (P : PointedCat), Nonempty (StarEquiv (pointedSpanF P) (pointedSpanG P))) ∧
     (∀ (C : Cat), Nonempty (StarEquiv (discreteDiagF C) (discreteDiagG C))) ∧
     (∀ (P : PointedCat) (D : SmallCat)
        (F : DiagramFunctor D P.cat) (G : OpDiagramFunctor D P.cat),
        Nonempty (StarEquiv F G) →
        (∀ X : P.cat.Obj, Nonempty (Cone F X P.zero) ∧ ∀ θ₁ θ₂ : Cone F X P.zero, θ₁ = θ₂) ∧
        (∀ Y : P.cat.Obj, Nonempty (Cocone G P.zero Y) ∧ ∀ ψ₁ ψ₂ : Cocone G P.zero Y, ψ₁ = ψ₂))) := by
  sorry

end OMA.S_mo_514550

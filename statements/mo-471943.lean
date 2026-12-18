import Mathlib.Logic.Equiv.Defs

/-!
# Pullbacks in Cat as 2-cartesian 1-cells in Fib → Cat

Source: https://mathoverflow.net/questions/471943

In proving that the codomain 2-functor `cod : Fib → Cat` is a 2-fibration, strict pullbacks
in `Cat` construct 2-cartesian 1-cells in `Fib`:
1. Given a Grothendieck fibration `p : E → B` and any functor `u : I → B`, the pullback
   projection `pbFst u p : I ×_B E → I` is a Grothendieck fibration.
2. (1-cell universal property) Any compatible pair of functors `V : X → I` and `F : X → E`
   lifts uniquely to a functor `H : X → I ×_B E` with `pbFst ∘ H = V` and `pbSnd ∘ H = F`.
3. (2-cell / 2-cartesian universal property) For any two functors `H₁ H₂ : X → I ×_B E`,
   natural transformations `H₁ ⇒ H₂` are in canonical bijection with compatible pairs of
   natural transformations `pbFst ∘ H₁ ⇒ pbFst ∘ H₂` and `pbSnd ∘ H₁ ⇒ pbSnd ∘ H₂`.
4. (Negative witness) Not every functor of small categories is a Grothendieck fibration.
-/

namespace OMA.S_mo_471943

/-- A small category in diagrammatic composition order (`comp f g` is `f` followed by `g`). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- Transport an equality of objects to an identity morphism. -/
def eqToHom (C : SmallCat) {X Y : C.Obj} (h : X = Y) : C.Hom X Y :=
  h ▸ C.id X

/-- A functor between small categories. -/
structure Functor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Composition of functors (`F` followed by `G`). -/
def functorComp {C D E : SmallCat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => (congrArg G.map (F.map_id X)).trans (G.map_id (F.obj X))
  map_comp := fun f g => (congrArg G.map (F.map_comp f g)).trans (G.map_comp (F.map f) (F.map g))

/-- A natural transformation between parallel functors. -/
structure NatTrans {C D : SmallCat} (F G : Functor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

/-- A morphism `g : e₁ → e₂` in `E` is `p`-cartesian. -/
def IsCartesian {E B : SmallCat} (p : Functor E B) {e₁ e₂ : E.Obj} (g : E.Hom e₁ e₂) : Prop :=
  ∀ (e₀ : E.Obj) (h : E.Hom e₀ e₂) (k : B.Hom (p.obj e₀) (p.obj e₁)),
    B.comp k (p.map g) = p.map h →
    ∃! m : E.Hom e₀ e₁, E.comp m g = h ∧ p.map m = k

/-- A functor `p : E → B` is a Grothendieck fibration if every base arrow into `p(e₂)` admits
a `p`-cartesian lift. -/
def IsFibration {E B : SmallCat} (p : Functor E B) : Prop :=
  ∀ (e₂ : E.Obj) (b₁ : B.Obj) (f : B.Hom b₁ (p.obj e₂)),
    ∃ (e₁ : E.Obj) (he : p.obj e₁ = b₁) (g : E.Hom e₁ e₂),
      B.comp (eqToHom B he) f = p.map g ∧ IsCartesian p g

/-- Objects of the strict pullback category `I ×_B E`. -/
structure PbObj {I E B : SmallCat} (u : Functor I B) (p : Functor E B) where
  i : I.Obj
  e : E.Obj
  eq : u.obj i = p.obj e

/-- Morphisms of the strict pullback category `I ×_B E`. -/
structure PbHom {I E B : SmallCat} {u : Functor I B} {p : Functor E B}
    (x y : PbObj u p) where
  fst : I.Hom x.i y.i
  snd : E.Hom x.e y.e
  compat : B.comp (u.map fst) (eqToHom B y.eq) = B.comp (eqToHom B x.eq) (p.map snd)

/-- Identity morphism in `I ×_B E`. -/
def pbId {I E B : SmallCat} {u : Functor I B} {p : Functor E B}
    (x : PbObj u p) : PbHom x x where
  fst := I.id x.i
  snd := E.id x.e
  compat := by
    rw [u.map_id, p.map_id, B.id_comp, B.comp_id]

/-- Composition of morphisms in `I ×_B E`. -/
def pbComp {I E B : SmallCat} {u : Functor I B} {p : Functor E B}
    {x y z : PbObj u p} (f : PbHom x y) (g : PbHom y z) : PbHom x z where
  fst := I.comp f.fst g.fst
  snd := E.comp f.snd g.snd
  compat := by
    rw [u.map_comp, p.map_comp, B.assoc, g.compat, ← B.assoc, f.compat, B.assoc]

/-- The strict pullback category `I ×_B E` in `Cat`. -/
def pbCat {I E B : SmallCat} (u : Functor I B) (p : Functor E B) : SmallCat where
  Obj := PbObj u p
  Hom := PbHom
  id := pbId
  comp := pbComp
  id_comp := fun {x y} f => by
    have hEq : ∀ {a₁ a₂ : I.Hom x.i y.i} {b₁ b₂ : E.Hom x.e y.e} {c₁ c₂},
        a₁ = a₂ → b₁ = b₂ → PbHom.mk (u := u) (p := p) (x := x) (y := y) a₁ b₁ c₁ =
          PbHom.mk a₂ b₂ c₂ := by
      rintro _ _ _ _ _ _ rfl rfl
      rfl
    exact hEq (I.id_comp f.fst) (E.id_comp f.snd)
  comp_id := fun {x y} f => by
    have hEq : ∀ {a₁ a₂ : I.Hom x.i y.i} {b₁ b₂ : E.Hom x.e y.e} {c₁ c₂},
        a₁ = a₂ → b₁ = b₂ → PbHom.mk (u := u) (p := p) (x := x) (y := y) a₁ b₁ c₁ =
          PbHom.mk a₂ b₂ c₂ := by
      rintro _ _ _ _ _ _ rfl rfl
      rfl
    exact hEq (I.comp_id f.fst) (E.comp_id f.snd)
  assoc := fun {w x y z} f g h => by
    have hEq : ∀ {a₁ a₂ : I.Hom w.i z.i} {b₁ b₂ : E.Hom w.e z.e} {c₁ c₂},
        a₁ = a₂ → b₁ = b₂ → PbHom.mk (u := u) (p := p) (x := w) (y := z) a₁ b₁ c₁ =
          PbHom.mk a₂ b₂ c₂ := by
      rintro _ _ _ _ _ _ rfl rfl
      rfl
    exact hEq (I.assoc f.fst g.fst h.fst) (E.assoc f.snd g.snd h.snd)

/-- First projection `I ×_B E → I`. -/
def pbFst {I E B : SmallCat} (u : Functor I B) (p : Functor E B) :
    Functor (pbCat u p) I where
  obj := fun x => x.i
  map := fun f => f.fst
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Second projection `I ×_B E → E`. -/
def pbSnd {I E B : SmallCat} (u : Functor I B) (p : Functor E B) :
    Functor (pbCat u p) E where
  obj := fun x => x.e
  map := fun f => f.snd
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Compatible pair of natural transformations over a pullback square. -/
def CompatNatPair {X I E B : SmallCat} {u : Functor I B} {p : Functor E B}
    (H₁ H₂ : Functor X (pbCat u p)) : Type :=
  { pair : NatTrans (functorComp H₁ (pbFst u p)) (functorComp H₂ (pbFst u p)) ×
           NatTrans (functorComp H₁ (pbSnd u p)) (functorComp H₂ (pbSnd u p)) //
    ∀ x : X.Obj,
      B.comp (u.map (pair.1.app x)) (eqToHom B (H₂.obj x).eq) =
      B.comp (eqToHom B (H₁.obj x).eq) (p.map (pair.2.app x)) }

/-- Main theorem for MathOverflow 471943: pullbacks in `Cat` preserve Grothendieck fibrations,
satisfy both the 1-cell and 2-cell (2-cartesian) universal properties, and Grothendieck
fibrations are a nontrivial class of functors. -/
theorem main :
    (∀ (I E B : SmallCat) (u : Functor I B) (p : Functor E B),
      IsFibration p → IsFibration (pbFst u p)) ∧
    (∀ (X I E B : SmallCat) (u : Functor I B) (p : Functor E B)
      (V : Functor X I) (F : Functor X E)
      (hobj : ∀ x : X.Obj, u.obj (V.obj x) = p.obj (F.obj x)),
      (∀ {x y : X.Obj} (f : X.Hom x y),
        B.comp (u.map (V.map f)) (eqToHom B (hobj y)) =
        B.comp (eqToHom B (hobj x)) (p.map (F.map f))) →
      ∃! H : Functor X (pbCat u p),
        functorComp H (pbFst u p) = V ∧ functorComp H (pbSnd u p) = F) ∧
    (∀ (X I E B : SmallCat) (u : Functor I B) (p : Functor E B)
      (H₁ H₂ : Functor X (pbCat u p)),
      Nonempty (NatTrans H₁ H₂ ≃ CompatNatPair H₁ H₂)) ∧
    (∃ (E B : SmallCat) (p : Functor E B), ¬ IsFibration p) := by
  sorry

end OMA.S_mo_471943

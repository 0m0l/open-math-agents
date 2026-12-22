import Mathlib.Logic.Equiv.Defs

/-!
# Categories of spans from categories of fibrant objects

Source: https://mathoverflow.net/questions/180494

Let `C` be a category of fibrant objects (in the sense of Ken Brown). For objects `X, Y` of `C`,
let `SpanCat C X Y` be the category of spans `X <- X' -> Y` whose left leg `X' -> X` is a trivial
fibration, and let `SpanCat' C X Y` be the full subcategory of spans whose right leg `X' -> Y` is
a fibration.

We formalize that the inclusion functor `spanIncl : SpanCat' C X Y -> SpanCat C X Y` induces a
simplicial homotopy equivalence on nerves `nerve (SpanCat' C X Y) -> nerve (SpanCat C X Y)` (and
hence a homotopy equivalence on geometric realizations), together with a concrete non-degeneracy
witness showing that `SpanCat' C X Y` is in general a strictly proper nonempty full subcategory of
`SpanCat C X Y`.

Conventions:
* `Cat` models locally small categories (`Obj : Type 1`, `Hom : Obj -> Obj -> Type`).
* `CFO` gives Ken Brown's axioms for a category of fibrant objects (weak equivalences satisfying
  2-out-of-3, fibrations closed under composition, isomorphisms in both classes, terminal object
  with fibrant objects, pullbacks along fibrations preserving fibrations and trivial fibrations,
  and path objects `Y^I` for all objects `Y`).
* `SSet`, `nerve`, `nerveMap`, `SimpHomotopy`, and `IsSimpHomotopyEquiv` formulate simplicial sets,
  nerves of categories, and simplicial homotopy equivalences via `Δ^1`.
-/

namespace OMA.S_mo_180494

/-- A locally small category (`comp g f = g ∘ f`). -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f

/-- An isomorphism in a category `C`. -/
def IsIso (C : Cat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- A functor between locally small categories. -/
structure Func (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- A category of fibrant objects in the sense of Ken Brown. -/
structure CFO where
  cat : Cat
  isWeq : ∀ {A B : cat.Obj}, cat.Hom A B → Prop
  isFib : ∀ {A B : cat.Obj}, cat.Hom A B → Prop
  iso_isWeq : ∀ {A B : cat.Obj} (f : cat.Hom A B), IsIso cat f → isWeq f
  iso_isFib : ∀ {A B : cat.Obj} (f : cat.Hom A B), IsIso cat f → isFib f
  weq_comp : ∀ {A B C : cat.Obj} (g : cat.Hom B C) (f : cat.Hom A B),
    isWeq g → isWeq f → isWeq (cat.comp g f)
  weq_of_comp_left : ∀ {A B C : cat.Obj} (g : cat.Hom B C) (f : cat.Hom A B),
    isWeq (cat.comp g f) → isWeq g → isWeq f
  weq_of_comp_right : ∀ {A B C : cat.Obj} (g : cat.Hom B C) (f : cat.Hom A B),
    isWeq (cat.comp g f) → isWeq f → isWeq g
  fib_comp : ∀ {A B C : cat.Obj} (g : cat.Hom B C) (f : cat.Hom A B),
    isFib g → isFib f → isFib (cat.comp g f)
  term : cat.Obj
  toTerm : ∀ X : cat.Obj, cat.Hom X term
  toTerm_uniq : ∀ {X : cat.Obj} (f g : cat.Hom X term), f = g
  toTerm_isFib : ∀ X : cat.Obj, isFib (toTerm X)
  pbObj : ∀ {A B C : cat.Obj} (p : cat.Hom A B), isFib p → cat.Hom C B → cat.Obj
  pbFst : ∀ {A B C : cat.Obj} (p : cat.Hom A B) (hp : isFib p) (g : cat.Hom C B),
    cat.Hom (pbObj p hp g) C
  pbSnd : ∀ {A B C : cat.Obj} (p : cat.Hom A B) (hp : isFib p) (g : cat.Hom C B),
    cat.Hom (pbObj p hp g) A
  pbComm : ∀ {A B C : cat.Obj} (p : cat.Hom A B) (hp : isFib p) (g : cat.Hom C B),
    cat.comp g (pbFst p hp g) = cat.comp p (pbSnd p hp g)
  pbLift : ∀ {A B C Z : cat.Obj} (p : cat.Hom A B) (hp : isFib p) (g : cat.Hom C B)
      (u : cat.Hom Z C) (v : cat.Hom Z A),
    cat.comp g u = cat.comp p v → cat.Hom Z (pbObj p hp g)
  pbLift_fst : ∀ {A B C Z : cat.Obj} (p : cat.Hom A B) (hp : isFib p) (g : cat.Hom C B)
      (u : cat.Hom Z C) (v : cat.Hom Z A) (h : cat.comp g u = cat.comp p v),
    cat.comp (pbFst p hp g) (pbLift p hp g u v h) = u
  pbLift_snd : ∀ {A B C Z : cat.Obj} (p : cat.Hom A B) (hp : isFib p) (g : cat.Hom C B)
      (u : cat.Hom Z C) (v : cat.Hom Z A) (h : cat.comp g u = cat.comp p v),
    cat.comp (pbSnd p hp g) (pbLift p hp g u v h) = v
  pbLift_uniq : ∀ {A B C Z : cat.Obj} (p : cat.Hom A B) (hp : isFib p) (g : cat.Hom C B)
      (h₁ h₂ : cat.Hom Z (pbObj p hp g)),
    cat.comp (pbFst p hp g) h₁ = cat.comp (pbFst p hp g) h₂ →
    cat.comp (pbSnd p hp g) h₁ = cat.comp (pbSnd p hp g) h₂ →
    h₁ = h₂
  pbFst_isFib : ∀ {A B C : cat.Obj} (p : cat.Hom A B) (hp : isFib p) (g : cat.Hom C B),
    isFib (pbFst p hp g)
  pbFst_isWeq : ∀ {A B C : cat.Obj} (p : cat.Hom A B) (hp : isFib p) (g : cat.Hom C B),
    isWeq p → isWeq (pbFst p hp g)
  pathObj : cat.Obj → cat.Obj
  pathRefl : ∀ Y : cat.Obj, cat.Hom Y (pathObj Y)
  pathEnd : ∀ Y : cat.Obj,
    cat.Hom (pathObj Y) (pbObj (toTerm Y) (toTerm_isFib Y) (toTerm Y))
  pathRefl_isWeq : ∀ Y : cat.Obj, isWeq (pathRefl Y)
  pathEnd_isFib : ∀ Y : cat.Obj, isFib (pathEnd Y)
  pathEnd_fst_refl : ∀ Y : cat.Obj,
    cat.comp (pbFst (toTerm Y) (toTerm_isFib Y) (toTerm Y)) (cat.comp (pathEnd Y) (pathRefl Y)) =
      cat.id Y
  pathEnd_snd_refl : ∀ Y : cat.Obj,
    cat.comp (pbSnd (toTerm Y) (toTerm_isFib Y) (toTerm Y)) (cat.comp (pathEnd Y) (pathRefl Y)) =
      cat.id Y

/-- A trivial fibration is a morphism that is both a weak equivalence and a fibration. -/
def IsTrivFib (C : CFO) {A B : C.cat.Obj} (f : C.cat.Hom A B) : Prop :=
  C.isWeq f ∧ C.isFib f

/-- Objects of `SpanCat C X Y`: spans `X <- apex -> Y` with left leg a trivial fibration. -/
structure SpanObj (C : CFO) (X Y : C.cat.Obj) : Type 1 where
  apex : C.cat.Obj
  left : C.cat.Hom apex X
  right : C.cat.Hom apex Y
  left_trivFib : IsTrivFib C left

/-- Morphisms of spans between `s` and `t`. -/
structure SpanHom (C : CFO) {X Y : C.cat.Obj} (s t : SpanObj C X Y) : Type where
  hom : C.cat.Hom s.apex t.apex
  left_comm : C.cat.comp t.left hom = s.left
  right_comm : C.cat.comp t.right hom = s.right

/-- The category `Hom_(X, Y)` of spans `X <- X' -> Y` with `X' -> X` a trivial fibration. -/
def SpanCat (C : CFO) (X Y : C.cat.Obj) : Cat where
  Obj := SpanObj C X Y
  Hom s t := SpanHom C s t
  id s := {
    hom := C.cat.id s.apex
    left_comm := C.cat.comp_id s.left
    right_comm := C.cat.comp_id s.right
  }
  comp g f := {
    hom := C.cat.comp g.hom f.hom
    left_comm := by rw [C.cat.assoc, g.left_comm, f.left_comm]
    right_comm := by rw [C.cat.assoc, g.right_comm, f.right_comm]
  }
  id_comp f := by
    cases f
    dsimp only
    congr 1
    exact C.cat.id_comp _
  comp_id f := by
    cases f
    dsimp only
    congr 1
    exact C.cat.comp_id _
  assoc h g f := by
    cases h; cases g; cases f
    dsimp only
    congr 1
    exact C.cat.assoc _ _ _

/-- Objects of `SpanCat' C X Y`: spans whose right leg is also a fibration. -/
structure FibSpanObj (C : CFO) (X Y : C.cat.Obj) : Type 1 where
  span : SpanObj C X Y
  right_fib : C.isFib span.right

/-- The full subcategory `Hom'_(X, Y)` of spans with fibrant right leg `X' -> Y`. -/
def SpanCat' (C : CFO) (X Y : C.cat.Obj) : Cat where
  Obj := FibSpanObj C X Y
  Hom s t := SpanHom C s.span t.span
  id s := (SpanCat C X Y).id s.span
  comp g f := (SpanCat C X Y).comp g f
  id_comp f := (SpanCat C X Y).id_comp f
  comp_id f := (SpanCat C X Y).comp_id f
  assoc h g f := (SpanCat C X Y).assoc h g f

/-- The full inclusion functor `SpanCat' C X Y -> SpanCat C X Y`. -/
def spanIncl (C : CFO) (X Y : C.cat.Obj) : Func (SpanCat' C X Y) (SpanCat C X Y) where
  obj s := s.span
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Order-preserving maps `[m] -> [n]` in the simplex category `Δ`. -/
def SimplexHom (m n : Nat) : Type :=
  { f : Fin (m + 1) → Fin (n + 1) // ∀ i j : Fin (m + 1), i.1 ≤ j.1 → (f i).1 ≤ (f j).1 }

/-- A simplicial set `Δ^op -> Type 1`. -/
structure SSet where
  obj : Nat → Type 1
  map : ∀ {m n : Nat}, SimplexHom m n → obj n → obj m
  map_id : ∀ {n : Nat} (x : obj n), map ⟨id, fun _ _ h => h⟩ x = x
  map_comp : ∀ {k m n : Nat} (β : SimplexHom m n) (α : SimplexHom k m) (x : obj n),
    map ⟨fun i => β.1 (α.1 i), fun _ _ h => β.2 _ _ (α.2 _ _ h)⟩ x = map α (map β x)

/-- A morphism of simplicial sets. -/
structure SSetHom (X Y : SSet) where
  app : ∀ {n : Nat}, X.obj n → Y.obj n
  naturality : ∀ {m n : Nat} (α : SimplexHom m n) (x : X.obj n),
    app (X.map α x) = Y.map α (app x)

/-- Identity morphism of simplicial sets. -/
def idSSetHom (X : SSet) : SSetHom X X where
  app x := x
  naturality _ _ := rfl

/-- Composition of morphisms of simplicial sets. -/
def compSSetHom {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y) : SSetHom X Z where
  app x := g.app (f.app x)
  naturality α x := by rw [f.naturality, g.naturality]

/-- Product of simplicial sets. -/
def ssetProd (X Y : SSet) : SSet where
  obj n := X.obj n × Y.obj n
  map α p := (X.map α p.1, Y.map α p.2)
  map_id p := by rw [X.map_id, Y.map_id]
  map_comp β α p := by rw [X.map_comp, Y.map_comp]

/-- The standard 1-simplex `Δ^1`. -/
def delta1 : SSet where
  obj n := PLift (SimplexHom n 1)
  map α τ := ⟨⟨fun i => τ.down.1 (α.1 i), fun _ _ h => τ.down.2 _ _ (α.2 _ _ h)⟩⟩
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The constant 0-vertex simplex in `Δ^1`. -/
def delta1Zero (n : Nat) : delta1.obj n :=
  ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => Nat.le_refl 0⟩⟩

/-- The constant 1-vertex simplex in `Δ^1`. -/
def delta1One (n : Nat) : delta1.obj n :=
  ⟨⟨fun _ => ⟨1, by decide⟩, fun _ _ _ => Nat.le_refl 1⟩⟩

/-- A simplicial homotopy `X × Δ^1 -> Y` from `f` to `g`. -/
structure SimpHomotopy {X Y : SSet} (f g : SSetHom X Y) where
  homotopy : SSetHom (ssetProd X delta1) Y
  at_zero : ∀ {n : Nat} (x : X.obj n), homotopy.app (x, delta1Zero n) = f.app x
  at_one : ∀ {n : Nat} (x : X.obj n), homotopy.app (x, delta1One n) = g.app x

/-- A simplicial map `f : X -> Y` is a simplicial homotopy equivalence. -/
structure IsSimpHomotopyEquiv {X Y : SSet} (f : SSetHom X Y) where
  inv : SSetHom Y X
  leftHomotopy : SimpHomotopy (idSSetHom X) (compSSetHom inv f)
  rightHomotopy : SimpHomotopy (idSSetHom Y) (compSSetHom f inv)

/-- An `n`-simplex in the nerve of a category `C` (a functor `[n] -> C`). -/
structure NerveSimplex (C : Cat) (n : Nat) : Type 1 where
  obj : Fin (n + 1) → C.Obj
  hom : ∀ (i j : Fin (n + 1)), i.1 ≤ j.1 → C.Hom (obj i) (obj j)
  hom_refl : ∀ i : Fin (n + 1), hom i i (Nat.le_refl i.1) = C.id (obj i)
  hom_trans : ∀ (i j k : Fin (n + 1)) (hij : i.1 ≤ j.1) (hjk : j.1 ≤ k.1),
    hom i k (Nat.le_trans hij hjk) = C.comp (hom j k hjk) (hom i j hij)

/-- The nerve of a category `C`. -/
def nerve (C : Cat) : SSet where
  obj n := NerveSimplex C n
  map α σ := {
    obj := fun i => σ.obj (α.1 i)
    hom := fun i j h => σ.hom (α.1 i) (α.1 j) (α.2 i j h)
    hom_refl := fun i => σ.hom_refl (α.1 i)
    hom_trans := fun i j k hij hjk => σ.hom_trans (α.1 i) (α.1 j) (α.1 k) (α.2 i j hij) (α.2 j k hjk)
  }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The simplicial map induced by a functor `F : C -> D` on nerves. -/
def nerveMap {C D : Cat} (F : Func C D) : SSetHom (nerve C) (nerve D) where
  app σ := {
    obj := fun i => F.obj (σ.obj i)
    hom := fun i j h => F.map (σ.hom i j h)
    hom_refl := fun i => by rw [σ.hom_refl, F.map_id]
    hom_trans := fun i j k hij hjk => by rw [σ.hom_trans, F.map_comp]
  }
  naturality _ _ := rfl

theorem main :
    (∀ (C : CFO) (X Y : C.cat.Obj),
      Nonempty (IsSimpHomotopyEquiv (nerveMap (spanIncl C X Y)))) ∧
    (∃ (C : CFO) (X Y : C.cat.Obj),
      Nonempty (SpanCat' C X Y).Obj ∧
      ∃ s : (SpanCat C X Y).Obj, ¬ C.isFib s.right) := by
  sorry

end OMA.S_mo_180494

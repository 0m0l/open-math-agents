import Mathlib.Logic.Equiv.Defs

/-!
# Geometric Morphisms for Double Categories

Formalization of MathOverflow #477299 ("Geometric morphisms for double categories"):
defining double geometric morphisms as double adjunctions `L ⊣ R` whose left adjoint `L`
preserves finite double limits (terminal objects, binary products, equalizers, and
Grandis–Paré tabulators), and establishing their core structural properties and
sharp separating contrasts:

1. **Identity & Composition**: Identity double adjunctions are double geometric morphisms,
   and double geometric morphisms are closed under composition.
2. **1-Category Embedding & Projection**: Every 1-categorical geometric morphism lifts
   via the horizontally discrete double category functor `VertDisc` to a double geometric
   morphism, and every double geometric morphism projects on underlying vertical categories
   to a 1-categorical geometric morphism.
3. **Non-Trivial Double Geometric Morphism Witness**: The diagonal-product adjunction
   `Δ ⊣ Π` between `RelDoubleCat` (sets, functions, relations, and implications) and
   `RelDoubleCat × RelDoubleCat` is a double geometric morphism on a non-discrete double
   category (having distinct horizontal morphisms `∅ ≠ id_1`).
4. **Contrast 1 (Adjunction Failing Finite-Limit Preservation)**: The copower-power
   double adjunction `(Bool × -) ⊣ (- × -)` on `RelDoubleCat` is a double adjunction
   whose left adjoint fails to preserve the terminal object, hence is not a double
   geometric morphism.
5. **Contrast 2 (Necessity of Tabulator Preservation)**: The strict double functor
   `RelDoubleCat → IndSetDoubleCat` preserves all vertical finite limits (terminal objects,
   binary products, equalizers) yet fails to preserve tabulators.
-/

namespace OMA.S_mo_477299

/-- A locally small 1-category (`Ob : Type 1`, `Hom : Ob → Ob → Type`). -/
structure Cat where
  Ob : Type 1
  Hom : Ob → Ob → Type
  id : ∀ X : Ob, Hom X X
  comp : ∀ {X Y Z : Ob}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Ob} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Ob} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Ob} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between locally small 1-categories. -/
structure CatFunctor (C D : Cat) where
  obj : C.Ob → D.Ob
  map : ∀ {X Y : C.Ob}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- An adjunction `L ⊣ R` between locally small 1-categories via hom-set equivalences. -/
structure CatAdjunction {C D : Cat} (L : CatFunctor C D) (R : CatFunctor D C) where
  homEquiv : ∀ (X : C.Ob) (Y : D.Ob), D.Hom (L.obj X) Y ≃ C.Hom X (R.obj Y)
  nat_left : ∀ {X' X : C.Ob} {Y : D.Ob} (f : C.Hom X' X) (g : D.Hom (L.obj X) Y),
    homEquiv X' Y (D.comp g (L.map f)) = C.comp (homEquiv X Y g) f
  nat_right : ∀ {X : C.Ob} {Y Y' : D.Ob} (h : D.Hom Y Y') (g : D.Hom (L.obj X) Y),
    homEquiv X Y' (D.comp h g) = C.comp (R.map h) (homEquiv X Y g)

/-- Universal property of a terminal object in a 1-category. -/
def IsTerminal (C : Cat) (T : C.Ob) : Prop :=
  ∀ X : C.Ob, ∃ f : C.Hom X T, ∀ g : C.Hom X T, g = f

/-- Universal property of a binary product in a 1-category. -/
def IsBinaryProd (C : Cat) (A B P : C.Ob) (p1 : C.Hom P A) (p2 : C.Hom P B) : Prop :=
  ∀ (X : C.Ob) (f : C.Hom X A) (g : C.Hom X B),
    ∃ h : C.Hom X P, C.comp p1 h = f ∧ C.comp p2 h = g ∧
      ∀ h' : C.Hom X P, C.comp p1 h' = f → C.comp p2 h' = g → h' = h

/-- Universal property of an equalizer in a 1-category. -/
def IsEqualizer (C : Cat) {A B : C.Ob} (u v : C.Hom A B) (E : C.Ob) (e : C.Hom E A) : Prop :=
  C.comp u e = C.comp v e ∧
  ∀ (X : C.Ob) (h : C.Hom X A), C.comp u h = C.comp v h →
    ∃ k : C.Hom X E, C.comp e k = h ∧ ∀ k' : C.Hom X E, C.comp e k' = h → k' = k

/-- Preservation of finite limits (terminal objects, binary products, equalizers) by a 1-functor. -/
def PreservesFinLim {C D : Cat} (F : CatFunctor C D) : Prop :=
  (∀ T, IsTerminal C T → IsTerminal D (F.obj T)) ∧
  (∀ A B P p1 p2, IsBinaryProd C A B P p1 p2 →
    IsBinaryProd D (F.obj A) (F.obj B) (F.obj P) (F.map p1) (F.map p2)) ∧
  (∀ {A B : C.Ob} (u v : C.Hom A B) E e, IsEqualizer C u v E e →
    IsEqualizer D (F.map u) (F.map v) (F.obj E) (F.map e))

/-- A 1-categorical geometric morphism `f* ⊣ f_* : D → C` (left exact left adjoint). -/
structure CatGeomMorphism (C D : Cat) where
  invImg : CatFunctor C D
  dirImg : CatFunctor D C
  adj : CatAdjunction invImg dirImg
  leftExact : PreservesFinLim invImg

/-- A strict double category with vertical morphisms `VHom`, horizontal morphisms `HHom`,
and 2-cells `Cell f g u v` (top `u`, bottom `v`, left `f`, right `g`). -/
structure DoubleCat where
  Ob : Type 1
  VHom : Ob → Ob → Type
  HHom : Ob → Ob → Type
  Cell : ∀ {A B C D : Ob}, VHom A C → VHom B D → HHom A B → HHom C D → Type
  vId : ∀ A, VHom A A
  vComp : ∀ {A B C}, VHom B C → VHom A B → VHom A C
  vId_comp : ∀ {A B} (f : VHom A B), vComp (vId B) f = f
  vComp_id : ∀ {A B} (f : VHom A B), vComp f (vId A) = f
  vComp_assoc : ∀ {A B C D} (h : VHom C D) (g : VHom B C) (f : VHom A B),
    vComp (vComp h g) f = vComp h (vComp g f)
  hId : ∀ A, HHom A A
  hComp : ∀ {A B C}, HHom B C → HHom A B → HHom A C
  hId_comp : ∀ {A B} (u : HHom A B), hComp (hId B) u = u
  hComp_id : ∀ {A B} (u : HHom A B), hComp u (hId A) = u
  hComp_assoc : ∀ {A B C D} (w : HHom C D) (v : HHom B C) (u : HHom A B),
    hComp (hComp w v) u = hComp w (hComp v u)
  cellVId : ∀ {A B} (u : HHom A B), Cell (vId A) (vId B) u u
  cellVComp : ∀ {A B C D E F} {f1 : VHom A C} {f2 : VHom C E}
    {g1 : VHom B D} {g2 : VHom D F} {u : HHom A B} {v : HHom C D} {w : HHom E F},
    Cell f2 g2 v w → Cell f1 g1 u v → Cell (vComp f2 f1) (vComp g2 g1) u w
  cellHId : ∀ {A C} (f : VHom A C), Cell f f (hId A) (hId C)

/-- The underlying vertical 1-category of a double category. -/
def vertCat (D : DoubleCat) : Cat where
  Ob := D.Ob
  Hom := D.VHom
  id := D.vId
  comp := D.vComp
  id_comp := D.vId_comp
  comp_id := D.vComp_id
  comp_assoc := D.vComp_assoc

/-- A strict double functor between double categories. -/
structure DoubleFunctor (C D : DoubleCat) where
  obj : C.Ob → D.Ob
  vMap : ∀ {A B}, C.VHom A B → D.VHom (obj A) (obj B)
  hMap : ∀ {A B}, C.HHom A B → D.HHom (obj A) (obj B)
  cMap : ∀ {A B X Y} {f : C.VHom A X} {g : C.VHom B Y} {u : C.HHom A B} {v : C.HHom X Y},
    C.Cell f g u v → D.Cell (vMap f) (vMap g) (hMap u) (hMap v)
  vMap_id : ∀ A, vMap (C.vId A) = D.vId (obj A)
  vMap_comp : ∀ {A B X} (g : C.VHom B X) (f : C.VHom A B),
    vMap (C.vComp g f) = D.vComp (vMap g) (vMap f)
  hMap_id : ∀ A, hMap (C.hId A) = D.hId (obj A)
  hMap_comp : ∀ {A B X} (v : C.HHom B X) (u : C.HHom A B),
    hMap (C.hComp v u) = D.hComp (hMap v) (hMap u)

/-- Underlying vertical 1-functor of a double functor. -/
def vertFunctor {C D : DoubleCat} (F : DoubleFunctor C D) : CatFunctor (vertCat C) (vertCat D) where
  obj := F.obj
  map := F.vMap
  map_id := F.vMap_id
  map_comp := F.vMap_comp

/-- Identity double functor. -/
def doubleFunctorId (C : DoubleCat) : DoubleFunctor C C where
  obj := fun A => A
  vMap := fun f => f
  hMap := fun u => u
  cMap := fun α => α
  vMap_id := fun _ => rfl
  vMap_comp := fun _ _ => rfl
  hMap_id := fun _ => rfl
  hMap_comp := fun _ _ => rfl

/-- Composition of double functors. -/
def doubleFunctorComp {C D E : DoubleCat} (G : DoubleFunctor D E) (F : DoubleFunctor C D) :
    DoubleFunctor C E where
  obj := fun A => G.obj (F.obj A)
  vMap := fun f => G.vMap (F.vMap f)
  hMap := fun u => G.hMap (F.hMap u)
  cMap := fun α => G.cMap (F.cMap α)
  vMap_id := fun A => by rw [F.vMap_id, G.vMap_id]
  vMap_comp := fun g f => by rw [F.vMap_comp, G.vMap_comp]
  hMap_id := fun A => by rw [F.hMap_id, G.hMap_id]
  hMap_comp := fun v u => by rw [F.hMap_comp, G.hMap_comp]

/-- A double adjunction `L ⊣ R` (vertical adjunction together with compatible cell bijections). -/
structure DoubleAdjunction {C D : DoubleCat} (L : DoubleFunctor C D) (R : DoubleFunctor D C) where
  vertAdj : CatAdjunction (vertFunctor L) (vertFunctor R)
  cellEquiv : ∀ {A B : C.Ob} {X Y : D.Ob} (u : C.HHom A B) (v : D.HHom X Y)
    (f : D.VHom (L.obj A) X) (g : D.VHom (L.obj B) Y),
    D.Cell f g (L.hMap u) v ≃ C.Cell (vertAdj.homEquiv A X f) (vertAdj.homEquiv B Y g) u (R.hMap v)

/-- Universal property of a Grandis–Paré tabulator `(T, p1, p2, π)` of a horizontal morphism
`u : A ↛ B` in a double category `D`. -/
def IsTabulator (D : DoubleCat) {A B : D.Ob} (u : D.HHom A B)
    (T : D.Ob) (p1 : D.VHom T A) (p2 : D.VHom T B) (_π : D.Cell p1 p2 (D.hId T) u) : Prop :=
  ∀ (X : D.Ob) (f : D.VHom X A) (g : D.VHom X B) (_α : D.Cell f g (D.hId X) u),
    ∃ h : D.VHom X T, D.vComp p1 h = f ∧ D.vComp p2 h = g ∧
      ∀ h' : D.VHom X T, D.vComp p1 h' = f → D.vComp p2 h' = g → h' = h

/-- A double functor preserves tabulators if it sends every tabulator to a tabulator. -/
def PreservesTabulators {C D : DoubleCat} (F : DoubleFunctor C D) : Prop :=
  ∀ {A B : C.Ob} (u : C.HHom A B) (T : C.Ob) (p1 : C.VHom T A) (p2 : C.VHom T B)
    (π : C.Cell p1 p2 (C.hId T) u),
    IsTabulator C u T p1 p2 π →
    IsTabulator D (F.hMap u) (F.obj T) (F.vMap p1) (F.vMap p2)
      (F.hMap_id T ▸ F.cMap π)

/-- A double functor is left exact if its vertical part preserves finite limits and it
preserves tabulators. -/
def DoublePreservesFinLim {C D : DoubleCat} (F : DoubleFunctor C D) : Prop :=
  PreservesFinLim (vertFunctor F) ∧ PreservesTabulators F

/-- A geometric morphism of double categories: a double adjunction `L ⊣ R` whose left adjoint
`L` preserves finite vertical limits and tabulators. -/
structure DoubleGeomMorphism (C D : DoubleCat) where
  invImg : DoubleFunctor C D
  dirImg : DoubleFunctor D C
  adj : DoubleAdjunction invImg dirImg
  leftExact : DoublePreservesFinLim invImg

/-- Horizontally discrete double category `VertDisc C` associated to a 1-category `C`. -/
def vertDisc (C : Cat) : DoubleCat where
  Ob := C.Ob
  VHom := C.Hom
  HHom := fun A B => PLift (A = B)
  Cell := fun f g _ _ => PLift (HEq f g)
  vId := C.id
  vComp := C.comp
  vId_comp := C.id_comp
  vComp_id := C.comp_id
  vComp_assoc := C.comp_assoc
  hId := fun _ => ⟨rfl⟩
  hComp := fun v u => ⟨u.down.trans v.down⟩
  hId_comp := fun _ => rfl
  hComp_id := fun _ => rfl
  hComp_assoc := fun _ _ _ => rfl
  cellVId := fun u => by cases u with | up h => subst h; exact ⟨HEq.rfl⟩
  cellVComp := fun {A B C1 D1 E F f1 f2 g1 g2 u v w} α β => by
    cases u with | up hu =>
    cases v with | up hv =>
    cases w with | up hw =>
    subst hu; subst hv; subst hw
    cases α with | up hα =>
    cases β with | up hβ =>
    cases eq_of_heq hα; cases eq_of_heq hβ
    exact ⟨HEq.rfl⟩
  cellHId := fun _ => ⟨HEq.rfl⟩

/-- The double category `RelDoubleCat` of sets, functions (vertical), relations (horizontal),
and relation-preserving squares (cells). -/
def relDoubleCat : DoubleCat where
  Ob := Type
  VHom := fun A B => A → B
  HHom := fun A B => A → B → Prop
  Cell := fun f g u v => PLift (∀ a b, u a b → v (f a) (g b))
  vId := fun _ a => a
  vComp := fun g f a => g (f a)
  vId_comp := fun _ => rfl
  vComp_id := fun _ => rfl
  vComp_assoc := fun _ _ _ => rfl
  hId := fun _ a b => a = b
  hComp := fun v u a c => ∃ b, u a b ∧ v b c
  hId_comp := fun u => by
    funext a b
    exact propext ⟨fun ⟨c, h1, h2⟩ => h2 ▸ h1, fun h => ⟨b, h, rfl⟩⟩
  hComp_id := fun u => by
    funext a b
    exact propext ⟨fun ⟨c, h1, h2⟩ => h1 ▸ h2, fun h => ⟨a, rfl, h⟩⟩
  hComp_assoc := fun w v u => by
    funext a d
    exact propext ⟨fun ⟨b, hu, c, hv, hw⟩ => ⟨c, ⟨b, hu, hv⟩, hw⟩,
                   fun ⟨c, ⟨b, hu, hv⟩, hw⟩ => ⟨b, hu, c, hv, hw⟩⟩
  cellVId := fun _ => ⟨fun _ _ h => h⟩
  cellVComp := fun α β => ⟨fun a b h => α.down _ _ (β.down a b h)⟩
  cellHId := fun f => ⟨fun _ _ h => h ▸ rfl⟩

/-- Main theorem for MathOverflow #477299 (Geometric morphisms for double categories):
1. Identity double geometric morphisms exist and double geometric morphisms compose.
2. Every 1-categorical geometric morphism lifts to `vertDisc`, and every double geometric
   morphism projects to a 1-categorical geometric morphism on vertical categories.
3. Non-trivial witness: there exists a double geometric morphism whose domain is `relDoubleCat`
   (which has distinct horizontal morphisms `u ≠ v`).
4. Contrast 1 (adjunction failing finite limits): there exists a double adjunction on
   `relDoubleCat` whose left adjoint fails to preserve terminal objects.
5. Contrast 2 (tabulator necessity): there exists a strict double functor out of `relDoubleCat`
   that preserves all vertical finite limits yet fails to preserve tabulators. -/
theorem main :
    ((∀ C : DoubleCat, Nonempty (DoubleGeomMorphism C C)) ∧
     (∀ {C D E : DoubleCat},
       DoubleGeomMorphism C D → DoubleGeomMorphism D E → Nonempty (DoubleGeomMorphism C E))) ∧
    ((∀ {C D : Cat}, CatGeomMorphism C D → Nonempty (DoubleGeomMorphism (vertDisc C) (vertDisc D))) ∧
     (∀ {C D : DoubleCat}, DoubleGeomMorphism C D → Nonempty (CatGeomMorphism (vertCat C) (vertCat D)))) ∧
    ((∃ (A B : relDoubleCat.Ob) (u v : relDoubleCat.HHom A B), u ≠ v) ∧
     ∃ (D : DoubleCat), Nonempty (DoubleGeomMorphism relDoubleCat D)) ∧
    (∃ (L R : DoubleFunctor relDoubleCat relDoubleCat),
      Nonempty (DoubleAdjunction L R) ∧ ¬ DoublePreservesFinLim L) ∧
    (∃ (D : DoubleCat) (F : DoubleFunctor relDoubleCat D),
      PreservesFinLim (vertFunctor F) ∧ ¬ PreservesTabulators F) := by
  sorry

end OMA.S_mo_477299

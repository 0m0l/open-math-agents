import Mathlib.Logic.Basic

namespace OMA.S_mo_178429

/-- A small category (modeling index diagram categories and ambient categories). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {X Y Z W : Obj}
    (h : Hom Z W) (g : Hom Y Z) (f : Hom X Y),
    comp (comp h g) f = comp h (comp g f)

/-- A two-sided isomorphism in a category `K`. -/
def IsIso (K : SmallCat) {X Y : K.Obj} (f : K.Hom X Y) : Prop :=
  ∃ g : K.Hom Y X, K.comp g f = K.id X ∧ K.comp f g = K.id Y

/-- A covariant functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ (X : C.Obj), map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Product category `C × D`. -/
abbrev prodCat (C D : SmallCat) : SmallCat where
  Obj := C.Obj × D.Obj
  Hom := fun p q => C.Hom p.1 q.1 × D.Hom p.2 q.2
  id := fun p => (C.id p.1, D.id p.2)
  comp := fun g f => (C.comp g.1 f.1, D.comp g.2 f.2)
  id_comp := fun f => Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_id := fun f => Prod.ext (C.comp_id f.1) (D.comp_id f.2)
  comp_assoc := fun h g f => Prod.ext (C.comp_assoc h.1 g.1 f.1) (D.comp_assoc h.2 g.2 f.2)

/-- Opposite category `Cᵒᵖ`. -/
abbrev opCat (C : SmallCat) : SmallCat where
  Obj := C.Obj
  Hom := fun X Y => C.Hom Y X
  id := fun X => C.id X
  comp := fun g f => C.comp f g
  id_comp := fun f => C.comp_id f
  comp_id := fun f => C.id_comp f
  comp_assoc := fun h g f => (C.comp_assoc f g h).symm

/-- Fixing the second variable `e : E.Obj` of a bifunctor `F : D × E → K`. -/
abbrev sliceLeft {D E K : SmallCat} (F : CatFunctor (prodCat D E) K) (e : E.Obj) :
    CatFunctor D K where
  obj := fun d => F.obj (d, e)
  map := fun u => F.map (u, E.id e)
  map_id := fun d => F.map_id (d, e)
  map_comp := fun {d1 d2 d3} g f => by
    have h := F.map_comp (X := (d1, e)) (Y := (d2, e)) (Z := (d3, e))
      (g, E.id e) (f, E.id e)
    dsimp [prodCat] at h
    rw [E.id_comp (E.id e)] at h
    exact h

/-- Fixing the first variable `d : D.Obj` of a bifunctor `F : D × E → K`. -/
abbrev sliceRight {D E K : SmallCat} (F : CatFunctor (prodCat D E) K) (d : D.Obj) :
    CatFunctor E K where
  obj := fun e => F.obj (d, e)
  map := fun v => F.map (D.id d, v)
  map_id := fun e => F.map_id (d, e)
  map_comp := fun {e1 e2 e3} g f => by
    have h := F.map_comp (X := (d, e1)) (Y := (d, e2)) (Z := (d, e3))
      (D.id d, g) (D.id d, f)
    dsimp [prodCat] at h
    rw [D.id_comp (D.id d)] at h
    exact h

/-- A limit cone for a diagram `G : J → K`. -/
structure LimitCone {J K : SmallCat} (G : CatFunctor J K) where
  apex : K.Obj
  proj : (j : J.Obj) → K.Hom apex (G.obj j)
  comm : ∀ {j1 j2 : J.Obj} (u : J.Hom j1 j2),
    K.comp (G.map u) (proj j1) = proj j2
  lift : ∀ (W : K.Obj) (legs : (j : J.Obj) → K.Hom W (G.obj j)),
    (∀ {j1 j2 : J.Obj} (u : J.Hom j1 j2), K.comp (G.map u) (legs j1) = legs j2) →
    K.Hom W apex
  lift_proj : ∀ (W : K.Obj) (legs : (j : J.Obj) → K.Hom W (G.obj j))
    (hcomm : ∀ {j1 j2 : J.Obj} (u : J.Hom j1 j2), K.comp (G.map u) (legs j1) = legs j2)
    (j : J.Obj), K.comp (proj j) (lift W legs hcomm) = legs j
  lift_uniq : ∀ (W : K.Obj) (legs : (j : J.Obj) → K.Hom W (G.obj j))
    (hcomm : ∀ {j1 j2 : J.Obj} (u : J.Hom j1 j2), K.comp (G.map u) (legs j1) = legs j2)
    (m : K.Hom W apex),
    (∀ j : J.Obj, K.comp (proj j) m = legs j) → m = lift W legs hcomm

/-- A colimit cocone for a diagram `G : J → K`. -/
structure ColimitCocone {J K : SmallCat} (G : CatFunctor J K) where
  apex : K.Obj
  inj : (j : J.Obj) → K.Hom (G.obj j) apex
  comm : ∀ {j1 j2 : J.Obj} (u : J.Hom j1 j2),
    K.comp (inj j2) (G.map u) = inj j1
  desc : ∀ (W : K.Obj) (legs : (j : J.Obj) → K.Hom (G.obj j) W),
    (∀ {j1 j2 : J.Obj} (u : J.Hom j1 j2), K.comp (legs j2) (G.map u) = legs j1) →
    K.Hom apex W
  desc_inj : ∀ (W : K.Obj) (legs : (j : J.Obj) → K.Hom (G.obj j) W)
    (hcomm : ∀ {j1 j2 : J.Obj} (u : J.Hom j1 j2), K.comp (legs j2) (G.map u) = legs j1)
    (j : J.Obj), K.comp (desc W legs hcomm) (inj j) = legs j
  desc_uniq : ∀ (W : K.Obj) (legs : (j : J.Obj) → K.Hom (G.obj j) W)
    (hcomm : ∀ {j1 j2 : J.Obj} (u : J.Hom j1 j2), K.comp (legs j2) (G.map u) = legs j1)
    (m : K.Hom apex W),
    (∀ j : J.Obj, K.comp m (inj j) = legs j) → m = desc W legs hcomm

/-- The functor `e ↦ lim_D F(-, e)` assembled from a family of `D`-limit cones. -/
def limFunctor {D E K : SmallCat} (F : CatFunctor (prodCat D E) K)
    (L : (e : E.Obj) → LimitCone (sliceLeft F e)) : CatFunctor E K where
  obj := fun e => (L e).apex
  map := fun {e1 e2} v =>
    (L e2).lift (L e1).apex
      (fun d => K.comp (F.map (D.id d, v)) ((L e1).proj d))
      (fun {d1 d2} u => by
        rw [← K.comp_assoc]
        have hnat : K.comp (F.map (X := (d1, e2)) (Y := (d2, e2)) (u, E.id e2))
              (F.map (X := (d1, e1)) (Y := (d1, e2)) (D.id d1, v)) =
            K.comp (F.map (X := (d2, e1)) (Y := (d2, e2)) (D.id d2, v))
              (F.map (X := (d1, e1)) (Y := (d2, e1)) (u, E.id e1)) := by
          rw [← F.map_comp (X := (d1, e1)) (Y := (d1, e2)) (Z := (d2, e2)) (u, E.id e2) (D.id d1, v),
              ← F.map_comp (X := (d1, e1)) (Y := (d2, e1)) (Z := (d2, e2)) (D.id d2, v) (u, E.id e1)]
          dsimp [prodCat]
          rw [D.comp_id, D.id_comp, E.id_comp, E.comp_id]
        dsimp [sliceLeft]
        rw [hnat, K.comp_assoc, (L e1).comm u])
  map_id := fun e => by
    symm
    apply (L e).lift_uniq
    intro d
    rw [F.map_id (d, e), K.id_comp, K.comp_id]
  map_comp := fun {e1 e2 e3} v2 v1 => by
    symm
    apply (L e3).lift_uniq
    intro d
    rw [← K.comp_assoc, (L e3).lift_proj, K.comp_assoc, (L e2).lift_proj,
        ← K.comp_assoc, ← F.map_comp (X := (d, e1)) (Y := (d, e2)) (Z := (d, e3)) (D.id d, v2) (D.id d, v1)]
    dsimp [prodCat]
    rw [D.id_comp]

/-- The functor `d ↦ colim_E F(d, -)` assembled from a family of `E`-colimit cocones. -/
def colimFunctor {D E K : SmallCat} (F : CatFunctor (prodCat D E) K)
    (C : (d : D.Obj) → ColimitCocone (sliceRight F d)) : CatFunctor D K where
  obj := fun d => (C d).apex
  map := fun {d1 d2} u =>
    (C d1).desc (C d2).apex
      (fun e => K.comp ((C d2).inj e) (F.map (u, E.id e)))
      (fun {e1 e2} v => by
        rw [K.comp_assoc]
        have hnat : K.comp (F.map (X := (d1, e2)) (Y := (d2, e2)) (u, E.id e2))
              (F.map (X := (d1, e1)) (Y := (d1, e2)) (D.id d1, v)) =
            K.comp (F.map (X := (d2, e1)) (Y := (d2, e2)) (D.id d2, v))
              (F.map (X := (d1, e1)) (Y := (d2, e1)) (u, E.id e1)) := by
          rw [← F.map_comp (X := (d1, e1)) (Y := (d1, e2)) (Z := (d2, e2)) (u, E.id e2) (D.id d1, v),
              ← F.map_comp (X := (d1, e1)) (Y := (d2, e1)) (Z := (d2, e2)) (D.id d2, v) (u, E.id e1)]
          dsimp [prodCat]
          rw [D.comp_id, D.id_comp, E.id_comp, E.comp_id]
        dsimp [sliceRight]
        rw [hnat, ← K.comp_assoc, (C d2).comm v])
  map_id := fun d => by
    symm
    apply (C d).desc_uniq
    intro e
    rw [F.map_id (d, e), K.comp_id, K.id_comp]
  map_comp := fun {d1 d2 d3} u2 u1 => by
    symm
    apply (C d1).desc_uniq
    intro e
    rw [K.comp_assoc, (C d1).desc_inj, ← K.comp_assoc, (C d2).desc_inj,
        K.comp_assoc, ← F.map_comp (X := (d1, e)) (Y := (d2, e)) (Z := (d3, e)) (u2, E.id e) (u1, E.id e)]
    dsimp [prodCat]
    rw [E.id_comp]

/-- The functor `d ↦ lim_E G(d, -)` assembled from a family of `E`-limit cones. -/
def limRightFunctor {D E K : SmallCat} (G : CatFunctor (prodCat D E) K)
    (R : (d : D.Obj) → LimitCone (sliceRight G d)) : CatFunctor D K where
  obj := fun d => (R d).apex
  map := fun {d1 d2} u =>
    (R d2).lift (R d1).apex
      (fun e => K.comp (G.map (u, E.id e)) ((R d1).proj e))
      (fun {e1 e2} v => by
        rw [← K.comp_assoc]
        have hnat : K.comp (G.map (X := (d2, e1)) (Y := (d2, e2)) (D.id d2, v))
              (G.map (X := (d1, e1)) (Y := (d2, e1)) (u, E.id e1)) =
            K.comp (G.map (X := (d1, e2)) (Y := (d2, e2)) (u, E.id e2))
              (G.map (X := (d1, e1)) (Y := (d1, e2)) (D.id d1, v)) := by
          rw [← G.map_comp (X := (d1, e1)) (Y := (d2, e1)) (Z := (d2, e2)) (D.id d2, v) (u, E.id e1),
              ← G.map_comp (X := (d1, e1)) (Y := (d1, e2)) (Z := (d2, e2)) (u, E.id e2) (D.id d1, v)]
          dsimp [prodCat]
          rw [D.id_comp, D.comp_id, E.comp_id, E.id_comp]
        dsimp [sliceRight]
        rw [hnat, K.comp_assoc, (R d1).comm v])
  map_id := fun d => by
    symm
    apply (R d).lift_uniq
    intro e
    rw [G.map_id (d, e), K.id_comp, K.comp_id]
  map_comp := fun {d1 d2 d3} u2 u1 => by
    symm
    apply (R d3).lift_uniq
    intro e
    rw [← K.comp_assoc, (R d3).lift_proj, K.comp_assoc, (R d2).lift_proj,
        ← K.comp_assoc, ← G.map_comp (X := (d1, e)) (Y := (d2, e)) (Z := (d3, e)) (u2, E.id e) (u1, E.id e)]
    dsimp [prodCat]
    rw [E.id_comp]

/-- A natural isomorphism between two functors `F, G : J → K`. -/
structure NatIso {J K : SmallCat} (F G : CatFunctor J K) where
  hom : (j : J.Obj) → K.Hom (F.obj j) (G.obj j)
  inv : (j : J.Obj) → K.Hom (G.obj j) (F.obj j)
  inv_hom : ∀ j : J.Obj, K.comp (inv j) (hom j) = K.id (F.obj j)
  hom_inv : ∀ j : J.Obj, K.comp (hom j) (inv j) = K.id (G.obj j)
  nat : ∀ {j1 j2 : J.Obj} (u : J.Hom j1 j2),
    K.comp (G.map u) (hom j1) = K.comp (hom j2) (F.map u)

/-- A directed poset (nonempty, reflexive, transitive, and upper-directed). -/
structure DirectedPoset where
  Elem : Type
  le : Elem → Elem → Prop
  nonempty : Elem
  le_refl : ∀ e : Elem, le e e
  le_trans : ∀ {e1 e2 e3 : Elem}, le e1 e2 → le e2 e3 → le e1 e3
  directed : ∀ e1 e2 : Elem, ∃ e3 : Elem, le e1 e3 ∧ le e2 e3

/-- A diagram of sets indexed by a directed poset `E`. -/
structure DirDiagram (E : DirectedPoset) where
  obj : E.Elem → Type
  map : ∀ {e1 e2 : E.Elem}, E.le e1 e2 → obj e1 → obj e2
  map_id : ∀ (e : E.Elem) (x : obj e), map (E.le_refl e) x = x
  map_comp : ∀ {e1 e2 e3 : E.Elem} (h1 : E.le e1 e2) (h2 : E.le e2 e3) (x : obj e1),
    map (E.le_trans h1 h2) x = map h2 (map h1 x)

/-- Eventual equality relation defining the directed colimit of `X`. -/
def DirRel {E : DirectedPoset} (X : DirDiagram E)
    (p q : Sigma X.obj) : Prop :=
  ∃ (e : E.Elem) (h1 : E.le p.1 e) (h2 : E.le q.1 e),
    X.map h1 p.2 = X.map h2 q.2

/-- The directed colimit `colim_E X` as a quotient of `Σ e, X e`. -/
def DirColim {E : DirectedPoset} (X : DirDiagram E) : Type :=
  Quot (DirRel X)

/-- The canonical injection `X e → colim_E X`. -/
def dirInj {E : DirectedPoset} (X : DirDiagram E) (e : E.Elem) (x : X.obj e) :
    DirColim X :=
  Quot.mk (DirRel X) ⟨e, x⟩

/-- Pointwise binary product of two directed diagrams. -/
def dirProd {E : DirectedPoset} (X Y : DirDiagram E) : DirDiagram E where
  obj := fun e => X.obj e × Y.obj e
  map := fun h p => (X.map h p.1, Y.map h p.2)
  map_id := fun e p => Prod.ext (X.map_id e p.1) (Y.map_id e p.2)
  map_comp := fun h1 h2 p => Prod.ext (X.map_comp h1 h2 p.1) (Y.map_comp h1 h2 p.2)

/-- The constant terminal diagram `e ↦ Unit`. -/
def dirUnit (E : DirectedPoset) : DirDiagram E where
  obj := fun _ => Unit
  map := fun _ _ => ()
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Natural transformation between two directed diagrams. -/
structure DirNatTrans {E : DirectedPoset} (X Y : DirDiagram E) where
  app : (e : E.Elem) → X.obj e → Y.obj e
  nat : ∀ {e1 e2 : E.Elem} (h : E.le e1 e2) (x : X.obj e1),
    app e2 (X.map h x) = Y.map h (app e1 x)

/-- Pointwise equalizer diagram of two natural transformations `f, g : X ⇉ Y`. -/
def dirEqDiag {E : DirectedPoset} {X Y : DirDiagram E}
    (f g : DirNatTrans X Y) : DirDiagram E where
  obj := fun e => { x : X.obj e // f.app e x = g.app e x }
  map := fun h s => ⟨X.map h s.1, by rw [f.nat h s.1, g.nat h s.1, s.2]⟩
  map_id := fun e s => Subtype.ext (X.map_id e s.1)
  map_comp := fun h1 h2 s => Subtype.ext (X.map_comp h1 h2 s.1)

/-- Induced map on directed colimits from a natural transformation. -/
def dirColimMap {E : DirectedPoset} {X Y : DirDiagram E}
    (f : DirNatTrans X Y) : DirColim X → DirColim Y :=
  Quot.lift (fun p => dirInj Y p.1 (f.app p.1 p.2)) (by
    intro p q ⟨e, h1, h2, heq⟩
    apply Quot.sound
    refine ⟨e, h1, h2, ?_⟩
    rw [← f.nat h1 p.2, ← f.nat h2 q.2, heq])

/-- Bijectivity of a function between types. -/
def IsTypeBijective {A B : Type} (f : A → B) : Prop :=
  (∀ x y : A, f x = f y → x = y) ∧ (∀ b : B, ∃ a : A, f a = b)

/-- Objects of the span (pushout) index category `•₁ ← •₀ → •₂`. -/
inductive SpanObj where
  | mid : SpanObj
  | left : SpanObj
  | right : SpanObj

/-- Morphisms of the span (pushout) index category `•₁ ← •₀ → •₂`. -/
inductive SpanHom : SpanObj → SpanObj → Type where
  | id (x : SpanObj) : SpanHom x x
  | toLeft : SpanHom SpanObj.mid SpanObj.left
  | toRight : SpanHom SpanObj.mid SpanObj.right

/-- The span (pushout) index category `•₁ ← •₀ → •₂`. -/
def spanCat : SmallCat where
  Obj := SpanObj
  Hom := SpanHom
  id := SpanHom.id
  comp := fun {X Y Z} g f =>
    match X, Y, Z, g, f with
    | _, _, _, SpanHom.id _, f => f
    | _, _, _, g, SpanHom.id _ => g
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl

/-- The discrete two-object index category (binary product / coproduct). -/
def discBoolCat : SmallCat where
  Obj := Bool
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun g f => ⟨f.down.trans g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Main theorem for `mo-178429` (When do limits and colimits of categories
commute?):

1. **Canonical assembly morphism & Limit–Limit Fubini**:
   - For any bifunctor `F : D × E → K` with `D`-limits and `E`-colimits, there
     exists a unique canonical assembly morphism
     `α : colim_E lim_D F → lim_D colim_E F` compatible with all injections
     and projections.
   - For any bifunctor `G : D × E → K` with inner and outer limits, the
     canonical Fubini swap morphism `lim_D lim_E G → lim_E lim_D G` is a
     two-sided isomorphism.
2. **Right-adjointable (`Pr^L` / Lurie HTT 5.5.3.18) commutation criterion**:
   If a bifunctor `F : D × E → K` admits a right-adjointable companion
   `F^R : D × Eᵒᵖ → K` whose `Eᵒᵖ`-limits compute the `E`-colimits of `F`
   naturally in `D` (and similarly after taking `D`-limits), then
   `colim_E lim_D F` and `lim_D colim_E F` are isomorphic in `K`.
   In particular, this applies directly to the pushout span category
   `E = spanCat` (`•₁ ← •₀ → •₂`).
3. **Filtered colimits commute with finite limits in `Type` (Lurie HTT 5.3.3.3)**:
   For every directed poset `E`, the canonical assembly maps from `DirColim`
   to the terminal object `Unit`, to binary products
   `DirColim (dirProd X Y) → DirColim X × DirColim Y`, and to equalizers
   `DirColim (dirEqDiag f g) → { x : DirColim X // dirColimMap f x = dirColimMap g x }`
   are all bijections.
4. **Sharpness (failure of commutation for span pushouts vs. binary products)**:
   There exists a small category `K`, a bifunctor
   `F : discBoolCat × spanCat → K` (with the middle bullet constant over
   `discBoolCat`), and all inner/outer `discBoolCat`-limits and `spanCat`-colimits,
   such that the unique canonical assembly morphism
   `α : colim_spanCat lim_discBoolCat F → lim_discBoolCat colim_spanCat F`
   is NOT an isomorphism. -/
theorem main :
    (∀ (D E K : SmallCat) (F : CatFunctor (prodCat D E) K)
      (L : (e : E.Obj) → LimitCone (sliceLeft F e))
      (CL : ColimitCocone (limFunctor F L))
      (C : (d : D.Obj) → ColimitCocone (sliceRight F d))
      (LC : LimitCone (colimFunctor F C)),
      ∃ α : K.Hom CL.apex LC.apex,
        (∀ (d : D.Obj) (e : E.Obj),
          K.comp (LC.proj d) (K.comp α (CL.inj e)) =
          K.comp ((C d).inj e) ((L e).proj d)) ∧
        (∀ β : K.Hom CL.apex LC.apex,
          (∀ (d : D.Obj) (e : E.Obj),
            K.comp (LC.proj d) (K.comp β (CL.inj e)) =
            K.comp ((C d).inj e) ((L e).proj d)) → β = α)) ∧
    (∀ (D E K : SmallCat) (G : CatFunctor (prodCat D E) K)
      (L : (e : E.Obj) → LimitCone (sliceLeft G e))
      (LL : LimitCone (limFunctor G L))
      (R : (d : D.Obj) → LimitCone (sliceRight G d))
      (RR : LimitCone (limRightFunctor G R)),
      ∃ φ : K.Hom RR.apex LL.apex,
        IsIso K φ ∧
        ∀ (d : D.Obj) (e : E.Obj),
          K.comp ((L e).proj d) (K.comp (LL.proj e) φ) =
          K.comp ((R d).proj e) (RR.proj d)) ∧
    (∀ (D E K : SmallCat) (F : CatFunctor (prodCat D E) K)
      (FR : CatFunctor (prodCat D (opCat E)) K)
      (L : (e : E.Obj) → LimitCone (sliceLeft F e))
      (CL : ColimitCocone (limFunctor F L))
      (C : (d : D.Obj) → ColimitCocone (sliceRight F d))
      (LC : LimitCone (colimFunctor F C))
      (LR : (e : E.Obj) → LimitCone (sliceLeft FR e))
      (LLR : LimitCone (limFunctor FR LR))
      (RR : (d : D.Obj) → LimitCone (sliceRight FR d))
      (RRR : LimitCone (limRightFunctor FR RR)),
      NatIso (colimFunctor F C) (limRightFunctor FR RR) →
      (∃ ψ : K.Hom CL.apex LLR.apex, IsIso K ψ) →
      ∃ θ : K.Hom CL.apex LC.apex, IsIso K θ) ∧
    (∀ (E : DirectedPoset),
      IsTypeBijective (fun _ : DirColim (dirUnit E) => ()) ∧
      (∀ (X Y : DirDiagram E),
        IsTypeBijective (Quot.lift
          (fun p : Sigma (dirProd X Y).obj => (dirInj X p.1 p.2.1, dirInj Y p.1 p.2.2))
          (fun p q (hrel : DirRel (dirProd X Y) p q) =>
            let ⟨e, h1, h2, heq⟩ := hrel
            Prod.ext
              (Quot.sound (r := DirRel X) ⟨e, h1, h2, congrArg Prod.fst heq⟩)
              (Quot.sound (r := DirRel Y) ⟨e, h1, h2, congrArg Prod.snd heq⟩)))) ∧
      (∀ (X Y : DirDiagram E) (f g : DirNatTrans X Y),
        IsTypeBijective (Quot.lift
          (fun p : Sigma (dirEqDiag f g).obj =>
            (⟨dirInj X p.1 p.2.1,
              by change dirInj Y p.1 (f.app p.1 p.2.1) = dirInj Y p.1 (g.app p.1 p.2.1)
                 rw [p.2.2]⟩ :
              { x : DirColim X // dirColimMap f x = dirColimMap g x }))
          (fun p q (hrel : DirRel (dirEqDiag f g) p q) =>
            let ⟨e, h1, h2, heq⟩ := hrel
            Subtype.ext (Quot.sound (r := DirRel X) ⟨e, h1, h2, congrArg Subtype.val heq⟩))))) ∧
    (∃ (K : SmallCat) (F : CatFunctor (prodCat discBoolCat spanCat) K)
      (L : (e : SpanObj) → LimitCone (sliceLeft F e))
      (CL : ColimitCocone (limFunctor F L))
      (C : (d : Bool) → ColimitCocone (sliceRight F d))
      (LC : LimitCone (colimFunctor F C)),
      (∀ (d1 d2 : Bool), F.obj (d1, SpanObj.mid) = F.obj (d2, SpanObj.mid)) ∧
      ∀ α : K.Hom CL.apex LC.apex,
        (∀ (d : Bool) (e : SpanObj),
          K.comp (LC.proj d) (K.comp α (CL.inj e)) =
          K.comp ((C d).inj e) ((L e).proj d)) →
        ¬ IsIso K α) := by
  sorry

end OMA.S_mo_178429

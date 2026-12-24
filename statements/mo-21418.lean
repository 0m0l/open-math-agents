import Mathlib.Logic.Equiv.Defs

/-!
# Non-Cartesian-Closure of Bicategories with Strict Functors (MO 21418)

MathOverflow question 21418 asks whether the category `Bicat_str` of small
bicategories and strict functors admits monoidal closed structures, noting that
Cartesian closure already fails because the Cartesian product fails to preserve
pushouts.

We formalize:
1. Small bicategories (`Bicat`), strict functors (`StrictFunctor`), Cartesian
   products (`prodBicat`), the terminal bicategory (`termBicat`), and the
   walking 1-cell (`walkArrow`).
2. Failure of Cartesian closure in `Bicat_str`: there exists a small bicategory
   `C` for which no exponential `[walkArrow, C]` exists in `Bicat_str`.
3. Failure of pushout preservation: for every cocone `(P, i0, i1)` under the
   span `walkArrow ← termBicat → walkArrow` in `Bicat_str`, the product cocone
   `(P × walkArrow, i0 × id, i1 × id)` fails the pushout universal property.
4. Sharp strictness contrast: restricting to strict 2-categories (`IsStrict2Cat`)
   restores the exponential `[walkArrow, C]` for every strict 2-category `C`,
   together with a non-trivial strict 2-category witness.
-/

namespace OMA.S_mo_21418

/-- An invertible 2-cell in a bicategory. -/
structure Iso2 {Ob : Type} {Hom : Ob → Ob → Type}
    (Cell : ∀ {x y : Ob}, Hom x y → Hom x y → Type)
    (vid : ∀ {x y : Ob} (f : Hom x y), Cell f f)
    (vcomp : ∀ {x y : Ob} {f g h : Hom x y}, Cell g h → Cell f g → Cell f h)
    {x y : Ob} (f g : Hom x y) where
  hom : Cell f g
  inv : Cell g f
  hom_inv : vcomp hom inv = vid g
  inv_hom : vcomp inv hom = vid f

/-- A small Benabou bicategory. -/
structure Bicat where
  Ob : Type
  Hom : Ob → Ob → Type
  Cell : ∀ {x y : Ob}, Hom x y → Hom x y → Type
  vid : ∀ {x y : Ob} (f : Hom x y), Cell f f
  vcomp : ∀ {x y : Ob} {f g h : Hom x y}, Cell g h → Cell f g → Cell f h
  vcomp_assoc : ∀ {x y : Ob} {f g h k : Hom x y}
    (γ : Cell h k) (β : Cell g h) (α : Cell f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  vid_vcomp : ∀ {x y : Ob} {f g : Hom x y} (α : Cell f g), vcomp (vid g) α = α
  vcomp_vid : ∀ {x y : Ob} {f g : Hom x y} (α : Cell f g), vcomp α (vid f) = α
  id1 : (x : Ob) → Hom x x
  hcomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z
  hcomp2 : ∀ {x y z : Ob} {g g' : Hom y z} {f f' : Hom x y},
    Cell g g' → Cell f f' → Cell (hcomp g f) (hcomp g' f')
  hcomp2_vid : ∀ {x y z : Ob} (g : Hom y z) (f : Hom x y),
    hcomp2 (vid g) (vid f) = vid (hcomp g f)
  hcomp2_vcomp : ∀ {x y z : Ob} {g1 g2 g3 : Hom y z} {f1 f2 f3 : Hom x y}
    (β2 : Cell g2 g3) (β1 : Cell g1 g2) (α2 : Cell f2 f3) (α1 : Cell f1 f2),
    hcomp2 (vcomp β2 β1) (vcomp α2 α1) = vcomp (hcomp2 β2 α2) (hcomp2 β1 α1)
  assoc : ∀ {w x y z : Ob} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    Iso2 (@Cell) (@vid) (@vcomp) (hcomp (hcomp h g) f) (hcomp h (hcomp g f))
  assoc_nat : ∀ {w x y z : Ob} {h h' : Hom y z} {g g' : Hom x y} {f f' : Hom w x}
    (γ : Cell h h') (β : Cell g g') (α : Cell f f'),
    vcomp (assoc h' g' f').hom (hcomp2 (hcomp2 γ β) α) =
    vcomp (hcomp2 γ (hcomp2 β α)) (assoc h g f).hom
  lunit : ∀ {x y : Ob} (f : Hom x y), Iso2 (@Cell) (@vid) (@vcomp) (hcomp (id1 y) f) f
  lunit_nat : ∀ {x y : Ob} {f f' : Hom x y} (α : Cell f f'),
    vcomp (lunit f').hom (hcomp2 (vid (id1 y)) α) = vcomp α (lunit f).hom
  runit : ∀ {x y : Ob} (f : Hom x y), Iso2 (@Cell) (@vid) (@vcomp) (hcomp f (id1 x)) f
  runit_nat : ∀ {x y : Ob} {f f' : Hom x y} (α : Cell f f'),
    vcomp (runit f').hom (hcomp2 α (vid (id1 x))) = vcomp α (runit f).hom
  pentagon : ∀ {v w x y z : Ob}
    (k : Hom y z) (h : Hom x y) (g : Hom w x) (f : Hom v w),
    vcomp (assoc k h (hcomp g f)).hom (assoc (hcomp k h) g f).hom =
    vcomp (hcomp2 (vid k) (assoc h g f).hom)
      (vcomp (assoc k (hcomp h g) f).hom (hcomp2 (assoc k h g).hom (vid f)))
  triangle : ∀ {x y z : Ob} (g : Hom y z) (f : Hom x y),
    vcomp (hcomp2 (vid g) (lunit f).hom) (assoc g (id1 y) f).hom =
    hcomp2 (runit g).hom (vid f)

/-- A strict functor between small bicategories (morphism in `Bicat_str`). -/
structure StrictFunctor (A B : Bicat) where
  obj : A.Ob → B.Ob
  map1 : ∀ {x y : A.Ob}, A.Hom x y → B.Hom (obj x) (obj y)
  map2 : ∀ {x y : A.Ob} {f g : A.Hom x y}, A.Cell f g → B.Cell (map1 f) (map1 g)
  map_vid : ∀ {x y : A.Ob} (f : A.Hom x y), map2 (A.vid f) = B.vid (map1 f)
  map_vcomp : ∀ {x y : A.Ob} {f g h : A.Hom x y} (β : A.Cell g h) (α : A.Cell f g),
    map2 (A.vcomp β α) = B.vcomp (map2 β) (map2 α)
  map_id1 : ∀ (x : A.Ob), map1 (A.id1 x) = B.id1 (obj x)
  map_hcomp : ∀ {x y z : A.Ob} (g : A.Hom y z) (f : A.Hom x y),
    map1 (A.hcomp g f) = B.hcomp (map1 g) (map1 f)
  map_hcomp2 : ∀ {x y z : A.Ob} {g g' : A.Hom y z} {f f' : A.Hom x y}
    (β : A.Cell g g') (α : A.Cell f f'),
    HEq (map2 (A.hcomp2 β α)) (B.hcomp2 (map2 β) (map2 α))
  map_assoc : ∀ {w x y z : A.Ob} (h : A.Hom y z) (g : A.Hom x y) (f : A.Hom w x),
    HEq (map2 (A.assoc h g f).hom) (B.assoc (map1 h) (map1 g) (map1 f)).hom
  map_lunit : ∀ {x y : A.Ob} (f : A.Hom x y),
    HEq (map2 (A.lunit f).hom) (B.lunit (map1 f)).hom
  map_runit : ∀ {x y : A.Ob} (f : A.Hom x y),
    HEq (map2 (A.runit f).hom) (B.runit (map1 f)).hom

/-- Identity strict functor. -/
def idStrict (A : Bicat) : StrictFunctor A A where
  obj := fun x => x
  map1 := fun f => f
  map2 := fun α => α
  map_vid := fun _ => rfl
  map_vcomp := fun _ _ => rfl
  map_id1 := fun _ => rfl
  map_hcomp := fun _ _ => rfl
  map_hcomp2 := fun _ _ => HEq.rfl
  map_assoc := fun _ _ _ => HEq.rfl
  map_lunit := fun _ => HEq.rfl
  map_runit := fun _ => HEq.rfl

/-- Composition of strict functors. -/
def compStrict {A B C : Bicat} (G : StrictFunctor B C) (F : StrictFunctor A B) :
    StrictFunctor A C where
  obj := fun x => G.obj (F.obj x)
  map1 := fun f => G.map1 (F.map1 f)
  map2 := fun α => G.map2 (F.map2 α)
  map_vid := fun f => by rw [F.map_vid, G.map_vid]
  map_vcomp := fun β α => by rw [F.map_vcomp, G.map_vcomp]
  map_id1 := fun x => by rw [F.map_id1, G.map_id1]
  map_hcomp := fun g f => by rw [F.map_hcomp, G.map_hcomp]
  map_hcomp2 := fun β α => by
    have hm : ∀ {x y : B.Ob} {f1 f2 g1 g2 : B.Hom x y} {u : B.Cell f1 g1} {v : B.Cell f2 g2},
        f1 = f2 → g1 = g2 → HEq u v → HEq (G.map2 u) (G.map2 v) := by
      intro _ _ _ _ _ _ _ _ hf hg h; subst hf; subst hg; cases h; exact HEq.rfl
    exact HEq.trans (hm (F.map_hcomp _ _) (F.map_hcomp _ _) (F.map_hcomp2 β α))
      (G.map_hcomp2 (F.map2 β) (F.map2 α))
  map_assoc := fun h g f => by
    have hm : ∀ {x y : B.Ob} {f1 f2 g1 g2 : B.Hom x y} {u : B.Cell f1 g1} {v : B.Cell f2 g2},
        f1 = f2 → g1 = g2 → HEq u v → HEq (G.map2 u) (G.map2 v) := by
      intro _ _ _ _ _ _ _ _ hf hg h; subst hf; subst hg; cases h; exact HEq.rfl
    have h1 : F.map1 (A.hcomp (A.hcomp h g) f) = B.hcomp (B.hcomp (F.map1 h) (F.map1 g)) (F.map1 f) := by
      rw [F.map_hcomp, F.map_hcomp]
    have h2 : F.map1 (A.hcomp h (A.hcomp g f)) = B.hcomp (F.map1 h) (B.hcomp (F.map1 g) (F.map1 f)) := by
      rw [F.map_hcomp, F.map_hcomp]
    exact HEq.trans (hm h1 h2 (F.map_assoc h g f))
      (G.map_assoc (F.map1 h) (F.map1 g) (F.map1 f))
  map_lunit := fun f => by
    have hm : ∀ {x y : B.Ob} {f1 f2 g1 g2 : B.Hom x y} {u : B.Cell f1 g1} {v : B.Cell f2 g2},
        f1 = f2 → g1 = g2 → HEq u v → HEq (G.map2 u) (G.map2 v) := by
      intro _ _ _ _ _ _ _ _ hf hg h; subst hf; subst hg; cases h; exact HEq.rfl
    have h1 : F.map1 (A.hcomp (A.id1 _) f) = B.hcomp (B.id1 (F.obj _)) (F.map1 f) := by
      rw [F.map_hcomp, F.map_id1]
    exact HEq.trans (hm h1 rfl (F.map_lunit f)) (G.map_lunit (F.map1 f))
  map_runit := fun f => by
    have hm : ∀ {x y : B.Ob} {f1 f2 g1 g2 : B.Hom x y} {u : B.Cell f1 g1} {v : B.Cell f2 g2},
        f1 = f2 → g1 = g2 → HEq u v → HEq (G.map2 u) (G.map2 v) := by
      intro _ _ _ _ _ _ _ _ hf hg h; subst hf; subst hg; cases h; exact HEq.rfl
    have h1 : F.map1 (A.hcomp f (A.id1 _)) = B.hcomp (F.map1 f) (B.id1 (F.obj _)) := by
      rw [F.map_hcomp, F.map_id1]
    exact HEq.trans (hm h1 rfl (F.map_runit f)) (G.map_runit (F.map1 f))

/-- Cartesian product of two small bicategories. -/
def prodBicat (A B : Bicat) : Bicat where
  Ob := A.Ob × B.Ob
  Hom := fun x y => A.Hom x.1 y.1 × B.Hom x.2 y.2
  Cell := fun f g => A.Cell f.1 g.1 × B.Cell f.2 g.2
  vid := fun f => (A.vid f.1, B.vid f.2)
  vcomp := fun β α => (A.vcomp β.1 α.1, B.vcomp β.2 α.2)
  vcomp_assoc := fun γ β α => Prod.ext (A.vcomp_assoc γ.1 β.1 α.1) (B.vcomp_assoc γ.2 β.2 α.2)
  vid_vcomp := fun α => Prod.ext (A.vid_vcomp α.1) (B.vid_vcomp α.2)
  vcomp_vid := fun α => Prod.ext (A.vcomp_vid α.1) (B.vcomp_vid α.2)
  id1 := fun x => (A.id1 x.1, B.id1 x.2)
  hcomp := fun g f => (A.hcomp g.1 f.1, B.hcomp g.2 f.2)
  hcomp2 := fun β α => (A.hcomp2 β.1 α.1, B.hcomp2 β.2 α.2)
  hcomp2_vid := fun g f => Prod.ext (A.hcomp2_vid g.1 f.1) (B.hcomp2_vid g.2 f.2)
  hcomp2_vcomp := fun β2 β1 α2 α1 =>
    Prod.ext (A.hcomp2_vcomp β2.1 β1.1 α2.1 α1.1) (B.hcomp2_vcomp β2.2 β1.2 α2.2 α1.2)
  assoc := fun h g f =>
    { hom := ((A.assoc h.1 g.1 f.1).hom, (B.assoc h.2 g.2 f.2).hom)
      inv := ((A.assoc h.1 g.1 f.1).inv, (B.assoc h.2 g.2 f.2).inv)
      hom_inv := Prod.ext (A.assoc h.1 g.1 f.1).hom_inv (B.assoc h.2 g.2 f.2).hom_inv
      inv_hom := Prod.ext (A.assoc h.1 g.1 f.1).inv_hom (B.assoc h.2 g.2 f.2).inv_hom }
  assoc_nat := fun γ β α => Prod.ext (A.assoc_nat γ.1 β.1 α.1) (B.assoc_nat γ.2 β.2 α.2)
  lunit := fun f =>
    { hom := ((A.lunit f.1).hom, (B.lunit f.2).hom)
      inv := ((A.lunit f.1).inv, (B.lunit f.2).inv)
      hom_inv := Prod.ext (A.lunit f.1).hom_inv (B.lunit f.2).hom_inv
      inv_hom := Prod.ext (A.lunit f.1).inv_hom (B.lunit f.2).inv_hom }
  lunit_nat := fun α => Prod.ext (A.lunit_nat α.1) (B.lunit_nat α.2)
  runit := fun f =>
    { hom := ((A.runit f.1).hom, (B.runit f.2).hom)
      inv := ((A.runit f.1).inv, (B.runit f.2).inv)
      hom_inv := Prod.ext (A.runit f.1).hom_inv (B.runit f.2).hom_inv
      inv_hom := Prod.ext (A.runit f.1).inv_hom (B.runit f.2).inv_hom }
  runit_nat := fun α => Prod.ext (A.runit_nat α.1) (B.runit_nat α.2)
  pentagon := fun k h g f => Prod.ext (A.pentagon k.1 h.1 g.1 f.1) (B.pentagon k.2 h.2 g.2 f.2)
  triangle := fun g f => Prod.ext (A.triangle g.1 f.1) (B.triangle g.2 f.2)

/-- Product of two strict functors. -/
def prodMapStrict {A A' B B' : Bicat}
    (F : StrictFunctor A A') (G : StrictFunctor B B') :
    StrictFunctor (prodBicat A B) (prodBicat A' B') where
  obj := fun x => (F.obj x.1, G.obj x.2)
  map1 := fun f => (F.map1 f.1, G.map1 f.2)
  map2 := fun α => (F.map2 α.1, G.map2 α.2)
  map_vid := fun f => Prod.ext (F.map_vid f.1) (G.map_vid f.2)
  map_vcomp := fun β α => Prod.ext (F.map_vcomp β.1 α.1) (G.map_vcomp β.2 α.2)
  map_id1 := fun x => Prod.ext (F.map_id1 x.1) (G.map_id1 x.2)
  map_hcomp := fun g f => Prod.ext (F.map_hcomp g.1 f.1) (G.map_hcomp g.2 f.2)
  map_hcomp2 := fun β α => by
    have hp : ∀ {α1 α2 β1 β2 : Type} {a1 : α1} {a2 : α2} {b1 : β1} {b2 : β2},
        α1 = α2 → β1 = β2 → HEq a1 a2 → HEq b1 b2 → HEq (a1, b1) (a2, b2) := by
      intro _ _ _ _ _ _ _ _ hα hβ ha hb; subst hα; subst hβ; cases ha; cases hb; exact HEq.rfl
    exact hp (by dsimp only [prodBicat]; rw [F.map_hcomp, F.map_hcomp]) (by dsimp only [prodBicat]; rw [G.map_hcomp, G.map_hcomp])
      (F.map_hcomp2 β.1 α.1) (G.map_hcomp2 β.2 α.2)
  map_assoc := fun h g f => by
    have hp : ∀ {α1 α2 β1 β2 : Type} {a1 : α1} {a2 : α2} {b1 : β1} {b2 : β2},
        α1 = α2 → β1 = β2 → HEq a1 a2 → HEq b1 b2 → HEq (a1, b1) (a2, b2) := by
      intro _ _ _ _ _ _ _ _ hα hβ ha hb; subst hα; subst hβ; cases ha; cases hb; exact HEq.rfl
    exact hp (by dsimp only [prodBicat]; rw [F.map_hcomp, F.map_hcomp, F.map_hcomp, F.map_hcomp])
      (by dsimp only [prodBicat]; rw [G.map_hcomp, G.map_hcomp, G.map_hcomp, G.map_hcomp])
      (F.map_assoc h.1 g.1 f.1) (G.map_assoc h.2 g.2 f.2)
  map_lunit := fun f => by
    have hp : ∀ {α1 α2 β1 β2 : Type} {a1 : α1} {a2 : α2} {b1 : β1} {b2 : β2},
        α1 = α2 → β1 = β2 → HEq a1 a2 → HEq b1 b2 → HEq (a1, b1) (a2, b2) := by
      intro _ _ _ _ _ _ _ _ hα hβ ha hb; subst hα; subst hβ; cases ha; cases hb; exact HEq.rfl
    exact hp (by dsimp only [prodBicat]; rw [F.map_hcomp, F.map_id1]) (by dsimp only [prodBicat]; rw [G.map_hcomp, G.map_id1])
      (F.map_lunit f.1) (G.map_lunit f.2)
  map_runit := fun f => by
    have hp : ∀ {α1 α2 β1 β2 : Type} {a1 : α1} {a2 : α2} {b1 : β1} {b2 : β2},
        α1 = α2 → β1 = β2 → HEq a1 a2 → HEq b1 b2 → HEq (a1, b1) (a2, b2) := by
      intro _ _ _ _ _ _ _ _ hα hβ ha hb; subst hα; subst hβ; cases ha; cases hb; exact HEq.rfl
    exact hp (by dsimp only [prodBicat]; rw [F.map_hcomp, F.map_id1]) (by dsimp only [prodBicat]; rw [G.map_hcomp, G.map_id1])
      (F.map_runit f.1) (G.map_runit f.2)

/-- The terminal bicategory `1`. -/
def termBicat : Bicat where
  Ob := Unit
  Hom := fun _ _ => Unit
  Cell := fun _ _ => Unit
  vid := fun _ => ()
  vcomp := fun _ _ => ()
  vcomp_assoc := fun _ _ _ => rfl
  vid_vcomp := fun _ => rfl
  vcomp_vid := fun _ => rfl
  id1 := fun _ => ()
  hcomp := fun _ _ => ()
  hcomp2 := fun _ _ => ()
  hcomp2_vid := fun _ _ => rfl
  hcomp2_vcomp := fun _ _ _ _ => rfl
  assoc := fun _ _ _ => ⟨(), (), rfl, rfl⟩
  assoc_nat := fun _ _ _ => rfl
  lunit := fun _ => ⟨(), (), rfl, rfl⟩
  lunit_nat := fun _ => rfl
  runit := fun _ => ⟨(), (), rfl, rfl⟩
  runit_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

/-- 1-cells of the walking 1-cell `I` (0 -> 1). -/
inductive ArrowHom : Bool → Bool → Type
  | id0 : ArrowHom false false
  | id1 : ArrowHom true true
  | arr : ArrowHom false true

/-- Composition of 1-cells in `I`. -/
def arrowHcomp : ∀ {x y z : Bool}, ArrowHom y z → ArrowHom x y → ArrowHom x z
  | _, _, _, .id0, .id0 => .id0
  | _, _, _, .id1, .id1 => .id1
  | _, _, _, .id1, .arr => .arr
  | _, _, _, .arr, .id0 => .arr

/-- Identity 1-cells in `I`. -/
def arrowId1 : (x : Bool) → ArrowHom x x
  | false => .id0
  | true  => .id1

/-- The walking 1-cell `I = {false -> true}` as a strict bicategory. -/
def walkArrow : Bicat where
  Ob := Bool
  Hom := ArrowHom
  Cell := fun _ _ => Unit
  vid := fun _ => ()
  vcomp := fun _ _ => ()
  vcomp_assoc := fun _ _ _ => rfl
  vid_vcomp := fun _ => rfl
  vcomp_vid := fun _ => rfl
  id1 := arrowId1
  hcomp := @arrowHcomp
  hcomp2 := fun _ _ => ()
  hcomp2_vid := fun _ _ => rfl
  hcomp2_vcomp := fun _ _ _ _ => rfl
  assoc := fun _ _ _ => ⟨(), (), rfl, rfl⟩
  assoc_nat := fun _ _ _ => rfl
  lunit := fun _ => ⟨(), (), rfl, rfl⟩
  lunit_nat := fun _ => rfl
  runit := fun _ => ⟨(), (), rfl, rfl⟩
  runit_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

/-- Source endpoint inclusion `0 : 1 → I`. -/
def srcInc : StrictFunctor termBicat walkArrow where
  obj := fun _ => false
  map1 := fun _ => .id0
  map2 := fun _ => ()
  map_vid := fun _ => rfl
  map_vcomp := fun _ _ => rfl
  map_id1 := fun _ => rfl
  map_hcomp := fun _ _ => rfl
  map_hcomp2 := fun _ _ => HEq.rfl
  map_assoc := fun _ _ _ => HEq.rfl
  map_lunit := fun _ => HEq.rfl
  map_runit := fun _ => HEq.rfl

/-- Target endpoint inclusion `1 : 1 → I`. -/
def tgtInc : StrictFunctor termBicat walkArrow where
  obj := fun _ => true
  map1 := fun _ => .id1
  map2 := fun _ => ()
  map_vid := fun _ => rfl
  map_vcomp := fun _ _ => rfl
  map_id1 := fun _ => rfl
  map_hcomp := fun _ _ => rfl
  map_hcomp2 := fun _ _ => HEq.rfl
  map_assoc := fun _ _ _ => HEq.rfl
  map_lunit := fun _ => HEq.rfl
  map_runit := fun _ => HEq.rfl

/-- `E` is the exponential `[B, C]` in `Bicat_str`. -/
def IsExponential (B C E : Bicat) : Prop :=
  ∃ Φ : ∀ A : Bicat, StrictFunctor (prodBicat A B) C ≃ StrictFunctor A E,
    ∀ {A A' : Bicat} (F : StrictFunctor (prodBicat A B) C) (H : StrictFunctor A' A),
      Φ A' (compStrict F (prodMapStrict H (idStrict B))) = compStrict (Φ A F) H

/-- `Bicat_str` is Cartesian closed if every pair `(B, C)` has an exponential. -/
def IsCartesianClosedBicat : Prop :=
  ∀ B C : Bicat, ∃ E : Bicat, IsExponential B C E

/-- Pushout universal property in `Bicat_str` for a commuting square. -/
def IsPushoutCocone {Z X Y P : Bicat}
    (f : StrictFunctor Z X) (g : StrictFunctor Z Y)
    (i0 : StrictFunctor X P) (i1 : StrictFunctor Y P) : Prop :=
  compStrict i0 f = compStrict i1 g ∧
  ∀ {Q : Bicat} (u0 : StrictFunctor X Q) (u1 : StrictFunctor Y Q),
    compStrict u0 f = compStrict u1 g →
    ∃ h : StrictFunctor P Q,
      compStrict h i0 = u0 ∧ compStrict h i1 = u1

/-- A bicategory is a strict 2-category if horizontal composition is strictly
    associative and unital, and all coherence 2-cells are identities. -/
def IsStrict2Cat (B : Bicat) : Prop :=
  (∀ {w x y z : B.Ob} (h : B.Hom y z) (g : B.Hom x y) (f : B.Hom w x),
    B.hcomp (B.hcomp h g) f = B.hcomp h (B.hcomp g f)) ∧
  (∀ {x y : B.Ob} (f : B.Hom x y), B.hcomp (B.id1 y) f = f) ∧
  (∀ {x y : B.Ob} (f : B.Hom x y), B.hcomp f (B.id1 x) = f) ∧
  (∀ {w x y z : B.Ob} (h : B.Hom y z) (g : B.Hom x y) (f : B.Hom w x),
    HEq (B.assoc h g f).hom (B.vid (B.hcomp h (B.hcomp g f)))) ∧
  (∀ {x y : B.Ob} (f : B.Hom x y),
    HEq (B.lunit f).hom (B.vid f)) ∧
  (∀ {x y : B.Ob} (f : B.Hom x y),
    HEq (B.runit f).hom (B.vid f))

/-- `E` is the exponential `[B, C]` inside the full subcategory `2-Cat_str`
    of strict 2-categories and strict 2-functors. -/
def IsStrictExponential (B C E : Bicat) : Prop :=
  ∃ Φ : ∀ A : Bicat, IsStrict2Cat A → (StrictFunctor (prodBicat A B) C ≃ StrictFunctor A E),
    ∀ {A A' : Bicat} (hA : IsStrict2Cat A) (hA' : IsStrict2Cat A')
      (F : StrictFunctor (prodBicat A B) C) (H : StrictFunctor A' A),
      Φ A' hA' (compStrict F (prodMapStrict H (idStrict B))) = compStrict (Φ A hA F) H

/--
Main theorem (MO 21418):
1. `Bicat_str` is not Cartesian closed: there exists a small bicategory `C`
   having no exponential `[walkArrow, C]` in `Bicat_str`.
2. In `Bicat_str`, the product functor `(-) × walkArrow` fails to preserve
   pushouts: for every cocone `(P, i0, i1)` under `walkArrow ← termBicat → walkArrow`,
   the product cocone `(P × walkArrow, i0 × id, i1 × id)` is not a pushout.
3. Contrast in `2-Cat_str`: for every strict 2-category `C`, the exponential
   `[walkArrow, C]` exists as a strict 2-category.
4. Non-vacuity: there exists a non-trivial strict 2-category with two distinct
   objects connected by a 1-cell.
-/
theorem main :
    (¬ IsCartesianClosedBicat ∧
     ∃ C : Bicat, ∀ E : Bicat, ¬ IsExponential walkArrow C E) ∧
    (∀ (P : Bicat) (i0 i1 : StrictFunctor walkArrow P),
      compStrict i0 tgtInc = compStrict i1 srcInc →
      ¬ IsPushoutCocone
          (prodMapStrict tgtInc (idStrict walkArrow))
          (prodMapStrict srcInc (idStrict walkArrow))
          (prodMapStrict i0 (idStrict walkArrow))
          (prodMapStrict i1 (idStrict walkArrow))) ∧
    (∀ C : Bicat, IsStrict2Cat C →
      ∃ E : Bicat, IsStrict2Cat E ∧ IsStrictExponential walkArrow C E) ∧
    (∃ C : Bicat, IsStrict2Cat C ∧ ∃ x y : C.Ob, x ≠ y ∧ Nonempty (C.Hom x y)) := by
  sorry

end OMA.S_mo_21418

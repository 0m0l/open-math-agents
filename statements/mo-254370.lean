import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 254370: Pullback along a Lax Functor.

Given a cospan `C --F--> E <--G-- D` of strict 2-categories and lax functors,
the iso-comma construction yields a bipullback (2-pullback with icons) whenever
both `F` and `G` are strict 2-functors (or pseudofunctors), but fails to compose
when one leg is merely lax. We formalize strict 2-categories, lax functors,
strict 2-functors, pseudofunctors, icons (Lack's canonical 2-cells for lax
functors), bipullbacks, and strict 1-categorical pullbacks in `2Cat_lax`, and
state both:
1. There exists a cospan `C --F--> E <--G-- D` of strict 2-categories where `F`
   is strictly lax (`¬ IsPseudoFunctor F`) and `G` is a pseudofunctor
   (`IsPseudoFunctor G`) that admits neither a bipullback nor a strict pullback
   in `2Cat_lax`.
2. Positive benchmark: every cospan of strict 2-functors admits a bipullback in
   `2Cat_lax`.
-/

namespace OMA.S_mo_254370

/-- A strict 2-category (small, in `Type 0`). -/
structure Strict2Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id1 : ∀ x : Obj, Hom x x
  comp1 : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id1_comp1 : ∀ {x y : Obj} (f : Hom x y), comp1 (id1 y) f = f
  comp1_id1 : ∀ {x y : Obj} (f : Hom x y), comp1 f (id1 x) = f
  comp1_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  TwoCell : ∀ {x y : Obj}, Hom x y → Hom x y → Type
  id2 : ∀ {x y : Obj} (f : Hom x y), TwoCell f f
  vcomp : ∀ {x y : Obj} {f g h : Hom x y}, TwoCell g h → TwoCell f g → TwoCell f h
  id2_vcomp : ∀ {x y : Obj} {f g : Hom x y} (α : TwoCell f g), vcomp (id2 g) α = α
  vcomp_id2 : ∀ {x y : Obj} {f g : Hom x y} (α : TwoCell f g), vcomp α (id2 f) = α
  vcomp_assoc : ∀ {x y : Obj} {f g h k : Hom x y}
    (γ : TwoCell h k) (β : TwoCell g h) (α : TwoCell f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  hcomp : ∀ {x y z : Obj} {g g' : Hom y z} {f f' : Hom x y},
    TwoCell g g' → TwoCell f f' → TwoCell (comp1 g f) (comp1 g' f')
  hcomp_id2 : ∀ {x y z : Obj} (g : Hom y z) (f : Hom x y),
    hcomp (id2 g) (id2 f) = id2 (comp1 g f)
  interchange : ∀ {x y z : Obj} {g g' g'' : Hom y z} {f f' f'' : Hom x y}
    (β₂ : TwoCell g' g'') (β₁ : TwoCell g g') (α₂ : TwoCell f' f'') (α₁ : TwoCell f f'),
    vcomp (hcomp β₂ α₂) (hcomp β₁ α₁) = hcomp (vcomp β₂ β₁) (vcomp α₂ α₁)
  hcomp_id1_left : ∀ {x y : Obj} {f g : Hom x y} (α : TwoCell f g),
    (id1_comp1 f) ▸ (id1_comp1 g) ▸ hcomp (id2 (id1 y)) α = α
  hcomp_id1_right : ∀ {x y : Obj} {f g : Hom x y} (α : TwoCell f g),
    (comp1_id1 f) ▸ (comp1_id1 g) ▸ hcomp α (id2 (id1 x)) = α
  hcomp_assoc : ∀ {w x y z : Obj} {h h' : Hom y z} {g g' : Hom x y} {f f' : Hom w x}
    (γ : TwoCell h h') (β : TwoCell g g') (α : TwoCell f f'),
    (comp1_assoc h g f) ▸ (comp1_assoc h' g' f') ▸ hcomp (hcomp γ β) α =
      hcomp γ (hcomp β α)

/-- Transport a 1-cell along object equalities. -/
def Strict2Cat.cast1 {C : Strict2Cat} {x x' y y' : C.Obj}
    (hx : x = x') (hy : y = y') (f : C.Hom x y) : C.Hom x' y' :=
  hx ▸ hy ▸ f

/-- Transport a 2-cell along parallel 1-cell equalities. -/
def Strict2Cat.cast2 {C : Strict2Cat} {x y : C.Obj} {f f' g g' : C.Hom x y}
    (hf : f = f') (hg : g = g') (α : C.TwoCell f g) : C.TwoCell f' g' :=
  hf ▸ hg ▸ α

/-- Transport a 2-cell along object equalities. -/
def Strict2Cat.cast2_obj {C : Strict2Cat} {x x' y y' : C.Obj}
    (hx : x = x') (hy : y = y') {f g : C.Hom x y} (α : C.TwoCell f g) :
    C.TwoCell (C.cast1 hx hy f) (C.cast1 hx hy g) := by
  cases hx; cases hy; exact α

def Strict2Cat.cast1_id1 {C : Strict2Cat} {x x' : C.Obj} (hx : x = x') :
    C.cast1 hx hx (C.id1 x) = C.id1 x' := by
  cases hx; rfl

def Strict2Cat.cast1_comp1 {C : Strict2Cat} {x x' y y' z z' : C.Obj}
    (hx : x = x') (hy : y = y') (hz : z = z')
    (g : C.Hom y z) (f : C.Hom x y) :
    C.cast1 hx hz (C.comp1 g f) = C.comp1 (C.cast1 hy hz g) (C.cast1 hx hy f) := by
  cases hx; cases hy; cases hz; rfl

def Strict2Cat.cast2_cast2 {C : Strict2Cat} {x y : C.Obj}
    {f₁ f₂ f₃ g₁ g₂ g₃ : C.Hom x y}
    (hf1 : f₁ = f₂) (hg1 : g₁ = g₂) (hf2 : f₂ = f₃) (hg2 : g₂ = g₃)
    (α : C.TwoCell f₁ g₁) :
    C.cast2 hf2 hg2 (C.cast2 hf1 hg1 α) = C.cast2 (hf1.trans hf2) (hg1.trans hg2) α := by
  cases hf1; cases hg1; cases hf2; cases hg2; rfl

def Strict2Cat.cast2_vcomp_left {C : Strict2Cat} {x y : C.Obj}
    {f g h h' : C.Hom x y} (hh : h = h') (β : C.TwoCell g h) (α : C.TwoCell f g) :
    C.vcomp (C.cast2 rfl hh β) α = C.cast2 rfl hh (C.vcomp β α) := by
  cases hh; rfl

def Strict2Cat.cast2_vcomp_right {C : Strict2Cat} {x y : C.Obj}
    {f f' g h : C.Hom x y} (hf : f = f') (β : C.TwoCell g h) (α : C.TwoCell f g) :
    C.vcomp β (C.cast2 hf rfl α) = C.cast2 hf rfl (C.vcomp β α) := by
  cases hf; rfl

def Strict2Cat.cast2_vcomp_mid {C : Strict2Cat} {x y : C.Obj}
    {f g g' h : C.Hom x y} (hg : g = g') (β : C.TwoCell g h) (α : C.TwoCell f g) :
    C.vcomp (C.cast2 hg rfl β) (C.cast2 rfl hg α) = C.vcomp β α := by
  cases hg; rfl

def Strict2Cat.cast2_id2 {C : Strict2Cat} {x y : C.Obj}
    {f g : C.Hom x y} (h : f = g) :
    C.cast2 h h (C.id2 f) = C.id2 g := by
  cases h; rfl

def Strict2Cat.hcomp_cast2_left {C : Strict2Cat} {x y z : C.Obj}
    {g₁ g₁' g₂ g₂' : C.Hom y z} {f₁ f₂ : C.Hom x y}
    (hg1 : g₁ = g₁') (hg2 : g₂ = g₂') (β : C.TwoCell g₁ g₂) (α : C.TwoCell f₁ f₂) :
    C.hcomp (C.cast2 hg1 hg2 β) α =
      C.cast2 (by rw [hg1]) (by rw [hg2]) (C.hcomp β α) := by
  cases hg1; cases hg2; rfl

def Strict2Cat.hcomp_cast2_right {C : Strict2Cat} {x y z : C.Obj}
    {g₁ g₂ : C.Hom y z} {f₁ f₁' f₂ f₂' : C.Hom x y}
    (hf1 : f₁ = f₁') (hf2 : f₂ = f₂') (β : C.TwoCell g₁ g₂) (α : C.TwoCell f₁ f₂) :
    C.hcomp β (C.cast2 hf1 hf2 α) =
      C.cast2 (by rw [hf1]) (by rw [hf2]) (C.hcomp β α) := by
  cases hf1; cases hf2; rfl

/-- A 2-cell is invertible if it has a two-sided vertical inverse. -/
def IsTwoIso {C : Strict2Cat} {x y : C.Obj} {f g : C.Hom x y} (α : C.TwoCell f g) : Prop :=
  ∃ β : C.TwoCell g f, C.vcomp β α = C.id2 f ∧ C.vcomp α β = C.id2 g

/-- A lax functor between strict 2-categories. -/
structure LaxFunctor (C D : Strict2Cat) where
  obj : C.Obj → D.Obj
  map1 : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)
  map2 : ∀ {x y : C.Obj} {f g : C.Hom x y}, C.TwoCell f g → D.TwoCell (map1 f) (map1 g)
  map2_id : ∀ {x y : C.Obj} (f : C.Hom x y), map2 (C.id2 f) = D.id2 (map1 f)
  map2_vcomp : ∀ {x y : C.Obj} {f g h : C.Hom x y}
    (β : C.TwoCell g h) (α : C.TwoCell f g),
    map2 (C.vcomp β α) = D.vcomp (map2 β) (map2 α)
  unitor : ∀ x : C.Obj, D.TwoCell (D.id1 (obj x)) (map1 (C.id1 x))
  compositor : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y),
    D.TwoCell (D.comp1 (map1 g) (map1 f)) (map1 (C.comp1 g f))
  compositor_natural : ∀ {x y z : C.Obj} {g g' : C.Hom y z} {f f' : C.Hom x y}
    (β : C.TwoCell g g') (α : C.TwoCell f f'),
    D.vcomp (map2 (C.hcomp β α)) (compositor g f) =
      D.vcomp (compositor g' f') (D.hcomp (map2 β) (map2 α))
  left_unit : ∀ {x y : C.Obj} (f : C.Hom x y),
    D.vcomp (D.cast2 rfl (congrArg map1 (C.id1_comp1 f)) (compositor (C.id1 y) f))
      (D.cast2 (D.id1_comp1 (map1 f)) rfl (D.hcomp (unitor y) (D.id2 (map1 f)))) =
      D.id2 (map1 f)
  right_unit : ∀ {x y : C.Obj} (f : C.Hom x y),
    D.vcomp (D.cast2 rfl (congrArg map1 (C.comp1_id1 f)) (compositor f (C.id1 x)))
      (D.cast2 (D.comp1_id1 (map1 f)) rfl (D.hcomp (D.id2 (map1 f)) (unitor x))) =
      D.id2 (map1 f)
  assoc : ∀ {w x y z : C.Obj} (h : C.Hom y z) (g : C.Hom x y) (f : C.Hom w x),
    D.vcomp (D.cast2 rfl (congrArg map1 (C.comp1_assoc h g f)) (compositor (C.comp1 h g) f))
      (D.hcomp (compositor h g) (D.id2 (map1 f))) =
    D.vcomp (compositor h (C.comp1 g f))
      (D.cast2 (D.comp1_assoc (map1 h) (map1 g) (map1 f)).symm rfl
        (D.hcomp (D.id2 (map1 h)) (compositor g f)))

def LaxFunctor.map2_cast2 {C D : Strict2Cat} (F : LaxFunctor C D)
    {x y : C.Obj} {f f' g g' : C.Hom x y} (hf : f = f') (hg : g = g') (α : C.TwoCell f g) :
    F.map2 (C.cast2 hf hg α) = D.cast2 (congrArg F.map1 hf) (congrArg F.map1 hg) (F.map2 α) := by
  cases hf; cases hg; rfl

/-- A lax functor is a pseudofunctor when its unitors and compositors are invertible. -/
def IsPseudoFunctor {C D : Strict2Cat} (F : LaxFunctor C D) : Prop :=
  (∀ x : C.Obj, IsTwoIso (F.unitor x)) ∧
  (∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y), IsTwoIso (F.compositor g f))

/-- Composition of lax functors. -/
def LaxFunctor.comp {C D E : Strict2Cat} (G : LaxFunctor D E) (F : LaxFunctor C D) :
    LaxFunctor C E where
  obj := fun x => G.obj (F.obj x)
  map1 := fun f => G.map1 (F.map1 f)
  map2 := fun α => G.map2 (F.map2 α)
  map2_id := fun f => by rw [F.map2_id, G.map2_id]
  map2_vcomp := fun β α => by rw [F.map2_vcomp, G.map2_vcomp]
  unitor := fun x => E.vcomp (G.map2 (F.unitor x)) (G.unitor (F.obj x))
  compositor := fun g f => E.vcomp (G.map2 (F.compositor g f)) (G.compositor (F.map1 g) (F.map1 f))
  compositor_natural := fun β α => by
    rw [← E.vcomp_assoc, ← G.map2_vcomp, F.compositor_natural, G.map2_vcomp,
        E.vcomp_assoc, G.compositor_natural (F.map2 β) (F.map2 α), ← E.vcomp_assoc]
  left_unit := fun f => by
    have hF := congrArg G.map2 (F.left_unit f)
    rw [G.map2_vcomp, G.map2_id, G.map2_cast2, G.map2_cast2] at hF
    have hG := G.left_unit (F.map1 f)
    have hnat := G.compositor_natural (F.unitor _) (D.id2 (F.map1 f))
    rw [G.map2_id] at hnat
    have hi : E.hcomp (E.vcomp (G.map2 (F.unitor _)) (G.unitor (F.obj _)))
        (E.id2 (G.map1 (F.map1 f))) =
      E.vcomp (E.hcomp (G.map2 (F.unitor _)) (E.id2 (G.map1 (F.map1 f))))
        (E.hcomp (G.unitor (F.obj _)) (E.id2 (G.map1 (F.map1 f)))) := by
      rw [E.interchange, E.id2_vcomp]
    rw [hi, ← E.cast2_vcomp_left, ← E.cast2_vcomp_right]
    rw [← E.vcomp_assoc, E.vcomp_assoc (E.cast2 _ _ _), ← hnat]
    rw [← E.vcomp_assoc (E.cast2 _ _ _)]
    have hmid : E.vcomp (E.cast2 rfl (congrArg G.map1 (congrArg F.map1 (C.id1_comp1 f)))
        (G.map2 (F.compositor (C.id1 _) f)))
      (G.map2 (D.hcomp (F.unitor _) (D.id2 (F.map1 f)))) =
      E.cast2 (congrArg G.map1 (D.id1_comp1 (F.map1 f))).symm rfl (E.id2 (G.map1 (F.map1 f))) := by
      rw [← hF, E.cast2_vcomp_right]
      have hc := E.cast2_cast2 (congrArg G.map1 (D.id1_comp1 (F.map1 f))) rfl
        (congrArg G.map1 (D.id1_comp1 (F.map1 f))).symm rfl
        (E.vcomp (E.cast2 rfl (congrArg G.map1 (congrArg F.map1 (C.id1_comp1 f)))
          (G.map2 (F.compositor (C.id1 _) f)))
          (G.map2 (D.hcomp (F.unitor _) (D.id2 (F.map1 f)))))
      simpa [Strict2Cat.cast2] using hc.symm
    rw [hmid, E.vcomp_assoc]
    have hstep : E.vcomp (E.cast2 (congrArg G.map1 (D.id1_comp1 (F.map1 f))).symm rfl
        (E.id2 (G.map1 (F.map1 f))))
      (G.compositor (D.id1 (F.obj _)) (F.map1 f)) =
      E.cast2 rfl (congrArg G.map1 (D.id1_comp1 (F.map1 f)))
        (G.compositor (D.id1 (F.obj _)) (F.map1 f)) := by
      have h := E.cast2_vcomp_mid (congrArg G.map1 (D.id1_comp1 (F.map1 f))).symm
        (E.id2 (G.map1 (F.map1 f)))
        (E.cast2 rfl (congrArg G.map1 (D.id1_comp1 (F.map1 f)))
          (G.compositor (D.id1 (F.obj _)) (F.map1 f)))
      rw [E.cast2_cast2] at h
      simpa [Strict2Cat.cast2, E.id2_vcomp] using h
    rw [← E.vcomp_assoc, hstep]
    exact hG
  right_unit := fun f => by
    have hF := congrArg G.map2 (F.right_unit f)
    rw [G.map2_vcomp, G.map2_id, G.map2_cast2, G.map2_cast2] at hF
    have hG := G.right_unit (F.map1 f)
    have hnat := G.compositor_natural (D.id2 (F.map1 f)) (F.unitor _)
    rw [G.map2_id] at hnat
    have hi : E.hcomp (E.id2 (G.map1 (F.map1 f)))
        (E.vcomp (G.map2 (F.unitor _)) (G.unitor (F.obj _))) =
      E.vcomp (E.hcomp (E.id2 (G.map1 (F.map1 f))) (G.map2 (F.unitor _)))
        (E.hcomp (E.id2 (G.map1 (F.map1 f))) (G.unitor (F.obj _))) := by
      rw [E.interchange, E.id2_vcomp]
    rw [hi, ← E.cast2_vcomp_left, ← E.cast2_vcomp_right]
    rw [← E.vcomp_assoc, E.vcomp_assoc (E.cast2 _ _ _), ← hnat]
    rw [← E.vcomp_assoc (E.cast2 _ _ _)]
    have hmid : E.vcomp (E.cast2 rfl (congrArg G.map1 (congrArg F.map1 (C.comp1_id1 f)))
        (G.map2 (F.compositor f (C.id1 _))))
      (G.map2 (D.hcomp (D.id2 (F.map1 f)) (F.unitor _))) =
      E.cast2 (congrArg G.map1 (D.comp1_id1 (F.map1 f))).symm rfl (E.id2 (G.map1 (F.map1 f))) := by
      rw [← hF, E.cast2_vcomp_right]
      have hc := E.cast2_cast2 (congrArg G.map1 (D.comp1_id1 (F.map1 f))) rfl
        (congrArg G.map1 (D.comp1_id1 (F.map1 f))).symm rfl
        (E.vcomp (E.cast2 rfl (congrArg G.map1 (congrArg F.map1 (C.comp1_id1 f)))
          (G.map2 (F.compositor f (C.id1 _))))
          (G.map2 (D.hcomp (D.id2 (F.map1 f)) (F.unitor _))))
      simpa [Strict2Cat.cast2] using hc.symm
    rw [hmid, E.vcomp_assoc]
    have hstep : E.vcomp (E.cast2 (congrArg G.map1 (D.comp1_id1 (F.map1 f))).symm rfl
        (E.id2 (G.map1 (F.map1 f))))
      (G.compositor (F.map1 f) (D.id1 (F.obj _))) =
      E.cast2 rfl (congrArg G.map1 (D.comp1_id1 (F.map1 f)))
        (G.compositor (F.map1 f) (D.id1 (F.obj _))) := by
      have h := E.cast2_vcomp_mid (congrArg G.map1 (D.comp1_id1 (F.map1 f))).symm
        (E.id2 (G.map1 (F.map1 f)))
        (E.cast2 rfl (congrArg G.map1 (D.comp1_id1 (F.map1 f)))
          (G.compositor (F.map1 f) (D.id1 (F.obj _))))
      rw [E.cast2_cast2] at h
      simpa [Strict2Cat.cast2, E.id2_vcomp] using h
    rw [← E.vcomp_assoc, hstep]
    exact hG
  assoc := fun h g f => by
    have hF := congrArg G.map2 (F.assoc h g f)
    rw [G.map2_vcomp, G.map2_vcomp, G.map2_cast2, G.map2_cast2] at hF
    have hG := G.assoc (F.map1 h) (F.map1 g) (F.map1 f)
    have hnatL := G.compositor_natural (F.compositor h g) (D.id2 (F.map1 f))
    rw [G.map2_id] at hnatL
    have hnatR := G.compositor_natural (D.id2 (F.map1 h)) (F.compositor g f)
    rw [G.map2_id] at hnatR
    have hiL : E.hcomp (E.vcomp (G.map2 (F.compositor h g)) (G.compositor (F.map1 h) (F.map1 g)))
        (E.id2 (G.map1 (F.map1 f))) =
      E.vcomp (E.hcomp (G.map2 (F.compositor h g)) (E.id2 (G.map1 (F.map1 f))))
        (E.hcomp (G.compositor (F.map1 h) (F.map1 g)) (E.id2 (G.map1 (F.map1 f)))) := by
      rw [E.interchange, E.id2_vcomp]
    have hiR : E.hcomp (E.id2 (G.map1 (F.map1 h)))
        (E.vcomp (G.map2 (F.compositor g f)) (G.compositor (F.map1 g) (F.map1 f))) =
      E.vcomp (E.hcomp (E.id2 (G.map1 (F.map1 h))) (G.map2 (F.compositor g f)))
        (E.hcomp (E.id2 (G.map1 (F.map1 h))) (G.compositor (F.map1 g) (F.map1 f))) := by
      rw [E.interchange, E.id2_vcomp]
    rw [hiL, hiR, ← E.cast2_vcomp_left, ← E.cast2_vcomp_right]
    rw [← E.vcomp_assoc, E.vcomp_assoc (E.cast2 _ _ _), ← hnatL]
    rw [← E.vcomp_assoc (E.cast2 _ _ _), hF]
    have hmid : E.vcomp (E.cast2 (congrArg G.map1 (D.comp1_assoc (F.map1 h) (F.map1 g) (F.map1 f))).symm rfl
        (G.map2 (D.hcomp (D.id2 (F.map1 h)) (F.compositor g f))))
      (G.compositor (D.comp1 (F.map1 h) (F.map1 g)) (F.map1 f)) =
      E.vcomp (G.map2 (D.hcomp (D.id2 (F.map1 h)) (F.compositor g f)))
        (E.cast2 rfl (congrArg G.map1 (D.comp1_assoc (F.map1 h) (F.map1 g) (F.map1 f)))
          (G.compositor (D.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))) := by
      have hm := E.cast2_vcomp_mid (congrArg G.map1 (D.comp1_assoc (F.map1 h) (F.map1 g) (F.map1 f))).symm
        (G.map2 (D.hcomp (D.id2 (F.map1 h)) (F.compositor g f)))
        (E.cast2 rfl (congrArg G.map1 (D.comp1_assoc (F.map1 h) (F.map1 g) (F.map1 f)))
          (G.compositor (D.comp1 (F.map1 h) (F.map1 g)) (F.map1 f)))
      rw [E.cast2_cast2] at hm
      simpa [Strict2Cat.cast2] using hm
    rw [E.vcomp_assoc (G.map2 (F.compositor h (C.comp1 g f))), E.vcomp_assoc (G.map2 (F.compositor h (C.comp1 g f)))]
    rw [hmid, E.vcomp_assoc, hG]
    rw [← E.vcomp_assoc (G.map2 (D.hcomp _ _)), hnatR]
    simp only [E.vcomp_assoc]

/-- A strict 2-functor between strict 2-categories. -/
structure Strict2Functor (C D : Strict2Cat) where
  obj : C.Obj → D.Obj
  map1 : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)
  map1_id : ∀ x : C.Obj, map1 (C.id1 x) = D.id1 (obj x)
  map1_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y),
    map1 (C.comp1 g f) = D.comp1 (map1 g) (map1 f)
  map2 : ∀ {x y : C.Obj} {f g : C.Hom x y}, C.TwoCell f g → D.TwoCell (map1 f) (map1 g)
  map2_id : ∀ {x y : C.Obj} (f : C.Hom x y), map2 (C.id2 f) = D.id2 (map1 f)
  map2_vcomp : ∀ {x y : C.Obj} {f g h : C.Hom x y}
    (β : C.TwoCell g h) (α : C.TwoCell f g),
    map2 (C.vcomp β α) = D.vcomp (map2 β) (map2 α)
  map2_hcomp : ∀ {x y z : C.Obj} {g g' : C.Hom y z} {f f' : C.Hom x y}
    (β : C.TwoCell g g') (α : C.TwoCell f f'),
    D.cast2 (map1_comp g f) (map1_comp g' f') (map2 (C.hcomp β α)) =
      D.hcomp (map2 β) (map2 α)

/-- Helper: composing two casted `id2` 2-cells yields a single casted `id2`. -/
def Strict2Cat.vcomp_cast2_id2 {C : Strict2Cat} {x y : C.Obj}
    {a b c d : C.Hom x y} (hba : b = a) (hbc : b = c) (hcd : c = d) :
    C.vcomp (C.cast2 rfl hcd (C.id2 c)) (C.cast2 hba hbc (C.id2 b)) =
      C.cast2 (hcd.symm.trans (hbc.symm.trans hba)) rfl (C.id2 d) := by
  cases hba; cases hbc; cases hcd
  exact C.id2_vcomp (C.id2 _)

/-- View a strict 2-functor as a lax functor. -/
def Strict2Functor.toLax {C D : Strict2Cat} (F : Strict2Functor C D) : LaxFunctor C D where
  obj := F.obj
  map1 := F.map1
  map2 := F.map2
  map2_id := F.map2_id
  map2_vcomp := F.map2_vcomp
  unitor := fun x => D.cast2 rfl (F.map1_id x).symm (D.id2 (D.id1 (F.obj x)))
  compositor := fun g f =>
    D.cast2 rfl (F.map1_comp g f).symm (D.id2 (D.comp1 (F.map1 g) (F.map1 f)))
  compositor_natural := fun {x y z g g' f f'} β α => by
    have hm := F.map2_hcomp β α
    have h1 : D.vcomp (F.map2 (C.hcomp β α))
        (D.cast2 rfl (F.map1_comp g f).symm (D.id2 (D.comp1 (F.map1 g) (F.map1 f)))) =
      D.cast2 (F.map1_comp g f) rfl (F.map2 (C.hcomp β α)) := by
      have h := D.cast2_vcomp_mid (F.map1_comp g f).symm
        (D.cast2 (F.map1_comp g f) rfl (F.map2 (C.hcomp β α)))
        (D.id2 (D.comp1 (F.map1 g) (F.map1 f)))
      rw [D.cast2_cast2, D.vcomp_id2] at h
      simpa [Strict2Cat.cast2] using h
    rw [h1, D.cast2_vcomp_left, D.id2_vcomp, ← hm, D.cast2_cast2]
  left_unit := fun {x y} f => by
    rw [D.cast2_cast2, D.hcomp_cast2_left, D.hcomp_id2, D.cast2_cast2]
    have h := D.vcomp_cast2_id2 (D.id1_comp1 (F.map1 f))
      (show D.comp1 (D.id1 (F.obj y)) (F.map1 f) = D.comp1 (F.map1 (C.id1 y)) (F.map1 f) by
        rw [F.map1_id])
      ((F.map1_comp (C.id1 y) f).symm.trans (congrArg F.map1 (C.id1_comp1 f)))
    simpa [Strict2Cat.cast2] using h
  right_unit := fun {x y} f => by
    rw [D.cast2_cast2, D.hcomp_cast2_right, D.hcomp_id2, D.cast2_cast2]
    have h := D.vcomp_cast2_id2 (D.comp1_id1 (F.map1 f))
      (show D.comp1 (F.map1 f) (D.id1 (F.obj x)) = D.comp1 (F.map1 f) (F.map1 (C.id1 x)) by
        rw [F.map1_id])
      ((F.map1_comp f (C.id1 x)).symm.trans (congrArg F.map1 (C.comp1_id1 f)))
    simpa [Strict2Cat.cast2] using h
  assoc := fun {w x y z} h g f => by
    rw [D.cast2_cast2, D.hcomp_cast2_left, D.hcomp_cast2_right, D.hcomp_id2, D.hcomp_id2,
        D.cast2_cast2]
    have hL := D.vcomp_cast2_id2 rfl
      (show D.comp1 (D.comp1 (F.map1 h) (F.map1 g)) (F.map1 f) =
        D.comp1 (F.map1 (C.comp1 h g)) (F.map1 f) by rw [F.map1_comp])
      ((F.map1_comp (C.comp1 h g) f).symm.trans (congrArg F.map1 (C.comp1_assoc h g f)))
    have hR := D.vcomp_cast2_id2 (D.comp1_assoc (F.map1 h) (F.map1 g) (F.map1 f)).symm
      (show D.comp1 (F.map1 h) (D.comp1 (F.map1 g) (F.map1 f)) =
        D.comp1 (F.map1 h) (F.map1 (C.comp1 g f)) by rw [F.map1_comp])
      (F.map1_comp h (C.comp1 g f)).symm
    exact hL.trans hR.symm

/-- An icon (identity-on-objects 2-cell) between lax functors `F, G : C → D`. -/
structure Icon {C D : Strict2Cat} (F G : LaxFunctor C D) where
  obj_eq : F.obj = G.obj
  nat : ∀ {x y : C.Obj} (u : C.Hom x y),
    D.TwoCell (D.cast1 (congrFun obj_eq x) (congrFun obj_eq y) (F.map1 u)) (G.map1 u)
  naturality : ∀ {x y : C.Obj} {u v : C.Hom x y} (α : C.TwoCell u v),
    D.vcomp (G.map2 α) (nat u) =
      D.vcomp (nat v) (D.cast2_obj (congrFun obj_eq x) (congrFun obj_eq y) (F.map2 α))
  unit_compat : ∀ x : C.Obj,
    D.vcomp (nat (C.id1 x))
      (D.cast2 (D.cast1_id1 (congrFun obj_eq x)) rfl
        (D.cast2_obj (congrFun obj_eq x) (congrFun obj_eq x) (F.unitor x))) =
      G.unitor x
  comp_compat : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y),
    D.vcomp (nat (C.comp1 g f))
      (D.cast2 (D.cast1_comp1 (congrFun obj_eq x) (congrFun obj_eq y) (congrFun obj_eq z)
          (F.map1 g) (F.map1 f)) rfl
        (D.cast2_obj (congrFun obj_eq x) (congrFun obj_eq z) (F.compositor g f))) =
      D.vcomp (G.compositor g f) (D.hcomp (nat g) (nat f))

/-- An invertible icon between lax functors `F, G : C → D`. -/
structure IconIso {C D : Strict2Cat} (F G : LaxFunctor C D) where
  toIcon : Icon F G
  inv_nat : ∀ {x y : C.Obj} (u : C.Hom x y),
    D.TwoCell (G.map1 u)
      (D.cast1 (congrFun toIcon.obj_eq x) (congrFun toIcon.obj_eq y) (F.map1 u))
  inv_comp : ∀ {x y : C.Obj} (u : C.Hom x y),
    D.vcomp (inv_nat u) (toIcon.nat u) =
      D.id2 (D.cast1 (congrFun toIcon.obj_eq x) (congrFun toIcon.obj_eq y) (F.map1 u))
  comp_inv : ∀ {x y : C.Obj} (u : C.Hom x y),
    D.vcomp (toIcon.nat u) (inv_nat u) = D.id2 (G.map1 u)

/-- Left whiskering of an invertible icon by a lax functor. -/
def IconIso.whiskerLeft {C D E : Strict2Cat} (H : LaxFunctor D E)
    {F G : LaxFunctor C D} (α : IconIso F G) : IconIso (H.comp F) (H.comp G) := by
  cases F with | mk fobj fmap1 fmap2 fmap2_id fmap2_vcomp funitor fcomp fcnat flu fru fassoc =>
  cases G with | mk gobj gmap1 gmap2 gmap2_id gmap2_vcomp gunitor gcomp gcnat glu gru gassoc =>
  cases α with | mk toIcon inv_nat inv_comp comp_inv =>
  cases toIcon with | mk obj_eq nat naturality unit_compat comp_compat =>
  dsimp only at obj_eq
  subst obj_eq
  dsimp only [Strict2Cat.cast1, Strict2Cat.cast2, Strict2Cat.cast2_obj] at nat naturality unit_compat comp_compat inv_nat inv_comp comp_inv
  exact {
    toIcon := {
      obj_eq := rfl
      nat := fun u => H.map2 (nat u)
      naturality := fun β => by
        dsimp only [Strict2Cat.cast1, Strict2Cat.cast2_obj, LaxFunctor.comp]
        rw [← H.map2_vcomp, naturality β, H.map2_vcomp]
      unit_compat := fun x => by
        dsimp only [Strict2Cat.cast1, Strict2Cat.cast2, Strict2Cat.cast2_obj, LaxFunctor.comp]
        rw [← E.vcomp_assoc, ← H.map2_vcomp, unit_compat x]
      comp_compat := fun g f => by
        dsimp only [Strict2Cat.cast1, Strict2Cat.cast2, Strict2Cat.cast2_obj, LaxFunctor.comp]
        rw [← E.vcomp_assoc, ← H.map2_vcomp, comp_compat g f, H.map2_vcomp, E.vcomp_assoc,
            H.compositor_natural (nat g) (nat f), ← E.vcomp_assoc]
    }
    inv_nat := fun u => H.map2 (inv_nat u)
    inv_comp := fun u => by
      dsimp only [Strict2Cat.cast1, LaxFunctor.comp]
      rw [← H.map2_vcomp, inv_comp u, H.map2_id]
    comp_inv := fun u => by
      dsimp only [Strict2Cat.cast1, LaxFunctor.comp]
      rw [← H.map2_vcomp, comp_inv u, H.map2_id]
  }

/-- Right whiskering of an invertible icon by a lax functor. -/
def IconIso.whiskerRight {C D E : Strict2Cat} {F G : LaxFunctor D E}
    (α : IconIso F G) (H : LaxFunctor C D) : IconIso (F.comp H) (G.comp H) := by
  cases F with | mk fobj fmap1 fmap2 fmap2_id fmap2_vcomp funitor fcomp fcnat flu fru fassoc =>
  cases G with | mk gobj gmap1 gmap2 gmap2_id gmap2_vcomp gunitor gcomp gcnat glu gru gassoc =>
  cases α with | mk toIcon inv_nat inv_comp comp_inv =>
  cases toIcon with | mk obj_eq nat naturality unit_compat comp_compat =>
  dsimp only at obj_eq
  subst obj_eq
  dsimp only [Strict2Cat.cast1, Strict2Cat.cast2, Strict2Cat.cast2_obj] at nat naturality unit_compat comp_compat inv_nat inv_comp comp_inv
  exact {
    toIcon := {
      obj_eq := rfl
      nat := fun u => nat (H.map1 u)
      naturality := fun β => naturality (H.map2 β)
      unit_compat := fun x => by
        dsimp only [Strict2Cat.cast1, Strict2Cat.cast2, Strict2Cat.cast2_obj, LaxFunctor.comp]
        rw [← E.vcomp_assoc, ← naturality (H.unitor x), E.vcomp_assoc, unit_compat (H.obj x)]
      comp_compat := fun g f => by
        dsimp only [Strict2Cat.cast1, Strict2Cat.cast2, Strict2Cat.cast2_obj, LaxFunctor.comp]
        rw [← E.vcomp_assoc, ← naturality (H.compositor g f), E.vcomp_assoc,
            comp_compat (H.map1 g) (H.map1 f), ← E.vcomp_assoc]
    }
    inv_nat := fun u => inv_nat (H.map1 u)
    inv_comp := fun u => inv_comp (H.map1 u)
    comp_inv := fun u => comp_inv (H.map1 u)
  }

/-- Vertical composition of invertible icons. -/
def IconIso.vcomp {C D : Strict2Cat} {F G H : LaxFunctor C D}
    (β : IconIso G H) (α : IconIso F G) : IconIso F H := by
  cases F with | mk fobj fmap1 fmap2 fmap2_id fmap2_vcomp funitor fcomp fcnat flu fru fassoc =>
  cases G with | mk gobj gmap1 gmap2 gmap2_id gmap2_vcomp gunitor gcomp gcnat glu gru gassoc =>
  cases H with | mk hobj hmap1 hmap2 hmap2_id hmap2_vcomp hunitor hcomp hcnat hlu hru hassoc =>
  cases α with | mk aIcon ainv aic aci =>
  cases aIcon with | mk aeq anat anat_nat aunit acomp =>
  cases β with | mk bIcon binv bic bci =>
  cases bIcon with | mk beq bnat bnat_nat bunit bcomp =>
  dsimp only at aeq beq
  subst aeq; subst beq
  dsimp only [Strict2Cat.cast1, Strict2Cat.cast2, Strict2Cat.cast2_obj] at anat anat_nat aunit acomp ainv aic aci bnat bnat_nat bunit bcomp binv bic bci
  exact {
    toIcon := {
      obj_eq := rfl
      nat := fun u => D.vcomp (bnat u) (anat u)
      naturality := fun γ => by
        dsimp only [Strict2Cat.cast1, Strict2Cat.cast2_obj]
        rw [← D.vcomp_assoc, bnat_nat γ, D.vcomp_assoc, anat_nat γ, ← D.vcomp_assoc]
      unit_compat := fun x => by
        dsimp only [Strict2Cat.cast1, Strict2Cat.cast2, Strict2Cat.cast2_obj]
        rw [D.vcomp_assoc, aunit x, bunit x]
      comp_compat := fun g f => by
        dsimp only [Strict2Cat.cast1, Strict2Cat.cast2, Strict2Cat.cast2_obj]
        rw [D.vcomp_assoc, acomp g f, ← D.vcomp_assoc, bcomp g f, D.vcomp_assoc, D.interchange]
    }
    inv_nat := fun u => D.vcomp (ainv u) (binv u)
    inv_comp := fun u => by
      dsimp only [Strict2Cat.cast1]
      rw [D.vcomp_assoc, ← D.vcomp_assoc (binv u), bic u, D.id2_vcomp, aic u]
    comp_inv := fun u => by
      dsimp only [Strict2Cat.cast1]
      rw [D.vcomp_assoc, ← D.vcomp_assoc (anat u), aci u, D.id2_vcomp, bci u]
  }

/-- Associativity of lax functor composition. -/
def LaxFunctor.comp_assoc {B C D E : Strict2Cat}
    (H : LaxFunctor D E) (G : LaxFunctor C D) (F : LaxFunctor B C) :
    (H.comp G).comp F = H.comp (G.comp F) := by
  cases H with | mk hobj hmap1 hmap2 hmap2_id hmap2_vcomp hunitor hcomp hcnat hlu hru hassoc =>
  cases G with | mk gobj gmap1 gmap2 gmap2_id gmap2_vcomp gunitor gcomp gcnat glu gru gassoc =>
  cases F with | mk fobj fmap1 fmap2 fmap2_id fmap2_vcomp funitor fcomp fcnat flu fru fassoc =>
  simp only [LaxFunctor.comp]
  congr 1
  · funext x
    rw [hmap2_vcomp, E.vcomp_assoc]
  · funext x y z g f
    rw [hmap2_vcomp, E.vcomp_assoc]

/-- A cone for a bipullback (2-pullback with icons) of `F : C → E` and `G : D → E`. -/
structure BipullbackCone {C D E : Strict2Cat} (F : LaxFunctor C E) (G : LaxFunctor D E) where
  apex : Strict2Cat
  proj1 : LaxFunctor apex C
  proj2 : LaxFunctor apex D
  comm : IconIso (F.comp proj1) (G.comp proj2)

/-- Universal property of a bipullback in `2Cat_lax` (with icons as 2-cells). -/
def IsBipullback {C D E : Strict2Cat} {F : LaxFunctor C E} {G : LaxFunctor D E}
    (cone : BipullbackCone F G) : Prop :=
  (∀ (X : Strict2Cat) (H : LaxFunctor X C) (K : LaxFunctor X D)
      (e : IconIso (F.comp H) (G.comp K)),
    ∃ (L : LaxFunctor X cone.apex)
      (α : IconIso (cone.proj1.comp L) H)
      (β : IconIso (cone.proj2.comp L) K),
      (e.vcomp (α.whiskerLeft F)).toIcon =
        ((β.whiskerLeft G).vcomp
          (LaxFunctor.comp_assoc F cone.proj1 L ▸
           LaxFunctor.comp_assoc G cone.proj2 L ▸
           (cone.comm.whiskerRight L))).toIcon) ∧
  (∀ (X : Strict2Cat) (L₁ L₂ : LaxFunctor X cone.apex)
      (α : IconIso (cone.proj1.comp L₁) (cone.proj1.comp L₂))
      (β : IconIso (cone.proj2.comp L₁) (cone.proj2.comp L₂)),
    ((LaxFunctor.comp_assoc F cone.proj1 L₂ ▸
      LaxFunctor.comp_assoc G cone.proj2 L₂ ▸
      (cone.comm.whiskerRight L₂)).vcomp (α.whiskerLeft F)).toIcon =
    ((β.whiskerLeft G).vcomp
      (LaxFunctor.comp_assoc F cone.proj1 L₁ ▸
       LaxFunctor.comp_assoc G cone.proj2 L₁ ▸
       (cone.comm.whiskerRight L₁))).toIcon →
    ∃ θ : IconIso L₁ L₂,
      ((θ.whiskerLeft cone.proj1).toIcon = α.toIcon ∧
       (θ.whiskerLeft cone.proj2).toIcon = β.toIcon) ∧
      ∀ θ' : IconIso L₁ L₂,
        (θ'.whiskerLeft cone.proj1).toIcon = α.toIcon →
        (θ'.whiskerLeft cone.proj2).toIcon = β.toIcon →
        θ'.toIcon = θ.toIcon)

/-- A strict 1-categorical pullback cone in `2Cat_lax`. -/
structure StrictPullbackCone {C D E : Strict2Cat} (F : LaxFunctor C E) (G : LaxFunctor D E) where
  apex : Strict2Cat
  proj1 : LaxFunctor apex C
  proj2 : LaxFunctor apex D
  comm : F.comp proj1 = G.comp proj2

/-- Universal property of a strict 1-categorical pullback in `2Cat_lax`. -/
def IsStrictPullback {C D E : Strict2Cat} {F : LaxFunctor C E} {G : LaxFunctor D E}
    (cone : StrictPullbackCone F G) : Prop :=
  ∀ (X : Strict2Cat) (H : LaxFunctor X C) (K : LaxFunctor X D),
    F.comp H = G.comp K →
    ∃ L : LaxFunctor X cone.apex,
      (cone.proj1.comp L = H ∧ cone.proj2.comp L = K) ∧
      ∀ L' : LaxFunctor X cone.apex,
        cone.proj1.comp L' = H → cone.proj2.comp L' = K → L' = L

/--
Main theorem (MO-254370):
1. There exists a cospan `C --F--> E <--G-- D` of strict 2-categories where `F`
   is strictly lax (`¬ IsPseudoFunctor F`) and `G` is a pseudofunctor
   (`IsPseudoFunctor G`) that admits neither a bipullback nor a strict pullback
   in `2Cat_lax`.
2. Positive benchmark: every cospan of strict 2-functors admits a bipullback in
   `2Cat_lax`.
-/
theorem main :
    (∃ (C D E : Strict2Cat) (F : LaxFunctor C E) (G : LaxFunctor D E),
      ¬ IsPseudoFunctor F ∧ IsPseudoFunctor G ∧
      (∀ cone : BipullbackCone F G, ¬ IsBipullback cone) ∧
      (∀ cone : StrictPullbackCone F G, ¬ IsStrictPullback cone)) ∧
    (∀ (C D E : Strict2Cat) (F : Strict2Functor C E) (G : Strict2Functor D E),
      ∃ cone : BipullbackCone F.toLax G.toLax, IsBipullback cone) := by
  sorry

end OMA.S_mo_254370

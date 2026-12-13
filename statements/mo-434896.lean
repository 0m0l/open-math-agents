import Mathlib.Logic.Equiv.Defs

/-!
# Commuting Filtered Colimits and Finite Limits in Infinitary Monadic Categories

Formalization of MathOverflow #434896 ("Commuting filtered colimits & finite limits
in infinitary theories"): whether there exist categories monadic over `Set` in which
filtered colimits commute with finite limits, yet which are not finitary monadic
(finitary algebraic) over `Set`.

Following Tim Campion's answer, the category of simplicial sets `Psh SimplexCat`
is a concrete witness:
1. For any small category `C`, finite limits (terminal objects, binary products,
   and equalizers) commute with directed (filtered) colimits in `Psh C`.
2. The coproduct of representables `coprodRep C = ∐_{c ∈ C} y(c)` is always
   regular projective, and is a generator in `Psh C` if and only if `C` is
   strongly connected (`∀ c d, Nonempty (C.Hom c d)`). Since `SimplexCat` is
   strongly connected, `coprodRep SimplexCat` is a regular projective generator
   in `Psh SimplexCat` (making `Hom(coprodRep SimplexCat, -) : sSet → Set` monadic).
3. No compact (finitely presentable) object in `Psh SimplexCat` is a generator
   (every compact simplicial set is bounded in skeleton dimension, so it cannot
   separate the two inclusions `Δ^{N+1} ⇉ Δ^{N+1} ∐_{∂Δ^{N+1}} Δ^{N+1}`). Hence
   `Psh SimplexCat` is not finitary monadic over `Set`.
4. Contrasts: a non-strongly-connected category where `coprodRep` fails to be a
   generator, and a finitary category (`Unit`) where `coprodRep` is simultaneously
   compact, regular projective, and a generator.
-/

namespace OMA.S_mo_434896

/-- A small category. -/
structure SmallCat where
  Ob : Type
  Hom : Ob → Ob → Type
  id : ∀ x : Ob, Hom x x
  comp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Ob} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Ob} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Ob} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

/-- A small category is strongly connected if every ordered pair of objects has a morphism. -/
def IsStronglyConnected (C : SmallCat) : Prop :=
  ∀ c d : C.Ob, Nonempty (C.Hom c d)

/-- A presheaf `Cᵒᵖ → Type` on a small category `C`. -/
structure Psh (C : SmallCat) where
  obj : C.Ob → Type
  map : ∀ {c d : C.Ob}, C.Hom c d → obj d → obj c
  map_id : ∀ (c : C.Ob) (x : obj c), map (C.id c) x = x
  map_comp : ∀ {a b c : C.Ob} (g : C.Hom b c) (f : C.Hom a b) (x : obj c),
    map (C.comp g f) x = map f (map g x)

/-- A natural transformation of presheaves. -/
structure PshHom {C : SmallCat} (X Y : Psh C) where
  app : ∀ c : C.Ob, X.obj c → Y.obj c
  nat : ∀ {c d : C.Ob} (f : C.Hom c d) (x : X.obj d),
    app c (X.map f x) = Y.map f (app d x)

/-- Identity morphism of presheaves. -/
def pshId {C : SmallCat} (X : Psh C) : PshHom X X where
  app := fun _ x => x
  nat := fun _ _ => rfl

/-- Composition of presheaf morphisms. -/
def pshComp {C : SmallCat} {X Y Z : Psh C} (g : PshHom Y Z) (f : PshHom X Y) : PshHom X Z where
  app := fun c x => g.app c (f.app c x)
  nat := fun h x => by rw [f.nat, g.nat]

/-- An isomorphism of presheaves. -/
structure PshIso {C : SmallCat} (X Y : Psh C) where
  hom : PshHom X Y
  inv : PshHom Y X
  inv_hom : pshComp inv hom = pshId X
  hom_inv : pshComp hom inv = pshId Y

/-- A presheaf morphism is a regular epimorphism (pointwise surjective). -/
def IsPointwiseSurj {C : SmallCat} {X Y : Psh C} (p : PshHom X Y) : Prop :=
  ∀ (c : C.Ob) (y : Y.obj c), ∃ x : X.obj c, p.app c x = y

/-- A presheaf `G` is regular projective if every morphism out of `G` lifts along pointwise
surjections. -/
def IsRegularProjective {C : SmallCat} (G : Psh C) : Prop :=
  ∀ {X Y : Psh C} (p : PshHom X Y), IsPointwiseSurj p →
    ∀ f : PshHom G Y, ∃ g : PshHom G X, pshComp p g = f

/-- A presheaf `G` is a generator (separator) in `Psh C`. -/
def IsGenerator {C : SmallCat} (G : Psh C) : Prop :=
  ∀ {X Y : Psh C} (f g : PshHom X Y),
    (∀ k : PshHom G X, pshComp f k = pshComp g k) → f = g

/-- The coproduct of all representable presheaves `∐_{c ∈ C} y(c)`. -/
def coprodRep (C : SmallCat) : Psh C where
  obj := fun d => Σ c : C.Ob, C.Hom d c
  map := fun f ⟨c, g⟩ => ⟨c, C.comp g f⟩
  map_id := fun _ ⟨_, g⟩ => by simp only [C.comp_id]
  map_comp := fun _ _ ⟨_, _⟩ => by simp only [C.comp_assoc]

/-- A directed (filtered) poset indexing directed colimits. -/
structure DirectedPoset where
  I : Type
  le : I → I → Prop
  refl : ∀ i : I, le i i
  trans : ∀ {i j k : I}, le i j → le j k → le i k
  nonempty : Nonempty I
  directed : ∀ i j : I, ∃ k : I, le i k ∧ le j k

/-- A directed diagram of presheaves indexed by `I`. -/
structure DirDiag (I : DirectedPoset) (C : SmallCat) where
  obj : I.I → Psh C
  map : ∀ {i j : I.I}, I.le i j → PshHom (obj i) (obj j)
  map_refl : ∀ i : I.I, map (I.refl i) = pshId (obj i)
  map_trans : ∀ {i j k : I.I} (hij : I.le i j) (hjk : I.le j k),
    map (I.trans hij hjk) = pshComp (map hjk) (map hij)

/-- A natural transformation between directed diagrams of presheaves. -/
structure DirDiagHom {I : DirectedPoset} {C : SmallCat} (D₁ D₂ : DirDiag I C) where
  app : ∀ i : I.I, PshHom (D₁.obj i) (D₂.obj i)
  nat : ∀ {i j : I.I} (h : I.le i j),
    pshComp (app j) (D₁.map h) = pshComp (D₂.map h) (app i)

/-- Equivalence relation generating the pointwise directed colimit at object `c`. -/
def DirColimRel {I : DirectedPoset} {C : SmallCat} (D : DirDiag I C) (c : C.Ob)
    (a b : Σ i : I.I, (D.obj i).obj c) : Prop :=
  ∃ (k : I.I) (hi : I.le a.1 k) (hj : I.le b.1 k),
    (D.map hi).app c a.2 = (D.map hj).app c b.2

/-- Pointwise directed colimit of a directed diagram of presheaves. -/
def dirColim {I : DirectedPoset} {C : SmallCat} (D : DirDiag I C) : Psh C where
  obj := fun c => Quot (DirColimRel D c)
  map := fun {c d} f =>
    Quot.lift (fun a => Quot.mk (DirColimRel D c) ⟨a.1, (D.obj a.1).map f a.2⟩)
      (fun a b ⟨k, hi, hj, heq⟩ => Quot.sound ⟨k, hi, hj, by
        rw [(D.map hi).nat, (D.map hj).nat, heq]⟩)
  map_id := fun c x => by
    induction x using Quot.ind with | _ a =>
    change Quot.mk (DirColimRel D c) ⟨a.1, (D.obj a.1).map (C.id c) a.2⟩ =
      Quot.mk (DirColimRel D c) a
    rw [(D.obj a.1).map_id]
  map_comp := fun g f x => by
    induction x using Quot.ind with | _ a =>
    change Quot.mk (DirColimRel D _) ⟨a.1, (D.obj a.1).map (C.comp g f) a.2⟩ =
      Quot.mk (DirColimRel D _) ⟨a.1, (D.obj a.1).map f ((D.obj a.1).map g a.2)⟩
    rw [(D.obj a.1).map_comp]

/-- Canonical cocone inclusion `D.obj i → dirColim D`. -/
def dirColimIn {I : DirectedPoset} {C : SmallCat} (D : DirDiag I C) (i : I.I) :
    PshHom (D.obj i) (dirColim D) where
  app := fun c x => Quot.mk (DirColimRel D c) ⟨i, x⟩
  nat := fun _ _ => rfl

/-- Induced morphism on directed colimits from a morphism of directed diagrams. -/
def dirColimMap {I : DirectedPoset} {C : SmallCat} {D₁ D₂ : DirDiag I C}
    (α : DirDiagHom D₁ D₂) : PshHom (dirColim D₁) (dirColim D₂) where
  app := fun c =>
    Quot.lift (fun a => Quot.mk (DirColimRel D₂ c) ⟨a.1, (α.app a.1).app c a.2⟩)
      (fun a b ⟨k, hi, hj, heq⟩ => Quot.sound ⟨k, hi, hj, by
        have h1 := congrArg (fun φ : PshHom _ _ => φ.app c a.2) (α.nat hi)
        have h2 := congrArg (fun φ : PshHom _ _ => φ.app c b.2) (α.nat hj)
        exact h1.symm.trans ((congrArg ((α.app k).app c) heq).trans h2)⟩)
  nat := fun f x => by
    induction x using Quot.ind with | _ a =>
    change Quot.mk (DirColimRel D₂ _) ⟨a.1, (α.app a.1).app _ ((D₁.obj a.1).map f a.2)⟩ =
      Quot.mk (DirColimRel D₂ _) ⟨a.1, (D₂.obj a.1).map f ((α.app a.1).app _ a.2)⟩
    rw [(α.app a.1).nat]

/-- Terminal presheaf. -/
def pshTerminal (C : SmallCat) : Psh C where
  obj := fun _ => PUnit
  map := fun _ _ => PUnit.unit
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Constant terminal directed diagram. -/
def terminalDiag (I : DirectedPoset) (C : SmallCat) : DirDiag I C where
  obj := fun _ => pshTerminal C
  map := fun _ => pshId (pshTerminal C)
  map_refl := fun _ => rfl
  map_trans := fun _ _ => rfl

/-- Binary product of presheaves. -/
def pshProd {C : SmallCat} (X Y : Psh C) : Psh C where
  obj := fun c => X.obj c × Y.obj c
  map := fun f p => (X.map f p.1, Y.map f p.2)
  map_id := fun c p => by simp only [X.map_id, Y.map_id]
  map_comp := fun g f p => by simp only [X.map_comp, Y.map_comp]

/-- Levelwise product of two directed diagrams of presheaves. -/
def prodDiag {I : DirectedPoset} {C : SmallCat} (D₁ D₂ : DirDiag I C) : DirDiag I C where
  obj := fun i => pshProd (D₁.obj i) (D₂.obj i)
  map := fun h =>
    { app := fun c p => ((D₁.map h).app c p.1, (D₂.map h).app c p.2)
      nat := fun f p => Prod.ext ((D₁.map h).nat f p.1) ((D₂.map h).nat f p.2) }
  map_refl := fun i => by
    congr; funext c p; exact
    Prod.ext
      (congrArg (fun φ : PshHom _ _ => φ.app c p.1) (D₁.map_refl i))
      (congrArg (fun φ : PshHom _ _ => φ.app c p.2) (D₂.map_refl i))
  map_trans := fun hij hjk => by
    congr; funext c p; exact
    Prod.ext
      (congrArg (fun φ : PshHom _ _ => φ.app c p.1) (D₁.map_trans hij hjk))
      (congrArg (fun φ : PshHom _ _ => φ.app c p.2) (D₂.map_trans hij hjk))

/-- Equalizer of a parallel pair of presheaf morphisms. -/
def pshEq {C : SmallCat} {X Y : Psh C} (f g : PshHom X Y) : Psh C where
  obj := fun c => { x : X.obj c // f.app c x = g.app c x }
  map := fun h x => ⟨X.map h x.1, by rw [f.nat, g.nat, x.2]⟩
  map_id := fun c x => Subtype.ext (X.map_id c x.1)
  map_comp := fun k h x => Subtype.ext (X.map_comp k h x.1)

/-- Levelwise equalizer of a parallel pair of directed diagram morphisms. -/
def eqDiag {I : DirectedPoset} {C : SmallCat} {D₁ D₂ : DirDiag I C}
    (α β : DirDiagHom D₁ D₂) : DirDiag I C where
  obj := fun i => pshEq (α.app i) (β.app i)
  map := fun {i j} h =>
    { app := fun c x => ⟨(D₁.map h).app c x.1, by
        have hα := congrArg (fun φ : PshHom _ _ => φ.app c x.1) (α.nat h)
        have hβ := congrArg (fun φ : PshHom _ _ => φ.app c x.1) (β.nat h)
        exact hα.trans ((congrArg ((D₂.map h).app c) x.2).trans hβ.symm)⟩
      nat := fun f x => Subtype.ext ((D₁.map h).nat f x.1) }
  map_refl := fun i => by
    congr; funext c x; exact
    Subtype.ext (congrArg (fun φ : PshHom _ _ => φ.app c x.1) (D₁.map_refl i))
  map_trans := fun hij hjk => by
    congr; funext c x; exact
    Subtype.ext (congrArg (fun φ : PshHom _ _ => φ.app c x.1) (D₁.map_trans hij hjk))

/-- Directed colimits commute with finite limits (terminal, binary products, and equalizers)
in `Psh C`. -/
def FilteredCommutesWithFinLim (C : SmallCat) (I : DirectedPoset) : Prop :=
  Nonempty (PshIso (dirColim (terminalDiag I C)) (pshTerminal C)) ∧
  (∀ D₁ D₂ : DirDiag I C,
    Nonempty (PshIso (dirColim (prodDiag D₁ D₂)) (pshProd (dirColim D₁) (dirColim D₂)))) ∧
  (∀ {D₁ D₂ : DirDiag I C} (α β : DirDiagHom D₁ D₂),
    Nonempty (PshIso (dirColim (eqDiag α β)) (pshEq (dirColimMap α) (dirColimMap β))))

/-- A presheaf `K` is compact (finitely presentable) if every morphism from `K` into a
directed colimit factors through some stage of the diagram. -/
def IsCompact {C : SmallCat} (K : Psh C) : Prop :=
  ∀ (I : DirectedPoset) (D : DirDiag I C) (f : PshHom K (dirColim D)),
    ∃ (i : I.I) (g : PshHom K (D.obj i)), pshComp (dirColimIn D i) g = f

/-- The simplex category `Δ` of non-empty finite ordinals `[n] = Fin (n + 1)` and monotone maps. -/
def SimplexCat : SmallCat where
  Ob := Nat
  Hom := fun m n => { f : Fin (m + 1) → Fin (n + 1) // ∀ i j, i ≤ j → f i ≤ f j }
  id := fun _ => ⟨fun i => i, fun _ _ h => h⟩
  comp := fun g f => ⟨fun i => g.1 (f.1 i), fun _ _ h => g.2 _ _ (f.2 _ _ h)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Main theorem for MathOverflow #434896:
1. The category of simplicial sets `Psh SimplexCat` has a regular projective generator
   `coprodRep SimplexCat` (so `Hom(coprodRep SimplexCat, -) : sSet → Set` is monadic),
   yet no compact object in `Psh SimplexCat` is a generator (so it is not finitary monadic).
2. In every presheaf category `Psh C` (in particular `Psh SimplexCat`), directed (filtered)
   colimits commute with all finite limits (terminal objects, binary products, and equalizers).
3. For every small category `C`, `coprodRep C` is a generator in `Psh C` if and only if `C`
   is strongly connected.
4. Contrast (non-strongly-connected): there exists a small category `C` that is not strongly
   connected and whose `coprodRep C` is not a generator.
5. Contrast (finitary): there exists a small category `C` admitting a compact regular
   projective generator `K`. -/
theorem main :
    (IsStronglyConnected SimplexCat ∧
      IsGenerator (coprodRep SimplexCat) ∧
      IsRegularProjective (coprodRep SimplexCat) ∧
      ∀ K : Psh SimplexCat, IsCompact K → ¬ IsGenerator K) ∧
    (∀ (C : SmallCat) (I : DirectedPoset), FilteredCommutesWithFinLim C I) ∧
    (∀ C : SmallCat, IsGenerator (coprodRep C) ↔ IsStronglyConnected C) ∧
    (∃ C : SmallCat, ¬ IsStronglyConnected C ∧ ¬ IsGenerator (coprodRep C)) ∧
    (∃ (C : SmallCat) (K : Psh C), IsCompact K ∧ IsGenerator K ∧ IsRegularProjective K) := by
  sorry

end OMA.S_mo_434896

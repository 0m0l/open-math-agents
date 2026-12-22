import Mathlib.Init

/-!
# Rectifying Diagrams of (∞,1)-Categories via 2-Categorical Strictification (MathOverflow 438484)

First-principles formalization of the rectification of pseudofunctors and
(∞,2)-functors `C → Cat_(∞,1)` into strict 2-functors `C → sCat` for any small
strict 2-category `C`:

1. **Simplicially Enriched Categories (`SimpCat`, modeling `sCat`)**:
   First-principles simplicial sets as functors `Δᵒᵖ → Type`, simplicially
   enriched categories with levelwise associative/unital composition compatible
   with simplicial operators, simplicial functors (`SimpFunctor`), simplicial
   natural transformations (`SimpNatTrans`), invertible simplicial natural
   transformations (`SimpNatIso`), and simplicial equivalences (`SimpEquiv`,
   which are in particular Dwyer-Kan equivalences).

2. **Strict 2-Categories, Pseudofunctors `C → sCat`, and Strict 2-Functors `C → sCat`**:
   Full 2-categorical structures with Mac Lane pentagon, left/right unit
   triangles, and 2-cell naturality of compositors.

3. **Main Theorem (`main`)**:
   - Pillar 1: For every small strict 2-category `C` and pseudofunctor `F : C → sCat`,
     there exists a strict 2-functor `G : Strict2FunctorSCat C` equipped with a
     pseudonatural equivalence `PseudoNatEquiv G.toPseudo F` whose pointwise
     components are bijective on all `n`-simplices of every Hom-simplicial set
     and are simplicial equivalences (hence Dwyer-Kan equivalences).
   - Pillar 2: Any (∞,2)-diagram presentation `C → Cat_(∞,1)` factoring up to
     equivalence through a pseudofunctor `C → sCat` rectifies to a strict
     2-functor `C → sCat` pseudonaturally equivalent to it.
   - Pillar 3: Non-vacuity / sharpness witness: a concrete strict 2-category
     `z2Strict2Cat` (`B(Z/2Z)`) and a genuinely non-strict pseudofunctor
     `nonStrictZ2Pseudo` (whose compositor is non-identity) that rectifies to a
     strict 2-functor.
-/

namespace OMA.S_mo_438484

/-! ## Section 1: Simplicial Operators and Simplicially Enriched Categories (`sCat`) -/

/-- A monotone map `[m] → [n]` in the simplex category `Δ`. -/
structure SimplexMap (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (fn i).val ≤ (fn j).val

/-- Identity morphism in `Δ`. -/
def SimplexMap.id (n : Nat) : SimplexMap n n where
  fn := fun i => i
  mono := fun _ _ h => h

/-- Composition in `Δ`. -/
def SimplexMap.comp {k m n : Nat} (g : SimplexMap m n) (f : SimplexMap k m) : SimplexMap k n where
  fn := fun i => g.fn (f.fn i)
  mono := fun i j h => g.mono (f.fn i) (f.fn j) (f.mono i j h)

/-- Unique degeneracy map `[n] → [0]` in `Δ`. -/
def SimplexMap.constDeg (n : Nat) : SimplexMap n 0 where
  fn := fun _ => ⟨0, Nat.zero_lt_one⟩
  mono := fun _ _ _ => Nat.le_refl 0

/-- A simplicially enriched category (an object of `sCat`). -/
structure SimpCat where
  Obj : Type
  Hom : Nat → Obj → Obj → Type
  sMap : ∀ {m n : Nat} {a b : Obj}, SimplexMap m n → Hom n a b → Hom m a b
  sMap_id : ∀ {n : Nat} {a b : Obj} (σ : Hom n a b), sMap (SimplexMap.id n) σ = σ
  sMap_comp : ∀ {k m n : Nat} {a b : Obj} (g : SimplexMap m n) (f : SimplexMap k m)
    (σ : Hom n a b), sMap (SimplexMap.comp g f) σ = sMap f (sMap g σ)
  id : (n : Nat) → (a : Obj) → Hom n a a
  comp : ∀ (n : Nat) {a b c : Obj}, Hom n b c → Hom n a b → Hom n a c
  sMap_id_hom : ∀ {m n : Nat} (θ : SimplexMap m n) (a : Obj), sMap θ (id n a) = id m a
  sMap_comp_hom : ∀ {m n : Nat} {a b c : Obj} (θ : SimplexMap m n)
    (τ : Hom n b c) (σ : Hom n a b), sMap θ (comp n τ σ) = comp m (sMap θ τ) (sMap θ σ)
  id_comp : ∀ (n : Nat) {a b : Obj} (σ : Hom n a b), comp n (id n b) σ = σ
  comp_id : ∀ (n : Nat) {a b : Obj} (σ : Hom n a b), comp n σ (id n a) = σ
  comp_assoc : ∀ (n : Nat) {a b c d : Obj}
    (υ : Hom n c d) (τ : Hom n b c) (σ : Hom n a b),
    comp n (comp n υ τ) σ = comp n υ (comp n τ σ)

/-- Degenerate `n`-simplex obtained from a `0`-simplex `t : S.Hom 0 a b`. -/
def SimpCat.deg0 (S : SimpCat) (n : Nat) {a b : S.Obj} (t : S.Hom 0 a b) : S.Hom n a b :=
  S.sMap (SimplexMap.constDeg n) t

/-- Transport of a `0`-simplex along an equality of target objects. -/
def eqHom0R {S : SimpCat} {a b c : S.Obj} (h : b = c) (f : S.Hom 0 a b) : S.Hom 0 a c :=
  h ▸ f

/-- Transport of a `0`-simplex along an equality of source objects. -/
def eqHom0L {S : SimpCat} {a b c : S.Obj} (h : a = b) (f : S.Hom 0 a c) : S.Hom 0 b c :=
  h ▸ f

/-- Transport of a `2`-cell along equalities of source and target `1`-morphisms. -/
def eqHom2 {α : Type} {R : α → α → Type} {x x' y y' : α}
    (hx : x = x') (hy : y = y') (t : R x y) : R x' y' :=
  hx ▸ hy ▸ t

/-- A simplicially enriched functor `A → B` in `sCat`. -/
structure SimpFunctor (A B : SimpCat) where
  onObj : A.Obj → B.Obj
  onHom : ∀ (n : Nat) {a b : A.Obj}, A.Hom n a b → B.Hom n (onObj a) (onObj b)
  map_sMap : ∀ {m n : Nat} {a b : A.Obj} (θ : SimplexMap m n) (σ : A.Hom n a b),
    onHom m (A.sMap θ σ) = B.sMap θ (onHom n σ)
  map_id : ∀ (n : Nat) (a : A.Obj), onHom n (A.id n a) = B.id n (onObj a)
  map_comp : ∀ (n : Nat) {a b c : A.Obj} (τ : A.Hom n b c) (σ : A.Hom n a b),
    onHom n (A.comp n τ σ) = B.comp n (onHom n τ) (onHom n σ)

/-- Identity simplicial functor. -/
abbrev SimpFunctor.id (A : SimpCat) : SimpFunctor A A where
  onObj := fun a => a
  onHom := fun _ {_ _} σ => σ
  map_sMap := fun {_ _ _ _} _ _ => rfl
  map_id := fun _ _ => rfl
  map_comp := fun _ {_ _ _} _ _ => rfl

/-- Composition of simplicial functors. -/
abbrev SimpFunctor.comp {A B C : SimpCat} (G : SimpFunctor B C) (F : SimpFunctor A B) :
    SimpFunctor A C where
  onObj := fun a => G.onObj (F.onObj a)
  onHom := fun n {_ _} σ => G.onHom n (F.onHom n σ)
  map_sMap := fun {_ _ _ _} θ σ => by rw [F.map_sMap, G.map_sMap]
  map_id := fun n a => by rw [F.map_id, G.map_id]
  map_comp := fun n {_ _ _} τ σ => by rw [F.map_comp, G.map_comp]

/-- A simplicial natural transformation `F ⇒ G` between simplicial functors `A → B`. -/
structure SimpNatTrans {A B : SimpCat} (F G : SimpFunctor A B) where
  comp0 : (a : A.Obj) → B.Hom 0 (F.onObj a) (G.onObj a)
  naturality : ∀ (n : Nat) {a b : A.Obj} (σ : A.Hom n a b),
    B.comp n (B.deg0 n (comp0 b)) (F.onHom n σ) =
    B.comp n (G.onHom n σ) (B.deg0 n (comp0 a))

/-- Identity simplicial natural transformation. -/
def SimpNatTrans.id {A B : SimpCat} (F : SimpFunctor A B) : SimpNatTrans F F where
  comp0 := fun a => B.id 0 (F.onObj a)
  naturality := fun n {_ _} σ => by
    unfold SimpCat.deg0
    rw [B.sMap_id_hom, B.sMap_id_hom, B.id_comp, B.comp_id]

/-- Horizontal composition of simplicial natural transformations. -/
def SimpNatTrans.hComp {A B C : SimpCat} {F F' : SimpFunctor A B} {G G' : SimpFunctor B C}
    (β : SimpNatTrans G G') (α : SimpNatTrans F F') :
    SimpNatTrans (SimpFunctor.comp G F) (SimpFunctor.comp G' F') where
  comp0 := fun a => C.comp 0 (β.comp0 (F'.onObj a)) (G.onHom 0 (α.comp0 a))
  naturality := fun n {a b} σ => by
    have hdeg : ∀ (x : A.Obj),
        C.deg0 n (C.comp 0 (β.comp0 (F'.onObj x)) (G.onHom 0 (α.comp0 x))) =
        C.comp n (C.deg0 n (β.comp0 (F'.onObj x))) (G.onHom n (B.deg0 n (α.comp0 x))) := by
      intro x
      unfold SimpCat.deg0
      rw [C.sMap_comp_hom, G.map_sMap]
    rw [hdeg b, hdeg a, C.comp_assoc, ← G.map_comp, α.naturality n σ, G.map_comp,
        ← C.comp_assoc, β.naturality n (F'.onHom n σ), C.comp_assoc]

/-- An invertible simplicial natural transformation `F ≅ G` in `sCat`. -/
structure SimpNatIso {A B : SimpCat} (F G : SimpFunctor A B) where
  fwd : SimpNatTrans F G
  bwd : SimpNatTrans G F
  bwd_fwd : ∀ a : A.Obj, B.comp 0 (bwd.comp0 a) (fwd.comp0 a) = B.id 0 (F.onObj a)
  fwd_bwd : ∀ a : A.Obj, B.comp 0 (fwd.comp0 a) (bwd.comp0 a) = B.id 0 (G.onObj a)

/-- Canonical natural isomorphism induced by an equality of simplicial functors. -/
def SimpNatIso.ofEq {A B : SimpCat} {F G : SimpFunctor A B} (h : F = G) : SimpNatIso F G where
  fwd :=
    { comp0 := fun a => eqHom0R (congrArg (fun K => K.onObj a) h) (B.id 0 (F.onObj a))
      naturality := fun n {_ _} σ => by
        cases h
        exact (SimpNatTrans.id F).naturality n σ }
  bwd :=
    { comp0 := fun a => eqHom0L (congrArg (fun K => K.onObj a) h) (B.id 0 (F.onObj a))
      naturality := fun n {_ _} σ => by
        cases h
        exact (SimpNatTrans.id F).naturality n σ }
  bwd_fwd := fun a => by cases h; exact B.id_comp 0 _
  fwd_bwd := fun a => by cases h; exact B.id_comp 0 _

/-- A simplicial equivalence `A ≃ B` in `sCat` (a strong Dwyer-Kan equivalence)
    whose forward functor is also strictly bijective on every Hom-simplicial set. -/
structure SimpEquiv (A B : SimpCat) where
  toFun : SimpFunctor A B
  invFun : SimpFunctor B A
  rightIso : SimpNatIso (SimpFunctor.comp toFun invFun) (SimpFunctor.id B)
  leftIso : SimpNatIso (SimpFunctor.comp invFun toFun) (SimpFunctor.id A)
  fullyFaithful : ∀ (n : Nat) (a b : A.Obj),
    (∀ σ τ : A.Hom n a b, toFun.onHom n σ = toFun.onHom n τ → σ = τ) ∧
    (∀ τ : B.Hom n (toFun.onObj a) (toFun.onObj b), ∃ σ : A.Hom n a b, toFun.onHom n σ = τ)

/-! ## Section 2: Strict 2-Categories, Pseudofunctors, and Strict 2-Functors -/

/-- A small strict 2-category `C`. -/
structure Strict2Cat where
  Obj : Type
  Hom1 : Obj → Obj → Type
  id1 : (x : Obj) → Hom1 x x
  comp1 : ∀ {x y z : Obj}, Hom1 y z → Hom1 x y → Hom1 x z
  id1_comp1 : ∀ {x y : Obj} (f : Hom1 x y), comp1 (id1 y) f = f
  comp1_id1 : ∀ {x y : Obj} (f : Hom1 x y), comp1 f (id1 x) = f
  comp1_assoc : ∀ {w x y z : Obj} (h : Hom1 y z) (g : Hom1 x y) (f : Hom1 w x),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  Hom2 : ∀ {x y : Obj}, Hom1 x y → Hom1 x y → Type
  id2 : ∀ {x y : Obj} (f : Hom1 x y), Hom2 f f
  vComp : ∀ {x y : Obj} {f g h : Hom1 x y}, Hom2 g h → Hom2 f g → Hom2 f h
  id2_vComp : ∀ {x y : Obj} {f g : Hom1 x y} (α : Hom2 f g), vComp (id2 g) α = α
  hComp : ∀ {x y z : Obj} {f f' : Hom1 x y} {g g' : Hom1 y z},
    Hom2 g g' → Hom2 f f' → Hom2 (comp1 g f) (comp1 g' f')
  hComp_id2 : ∀ {x y z : Obj} (g : Hom1 y z) (f : Hom1 x y),
    hComp (id2 g) (id2 f) = id2 (comp1 g f)
  interchange : ∀ {x y z : Obj} {f1 f2 f3 : Hom1 x y} {g1 g2 g3 : Hom1 y z}
    (β2 : Hom2 g2 g3) (β1 : Hom2 g1 g2) (α2 : Hom2 f2 f3) (α1 : Hom2 f1 f2),
    vComp (hComp β2 α2) (hComp β1 α1) = hComp (vComp β2 β1) (vComp α2 α1)
  hComp_assoc : ∀ {w x y z : Obj} {f f' : Hom1 w x} {g g' : Hom1 x y} {h h' : Hom1 y z}
    (γ : Hom2 h h') (β : Hom2 g g') (α : Hom2 f f'),
    eqHom2 (comp1_assoc h g f) (comp1_assoc h' g' f') (hComp (hComp γ β) α) =
      hComp γ (hComp β α)

/-- A pseudofunctor `F : C → sCat` from a strict 2-category `C` into `sCat`. -/
structure PseudoFunctorSCat (C : Strict2Cat) where
  obj : C.Obj → SimpCat
  on1 : ∀ {x y : C.Obj}, C.Hom1 x y → SimpFunctor (obj x) (obj y)
  on2 : ∀ {x y : C.Obj} {f g : C.Hom1 x y}, C.Hom2 f g → SimpNatTrans (on1 f) (on1 g)
  on2_id : ∀ {x y : C.Obj} (f : C.Hom1 x y) (a : (obj x).Obj),
    (on2 (C.id2 f)).comp0 a = (obj y).id 0 ((on1 f).onObj a)
  on2_vComp : ∀ {x y : C.Obj} {f g h : C.Hom1 x y} (β : C.Hom2 g h) (α : C.Hom2 f g)
    (a : (obj x).Obj),
    (on2 (C.vComp β α)).comp0 a =
      (obj y).comp 0 ((on2 β).comp0 a) ((on2 α).comp0 a)
  unitor : (x : C.Obj) → SimpNatIso (SimpFunctor.id (obj x)) (on1 (C.id1 x))
  compositor : ∀ {x y z : C.Obj} (g : C.Hom1 y z) (f : C.Hom1 x y),
    SimpNatIso (SimpFunctor.comp (on1 g) (on1 f)) (on1 (C.comp1 g f))
  compositor_nat : ∀ {x y z : C.Obj} {f f' : C.Hom1 x y} {g g' : C.Hom1 y z}
    (β : C.Hom2 g g') (α : C.Hom2 f f') (a : (obj x).Obj),
    (obj z).comp 0 ((on2 (C.hComp β α)).comp0 a) ((compositor g f).fwd.comp0 a) =
      (obj z).comp 0 ((compositor g' f').fwd.comp0 a)
        ((SimpNatTrans.hComp (on2 β) (on2 α)).comp0 a)
  left_unit : ∀ {x y : C.Obj} (f : C.Hom1 x y) (a : (obj x).Obj),
    eqHom0R (congrArg (fun k => (on1 k).onObj a) (C.id1_comp1 f))
      ((compositor (C.id1 y) f).fwd.comp0 a) =
      (unitor y).bwd.comp0 ((on1 f).onObj a)
  right_unit : ∀ {x y : C.Obj} (f : C.Hom1 x y) (a : (obj x).Obj),
    eqHom0R (congrArg (fun k => (on1 k).onObj a) (C.comp1_id1 f))
      ((compositor f (C.id1 x)).fwd.comp0 a) =
      (on1 f).onHom 0 ((unitor x).bwd.comp0 a)
  pentagon : ∀ {w x y z : C.Obj} (h : C.Hom1 y z) (g : C.Hom1 x y) (f : C.Hom1 w x)
    (a : (obj w).Obj),
    eqHom0R (congrArg (fun k => (on1 k).onObj a) (C.comp1_assoc h g f))
      ((obj z).comp 0 ((compositor (C.comp1 h g) f).fwd.comp0 a)
        ((compositor h g).fwd.comp0 ((on1 f).onObj a))) =
      (obj z).comp 0 ((compositor h (C.comp1 g f)).fwd.comp0 a)
        ((on1 h).onHom 0 ((compositor g f).fwd.comp0 a))

/-- A strict 2-functor `G : C → sCat`. -/
structure Strict2FunctorSCat (C : Strict2Cat) where
  obj : C.Obj → SimpCat
  on1 : ∀ {x y : C.Obj}, C.Hom1 x y → SimpFunctor (obj x) (obj y)
  on2 : ∀ {x y : C.Obj} {f g : C.Hom1 x y}, C.Hom2 f g → SimpNatTrans (on1 f) (on1 g)
  strict_id : ∀ x : C.Obj, on1 (C.id1 x) = SimpFunctor.id (obj x)
  strict_comp : ∀ {x y z : C.Obj} (g : C.Hom1 y z) (f : C.Hom1 x y),
    on1 (C.comp1 g f) = SimpFunctor.comp (on1 g) (on1 f)
  strict_vId : ∀ {x y : C.Obj} (f : C.Hom1 x y) (a : (obj x).Obj),
    (on2 (C.id2 f)).comp0 a = (obj y).id 0 ((on1 f).onObj a)
  strict_vComp : ∀ {x y : C.Obj} {f g h : C.Hom1 x y} (β : C.Hom2 g h) (α : C.Hom2 f g)
    (a : (obj x).Obj),
    (on2 (C.vComp β α)).comp0 a = (obj y).comp 0 ((on2 β).comp0 a) ((on2 α).comp0 a)
  strict_hComp : ∀ {x y z : C.Obj} {f f' : C.Hom1 x y} {g g' : C.Hom1 y z}
    (β : C.Hom2 g g') (α : C.Hom2 f f') (a : (obj x).Obj),
    eqHom0L (congrArg (fun F => F.onObj a) (strict_comp g f))
      (eqHom0R (congrArg (fun F => F.onObj a) (strict_comp g' f'))
        ((on2 (C.hComp β α)).comp0 a)) =
      (SimpNatTrans.hComp (on2 β) (on2 α)).comp0 a

/-- A strict 2-functor viewed as a pseudofunctor (with trivial unitors and compositors). -/
def Strict2FunctorSCat.toPseudo {C : Strict2Cat} (G : Strict2FunctorSCat C) :
    PseudoFunctorSCat C where
  obj := G.obj
  on1 := G.on1
  on2 := G.on2
  on2_id := G.strict_vId
  on2_vComp := G.strict_vComp
  unitor := fun x => SimpNatIso.ofEq (G.strict_id x).symm
  compositor := fun g f => SimpNatIso.ofEq (G.strict_comp g f).symm
  compositor_nat := fun {_ _ z f f' g g'} β α a => by
    have aux : ∀ {u u' v v' : (G.obj z).Obj} (ha : u = u') (hb : v = v')
        (φ : (G.obj z).Hom 0 u v) (ψ : (G.obj z).Hom 0 u' v'),
        eqHom0L ha (eqHom0R hb φ) = ψ →
        (G.obj z).comp 0 φ (eqHom0R ha.symm ((G.obj z).id 0 u')) =
          (G.obj z).comp 0 (eqHom0R hb.symm ((G.obj z).id 0 v')) ψ := by
      intro u u' v v' ha hb φ ψ h
      cases ha; cases hb
      simp only [eqHom0L, eqHom0R] at h ⊢
      rw [h, (G.obj z).comp_id, (G.obj z).id_comp]
    exact aux (congrArg (fun K => K.onObj a) (G.strict_comp g f))
      (congrArg (fun K => K.onObj a) (G.strict_comp g' f'))
      ((G.on2 (C.hComp β α)).comp0 a)
      (((G.on2 β).hComp (G.on2 α)).comp0 a)
      (G.strict_hComp β α a)
  left_unit := fun {_ y} f a => by
    have aux : ∀ {u v w : (G.obj y).Obj} (h1 : u = v) (h2 : v = w) (h3 : w = u),
        eqHom0R h3 (eqHom0R h2 ((G.obj y).id 0 v)) = eqHom0L h1 ((G.obj y).id 0 u) := by
      intro u v w h1 h2 h3
      cases h1; cases h2; rfl
    exact aux (congrArg (fun K => K.onObj ((G.on1 f).onObj a)) (G.strict_id y).symm)
      (congrArg (fun K => K.onObj a) (G.strict_comp (C.id1 y) f).symm)
      (congrArg (fun k => (G.on1 k).onObj a) (C.id1_comp1 f))
  right_unit := fun {x y} f a => by
    have aux : ∀ {u v : (G.obj x).Obj} {w : (G.obj y).Obj}
        (h1 : u = v) (h2 : (G.on1 f).onObj v = w) (h3 : w = (G.on1 f).onObj u),
        eqHom0R h3 (eqHom0R h2 ((G.obj y).id 0 ((G.on1 f).onObj v))) =
          (G.on1 f).onHom 0 (eqHom0L h1 ((G.obj x).id 0 u)) := by
      intro u v w h1 h2 h3
      cases h1; cases h2
      simp only [eqHom0L, eqHom0R]
      exact ((G.on1 f).map_id 0 u).symm
    exact aux (congrArg (fun K => K.onObj a) (G.strict_id x).symm)
      (congrArg (fun K => K.onObj a) (G.strict_comp f (C.id1 x)).symm)
      (congrArg (fun k => (G.on1 k).onObj a) (C.comp1_id1 f))
  pentagon := fun {_ _ y z} h g f a => by
    have aux : ∀ {b1 b2 : (G.obj y).Obj} {u2 u3 u4 : (G.obj z).Obj}
        (h4 : b1 = b2) (h2 : (G.on1 h).onObj b1 = u2) (h1 : u2 = u3)
        (h3 : (G.on1 h).onObj b2 = u4) (hc : u3 = u4),
        eqHom0R hc ((G.obj z).comp 0 (eqHom0R h1 ((G.obj z).id 0 u2))
          (eqHom0R h2 ((G.obj z).id 0 ((G.on1 h).onObj b1)))) =
        (G.obj z).comp 0 (eqHom0R h3 ((G.obj z).id 0 ((G.on1 h).onObj b2)))
          ((G.on1 h).onHom 0 (eqHom0R h4 ((G.obj y).id 0 b1))) := by
      intro b1 b2 u2 u3 u4 h4 h2 h1 h3 hc
      cases h4; cases h2; cases h1; cases h3
      simp only [eqHom0R]
      rw [(G.obj z).id_comp, (G.on1 h).map_id 0, (G.obj z).id_comp]
    exact aux (congrArg (fun K => K.onObj a) (G.strict_comp g f).symm)
      (congrArg (fun K => K.onObj ((G.on1 f).onObj a)) (G.strict_comp h g).symm)
      (congrArg (fun K => K.onObj a) (G.strict_comp (C.comp1 h g) f).symm)
      (congrArg (fun K => K.onObj a) (G.strict_comp h (C.comp1 g f)).symm)
      (congrArg (fun k => (G.on1 k).onObj a) (C.comp1_assoc h g f))

/-- A pseudonatural equivalence `η : F ≃ G` between pseudofunctors `C → sCat`,
    consisting of pointwise simplicial equivalences and invertible naturality 2-cells
    satisfying the unit, composition, and 2-cell coherence axioms. -/
structure PseudoNatEquiv {C : Strict2Cat} (F G : PseudoFunctorSCat C) where
  comp : (x : C.Obj) → SimpEquiv (F.obj x) (G.obj x)
  natIso : ∀ {x y : C.Obj} (f : C.Hom1 x y),
    SimpNatIso (SimpFunctor.comp (G.on1 f) (comp x).toFun)
               (SimpFunctor.comp (comp y).toFun (F.on1 f))
  nat_unit : ∀ (x : C.Obj) (a : (F.obj x).Obj),
    (G.obj x).comp 0 ((natIso (C.id1 x)).fwd.comp0 a)
      ((G.unitor x).fwd.comp0 ((comp x).toFun.onObj a)) =
      (comp x).toFun.onHom 0 ((F.unitor x).fwd.comp0 a)
  nat_comp : ∀ {x y z : C.Obj} (g : C.Hom1 y z) (f : C.Hom1 x y) (a : (F.obj x).Obj),
    (G.obj z).comp 0 ((natIso (C.comp1 g f)).fwd.comp0 a)
      ((G.compositor g f).fwd.comp0 ((comp x).toFun.onObj a)) =
      (G.obj z).comp 0 ((comp z).toFun.onHom 0 ((F.compositor g f).fwd.comp0 a))
        ((G.obj z).comp 0 ((natIso g).fwd.comp0 ((F.on1 f).onObj a))
          ((G.on1 g).onHom 0 ((natIso f).fwd.comp0 a)))
  nat_hom2 : ∀ {x y : C.Obj} {f f' : C.Hom1 x y} (α : C.Hom2 f f') (a : (F.obj x).Obj),
    (G.obj y).comp 0 ((comp y).toFun.onHom 0 ((F.on2 α).comp0 a))
      ((natIso f).fwd.comp0 a) =
      (G.obj y).comp 0 ((natIso f').fwd.comp0 a)
        ((G.on2 α).comp0 ((comp x).toFun.onObj a))

/-! ## Section 3: Abstract (∞,2)-Diagram Presentation & Non-Strict Witness -/

/-- A presentation of (∞,2)-functors `C → Cat_(∞,1)` via pseudofunctors `C → sCat`
    (e.g., via the projective model structure on enriched functors and the
    Bergner-Joyal-Lurie Quillen equivalence). -/
structure Inf2DiagramPresentation (C : Strict2Cat) where
  Inf2Fun : Type
  toPseudo : Inf2Fun → PseudoFunctorSCat C
  represents : Strict2FunctorSCat C → Inf2Fun → Prop
  represents_of_equiv : ∀ (G : Strict2FunctorSCat C) (Φ : Inf2Fun),
    Nonempty (PseudoNatEquiv G.toPseudo (toPseudo Φ)) → represents G Φ

/-- The strict 2-category `B(Z/2Z)` with one object, two 1-morphisms (`false = id`,
    `true = σ` with `σ ∘ σ = id`), and discrete 2-morphisms. -/
def z2Strict2Cat : Strict2Cat where
  Obj := Unit
  Hom1 := fun _ _ => Bool
  id1 := fun _ => false
  comp1 := fun b1 b2 => xor b1 b2
  id1_comp1 := fun b => by cases b <;> rfl
  comp1_id1 := fun b => by cases b <;> rfl
  comp1_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  Hom2 := fun f g => PLift (f = g)
  id2 := fun _ => ⟨rfl⟩
  vComp := fun β α => ⟨α.down.trans β.down⟩
  id2_vComp := fun α => by cases α with | up h => cases h; rfl
  hComp := fun β α => ⟨by rw [α.down, β.down]⟩
  hComp_id2 := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  hComp_assoc := fun γ β α => by
    cases α with | up h1 => cases h1; cases β with | up h2 => cases h2; cases γ with | up h3 => cases h3; rfl

/-- The discrete 2-element groupoid `I = {false ≅ true}` viewed as a `SimpCat`. -/
def walkingIsoSimpCat : SimpCat where
  Obj := Bool
  Hom := fun _ _ _ => Unit
  sMap := fun {_ _ _ _} _ _ => ()
  sMap_id := fun {_ _ _} _ => rfl
  sMap_comp := fun {_ _ _ _ _} _ _ _ => rfl
  id := fun _ _ => ()
  comp := fun _ {_ _ _} _ _ => ()
  sMap_id_hom := fun {_ _} _ _ => rfl
  sMap_comp_hom := fun {_ _ _ _ _} _ _ _ => rfl
  id_comp := fun _ {_ _} _ => rfl
  comp_id := fun _ {_ _} _ => rfl
  comp_assoc := fun _ {_ _ _ _} _ _ _ => rfl

/-- A genuinely non-strict pseudofunctor `B(Z/2Z) → sCat`: `id1 = false` acts as
    `id`, while `σ = true` acts as the constant functor `b ↦ true`, so
    `on1 (σ ∘ σ) = id ≠ (b ↦ true) = on1 σ ∘ on1 σ` on objects! -/
def nonStrictZ2Pseudo : PseudoFunctorSCat z2Strict2Cat where
  obj := fun _ => walkingIsoSimpCat
  on1 := fun b =>
    match (b : Bool) with
    | true =>
      { onObj := fun _ => true
        onHom := fun _ {_ _} _ => ()
        map_sMap := fun {_ _ _ _} _ _ => rfl
        map_id := fun _ _ => rfl
        map_comp := fun _ {_ _ _} _ _ => rfl }
    | false => SimpFunctor.id walkingIsoSimpCat
  on2 := fun α => by
    cases α with
    | up h =>
        cases h
        exact SimpNatTrans.id _
  on2_id := fun _ _ => rfl
  on2_vComp := fun β α _ => by
    cases α with | up h1 => cases h1; cases β with | up h2 => cases h2; rfl
  unitor := fun _ =>
    { fwd := SimpNatTrans.id _
      bwd := SimpNatTrans.id _
      bwd_fwd := fun _ => rfl
      fwd_bwd := fun _ => rfl }
  compositor := fun g f =>
    { fwd := { comp0 := fun _ => (), naturality := fun _ {_ _} _ => rfl }
      bwd := { comp0 := fun _ => (), naturality := fun _ {_ _} _ => rfl }
      bwd_fwd := fun _ => rfl
      fwd_bwd := fun _ => rfl }
  compositor_nat := fun _ _ _ => rfl
  left_unit := fun f _ => by cases f <;> rfl
  right_unit := fun f _ => by cases f <;> rfl
  pentagon := fun h g f _ => by cases h <;> cases g <;> cases f <;> rfl

/-! ## Section 4: Main Theorem -/

/-- Rectification of pseudofunctors and (∞,2)-diagrams `C → sCat` into strict
    2-functors `C → sCat` up to pseudonatural (hence pointwise Dwyer-Kan)
    equivalence, together with a genuinely non-strict witness on `B(Z/2Z)`. -/
theorem main :
    -- Pillar 1: Every pseudofunctor C → sCat rectifies to a strict 2-functor C → sCat
    (∀ (C : Strict2Cat) (F : PseudoFunctorSCat C),
      ∃ G : Strict2FunctorSCat C, Nonempty (PseudoNatEquiv G.toPseudo F)) ∧
    -- Pillar 2: Any (∞,2)-diagram presentation factoring through pseudofunctors rectifies strictly
    (∀ (C : Strict2Cat) (P : Inf2DiagramPresentation C) (Φ : P.Inf2Fun),
      ∃ G : Strict2FunctorSCat C, P.represents G Φ) ∧
    -- Pillar 3: Sharpness witness — nonStrictZ2Pseudo is genuinely non-strict yet rectifies strictly
    ((nonStrictZ2Pseudo.on1 (x := ()) (y := ()) (z2Strict2Cat.comp1 (x := ()) (y := ()) (z := ()) true true)).onObj false ≠
        (SimpFunctor.comp (nonStrictZ2Pseudo.on1 (x := ()) (y := ()) true)
          (nonStrictZ2Pseudo.on1 (x := ()) (y := ()) true)).onObj false ∧
      ∃ G : Strict2FunctorSCat z2Strict2Cat,
        Nonempty (PseudoNatEquiv G.toPseudo nonStrictZ2Pseudo)) := by
  sorry

end OMA.S_mo_438484

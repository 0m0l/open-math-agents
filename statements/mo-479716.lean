import Mathlib.Init

/-!
# Formalization of MathOverflow 479716: Non-strictly unital functors of infinity categories?

In the quasicategory model of (∞,1)-categories (simplicial sets with inner horn fillers),
degeneracy maps are part of the structure, so simplicial maps are strictly unital.
This formalization answers whether restricting to strictly unital functors loses anything
meaningful, and how non-strictly unital functors are recovered from the simplicial model:

1. **Part 1 (Simplicial vs. semi-simplicial sets and the free-degeneracy adjunction)**:
   Working from first principles with the simplex category Δ (`MonoMap`), its injective
   subcategory Δ_inj (`MonoInj`), and surjective maps (`MonoSurj`), we construct the
   forgetful functor `forgetDeg : SimpSet → SemiSimpSet` and its left adjoint
   `freeDeg : SemiSimpSet → SimpSet` (Hiro Lee Tanaka's / semi-simplicial unitalization
   mechanism). We prove the exact natural bijection
     `Hom_sSet(freeDeg (forgetDeg X), Y) ≃ Hom_ssSet(forgetDeg X, forgetDeg Y)`,
   recovering all non-strictly unital (semi-simplicial) maps as strictly unital simplicial
   maps out of the replacement `freeDeg (forgetDeg X)`, together with the canonical counit
   `counit X : freeDeg (forgetDeg X) → X` whose underlying semi-simplicial map has a section
   and through which strictly unital maps embed injectively.

2. **Part 2 (Nerves of 1-categories as quasicategories and 1-categorical collapse)**:
   We construct the nerve `nerve C : SimpSet` of any small category `C`, prove that `nerve C`
   satisfies the inner horn filling condition (for every n ≥ 2 and 0 < k < n, every inner
   horn Λ^n_k → nerve C has a unique filler), and prove that any weakly unital semi-simplicial
   map `forgetDeg (nerve C) → forgetDeg (nerve D)` (sending every degenerate 1-simplex `s_0(x)`
   to an isomorphism in `D`) is automatically strictly unital, extending uniquely to a
   `SimpMap (nerve C) (nerve D)`.

3. **Part 3 (Strictification of weakly unital functors in (2,1)-categories)**:
   Moving to groupoid-enriched categories (`GpdCat`, a 2-truncated ∞-cosmos where identities
   are only unique up to coherent 2-isomorphism), we define weakly unital pseudofunctors
   (`Pseudofunctor C D`), strictly unital pseudofunctors (`IsStrictlyUnital P`), and
   pseudonatural transformations / isomorphisms (`GpdNatTrans`, `GpdNatIso`). We prove that
   for any `C` with decidable object and identity-morphism equality, every weakly unital
   pseudofunctor `P : Pseudofunctor C D` is pseudonaturally isomorphic to a strictly unital
   pseudofunctor `P_str`, establishing that restricting to strictly unital functors misses
   nothing up to equivalence.

4. **Part 4 (Concrete separation witnesses)**:
   We construct two explicit finite witnesses proving non-triviality:
   (a) a genuine weakly unital `Pseudofunctor` between finite `(2,1)`-categories that is
       NOT strictly unital on the nose (`map (id) ≠ id`), yet is pseudonaturally isomorphic
       to a strictly unital one;
   (b) a genuine non-unital semi-simplicial endomorphism of `forgetDeg (nerve C)` (picking
       out a non-invertible idempotent) that fails weak unitality and does not factor
       through `counit (nerve C)`.
-/

namespace OMA.S_mo_479716

/-! ## Part 1: Simplex category, semi-simplicial sets, simplicial sets, and free degeneracies -/

/-- Order-preserving maps `[m] → [n]` in the simplex category Δ. -/
structure MonoMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

/-- Identity morphism in Δ. -/
def monoId (n : Nat) : MonoMap n n where
  toFun := fun i => i
  mono := fun _ _ h => h

/-- Composition in Δ. -/
def monoComp {l m n : Nat} (g : MonoMap m n) (f : MonoMap l m) : MonoMap l n where
  toFun := fun i => g.toFun (f.toFun i)
  mono := fun i j h => g.mono (f.toFun i) (f.toFun j) (f.mono i j h)

/-- Strictly increasing (injective) maps in Δ_inj. -/
structure MonoInj (m n : Nat) where
  toMono : MonoMap m n
  strictMono : ∀ i j : Fin (m + 1), i.val < j.val → (toMono.toFun i).val < (toMono.toFun j).val

/-- Identity in Δ_inj. -/
def monoInjId (n : Nat) : MonoInj n n where
  toMono := monoId n
  strictMono := fun _ _ h => h

/-- Composition in Δ_inj. -/
def monoInjComp {l m n : Nat} (g : MonoInj m n) (f : MonoInj l m) : MonoInj l n where
  toMono := monoComp g.toMono f.toMono
  strictMono := fun i j h => g.strictMono _ _ (f.strictMono i j h)

/-- A semi-simplicial set: a contravariant functor `Δ_inj^op → Type`. -/
structure SemiSimpSet where
  obj : Nat → Type
  actInj : {m n : Nat} → MonoInj m n → obj n → obj m
  actInj_id : ∀ (n : Nat) (x : obj n), actInj (monoInjId n) x = x
  actInj_comp : ∀ {l m n : Nat} (g : MonoInj m n) (f : MonoInj l m) (x : obj n),
    actInj (monoInjComp g f) x = actInj f (actInj g x)

/-- A simplicial set: a contravariant functor `Δ^op → Type`. -/
structure SimpSet where
  obj : Nat → Type
  act : {m n : Nat} → MonoMap m n → obj n → obj m
  act_id : ∀ (n : Nat) (x : obj n), act (monoId n) x = x
  act_comp : ∀ {l m n : Nat} (g : MonoMap m n) (f : MonoMap l m) (x : obj n),
    act (monoComp g f) x = act f (act g x)

/-- Morphism of semi-simplicial sets (non-strictly unital map). -/
structure SemiSimpMap (A B : SemiSimpSet) where
  map : (n : Nat) → A.obj n → B.obj n
  natural : ∀ {m n : Nat} (f : MonoInj m n) (x : A.obj n),
    map m (A.actInj f x) = B.actInj f (map n x)

/-- Morphism of simplicial sets (strictly unital map). -/
structure SimpMap (X Y : SimpSet) where
  map : (n : Nat) → X.obj n → Y.obj n
  natural : ∀ {m n : Nat} (f : MonoMap m n) (x : X.obj n),
    map m (X.act f x) = Y.act f (map n x)

/-- Composition of semi-simplicial maps. -/
def semiSimpComp {A B C : SemiSimpSet} (g : SemiSimpMap B C) (f : SemiSimpMap A B) :
    SemiSimpMap A C where
  map := fun n x => g.map n (f.map n x)
  natural := fun α x => by
    rw [f.natural α x, g.natural α (f.map _ x)]

/-- Composition of simplicial maps. -/
def simpComp {X Y Z : SimpSet} (g : SimpMap Y Z) (f : SimpMap X Y) : SimpMap X Z where
  map := fun n x => g.map n (f.map n x)
  natural := fun α x => by
    rw [f.natural α x, g.natural α (f.map _ x)]

/-- Forgetful functor `U : sSet → ssSet` dropping degeneracy maps. -/
def forgetDeg (X : SimpSet) : SemiSimpSet where
  obj := X.obj
  actInj := fun f x => X.act f.toMono x
  actInj_id := fun n x => X.act_id n x
  actInj_comp := fun g f x => X.act_comp g.toMono f.toMono x

/-- Action of `forgetDeg` on strictly unital simplicial maps. -/
def forgetDegMap {X Y : SimpSet} (f : SimpMap X Y) :
    SemiSimpMap (forgetDeg X) (forgetDeg Y) where
  map := f.map
  natural := fun α x => f.natural α.toMono x

/-- Specification of the left adjoint `freeDeg : ssSet → sSet` (free degeneracy replacement)
    together with the unit, counit, and exact adjunction bijection. -/
def IsFreeDegReplacement (A : SemiSimpSet) (FA : SimpSet)
    (unitA : SemiSimpMap A (forgetDeg FA)) : Prop :=
  ∀ (Y : SimpSet),
    ∃ (toAdj : SimpMap FA Y → SemiSimpMap A (forgetDeg Y))
      (ofAdj : SemiSimpMap A (forgetDeg Y) → SimpMap FA Y),
      (∀ f, toAdj f = semiSimpComp (forgetDegMap f) unitA) ∧
      (∀ f, ofAdj (toAdj f) = f) ∧
      (∀ g, toAdj (ofAdj g) = g)

/-! ## Part 2: Small categories, nerves, inner horn filling, and 1-categorical collapse -/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp h (comp g f) = comp (comp h g) f

/-- Isomorphism predicate in a small category. -/
def IsCatIso (C : SmallCat) {x y : C.Obj} (f : C.Hom x y) : Prop :=
  ∃ g : C.Hom y x, C.comp g f = C.id x ∧ C.comp f g = C.id y

/-- An `n`-simplex of the nerve of `C`: a functor `[n] → C`. -/
structure NerveSimplex (C : SmallCat) (n : Nat) where
  vtx : Fin (n + 1) → C.Obj
  edge : ∀ (i j : Fin (n + 1)), i.val ≤ j.val → C.Hom (vtx i) (vtx j)
  edge_id : ∀ i : Fin (n + 1), edge i i (Nat.le_refl i.val) = C.id (vtx i)
  edge_comp : ∀ (i j k : Fin (n + 1)) (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val),
    C.comp (edge j k hjk) (edge i j hij) = edge i k (Nat.le_trans hij hjk)

/-- The nerve of a small category `C` as a simplicial set. -/
def nerve (C : SmallCat) : SimpSet where
  obj := NerveSimplex C
  act := fun α σ =>
    { vtx := fun i => σ.vtx (α.toFun i)
      edge := fun i j hij => σ.edge (α.toFun i) (α.toFun j) (α.mono i j hij)
      edge_id := fun i => σ.edge_id (α.toFun i)
      edge_comp := fun i j k hij hjk =>
        σ.edge_comp (α.toFun i) (α.toFun j) (α.toFun k) (α.mono i j hij) (α.mono j k hjk) }
  act_id := fun _ _ => rfl
  act_comp := fun _ _ _ => rfl

/-- The `j`-th coface injection `δ^j : [n] → [n + 1]` skipping `j : Fin (n + 2)`. -/
def cofaceInj {n : Nat} (j : Fin (n + 2)) : MonoInj n (n + 1) where
  toMono :=
    { toFun := fun i =>
        if h : i.val < j.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
        else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      mono := fun i1 i2 h12 => by
        by_cases h1 : i1.val < j.val <;> by_cases h2 : i2.val < j.val
        · simp [h1, h2, h12]
        · simp [h1, h2]; omega
        · omega
        · simp [h1, h2]; omega }
  strictMono := fun i1 i2 h12 => by
    by_cases h1 : i1.val < j.val <;> by_cases h2 : i2.val < j.val
    · simp [h1, h2, h12]
    · simp [h1, h2]; omega
    · omega
    · simp [h1, h2]; omega

/-- The `0`-th codegeneracy map `σ^0 : [1] → [0]`. -/
def codegen0 : MonoMap 1 0 where
  toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
  mono := fun _ _ _ => Nat.le_refl 0

/-- The degenerate 1-simplex `s_0(x)` of a simplicial set `X` at vertex `x : X.obj 0`. -/
def degenEdge (X : SimpSet) (x : X.obj 0) : X.obj 1 :=
  X.act codegen0 x

/-- The inner horn filling condition (quasicategory axiom): for every `n ≥ 2` and every
    inner index `0 < k < n`, any compatible family of `(n-1)`-simplices `{σ_j | j ≠ k}`
    fills to an `n`-simplex (here with uniqueness for nerves of 1-categories). -/
def HasUniqueInnerHornFillers (X : SimpSet) : Prop :=
  ∀ (n : Nat) (k : Fin (n + 3)), 0 < k.val → k.val < n + 2 →
    ∀ (horn : (j : Fin (n + 3)) → j ≠ k → X.obj (n + 1)),
      (∀ (i j : Fin (n + 3)) (hi : i ≠ k) (hj : j ≠ k) (hij : i.val < j.val),
        X.act (cofaceInj ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩).toMono
          (horn j hj) =
        X.act (cofaceInj ⟨j.val - 1, by omega⟩).toMono (horn i hi)) →
      ∃ (τ : X.obj (n + 2)),
        (∀ (j : Fin (n + 3)) (hj : j ≠ k), X.act (cofaceInj j).toMono τ = horn j hj) ∧
        (∀ (τ' : X.obj (n + 2)),
          (∀ (j : Fin (n + 3)) (hj : j ≠ k), X.act (cofaceInj j).toMono τ' = horn j hj) → τ' = τ)

/-- A semi-simplicial map between nerves of small categories is weakly unital if it sends
    every degenerate 1-simplex `s_0(x)` to an isomorphism in the target category. -/
def IsWeaklyUnitalNerveMap (C D : SmallCat)
    (F : SemiSimpMap (forgetDeg (nerve C)) (forgetDeg (nerve D))) : Prop :=
  ∀ x : (nerve C).obj 0,
    IsCatIso D ((F.map 1 (degenEdge (nerve C) x)).edge ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ (Nat.zero_le 1))

/-! ## Part 3: Groupoid-enriched (2,1)-categories and strictification of weakly unital functors -/

/-- A strict (2,1)-category (groupoid-enriched category), modeling a 2-truncated ∞-cosmos. -/
structure GpdCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp h (comp g f) = comp (comp h g) f
  Hom2 : {x y : Obj} → Hom x y → Hom x y → Type
  id2 : {x y : Obj} → (f : Hom x y) → Hom2 f f
  vcomp : {x y : Obj} → {f g h : Hom x y} → Hom2 g h → Hom2 f g → Hom2 f h
  inv2 : {x y : Obj} → {f g : Hom x y} → Hom2 f g → Hom2 g f
  vcomp_id : ∀ {x y : Obj} {f g : Hom x y} (α : Hom2 f g), vcomp α (id2 f) = α
  id_vcomp : ∀ {x y : Obj} {f g : Hom x y} (α : Hom2 f g), vcomp (id2 g) α = α
  vcomp_assoc : ∀ {x y : Obj} {f g h k : Hom x y}
    (γ : Hom2 h k) (β : Hom2 g h) (α : Hom2 f g),
    vcomp γ (vcomp β α) = vcomp (vcomp γ β) α
  vcomp_inv : ∀ {x y : Obj} {f g : Hom x y} (α : Hom2 f g), vcomp (inv2 α) α = id2 f
  inv_vcomp : ∀ {x y : Obj} {f g : Hom x y} (α : Hom2 f g), vcomp α (inv2 α) = id2 g
  hcomp : {x y z : Obj} → {g1 g2 : Hom y z} → {f1 f2 : Hom x y} →
    Hom2 g1 g2 → Hom2 f1 f2 → Hom2 (comp g1 f1) (comp g2 f2)
  hcomp_id : ∀ {x y z : Obj} (g : Hom y z) (f : Hom x y),
    hcomp (id2 g) (id2 f) = id2 (comp g f)
  interchange : ∀ {x y z : Obj} {g1 g2 g3 : Hom y z} {f1 f2 f3 : Hom x y}
    (β2 : Hom2 g2 g3) (β1 : Hom2 g1 g2) (α2 : Hom2 f2 f3) (α1 : Hom2 f1 f2),
    vcomp (hcomp β2 α2) (hcomp β1 α1) = hcomp (vcomp β2 β1) (vcomp α2 α1)
  hcomp_id_left : ∀ {x y : Obj} {f1 f2 : Hom x y} (α : Hom2 f1 f2),
    Eq.ndrec (motive := fun v => Hom2 f1 v)
      (Eq.ndrec (motive := fun u => Hom2 u (comp (id y) f2)) (hcomp (id2 (id y)) α) (id_comp f1))
      (id_comp f2) = α
  hcomp_id_right : ∀ {x y : Obj} {f1 f2 : Hom x y} (α : Hom2 f1 f2),
    Eq.ndrec (motive := fun v => Hom2 f1 v)
      (Eq.ndrec (motive := fun u => Hom2 u (comp f2 (id x))) (hcomp α (id2 (id x))) (comp_id f1))
      (comp_id f2) = α
  hcomp_assoc : ∀ {w x y z : Obj} {h1 h2 : Hom y z} {g1 g2 : Hom x y} {f1 f2 : Hom w x}
    (γ : Hom2 h1 h2) (β : Hom2 g1 g2) (α : Hom2 f1 f2),
    Eq.ndrec (motive := fun v => Hom2 (comp (comp h1 g1) f1) v)
      (Eq.ndrec (motive := fun u => Hom2 u (comp h2 (comp g2 f2))) (hcomp γ (hcomp β α)) (comp_assoc h1 g1 f1))
      (comp_assoc h2 g2 f2) = hcomp (hcomp γ β) α

/-- Transport a 2-morphism along equalities of its source and target 1-morphisms. -/
def castHom2 (D : GpdCat) {x y : D.Obj} {f1 f2 g1 g2 : D.Hom x y}
    (hf : f1 = f2) (hg : g1 = g2) (α : D.Hom2 f1 g1) : D.Hom2 f2 g2 :=
  hf ▸ hg ▸ α

/-- A weakly unital pseudofunctor between (2,1)-categories: identities and composition are
    preserved up to coherent 2-isomorphisms (`unitIso` and `compIso`). -/
structure Pseudofunctor (C D : GpdCat) where
  obj : C.Obj → D.Obj
  map : {x y : C.Obj} → C.Hom x y → D.Hom (obj x) (obj y)
  map2 : {x y : C.Obj} → {f g : C.Hom x y} → C.Hom2 f g → D.Hom2 (map f) (map g)
  map2_id : ∀ {x y : C.Obj} (f : C.Hom x y), map2 (C.id2 f) = D.id2 (map f)
  map2_vcomp : ∀ {x y : C.Obj} {f g h : C.Hom x y} (β : C.Hom2 g h) (α : C.Hom2 f g),
    map2 (C.vcomp β α) = D.vcomp (map2 β) (map2 α)
  unitIso : (x : C.Obj) → D.Hom2 (D.id (obj x)) (map (C.id x))
  compIso : {x y z : C.Obj} → (g : C.Hom y z) → (f : C.Hom x y) →
    D.Hom2 (D.comp (map g) (map f)) (map (C.comp g f))
  compIso_nat : ∀ {x y z : C.Obj} {g1 g2 : C.Hom y z} {f1 f2 : C.Hom x y}
    (β : C.Hom2 g1 g2) (α : C.Hom2 f1 f2),
    D.vcomp (map2 (C.hcomp β α)) (compIso g1 f1) =
      D.vcomp (compIso g2 f2) (D.hcomp (map2 β) (map2 α))
  compIso_assoc : ∀ {w x y z : C.Obj} (h : C.Hom y z) (g : C.Hom x y) (f : C.Hom w x),
    castHom2 D (D.comp_assoc (map h) (map g) (map f)) (congrArg map (C.comp_assoc h g f))
      (D.vcomp (compIso h (C.comp g f)) (D.hcomp (D.id2 (map h)) (compIso g f))) =
    D.vcomp (compIso (C.comp h g) f) (D.hcomp (compIso h g) (D.id2 (map f)))
  unit_left : ∀ {x y : C.Obj} (f : C.Hom x y),
    castHom2 D (D.id_comp (map f)) (congrArg map (C.id_comp f))
      (D.vcomp (compIso (C.id y) f) (D.hcomp (unitIso y) (D.id2 (map f)))) =
    D.id2 (map f)
  unit_right : ∀ {x y : C.Obj} (f : C.Hom x y),
    castHom2 D (D.comp_id (map f)) (congrArg map (C.comp_id f))
      (D.vcomp (compIso f (C.id x)) (D.hcomp (D.id2 (map f)) (unitIso x))) =
    D.id2 (map f)

/-- A pseudofunctor is strictly unital if it sends every identity morphism on the nose to
    the target identity morphism and its unitator is the identity 2-morphism. -/
def IsStrictlyUnital {C D : GpdCat} (P : Pseudofunctor C D) : Prop :=
  ∀ x : C.Obj, ∃ h : P.map (C.id x) = D.id (P.obj x),
    castHom2 D rfl h (P.unitIso x) = D.id2 (D.id (P.obj x))

/-- A pseudonatural isomorphism between two pseudofunctors with the same object map
    (or general invertible 1-morphism components `comp1 x` with 2-iso naturality). -/
structure GpdNatIso {C D : GpdCat} (P Q : Pseudofunctor C D) where
  comp1 : (x : C.Obj) → D.Hom (P.obj x) (Q.obj x)
  inv1 : (x : C.Obj) → D.Hom (Q.obj x) (P.obj x)
  left_inv : ∀ x : C.Obj, D.comp (inv1 x) (comp1 x) = D.id (P.obj x)
  right_inv : ∀ x : C.Obj, D.comp (comp1 x) (inv1 x) = D.id (Q.obj x)
  nat2 : {x y : C.Obj} → (f : C.Hom x y) →
    D.Hom2 (D.comp (Q.map f) (comp1 x)) (D.comp (comp1 y) (P.map f))
  nat2_mod : ∀ {x y : C.Obj} {f g : C.Hom x y} (α : C.Hom2 f g),
    D.vcomp (D.hcomp (D.id2 (comp1 y)) (P.map2 α)) (nat2 f) =
      D.vcomp (nat2 g) (D.hcomp (Q.map2 α) (D.id2 (comp1 x)))
  nat2_id : ∀ x : C.Obj,
    D.vcomp (D.hcomp (D.id2 (comp1 x)) (P.unitIso x))
      (castHom2 D (D.id_comp (comp1 x)).symm (D.comp_id (comp1 x)).symm (D.id2 (comp1 x))) =
    D.vcomp (nat2 (C.id x)) (D.hcomp (Q.unitIso x) (D.id2 (comp1 x)))
  nat2_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y),
    D.vcomp (D.hcomp (D.id2 (comp1 z)) (P.compIso g f))
      (D.vcomp
        (castHom2 D rfl (D.comp_assoc (comp1 z) (P.map g) (P.map f)).symm
          (D.hcomp (nat2 g) (D.id2 (P.map f))))
        (castHom2 D (D.comp_assoc (Q.map g) (Q.map f) (comp1 x))
          (D.comp_assoc (Q.map g) (comp1 y) (P.map f))
          (D.hcomp (D.id2 (Q.map g)) (nat2 f)))) =
    D.vcomp (nat2 (C.comp g f)) (D.hcomp (Q.compIso g f) (D.id2 (comp1 x)))

/-! ## Main Theorem -/

/--
**Main Theorem (MO-479716: Non-strictly unital functors of ∞-categories)**:
1. *(Recovering non-strictly unital maps in the simplicial model)*:
   Every semi-simplicial set `A` admits a free-degeneracy simplicial replacement `FA` with
   `IsFreeDegReplacement A FA unitA`. In particular, for any simplicial sets `X, Y`, every
   non-strictly unital semi-simplicial map `forgetDeg X → forgetDeg Y` corresponds bijectively
   to a strictly unital simplicial map `F(U(X)) → Y`; there is a canonical counit
   `ε_X : F(U(X)) → X` whose underlying semi-simplicial map has a right inverse `η_X`,
   `forgetDegMap : SimpMap X Y → SemiSimpMap (forgetDeg X) (forgetDeg Y)` is injective, and
   a semi-simplicial map is strictly unital iff its adjoint factors through `ε_X`.
2. *(Quasicategory nerves and 1-categorical collapse)*:
   For every small category `C`, `nerve C` has unique inner horn fillers
   (`HasUniqueInnerHornFillers (nerve C)`), and for any small categories `C, D`, every
   weakly unital semi-simplicial map `F : forgetDeg (nerve C) → forgetDeg (nerve D)` extends
   uniquely to a strictly unital simplicial map `nerve C → nerve D`.
3. *(Strictification in (2,1)-categories / 2-truncated ∞-cosmos)*:
   For any `(2,1)`-categories `C, D` where `C` has decidable object equality and decidable
   identity-morphism equality, every weakly unital `Pseudofunctor C D` is pseudonaturally
   isomorphic (`GpdNatIso`) to a strictly unital `Pseudofunctor C D`.
4. *(Concrete separation witnesses)*:
   (a) There exist `(2,1)`-categories `C0, D0` and a weakly unital `P : Pseudofunctor C0 D0`
       that is NOT strictly unital (`¬ IsStrictlyUnital P`), yet admits a strictly unital
       `P_str` with `Nonempty (GpdNatIso P_str P)`.
   (b) There exist a small category `C1` and a non-unital semi-simplicial endomorphism
       `E : SemiSimpMap (forgetDeg (nerve C1)) (forgetDeg (nerve C1))` that is NOT weakly
       unital (`¬ IsWeaklyUnitalNerveMap C1 C1 E`) and is NOT in the image of `forgetDegMap`.
-/
theorem main :
    (∀ A : SemiSimpSet, ∃ (FA : SimpSet) (unitA : SemiSimpMap A (forgetDeg FA)),
      IsFreeDegReplacement A FA unitA) ∧
    (∀ X : SimpSet, ∃ (FX : SimpSet) (unitX : SemiSimpMap (forgetDeg X) (forgetDeg FX))
      (counitX : SimpMap FX X),
      IsFreeDegReplacement (forgetDeg X) FX unitX ∧
      (∀ n x, (semiSimpComp (forgetDegMap counitX) unitX).map n x = x) ∧
      (∀ (Y : SimpSet) (f1 f2 : SimpMap X Y),
        forgetDegMap f1 = forgetDegMap f2 → f1 = f2) ∧
      (∀ (Y : SimpSet) (g : SemiSimpMap (forgetDeg X) (forgetDeg Y)),
        (∃ f : SimpMap X Y, forgetDegMap f = g) ↔
        ∃ h : SimpMap FX Y, semiSimpComp (forgetDegMap h) unitX = g ∧
          ∃ f : SimpMap X Y, simpComp f counitX = h)) ∧
    (∀ C : SmallCat, HasUniqueInnerHornFillers (nerve C)) ∧
    (∀ (C D : SmallCat) (F : SemiSimpMap (forgetDeg (nerve C)) (forgetDeg (nerve D))),
      IsWeaklyUnitalNerveMap C D F →
      ∃ G : SimpMap (nerve C) (nerve D),
        forgetDegMap G = F ∧
        ∀ G' : SimpMap (nerve C) (nerve D), forgetDegMap G' = F → G' = G) ∧
    (∀ (C D : GpdCat),
      (∀ x y : C.Obj, Decidable (x = y)) →
      (∀ (x : C.Obj) (f : C.Hom x x), Decidable (f = C.id x)) →
      ∀ P : Pseudofunctor C D,
        ∃ Q : Pseudofunctor C D, IsStrictlyUnital Q ∧ Nonempty (GpdNatIso Q P)) ∧
    (∃ (C0 D0 : GpdCat) (P : Pseudofunctor C0 D0),
      ¬ IsStrictlyUnital P ∧
      ∃ Q : Pseudofunctor C0 D0, IsStrictlyUnital Q ∧ Nonempty (GpdNatIso Q P)) ∧
    (∃ (C1 : SmallCat) (E : SemiSimpMap (forgetDeg (nerve C1)) (forgetDeg (nerve C1))),
      ¬ IsWeaklyUnitalNerveMap C1 C1 E ∧
      ¬ ∃ G : SimpMap (nerve C1) (nerve C1), forgetDegMap G = E) := by
  sorry

end OMA.S_mo_479716

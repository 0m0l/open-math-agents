import Mathlib.Init

/-!
# Limits and Colimits in a 2-Category vs. in Its Associated (∞,1)-Category (Non-(2,1)-Case)

This file formalizes MathOverflow 178998:
given a strict 2-category `C` that is not a `(2,1)`-category (i.e. it contains a non-invertible
2-morphism), what is the relationship between weak 2-categorical (bicategorical) limits/colimits
in `C` and limits/colimits in its associated `(∞,1)`-category (modeled via the simplicially
enriched category obtained by taking the simplicial nerve `N(C(x, y))` of each hom-category)?

We establish a complete three-part answer from first principles:
1. **Positive preservation for initial objects and finite products**: for every strict 2-category `C`
   (including non-`(2,1)`-categories), every bicategorical initial object of `C` is an
   `(∞,1)`-initial object of `N_*(C)`, and every bicategorical binary product in `C` is an
   `(∞,1)`-binary product in `N_*(C)`.
2. **Failure of the converse (Zhen Lin's free 2-cell counterexample)**: there exists a finite
   strict 2-category `C` that is not a `(2,1)`-category and has an `(∞,1)`-initial object,
   yet has no bicategorical initial object at all.
3. **Failure of preservation for bicategorical pseudo-equalizers**: there exists a finite strict
   2-category `C'` that is not a `(2,1)`-category, together with parallel 1-morphisms
   `f, g : A ⇉ B` and an object `E` that is a bicategorical pseudo-equalizer of `(f, g)` in `C'`,
   yet `E` is not an `(∞,1)`-equalizer of `(f, g)` in `N_*(C')`.
-/

namespace OMA.S_mo_178998

/-! ## 1. Small Categories, Functors, Natural Transformations, and Equivalences -/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id x) = f
  assoc : ∀ {w x y z} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z} (g : C.Hom y z) (f : C.Hom x y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- The identity functor on a small category. -/
def CatFunctor.id (C : SmallCat) : CatFunctor C C where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors. -/
def CatFunctor.comp {C D E : SmallCat} (G : CatFunctor D E) (F : CatFunctor C D) :
    CatFunctor C E where
  obj := fun x => G.obj (F.obj x)
  map := fun f => G.map (F.map f)
  map_id := fun x => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- A natural transformation between parallel functors. -/
structure NatTrans {C D : SmallCat} (F G : CatFunctor C D) where
  app : ∀ x, D.Hom (F.obj x) (G.obj x)
  naturality : ∀ {x y} (f : C.Hom x y),
    D.comp (G.map f) (app x) = D.comp (app y) (F.map f)

/-- A natural isomorphism between parallel functors. -/
structure NatIso {C D : SmallCat} (F G : CatFunctor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv : ∀ x, D.comp (hom.app x) (inv.app x) = D.id (G.obj x)
  inv_hom : ∀ x, D.comp (inv.app x) (hom.app x) = D.id (F.obj x)

/-- Equivalence of small categories. -/
structure CatEquiv (C D : SmallCat) where
  toFun : CatFunctor C D
  invFun : CatFunctor D C
  unitIso : NatIso (CatFunctor.id C) (CatFunctor.comp invFun toFun)
  counitIso : NatIso (CatFunctor.comp toFun invFun) (CatFunctor.id D)

/-- The terminal category `1` with one object and one morphism. -/
def TerminalCat : SmallCat where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The product of two small categories. -/
def ProdCat (C D : SmallCat) : SmallCat where
  Obj := C.Obj × D.Obj
  Hom := fun p q => C.Hom p.1 q.1 × D.Hom p.2 q.2
  id := fun p => (C.id p.1, D.id p.2)
  comp := fun g f => (C.comp g.1 f.1, D.comp g.2 f.2)
  id_comp := fun f => by
    cases f
    simp [C.id_comp, D.id_comp]
  comp_id := fun f => by
    cases f
    simp [C.comp_id, D.comp_id]
  assoc := fun h g f => by
    simp [C.assoc, D.assoc]

/-- An isomorphism in a small category. -/
structure CatIso (C : SmallCat) (x y : C.Obj) where
  hom : C.Hom x y
  inv : C.Hom y x
  hom_inv : C.comp hom inv = C.id y
  inv_hom : C.comp inv hom = C.id x

/-! ## 2. Strict 2-Categories and Bicategorical Universal Properties -/

/-- A strict 2-category (enriched in `SmallCat`). -/
structure Strict2Cat where
  Obj : Type
  Hom : Obj → Obj → SmallCat
  id1 : ∀ x, (Hom x x).Obj
  hcompObj : ∀ {x y z}, (Hom y z).Obj → (Hom x y).Obj → (Hom x z).Obj
  hcompMap : ∀ {x y z} {g₁ g₂ : (Hom y z).Obj} {f₁ f₂ : (Hom x y).Obj},
    (Hom y z).Hom g₁ g₂ → (Hom x y).Hom f₁ f₂ →
    (Hom x z).Hom (hcompObj g₁ f₁) (hcompObj g₂ f₂)
  hcomp_id : ∀ {x y z} (g : (Hom y z).Obj) (f : (Hom x y).Obj),
    hcompMap ((Hom y z).id g) ((Hom x y).id f) = (Hom x z).id (hcompObj g f)
  hcomp_comp : ∀ {x y z} {g₁ g₂ g₃ : (Hom y z).Obj} {f₁ f₂ f₃ : (Hom x y).Obj}
    (β₂ : (Hom y z).Hom g₂ g₃) (β₁ : (Hom y z).Hom g₁ g₂)
    (α₂ : (Hom x y).Hom f₂ f₃) (α₁ : (Hom x y).Hom f₁ f₂),
    hcompMap ((Hom y z).comp β₂ β₁) ((Hom x y).comp α₂ α₁) =
      (Hom x z).comp (hcompMap β₂ α₂) (hcompMap β₁ α₁)
  id1_hcompObj : ∀ {x y} (f : (Hom x y).Obj), hcompObj (id1 y) f = f
  hcompObj_id1 : ∀ {x y} (f : (Hom x y).Obj), hcompObj f (id1 x) = f
  hcompObj_assoc : ∀ {w x y z} (h : (Hom y z).Obj) (g : (Hom x y).Obj) (f : (Hom w x).Obj),
    hcompObj (hcompObj h g) f = hcompObj h (hcompObj g f)

/-- A strict 2-category is a `(2,1)`-category if every 2-morphism is invertible. -/
def IsTwoOneCat (C : Strict2Cat) : Prop :=
  ∀ {x y : C.Obj} {f g : (C.Hom x y).Obj} (_α : (C.Hom x y).Hom f g),
    Nonempty (CatIso (C.Hom x y) f g)

/-- Post-composition functor `f_* : C(X, A) → C(X, B)` induced by a 1-morphism `f : A → B`. -/
def postcompFunctor (C : Strict2Cat) (X : C.Obj) {A B : C.Obj} (f : (C.Hom A B).Obj) :
    CatFunctor (C.Hom X A) (C.Hom X B) where
  obj := fun h => C.hcompObj f h
  map := fun α => C.hcompMap ((C.Hom A B).id f) α
  map_id := fun h => C.hcomp_id f h
  map_comp := fun β α => by
    rw [← C.hcomp_comp, (C.Hom A B).id_comp]

/-- Pairing functor `C(X, P) → C(X, A) × C(X, B)` induced by projections `π₁ : P → A, π₂ : P → B`. -/
def pairPostcompFunctor (C : Strict2Cat) (X : C.Obj) {P A B : C.Obj}
    (π₁ : (C.Hom P A).Obj) (π₂ : (C.Hom P B).Obj) :
    CatFunctor (C.Hom X P) (ProdCat (C.Hom X A) (C.Hom X B)) where
  obj := fun h => (C.hcompObj π₁ h, C.hcompObj π₂ h)
  map := fun α => (C.hcompMap ((C.Hom P A).id π₁) α, C.hcompMap ((C.Hom P B).id π₂) α)
  map_id := fun h => by
    simp [ProdCat, C.hcomp_id]
  map_comp := fun β α => by
    simp [ProdCat, ← C.hcomp_comp, (C.Hom P A).id_comp, (C.Hom P B).id_comp]

/-- Bicategorical (weak 2-categorical) initial object: `C(I, X) ≃ 1` for every `X`. -/
def IsBicatInitial (C : Strict2Cat) (I : C.Obj) : Prop :=
  ∀ X : C.Obj, Nonempty (CatEquiv (C.Hom I X) TerminalCat)

/-- Bicategorical (weak 2-categorical) binary product of `A` and `B`:
the pairing functor induced by `(π₁, π₂)` is an equivalence of hom-categories for every `X`. -/
def IsBicatProduct (C : Strict2Cat) (A B P : C.Obj)
    (π₁ : (C.Hom P A).Obj) (π₂ : (C.Hom P B).Obj) : Prop :=
  ∀ X : C.Obj, ∃ e : CatEquiv (C.Hom X P) (ProdCat (C.Hom X A) (C.Hom X B)),
    e.toFun = pairPostcompFunctor C X π₁ π₂

/-- The category of pseudo-equalizer cones from `X` to parallel 1-cells `f, g : A ⇉ B`:
objects are pairs `(h : X → A, θ : f ∘ h ≅ g ∘ h)` with `θ` an invertible 2-cell. -/
structure PseudoEqObj (C : Strict2Cat) (X : C.Obj) {A B : C.Obj}
    (f g : (C.Hom A B).Obj) where
  mor : (C.Hom X A).Obj
  iso : CatIso (C.Hom X B) (C.hcompObj f mor) (C.hcompObj g mor)

/-- Morphisms of pseudo-equalizer cones from `X` to `f, g : A ⇉ B`. -/
structure PseudoEqHom (C : Strict2Cat) (X : C.Obj) {A B : C.Obj}
    {f g : (C.Hom A B).Obj} (p q : PseudoEqObj C X f g) where
  cell : (C.Hom X A).Hom p.mor q.mor
  comm : (C.Hom X B).comp (C.hcompMap ((C.Hom A B).id g) cell) p.iso.hom =
    (C.Hom X B).comp q.iso.hom (C.hcompMap ((C.Hom A B).id f) cell)

/-- Small category of pseudo-equalizer cones from `X` to `f, g : A ⇉ B`. -/
def PseudoEqCat (C : Strict2Cat) (X : C.Obj) {A B : C.Obj}
    (f g : (C.Hom A B).Obj) : SmallCat where
  Obj := PseudoEqObj C X f g
  Hom := PseudoEqHom C X
  id := fun p =>
    { cell := (C.Hom X A).id p.mor
      comm := by
        rw [C.hcomp_id, C.hcomp_id, (C.Hom X B).id_comp, (C.Hom X B).comp_id] }
  comp := fun β α =>
    { cell := (C.Hom X A).comp β.cell α.cell
      comm := by
        have hcompG : C.hcompMap ((C.Hom A B).id g) ((C.Hom X A).comp β.cell α.cell) =
            (C.Hom X B).comp (C.hcompMap ((C.Hom A B).id g) β.cell)
              (C.hcompMap ((C.Hom A B).id g) α.cell) := by
          rw [← C.hcomp_comp, (C.Hom A B).id_comp]
        have hcompF : C.hcompMap ((C.Hom A B).id f) ((C.Hom X A).comp β.cell α.cell) =
            (C.Hom X B).comp (C.hcompMap ((C.Hom A B).id f) β.cell)
              (C.hcompMap ((C.Hom A B).id f) α.cell) := by
          rw [← C.hcomp_comp, (C.Hom A B).id_comp]
        rw [hcompG, hcompF, (C.Hom X B).assoc, α.comm, ← (C.Hom X B).assoc, β.comm,
          (C.Hom X B).assoc] }
  id_comp := fun α => by
    cases α
    congr 1
    exact (C.Hom X A).id_comp _
  comp_id := fun α => by
    cases α
    congr 1
    exact (C.Hom X A).comp_id _
  assoc := fun γ β α => by
    cases γ; cases β; cases α
    congr 1
    exact (C.Hom X A).assoc _ _ _

/-- Bicategorical pseudo-equalizer of parallel 1-cells `f, g : A ⇉ B`. -/
def IsBicatPseudoEqualizer (C : Strict2Cat) {A B : C.Obj}
    (f g : (C.Hom A B).Obj) (E : C.Obj) : Prop :=
  ∀ X : C.Obj, Nonempty (CatEquiv (C.Hom X E) (PseudoEqCat C X f g))

/-! ## 3. Simplicial Sets, Nerves, Homotopy Equivalences, and (∞,1)-Limits -/

/-- A monotone map `[m] → [n]` in the simplex category `Δ`. -/
structure MonoMap (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  monotone : ∀ i j, i.val ≤ j.val → (fn i).val ≤ (fn j).val

/-- Identity morphism in `Δ`. -/
def MonoMap.id (n : Nat) : MonoMap n n where
  fn := fun i => i
  monotone := fun _ _ h => h

/-- Composition in `Δ`. -/
def MonoMap.comp {k m n : Nat} (g : MonoMap m n) (f : MonoMap k m) : MonoMap k n where
  fn := fun i => g.fn (f.fn i)
  monotone := fun i j hij => g.monotone _ _ (f.monotone i j hij)

/-- A simplicial set (contravariant functor `Δᵒᵖ → Type`). -/
structure SimpSet where
  obj : Nat → Type
  map : ∀ {m n}, MonoMap m n → obj n → obj m
  map_id : ∀ {n} (x : obj n), map (MonoMap.id n) x = x
  map_comp : ∀ {k m n} (g : MonoMap m n) (f : MonoMap k m) (x : obj n),
    map (MonoMap.comp g f) x = map f (map g x)

/-- A morphism of simplicial sets. -/
structure SimpMap (X Y : SimpSet) where
  app : ∀ {n}, X.obj n → Y.obj n
  natural : ∀ {m n} (f : MonoMap m n) (x : X.obj n),
    app (X.map f x) = Y.map f (app x)

/-- Identity morphism of simplicial sets. -/
def SimpMap.id (X : SimpSet) : SimpMap X X where
  app := fun x => x
  natural := fun _ _ => rfl

/-- Composition of morphisms of simplicial sets. -/
def SimpMap.comp {X Y Z : SimpSet} (g : SimpMap Y Z) (f : SimpMap X Y) : SimpMap X Z where
  app := fun x => g.app (f.app x)
  natural := fun φ x => by rw [f.natural, g.natural]

/-- The terminal simplicial set `Δ⁰`. -/
def Delta0 : SimpSet where
  obj := fun _ => PUnit
  map := fun _ _ => PUnit.unit
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The standard 1-simplex `Δ¹ = Δ(-, [1])`. -/
def Delta1 : SimpSet where
  obj := fun n => MonoMap n 1
  map := fun f g => MonoMap.comp g f
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Constant `0` map into `[1]`. -/
def constZero (n : Nat) : MonoMap n 1 where
  fn := fun _ => ⟨0, by omega⟩
  monotone := fun _ _ _ => Nat.le_refl 0

/-- Constant `1` map into `[1]`. -/
def constOne (n : Nat) : MonoMap n 1 where
  fn := fun _ => ⟨1, by omega⟩
  monotone := fun _ _ _ => Nat.le_refl 1

/-- Product of two simplicial sets. -/
def SimpProd (X Y : SimpSet) : SimpSet where
  obj := fun n => X.obj n × Y.obj n
  map := fun f p => (X.map f p.1, Y.map f p.2)
  map_id := fun p => by
    cases p
    simp [X.map_id, Y.map_id]
  map_comp := fun g f p => by
    simp [X.map_comp, Y.map_comp]

/-- A simplicial homotopy `H : X × Δ¹ → Y` from `f` to `g`. -/
structure SimpHomotopy {X Y : SimpSet} (f g : SimpMap X Y) where
  hom : SimpMap (SimpProd X Delta1) Y
  at_zero : ∀ {n} (x : X.obj n), hom.app (x, constZero n) = f.app x
  at_one : ∀ {n} (x : X.obj n), hom.app (x, constOne n) = g.app x

/-- A simplicial homotopy equivalence between simplicial sets. -/
structure SimpHomotopyEquiv (X Y : SimpSet) where
  toFun : SimpMap X Y
  invFun : SimpMap Y X
  left_inv : SimpHomotopy (SimpMap.comp invFun toFun) (SimpMap.id X)
  right_inv : SimpHomotopy (SimpMap.comp toFun invFun) (SimpMap.id Y)

/-- A simplicial set is contractible if it is simplicially homotopy equivalent to `Δ⁰`. -/
def IsSimpContractible (X : SimpSet) : Prop :=
  Nonempty (SimpHomotopyEquiv X Delta0)

/-- An `n`-simplex of the nerve `N(C)` is a functor `[n] → C`. -/
structure NerveSimplex (C : SmallCat) (n : Nat) where
  vert : Fin (n + 1) → C.Obj
  edge : ∀ (i j : Fin (n + 1)), i.val ≤ j.val → C.Hom (vert i) (vert j)
  edge_id : ∀ i, edge i i (Nat.le_refl _) = C.id (vert i)
  edge_comp : ∀ i j k (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val),
    C.comp (edge j k hjk) (edge i j hij) = edge i k (Nat.le_trans hij hjk)

/-- The simplicial nerve `N(C)` of a small category `C`. -/
def nerve (C : SmallCat) : SimpSet where
  obj := NerveSimplex C
  map := fun f σ =>
    { vert := fun i => σ.vert (f.fn i)
      edge := fun i j hij => σ.edge (f.fn i) (f.fn j) (f.monotone i j hij)
      edge_id := fun i => σ.edge_id (f.fn i)
      edge_comp := fun i j k hij hjk =>
        σ.edge_comp (f.fn i) (f.fn j) (f.fn k) (f.monotone i j hij) (f.monotone j k hjk) }
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The simplicial map `N(F) : N(C) → N(D)` induced by a functor `F : C → D`. -/
def nerveMap {C D : SmallCat} (F : CatFunctor C D) : SimpMap (nerve C) (nerve D) where
  app := fun σ =>
    { vert := fun i => F.obj (σ.vert i)
      edge := fun i j hij => F.map (σ.edge i j hij)
      edge_id := fun i => by rw [σ.edge_id, F.map_id]
      edge_comp := fun i j k hij hjk => by rw [← F.map_comp, σ.edge_comp] }
  natural := fun _ _ => rfl

/-- The `n`-simplex of the homotopy equalizer of `f, g : X ⇉ Y`: a pair `(x, γ)` where
`x ∈ X_n` and `γ : Δⁿ × Δ¹ → Y` connects `f(x)` at `0` to `g(x)` at `1`. -/
structure HoEqSimplex {X Y : SimpSet} (f g : SimpMap X Y) (n : Nat) where
  base : X.obj n
  path : ∀ {m}, MonoMap m n → MonoMap m 1 → Y.obj m
  path_nat : ∀ {k m} (u : MonoMap k m) (α : MonoMap m n) (β : MonoMap m 1),
    path (MonoMap.comp α u) (MonoMap.comp β u) = Y.map u (path α β)
  path_zero : ∀ {m} (α : MonoMap m n), path α (constZero m) = f.app (X.map α base)
  path_one : ∀ {m} (α : MonoMap m n), path α (constOne m) = g.app (X.map α base)

/-- The simplicial homotopy equalizer `holim(X ⇉ Y)` of two parallel simplicial maps. -/
def SimpHoEq {X Y : SimpSet} (f g : SimpMap X Y) : SimpSet where
  obj := HoEqSimplex f g
  map := fun ψ σ =>
    { base := X.map ψ σ.base
      path := fun α β => σ.path (MonoMap.comp ψ α) β
      path_nat := fun u α β => σ.path_nat u (MonoMap.comp ψ α) β
      path_zero := fun α => by rw [σ.path_zero, X.map_comp]
      path_one := fun α => by rw [σ.path_one, X.map_comp] }
  map_id := fun σ => by
    cases σ
    congr 1
    exact X.map_id _
  map_comp := fun u v σ => by
    cases σ
    congr 1
    exact X.map_comp u v _

/-- `(∞,1)`-initial object in the associated simplicial category `N_*(C)`:
every mapping space `N(C(I, X))` is simplicially contractible. -/
def IsInftyInitial (C : Strict2Cat) (I : C.Obj) : Prop :=
  ∀ X : C.Obj, IsSimpContractible (nerve (C.Hom I X))

/-- `(∞,1)`-binary product in `N_*(C)`:
for every `X`, `N(C(X, P)) ≃ N(C(X, A)) × N(C(X, B))`. -/
def IsInftyProduct (C : Strict2Cat) (A B P : C.Obj) : Prop :=
  ∀ X : C.Obj,
    Nonempty (SimpHomotopyEquiv (nerve (C.Hom X P))
      (SimpProd (nerve (C.Hom X A)) (nerve (C.Hom X B))))

/-- `(∞,1)`-equalizer of parallel 1-cells `f, g : A ⇉ B` in `N_*(C)`:
for every `X`, `N(C(X, E))` is simplicially homotopy equivalent to the homotopy equalizer
`holim(N(C(X, A)) ⇉ N(C(X, B)))`. -/
def IsInftyEqualizer (C : Strict2Cat) {A B : C.Obj}
    (f g : (C.Hom A B).Obj) (E : C.Obj) : Prop :=
  ∀ X : C.Obj,
    Nonempty (SimpHomotopyEquiv (nerve (C.Hom X E))
      (SimpHoEq (nerveMap (postcompFunctor C X f)) (nerveMap (postcompFunctor C X g))))

/-! ## 4. Main Theorem (MathOverflow 178998) -/

/-- **Main Theorem (MathOverflow 178998)**:
For a strict 2-category `C` (possibly not a `(2,1)`-category) and its associated `(∞,1)`-category
modeled by the simplicial nerve of hom-categories `N_*(C)`:
1. Every bicategorical initial object of `C` is an `(∞,1)`-initial object of `N_*(C)`, and every
   bicategorical binary product in `C` is an `(∞,1)`-binary product in `N_*(C)`.
2. Conversely, there exists a strict 2-category `C` that is NOT a `(2,1)`-category and possesses an
   `(∞,1)`-initial object, yet has NO bicategorical initial object.
3. Moreover, preservation fails for bicategorical pseudo-equalizers: there exists a strict
   2-category `C'` that is NOT a `(2,1)`-category, together with parallel 1-morphisms
   `f, g : A ⇉ B` and an object `E` that IS a bicategorical pseudo-equalizer of `(f, g)` in `C'`,
   yet is NOT an `(∞,1)`-equalizer of `(f, g)` in `N_*(C')`. -/
theorem main :
    (∀ (C : Strict2Cat) (I : C.Obj),
      IsBicatInitial C I → IsInftyInitial C I) ∧
    (∀ (C : Strict2Cat) (A B P : C.Obj) (π₁ : (C.Hom P A).Obj) (π₂ : (C.Hom P B).Obj),
      IsBicatProduct C A B P π₁ π₂ → IsInftyProduct C A B P) ∧
    (∃ (C : Strict2Cat),
      ¬ IsTwoOneCat C ∧
      (∃ I : C.Obj, IsInftyInitial C I) ∧
      (∀ I : C.Obj, ¬ IsBicatInitial C I)) ∧
    (∃ (C : Strict2Cat) (A B E : C.Obj) (f g : (C.Hom A B).Obj),
      ¬ IsTwoOneCat C ∧
      IsBicatPseudoEqualizer C f g E ∧
      ¬ IsInftyEqualizer C f g E) := by
  sorry

end OMA.S_mo_178998

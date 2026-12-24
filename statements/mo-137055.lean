import Mathlib.Init

/-!
# Formalization of MathOverflow 137055: Refined Cofinality Theorem for Homotopy Limits of Spaces

MathOverflow 137055 asks for a refined cofinality theorem controlling the connectivity of the
canonical restriction map on Bousfield-Kan homotopy limits

  `F* : holim_J X -> holim_I (X ∘ F)`

for a functor `F : I -> J` between small categories and a diagram `X : J -> sSet` in terms of
the connectivity of `X` and the relative dimension / homotopy behavior of the comma-category
nerve map `N(F/·) -> N(J/·)`, illustrated by the punctured-cube inclusion
`P_+(n) -> P_+(m)` with a diagram `X` concentrated at the top vertex.

We formalize this theory from first principles (`import Mathlib.Init`, zero `Classical.choice`)
using genuine simplicial sets, nerves of comma categories `F/j`, and the textbook Bousfield-Kan
homotopy limit `holim_J X = Hom_{sSet^J}(N(J/·) × Δ[-], X)` in four parts:
1. **Bousfield-Kan Cofinality Factorization**: For every functor `F : I -> J` and diagram
   `X : J -> sSet`, there is a canonical isomorphism of simplicial sets
   `holim_I (X ∘ F) ≅ NatSimp(N(F/·), X)` under which `F* : holim_J X -> holim_I (X ∘ F)`
   corresponds to precomposition with `N(F/·) -> N(J/·)`.
2. **Classical Cofinality Theorem**: Whenever the comma-nerve comparison `N(F/·) -> N(J/·)`
   is a natural simplicial homotopy equivalence of `J`-diagrams, `F* : holim_J X -> holim_I (X ∘ F)`
   is a simplicial homotopy equivalence for every diagram `X : J -> sSet`.
3. **Refined Connectivity Cofinality Theorem**:
   (a) If every `X(j)` is strictly `c`-connected (trivial `c`-skeleton) and every
       `N(F/j) -> N(J/j)` has relative dimension `≤ d`, then `F*` is injective on `k`-simplices
       for all `k` with `d + k ≤ c`.
   (b) If moreover every `N(J/j)` has simplicial dimension `≤ d` and `X` is pointed, then `F*`
       is a bijection on `k`-simplices for all `k` with `d + k ≤ c`.
4. **Punctured-Cube Baby Example & Sharpness Separation**:
   For the punctured-cube inclusion `F_{0,1} : P_+(0) -> P_+(1)` (where `N(P_+(1)/j)` has
   dimension `≤ 1`):
   (a) For every pointed strictly `1`-connected diagram `X` on `P_+(1)`, `F_{0,1}*` is bijective
       on `0`-simplices.
   (b) For the baby diagram `X_baby` with `X_baby(top) = N(B(Z/2))` (strictly `0`-connected,
       `c = 0 < 1 = d`) and `X_baby(S) = *` on proper subsets, `F_{0,1}*` fails to be injective
       on `0`-simplices, proving the bound `d + k ≤ c` is sharp.
-/

namespace OMA.S_mo_137055

/-! ## 1. The Simplex Category `Δ`, Simplicial Sets, and Simplicial Homotopies -/

/-- An order-preserving map `[m] -> [n]` in the simplex category `Δ`. -/
structure MonoMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ {a b : Fin (m + 1)}, a.val ≤ b.val → (toFun a).val ≤ (toFun b).val

def MonoMap.id (n : Nat) : MonoMap n n where
  toFun := fun a => a
  mono := fun h => h

def MonoMap.comp {k m n : Nat} (g : MonoMap m n) (f : MonoMap k m) : MonoMap k n where
  toFun := fun a => g.toFun (f.toFun a)
  mono := fun h => g.mono (f.mono h)

/-- A simplicial set `K : Δ^op -> Type`. -/
structure SimpSet where
  obj : Nat → Type
  map : {m n : Nat} → MonoMap m n → obj n → obj m
  map_id : (n : Nat) → (x : obj n) → map (MonoMap.id n) x = x
  map_comp : {k m n : Nat} → (g : MonoMap m n) → (f : MonoMap k m) → (x : obj n) →
    map (MonoMap.comp g f) x = map f (map g x)

/-- A morphism of simplicial sets. -/
structure SimpMap (K L : SimpSet) where
  app : (n : Nat) → K.obj n → L.obj n
  nat : {m n : Nat} → (α : MonoMap m n) → (x : K.obj n) →
    app m (K.map α x) = L.map α (app n x)

def SimpMap.id (K : SimpSet) : SimpMap K K where
  app := fun _ x => x
  nat := fun _ _ => rfl

def SimpMap.comp {K L M : SimpSet} (g : SimpMap L M) (f : SimpMap K L) : SimpMap K M where
  app := fun n x => g.app n (f.app n x)
  nat := fun α x => by rw [f.nat α x, g.nat α (f.app _ x)]

/-- The standard `n`-simplex `Δ[n]`. -/
def stdSimplex (n : Nat) : SimpSet where
  obj := fun k => MonoMap k n
  map := fun α β => MonoMap.comp β α
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The point (terminal) simplicial set `*`. -/
def ptSimpSet : SimpSet where
  obj := fun _ => Unit
  map := fun _ _ => ()
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Cartesian product `K × L` of simplicial sets. -/
def simpProd (K L : SimpSet) : SimpSet where
  obj := fun n => K.obj n × L.obj n
  map := fun α p => (K.map α p.1, L.map α p.2)
  map_id := fun n p => by
    cases p with
    | mk a b =>
      dsimp only
      rw [K.map_id n a, L.map_id n b]
  map_comp := fun g f p => by
    cases p with
    | mk a b =>
      dsimp only
      rw [K.map_comp g f a, L.map_comp g f b]

/-- Constant vertex `0 : Δ[0] -> Δ[1]` (at level `k`, the constant `0` map `[k] -> [1]`). -/
def delta1Const0 (k : Nat) : MonoMap k 1 where
  toFun := fun _ => ⟨0, by omega⟩
  mono := fun _ => Nat.le_refl 0

/-- Constant vertex `1 : Δ[0] -> Δ[1]` (at level `k`, the constant `1` map `[k] -> [1]`). -/
def delta1Const1 (k : Nat) : MonoMap k 1 where
  toFun := fun _ => ⟨1, by omega⟩
  mono := fun _ => Nat.le_refl 1

/-- A simplicial homotopy `H : K × Δ[1] -> L` from `f` to `g`. -/
structure SimpHomotopy {K L : SimpSet} (f g : SimpMap K L) where
  hom : SimpMap (simpProd K (stdSimplex 1)) L
  at0 : (n : Nat) → (x : K.obj n) → hom.app n (x, delta1Const0 n) = f.app n x
  at1 : (n : Nat) → (x : K.obj n) → hom.app n (x, delta1Const1 n) = g.app n x

/-- A simplicial homotopy equivalence `f : K -> L`. -/
structure SimpHomotopyEquiv {K L : SimpSet} (f : SimpMap K L) where
  inv : SimpMap L K
  leftHom : SimpHomotopy (SimpMap.comp inv f) (SimpMap.id K)
  rightHom : SimpHomotopy (SimpMap.comp f inv) (SimpMap.id L)

/-! ## 2. Small Categories, Comma Categories `F/j`, Nerves, and Diagrams -/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom y z → Hom x y → Hom x z
  id_comp : {x y : Obj} → (f : Hom x y) → comp (id y) f = f
  comp_id : {x y : Obj} → (f : Hom x y) → comp f (id x) = f
  assoc : {w x y z : Obj} → (h : Hom y z) → (g : Hom x y) → (f : Hom w x) →
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure CatFunctor (I J : SmallCat) where
  obj : I.Obj → J.Obj
  map : {x y : I.Obj} → I.Hom x y → J.Hom (obj x) (obj y)
  map_id : (x : I.Obj) → map (I.id x) = J.id (obj x)
  map_comp : {x y z : I.Obj} → (g : I.Hom y z) → (f : I.Hom x y) →
    map (I.comp g f) = J.comp (map g) (map f)

def CatFunctor.id (C : SmallCat) : CatFunctor C C where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Objects of the comma (slice) category `F / j`: pairs `(i, f : F(i) -> j)`. -/
structure CommaObj {I J : SmallCat} (F : CatFunctor I J) (j : J.Obj) where
  src : I.Obj
  hom : J.Hom (F.obj src) j

/-- Morphisms in `F / j` from `(i₁, f₁)` to `(i₂, f₂)`. -/
structure CommaHom {I J : SmallCat} {F : CatFunctor I J} {j : J.Obj}
    (a b : CommaObj F j) where
  u : I.Hom a.src b.src
  comm : J.comp b.hom (F.map u) = a.hom

/-- The comma category `F / j`. -/
def CommaCat {I J : SmallCat} (F : CatFunctor I J) (j : J.Obj) : SmallCat where
  Obj := CommaObj F j
  Hom := CommaHom
  id := fun a => {
    u := I.id a.src
    comm := by rw [F.map_id, J.comp_id]
  }
  comp := fun g f => {
    u := I.comp g.u f.u
    comm := by rw [F.map_comp, ← J.assoc, g.comm, f.comm]
  }
  id_comp := fun f => by
    cases f with
    | mk u comm =>
      dsimp only
      congr 1
      exact I.id_comp u
  comp_id := fun f => by
    cases f with
    | mk u comm =>
      dsimp only
      congr 1
      exact I.comp_id u
  assoc := fun h g f => by
    cases h
    cases g
    cases f
    dsimp only
    congr 1
    exact I.assoc _ _ _

/-- An `n`-simplex of the nerve `N(C)` is a functor `[n] -> C`. -/
structure NerveSimplex (C : SmallCat) (n : Nat) where
  ob : Fin (n + 1) → C.Obj
  hom : (a b : Fin (n + 1)) → a.val ≤ b.val → C.Hom (ob a) (ob b)
  hom_refl : (a : Fin (n + 1)) → hom a a (Nat.le_refl a.val) = C.id (ob a)
  hom_comp : (a b c : Fin (n + 1)) → (hab : a.val ≤ b.val) → (hbc : b.val ≤ c.val) →
    C.comp (hom b c hbc) (hom a b hab) = hom a c (Nat.le_trans hab hbc)

/-- The nerve `N(C)` of a small category `C`. -/
def nerve (C : SmallCat) : SimpSet where
  obj := NerveSimplex C
  map := fun α σ => {
    ob := fun a => σ.ob (α.toFun a)
    hom := fun a b hab => σ.hom (α.toFun a) (α.toFun b) (α.mono hab)
    hom_refl := fun a => σ.hom_refl (α.toFun a)
    hom_comp := fun a b c hab hbc => σ.hom_comp (α.toFun a) (α.toFun b) (α.toFun c) (α.mono hab) (α.mono hbc)
  }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- A diagram of simplicial sets indexed by a small category `J`. -/
structure SimpDiagram (J : SmallCat) where
  obj : J.Obj → SimpSet
  map : {x y : J.Obj} → J.Hom x y → SimpMap (obj x) (obj y)
  map_id : (x : J.Obj) → map (J.id x) = SimpMap.id (obj x)
  map_comp : {x y z : J.Obj} → (g : J.Hom y z) → (f : J.Hom x y) →
    map (J.comp g f) = SimpMap.comp (map g) (map f)

/-- Restriction of a diagram `X : J -> sSet` along `F : I -> J`. -/
def diagramComp {I J : SmallCat} (X : SimpDiagram J) (F : CatFunctor I J) : SimpDiagram I where
  obj := fun i => X.obj (F.obj i)
  map := fun u => X.map (F.map u)
  map_id := fun i => by rw [F.map_id, X.map_id]
  map_comp := fun g f => by rw [F.map_comp, X.map_comp]

/-- A natural transformation between diagrams `A, B : J -> sSet`. -/
structure SimpNatTrans {J : SmallCat} (A B : SimpDiagram J) where
  app : (j : J.Obj) → SimpMap (A.obj j) (B.obj j)
  nat : {x y : J.Obj} → (f : J.Hom x y) → (n : Nat) → (a : (A.obj x).obj n) →
    (app y).app n ((A.map f).app n a) = (B.map f).app n ((app x).app n a)

def SimpNatTrans.id {J : SmallCat} (A : SimpDiagram J) : SimpNatTrans A A where
  app := fun j => SimpMap.id (A.obj j)
  nat := fun _ _ _ => rfl

def SimpNatTrans.comp {J : SmallCat} {A B C : SimpDiagram J}
    (β : SimpNatTrans B C) (α : SimpNatTrans A B) : SimpNatTrans A C where
  app := fun j => SimpMap.comp (β.app j) (α.app j)
  nat := fun f n a => by
    dsimp only [SimpMap.comp]
    rw [α.nat f n a, β.nat f n ((α.app _).app n a)]

/-- Product of a `J`-diagram `A` with a fixed simplicial set `K`. -/
def prodDiagram {J : SmallCat} (A : SimpDiagram J) (K : SimpSet) : SimpDiagram J where
  obj := fun j => simpProd (A.obj j) K
  map := fun f => {
    app := fun n p => ((A.map f).app n p.1, p.2)
    nat := fun α p => by
      cases p with
      | mk a b =>
        dsimp only [simpProd]
        rw [(A.map f).nat α a]
  }
  map_id := fun x => by
    dsimp only [SimpMap.id, simpProd]
    congr 1
    funext n p
    cases p with
    | mk a b =>
      dsimp only
      rw [A.map_id x]
      rfl
  map_comp := fun g f => by
    dsimp only [SimpMap.comp, simpProd]
    congr 1
    funext n p
    cases p with
    | mk a b =>
      dsimp only
      rw [A.map_comp g f]
      rfl

/-- Natural simplicial homotopy between natural transformations `α, β : A -> B`. -/
structure SimpNatHomotopy {J : SmallCat} {A B : SimpDiagram J} (α β : SimpNatTrans A B) where
  hom : SimpNatTrans (prodDiagram A (stdSimplex 1)) B
  at0 : (j : J.Obj) → (n : Nat) → (a : (A.obj j).obj n) →
    (hom.app j).app n (a, delta1Const0 n) = (α.app j).app n a
  at1 : (j : J.Obj) → (n : Nat) → (a : (A.obj j).obj n) →
    (hom.app j).app n (a, delta1Const1 n) = (β.app j).app n a

/-- A natural simplicial homotopy equivalence `α : A -> B` of `J`-diagrams. -/
structure SimpNatHomotopyEquiv {J : SmallCat} {A B : SimpDiagram J} (α : SimpNatTrans A B) where
  inv : SimpNatTrans B A
  leftHom : SimpNatHomotopy (SimpNatTrans.comp inv α) (SimpNatTrans.id A)
  rightHom : SimpNatHomotopy (SimpNatTrans.comp α inv) (SimpNatTrans.id B)

/-- Post-composition on comma nerve simplices along `g : x -> y` in `J`. -/
def commaNervePush {I J : SmallCat} (F : CatFunctor I J) {x y : J.Obj} (g : J.Hom x y)
    {n : Nat} (σ : NerveSimplex (CommaCat F x) n) : NerveSimplex (CommaCat F y) n where
  ob := fun a => { src := (σ.ob a).src, hom := J.comp g (σ.ob a).hom }
  hom := fun a b hab => {
    u := (σ.hom a b hab).u
    comm := by
      dsimp only
      rw [J.assoc, (σ.hom a b hab).comm]
  }
  hom_refl := fun a => by
    have hr := σ.hom_refl a
    dsimp only [CommaCat] at hr ⊢
    congr 1
    exact congrArg CommaHom.u hr
  hom_comp := fun a b c hab hbc => by
    have hc := σ.hom_comp a b c hab hbc
    dsimp only [CommaCat] at hc ⊢
    congr 1
    exact congrArg CommaHom.u hc

/-- The covariant comma-nerve diagram `j ↦ N(F / j)` on `J`. -/
def underNerveDiagram {I J : SmallCat} (F : CatFunctor I J) : SimpDiagram J where
  obj := fun j => nerve (CommaCat F j)
  map := fun g => {
    app := fun _ σ => commaNervePush F g σ
    nat := fun _ _ => rfl
  }
  map_id := fun x => by
    dsimp only [SimpMap.id]
    congr 1
    funext n σ
    have hSimp : ∀ (ob₁ ob₂ : Fin (n + 1) → CommaObj F x)
        (h1 : (a b : Fin (n + 1)) → a.val ≤ b.val → CommaHom (ob₁ a) (ob₁ b))
        (h2 : (a b : Fin (n + 1)) → a.val ≤ b.val → CommaHom (ob₂ a) (ob₂ b))
        (r1 : (a : Fin (n + 1)) → h1 a a (Nat.le_refl a.val) = (CommaCat F x).id (ob₁ a))
        (r2 : (a : Fin (n + 1)) → h2 a a (Nat.le_refl a.val) = (CommaCat F x).id (ob₂ a))
        (c1 : (a b c : Fin (n + 1)) → (hab : a.val ≤ b.val) → (hbc : b.val ≤ c.val) →
          (CommaCat F x).comp (h1 b c hbc) (h1 a b hab) = h1 a c (Nat.le_trans hab hbc))
        (c2 : (a b c : Fin (n + 1)) → (hab : a.val ≤ b.val) → (hbc : b.val ≤ c.val) →
          (CommaCat F x).comp (h2 b c hbc) (h2 a b hab) = h2 a c (Nat.le_trans hab hbc)),
        (∀ a, ob₁ a = ob₂ a) → (∀ a b hab, HEq (h1 a b hab).u (h2 a b hab).u) →
        (⟨ob₁, h1, r1, c1⟩ : NerveSimplex (CommaCat F x) n) = ⟨ob₂, h2, r2, c2⟩ := by
      intro ob₁ ob₂ h1 h2 r1 r2 c1 c2 hob hu
      have hobe : ob₁ = ob₂ := funext hob
      subst hobe
      have hhe : h1 = h2 := by
        funext a b hab
        have hu' := eq_of_heq (hu a b hab)
        cases e1 : h1 a b hab
        cases e2 : h2 a b hab
        rw [e1, e2] at hu'
        congr 1
      subst hhe
      rfl
    cases σ with
    | mk ob hom hr hc =>
      apply hSimp
      · intro a
        cases heq : ob a with
        | mk src' hom' =>
          dsimp only [commaNervePush]
          rw [heq]
          dsimp only
          rw [J.id_comp]
      · intro _ _ _
        exact HEq.rfl
  map_comp := fun {x y z} g f => by
    dsimp only [SimpMap.comp]
    congr 1
    funext n σ
    have hSimp : ∀ (ob₁ ob₂ : Fin (n + 1) → CommaObj F z)
        (h1 : (a b : Fin (n + 1)) → a.val ≤ b.val → CommaHom (ob₁ a) (ob₁ b))
        (h2 : (a b : Fin (n + 1)) → a.val ≤ b.val → CommaHom (ob₂ a) (ob₂ b))
        (r1 : (a : Fin (n + 1)) → h1 a a (Nat.le_refl a.val) = (CommaCat F z).id (ob₁ a))
        (r2 : (a : Fin (n + 1)) → h2 a a (Nat.le_refl a.val) = (CommaCat F z).id (ob₂ a))
        (c1 : (a b c : Fin (n + 1)) → (hab : a.val ≤ b.val) → (hbc : b.val ≤ c.val) →
          (CommaCat F z).comp (h1 b c hbc) (h1 a b hab) = h1 a c (Nat.le_trans hab hbc))
        (c2 : (a b c : Fin (n + 1)) → (hab : a.val ≤ b.val) → (hbc : b.val ≤ c.val) →
          (CommaCat F z).comp (h2 b c hbc) (h2 a b hab) = h2 a c (Nat.le_trans hab hbc)),
        (∀ a, ob₁ a = ob₂ a) → (∀ a b hab, HEq (h1 a b hab).u (h2 a b hab).u) →
        (⟨ob₁, h1, r1, c1⟩ : NerveSimplex (CommaCat F z) n) = ⟨ob₂, h2, r2, c2⟩ := by
      intro ob₁ ob₂ h1 h2 r1 r2 c1 c2 hob hu
      have hobe : ob₁ = ob₂ := funext hob
      subst hobe
      have hhe : h1 = h2 := by
        funext a b hab
        have hu' := eq_of_heq (hu a b hab)
        cases e1 : h1 a b hab
        cases e2 : h2 a b hab
        rw [e1, e2] at hu'
        congr 1
      subst hhe
      rfl
    cases σ with
    | mk ob hom hr hc =>
      apply hSimp
      · intro a
        dsimp only [commaNervePush]
        rw [J.assoc]
      · intro _ _ _
        exact HEq.rfl

/-- Canonical comparison natural transformation `N(F/·) -> N(J/·)`. -/
def commaComparison {I J : SmallCat} (F : CatFunctor I J) :
    SimpNatTrans (underNerveDiagram F) (underNerveDiagram (CatFunctor.id J)) where
  app := fun j => {
    app := fun _ σ => {
      ob := fun a => { src := F.obj (σ.ob a).src, hom := (σ.ob a).hom }
      hom := fun a b hab => {
        u := F.map (σ.hom a b hab).u
        comm := (σ.hom a b hab).comm
      }
      hom_refl := fun a => by
        have hr := σ.hom_refl a
        dsimp only [CommaCat, CatFunctor.id] at hr ⊢
        congr 1
        have hu : (σ.hom a a (Nat.le_refl a.val)).u = I.id (σ.ob a).src :=
          congrArg CommaHom.u hr
        rw [hu, F.map_id]
      hom_comp := fun a b c hab hbc => by
        have hc := σ.hom_comp a b c hab hbc
        dsimp only [CommaCat, CatFunctor.id] at hc ⊢
        congr 1
        have hu : I.comp (σ.hom b c hbc).u (σ.hom a b hab).u =
            (σ.hom a c (Nat.le_trans hab hbc)).u :=
          congrArg CommaHom.u hc
        rw [← F.map_comp, hu]
    }
    nat := fun _ _ => rfl
  }
  nat := fun _ _ _ => rfl

/-! ## 3. Bousfield-Kan Homotopy Limit and Canonical Cofinality Restriction Map -/

/-- The simplicial hom-space `NatSimp(A, X)` whose `n`-simplices are natural transformations
`A × Δ[n] -> X`. -/
def natSimp {J : SmallCat} (A X : SimpDiagram J) : SimpSet where
  obj := fun n => SimpNatTrans (prodDiagram A (stdSimplex n)) X
  map := fun α τ => {
    app := fun j => {
      app := fun k p => (τ.app j).app k (p.1, MonoMap.comp α p.2)
      nat := fun β p => (τ.app j).nat β (p.1, MonoMap.comp α p.2)
    }
    nat := fun f k p => τ.nat f k (p.1, MonoMap.comp α p.2)
  }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The Bousfield-Kan homotopy limit `holim_J X := NatSimp(N(J/·), X)`. -/
def holim (J : SmallCat) (X : SimpDiagram J) : SimpSet :=
  natSimp (underNerveDiagram (CatFunctor.id J)) X

/-- Precomposition map `NatSimp(B, X) -> NatSimp(A, X)` induced by `α : A -> B`. -/
def natSimpPrecomp {J : SmallCat} {A B X : SimpDiagram J} (α : SimpNatTrans A B) :
    SimpMap (natSimp B X) (natSimp A X) where
  app := fun _ τ => SimpNatTrans.mk
    (fun j => SimpMap.mk
      (fun k p => (τ.app j).app k ((α.app j).app k p.1, p.2))
      (fun β p => by
        have h1 := (α.app j).nat β p.1
        have h2 := (τ.app j).nat β ((α.app j).app _ p.1, p.2)
        dsimp only [prodDiagram, simpProd] at h2 ⊢
        rw [h1]
        exact h2))
    (fun f k p => by
      have h1 := α.nat f k p.1
      have h2 := τ.nat f k ((α.app _).app k p.1, p.2)
      dsimp only [prodDiagram] at h2 ⊢
      rw [h1]
      exact h2)
  nat := fun _ _ => rfl

/-- Canonical functorial pushforward `N(I/i) -> N(J/(F i))` along `F : I -> J`. -/
def functorOnSliceNerve {I J : SmallCat} (F : CatFunctor I J) (i : I.Obj)
    {k : Nat} (σ : NerveSimplex (CommaCat (CatFunctor.id I) i) k) :
    NerveSimplex (CommaCat (CatFunctor.id J) (F.obj i)) k where
  ob := fun a => { src := F.obj (σ.ob a).src, hom := F.map (σ.ob a).hom }
  hom := fun a b hab => {
    u := F.map (σ.hom a b hab).u
    comm := by
      dsimp only [CatFunctor.id]
      rw [← F.map_comp]
      exact congrArg F.map (σ.hom a b hab).comm
  }
  hom_refl := fun a => by
    have hr := σ.hom_refl a
    dsimp only [CommaCat, CatFunctor.id] at hr ⊢
    congr 1
    have hu : (σ.hom a a (Nat.le_refl a.val)).u = I.id (σ.ob a).src :=
      congrArg CommaHom.u hr
    rw [hu, F.map_id]
  hom_comp := fun a b c hab hbc => by
    have hc := σ.hom_comp a b c hab hbc
    dsimp only [CommaCat, CatFunctor.id] at hc ⊢
    congr 1
    have hu : I.comp (σ.hom b c hbc).u (σ.hom a b hab).u =
        (σ.hom a c (Nat.le_trans hab hbc)).u :=
      congrArg CommaHom.u hc
    rw [← F.map_comp, hu]

/-- The canonical cofinality restriction map `F* : holim_J X -> holim_I (X ∘ F)`. -/
def holimRestr {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) :
    SimpMap (holim J X) (holim I (diagramComp X F)) where
  app := fun _ τ => SimpNatTrans.mk
    (fun i => SimpMap.mk
      (fun k p => (τ.app (F.obj i)).app k (functorOnSliceNerve F i p.1, p.2))
      (fun β p => (τ.app (F.obj i)).nat β (functorOnSliceNerve F i p.1, p.2)))
    (fun {i₁ i₂} u k p => by
      have hnat := τ.nat (F.map u) k (functorOnSliceNerve F i₁ p.1, p.2)
      dsimp only [prodDiagram, diagramComp, underNerveDiagram] at hnat ⊢
      have hSimp : ∀ (ob₁ ob₂ : Fin (k + 1) → CommaObj (CatFunctor.id J) (F.obj i₂))
          (h1 : (a b : Fin (k + 1)) → a.val ≤ b.val → CommaHom (ob₁ a) (ob₁ b))
          (h2 : (a b : Fin (k + 1)) → a.val ≤ b.val → CommaHom (ob₂ a) (ob₂ b))
          (r1 : (a : Fin (k + 1)) → h1 a a (Nat.le_refl a.val) = (CommaCat (CatFunctor.id J) (F.obj i₂)).id (ob₁ a))
          (r2 : (a : Fin (k + 1)) → h2 a a (Nat.le_refl a.val) = (CommaCat (CatFunctor.id J) (F.obj i₂)).id (ob₂ a))
          (c1 : (a b c : Fin (k + 1)) → (hab : a.val ≤ b.val) → (hbc : b.val ≤ c.val) →
            (CommaCat (CatFunctor.id J) (F.obj i₂)).comp (h1 b c hbc) (h1 a b hab) = h1 a c (Nat.le_trans hab hbc))
          (c2 : (a b c : Fin (k + 1)) → (hab : a.val ≤ b.val) → (hbc : b.val ≤ c.val) →
            (CommaCat (CatFunctor.id J) (F.obj i₂)).comp (h2 b c hbc) (h2 a b hab) = h2 a c (Nat.le_trans hab hbc)),
          (∀ a, ob₁ a = ob₂ a) → (∀ a b hab, HEq (h1 a b hab).u (h2 a b hab).u) →
          (⟨ob₁, h1, r1, c1⟩ : NerveSimplex (CommaCat (CatFunctor.id J) (F.obj i₂)) k) = ⟨ob₂, h2, r2, c2⟩ := by
        intro ob₁ ob₂ h1 h2 r1 r2 c1 c2 hob hu
        have hobe : ob₁ = ob₂ := funext hob
        subst hobe
        have hhe : h1 = h2 := by
          funext a b hab
          have hu' := eq_of_heq (hu a b hab)
          cases e1 : h1 a b hab
          cases e2 : h2 a b hab
          rw [e1, e2] at hu'
          congr 1
        subst hhe
        rfl
      have heq :
          functorOnSliceNerve F i₂ (commaNervePush (CatFunctor.id I) u p.1) =
          commaNervePush (CatFunctor.id J) (F.map u) (functorOnSliceNerve F i₁ p.1) := by
        cases p.1 with
        | mk ob hom hr hc =>
          apply hSimp
          · intro a
            dsimp only [functorOnSliceNerve, commaNervePush]
            exact congrArg (CommaObj.mk (F.obj (ob a).src)) (F.map_comp u (ob a).hom)
          · intro _ _ _
            exact HEq.rfl
      rw [heq]
      exact hnat)
  nat := fun _ _ => rfl

/-! ## 4. Connectivity, Relative Simplicial Dimension, and Pointed Diagrams -/

/-- A simplicial set `K` is strictly `c`-connected if its `q`-simplices form a subsingleton
for all `q ≤ c` (trivial `c`-skeleton). -/
def IsStrictlyConnected (K : SimpSet) (c : Nat) : Prop :=
  ∀ q : Nat, q ≤ c → ∀ a b : K.obj q, a = b

/-- A simplicial set `K` has simplicial dimension `≤ d` if every simplex factors through a
simplex of dimension `≤ d` via an order-preserving map. -/
def DimLe (K : SimpSet) (d : Nat) : Prop :=
  ∀ (q : Nat) (x : K.obj q), ∃ (r : Nat) (_ : r ≤ d) (α : MonoMap q r) (y : K.obj r),
    K.map α y = x

/-- A simplicial map `ι : A -> B` has relative dimension `≤ d` if every simplex of `B` either
lies in the image of `ι` or factors through a simplex of dimension `≤ d`. -/
def RelDimLe {A B : SimpSet} (ι : SimpMap A B) (d : Nat) : Prop :=
  ∀ (q : Nat) (x : B.obj q),
    (∃ a : A.obj q, ι.app q a = x) ∨
    (∃ (r : Nat) (_ : r ≤ d) (α : MonoMap q r) (y : B.obj r), B.map α y = x)

/-- A basepoint for a diagram `X : J -> sSet` (a natural map from the constant point diagram). -/
structure PointedDiagram {J : SmallCat} (X : SimpDiagram J) where
  pt : (j : J.Obj) → SimpMap ptSimpSet (X.obj j)
  nat : {x y : J.Obj} → (f : J.Hom x y) → (n : Nat) →
    (X.map f).app n ((pt x).app n ()) = (pt y).app n ()

/-! ## 5. Dotto's Punctured-Cube Baby Example (`P_+(0) -> P_+(1)`) and `B(Z/2)` -/

/-- Objects of the punctured 1-cube `P_+(1) = {{0}, {1}, {0, 1}}`. -/
inductive Punc1Obj where
  | s0 : Punc1Obj
  | s1 : Punc1Obj
  | top : Punc1Obj

/-- Inclusion order on `P_+(1)`. -/
def punc1Le : Punc1Obj → Punc1Obj → Prop
  | Punc1Obj.s0, Punc1Obj.s0 => True
  | Punc1Obj.s0, Punc1Obj.top => True
  | Punc1Obj.s1, Punc1Obj.s1 => True
  | Punc1Obj.s1, Punc1Obj.top => True
  | Punc1Obj.top, Punc1Obj.top => True
  | _, _ => False

/-- The punctured 1-cube poset category `P_+(1)`. -/
def puncCube1 : SmallCat where
  Obj := Punc1Obj
  Hom := fun a b => PLift (punc1Le a b)
  id := fun a => ⟨by cases a <;> trivial⟩
  comp := fun {x y z} g f => ⟨by
    cases x <;> cases y <;> cases z <;> first | trivial | exact f.down | exact g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The punctured 0-cube poset category `P_+(0) = {{0}}` (terminal category). -/
def puncCube0 : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- Dotto's inclusion `F_{0,1} : P_+(0) -> P_+(1)` sending `{0} ↦ {0, 1}`. -/
def puncCubeIncl : CatFunctor puncCube0 puncCube1 where
  obj := fun _ => Punc1Obj.top
  map := fun _ => ⟨trivial⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The one-object groupoid `B(Z/2)` whose morphisms are `Bool` under `xor`. -/
def bz2Cat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun b a => xor b a
  id_comp := fun a => by cases a <;> rfl
  comp_id := fun a => by cases a <;> rfl
  assoc := fun c b a => by cases c <;> cases b <;> cases a <;> rfl

/-- Constant basepoint map `* -> N(B(Z/2))`. -/
def ptToBZ2 : SimpMap ptSimpSet (nerve bz2Cat) where
  app := fun _ _ => {
    ob := fun _ => ()
    hom := fun _ _ _ => false
    hom_refl := fun _ => rfl
    hom_comp := fun _ _ _ _ _ => rfl
  }
  nat := fun _ _ => rfl

/-- Dotto's baby diagram on `P_+(1)`: `X(top) = N(B(Z/2))`, `X({0}) = X({1}) = *`. -/
def babyDiagram : SimpDiagram puncCube1 where
  obj := fun x =>
    match x with
    | Punc1Obj.s0 => ptSimpSet
    | Punc1Obj.s1 => ptSimpSet
    | Punc1Obj.top => nerve bz2Cat
  map := fun {x y} f =>
    match x, y with
    | Punc1Obj.s0, Punc1Obj.s0 => SimpMap.id ptSimpSet
    | Punc1Obj.s0, Punc1Obj.top => ptToBZ2
    | Punc1Obj.s1, Punc1Obj.s1 => SimpMap.id ptSimpSet
    | Punc1Obj.s1, Punc1Obj.top => ptToBZ2
    | Punc1Obj.top, Punc1Obj.top => SimpMap.id (nerve bz2Cat)
    | Punc1Obj.s0, Punc1Obj.s1 => False.elim f.down
    | Punc1Obj.s1, Punc1Obj.s0 => False.elim f.down
    | Punc1Obj.top, Punc1Obj.s0 => False.elim f.down
    | Punc1Obj.top, Punc1Obj.s1 => False.elim f.down
  map_id := fun x => by cases x <;> rfl
  map_comp := fun {x y z} g f => by
    cases x <;> cases y <;> cases z <;> first | rfl | exact False.elim f.down

/-! ## 6. Main Theorem -/

theorem main :
    -- (1) Bousfield-Kan Cofinality Factorization:
    --     `holim_I (X ∘ F) ≅ NatSimp(N(F/·), X)` identifying `F*` with precomposition by `N(F/·) -> N(J/·)`.
    (∀ (I J : SmallCat) (F : CatFunctor I J) (X : SimpDiagram J),
      ∃ (toNat : SimpMap (holim I (diagramComp X F)) (natSimp (underNerveDiagram F) X))
        (fromNat : SimpMap (natSimp (underNerveDiagram F) X) (holim I (diagramComp X F))),
        SimpMap.comp fromNat toNat = SimpMap.id (holim I (diagramComp X F)) ∧
        SimpMap.comp toNat fromNat = SimpMap.id (natSimp (underNerveDiagram F) X) ∧
        SimpMap.comp toNat (holimRestr F X) = natSimpPrecomp (commaComparison F)) ∧
    -- (2) Classical Cofinality Theorem:
    --     Natural simplicial homotopy equivalence `N(F/·) ≃ N(J/·)` implies
    --     `F* : holim_J X -> holim_I (X ∘ F)` is a simplicial homotopy equivalence.
    (∀ (I J : SmallCat) (F : CatFunctor I J) (X : SimpDiagram J),
      Nonempty (SimpNatHomotopyEquiv (commaComparison F)) →
      Nonempty (SimpHomotopyEquiv (holimRestr F X))) ∧
    -- (3) Refined Connectivity Cofinality Theorem:
    --     (a) Relative dimension `≤ d` + strict `c`-connectivity => `F*` injective on `k`-simplices (`d + k ≤ c`).
    --     (b) Dimension `≤ d` + strict `c`-connectivity + pointed `X` => `F*` bijective on `k`-simplices (`d + k ≤ c`).
    ((∀ (I J : SmallCat) (F : CatFunctor I J) (X : SimpDiagram J) (c d k : Nat),
      (∀ j : J.Obj, IsStrictlyConnected (X.obj j) c) →
      (∀ j : J.Obj, RelDimLe ((commaComparison F).app j) d) →
      d + k ≤ c →
      ∀ σ₁ σ₂ : (holim J X).obj k,
        (holimRestr F X).app k σ₁ = (holimRestr F X).app k σ₂ → σ₁ = σ₂) ∧
     (∀ (I J : SmallCat) (F : CatFunctor I J) (X : SimpDiagram J) (c d k : Nat),
      Nonempty (PointedDiagram X) →
      (∀ j : J.Obj, IsStrictlyConnected (X.obj j) c) →
      (∀ i : I.Obj, DimLe ((underNerveDiagram (CatFunctor.id I)).obj i) d) →
      (∀ j : J.Obj, DimLe ((underNerveDiagram (CatFunctor.id J)).obj j) d) →
      d + k ≤ c →
      (∀ σ₁ σ₂ : (holim J X).obj k,
        (holimRestr F X).app k σ₁ = (holimRestr F X).app k σ₂ → σ₁ = σ₂) ∧
      (∀ τ : (holim I (diagramComp X F)).obj k,
        ∃ σ : (holim J X).obj k, (holimRestr F X).app k σ = τ))) ∧
    -- (4) Dotto's Punctured-Cube Baby Example (`P_+(0) -> P_+(1)`) & Sharpness Separation:
    --     (a) Every pointed strictly `1`-connected diagram on `P_+(1)` has bijective `F_{0,1}*` on `0`-simplices.
    --     (b) `babyDiagram` is strictly `0`-connected (`c = 0 < 1 = d`) yet `F_{0,1}*` is NOT injective on `0`-simplices.
    ((∀ X : SimpDiagram puncCube1,
      Nonempty (PointedDiagram X) →
      (∀ j : Punc1Obj, IsStrictlyConnected (X.obj j) 1) →
      (∀ σ₁ σ₂ : (holim puncCube1 X).obj 0,
        (holimRestr puncCubeIncl X).app 0 σ₁ = (holimRestr puncCubeIncl X).app 0 σ₂ → σ₁ = σ₂) ∧
      (∀ τ : (holim puncCube0 (diagramComp X puncCubeIncl)).obj 0,
        ∃ σ : (holim puncCube1 X).obj 0, (holimRestr puncCubeIncl X).app 0 σ = τ)) ∧
     ((∀ j : Punc1Obj, IsStrictlyConnected (babyDiagram.obj j) 0) ∧
      ∃ σ₁ σ₂ : (holim puncCube1 babyDiagram).obj 0,
        σ₁ ≠ σ₂ ∧
        (holimRestr puncCubeIncl babyDiagram).app 0 σ₁ =
          (holimRestr puncCubeIncl babyDiagram).app 0 σ₂)) := by
  sorry

end OMA.S_mo_137055

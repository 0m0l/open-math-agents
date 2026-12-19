import Mathlib.Init

namespace OMA.S_mo_83351

/-!
# Canonical Topology for Big Infinity Topoi (MO 83351)

For a Grothendieck 1-topos `E`, the canonical Grothendieck topology `J_can` on `E` is the
finest subcanonical topology, and (using universes) `Sh_{J_can}(E) ≃ E`.

We formalize the simplicial / ∞-topos analogue from first principles (with zero
`Classical.choice`, using Lean's universe hierarchy `SimpCat.{u}` for locally small
simplicial categories: `u = 0` for small sites and `u = 1` for big simplicial presheaf
∞-topoi):

1. **Canonical Topology on Any Locally Small Simplicial Category (`canTopology C`)**:
   For every locally small simplicial category `C : SimpCat.{u}`, the collection of sieves
   `S` on `U` whose pullbacks satisfy simplicial descent for all representable simplicial
   presheaves `simpYoneda C W` forms a genuine Grothendieck topology `J_can` (maximality,
   pullback stability, and transitivity). Moreover, `J_can` is subcanonical and is the
   finest Grothendieck topology on `C` for which all representables are simplicial sheaves.
2. **Simplicial Yoneda Lemma & Full Faithfulness**:
   For every `C : SimpCat.{u}`, object `W : C.Obj`, and simplicial presheaf `F : SimpPSh C`,
   the simplicial mapping space `pshMapSSet (simpYoneda C W) F` is isomorphic in `SSet` to
   `F.obj W`; in particular `simpYoneda C` is simplicially fully faithful.
3. **Big-Site Equivalence `Sh_{J_can}(E) ≃ E` for Simplicial Presheaf ∞-Topoi**:
   For any small category `G` (`Type 0`), the big simplicial presheaf ∞-topos
   `E = simpPShCat G : SimpCat.{1}` carries its canonical topology `J_can`. Every
   `X : E.Obj` is covered in `J_can` by the small-representable sieve `repSieve G X`, and
   the big Yoneda embedding `simpYoneda E` and restriction functor `resBigPSh G` yield a
   genuine equivalence between `E` and cotensor-preserving `J_can`-sheaves on `E`:
   - `resBigPSh G (simpYoneda E X) ≅ X` for all `X : E.Obj`;
   - `simpYoneda E (resBigPSh G Φ) ≅ Φ` for all cotensor-preserving `J_can`-sheaves `Φ`.
4. **Non-Degeneracy & Strict Fineness over the Trivial Topology**:
   For `E = simpPShCat UnitCat` (the ∞-topos of simplicial sets `SSet`), `CanCov E` is
   strictly finer than `trivTopology E` (witnessed by `emptySieve` on `∅` and
   `binaryCoprodSieve` on `Δ⁰ ⊔ Δ⁰`), and there exists a simplicial presheaf on `E` that
   is a `trivTopology E`-sheaf but not a `CanCov E`-sheaf.
-/

/-! ## Section 1: Simplicial Sets -/

/-- Order-preserving map `[m] → [n]` in the simplex category `Δ`. -/
structure SimplexMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

def SimplexMap.id (n : Nat) : SimplexMap n n where
  toFun := fun i => i
  mono := fun _ _ h => h

def SimplexMap.comp {m n k : Nat} (g : SimplexMap n k) (f : SimplexMap m n) : SimplexMap m k where
  toFun := fun i => g.toFun (f.toFun i)
  mono := fun i j h => g.mono (f.toFun i) (f.toFun j) (f.mono i j h)

/-- Unique map `[q] → [0]` in `Δ`. -/
def toZeroMap (q : Nat) : SimplexMap q 0 where
  toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩
  mono := fun _ _ _ => Nat.le_refl 0

/-- Simplicial sets in `Type 0`. -/
structure SSet where
  obj : Nat → Type 0
  map : ∀ {m n : Nat}, SimplexMap m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (SimplexMap.id n) x = x
  map_comp : ∀ {m n k : Nat} (g : SimplexMap n k) (f : SimplexMap m n) (x : obj k),
    map (SimplexMap.comp g f) x = map f (map g x)

/-- Morphism of simplicial sets. -/
structure SSetHom (A B : SSet) where
  toFun : ∀ (q : Nat), A.obj q → B.obj q
  nat : ∀ {m n : Nat} (σ : SimplexMap m n) (x : A.obj n),
    toFun m (A.map σ x) = B.map σ (toFun n x)

def SSetHom.id (A : SSet) : SSetHom A A where
  toFun := fun _ x => x
  nat := fun _ _ => rfl

def SSetHom.comp {A B C : SSet} (g : SSetHom B C) (f : SSetHom A B) : SSetHom A C where
  toFun := fun q x => g.toFun q (f.toFun q x)
  nat := fun σ x => by rw [f.nat, g.nat]

/-- Isomorphism of simplicial sets. -/
def SSetIso (A B : SSet) : Prop :=
  ∃ (f : SSetHom A B) (g : SSetHom B A),
    SSetHom.comp g f = SSetHom.id A ∧ SSetHom.comp f g = SSetHom.id B

/-- Product of two simplicial sets. -/
def prodSSet (A B : SSet) : SSet where
  obj := fun q => A.obj q × B.obj q
  map := fun σ p => (A.map σ p.1, B.map σ p.2)
  map_id := fun n p => by
    cases p with
    | mk a b => exact Prod.ext (A.map_id n a) (B.map_id n b)
  map_comp := fun g f p => by
    cases p with
    | mk a b => exact Prod.ext (A.map_comp g f a) (B.map_comp g f b)

/-- Standard `r`-simplex `Δ^r`. -/
def stdSimplex (r : Nat) : SSet where
  obj := fun q => SimplexMap q r
  map := fun σ τ => SimplexMap.comp τ σ
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Cotensor `A^{Δ^r}` of a simplicial set `A` by `Δ^r`. -/
def cotensorSSet (r : Nat) (A : SSet) : SSet where
  obj := fun q => SSetHom (prodSSet (stdSimplex r) (stdSimplex q)) A
  map := fun σ η =>
    { toFun := fun k p => η.toFun k (p.1, SimplexMap.comp σ p.2)
      nat := fun τ p => η.nat τ (p.1, SimplexMap.comp σ p.2) }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Empty simplicial set `∅`. -/
def emptySSet : SSet where
  obj := fun _ => Empty
  map := fun _ x => Empty.elim x
  map_id := fun _ x => Empty.elim x
  map_comp := fun _ _ x => Empty.elim x

/-- Binary coproduct of two simplicial sets. -/
def coprodSSet (A B : SSet) : SSet where
  obj := fun q => Sum (A.obj q) (B.obj q)
  map := fun σ x =>
    match x with
    | Sum.inl a => Sum.inl (A.map σ a)
    | Sum.inr b => Sum.inr (B.map σ b)
  map_id := fun n x => by
    cases x with
    | inl a => exact congrArg Sum.inl (A.map_id n a)
    | inr b => exact congrArg Sum.inr (B.map_id n b)
  map_comp := fun g f x => by
    cases x with
    | inl a => exact congrArg Sum.inl (A.map_comp g f a)
    | inr b => exact congrArg Sum.inr (B.map_comp g f b)

/-- Discrete simplicial set on a type `α : Type 0`. -/
def constSSet (α : Type 0) : SSet where
  obj := fun _ => α
  map := fun _ a => a
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-! ## Section 2: Small 1-Categories and Locally Small Simplicial Categories -/

/-- A small 1-category in `Type 0`. -/
structure SmallCat where
  Obj : Type 0
  Hom : Obj → Obj → Type 0
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Terminal small category `1`. -/
def UnitCat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- A locally small simplicially enriched category (`Obj : Type u`, `Hom X Y : SSet`). -/
structure SimpCat.{u} where
  Obj : Type u
  Hom : Obj → Obj → SSet
  id : ∀ X, (Hom X X).obj 0
  comp : ∀ {X Y Z}, SSetHom (prodSSet (Hom Y Z) (Hom X Y)) (Hom X Z)
  id_comp : ∀ {X Y} (q : Nat) (f : (Hom X Y).obj q),
    comp.toFun q ((Hom Y Y).map (toZeroMap q) (id Y), f) = f
  comp_id : ∀ {X Y} (q : Nat) (f : (Hom X Y).obj q),
    comp.toFun q (f, (Hom X X).map (toZeroMap q) (id X)) = f
  comp_assoc : ∀ {W X Y Z} (q : Nat) (h : (Hom Y Z).obj q) (g : (Hom X Y).obj q) (f : (Hom W X).obj q),
    comp.toFun q (comp.toFun q (h, g), f) = comp.toFun q (h, comp.toFun q (g, f))

/-- Composition of 0-morphisms in a simplicial category `C`. -/
def SimpCat.comp0.{u} {C : SimpCat.{u}} {X Y Z : C.Obj}
    (g : (C.Hom Y Z).obj 0) (f : (C.Hom X Y).obj 0) : (C.Hom X Z).obj 0 :=
  C.comp.toFun 0 (g, f)

/-! ## Section 3: Sieves, Grothendieck Topologies, and Simplicial Presheaves -/

/-- A sieve on an object `U` in a simplicial category `C`. -/
structure Sieve.{u} (C : SimpCat.{u}) (U : C.Obj) where
  mem : ∀ {V : C.Obj}, (C.Hom V U).obj 0 → Prop
  closed : ∀ {W V : C.Obj} (f : (C.Hom V U).obj 0) (g : (C.Hom W V).obj 0),
    mem f → mem (C.comp0 f g)

/-- Maximal sieve on `U`. -/
def maxSieve.{u} (C : SimpCat.{u}) (U : C.Obj) : Sieve C U where
  mem := fun _ => True
  closed := fun _ _ _ => trivial

/-- Empty sieve on `U`. -/
def emptySieve.{u} (C : SimpCat.{u}) (U : C.Obj) : Sieve C U where
  mem := fun _ => False
  closed := fun _ _ h => h

/-- Pullback sieve `f* S` along a 0-morphism `f : V → U`. -/
def pullbackSieve.{u} {C : SimpCat.{u}} {U V : C.Obj}
    (S : Sieve C U) (f : (C.Hom V U).obj 0) : Sieve C V where
  mem := fun g => S.mem (C.comp0 f g)
  closed := fun g h hg => by
    show S.mem (C.comp0 f (C.comp0 g h))
    rw [SimpCat.comp0, SimpCat.comp0, ← C.comp_assoc]
    exact S.closed (C.comp0 f g) h hg

/-- A Grothendieck topology on a simplicial category `C`. -/
structure GrothendieckTopology.{u} (C : SimpCat.{u}) where
  cov : ∀ (U : C.Obj), Sieve C U → Prop
  max_mem : ∀ (U : C.Obj), cov U (maxSieve C U)
  stable : ∀ {U V : C.Obj} (S : Sieve C U) (f : (C.Hom V U).obj 0),
    cov U S → cov V (pullbackSieve S f)
  trans : ∀ {U : C.Obj} (S R : Sieve C U),
    cov U S →
    (∀ {V : C.Obj} (f : (C.Hom V U).obj 0), S.mem f → cov V (pullbackSieve R f)) →
    cov U R

/-- Trivial (indiscrete) Grothendieck topology: only maximal sieves cover. -/
def trivTopology.{u} (C : SimpCat.{u}) : GrothendieckTopology C where
  cov := fun U S => ∀ {V : C.Obj} (f : (C.Hom V U).obj 0), S.mem f
  max_mem := fun _ _ _ => trivial
  stable := fun _ _ hS _ g => hS (C.comp0 _ g)
  trans := fun _ _ hS hR V f => by
    have hf := hR f (hS f) (C.id V)
    have h0 : toZeroMap 0 = SimplexMap.id 0 := by
      simp only [toZeroMap, SimplexMap.id]
      congr; funext i; exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm
    have hcid : C.comp0 f (C.id V) = f := by
      have h1 := C.comp_id 0 f
      rw [h0, (C.Hom V V).map_id] at h1
      exact h1
    dsimp only [pullbackSieve] at hf
    rw [hcid] at hf
    exact hf

/-- Simplicial presheaf `Cᵒᵖ → SSet` on a locally small simplicial category `C`. -/
structure SimpPSh.{u} (C : SimpCat.{u}) where
  obj : C.Obj → SSet
  act : ∀ {X Y : C.Obj} (q : Nat), (C.Hom X Y).obj q → (obj Y).obj q → (obj X).obj q
  act_nat : ∀ {X Y : C.Obj} {m n : Nat} (σ : SimplexMap m n)
    (f : (C.Hom X Y).obj n) (y : (obj Y).obj n),
    act m ((C.Hom X Y).map σ f) ((obj Y).map σ y) = (obj X).map σ (act n f y)
  act_id : ∀ (X : C.Obj) (q : Nat) (x : (obj X).obj q),
    act q ((C.Hom X X).map (toZeroMap q) (C.id X)) x = x
  act_comp : ∀ {X Y Z : C.Obj} (q : Nat)
    (g : (C.Hom Y Z).obj q) (f : (C.Hom X Y).obj q) (z : (obj Z).obj q),
    act q (C.comp.toFun q (g, f)) z = act q f (act q g z)

/-- Natural transformation of simplicial presheaves. -/
structure SimpPShHom.{u} {C : SimpCat.{u}} (F G : SimpPSh C) where
  toFun : ∀ (X : C.Obj) (q : Nat), (F.obj X).obj q → (G.obj X).obj q
  nat_simp : ∀ {m n : Nat} (X : C.Obj) (σ : SimplexMap m n) (x : (F.obj X).obj n),
    toFun X m ((F.obj X).map σ x) = (G.obj X).map σ (toFun X n x)
  nat_act : ∀ {X Y : C.Obj} (q : Nat) (f : (C.Hom X Y).obj q) (y : (F.obj Y).obj q),
    toFun X q (F.act q f y) = G.act q f (toFun Y q y)

def SimpPShHom.id.{u} {C : SimpCat.{u}} (F : SimpPSh C) : SimpPShHom F F where
  toFun := fun _ _ x => x
  nat_simp := fun _ _ _ => rfl
  nat_act := fun _ _ _ => rfl

def SimpPShHom.comp.{u} {C : SimpCat.{u}} {F G H : SimpPSh C}
    (β : SimpPShHom G H) (α : SimpPShHom F G) : SimpPShHom F H where
  toFun := fun X q x => β.toFun X q (α.toFun X q x)
  nat_simp := fun X σ x => by rw [α.nat_simp, β.nat_simp]
  nat_act := fun q f y => by rw [α.nat_act, β.nat_act]

/-- Isomorphism of simplicial presheaves. -/
def SimpPShIso.{u} {C : SimpCat.{u}} (F G : SimpPSh C) : Prop :=
  ∃ (α : SimpPShHom F G) (β : SimpPShHom G F),
    SimpPShHom.comp β α = SimpPShHom.id F ∧ SimpPShHom.comp α β = SimpPShHom.id G

/-- Representable simplicial presheaf `y(W) = C.Hom(-, W)`. -/
def simpYoneda.{u} (C : SimpCat.{u}) (W : C.Obj) : SimpPSh C where
  obj := fun X => C.Hom X W
  act := fun q f y => C.comp.toFun q (y, f)
  act_nat := fun σ f y => C.comp.nat σ (y, f)
  act_id := fun _ q x => C.comp_id q x
  act_comp := fun q g f z => (C.comp_assoc q z g f).symm

/-- Simplicial mapping space `Map_{SimpPSh C}(F, G)` for a small simplicial category `C : SimpCat.{0}`
(or general `C : SimpCat.{u}` yielding `SSet` in `Type u` when `u = 0`). -/
structure PShMapSimplex.{u} {C : SimpCat.{u}} (F G : SimpPSh C) (q : Nat) where
  toFun : ∀ (X : C.Obj) (r : Nat), (F.obj X).obj r → SimplexMap r q → (G.obj X).obj r
  nat_simp : ∀ {m n : Nat} (X : C.Obj) (τ : SimplexMap m n)
    (x : (F.obj X).obj n) (σ : SimplexMap n q),
    toFun X m ((F.obj X).map τ x) (SimplexMap.comp σ τ) = (G.obj X).map τ (toFun X n x σ)
  nat_act : ∀ {X Y : C.Obj} (r : Nat) (f : (C.Hom X Y).obj r)
    (y : (F.obj Y).obj r) (σ : SimplexMap r q),
    toFun X r (F.act r f y) σ = G.act r f (toFun Y r y σ)

def pshMapSSet {C : SimpCat.{0}} (F G : SimpPSh C) : SSet where
  obj := fun q => PShMapSimplex F G q
  map := fun ρ η =>
    { toFun := fun X r x σ => η.toFun X r x (SimplexMap.comp ρ σ)
      nat_simp := fun X τ x σ => η.nat_simp X τ x (SimplexMap.comp ρ σ)
      nat_act := fun r f y σ => η.nat_act r f y (SimplexMap.comp ρ σ) }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-! ## Section 4: Matching Families, Simplicial Descent, and the Canonical Topology -/

/-- A degree-`q` matching family for a simplicial presheaf `F` along a sieve `S` on `U`. -/
structure MatchFam.{u} {C : SimpCat.{u}} (F : SimpPSh C)
    {U : C.Obj} (S : Sieve C U) (q : Nat) where
  val : ∀ {V : C.Obj} (f : (C.Hom V U).obj 0), S.mem f → (F.obj V).obj q
  compat : ∀ {W V : C.Obj} (f : (C.Hom V U).obj 0) (hf : S.mem f) (g : (C.Hom W V).obj 0),
    F.act q ((C.Hom W V).map (toZeroMap q) g) (val f hf) = val (C.comp0 f g) (S.closed f g hf)

/-- Restriction of a `q`-simplex `x ∈ F(U)_q` to a matching family along `S`. -/
def resToMatch.{u} {C : SimpCat.{u}} (F : SimpPSh C)
    {U : C.Obj} (S : Sieve C U) (q : Nat) (x : (F.obj U).obj q) : MatchFam F S q where
  val := fun f _ => F.act q ((C.Hom _ U).map (toZeroMap q) f) x
  compat := fun f _ g => by
    rw [← F.act_comp]
    have h := C.comp.nat (toZeroMap q) (f, g)
    exact congrArg (fun k => F.act q k x) h

/-- Simplicial descent for `F` along a sieve `S` on `U`: in every simplicial degree `q`,
every matching family along `S` has a unique amalgamation in `F(U)_q`. -/
def IsSieveDescent.{u} {C : SimpCat.{u}} (F : SimpPSh C)
    {U : C.Obj} (S : Sieve C U) : Prop :=
  ∀ (q : Nat) (m : MatchFam F S q),
    ∃ (x : (F.obj U).obj q),
      resToMatch F S q x = m ∧
      ∀ (x' : (F.obj U).obj q), resToMatch F S q x' = m → x' = x

/-- A simplicial `J`-sheaf on a simplicial category `C`. -/
def IsSimpSheaf.{u} {C : SimpCat.{u}}
    (J : GrothendieckTopology C) (F : SimpPSh C) : Prop :=
  ∀ (U : C.Obj) (S : Sieve C U), J.cov U S → IsSieveDescent F S

/-- Canonical covering predicate on `C`: a sieve `S` on `U` is canonically covering iff
every pullback `f* S` satisfies simplicial descent for all representables `simpYoneda C W`. -/
def CanCov.{u} (C : SimpCat.{u}) (U : C.Obj) (S : Sieve C U) : Prop :=
  ∀ {V : C.Obj} (f : (C.Hom V U).obj 0) (W : C.Obj),
    IsSieveDescent (simpYoneda C W) (pullbackSieve S f)

/-! ## Section 5: Big Simplicial Presheaf ∞-Topos on a Small Category `G` -/

/-- Discrete simplicial category associated to a small 1-category `G`. -/
def smallCatToSimp (G : SmallCat) : SimpCat.{0} where
  Obj := G.Obj
  Hom := fun X Y => constSSet (G.Hom X Y)
  id := G.id
  comp :=
    { toFun := fun _ p => G.comp p.1 p.2
      nat := fun _ _ => rfl }
  id_comp := fun _ f => G.id_comp f
  comp_id := fun _ f => G.comp_id f
  comp_assoc := fun _ h g f => G.comp_assoc h g f

/-- The big simplicial presheaf ∞-topos `E = SimpPSh(G)` (`Obj : Type 1`, `Hom : SSet`). -/
def simpPShCat (G : SmallCat) : SimpCat.{1} where
  Obj := SimpPSh (smallCatToSimp G)
  Hom := fun X Y => pshMapSSet X Y
  id := fun _ =>
    PShMapSimplex.mk (fun _ _ x _ => x) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  comp :=
    { toFun := fun q p =>
        let p1 : PShMapSimplex _ _ q := p.1
        let p2 : PShMapSimplex _ _ q := p.2
        PShMapSimplex.mk
          (fun g r x σ => p1.toFun g r (p2.toFun g r x σ) σ)
          (fun g τ x σ => by rw [p2.nat_simp, p1.nat_simp])
          (fun r f y σ => by rw [p2.nat_act, p1.nat_act])
      nat := fun _ _ => rfl }
  id_comp := fun _ _ => rfl
  comp_id := fun _ _ => rfl
  comp_assoc := fun _ _ _ _ => rfl

/-- Tensor `X ⊗ Δ^r` in `simpPShCat G`. -/
def tensorSimplex (G : SmallCat) (X : SimpPSh (smallCatToSimp G)) (r : Nat) :
    SimpPSh (smallCatToSimp G) where
  obj := fun g => prodSSet (X.obj g) (stdSimplex r)
  act := fun q f p => (X.act q f p.1, p.2)
  act_nat := fun σ f p => by
    cases p with
    | mk a b => exact Prod.ext (X.act_nat σ f a) rfl
  act_id := fun g q p => by
    cases p with
    | mk a b => exact Prod.ext (X.act_id g q a) rfl
  act_comp := fun q h f p => by
    cases p with
    | mk a b => exact Prod.ext (X.act_comp q h f a) rfl

/-- Generating representable `y(g) ⊗ Δ^r` in `simpPShCat G`. -/
def genRep (G : SmallCat) (g : G.Obj) (r : Nat) : (simpPShCat G).Obj :=
  tensorSimplex G (simpYoneda (smallCatToSimp G) g) r

/-- The small-representable sieve on `X ∈ simpPShCat G`, consisting of all 0-morphisms
`h : T → X` factoring through some `y(g) ⊗ Δ^r → X`. -/
def repSieve (G : SmallCat) (X : (simpPShCat G).Obj) : Sieve (simpPShCat G) X where
  mem := fun {T} h =>
    ∃ (g : G.Obj) (r : Nat)
      (α : ((simpPShCat G).Hom (genRep G g r) X).obj 0)
      (β : ((simpPShCat G).Hom T (genRep G g r)).obj 0),
      (simpPShCat G).comp0 α β = h
  closed := fun {W T} h k hh => by
    rcases hh with ⟨g, r, α, β, hαβ⟩
    refine ⟨g, r, α, (simpPShCat G).comp0 β k, ?_⟩
    rw [SimpCat.comp0, SimpCat.comp0, ← (simpPShCat G).comp_assoc]
    exact congrArg (fun u => (simpPShCat G).comp0 u k) hαβ

/-- Induced `q`-simplex `y(g₁) → y(g₂)` in `simpPShCat G` from `f : g₁ → g₂` in `G`. -/
def repHom (G : SmallCat) {g₁ g₂ : G.Obj} (q : Nat) (f : G.Hom g₁ g₂) :
    ((simpPShCat G).Hom (simpYoneda (smallCatToSimp G) g₁) (simpYoneda (smallCatToSimp G) g₂)).obj q :=
  PShMapSimplex.mk
    (fun _ _ h _ => G.comp f h)
    (fun _ _ _ _ => rfl)
    (fun _ h k _ => (G.comp_assoc f k h).symm)

/-- Restriction functor `res : SimpPSh(simpPShCat G) → simpPShCat G` along `g ↦ y(g)`. -/
def resBigPSh (G : SmallCat) (Φ : SimpPSh (simpPShCat G)) : SimpPSh (smallCatToSimp G) where
  obj := fun g => Φ.obj (simpYoneda (smallCatToSimp G) g)
  act := fun q f y => Φ.act q (repHom G q f) y
  act_nat := fun σ f y => Φ.act_nat σ (repHom G _ f) y
  act_id := fun g q x => by
    have hid : repHom G q (G.id g) =
        ((simpPShCat G).Hom (simpYoneda (smallCatToSimp G) g) (simpYoneda (smallCatToSimp G) g)).map
          (toZeroMap q) ((simpPShCat G).id _) := by
      dsimp only [repHom, simpPShCat, pshMapSSet]
      congr; funext g' r h σ; exact G.id_comp h
    exact (congrArg (fun k => Φ.act q k x) hid).trans (Φ.act_id _ q x)
  act_comp := fun q f₂ f₁ z => by
    have hcomp : repHom G q (G.comp f₂ f₁) =
        (simpPShCat G).comp.toFun q (repHom G q f₂, repHom G q f₁) := by
      dsimp only [repHom, simpPShCat, pshMapSSet]
      congr; funext g' r h σ; exact G.comp_assoc f₂ f₁ h
    exact (congrArg (fun k => Φ.act q k z) hcomp).trans (Φ.act_comp q (repHom G q f₂) (repHom G q f₁) z)

/-- Canonical `k`-simplex `X → X ⊗ Δ^r` induced by `α : SimplexMap k r`. -/
def tensorIncl (G : SmallCat) (X : SimpPSh (smallCatToSimp G)) {r k : Nat} (α : SimplexMap k r) :
    ((simpPShCat G).Hom X (tensorSimplex G X r)).obj k :=
  PShMapSimplex.mk
    (fun _ _ y τ => (y, SimplexMap.comp α τ))
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)

/-- Canonical cotensor comparison map `Φ(X ⊗ Δ^r) → Φ(X)^{Δ^r}` for a simplicial presheaf `Φ`
on `simpPShCat G`. -/
def cotensorComparison (G : SmallCat) (Φ : SimpPSh (simpPShCat G))
    (X : SimpPSh (smallCatToSimp G)) (r : Nat) :
    SSetHom (Φ.obj (tensorSimplex G X r)) (cotensorSSet r (Φ.obj X)) where
  toFun := fun q x =>
    { toFun := fun k p =>
        Φ.act k (tensorIncl G X p.1) ((Φ.obj (tensorSimplex G X r)).map p.2 x)
      nat := fun τ p =>
        (congrArg (fun z => Φ.act _ (tensorIncl G X (SimplexMap.comp p.1 τ)) z)
          ((Φ.obj (tensorSimplex G X r)).map_comp p.2 τ x)).trans
          (Φ.act_nat τ (tensorIncl G X p.1) ((Φ.obj (tensorSimplex G X r)).map p.2 x)) }
  nat := fun σ x => by
    congr; funext k p
    exact congrArg (fun z => Φ.act k (tensorIncl G X p.1) z)
      ((Φ.obj (tensorSimplex G X r)).map_comp σ p.2 x).symm

/-- A simplicial presheaf `Φ` on `simpPShCat G` is cotensor-preserving if `Φ(X ⊗ Δ^r) ≅ Φ(X)^{Δ^r}`
via the canonical comparison map. -/
def IsCotensorPreserving (G : SmallCat) (Φ : SimpPSh (simpPShCat G)) : Prop :=
  ∀ (X : SimpPSh (smallCatToSimp G)) (r : Nat),
    ∃ (inv : SSetHom (cotensorSSet r (Φ.obj X)) (Φ.obj (tensorSimplex G X r))),
      SSetHom.comp inv (cotensorComparison G Φ X r) = SSetHom.id (Φ.obj (tensorSimplex G X r)) ∧
      SSetHom.comp (cotensorComparison G Φ X r) inv = SSetHom.id (cotensorSSet r (Φ.obj X))

/-- Constant simplicial presheaf on `UnitCat` corresponding to a simplicial set `A : SSet`. -/
def ssetObj (A : SSet) : SimpPSh (smallCatToSimp UnitCat) where
  obj := fun _ => A
  act := fun _ _ x => x
  act_nat := fun _ _ _ => rfl
  act_id := fun _ _ _ => rfl
  act_comp := fun _ _ _ _ => rfl

/-- Binary coproduct sieve `{inl, inr}` on `Δ⁰ ⊔ Δ⁰` in `simpPShCat UnitCat`. -/
def binaryCoprodSieve :
    Sieve (simpPShCat UnitCat) (ssetObj (coprodSSet (stdSimplex 0) (stdSimplex 0))) where
  mem := fun {T} h =>
    let h' : PShMapSimplex T (ssetObj (coprodSSet (stdSimplex 0) (stdSimplex 0))) 0 := h
    (∀ (r : Nat) (x : (T.obj ()).obj r) (σ : SimplexMap r 0),
      ∃ a, h'.toFun () r x σ = Sum.inl a) ∨
    (∀ (r : Nat) (x : (T.obj ()).obj r) (σ : SimplexMap r 0),
      ∃ b, h'.toFun () r x σ = Sum.inr b)
  closed := fun {W T} h k hh => by
    let k' : PShMapSimplex W T 0 := k
    cases hh with
    | inl hl => exact Or.inl (fun r x σ => hl r (k'.toFun () r x σ) σ)
    | inr hr => exact Or.inr (fun r x σ => hr r (k'.toFun () r x σ) σ)

/-! ## Section 6: Main Theorem -/

/-- **Main Theorem (MO 83351 — Canonical Topology for Big ∞-Topoi)**:
1. **Canonical Topology & Universal Subcanonicity**:
   Every locally small simplicial category `C : SimpCat.{u}` carries a canonical Grothendieck
   topology `J_can` with covering predicate `CanCov C`, every representable simplicial
   presheaf `simpYoneda C W` is a `J_can`-sheaf, and `J_can` is the finest subcanonical
   Grothendieck topology on `C`.
2. **Simplicial Yoneda Lemma**:
   For every small simplicial category `C : SimpCat.{0}`, object `W : C.Obj`, and
   `F : SimpPSh C`, `pshMapSSet (simpYoneda C W) F ≅ F.obj W` in `SSet`.
3. **Big-Site Equivalence `Sh_{J_can}(E) ≃ E`**:
   For every small category `G`, letting `E = simpPShCat G` and `J_can` its canonical
   topology:
   - Every `X : E.Obj` is covered in `J_can` by the small-representable sieve `repSieve G X`;
   - Every representable `simpYoneda E X` is a cotensor-preserving `J_can`-sheaf;
   - `resBigPSh G (simpYoneda E X) ≅ X` for all `X : E.Obj`;
   - `simpYoneda E (resBigPSh G Φ) ≅ Φ` for every cotensor-preserving `J_can`-sheaf `Φ` on `E`.
4. **Strict Fineness & Non-Degeneracy on `SSet = simpPShCat UnitCat`**:
   For `E = simpPShCat UnitCat`, `CanCov E` is strictly finer than `trivTopology E`
   (both `emptySieve E (ssetObj emptySSet)` and `binaryCoprodSieve` are in `CanCov E`
   but not in `trivTopology E`), and there exists a simplicial presheaf on `E` that is
   a `trivTopology E`-sheaf but not a `CanCov E`-sheaf. -/
theorem main :
    -- Part 1: Canonical topology exists, is subcanonical, and is the finest subcanonical topology
    -- (for both small simplicial sites SimpCat.{0} and big locally small ∞-topoi SimpCat.{1})
    ((∀ (C : SimpCat.{0}),
      ∃ (J_can : GrothendieckTopology C),
        (∀ U S, J_can.cov U S ↔ CanCov C U S) ∧
        (∀ W : C.Obj, IsSimpSheaf J_can (simpYoneda C W)) ∧
        (∀ (J : GrothendieckTopology C),
          (∀ W : C.Obj, IsSimpSheaf J (simpYoneda C W)) ↔
          (∀ U S, J.cov U S → J_can.cov U S))) ∧
     (∀ (C : SimpCat.{1}),
      ∃ (J_can : GrothendieckTopology C),
        (∀ U S, J_can.cov U S ↔ CanCov C U S) ∧
        (∀ W : C.Obj, IsSimpSheaf J_can (simpYoneda C W)) ∧
        (∀ (J : GrothendieckTopology C),
          (∀ W : C.Obj, IsSimpSheaf J (simpYoneda C W)) ↔
          (∀ U S, J.cov U S → J_can.cov U S)))) ∧
    -- Part 2: Simplicial Yoneda lemma
    (∀ (C : SimpCat.{0}) (W : C.Obj) (F : SimpPSh C),
      SSetIso (pshMapSSet (simpYoneda C W) F) (F.obj W)) ∧
    -- Part 3: Big-site equivalence Sh_{J_can}(E) ≃ E for E = simpPShCat G
    (∀ (G : SmallCat),
      ∃ (J_can : GrothendieckTopology (simpPShCat G)),
        (∀ U S, J_can.cov U S ↔ CanCov (simpPShCat G) U S) ∧
        (∀ X : (simpPShCat G).Obj, J_can.cov X (repSieve G X)) ∧
        (∀ X : (simpPShCat G).Obj,
          IsCotensorPreserving G (simpYoneda (simpPShCat G) X) ∧
          IsSimpSheaf J_can (simpYoneda (simpPShCat G) X)) ∧
        (∀ X : (simpPShCat G).Obj, SimpPShIso (resBigPSh G (simpYoneda (simpPShCat G) X)) X) ∧
        (∀ Φ : SimpPSh (simpPShCat G),
          IsCotensorPreserving G Φ → IsSimpSheaf J_can Φ →
          SimpPShIso (simpYoneda (simpPShCat G) (resBigPSh G Φ)) Φ)) ∧
    -- Part 4: Strict fineness and non-degeneracy on SSet = simpPShCat UnitCat
    (CanCov (simpPShCat UnitCat) (ssetObj emptySSet) (emptySieve (simpPShCat UnitCat) (ssetObj emptySSet)) ∧
      ¬ (trivTopology (simpPShCat UnitCat)).cov (ssetObj emptySSet) (emptySieve (simpPShCat UnitCat) (ssetObj emptySSet)) ∧
      CanCov (simpPShCat UnitCat) (ssetObj (coprodSSet (stdSimplex 0) (stdSimplex 0))) binaryCoprodSieve ∧
      ¬ (trivTopology (simpPShCat UnitCat)).cov (ssetObj (coprodSSet (stdSimplex 0) (stdSimplex 0))) binaryCoprodSieve ∧
      ∃ (Φ : SimpPSh (simpPShCat UnitCat)),
        IsSimpSheaf (trivTopology (simpPShCat UnitCat)) Φ ∧
        ¬ (∀ U S, CanCov (simpPShCat UnitCat) U S → IsSieveDescent Φ S)) := by
  sorry

end OMA.S_mo_83351

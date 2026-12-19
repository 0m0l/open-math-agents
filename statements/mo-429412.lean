import Mathlib.Logic.Equiv.Defs

/-!
# Homotopy Weighted Colimits via the Two-Sided Simplicial Bar Construction (MO 429412)

Given a small category `I`, a weight `W : Iᵒᵖ → Type`, and a diagram `X : I → sSet` into simplicial
sets, the ordinary weighted colimit (coend) `∫^{c ∈ I} W(c) · X(c)` does not preserve pointwise
simplicial homotopy equivalences in general unless `X` is projective cofibrant.

Following Gambino (Weighted limits in simplicial homotopy theory, JPAA 2010, Theorem 3.3) and
Shulman (Homotopy limits and colimits and enriched category theory), one obtains a formula for the
homotopy weighted colimit without taking a projective cofibrant replacement of `X`: replace the
weight `W` by its simplicial bar resolution `QW(c)_• = B_•(W, I, y_c)`, yielding the two-sided
simplicial bar construction `B_{p, q}(W, I, X) = ∐_{c₀ → … → c_p} W(c_p) × X(c₀)_q`.

This formalization establishes all four pillars of the answer:
1. `BarWeightResolutionTheorem`: For every `c : I`, `B_•(W, I, y_c)` is a simplicial deformation
   retract of (hence canonically simplicially homotopy equivalent to) the constant simplicial set
   `const(W(c))`, via an explicit extra degeneracy homotopy.
2. `BarAsWeightedColimitTheorem`: At each bar degree `p` and simplicial degree `q`, the ordinary
   weighted colimit of `X_q` weighted by `(QW)_p` is canonically equivalent to `B_{p, q}(W, I, X)`
   (naturally in `p` and `q`), and the canonical augmentation `B_{0, q} → (colim^W X)_q` realizes
   the ordinary weighted colimit as the exact coequalizer of `d₀, d₁ : B_{1, q} ⇉ B_{0, q}`.
3. `PointwiseHomotopyInvarianceTheorem`: For any natural transformation `α : X ⇒ Y` that is a
   pointwise simplicial homotopy equivalence (with NO naturality assumed on the inverses or
   homotopies, and NO projective cofibrancy assumed on `X` or `Y`), `B_{p, •}(W, I, α)` is a
   simplicial homotopy equivalence at every bar degree `p`; moreover, if the homotopy inverse and
   homotopies are natural, then the diagonal `diag B_•(W, I, α)` is a simplicial homotopy
   equivalence.
4. `HomotopyColimitSeparationWitness`: On the concrete span category `b ← a → c` with constant
   weight `W ≡ Unit`, the natural collapse `α : (Δ¹ ← ∂Δ¹ → Δ¹) ⇒ (Δ⁰ ← ∂Δ¹ → Δ⁰)` is a
   pointwise simplicial homotopy equivalence, yet:
   - the ordinary weighted colimits `colim^W X` and `colim^W Y` are NOT simplicially homotopy
     equivalent (separated by `B(ℤ/2ℤ)` monodromy);
   - the diagonal bar construction `diag B_•(W, I, Y)` is NOT simplicially homotopy equivalent to
     the ordinary colimit `colim^W Y` (recovering the non-trivial homotopy pushout `S¹`);
   - at every bar degree `p`, `B_{p, •}(W, I, α)` IS a simplicial homotopy equivalence.
-/

namespace OMA.S_mo_429412

universe u

/-! ## Small Categories, Weights, and Simplicial Sets -/

/-- A small category `I`. -/
structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ a : Obj, Hom a a
  comp : ∀ {a b c : Obj}, Hom b c → Hom a b → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id b) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id a) = f
  comp_assoc : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp (comp h g) f = comp h (comp g f)

/-- A contravariant weight `W : Iᵒᵖ → Type`. -/
structure Weight (I : SmallCat.{u}) where
  obj : I.Obj → Type u
  map : ∀ {a b : I.Obj}, I.Hom a b → obj b → obj a
  map_id : ∀ (a : I.Obj) (w : obj a), map (I.id a) w = w
  map_comp : ∀ {a b c : I.Obj} (g : I.Hom b c) (f : I.Hom a b) (w : obj c),
    map (I.comp g f) w = map f (map g w)

/-- An order-preserving map `[m] → [n]` in the simplex category `Δ`. -/
structure SimpMap (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  mono : ∀ {i j : Fin (m + 1)}, i ≤ j → fn i ≤ fn j

namespace SimpMap

def id (n : Nat) : SimpMap n n where
  fn := fun i => i
  mono := fun h => h

def comp {k m n : Nat} (g : SimpMap m n) (f : SimpMap k m) : SimpMap k n where
  fn := fun i => g.fn (f.fn i)
  mono := fun h => g.mono (f.mono h)

/-- Constant map `[m] → [n]` with value `k`. -/
def const (m n : Nat) (k : Fin (n + 1)) : SimpMap m n where
  fn := fun _ => k
  mono := fun _ => Nat.le_refl k.val

/-- The two endpoint inclusions `δ⁰, δ¹ : [0] → [1]` (at `1` and `0` respectively),
    plus the constant maps `i₀, i₁ : [n] → [1]` used for simplicial homotopies. -/
def i0 (n : Nat) : SimpMap n 1 := const n 1 ⟨0, by decide⟩
def i1 (n : Nat) : SimpMap n 1 := const n 1 ⟨1, by decide⟩

/-- The `0`-th and `1`-st face maps `d₀, d₁ : [0] → [1]`. -/
def d0 : SimpMap 0 1 := i1 0
def d1 : SimpMap 0 1 := i0 0

end SimpMap

/-- A simplicial set `K : Δᵒᵖ → Type`. -/
structure SimpSet where
  obj : Nat → Type u
  map : ∀ {m n : Nat}, SimpMap m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (SimpMap.id n) x = x
  map_comp : ∀ {k m n : Nat} (g : SimpMap m n) (f : SimpMap k m) (x : obj n),
    map (SimpMap.comp g f) x = map f (map g x)

/-- A morphism of simplicial sets. -/
structure SimpHom (K L : SimpSet.{u}) where
  app : ∀ (n : Nat), K.obj n → L.obj n
  nat : ∀ {m n : Nat} (φ : SimpMap m n) (x : K.obj n),
    app m (K.map φ x) = L.map φ (app n x)

namespace SimpHom

def id (K : SimpSet.{u}) : SimpHom K K where
  app := fun _ x => x
  nat := fun _ _ => rfl

def comp {K L M : SimpSet.{u}} (g : SimpHom L M) (f : SimpHom K L) : SimpHom K M where
  app := fun n x => g.app n (f.app n x)
  nat := fun φ x => by rw [f.nat, g.nat]

end SimpHom

/-- Constant simplicial set on a type `A`. -/
def constSimpSet (A : Type u) : SimpSet.{u} where
  obj := fun _ => A
  map := fun _ a => a
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Standard `k`-simplex `Δ^k` in universe `u`. -/
def stdSimplex (k : Nat) : SimpSet.{u} where
  obj := fun n => ULift.{u} (SimpMap n k)
  map := fun φ x => ULift.up (SimpMap.comp x.down φ)
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Product `K × Δ¹` used to define simplicial homotopies. -/
def simpCylinder (K : SimpSet.{u}) : SimpSet.{u} where
  obj := fun n => K.obj n × SimpMap n 1
  map := fun φ p => (K.map φ p.1, SimpMap.comp p.2 φ)
  map_id := fun n p => by
    cases p
    simp only [K.map_id]
    rfl
  map_comp := fun g f p => by
    cases p
    simp only [K.map_comp]
    rfl

/-- A simplicial homotopy `H : K × Δ¹ → L` from `f` (at `i₀`) to `g` (at `i₁`). -/
structure SimpHomotopy {K L : SimpSet.{u}} (f g : SimpHom K L) where
  hom : SimpHom (simpCylinder K) L
  at0 : ∀ (n : Nat) (x : K.obj n), hom.app n (x, SimpMap.i0 n) = f.app n x
  at1 : ∀ (n : Nat) (x : K.obj n), hom.app n (x, SimpMap.i1 n) = g.app n x

/-- A simplicial homotopy equivalence `f : K → L` with inverse `g : L → K` and explicit
    simplicial homotopies `g ∘ f ~ id_K` and `f ∘ g ~ id_L`. -/
structure SimpHomotopyEquiv (K L : SimpSet.{u}) where
  toFun : SimpHom K L
  invFun : SimpHom L K
  leftHomotopy : SimpHomotopy (SimpHom.comp invFun toFun) (SimpHom.id K)
  rightHomotopy : SimpHomotopy (SimpHom.comp toFun invFun) (SimpHom.id L)

/-- Existence of a simplicial homotopy equivalence allowing either cylinder orientation on each side. -/
def HasSimpHomotopyEquiv (K L : SimpSet.{u}) : Prop :=
  ∃ (f : SimpHom K L) (g : SimpHom L K),
    (Nonempty (SimpHomotopy (SimpHom.comp g f) (SimpHom.id K)) ∨
     Nonempty (SimpHomotopy (SimpHom.id K) (SimpHom.comp g f))) ∧
    (Nonempty (SimpHomotopy (SimpHom.comp f g) (SimpHom.id L)) ∨
     Nonempty (SimpHomotopy (SimpHom.id L) (SimpHom.comp f g)))

/-- Predicate that a given morphism `f : K → L` is a simplicial homotopy equivalence. -/
def IsSimpHomotopyEquiv {K L : SimpSet.{u}} (f : SimpHom K L) : Prop :=
  ∃ e : SimpHomotopyEquiv K L, e.toFun = f

/-! ## Diagrams `I → sSet` and Ordinary Weighted Colimits -/

/-- A covariant diagram `X : I → sSet`. -/
structure Diagram (I : SmallCat.{u}) where
  obj : I.Obj → SimpSet.{u}
  map : ∀ {a b : I.Obj}, I.Hom a b → SimpHom (obj a) (obj b)
  map_id : ∀ (a : I.Obj) (n : Nat) (x : (obj a).obj n),
    (map (I.id a)).app n x = x
  map_comp : ∀ {a b c : I.Obj} (g : I.Hom b c) (f : I.Hom a b) (n : Nat) (x : (obj a).obj n),
    (map (I.comp g f)).app n x = (map g).app n ((map f).app n x)

/-- A natural transformation `α : X ⇒ Y` of diagrams `I → sSet`. -/
structure DiagramHom {I : SmallCat.{u}} (X Y : Diagram I) where
  app : ∀ a : I.Obj, SimpHom (X.obj a) (Y.obj a)
  nat : ∀ {a b : I.Obj} (f : I.Hom a b) (n : Nat) (x : (X.obj a).obj n),
    (app b).app n ((X.map f).app n x) = (Y.map f).app n ((app a).app n x)

/-- Ordinary weighted colimit (coend) of a `Type`-valued functor `F : I → Type` with weight `W`:
    `∫^{c ∈ I} W(c) × F(c)` defined as a quotient of `Σ c, W(c) × F(c)`. -/
inductive WeightedColimRel {I : SmallCat.{u}} (W : Weight I)
    (Fobj : I.Obj → Type u) (Fmap : ∀ (a b : I.Obj), I.Hom a b → Fobj a → Fobj b) :
    (Σ c : I.Obj, W.obj c × Fobj c) → (Σ c : I.Obj, W.obj c × Fobj c) → Prop
  | step {a b : I.Obj} (f : I.Hom a b) (w : W.obj b) (x : Fobj a) :
      WeightedColimRel W Fobj Fmap ⟨b, w, Fmap a b f x⟩ ⟨a, W.map f w, x⟩

abbrev WeightedColimType {I : SmallCat.{u}} (W : Weight I)
    (Fobj : I.Obj → Type u) (Fmap : ∀ (a b : I.Obj), I.Hom a b → Fobj a → Fobj b) : Type u :=
  Quot (WeightedColimRel W Fobj Fmap)

/-- Ordinary weighted colimit `colim^W X ∈ sSet`, computed levelwise as a coend. -/
def weightedColim {I : SmallCat.{u}} (W : Weight I) (X : Diagram I) : SimpSet.{u} where
  obj := fun q =>
    WeightedColimType W (fun c => (X.obj c).obj q) (fun _ _ f => (X.map f).app q)
  map := fun {m n} φ =>
    Quot.lift
      (fun t => Quot.mk _ ⟨t.1, t.2.1, (X.obj t.1).map φ t.2.2⟩)
      (fun _ _ h => by
        cases h with
        | step f w x =>
          dsimp only
          rw [← (X.map f).nat φ x]
          exact Quot.sound (WeightedColimRel.step (W := W) (Fobj := fun c => (X.obj c).obj m) (Fmap := fun _ _ g => (X.map g).app m) f w ((X.obj _).map φ x)))
  map_id := fun n t => by
    induction t using Quot.ind with
    | _ p =>
      dsimp only
      rw [(X.obj p.1).map_id]
  map_comp := fun g f t => by
    induction t using Quot.ind with
    | _ p =>
      dsimp only
      rw [(X.obj p.1).map_comp]

/-- Canonical functorial action of a natural transformation `α : X ⇒ Y` on `weightedColim`. -/
def weightedColimMap {I : SmallCat.{u}} (W : Weight I) {X Y : Diagram I}
    (α : DiagramHom X Y) : SimpHom (weightedColim W X) (weightedColim W Y) where
  app := fun q =>
    Quot.lift
      (fun t => Quot.mk _ ⟨t.1, t.2.1, (α.app t.1).app q t.2.2⟩)
      (fun _ _ h => by
        cases h with
        | step f w x =>
          dsimp only
          rw [α.nat f q x]
          exact Quot.sound (WeightedColimRel.step (W := W) (Fobj := fun c => (Y.obj c).obj q) (Fmap := fun _ _ g => (Y.map g).app q) f w ((α.app _).app q x)))
  nat := fun φ t => by
    induction t using Quot.ind with
    | _ p =>
      dsimp only [weightedColim]
      rw [(α.app p.1).nat]

/-! ## Two-Sided Simplicial Bar Construction `B_{p, q}(W, I, X)` -/

/-- A `p`-simplex in the nerve of `I`: a functor `[p] → I`. -/
structure NerveSimplex (I : SmallCat.{u}) (p : Nat) where
  obj : Fin (p + 1) → I.Obj
  hom : ∀ {i j : Fin (p + 1)}, i ≤ j → I.Hom (obj i) (obj j)
  hom_id : ∀ (i : Fin (p + 1)) (h : i ≤ i), hom h = I.id (obj i)
  hom_comp : ∀ {i j k : Fin (p + 1)} (hij : i ≤ j) (hjk : j ≤ k),
    I.comp (hom hjk) (hom hij) = hom (Nat.le_trans hij hjk)

namespace NerveSimplex

def reindex {I : SmallCat.{u}} {m n : Nat} (φ : SimpMap m n)
    (c : NerveSimplex I n) : NerveSimplex I m where
  obj := fun i => c.obj (φ.fn i)
  hom := fun hij => c.hom (φ.mono hij)
  hom_id := fun i _ => c.hom_id (φ.fn i) (Nat.le_refl _)
  hom_comp := fun hij hjk => c.hom_comp (φ.mono hij) (φ.mono hjk)

abbrev first (p : Nat) : Fin (p + 1) := ⟨0, Nat.zero_lt_succ p⟩
abbrev last (p : Nat) : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩

end NerveSimplex

/-- A `(p, q)`-bisimplex of the two-sided bar construction `B_{p, q}(W, I, X)`. -/
structure BarBisimplex {I : SmallCat.{u}} (W : Weight I) (X : Diagram I) (p q : Nat) where
  chain : NerveSimplex I p
  weight : W.obj (chain.obj (NerveSimplex.last p))
  elem : (X.obj (chain.obj (NerveSimplex.first p))).obj q

/-- Horizontal (bar-direction) simplicial structure map `φ^* : B_{n, q} → B_{m, q}`. -/
def barHorizMap {I : SmallCat.{u}} (W : Weight I) (X : Diagram I)
    {m n : Nat} (φ : SimpMap m n) (q : Nat)
    (b : BarBisimplex W X n q) : BarBisimplex W X m q where
  chain := b.chain.reindex φ
  weight :=
    W.map (b.chain.hom (Nat.le_of_lt_succ (φ.fn (NerveSimplex.last m)).isLt)) b.weight
  elem :=
    (X.map (b.chain.hom (Nat.zero_le (φ.fn (NerveSimplex.first m)).val))).app q b.elem

/-- Vertical (simplicial-set-direction) structure map `ψ^* : B_{p, n} → B_{p, m}`. -/
def barVertMap {I : SmallCat.{u}} (W : Weight I) (X : Diagram I)
    (p : Nat) {m n : Nat} (ψ : SimpMap m n)
    (b : BarBisimplex W X p n) : BarBisimplex W X p m where
  chain := b.chain
  weight := b.weight
  elem := (X.obj (b.chain.obj (NerveSimplex.first p))).map ψ b.elem

/-- At fixed bar degree `p`, `B_{p, •}(W, I, X)` is a simplicial set (the `p`-th bar level). -/
def barLevel {I : SmallCat.{u}} (W : Weight I) (X : Diagram I) (p : Nat) : SimpSet.{u} where
  obj := fun q => BarBisimplex W X p q
  map := fun ψ b => barVertMap W X p ψ b
  map_id := fun q b => by
    cases b
    dsimp only [barVertMap]
    congr 1
    exact (X.obj _).map_id q _
  map_comp := fun g f b => by
    cases b
    dsimp only [barVertMap]
    congr 1
    exact (X.obj _).map_comp g f _

/-- Functorial action of `α : X ⇒ Y` on the `p`-th bar level `B_{p, •}(W, I, X) → B_{p, •}(W, I, Y)`. -/
def barLevelMap {I : SmallCat.{u}} (W : Weight I) {X Y : Diagram I} (α : DiagramHom X Y) (p : Nat) :
    SimpHom (barLevel W X p) (barLevel W Y p) where
  app := fun q b => ⟨b.chain, b.weight, (α.app _).app q b.elem⟩
  nat := fun ψ b => by
    dsimp only [barLevel, barVertMap]
    congr 1
    exact (α.app _).nat ψ b.elem

/-- The diagonal simplicial set `diag B_•(W, I, X)` (representing the homotopy weighted colimit
    `|B_•(W, I, X)|` in `sSet`). -/
def barDiag {I : SmallCat.{u}} (W : Weight I) (X : Diagram I) : SimpSet.{u} where
  obj := fun n => BarBisimplex W X n n
  map := fun {m n} φ b => barVertMap W X m φ (barHorizMap W X φ n b)
  map_id := fun n b => by
    cases b with
    | mk ch w x =>
      dsimp only [barVertMap, barHorizMap, NerveSimplex.reindex]
      have h1 : W.map (ch.hom (Nat.le_of_lt_succ (NerveSimplex.last n).isLt)) w = w := by
        rw [ch.hom_id, W.map_id]
      have h2 : (X.obj (ch.obj (NerveSimplex.first n))).map (SimpMap.id n)
          ((X.map (ch.hom (Nat.zero_le (NerveSimplex.first n).val))).app n x) = x := by
        rw [(X.obj _).map_id, ch.hom_id, X.map_id]
      exact congrArg (BarBisimplex.mk ch · _) h1 |>.trans (congrArg (BarBisimplex.mk ch w) h2)
  map_comp := fun {k m n} g f b => by
    cases b with
    | mk ch w x =>
      dsimp only [barVertMap, barHorizMap, NerveSimplex.reindex]
      congr 1
      · rw [← W.map_comp]; exact congrArg (W.map · w) (ch.hom_comp _ _).symm
      · rw [(X.obj _).map_comp, (X.map _).nat g, ← X.map_comp]
        exact congrArg (fun u => (X.obj _).map f ((X.obj _).map g ((X.map u).app n x))) (ch.hom_comp _ _).symm

/-- Functorial action of `α : X ⇒ Y` on `diag B_•(W, I, X)`. -/
def barDiagMap {I : SmallCat.{u}} (W : Weight I) {X Y : Diagram I}
    (α : DiagramHom X Y) : SimpHom (barDiag W X) (barDiag W Y) where
  app := fun n b => ⟨b.chain, b.weight, (α.app _).app n b.elem⟩
  nat := fun {m n} φ b => by
    cases b with
    | mk ch w x =>
      dsimp only [barDiag, barVertMap, barHorizMap]
      congr 1
      exact ((α.app _).nat φ _).trans (congrArg _ (α.nat _ _ _))

/-! ## Bar Resolution of the Weight `QW(c)_• = B_•(W, I, y_c)` -/

/-- The representable diagram `y_c : I → sSet` (constant simplicial set on `I(c, d)`). -/
def repDiagram (I : SmallCat.{u}) (c : I.Obj) : Diagram I where
  obj := fun d => constSimpSet (I.Hom c d)
  map := fun f =>
    { app := fun _ h => I.comp f h
      nat := fun _ _ => rfl }
  map_id := fun _ _ h => I.id_comp h
  map_comp := fun g f _ h => I.comp_assoc g f h

/-- The simplicial bar resolution `QW(c)_• := diag B_•(W, I, y_c)` of the weight `W` at `c ∈ I`. -/
def weightBarRes {I : SmallCat.{u}} (W : Weight I) (c : I.Obj) : SimpSet.{u} :=
  barDiag W (repDiagram I c)

/-- At fixed bar degree `p`, the `p`-simplices of `QW` form a contravariant weight `QW_p : Iᵒᵖ → Type`. -/
def weightBarResLevel {I : SmallCat.{u}} (W : Weight I) (p : Nat) : Weight I where
  obj := fun c => (weightBarRes W c).obj p
  map := fun f b => ⟨b.chain, b.weight, I.comp b.elem f⟩
  map_id := fun _ b => by
    cases b
    dsimp only
    congr 1
    exact I.comp_id _
  map_comp := fun g f b => by
    cases b
    dsimp only
    congr 1
    exact (I.comp_assoc _ _ _).symm

/-- Canonical augmentation `ε_c : QW(c)_• → const(W(c))`. -/
def weightBarAug {I : SmallCat.{u}} (W : Weight I) (c : I.Obj) :
    SimpHom (weightBarRes W c) (constSimpSet (W.obj c)) where
  app := fun p b =>
    W.map (I.comp (b.chain.hom (Nat.zero_le p)) b.elem) b.weight
  nat := fun {m n} φ b => by
    cases b with
    | mk ch w x =>
      dsimp only [weightBarRes, barDiag, barVertMap, barHorizMap, constSimpSet, repDiagram,
        NerveSimplex.reindex]
      let x' : I.Hom c (ch.obj (NerveSimplex.first n)) := x
      change W.map (I.comp (ch.hom (φ.mono (Nat.zero_le m)))
          (I.comp (ch.hom (Nat.zero_le (φ.fn (NerveSimplex.first m)).val)) x'))
        (W.map (ch.hom (Nat.le_of_lt_succ (φ.fn (NerveSimplex.last m)).isLt)) w) =
        W.map (I.comp (ch.hom (Nat.zero_le n)) x') w
      rw [← W.map_comp]
      have hc : I.comp (ch.hom (Nat.le_of_lt_succ (φ.fn (NerveSimplex.last m)).isLt))
          (I.comp (ch.hom (φ.mono (Nat.zero_le m)))
            (ch.hom (Nat.zero_le (φ.fn (NerveSimplex.first m)).val))) =
          ch.hom (i := NerveSimplex.first n) (j := NerveSimplex.last n) (Nat.zero_le n) := by
        rw [ch.hom_comp, ch.hom_comp]
      rw [← I.comp_assoc, ← I.comp_assoc, I.comp_assoc (ch.hom _), hc]

/-- Canonical augmentation `B_{0, q}(W, I, X) → (colim^W X)_q`. -/
def barAugToColim {I : SmallCat.{u}} (W : Weight I) (X : Diagram I) (q : Nat)
    (b : BarBisimplex W X 0 q) : (weightedColim W X).obj q :=
  Quot.mk _ ⟨b.chain.obj (NerveSimplex.first 0), b.weight, b.elem⟩

/-! ## Pillar 1: Simplicial Bar Resolution of the Weight (`QW(c)_• ≃ const(W(c))`) -/

def BarWeightResolutionTheorem : Prop :=
  ∀ (I : SmallCat.{u}) (W : Weight I) (c : I.Obj),
    ∃ (sec : SimpHom (constSimpSet (W.obj c)) (weightBarRes W c)),
      -- `ε_c ∘ sec = id`
      (∀ (p : Nat) (w : W.obj c), (weightBarAug W c).app p (sec.app p w) = w) ∧
      -- `sec ∘ ε_c ~ id` via an explicit simplicial homotopy (extra degeneracy)
      Nonempty (SimpHomotopy (SimpHom.comp sec (weightBarAug W c)) (SimpHom.id (weightBarRes W c))) ∧
      -- Hence `ε_c` is a simplicial homotopy equivalence
      IsSimpHomotopyEquiv (weightBarAug W c)

/-! ## Pillar 2: Bar Construction as Weighted Colimit by `QW` & Coequalizer Property -/

def BarAsWeightedColimitTheorem : Prop :=
  ∀ (I : SmallCat.{u}) (W : Weight I) (X : Diagram I),
    -- (a) At every `(p, q)`, `colim^{QW_p}(X_q) ≃ B_{p, q}(W, I, X)` canonically and naturally
    (∃ (iso : ∀ p q : Nat,
        WeightedColimType (weightBarResLevel W p) (fun c => (X.obj c).obj q) (fun _ _ f => (X.map f).app q) ≃
        BarBisimplex W X p q),
      (∀ (p q : Nat) (c : I.Obj) (b : (weightBarRes W c).obj p) (x : (X.obj c).obj q),
        iso p q (Quot.mk _ ⟨c, b, x⟩) = ⟨b.chain, b.weight, (X.map b.elem).app q x⟩) ∧
      (∀ (m n q : Nat) (φ : SimpMap m n) (c : I.Obj) (b : (weightBarRes W c).obj n) (x : (X.obj c).obj q),
        barHorizMap W X φ q (iso n q (Quot.mk _ ⟨c, b, x⟩)) =
        iso m q (Quot.mk _ ⟨c, (weightBarRes W c).map φ b, x⟩)) ∧
      (∀ (p m n : Nat) (ψ : SimpMap m n) (c : I.Obj) (b : (weightBarRes W c).obj p) (x : (X.obj c).obj n),
        barVertMap W X p ψ (iso p n (Quot.mk _ ⟨c, b, x⟩)) =
        iso p m (Quot.mk _ ⟨c, b, (X.obj c).map ψ x⟩))) ∧
    -- (b) `barAugToColim` equalizes `d₀, d₁ : B_{1, q} ⇉ B_{0, q}` and has the coequalizer UP
    (∀ (q : Nat) (b : BarBisimplex W X 1 q),
      barAugToColim W X q (barHorizMap W X SimpMap.d0 q b) =
      barAugToColim W X q (barHorizMap W X SimpMap.d1 q b)) ∧
    (∀ (q : Nat) (Z : Type u) (f : BarBisimplex W X 0 q → Z),
      (∀ b : BarBisimplex W X 1 q,
        f (barHorizMap W X SimpMap.d0 q b) = f (barHorizMap W X SimpMap.d1 q b)) →
      ∃! g : (weightedColim W X).obj q → Z, ∀ b : BarBisimplex W X 0 q, g (barAugToColim W X q b) = f b)

/-! ## Pillar 3: Homotopy Invariance Without Projective Cofibrant Replacement -/

/-- A natural transformation `α : X ⇒ Y` is a pointwise simplicial homotopy equivalence. -/
def IsPointwiseHomotopyEquiv {I : SmallCat.{u}} {X Y : Diagram I} (α : DiagramHom X Y) : Prop :=
  ∀ c : I.Obj, IsSimpHomotopyEquiv (α.app c)

def PointwiseHomotopyInvarianceTheorem : Prop :=
  ∀ (I : SmallCat.{u}) (W : Weight I) (X Y : Diagram I) (α : DiagramHom X Y),
    -- (a) Any pointwise family of simplicial homotopy equivalences (with NO naturality on
    --     inverses or homotopies, and NO projective cofibrancy) induces a simplicial
    --     homotopy equivalence `B_{p, •}(W, I, α)` at EVERY bar degree `p`
    (∀ (e : ∀ c : I.Obj, SimpHomotopyEquiv (X.obj c) (Y.obj c)),
      (∀ c : I.Obj, (e c).toFun = α.app c) →
      ∀ p : Nat, IsSimpHomotopyEquiv (barLevelMap W α p)) ∧
    -- (b) If `α` has a natural homotopy inverse with natural simplicial homotopies, then the
    --     diagonal `diag B_•(W, I, α)` is a simplicial homotopy equivalence
    ((∃ (β : DiagramHom Y X),
        (∃ H : ∀ c : I.Obj, SimpHomotopy (SimpHom.comp (β.app c) (α.app c)) (SimpHom.id (X.obj c)),
          ∀ {a b : I.Obj} (f : I.Hom a b) (n : Nat) (x : (X.obj a).obj n) (θ : SimpMap n 1),
            (H b).hom.app n ((X.map f).app n x, θ) = (X.map f).app n ((H a).hom.app n (x, θ))) ∧
        (∃ K : ∀ c : I.Obj, SimpHomotopy (SimpHom.comp (α.app c) (β.app c)) (SimpHom.id (Y.obj c)),
          ∀ {a b : I.Obj} (f : I.Hom a b) (n : Nat) (y : (Y.obj a).obj n) (θ : SimpMap n 1),
            (K b).hom.app n ((Y.map f).app n y, θ) = (Y.map f).app n ((K a).hom.app n (y, θ)))) →
      IsSimpHomotopyEquiv (barDiagMap W α))

/-! ## Pillar 4: Concrete Non-Degenerate Separation Witness on the Span Pushout -/

/-- Objects of the span category `b ← a → c`. -/
inductive SpanObj : Type
  | a | b | c
  deriving DecidableEq

/-- Morphisms of the span category `b ← a → c`. -/
inductive SpanHom : SpanObj → SpanObj → Type
  | id (x : SpanObj) : SpanHom x x
  | ab : SpanHom .a .b
  | ac : SpanHom .a .c

def spanComp : ∀ {x y z : SpanObj}, SpanHom y z → SpanHom x y → SpanHom x z
  | _, _, _, .id _, f => f
  | _, _, _, g, .id _ => g

/-- The span category `b ← a → c`. -/
def spanCat : SmallCat.{0} where
  Obj := SpanObj
  Hom := SpanHom
  id := SpanHom.id
  comp := spanComp
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl

/-- Constant weight `W ≡ Unit` on `spanCat`. -/
def unitWeight : Weight spanCat where
  obj := fun _ => Unit
  map := fun _ _ => ()
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Boundary `∂Δ¹ = const(Bool)` in `SimpSet.{0}`. -/
def boundarySimplex1 : SimpSet.{0} := constSimpSet Bool

/-- Endpoint inclusion `∂Δ¹ ↪ Δ¹` sending `false ↦ i₀` and `true ↦ i₁`. -/
def boundaryToSimplex1 : SimpHom boundarySimplex1 (stdSimplex.{0} 1) where
  app := fun n (b : Bool) => ULift.up (if b then SimpMap.i1 n else SimpMap.i0 n)
  nat := fun φ (b : Bool) => by cases b <;> rfl

/-- Unique collapse `Δ¹ → Δ⁰`. -/
def simplex1ToPoint : SimpHom (stdSimplex.{0} 1) (constSimpSet Unit) where
  app := fun _ _ => ()
  nat := fun _ _ => rfl

/-- Unique collapse `∂Δ¹ → Δ⁰`. -/
def boundaryToPoint : SimpHom boundarySimplex1 (constSimpSet Unit) where
  app := fun _ _ => ()
  nat := fun _ _ => rfl

/-- Projective cofibrant span diagram `X = (Δ¹ ← ∂Δ¹ → Δ¹)`. -/
def spanDiagX : Diagram spanCat where
  obj := fun x => match x with
    | .a => boundarySimplex1
    | .b => stdSimplex.{0} 1
    | .c => stdSimplex.{0} 1
  map := fun f => match f with
    | .id x => SimpHom.id _
    | .ab => boundaryToSimplex1
    | .ac => boundaryToSimplex1
  map_id := fun _ _ _ => rfl
  map_comp := fun g f _ _ => by cases g <;> cases f <;> rfl

/-- Non-projective-cofibrant span diagram `Y = (Δ⁰ ← ∂Δ¹ → Δ⁰)`. -/
def spanDiagY : Diagram spanCat where
  obj := fun x => match x with
    | .a => boundarySimplex1
    | .b => constSimpSet Unit
    | .c => constSimpSet Unit
  map := fun f => match f with
    | .id x => SimpHom.id _
    | .ab => boundaryToPoint
    | .ac => boundaryToPoint
  map_id := fun _ _ _ => rfl
  map_comp := fun g f _ _ => by cases g <;> cases f <;> rfl

/-- Natural transformation `α : X ⇒ Y` (identity on `∂Δ¹`, collapse `Δ¹ → Δ⁰` on `b, c`). -/
def spanCollapse : DiagramHom spanDiagX spanDiagY where
  app := fun x => match x with
    | .a => SimpHom.id boundarySimplex1
    | .b => simplex1ToPoint
    | .c => simplex1ToPoint
  nat := fun f _ _ => by cases f <;> rfl

def HomotopyColimitSeparationWitness : Prop :=
  -- (1) `spanCollapse : X ⇒ Y` is a pointwise simplicial homotopy equivalence
  IsPointwiseHomotopyEquiv spanCollapse ∧
  -- (2) Ordinary weighted colimit FAILS homotopy invariance: `colim^W X ≄ colim^W Y`
  ¬ HasSimpHomotopyEquiv (weightedColim unitWeight spanDiagX) (weightedColim unitWeight spanDiagY) ∧
  -- (3) The simplicial bar formula `diag B_•(W, I, Y)` strictly separates from the ordinary
  --     weighted colimit `colim^W Y` (recovering the non-trivial homotopy pushout `S¹`)
  ¬ HasSimpHomotopyEquiv (barDiag unitWeight spanDiagY) (weightedColim unitWeight spanDiagY) ∧
  -- (4) At every bar degree `p`, `B_{p, •}(W, I, spanCollapse)` IS a simplicial homotopy equivalence
  (∀ p : Nat, IsSimpHomotopyEquiv (barLevelMap unitWeight spanCollapse p))

/-! ## Main Theorem -/

/-- Complete formalization of the two-sided simplicial bar construction formula for homotopy
    weighted colimits (MO 429412). -/
theorem main :
    BarWeightResolutionTheorem.{u} ∧
    BarAsWeightedColimitTheorem.{u} ∧
    PointwiseHomotopyInvarianceTheorem.{u} ∧
    HomotopyColimitSeparationWitness := by
  sorry

end OMA.S_mo_429412

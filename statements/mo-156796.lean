import Mathlib.Init

/-!
# Formalization of MathOverflow 156796: Cloven Kan Fibrations

We formalize from first principles the core mathematical questions of MO 156796:
1. **1-dimensional base case (cloven fibred groupoids over `G`)**:
   For any small groupoid `G`, there is an explicit monad `M` on the slice category `Slice G`
   whose Eilenberg–Moore algebras on an object `E → G` are in explicit bijection with split
   cloven fibred groupoid structures on `E → G`.
2. **Exact no-go theorem for Kan's `Ex` functor**:
   Defining barycentric subdivision `sdSimplex n` of `Δ[n]`, the canonical last-vertex map
   `lastVertex n : sdSimplex n → Δ[n]`, and Kan's functor `Ex X n = Hom(sdSimplex n, X)`
   with canonical unit `exUnit : X → Ex X`, there is NO natural transformation
   `μ : Ex (Ex X) → Ex X` satisfying the left and right monad unit laws with `exUnit`.
3. **Explicit monad for cloven Kan complexes (Garner algebraic small object construction)**:
   There exists a genuine monad `M` on simplicial sets `SSet` such that:
   - for every simplicial set `X`, `M`-algebra structures on `X` are in explicit bijection
     with cloven Kan complex structures on `X`;
   - for every simplicial set `X`, the monad unit `M.unit X : X → M.obj X` is anodyne
     (satisfies the left lifting property against every cloven Kan fibration `p : E → B`).
4. **Non-degenerate separation benchmark**:
   The inner horn `Λ¹[2]` (`horn 2 ⟨1, _⟩`) admits no cloven Kan complex structure, whereas
   the terminal simplicial set `terminalSSet` does.
-/

namespace OMA.S_mo_156796

/-- Explicit bijection between two types. -/
structure Bij (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-! ### Part 1: Small Categories, Groupoids, Slice Monads, and Split Cloven Fibrations -/

structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

structure Functor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x : C.Obj, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y),
    map (C.comp g f) = D.comp (map g) (map f)

structure Groupoid where
  toCat : SmallCat
  inv : ∀ {x y : toCat.Obj}, toCat.Hom x y → toCat.Hom y x
  inv_comp : ∀ {x y : toCat.Obj} (f : toCat.Hom x y), toCat.comp (inv f) f = toCat.id x
  comp_inv : ∀ {x y : toCat.Obj} (f : toCat.Hom x y), toCat.comp f (inv f) = toCat.id y

/-- An object in the slice category of groupoids over `G`. -/
structure SliceObj (G : Groupoid) where
  E : Groupoid
  proj : Functor E.toCat G.toCat

/-- A strictly commuting morphism over `G` between groupoids over `G`. -/
structure SliceHom (G : Groupoid) (X Y : SliceObj G) where
  functor : Functor X.E.toCat Y.E.toCat
  comm_obj : ∀ x : X.E.toCat.Obj, Y.proj.obj (functor.obj x) = X.proj.obj x
  comm_map : ∀ {x y : X.E.toCat.Obj} (f : X.E.toCat.Hom x y),
    Eq.rec (motive := fun a _ => G.toCat.Hom a (X.proj.obj y))
      (Eq.rec (motive := fun b _ => G.toCat.Hom (Y.proj.obj (functor.obj x)) b)
        (Y.proj.map (functor.map f)) (comm_obj y))
      (comm_obj x) = X.proj.map f

def SliceHom.id {G : Groupoid} (X : SliceObj G) : SliceHom G X X where
  functor := {
    obj := fun x => x
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  comm_obj := fun _ => rfl
  comm_map := fun _ => rfl

def SliceHom.comp {G : Groupoid} {X Y Z : SliceObj G}
    (g : SliceHom G Y Z) (f : SliceHom G X Y) : SliceHom G X Z where
  functor := {
    obj := fun x => g.functor.obj (f.functor.obj x)
    map := fun u => g.functor.map (f.functor.map u)
    map_id := fun x => by rw [f.functor.map_id, g.functor.map_id]
    map_comp := fun v u => by rw [f.functor.map_comp, g.functor.map_comp]
  }
  comm_obj := fun x => (g.comm_obj (f.functor.obj x)).trans (f.comm_obj x)
  comm_map := fun {x y} u => by
    have hrec : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : G.toCat.Obj}
        (ha1 : a₁ = a₂) (ha2 : a₂ = a₃) (hb1 : b₁ = b₂) (hb2 : b₂ = b₃)
        (m₁ : G.toCat.Hom a₁ b₁) (m₂ : G.toCat.Hom a₂ b₂) (m₃ : G.toCat.Hom a₃ b₃),
        Eq.rec (motive := fun a _ => G.toCat.Hom a b₂)
          (Eq.rec (motive := fun b _ => G.toCat.Hom a₁ b) m₁ hb1) ha1 = m₂ →
        Eq.rec (motive := fun a _ => G.toCat.Hom a b₃)
          (Eq.rec (motive := fun b _ => G.toCat.Hom a₂ b) m₂ hb2) ha2 = m₃ →
        Eq.rec (motive := fun a _ => G.toCat.Hom a b₃)
          (Eq.rec (motive := fun b _ => G.toCat.Hom a₁ b) m₁ (hb1.trans hb2)) (ha1.trans ha2) = m₃ := by
      intro a₁ a₂ a₃ b₁ b₂ b₃ ha1 ha2 hb1 hb2 m₁ m₂ m₃ h1 h2
      subst ha1; subst ha2; subst hb1; subst hb2
      exact h1.trans h2
    exact hrec (g.comm_obj (f.functor.obj x)) (f.comm_obj x)
      (g.comm_obj (f.functor.obj y)) (f.comm_obj y)
      (Z.proj.map (g.functor.map (f.functor.map u)))
      (Y.proj.map (f.functor.map u))
      (X.proj.map u)
      (g.comm_map (f.functor.map u))
      (f.comm_map u)

/-- A monad on the slice category of groupoids over `G`. -/
structure SliceMonad (G : Groupoid) where
  obj : SliceObj G → SliceObj G
  map : ∀ {X Y : SliceObj G}, SliceHom G X Y → SliceHom G (obj X) (obj Y)
  map_id : ∀ X : SliceObj G, map (SliceHom.id X) = SliceHom.id (obj X)
  map_comp : ∀ {X Y Z : SliceObj G} (g : SliceHom G Y Z) (f : SliceHom G X Y),
    map (SliceHom.comp g f) = SliceHom.comp (map g) (map f)
  unit : ∀ X : SliceObj G, SliceHom G X (obj X)
  unit_nat : ∀ {X Y : SliceObj G} (f : SliceHom G X Y),
    SliceHom.comp (map f) (unit X) = SliceHom.comp (unit Y) f
  mult : ∀ X : SliceObj G, SliceHom G (obj (obj X)) (obj X)
  mult_nat : ∀ {X Y : SliceObj G} (f : SliceHom G X Y),
    SliceHom.comp (map f) (mult X) = SliceHom.comp (mult Y) (map (map f))
  left_unit : ∀ X : SliceObj G, SliceHom.comp (mult X) (unit (obj X)) = SliceHom.id (obj X)
  right_unit : ∀ X : SliceObj G, SliceHom.comp (mult X) (map (unit X)) = SliceHom.id (obj X)
  assoc : ∀ X : SliceObj G,
    SliceHom.comp (mult X) (mult (obj X)) = SliceHom.comp (mult X) (map (mult X))

/-- Eilenberg–Moore algebra structure for a monad `M` on `SliceObj G`. -/
structure SliceMonadAlg (G : Groupoid) (M : SliceMonad G) (X : SliceObj G) where
  act : SliceHom G (M.obj X) X
  unit_law : SliceHom.comp act (M.unit X) = SliceHom.id X
  assoc_law : SliceHom.comp act (M.mult X) = SliceHom.comp act (M.map act)

/-- Split cloven fibred groupoid structure on `p : E → G`:
    a functorial choice of transport `liftObj x u` and lifting morphism
    `liftMor x u : liftObj x u → x` over `u : y → p x`, compatible with identities,
    composition in `G`, and morphisms in `E`. -/
structure SplitClovenFib (G : Groupoid) (X : SliceObj G) where
  liftObj : ∀ (x : X.E.toCat.Obj) {y : G.toCat.Obj}, G.toCat.Hom y (X.proj.obj x) → X.E.toCat.Obj
  liftObj_proj : ∀ (x : X.E.toCat.Obj) {y : G.toCat.Obj} (u : G.toCat.Hom y (X.proj.obj x)),
    X.proj.obj (liftObj x u) = y
  liftMor : ∀ (x : X.E.toCat.Obj) {y : G.toCat.Obj} (u : G.toCat.Hom y (X.proj.obj x)),
    X.E.toCat.Hom (liftObj x u) x
  liftMor_proj : ∀ (x : X.E.toCat.Obj) {y : G.toCat.Obj} (u : G.toCat.Hom y (X.proj.obj x)),
    Eq.rec (motive := fun a _ => G.toCat.Hom a (X.proj.obj x))
      (X.proj.map (liftMor x u)) (liftObj_proj x u) = u
  liftObj_id : ∀ x : X.E.toCat.Obj, liftObj x (G.toCat.id (X.proj.obj x)) = x
  liftMor_id : ∀ x : X.E.toCat.Obj,
    Eq.rec (motive := fun a _ => X.E.toCat.Hom a x)
      (liftMor x (G.toCat.id (X.proj.obj x))) (liftObj_id x) = X.E.toCat.id x
  liftObj_comp : ∀ (x : X.E.toCat.Obj) {y z : G.toCat.Obj}
    (u : G.toCat.Hom y (X.proj.obj x)) (v : G.toCat.Hom z y),
    liftObj (liftObj x u) (Eq.rec (motive := fun a _ => G.toCat.Hom z a) v (liftObj_proj x u).symm) =
    liftObj x (G.toCat.comp u v)
  liftMor_comp : ∀ (x : X.E.toCat.Obj) {y z : G.toCat.Obj}
    (u : G.toCat.Hom y (X.proj.obj x)) (v : G.toCat.Hom z y),
    Eq.rec (motive := fun a _ => X.E.toCat.Hom a x)
      (X.E.toCat.comp (liftMor x u)
        (liftMor (liftObj x u) (Eq.rec (motive := fun a _ => G.toCat.Hom z a) v (liftObj_proj x u).symm)))
      (liftObj_comp x u v) = liftMor x (G.toCat.comp u v)

/-! ### Part 2: Simplicial Sets, Horns, Cloven Kan Fibrations, and Monads on `SSet` -/

/-- Order-preserving maps `Fin (m + 1) → Fin (n + 1)` (morphisms in the simplex category `Δ`). -/
structure SimpHom (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  monotone : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

def SimpHom.id (n : Nat) : SimpHom n n where
  toFun i := i
  monotone _ _ h := h

def SimpHom.comp {l m n : Nat} (g : SimpHom m n) (f : SimpHom l m) : SimpHom l n where
  toFun i := g.toFun (f.toFun i)
  monotone i j h := g.monotone _ _ (f.monotone i j h)

/-- Simplicial sets: presheaves `Δᵒᵖ → Type`. -/
structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, SimpHom m n → obj n → obj m
  map_id : ∀ {n : Nat} (x : obj n), map (SimpHom.id n) x = x
  map_comp : ∀ {l m n : Nat} (g : SimpHom m n) (f : SimpHom l m) (x : obj n),
    map (SimpHom.comp g f) x = map f (map g x)

/-- Morphism of simplicial sets (natural transformation). -/
structure SSetHom (X Y : SSet) where
  app : ∀ n : Nat, X.obj n → Y.obj n
  naturality : ∀ {m n : Nat} (f : SimpHom m n) (x : X.obj n),
    app m (X.map f x) = Y.map f (app n x)

def SSetHom.id (X : SSet) : SSetHom X X where
  app _ x := x
  naturality _ _ := rfl

def SSetHom.comp {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y) : SSetHom X Z where
  app n x := g.app n (f.app n x)
  naturality u x := by rw [f.naturality, g.naturality]

/-- The standard `n`-simplex `Δ[n]`. -/
abbrev stdSimplex (n : Nat) : SSet where
  obj m := SimpHom m n
  map f g := SimpHom.comp g f
  map_id g := by cases g; rfl
  map_comp g f h := by cases g; cases f; cases h; rfl

/-- The terminal simplicial set `Δ[0]`. -/
def terminalSSet : SSet where
  obj _ := Unit
  map _ _ := ()
  map_id x := by cases x; rfl
  map_comp _ _ _ := rfl

/-- The `(n, k)`-horn `Λᵏ[n] ⊆ Δ[n]`: monotone maps omitting at least one vertex `j ≠ k`. -/
abbrev horn (n : Nat) (k : Fin (n + 1)) : SSet where
  obj m := { f : SimpHom m n // ∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (m + 1), f.toFun i ≠ j }
  map u x :=
    ⟨SimpHom.comp x.1 u,
     let ⟨j, hj, hmiss⟩ := x.2
     ⟨j, hj, fun i => hmiss (u.toFun i)⟩⟩
  map_id x := by
    rcases x with ⟨⟨tf, mo⟩, hx⟩
    rfl
  map_comp g f x := by
    rcases g with ⟨tfg, mog⟩
    rcases f with ⟨tff, mof⟩
    rcases x with ⟨⟨tfx, mox⟩, hx⟩
    rfl

/-- Canonical horn inclusion `Λᵏ[n] ↪ Δ[n]`. -/
def hornIncl (n : Nat) (k : Fin (n + 1)) : SSetHom (horn n k) (stdSimplex n) where
  app _ x := x.1
  naturality _ _ := rfl

/-- Commutative horn-lifting square against `p : E → B`. -/
structure HornSquare {E B : SSet} (p : SSetHom E B) (n : Nat) (k : Fin (n + 2)) where
  top : SSetHom (horn (n + 1) k) E
  bot : SSetHom (stdSimplex (n + 1)) B
  comm : SSetHom.comp p top = SSetHom.comp bot (hornIncl (n + 1) k)

/-- Diagonal filler for a horn-lifting square against `p : E → B`. -/
structure HornFiller {E B : SSet} {p : SSetHom E B} {n : Nat} {k : Fin (n + 2)}
    (sq : HornSquare p n k) where
  diag : SSetHom (stdSimplex (n + 1)) E
  top_comm : SSetHom.comp diag (hornIncl (n + 1) k) = sq.top
  bot_comm : SSetHom.comp p diag = sq.bot

/-- Cloven (algebraic) Kan fibration structure on `p : E → B`: a chosen filler for every horn square. -/
structure ClovenKanFib {E B : SSet} (p : SSetHom E B) where
  fill : ∀ {n : Nat} {k : Fin (n + 2)} (sq : HornSquare p n k), HornFiller sq

/-- Cloven (algebraic) Kan complex structure on `X`: a chosen filler for every horn `Λᵏ[n+1] → X`. -/
structure ClovenKanComplex (X : SSet) where
  fill : ∀ {n : Nat} {k : Fin (n + 2)} (u : SSetHom (horn (n + 1) k) X),
    { l : SSetHom (stdSimplex (n + 1)) X // SSetHom.comp l (hornIncl (n + 1) k) = u }

/-- Left lifting property of `i : A → B` against `p : E → D`. -/
def HasLLP {A B E D : SSet} (i : SSetHom A B) (p : SSetHom E D) : Prop :=
  ∀ (u : SSetHom A E) (v : SSetHom B D),
    SSetHom.comp p u = SSetHom.comp v i →
    ∃ l : SSetHom B E, SSetHom.comp l i = u ∧ SSetHom.comp p l = v

/-- A monad on simplicial sets `SSet`. -/
structure SSetMonad where
  obj : SSet → SSet
  map : ∀ {X Y : SSet}, SSetHom X Y → SSetHom (obj X) (obj Y)
  map_id : ∀ X : SSet, map (SSetHom.id X) = SSetHom.id (obj X)
  map_comp : ∀ {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y),
    map (SSetHom.comp g f) = SSetHom.comp (map g) (map f)
  unit : ∀ X : SSet, SSetHom X (obj X)
  unit_nat : ∀ {X Y : SSet} (f : SSetHom X Y),
    SSetHom.comp (map f) (unit X) = SSetHom.comp (unit Y) f
  mult : ∀ X : SSet, SSetHom (obj (obj X)) (obj X)
  mult_nat : ∀ {X Y : SSet} (f : SSetHom X Y),
    SSetHom.comp (map f) (mult X) = SSetHom.comp (mult Y) (map (map f))
  left_unit : ∀ X : SSet, SSetHom.comp (mult X) (unit (obj X)) = SSetHom.id (obj X)
  right_unit : ∀ X : SSet, SSetHom.comp (mult X) (map (unit X)) = SSetHom.id (obj X)
  assoc : ∀ X : SSet,
    SSetHom.comp (mult X) (mult (obj X)) = SSetHom.comp (mult X) (map (mult X))

/-- Eilenberg–Moore algebra structure for a monad `M` on `SSet`. -/
structure SSetMonadAlg (M : SSetMonad) (X : SSet) where
  act : SSetHom (M.obj X) X
  unit_law : SSetHom.comp act (M.unit X) = SSetHom.id X
  assoc_law : SSetHom.comp act (M.mult X) = SSetHom.comp act (M.map act)

/-! ### Part 3: Barycentric Subdivision and Kan's `Ex` Functor -/

/-- Non-empty subsets of `Fin (n + 1)`, ordered by inclusion. -/
structure NonemptySub (n : Nat) where
  mem : Fin (n + 1) → Bool
  nonempty : ∃ i : Fin (n + 1), mem i = true

def NonemptySub.le {n : Nat} (S T : NonemptySub n) : Prop :=
  ∀ i : Fin (n + 1), S.mem i = true → T.mem i = true

/-- Barycentric subdivision `sd(Δ[n])`: nerve of the poset of non-empty subsets of `Fin (n + 1)`. -/
abbrev sdSimplex (n : Nat) : SSet where
  obj m := { c : Fin (m + 1) → NonemptySub n //
    ∀ i j : Fin (m + 1), i.val ≤ j.val → NonemptySub.le (c i) (c j) }
  map f c :=
    ⟨fun i => c.1 (f.toFun i),
     fun i j hij => c.2 (f.toFun i) (f.toFun j) (f.monotone i j hij)⟩
  map_id c := by apply Subtype.ext; rfl
  map_comp g f c := by apply Subtype.ext; rfl

/-- Image of a non-empty subset under a monotone map `f : SimpHom m n`. -/
def nonemptySubImage {m n : Nat} (f : SimpHom m n) (S : NonemptySub m) : NonemptySub n where
  mem j := (List.finRange (m + 1)).any (fun i => S.mem i && decide (f.toFun i = j))
  nonempty := by
    rcases S.nonempty with ⟨i, hi⟩
    refine ⟨f.toFun i, ?_⟩
    rw [List.any_eq_true]
    exact ⟨i, List.mem_finRange i, by simp [hi]⟩

/-- Functorial action `sd(f) : sd(Δ[m]) → sd(Δ[n])` on barycentric subdivisions. -/
def sdSimplexMap {m n : Nat} (f : SimpHom m n) : SSetHom (sdSimplex m) (sdSimplex n) where
  app k c :=
    ⟨fun a => nonemptySubImage f (c.1 a),
     fun a b hab j hj => by
       simp only [nonemptySubImage, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
       rcases hj with ⟨i, hi_mem, hiS, hfi⟩
       exact ⟨i, hi_mem, c.2 a b hab i hiS, hfi⟩⟩
  naturality _ _ := by apply Subtype.ext; rfl

/-- Largest element of a non-empty subset of `Fin (n + 1)` (the last-vertex map). -/
def maxVertexAux (n : Nat) (p : Fin (n + 1) → Bool) :
    (k : Nat) → k < n + 1 → (∃ i : Fin (n + 1), i.val ≤ k ∧ p i = true) → Fin (n + 1)
  | 0, hk, _ => ⟨0, hk⟩
  | k + 1, hk, h =>
      if hp : p ⟨k + 1, hk⟩ = true then ⟨k + 1, hk⟩
      else maxVertexAux n p k (Nat.lt_of_succ_lt hk) (by
        rcases h with ⟨i, hi, hpi⟩
        refine ⟨i, ?_, hpi⟩
        rcases Nat.lt_or_eq_of_le hi with hlt | heq
        · exact Nat.le_of_lt_succ hlt
        · exfalso
          have hfin : i = ⟨k + 1, hk⟩ := Fin.ext heq
          rw [hfin] at hpi
          exact hp hpi)

def maxVertex {n : Nat} (S : NonemptySub n) : Fin (n + 1) :=
  maxVertexAux n S.mem n (Nat.lt_succ_self n)
    (let ⟨i, hi⟩ := S.nonempty; ⟨i, Nat.le_of_lt_succ i.isLt, hi⟩)

/-- Canonical last-vertex map `d_n : sd(Δ[n]) → Δ[n]`. -/
def lastVertex (n : Nat) : SSetHom (sdSimplex n) (stdSimplex n) where
  app m c :=
    ⟨fun i => maxVertex (c.1 i), by
      intro i j hij
      have hle : NonemptySub.le (c.1 i) (c.1 j) := c.2 i j hij
      have haux : ∀ (S T : NonemptySub n) (k : Nat) (hk : k < n + 1)
          (hS : ∃ a : Fin (n + 1), a.val ≤ k ∧ S.mem a = true)
          (hT : ∃ a : Fin (n + 1), a.val ≤ k ∧ T.mem a = true),
          NonemptySub.le S T →
          (maxVertexAux n S.mem k hk hS).val ≤ (maxVertexAux n T.mem k hk hT).val := by
        intro S T k
        induction k with
        | zero =>
          intro hk hS hT _
          exact Nat.le_refl 0
        | succ k ih =>
          intro hk hS hT hST
          dsimp only [maxVertexAux]
          by_cases hpS : S.mem ⟨k + 1, hk⟩ = true
          · have hpT : T.mem ⟨k + 1, hk⟩ = true := hST ⟨k + 1, hk⟩ hpS
            simp [hpS, hpT]
          · by_cases hpT : T.mem ⟨k + 1, hk⟩ = true
            · simp only [hpS, hpT]
              have hbound : ∀ (p : Fin (n + 1) → Bool) (r : Nat) (hr : r < n + 1)
                  (hr' : ∃ a : Fin (n + 1), a.val ≤ r ∧ p a = true),
                  (maxVertexAux n p r hr hr').val ≤ r := by
                intro p r
                induction r with
                | zero => intro hr hr'; exact Nat.le_refl 0
                | succ r ihr =>
                  intro hr hr'
                  dsimp only [maxVertexAux]
                  split
                  · exact Nat.le_refl (r + 1)
                  · exact Nat.le_trans (ihr _ _) (Nat.le_succ r)
              exact Nat.le_trans (hbound S.mem k _ _) (Nat.le_succ k)
            · simp only [hpS, hpT]
              exact ih _ _ _ hST
      exact haux (c.1 i) (c.1 j) n (Nat.lt_succ_self n) _ _ hle⟩
  naturality _ _ := by cases ‹SimpHom _ _›; rfl

/-- Kan's functor `Ex(X)_n = Hom(sd(Δ[n]), X)`. -/
def Ex (X : SSet) : SSet where
  obj n := SSetHom (sdSimplex n) X
  map f φ := SSetHom.comp φ (sdSimplexMap f)
  map_id φ := by
    cases φ with
    | mk app nat =>
      dsimp only [SSetHom.comp]
      congr 1
      funext k c
      apply congrArg (app k)
      apply Subtype.ext
      funext a
      dsimp only [sdSimplexMap, nonemptySubImage, SimpHom.id]
      cases hca : c.1 a with
      | mk mem ne =>
        congr 1
        funext j
        cases hj : mem j
        · rw [Bool.eq_false_iff]
          intro htrue
          rw [List.any_eq_true] at htrue
          rcases htrue with ⟨i, _, hi⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
          rw [hi.2] at hi
          rw [hj] at hi
          exact Bool.noConfusion hi.1
        · rw [List.any_eq_true]
          refine ⟨j, List.mem_finRange j, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hj, trivial⟩
  map_comp g f φ := by
    cases φ with
    | mk app nat =>
      dsimp only [SSetHom.comp]
      congr 1
      funext k c
      apply congrArg (app k)
      apply Subtype.ext
      funext a
      dsimp only [sdSimplexMap, nonemptySubImage, SimpHom.comp]
      congr
      funext j
      cases hL : (List.finRange _).any (fun i => (c.1 a).mem i && decide (g.toFun (f.toFun i) = j))
      · symm
        rw [Bool.eq_false_iff]
        intro hR
        rw [List.any_eq_true] at hR
        rcases hR with ⟨b, _, hb⟩
        rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hb
        rcases hb.1 with ⟨i, hi_mem, hi⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        have htrue : (List.finRange _).any
            (fun i => (c.1 a).mem i && decide (g.toFun (f.toFun i) = j)) = true := by
          rw [List.any_eq_true]
          exact ⟨i, hi_mem, by simp [hi.1, hi.2, hb.2]⟩
        rw [hL] at htrue
        exact Bool.noConfusion htrue
      · symm
        rw [List.any_eq_true] at hL ⊢
        rcases hL with ⟨i, hi_mem, hi⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        refine ⟨f.toFun i, List.mem_finRange _, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
        exact ⟨⟨i, hi_mem, by simp [hi.1]⟩, hi.2⟩

/-- Functorial action of `Ex` on simplicial maps. -/
def ExMap {X Y : SSet} (f : SSetHom X Y) : SSetHom (Ex X) (Ex Y) where
  app _ φ := SSetHom.comp f φ
  naturality _ _ := by cases f; rfl

/-- Canonical unit `η_X : X → Ex(X)` induced by the last-vertex map `lastVertex`. -/
def exUnit (X : SSet) : SSetHom X (Ex X) where
  app n x :=
    { app := fun m c => X.map ((lastVertex n).app m c) x
      naturality := fun f c => X.map_comp ((lastVertex n).app _ c) f x }
  naturality {m n} f x := by
    have hmax_mem : ∀ {r : Nat} (S : NonemptySub r), S.mem (maxVertex S) = true := by
      intro r S
      have haux : ∀ (k : Nat) (hk : k < r + 1)
          (hS : ∃ a : Fin (r + 1), a.val ≤ k ∧ S.mem a = true),
          S.mem (maxVertexAux r S.mem k hk hS) = true := by
        intro k
        induction k with
        | zero =>
          intro hk hS
          rcases hS with ⟨a, ha, hpa⟩
          have ha0 : a = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero ha)
          rw [ha0] at hpa
          exact hpa
        | succ k ih =>
          intro hk hS
          dsimp only [maxVertexAux]
          split
          · assumption
          · exact ih _ _
      exact haux r (Nat.lt_succ_self r) _
    have hmax_ge : ∀ {r : Nat} (S : NonemptySub r) (i : Fin (r + 1)),
        S.mem i = true → i.val ≤ (maxVertex S).val := by
      intro r S i hi
      have haux : ∀ (k : Nat) (hk : k < r + 1)
          (hS : ∃ a : Fin (r + 1), a.val ≤ k ∧ S.mem a = true),
          i.val ≤ k → i.val ≤ (maxVertexAux r S.mem k hk hS).val := by
        intro k
        induction k with
        | zero => intro hk hS hle; exact hle
        | succ k ih =>
          intro hk hS hle
          dsimp only [maxVertexAux]
          split
          · exact hle
          · rename_i hp
            apply ih
            rcases Nat.lt_or_eq_of_le hle with hlt | heq
            · exact Nat.le_of_lt_succ hlt
            · exfalso
              have hfin : i = ⟨k + 1, hk⟩ := Fin.ext heq
              rw [hfin] at hi
              exact hp hi
      exact haux r (Nat.lt_succ_self r) _ (Nat.le_of_lt_succ i.isLt)
    have hcomm : ∀ (k : Nat) (c : (sdSimplex m).obj k),
        SimpHom.comp f ((lastVertex m).app k c) =
        (lastVertex n).app k ((sdSimplexMap f).app k c) := by
      intro k c
      have hfun : (SimpHom.comp f ((lastVertex m).app k c)).toFun =
          ((lastVertex n).app k ((sdSimplexMap f).app k c)).toFun := by
        funext a
        apply Fin.ext
        apply Nat.le_antisymm
        · apply hmax_ge (nonemptySubImage f (c.1 a)) (f.toFun (maxVertex (c.1 a)))
          simp only [nonemptySubImage, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨maxVertex (c.1 a), List.mem_finRange _, hmax_mem (c.1 a), rfl⟩
        · have hmem := hmax_mem (nonemptySubImage f (c.1 a))
          have hmem' : (List.finRange (m + 1)).any
              (fun i => (c.1 a).mem i && decide (f.toFun i = maxVertex (nonemptySubImage f (c.1 a)))) = true := hmem
          simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmem'
          rcases hmem' with ⟨i, _, hiS, hfi⟩
          dsimp only [lastVertex, sdSimplexMap, SimpHom.comp]
          rw [← hfi]
          exact f.monotone i (maxVertex (c.1 a)) (hmax_ge (c.1 a) i hiS)
      cases h1 : SimpHom.comp f ((lastVertex m).app k c)
      cases h2 : (lastVertex n).app k ((sdSimplexMap f).app k c)
      rw [h1, h2] at hfun
      dsimp only at hfun
      subst hfun
      rfl
    dsimp only [Ex, SSetHom.comp]
    congr 1
    funext k c
    rw [← X.map_comp, hcomm k c]

theorem main :
    (∀ G : Groupoid,
      ∃ M : SliceMonad G,
        ∀ E : SliceObj G, Nonempty (Bij (SliceMonadAlg G M E) (SplitClovenFib G E))) ∧
    (¬ ∃ (μ : ∀ X : SSet, SSetHom (Ex (Ex X)) (Ex X)),
      (∀ {X Y : SSet} (f : SSetHom X Y),
        SSetHom.comp (μ Y) (ExMap (ExMap f)) = SSetHom.comp (ExMap f) (μ X)) ∧
      (∀ X : SSet, SSetHom.comp (μ X) (exUnit (Ex X)) = SSetHom.id (Ex X)) ∧
      (∀ X : SSet, SSetHom.comp (μ X) (ExMap (exUnit X)) = SSetHom.id (Ex X))) ∧
    (∃ M : SSetMonad,
      (∀ X : SSet, Nonempty (Bij (SSetMonadAlg M X) (ClovenKanComplex X))) ∧
      (∀ (X E B : SSet) (p : SSetHom E B), Nonempty (ClovenKanFib p) → HasLLP (M.unit X) p)) ∧
    (¬ Nonempty (ClovenKanComplex (horn 2 ⟨1, by omega⟩)) ∧
     Nonempty (ClovenKanComplex terminalSSet)) := by
  sorry

end OMA.S_mo_156796

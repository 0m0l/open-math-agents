import Mathlib.Init

/-!
MO 359169, final question: is there a different cohomology theory on
Lie groupoids? One example takes the underlying abstract groupoid and
forms integral cochains on its nerve. This forgets topology. For discrete
Lie groupoids the nerve already has discrete levels, and these are precisely
the simplicial integral cochains. The example B(C₂) is a finite Lie groupoid.
It has an explicit order-two class killed by passage to rational coefficients,
hence invisible to real de Rham cohomology. We include a contracting homotopy
in positive degrees for pair groupoids as a comparison.
-/

namespace OMA.S_mo_359169

/-- An algebraic groupoid `G = [Mor ⇉ Obj]` with source, target, units, composition,
    and inverses satisfying all groupoid axioms. -/
structure Groupoid where
  Obj : Type
  Mor : Type
  src : Mor → Obj
  tgt : Mor → Obj
  id : Obj → Mor
  comp : (g f : Mor) → src g = tgt f → Mor
  inv : Mor → Mor
  src_id : ∀ x, src (id x) = x
  tgt_id : ∀ x, tgt (id x) = x
  src_comp : ∀ g f h, src (comp g f h) = src f
  tgt_comp : ∀ g f h, tgt (comp g f h) = tgt g
  comp_id_left : ∀ f, comp (id (tgt f)) f (src_id (tgt f)) = f
  comp_id_right : ∀ f, comp f (id (src f)) (tgt_id (src f)).symm = f
  comp_assoc : ∀ k g f hkg hgf,
    comp (comp k g hkg) f ((src_comp k g hkg).trans hgf) =
    comp k (comp g f hgf) (hkg.trans (tgt_comp g f hgf).symm)
  src_inv : ∀ f, src (inv f) = tgt f
  tgt_inv : ∀ f, tgt (inv f) = src f
  comp_inv_left : ∀ f, comp (inv f) f (src_inv f) = id (src f)
  comp_inv_right : ∀ f, comp f (inv f) (tgt_inv f).symm = id (tgt f)

/-- A composable chain of `n` morphisms in `G` ending at target object `y`. -/
inductive Chain (G : Groupoid) : Nat → G.Obj → Type where
  | nil (x : G.Obj) : Chain G 0 x
  | cons {n : Nat} {x y : G.Obj} (f : G.Mor) (hsrc : G.src f = x) (htgt : G.tgt f = y)
      (rest : Chain G n x) : Chain G (n + 1) y

/-- The `n`-th level of the simplicial nerve `G_n` of a groupoid `G`. -/
def Nerve (G : Groupoid) (n : Nat) : Type :=
  Sigma (Chain G n)

/-- Inner face maps `d_{k+1}` on composable chains, preserving the terminal target object `y`. -/
def faceKeepTgt (G : Groupoid) :
    (n : Nat) → Fin (n + 1) → {y : G.Obj} → Chain G (n + 1) y → Chain G n y
  | 0, ⟨0, _⟩, y, Chain.cons _ _ _ (Chain.nil _) => Chain.nil y
  | _ + 1, ⟨0, _⟩, _, Chain.cons f hsf htf (Chain.cons g hsg htg rest) =>
      let h := hsf.trans htg.symm
      Chain.cons (G.comp f g h) ((G.src_comp f g h).trans hsg)
        ((G.tgt_comp f g h).trans htf) rest
  | n + 1, ⟨k + 1, hk⟩, _, Chain.cons f hsf htf rest =>
      Chain.cons f hsf htf (faceKeepTgt G n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ rest)

/-- All `n + 2` simplicial face maps `d_i : Nerve G (n + 1) → Nerve G n`. -/
def face (G : Groupoid) (n : Nat) : Fin (n + 2) → Nerve G (n + 1) → Nerve G n
  | ⟨0, _⟩, ⟨_, Chain.cons _ _ _ rest⟩ => ⟨_, rest⟩
  | ⟨k + 1, hk⟩, ⟨y, c⟩ => ⟨y, faceKeepTgt G n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ c⟩

/-- Alternating sign `(-1)^k` in `Int`. -/
def altSign (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Sum of an integer family over `Fin m`. -/
def sumFinInt : {m : Nat} → (Fin m → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFinInt (fun i => f i.castSucc) + f (Fin.last _)

/-- Simplicial (Čech/nerve) coboundary differential `δ_n : C^n(G; ℤ) → C^{n+1}(G; ℤ)`. -/
def nerveDiff (G : Groupoid) (n : Nat) (c : Nerve G n → Int) : Nerve G (n + 1) → Int :=
  fun σ => sumFinInt (fun i : Fin (n + 2) => altSign i.val * c (face G n i σ))

/-- The pair groupoid `Pair(X) = [X × X ⇉ X]`, where `(a, b)` is the unique morphism
    from `src (a, b) = b` to `tgt (a, b) = a`. -/
def PairGroupoid (X : Type) : Groupoid where
  Obj := X
  Mor := X × X
  src := fun p => p.2
  tgt := fun p => p.1
  id := fun x => (x, x)
  comp := fun g f _ => (g.1, f.2)
  inv := fun p => (p.2, p.1)
  src_id := fun _ => rfl
  tgt_id := fun _ => rfl
  src_comp := fun _ _ _ => rfl
  tgt_comp := fun _ _ _ => rfl
  comp_id_left := fun _ => rfl
  comp_id_right := fun _ => rfl
  comp_assoc := fun _ _ _ _ _ => rfl
  src_inv := fun _ => rfl
  tgt_inv := fun _ => rfl
  comp_inv_left := fun _ => rfl
  comp_inv_right := fun _ => rfl

/-- Extra degeneracy `s_{-1}` on `Nerve (PairGroupoid X)` inserting `(x0, y)` at the front. -/
def pairCone {X : Type} (x0 : X) (n : Nat) (σ : Nerve (PairGroupoid X) n) :
    Nerve (PairGroupoid X) (n + 1) :=
  ⟨x0, Chain.cons (x0, σ.1) rfl rfl σ.2⟩

/-- Explicit contracting homotopy `h_n : C^{n+1}(Pair(X); ℤ) → C^n(Pair(X); ℤ)`. -/
def pairHomotopy {X : Type} (x0 : X) (n : Nat) (c : Nerve (PairGroupoid X) (n + 1) → Int) :
    Nerve (PairGroupoid X) n → Int :=
  fun σ => c (pairCone x0 n σ)

def PairContraction : Prop :=
  -- (a) Exact chain homotopy `δ (h c) + h (δ c) = c` in every degree `n ≥ 1`
  (∀ (X : Type) (x0 : X) (n : Nat) (c : Nerve (PairGroupoid X) (n + 1) → Int)
      (σ : Nerve (PairGroupoid X) (n + 1)),
    nerveDiff (PairGroupoid X) n (pairHomotopy x0 n c) σ +
    pairHomotopy x0 (n + 1) (nerveDiff (PairGroupoid X) (n + 1) c) σ = c σ) ∧
  -- (b) Acyclicity in positive degrees: every `(n + 1)`-cocycle is a coboundary
  (∀ (X : Type) (_ : X) (n : Nat) (c : Nerve (PairGroupoid X) (n + 1) → Int),
    (∀ τ, nerveDiff (PairGroupoid X) (n + 1) c τ = 0) →
    ∃ b : Nerve (PairGroupoid X) n → Int,
      ∀ σ, nerveDiff (PairGroupoid X) n b σ = c σ) ∧
  -- (c) Degree 0 cohomology consists precisely of constant functions (`H^0(Pair(X)) ≅ ℤ`)
  (∀ (X : Type) (c : Nerve (PairGroupoid X) 0 → Int),
    (∀ τ, nerveDiff (PairGroupoid X) 0 c τ = 0) ↔
    (∀ x y : X, c ⟨x, @Chain.nil (PairGroupoid X) x⟩ = c ⟨y, @Chain.nil (PairGroupoid X) y⟩))

/-- An abstract group. -/
structure SimpleGroup where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_one : ∀ g, mul g one = g
  one_mul : ∀ g, mul one g = g
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_inv : ∀ g, mul g (inv g) = one
  inv_mul : ∀ g, mul (inv g) g = one

/-- A left action of `G` on a set `X`. -/
structure GroupAction (G : SimpleGroup) (X : Type) where
  act : G.Carrier → X → X
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)

/-- The action groupoid `G ⋉ X = [G × X ⇉ X]` with `src (g, x) = x` and `tgt (g, x) = g · x`. -/
def ActionGroupoid (G : SimpleGroup) (X : Type) (A : GroupAction G X) : Groupoid where
  Obj := X
  Mor := G.Carrier × X
  src := fun p => p.2
  tgt := fun p => A.act p.1 p.2
  id := fun x => (G.one, x)
  comp := fun g f _ => (G.mul g.1 f.1, f.2)
  inv := fun p => (G.inv p.1, A.act p.1 p.2)
  src_id := fun _ => rfl
  tgt_id := fun x => A.act_one x
  src_comp := fun _ _ _ => rfl
  tgt_comp := fun g f h => by
    change A.act (G.mul g.1 f.1) f.2 = A.act g.1 g.2
    rw [A.act_mul, h]
  comp_id_left := fun f => by
    cases f with
    | mk g x =>
      change (G.mul G.one g, x) = (g, x)
      rw [G.one_mul]
  comp_id_right := fun f => by
    cases f with
    | mk g x =>
      change (G.mul g G.one, x) = (g, x)
      rw [G.mul_one]
  comp_assoc := fun k g f _ _ => by
    change (G.mul (G.mul k.1 g.1) f.1, f.2) = (G.mul k.1 (G.mul g.1 f.1), f.2)
    rw [G.mul_assoc]
  src_inv := fun _ => rfl
  tgt_inv := fun p => by
    change A.act (G.inv p.1) (A.act p.1 p.2) = p.2
    rw [← A.act_mul, G.inv_mul, A.act_one]
  comp_inv_left := fun f => by
    cases f with
    | mk g x =>
      change (G.mul (G.inv g) g, x) = (G.one, x)
      rw [G.inv_mul]
  comp_inv_right := fun f => by
    cases f with
    | mk g x =>
      change (G.mul g (G.inv g), A.act g x) = (G.one, A.act g x)
      rw [G.mul_inv]

/-- `n`-tuples of elements of `α` (domain of classical inhomogeneous group `n`-cochains). -/
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)

/-- Convert an `n`-chain in `ActionGroupoid G X` to a bar tuple `(g_1, …, g_n; x)`. -/
def actionNerveToBar {G : SimpleGroup} {X : Type} {A : GroupAction G X} :
    {n : Nat} → Nerve (ActionGroupoid G X A) n → Vec G.Carrier n × X
  | 0, ⟨x, Chain.nil _⟩ => (Vec.nil, x)
  | _ + 1, ⟨_, Chain.cons (g, _) _ _ rest⟩ =>
      let p := actionNerveToBar ⟨_, rest⟩
      (Vec.cons g p.1, p.2)

/-- Convert a bar tuple `(g_1, …, g_n; x)` to an `n`-chain in `ActionGroupoid G X`. -/
def barToActionChain {G : SimpleGroup} {X : Type} (A : GroupAction G X) :
    {n : Nat} → Vec G.Carrier n → X → Nerve (ActionGroupoid G X A) n
  | 0, Vec.nil, x => ⟨x, @Chain.nil (ActionGroupoid G X A) x⟩
  | _ + 1, Vec.cons g gs, x =>
      let prev := barToActionChain A gs x
      ⟨A.act g prev.1, Chain.cons (g, prev.1) rfl rfl prev.2⟩

/-- The cyclic group `ℤ/2ℤ` implemented constructively on `Bool`. -/
def Z2Group : SimpleGroup where
  Carrier := Bool
  one := false
  mul := xor
  inv := fun b => b
  mul_one := fun b => by cases b <;> rfl
  one_mul := fun b => by cases b <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_inv := fun b => by cases b <;> rfl
  inv_mul := fun b => by cases b <;> rfl

/-- Trivial action of `ℤ/2ℤ` on a point `Unit`. -/
def Z2TrivAction : GroupAction Z2Group Unit where
  act := fun _ _ => ()
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl

/-- The classifying groupoid `B(ℤ/2ℤ) = [ℤ/2ℤ ⇉ *]`. -/
def BG_Z2 : Groupoid :=
  ActionGroupoid Z2Group Unit Z2TrivAction

/-- Sum of a rational family over `Fin m`. -/
def sumFinRat : {m : Nat} → (Fin m → Rat) → Rat
  | 0, _ => 0
  | _ + 1, f => sumFinRat (fun i => f i.castSucc) + f (Fin.last _)

/-- Alternating sign `(-1)^k` in `Rat`. -/
def altSignRat (k : Nat) : Rat :=
  if k % 2 = 0 then 1 else -1

/-- Rational nerve differential `δ_ℚ : C^n(G; ℚ) → C^{n+1}(G; ℚ)`. -/
def nerveDiffRat (G : Groupoid) (n : Nat) (c : Nerve G n → Rat) : Nerve G (n + 1) → Rat :=
  fun σ => sumFinRat (fun i : Fin (n + 2) => altSignRat i.val * c (face G n i σ))

/-- Explicit nontrivial 2-cocycle in `Z^2(B(ℤ/2ℤ); ℤ)`: `1` on `(true, true)`, `0` elsewhere. -/
def z2Cocycle : Nerve BG_Z2 2 → Int
  | ⟨_, Chain.cons (true, _) _ _ (Chain.cons (true, _) _ _ (Chain.nil _))⟩ => 1
  | _ => 0

def IntegralClass : Prop :=
  -- (a) `z2Cocycle` is closed in integral groupoid cohomology
  (∀ σ : Nerve BG_Z2 3, nerveDiff BG_Z2 2 z2Cocycle σ = 0) ∧
  -- (b) `z2Cocycle` is NOT an integral coboundary (`H^2(B(ℤ/2ℤ); ℤ) ≠ 0`)
  (¬ ∃ β : Nerve BG_Z2 1 → Int, ∀ σ : Nerve BG_Z2 2, nerveDiff BG_Z2 1 β σ = z2Cocycle σ) ∧
  -- (c) `z2Cocycle` IS a rational coboundary
  (∃ βQ : Nerve BG_Z2 1 → Rat,
    ∀ σ : Nerve BG_Z2 2, nerveDiffRat BG_Z2 1 βQ σ = Rat.ofInt (z2Cocycle σ))


theorem main :
    (∀ (G : Groupoid) (n : Nat) (c : Nerve G n → Int) (σ : Nerve G (n+2)),
       nerveDiff G (n+1) (nerveDiff G n c) σ = 0) ∧
    PairContraction ∧
    IntegralClass ∧
    (∃ β : Nerve BG_Z2 1 → Int,
      ∀ σ : Nerve BG_Z2 2, nerveDiff BG_Z2 1 β σ = 2 * z2Cocycle σ) := by
  sorry

end OMA.S_mo_359169

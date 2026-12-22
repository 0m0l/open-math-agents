import Mathlib

/-!
# Steiner symmetrization and computation, MathOverflow 355854

https://mathoverflow.net/questions/355854. Submitted by @sturdy4days.

We use the standard two-counter instruction model (increment, conditional decrement,
halt), with both counters arbitrary natural numbers. The invariant domain is just
translates of one open unit ball in a finite-dimensional Euclidean space. The fiber
formula for Steiner symmetrization is used only on these bounded sets. A finite table
reads the equalities between center coordinates and between each coordinate and zero.
It either stops or chooses a coordinate normal or a difference of two coordinate
normals. The current ball is the whole state. In particular there is no external
clock or extra memory. Convexity, suggested as a possible stopping test, would be
constant on this domain. We use the halt entry of the same finite table.

For each configuration the initial center uses explicit nonnegative dyadic values.
Positive rescalings allow the counters and control to be read back at instruction
boundaries. Sim requires a nonempty finite sequence of symmetrizations for each
machine step. Finish gives both directions of halt and output correspondence.
We also give the general compiler from guarded coordinate operations with finite
control, and a bound on its number of axes.
-/

namespace OMA.S_mo_355854

noncomputable section

abbrev E (ι : Type) [Fintype ι] := EuclideanSpace ℝ ι

/-- Orthogonal projection onto the hyperplane with nonzero normal v. -/
def proj {ι : Type} [Fintype ι] (v c : E ι) : E ι :=
  c - (inner ℝ c v / ‖v‖ ^ 2) • v

/-- Steiner symmetrization with open fibers. The coordinate t along a line
is measured in units of v, so the formula permits any nonzero normal. -/
def steiner {ι : Type} [Fintype ι] (v : E ι) (A : Set (E ι)) : Set (E ι) :=
  {x | 2 * |inner ℝ x v / ‖v‖ ^ 2| <
    MeasureTheory.volume.real {t : ℝ | x + t • v ∈ A}}

open scoped Classical in
inductive Action (ι : Type)
  | zero (i : ι)
  | avg (i j : ι) (h : i ≠ j)
  deriving Fintype

def act {ι : Type} (a : Action ι) (x : ι → ℝ) : ι → ℝ :=
  fun k => by
    classical
    exact match a with
    | .zero i => if k = i then 0 else x k
    | .avg i j _ => if k = i ∨ k = j then (x i + x j) / 2 else x k

open scoped Classical in
def normal {ι : Type} [Fintype ι] : Action ι → E ι
  | .zero i => EuclideanSpace.single i 1
  | .avg i j _ => EuclideanSpace.single i 1 - EuclideanSpace.single j 1

def ballOf {ι : Type} [Fintype ι] (x : ι → ℝ) : Set (E ι) :=
  Metric.ball (WithLp.toLp 2 x) 1

abbrev Obs (ι : Type) := (ι → Prop) × (ι → ι → Prop)

def see {ι : Type} (x : ι → ℝ) : Obs ι :=
  (fun i => x i = 0, fun i j => x i = x j)

abbrev Program (Q ι : Type) := Q → Obs ι → Option (Action ι × Q)

def prog {ι Q : Type} (p : Program Q ι) (s : Q × (ι → ℝ)) : Option (Q × (ι → ℝ)) :=
  (p s.1 (see s.2)).map fun z => (z.2, act z.1 s.2)

def arc {α : Type} (f : α → Option α) (x y : α) : Prop := f x = some y

/-- Starting at x, finitely many successful transitions lead to the first stop at y. -/
def Finish {α : Type} (f : α → Option α) (x y : α) : Prop :=
  Relation.ReflTransGen (arc f) x y ∧ f y = none

/-- Simulation with a positive finite number of target steps per source step. -/
def Sim {α β : Type} (f : α → Option α) (g : β → Option β) (R : α → β → Prop) : Prop :=
  ∀ x y, R x y → (f x = none → g y = none) ∧
    ∀ x', f x = some x' → ∃ y', R x' y' ∧ Relation.TransGen (arc g) y y'

abbrev Policy (ι : Type) := Obs ι → Option (Action ι)

def advance {ι : Type} (p : Policy ι) (x : ι → ℝ) : Option (ι → ℝ) :=
  (p (see x)).map fun a => act a x

open scoped Classical in
def steinerStep {ι : Type} [Fintype ι] (p : Policy ι) (u : Set (E ι)) : Option (Set (E ι)) :=
  if h : ∃ x, u = ballOf x then
    (p (see h.choose)).map fun a => steiner (normal a) u
  else none

abbrev Wire (Q ι : Type) := ι ⊕ Q ⊕ (Action ι × Q) ⊕ Q

def layout {Q ι : Type} (x : ι → ℝ) (u : Q → ℝ) (v : Action ι × Q → ℝ) (w : Q → ℝ) :
    Wire Q ι → ℝ :=
  Sum.elim x (Sum.elim u (Sum.elim v w))

open scoped Classical in
def pin {α : Type} (i : α) (r : ℝ) : α → ℝ := fun j => if j = i then r else 0

def display {Q ι : Type} (s : Q × (ι → ℝ)) (r : ℝ) : Wire Q ι → ℝ :=
  layout s.2 (pin s.1 r) 0 0

/-- Two natural counters. A decrement branches to z if the selected
counter is zero, or subtracts one and branches to s if it is positive. -/
inductive Instr (Q : Type)
  | stop
  | incA (q : Q)
  | incB (q : Q)
  | decA (z s : Q)
  | decB (z s : Q)

abbrev Cfg (Q : Type) := Q × ℕ × ℕ
abbrev Machine (Q : Type) := Q → Instr Q

def step {Q : Type} (m : Machine Q) : Cfg Q → Option (Cfg Q)
  | (q,a,b) =>
    match m q with
    | .stop => none
    | .incA i => some (i,a+1,b)
    | .incB i => some (i,a,b+1)
    | .decA i j => some (if a = 0 then (i,a,b) else (j,a-1,b))
    | .decB i j => some (if b = 0 then (i,a,b) else (j,a,b-1))

inductive Reg
  | base | left | right | tmp
  deriving DecidableEq

instance : Fintype Reg :=
  ⟨{.base, .left, .right, .tmp}, by intro i; cases i <;> simp⟩

inductive Phase
  | ready | clear | beforeA | beforeB | doA | doB
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.ready, .clear, .beforeA, .beforeB, .doA, .doB}, by intro i; cases i <;> simp⟩

abbrev Proc (Q : Type) := Phase × Q

/-- The three non-scratch registers are r, r/2^a, r/2^b. -/
def encode {Q : Type} (c : Cfg Q) (r : ℝ) : Proc Q × (Reg → ℝ) :=
  ((.ready, c.1), fun i => match i with
    | .base => r
    | .left => r * (1 / 2) ^ c.2.1
    | .right => r * (1 / 2) ^ c.2.2
    | .tmp => 0)

def realize {Q : Type} (c : Cfg Q) (s : Proc Q × (Reg → ℝ)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ s = encode c r

abbrev SpaceIndex (Q : Type) := Wire (Proc Q) Reg

def start {Q : Type} [Fintype Q] (c : Cfg Q) : Set (E (SpaceIndex Q)) :=
  ballOf (display (encode c 1) 1)

def represents {Q : Type} [Fintype Q] (c : Cfg Q) (X : Set (E (SpaceIndex Q))) : Prop :=
  ∃ r t : ℝ, 0 < r ∧ 0 < t ∧ X = ballOf (display (encode c r) t)

theorem main :
    (∀ (ι : Type) [Fintype ι], Finite (Obs ι) ∧
      ∀ (a : Action ι), normal a ≠ 0 ∧
        ∀ x : ι → ℝ, steiner (normal a) (ballOf x) = ballOf (act a x)) ∧
    (∀ (Q ι : Type) [Fintype Q] [Fintype ι],
      Fintype.card (Wire Q ι) ≤ Fintype.card ι +
        (Fintype.card ι * Fintype.card ι + 2) * Fintype.card Q ∧
      ∀ p : Program Q ι, ∃ u : Policy (Wire Q ι),
        Sim (prog p) (steinerStep u) (fun s X => ∃ r : ℝ, 0 < r ∧ X = ballOf (display s r))) ∧
    ∀ (Q : Type) [Fintype Q],
      (∀ c d : Cfg Q, ∀ X, represents c X → represents d X → c = d) ∧
      ∀ m : Machine Q, ∃ u : Policy (SpaceIndex Q),
        Sim (step m) (steinerStep u) represents ∧
        ∀ c : Cfg Q,
          (∀ d, Finish (step m) c d ↔
            ∃ X, Finish (steinerStep u) (start c) X ∧ represents d X) ∧
          (∀ X, Finish (steinerStep u) (start c) X →
            ∃ d, Finish (step m) c d ∧ represents d X) := by
  sorry

end

end OMA.S_mo_355854

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Maximum return time in discrete rectangular billiards

Source: https://mathoverflow.net/questions/370597 (DSblizzard)
Credit: @samuelkahessay

The first question asks for the maximum as a function of a,b,n. Use the edited
square-ball rules, including the collision code in answer 370931. Sites
are 0 through a-1 and 0 through b-1. Read a state after resolving all contacts,
before moving. Test both positions alone and full labelled states as in the code.

Compute the answer by transfer matrices. Keep starts surviving N steps, N the
number of configurations. For each start make a second matrix sending returns
to a cemetery state. The longest surviving time in this matrix, plus one, gives
the waiting time. Zero denotes no allowable starts, N+1 denotes unbounded wait.
The formula makes no claim about the asymptotic growth question.
-/

namespace OMA.S_mo_370597

abbrev Point := ℤ × ℤ
abbrev Dir := Bool × Bool
abbrev Sites (a b n : ℕ) := Fin n → Fin a × Fin b
abbrev Config (a b n : ℕ) := Sites a b n × (Fin n → Dir)

variable {a b n : ℕ}

def vel (d : Dir) : Point :=
  let u : ℤ := if d.2 then 1 else -1
  if d.1 then (u, 0) else (0, u)

def encode (v : Point) : Dir := (decide (v.1 ≠ 0), decide (v.1 + v.2 > 0))

def pos (p : Sites a b n) (i : Fin n) : Point := ((p i).1.val, (p i).2.val)

def inside (a b : ℕ) (p : Point) : Prop := 0 ≤ p.1 ∧ p.1 < a ∧ 0 ≤ p.2 ∧ p.2 < b

instance (a b : ℕ) (p : Point) : Decidable (inside a b p) := by unfold inside; infer_instance

def diag (d : Point) : Bool := decide (|d.1| = 1 ∧ |d.2| = 1)

def legal (p : Sites a b n) : Bool :=
  decide (∀ i j, i ≠ j →
    let d := pos p i - pos p j
    2 ≤ |d.1| + |d.2| ∧ Even (|d.1| + |d.2|)) &&
  decide (∀ i, (Finset.univ.filter fun j => diag (pos p i - pos p j)).card ≤ 1)

/-- Relative displacement d = pᵢ - pⱼ. At diagonal contact a closing pair
adds d to the first velocity, covering both parallel and perpendicular cases.
Head-on tip contact reverses the velocity. -/
def hit (d v w : Point) : Option Point :=
  if diag d ∧ d.1 * (v.1 - w.1) + d.2 * (v.2 - w.2) < 0 then some (v + d)
  else if |d.1| + |d.2| = 2 ∧ d + v = w then some (-v)
  else none

def impacts (p : Sites a b n) (u : Fin n → Dir) (i : Fin n) : List Point :=
  let v := vel (u i)
  let wall := if inside a b (pos p i + v) then [] else [-v]
  wall ++ (List.finRange n).filterMap fun j => hit (pos p i - pos p j) v (vel (u j))

def clear (p : Sites a b n) (u : Fin n → Dir) : Bool :=
  decide (∀ i, impacts p u i = [])

def resolve (p : Sites a b n) : Option (Fin n → Dir) → Option (Fin n → Dir)
  | none => none
  | some u =>
    if ∀ i, (impacts p u i).length ≤ 1 then
      some fun i => encode ((impacts p u i).headD (vel (u i)))
    else none

/-- A stationary collision round fixes the velocities. After 4^n rounds an
unresolved configuration has repeated velocities and can never settle. -/
def advance (s : Config a b n) : Option (Config a b n) :=
  let q i := pos s.1 i + vel (s.2 i)
  if legal s.1 && clear s.1 s.2 then
    if h : ∀ i, inside a b (q i) then
      let p : Sites a b n := fun i =>
        (⟨(q i).1.toNat, by have := (h i).1; have := (h i).2.1; omega⟩,
         ⟨(q i).2.toNat, by have := (h i).2.2.1; have := (h i).2.2.2; omega⟩)
      ((resolve p)^[4 ^ n] (some s.2)).bind fun u =>
        if legal p && clear p u then some (p, u) else none
    else none
  else none

def returned (full : Bool) (s t : Config a b n) : Bool :=
  decide (s.1 = t.1) && (!full || decide (s.2 = t.2))

def step (x : Option (Config a b n)) := x.bind advance

def stop (full : Bool) (s : Config a b n) (x : Option (Config a b n)) :=
  (step x).filter fun t => !(returned full s t)

def transfer {α : Type} [DecidableEq α] (f : α → α) : Matrix α α ℕ :=
  Matrix.of fun x y => if f x = y then 1 else 0

def maximum (a b n : ℕ) (full : Bool) : ℕ :=
  let N := Fintype.card (Config a b n)
  let live := Finset.univ.filter fun s : Config a b n =>
    (transfer step ^ N) (some s) none = 0
  live.sup fun s => (Finset.range (N + 1)).sup fun k =>
    if (transfer (stop full s) ^ k) (some s) none = 0 then k + 1 else 0

theorem main :
    ∀ (a b n : ℕ) (full : Bool) (k : ℕ),
    maximum a b n full ≤ min k (Fintype.card (Config a b n)) ↔
    ∀ s : Config a b n, (∀ m : ℕ, step^[m] (some s) ≠ none) →
      ∃ r : ℕ, 0 < r ∧ r ≤ k ∧
        ∃ t, step^[r] (some s) = some t ∧ returned full s t = true := by
  sorry

end OMA.S_mo_370597

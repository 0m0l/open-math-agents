import Mathlib

/-!
# SWAT vs Rioters
Source: https://mathoverflow.net/questions/81523
Credit: @kent234535

The formalized question is the finite-graph algorithm and its optimal guaranteed
number of moves. The Boolean turn records which player is to move. Each ply
starts with the pointwise real comparison and removal. Arc capacities are
indexed by ordered endpoints. An undirected edge weight gives the same
capacity on both orientations. An initial position with all opponents removed
takes zero moves. A deadlock with surviving opponents is an avoiding outcome.
The executable solver uses a finite exact comparison table, covering arbitrary
real strength functions through their values at the possible unit counts.
-/

namespace OMA.S_mo_81523

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Position (V : Type) := V → ℕ
abbrev Flow (V : Type) := V → V → ℕ
abbrev Raw (V : Type) := (Position V × Position V) × Bool
abbrev State (V : Type) (a b : ℕ) :=
  ((V → Fin (a + 1)) × (V → Fin (b + 1))) × Bool

def total (p : Position V) : ℕ := ∑ u, p u

def outgoing (f : Flow V) (u : V) : ℕ := ∑ v, f u v

def incoming (f : Flow V) (v : V) : ℕ := ∑ u, f u v

def Legal (G : SimpleGraph V) (cap : V → V → WithTop ℕ) (p : Position V)
    (f : Flow V) : Prop :=
  (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
  (∀ u v, (f u v : WithTop ℕ) ≤ cap u v) ∧
  (∀ u, outgoing f u ≤ p u) ∧ ∃ u v, 0 < f u v

def moved (p : Position V) (f : Flow V) : Position V :=
  fun v => p v - outgoing f v + incoming f v

def capture (beats : ℕ → ℕ → Bool) (x : Raw V) : Position V :=
  fun v => if beats (x.1.1 v) (x.1.2 v) then 0 else x.1.2 v

def eliminated (beats : ℕ → ℕ → Bool) (x : Raw V) : Prop :=
  ∀ v, capture beats x v = 0

def available (beats : ℕ → ℕ → Bool) (x : Raw V) : Position V :=
  if x.2 then x.1.1 else capture beats x

def after (beats : ℕ → ℕ → Bool) (x : Raw V) (f : Flow V) : Raw V :=
  if x.2 then ((moved x.1.1 f, capture beats x), false)
  else ((x.1.1, moved (capture beats x) f), true)

def Next (G : SimpleGraph V) (cap : V → V → WithTop ℕ) (beats : ℕ → ℕ → Bool)
    (x y : Raw V) : Prop :=
  ¬ eliminated beats x ∧ ∃ f, Legal G cap (available beats x) f ∧ y = after beats x f

noncomputable def exactComparison (S R : ℕ → ℝ) : ℕ → ℕ → Bool := by
  classical
  exact fun u v => decide (R v ≤ S u)

/-- Win within the specified number of positive displacements. Capture takes
place before a turn, including at the initial state. If neither capture nor a
legal displacement is available, elimination has not been achieved. -/
def Within {X : Type} (finish : X → Prop) (next : X → X → Prop)
    (first : X → Bool) : ℕ → X → Prop
  | 0, x => finish x
  | n + 1, x => finish x ∨
      if first x then ∃ y, next x y ∧ Within finish next first n y
      else (∃ y, next x y) ∧ ∀ y, next x y → Within finish next first n y

abbrev WinsWithin (G : SimpleGraph V) (cap : V → V → WithTop ℕ)
    (beats : ℕ → ℕ → Bool) := Within (eliminated beats) (Next G cap beats) Prod.snd

/-- A set of positions in which the opponent can keep some units from capture.
On the first player's turn every legal reply must stay in the set. On the
opponent's turn it suffices to have one such reply, or to have no legal move. -/
def EscapeInvariant (G : SimpleGraph V) (cap : V → V → WithTop ℕ)
    (beats : ℕ → ℕ → Bool) (x : Raw V) : Prop :=
  ∃ safe : Raw V → Prop, safe x ∧ ∀ y, safe y → ¬ eliminated beats y ∧
    if y.2 then ∀ z, Next G cap beats y z → safe z
    else (¬ ∃ z, Next G cap beats y z) ∨ ∃ z, Next G cap beats y z ∧ safe z

def decode {a b : ℕ} (x : State V a b) : Raw V :=
  ((fun v => (x.1.1 v).val, fun v => (x.1.2 v).val), x.2)

def lookup {a b : ℕ} (table : Fin (a+1) → Fin (b+1) → Bool) : ℕ → ℕ → Bool :=
  fun s r => if hs : s < a+1 then
    if hr : r < b+1 then table ⟨s, hs⟩ ⟨r, hr⟩ else false
  else false

def finiteFinish {a b : ℕ} (table : Fin (a+1) → Fin (b+1) → Bool)
    (x : State V a b) : Bool :=
  decide (∀ v, table (x.1.1 v) (x.1.2 v) = true ∨ (x.1.2 v).val = 0)

def flowLegal (G : SimpleGraph V) [DecidableRel G.Adj] (cap : V → V → WithTop ℕ)
    (p : Position V) (f : Flow V) : Bool :=
  decide ((∀ u v, ¬ G.Adj u v → f u v = 0) ∧
    (∀ u v, (f u v : WithTop ℕ) ≤ cap u v) ∧
    (∀ u, outgoing f u ≤ p u) ∧ ∃ u v, 0 < f u v)

def finiteNext {a b : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (cap : V → V → WithTop ℕ) (table : Fin (a+1) → Fin (b+1) → Bool)
    (x y : State V a b) : Bool :=
  !finiteFinish table x && decide (∃ k : V → V → Fin (a+b+1),
    let f : Flow V := fun u v => (k u v).val
    flowLegal G cap (available (lookup table) (decode x)) f = true ∧
      decode y = after (lookup table) (decode x) f)

def finiteWithin {X : Type} [Fintype X] (finish : X → Bool) (next : X → X → Bool)
    (first : X → Bool) : ℕ → X → Bool
  | 0, x => finish x
  | n + 1, x => finish x ||
      if first x then decide (∃ y, next x y = true ∧ finiteWithin finish next first n y = true)
      else decide ((∃ y, next x y = true) ∧
        ∀ y, next x y = true → finiteWithin finish next first n y = true)

def least (p : ℕ → Bool) : ℕ → Option ℕ
  | 0 => if p 0 then some 0 else none
  | n+1 => match least p n with
    | some j => some j
    | none => if p (n+1) then some (n+1) else none

def solve {a b : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (cap : V → V → WithTop ℕ) (table : Fin (a+1) → Fin (b+1) → Bool) (x : State V a b) :
    Option ℕ :=
  least (fun n => finiteWithin (finiteFinish table) (finiteNext G cap table) Prod.snd n x)
    (Fintype.card (State V a b))

def Budget (a b : ℕ) (x : Raw V) : Prop :=
  total x.1.1 ≤ a ∧ total x.1.2 ≤ b

def encode (a b : ℕ) (x : Raw V) (hx : Budget a b x) : State V a b :=
  ((fun v => ⟨x.1.1 v, Nat.lt_succ_of_le (by
      have h : x.1.1 v ≤ total x.1.1 :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)
      exact h.trans hx.1)⟩,
    fun v => ⟨x.1.2 v, Nat.lt_succ_of_le (by
      have h : x.1.2 v ≤ total x.1.2 :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)
      exact h.trans hx.2)⟩), x.2)

def tableOf (beats : ℕ → ℕ → Bool) (a b : ℕ) : Fin (a+1) → Fin (b+1) → Bool :=
  fun u v => beats u.val v.val

noncomputable def solveOriginal (G : SimpleGraph V) [DecidableRel G.Adj]
    (cap : V → V → WithTop ℕ) (S R : ℕ → ℝ) (x : Raw V) : Option ℕ :=
  solve G cap (tableOf (exactComparison S R) (total x.1.1) (total x.1.2))
    (encode (total x.1.1) (total x.1.2) x ⟨le_rfl, le_rfl⟩)

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (cap : V → V → WithTop ℕ)
    (S R : ℕ → ℝ) (x : Raw V),
    ((∀ t, solveOriginal G cap S R x = some t ↔
        WinsWithin G cap (exactComparison S R) t x ∧
        ∀ j < t, ¬ WinsWithin G cap (exactComparison S R) j x) ∧
      (solveOriginal G cap S R x = none ↔ EscapeInvariant G cap (exactComparison S R) x)) := by
  sorry

end OMA.S_mo_81523

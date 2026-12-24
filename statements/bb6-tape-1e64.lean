import Mathlib

/-!
# A 6-state counter whose tape was followed to length 10⁶⁴

Source: https://wiki.bbchallenge.org/wiki/Holdouts_lists
Credit: @drdedge

Question: does the 6-state 2-symbol Turing machine 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---
halt when started in state A on the blank two-way infinite tape?

`main` asserts that it never halts. A proof of its negation shows that it halts.
The symbol 0 is `false` and the symbol 1 is `true`.
-/

namespace OMA.S_bb6_tape_1e64

/-- The six states. -/
inductive State
  | A
  | B
  | C
  | D
  | E
  | F

/-- Head movement. -/
inductive Dir
  | L
  | R

/-- The transition table: (symbol written, move, next state), or `none` to halt. -/
def rule : State → Bool → Option (Bool × Dir × State)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .C)
  | .B, false => some (false, .R, .C)
  | .B, true => some (true, .R, .F)
  | .C, false => some (true, .R, .D)
  | .C, true => some (false, .R, .E)
  | .D, false => some (true, .L, .E)
  | .D, true => some (false, .R, .A)
  | .E, false => some (false, .L, .A)
  | .E, true => some (false, .L, .E)
  | .F, false => some (true, .R, .E)
  | .F, true => none

/-- A configuration. `left` lists the cells to the left of the head, nearest first, and
`right` those to its right, nearest first. Every cell beyond the end of a list is blank. -/
structure Config where
  state : State
  left : List Bool
  head : Bool
  right : List Bool

/-- One step of the machine; `none` when no transition applies (the machine halts). -/
def step (c : Config) : Option Config :=
  match rule c.state c.head with
  | none => none
  | some (w, .R, q) => some ⟨q, w :: c.left, c.right.headD false, c.right.tail⟩
  | some (w, .L, q) => some ⟨q, c.left.tail, c.left.headD false, w :: c.right⟩

/-- State A on the blank tape. -/
def initial : Config := ⟨.A, [], false, []⟩

/-- The machine halts from `c` if after some finite number of steps it has stopped. -/
def Halts (c : Config) : Prop :=
  ∃ n : ℕ, (fun o : Option Config => o.bind step)^[n] (some c) = none

theorem main : ¬ Halts initial := by
  sorry

end OMA.S_bb6_tape_1e64

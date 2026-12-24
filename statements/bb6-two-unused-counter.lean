import Mathlib.Data.List.Basic

/-!
# A 6-state counter with only ten instructions, still undecided

Source: https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt (line 478)
Problem: https://lefttosolve.com/cs/p/bb6-two-unused-counter
Credit: @thatoneguy006

1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---
-/

namespace OMA.S_bb6_two_unused_counter

inductive State where
  | A | B | C | D | E | F

/-- The triple gives the written bit, whether to move right, and the next state.
A missing instruction halts immediately. -/
def table : State → Bool → Option (Bool × Bool × State)
  | .A, false => some (true, true, .B)
  | .A, true => some (true, false, .D)
  | .B, false => some (true, true, .C)
  | .B, true => some (false, true, .B)
  | .C, false => some (true, false, .A)
  | .C, true => some (true, true, .C)
  | .D, false => some (true, false, .E)
  | .D, true => some (false, false, .A)
  | .E, false => some (true, false, .F)
  | .E, true => none
  | .F, false => some (true, false, .C)
  | .F, true => none

/-- Both sides are nearest first and implicitly extend forever with false. -/
structure Cfg where
  q : State
  l : List Bool
  h : Bool
  r : List Bool

def step (c : Cfg) : Option Cfg :=
  match table c.q c.h with
  | none => none
  | some (b, true, q) => some ⟨q, b :: c.l, c.r.headD false, c.r.tail⟩
  | some (b, false, q) => some ⟨q, c.l.tail, c.l.headD false, b :: c.r⟩

def run : ℕ → Option Cfg
  | 0 => some ⟨.A, [], false, []⟩
  | n + 1 => (run n).bind step

/-- Nonhalting on the all-zero tape. Its negation asserts a finite halt. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_bb6_two_unused_counter

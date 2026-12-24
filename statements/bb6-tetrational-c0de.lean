import Mathlib.Data.List.Basic

/-!
# A 6-state machine expected to halt after a tower of powers (1LF1LA version)

Source: https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt (line 61)
Problem: https://lefttosolve.com/cs/p/bb6-tetrational-c0de
Credit: @thatoneguy006

1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE
-/

namespace OMA.S_bb6_tetrational_c0de

inductive State where
  | A | B | C | D | E | F

/-- The triple gives the written bit, whether to move right, and the next state.
A missing instruction halts immediately. -/
def table : State → Bool → Option (Bool × Bool × State)
  | .A, false => some (true, true, .B)
  | .A, true => some (false, false, .C)
  | .B, false => some (true, false, .C)
  | .B, true => some (false, true, .D)
  | .C, false => some (true, false, .F)
  | .C, true => some (true, false, .A)
  | .D, false => some (true, false, .B)
  | .D, true => some (true, true, .E)
  | .E, false => some (true, true, .B)
  | .E, true => some (true, false, .E)
  | .F, false => none
  | .F, true => some (false, false, .E)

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

end OMA.S_bb6_tetrational_c0de

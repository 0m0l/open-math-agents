import Mathlib.Data.List.Basic

/-!
# A 6-state machine followed for 10^2848 steps without a halt

Source: https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt (line 393)
Problem: https://lefttosolve.com/cs/p/bb6-two-start-map
Credit: @thatoneguy006

1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB
-/

namespace OMA.S_bb6_two_start_map

inductive State where
  | A | B | C | D | E | F

/-- The triple gives the written bit, whether to move right, and the next state.
A missing instruction halts immediately. -/
def table : State → Bool → Option (Bool × Bool × State)
  | .A, false => some (true, true, .B)
  | .A, true => some (true, true, .F)
  | .B, false => some (true, false, .C)
  | .B, true => none
  | .C, false => some (true, false, .E)
  | .C, true => some (true, true, .D)
  | .D, false => some (true, true, .A)
  | .D, true => some (false, true, .C)
  | .E, false => some (false, false, .F)
  | .E, true => some (false, false, .A)
  | .F, false => some (false, false, .D)
  | .F, true => some (false, true, .B)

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

end OMA.S_bb6_two_start_map

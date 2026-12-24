import Mathlib.Data.List.Basic

/-!
# A 6-state machine equal to a rewriting system on two stacks

Source: https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt (line 198)
Problem: https://lefttosolve.com/cs/p/bb6-mixed-radix-two-stacks
Credit: @thatoneguy006

1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD
-/

namespace OMA.S_bb6_mixed_radix_two_stacks

inductive State where
  | A | B | C | D | E | F

/-- The triple gives the written bit, whether to move right, and the next state.
A missing instruction halts immediately. -/
def table : State → Bool → Option (Bool × Bool × State)
  | .A, false => some (true, true, .B)
  | .A, true => some (true, false, .E)
  | .B, false => some (false, true, .C)
  | .B, true => some (false, true, .B)
  | .C, false => some (true, true, .D)
  | .C, true => some (true, true, .F)
  | .D, false => some (true, false, .A)
  | .D, true => some (false, false, .E)
  | .E, false => some (false, false, .D)
  | .E, true => some (false, false, .B)
  | .F, false => none
  | .F, true => some (false, true, .D)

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

end OMA.S_bb6_mixed_radix_two_stacks

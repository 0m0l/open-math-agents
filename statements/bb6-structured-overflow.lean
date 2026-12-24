import Mathlib.Data.List.Basic

/-!
# A 6-state counter with composite digits that overflows irregularly

Source: https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt (line 386)
Problem: https://lefttosolve.com/cs/p/bb6-structured-overflow
Credit: @thatoneguy006

1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF
-/

namespace OMA.S_bb6_structured_overflow

inductive State where
  | A | B | C | D | E | F

/-- The triple gives the written bit, whether to move right, and the next state.
A missing instruction halts immediately. -/
def table : State → Bool → Option (Bool × Bool × State)
  | .A, false => some (true, true, .B)
  | .A, true => none
  | .B, false => some (true, false, .C)
  | .B, true => some (false, false, .C)
  | .C, false => some (true, true, .D)
  | .C, true => some (true, false, .B)
  | .D, false => some (true, false, .E)
  | .D, true => some (true, true, .D)
  | .E, false => some (false, false, .A)
  | .E, true => some (true, false, .F)
  | .F, false => some (true, false, .D)
  | .F, true => some (false, true, .F)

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

end OMA.S_bb6_structured_overflow

import Mathlib.Data.List.Basic

/-!
# A 6-state machine followed for 10^190000 steps without a halt

Source: https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt (line 79)
Problem: https://lefttosolve.com/cs/p/bb6-190000-digits
Credit: @thatoneguy006

1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD
-/

namespace OMA.S_bb6_190000_digits

inductive State where
  | A | B | C | D | E | F

/-- The triple gives the written bit, whether to move right, and the next state.
A missing instruction halts immediately. -/
def table : State → Bool → Option (Bool × Bool × State)
  | .A, false => some (true, true, .B)
  | .A, true => some (true, false, .E)
  | .B, false => some (true, false, .B)
  | .B, true => some (true, false, .C)
  | .C, false => some (true, true, .D)
  | .C, true => some (false, false, .E)
  | .D, false => none
  | .D, true => some (false, true, .B)
  | .E, false => some (true, true, .F)
  | .E, true => some (true, false, .A)
  | .F, false => some (false, true, .A)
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

end OMA.S_bb6_190000_digits

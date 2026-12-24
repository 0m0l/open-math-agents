import Mathlib.Data.List.Basic

/-!
# A 6-state machine run for 2.3e20 steps without a halt

Source: https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt (line 164)
Problem: https://lefttosolve.com/cs/p/bb6-2e20
Credit: @thatoneguy006

1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD
-/

namespace OMA.S_bb6_2e20

inductive State where
  | A | B | C | D | E | F

/-- The triple gives the written bit, whether to move right, and the next state.
A missing instruction halts immediately. -/
def table : State → Bool → Option (Bool × Bool × State)
  | .A, false => some (true, true, .B)
  | .A, true => some (false, false, .C)
  | .B, false => some (true, true, .C)
  | .B, true => some (true, true, .A)
  | .C, false => some (false, true, .D)
  | .C, true => some (true, false, .E)
  | .D, false => some (true, true, .E)
  | .D, true => some (true, true, .F)
  | .E, false => some (true, false, .C)
  | .E, true => some (false, true, .B)
  | .F, false => none
  | .F, true => some (true, true, .D)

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

end OMA.S_bb6_2e20

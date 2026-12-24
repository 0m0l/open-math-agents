import Mathlib.Data.List.Basic

/-!
# A 6-state machine that may be a bouncer with huge parameters

Source: https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt (line 37)
Problem: https://lefttosolve.com/cs/p/bb6-large-bouncer
Credit: @thatoneguy006

1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA
-/

namespace OMA.S_bb6_large_bouncer

inductive State where
  | A | B | C | D | E | F

/-- The triple gives the written bit, whether to move right, and the next state.
A missing instruction halts immediately. -/
def table : State → Bool → Option (Bool × Bool × State)
  | .A, false => some (true, true, .B)
  | .A, true => none
  | .B, false => some (true, false, .C)
  | .B, true => some (false, true, .F)
  | .C, false => some (true, true, .F)
  | .C, true => some (false, false, .D)
  | .D, false => some (false, false, .E)
  | .D, true => some (true, false, .C)
  | .E, false => some (false, true, .C)
  | .E, true => some (false, false, .C)
  | .F, false => some (true, true, .B)
  | .F, true => some (false, true, .A)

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

end OMA.S_bb6_large_bouncer

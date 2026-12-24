import Mathlib.Data.List.Basic

/-!
# A 6-state machine that resembles Beaver Olympiad problem 1

Source: https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt (line 341)
Problem: https://lefttosolve.com/cs/p/bb6-like-bmo1
Credit: @thatoneguy006

1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE
-/

namespace OMA.S_bb6_like_bmo1

inductive State where
  | A | B | C | D | E | F

/-- The triple gives the written bit, whether to move right, and the next state.
A missing instruction halts immediately. -/
def table : State → Bool → Option (Bool × Bool × State)
  | .A, false => some (true, true, .B)
  | .A, true => some (true, true, .D)
  | .B, false => some (false, false, .C)
  | .B, true => some (true, true, .A)
  | .C, false => some (false, true, .A)
  | .C, true => some (true, false, .C)
  | .D, false => some (true, true, .A)
  | .D, true => some (true, false, .E)
  | .E, false => some (true, true, .F)
  | .E, true => some (false, false, .D)
  | .F, false => none
  | .F, true => some (false, true, .E)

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

end OMA.S_bb6_like_bmo1

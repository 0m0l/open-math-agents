import Mathlib.Data.Nat.Notation

/-!
# Beaver Olympiad problem 11: a 6-state machine equal to a five-rule word game

Source: https://wiki.bbchallenge.org/wiki/Beaver_Math_Olympiad
Problem: https://lefttosolve.com/cs/p/bmo-11
Credit: @thatoneguy006

1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LD---
-/

namespace OMA.S_bmo_11

inductive State where
  | A | B | C | D | E | F

inductive Symbol where
  | s0 | s1

/-- Each instruction specifies a symbol to write, a direction (true for
right), and a new state. A missing instruction halts the machine. -/
def table : State → Symbol → Option (Symbol × Bool × State)
  | .A, .s0 => some (.s1, true, .B)
  | .A, .s1 => some (.s0, false, .D)
  | .B, .s0 => some (.s0, false, .C)
  | .B, .s1 => some (.s0, true, .E)
  | .C, .s0 => some (.s1, false, .A)
  | .C, .s1 => some (.s0, true, .D)
  | .D, .s0 => some (.s0, true, .B)
  | .D, .s1 => some (.s0, false, .C)
  | .E, .s0 => some (.s1, true, .C)
  | .E, .s1 => some (.s1, true, .F)
  | .F, .s0 => some (.s0, false, .D)
  | .F, .s1 => none

/-- Each side starts at the nearest cell and extends with zeros forever. -/
structure Cfg where
  q : State
  l : List Symbol
  h : Symbol
  r : List Symbol

def step (c : Cfg) : Option Cfg :=
  match table c.q c.h with
  | none => none
  | some (b, true, q) => some ⟨q, b :: c.l, c.r.headD .s0, c.r.tail⟩
  | some (b, false, q) => some ⟨q, c.l.tail, c.l.headD .s0, b :: c.r⟩

def run : ℕ → Option Cfg
  | 0 => some ⟨.A, [], .s0, []⟩
  | n + 1 => (run n).bind step

/-- Nonhalting from the blank tape. A finite halt refutes this statement. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_bmo_11

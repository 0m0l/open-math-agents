import Mathlib.Data.Nat.Notation

/-!
# A 6-state machine whose near-twin halts, run for 1.8e14 steps

Source: https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt (line 304)
Problem: https://lefttosolve.com/cs/p/bb6-1e14-c
Credit: @thatoneguy006

1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF
-/

namespace OMA.S_bb6_1e14_c

inductive State where
  | A | B | C | D | E | F

inductive Symbol where
  | s0 | s1

/-- Each instruction specifies a symbol to write, a direction (true for
right), and a new state. A missing instruction halts the machine. -/
def table : State → Symbol → Option (Symbol × Bool × State)
  | .A, .s0 => some (.s1, true, .B)
  | .A, .s1 => some (.s1, true, .A)
  | .B, .s0 => some (.s1, false, .C)
  | .B, .s1 => some (.s0, true, .D)
  | .C, .s0 => some (.s1, false, .D)
  | .C, .s1 => some (.s1, false, .B)
  | .D, .s0 => some (.s1, false, .E)
  | .D, .s1 => some (.s0, false, .F)
  | .E, .s0 => some (.s0, true, .A)
  | .E, .s1 => none
  | .F, .s0 => some (.s0, false, .B)
  | .F, .s1 => some (.s1, false, .F)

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

end OMA.S_bb6_1e14_c

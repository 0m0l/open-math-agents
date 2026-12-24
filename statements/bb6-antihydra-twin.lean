import Mathlib.Data.Nat.Notation

/-!
# A 6-state cousin of Antihydra driven by a 4/3 map

Source: https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt (line 152)
Problem: https://lefttosolve.com/cs/p/bb6-antihydra-twin
Credit: @thatoneguy006

1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB
-/

namespace OMA.S_bb6_antihydra_twin

inductive State where
  | A | B | C | D | E | F

inductive Symbol where
  | s0 | s1

/-- Each instruction specifies a symbol to write, a direction (true for
right), and a new state. A missing instruction halts the machine. -/
def table : State → Symbol → Option (Symbol × Bool × State)
  | .A, .s0 => some (.s1, true, .B)
  | .A, .s1 => some (.s0, false, .B)
  | .B, .s0 => some (.s1, false, .C)
  | .B, .s1 => some (.s0, true, .E)
  | .C, .s0 => some (.s1, false, .A)
  | .C, .s1 => some (.s1, false, .D)
  | .D, .s0 => some (.s0, false, .C)
  | .D, .s1 => none
  | .E, .s0 => some (.s0, true, .B)
  | .E, .s1 => some (.s0, true, .F)
  | .F, .s0 => some (.s1, true, .E)
  | .F, .s1 => some (.s1, true, .B)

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

end OMA.S_bb6_antihydra_twin

import Mathlib.Data.Nat.Notation

/-!
# BB(2,5): does a five-symbol machine without any analysis ever halt?

Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
Problem: https://lefttosolve.com/cs/p/bb25-no-analysis
Credit: @thatoneguy006

1RB---3LB4RB0LA_2LB3LA3RB4RA0RA
-/

namespace OMA.S_bb25_no_analysis

inductive State where
  | A | B

inductive Symbol where
  | s0 | s1 | s2 | s3 | s4

/-- Each instruction specifies a symbol to write, a direction (true for
right), and a new state. A missing instruction halts the machine. -/
def table : State → Symbol → Option (Symbol × Bool × State)
  | .A, .s0 => some (.s1, true, .B)
  | .A, .s1 => none
  | .A, .s2 => some (.s3, false, .B)
  | .A, .s3 => some (.s4, true, .B)
  | .A, .s4 => some (.s0, false, .A)
  | .B, .s0 => some (.s2, false, .B)
  | .B, .s1 => some (.s3, false, .A)
  | .B, .s2 => some (.s3, true, .B)
  | .B, .s3 => some (.s4, true, .A)
  | .B, .s4 => some (.s0, true, .A)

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

end OMA.S_bb25_no_analysis

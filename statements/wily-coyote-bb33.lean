import Mathlib.Data.Nat.Notation

/-!
# Wily Coyote: a 3-state 3-symbol machine nobody can decide

Source: https://wiki.bbchallenge.org/wiki/Wily_Coyote
Problem: https://lefttosolve.com/cs/p/wily-coyote-bb33
Credit: @thatoneguy006

1RB2LA1LA_2LA0RA2RC_---0LC2RA
-/

namespace OMA.S_wily_coyote_bb33

inductive State where
  | A | B | C

inductive Symbol where
  | s0 | s1 | s2

/-- Each instruction specifies a symbol to write, a direction (true for
right), and a new state. A missing instruction halts the machine. -/
def table : State → Symbol → Option (Symbol × Bool × State)
  | .A, .s0 => some (.s1, true, .B)
  | .A, .s1 => some (.s2, false, .A)
  | .A, .s2 => some (.s1, false, .A)
  | .B, .s0 => some (.s2, false, .A)
  | .B, .s1 => some (.s0, true, .A)
  | .B, .s2 => some (.s2, true, .C)
  | .C, .s0 => none
  | .C, .s1 => some (.s0, false, .C)
  | .C, .s2 => some (.s2, true, .A)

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

end OMA.S_wily_coyote_bb33

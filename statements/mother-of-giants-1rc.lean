import Mathlib.Data.Nat.Notation

/-!
# Mother of Giants, child 1RC: does this 5-state machine ever settle into fewer states?

Source: https://wiki.bbchallenge.org/wiki/Mother_of_Giants
Problem: https://lefttosolve.com/cs/p/mother-of-giants-1rc
Credit: @thatoneguy006

1RB1LE_0LC0LB_0LD1LC_1RD1RA_1RC0LA
-/

namespace OMA.S_mother_of_giants_1rc

inductive State where
  | A | B | C | D | E

inductive Symbol where
  | s0 | s1

/-- Each instruction specifies a symbol to write, a direction (true for
right), and a new state. A missing instruction halts the machine. -/
def table : State → Symbol → Option (Symbol × Bool × State)
  | .A, .s0 => some (.s1, true, .B)
  | .A, .s1 => some (.s1, false, .E)
  | .B, .s0 => some (.s0, false, .C)
  | .B, .s1 => some (.s0, false, .B)
  | .C, .s0 => some (.s0, false, .D)
  | .C, .s1 => some (.s1, false, .C)
  | .D, .s0 => some (.s1, true, .D)
  | .D, .s1 => some (.s1, true, .A)
  | .E, .s0 => some (.s1, true, .C)
  | .E, .s1 => some (.s0, false, .A)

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

/-- A state has a last visit, counting the initial state at time zero. -/
theorem main : ∃ (q : State) (n : ℕ), (run n).map Cfg.q = some q ∧
    ∀ m : ℕ, n < m → (run m).map Cfg.q ≠ some q := by
  sorry

end OMA.S_mother_of_giants_1rc

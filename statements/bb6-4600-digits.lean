import Mathlib

/-!
# A 6-state bell machine followed for 10^4600 steps without a halt

Source: https://wiki.bbchallenge.org/wiki/Holdouts_lists
Credit: @drdedge

The machine is 1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE: two symbols on a two-way infinite tape,
blank symbol 0 (here `false`), start state A on the blank tape.  It halts exactly when it reads 0 in
state F, the only undefined instruction.

The source asks whether the machine ever halts.  `main` asserts that it never does, so a proof of
`main` answers no, and a proof of its negation answers yes.
-/

namespace OMA.S_bb6_4600_digits

/-- The six states. -/
inductive State
  | A | B | C | D | E | F

/-- A configuration: current state, head position and tape contents (`false` is 0, `true` is 1). -/
structure Cfg where
  state : State
  head : ℤ
  tape : ℤ → Bool

/-- The transition table: symbol written, head movement (1 is right, -1 is left) and next state.
`none` means that no rule applies. -/
def rule : State → Bool → Option (Bool × ℤ × State)
  | .A, false => some (true, 1, .B)
  | .A, true => some (true, 1, .F)
  | .B, false => some (true, -1, .C)
  | .B, true => some (true, 1, .D)
  | .C, false => some (true, -1, .A)
  | .C, true => some (true, -1, .C)
  | .D, false => some (true, 1, .A)
  | .D, true => some (false, 1, .E)
  | .E, false => some (true, 1, .D)
  | .E, true => some (true, -1, .A)
  | .F, false => none
  | .F, true => some (false, -1, .E)

/-- One step of the machine; `none` if the machine has halted. -/
def step (c : Cfg) : Option Cfg :=
  (rule c.state (c.tape c.head)).map fun r =>
    { state := r.2.2
      head := c.head + r.2.1
      tape := Function.update c.tape c.head r.1 }

/-- State A, head at cell 0, every cell blank. -/
def start : Cfg :=
  { state := .A, head := 0, tape := fun _ => false }

/-- The configuration after `n` steps, or `none` if the machine halted before completing them. -/
def run : ℕ → Option Cfg
  | 0 => some start
  | n + 1 => (run n).bind step

/-- The machine never halts on the blank tape. -/
theorem main : ¬ ∃ n : ℕ, run n = none := by
  sorry

end OMA.S_bb6_4600_digits

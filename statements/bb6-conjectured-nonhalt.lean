import Mathlib

/-!
# A 6-state machine conjectured never to halt after 10¹⁶ steps

Source: https://wiki.bbchallenge.org/wiki/Holdouts_lists
Credit: @sbkoth

Standard 6-state 2-symbol Turing machine in tree normal form:
`1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`

Transition table (two-way infinite tape initially filled with `0 = false`, start in state `A`):
- State `A`: `0 ↦ 1RB`, `1 ↦ 0RB`
- State `B`: `0 ↦ 1RC`, `1 ↦ 0LE`
- State `C`: `0 ↦ 1LD`, `1 ↦ 1LA`
- State `D`: `0 ↦ halt`, `1 ↦ 0LC`
- State `E`: `0 ↦ 1RF`, `1 ↦ 1LE`
- State `F`: `0 ↦ 1RA`, `1 ↦ 0RA`

The theorem states that the machine never halts from the all-blank tape (a proof of either
the theorem or its negation resolves the problem).
-/

namespace OMA.S_bb6_conjectured_nonhalt

/-- Control states of the 6-state Turing machine. -/
inductive State : Type
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- Head movement direction. -/
inductive Dir : Type
  | L | R
  deriving DecidableEq, Repr

/-- Transition rule: write bit, move head, enter next state (`none` means halt). -/
def transition : State → Bool → Option (Bool × Dir × State)
  | .A, false => some (true,  .R, .B)
  | .A, true  => some (false, .R, .B)
  | .B, false => some (true,  .R, .C)
  | .B, true  => some (false, .L, .E)
  | .C, false => some (true,  .L, .D)
  | .C, true  => some (true,  .L, .A)
  | .D, false => none
  | .D, true  => some (false, .L, .C)
  | .E, false => some (true,  .R, .F)
  | .E, true  => some (true,  .L, .E)
  | .F, false => some (true,  .R, .A)
  | .F, true  => some (false, .R, .A)

/-- Machine configuration: control state, head position, and two-way infinite binary tape. -/
structure Config : Type where
  st : State
  pos : ℤ
  tape : ℤ → Bool

/-- Move head position one cell left or right. -/
def move (p : ℤ) : Dir → ℤ
  | .L => p - 1
  | .R => p + 1

/-- Single transition step; returns `none` when the machine halts. -/
def step (c : Config) : Option Config :=
  match transition c.st (c.tape c.pos) with
  | none => none
  | some (w, d, q) => some ⟨q, move c.pos d, Function.update c.tape c.pos w⟩

/-- Run the machine for `n` steps from configuration `c`. -/
def run : ℕ → Config → Option Config
  | 0, c => some c
  | n + 1, c => (step c).bind (run n)

/-- Initial configuration: state `A`, head at `0`, all-blank tape. -/
def init : Config :=
  ⟨.A, 0, fun _ => false⟩

/-- Conjecture: the machine `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` never halts when
started on the all-blank tape. -/
theorem main : ∀ n : ℕ, ∃ c : Config, run n init = some c := by
  sorry

end OMA.S_bb6_conjectured_nonhalt

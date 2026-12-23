import Mathlib

-- 3-state 3-symbol Turing machine no. 397: does it halt on the blank tape?
-- Source: https://wiki.bbchallenge.org/wiki/1RB1LB2LC_1LA2RB1RB_---0LA2LA

/-!
Machine 1RB1LB2LC_1LA2RB1RB_---0LA2LA on a two-way infinite tape over the symbols 0, 1, 2
(0 is blank), started in state A on the blank tape:

  state A reads 0: 1RB    reads 1: 1LB    reads 2: 2LC
  state B reads 0: 1LA    reads 1: 2RB    reads 2: 1RB
  state C reads 0: halt   reads 1: 0LA    reads 2: 2LA

An entry such as 1RB means: write 1, move right, go to state B.

The question is open. The theorem states the expected answer, that the machine never halts;
a proof of its negation (the machine halts) answers the question equally well.
The machine halts when it reaches a configuration with no applicable rule (state C reading 0).
-/

namespace OMA.S_bb33_holdout_397

/-- The three states. -/
inductive State
  | A
  | B
  | C

/-- A configuration: current state, head position and the whole tape. -/
structure Config where
  state : State
  head : ℤ
  tape : ℤ → Fin 3

/-- The transition table. A value (w, d, q) means: write w, move the head by d, enter state q.
The value none means that the machine halts. -/
def rule : State → Fin 3 → Option (Fin 3 × ℤ × State)
  | .A, 0 => some (1, 1, .B)
  | .A, 1 => some (1, -1, .B)
  | .A, 2 => some (2, -1, .C)
  | .B, 0 => some (1, -1, .A)
  | .B, 1 => some (2, 1, .B)
  | .B, 2 => some (1, 1, .B)
  | .C, 0 => none
  | .C, 1 => some (0, -1, .A)
  | .C, 2 => some (2, -1, .A)

/-- One step of the machine; none if no rule applies. -/
def step (c : Config) : Option Config :=
  (rule c.state (c.tape c.head)).map fun t =>
    { state := t.2.2
      head := c.head + t.2.1
      tape := Function.update c.tape c.head t.1 }

/-- The starting configuration: state A, head at position 0, blank tape. -/
def start : Config :=
  { state := .A, head := 0, tape := fun _ => 0 }

/-- The configuration after n steps; none if the machine halted before completing n steps. -/
def run : ℕ → Option Config
  | 0 => some start
  | n + 1 => (run n).bind step

/-- Machine no. 397 never halts when started on the blank tape. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_bb33_holdout_397

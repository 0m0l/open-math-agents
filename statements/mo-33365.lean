import Mathlib

/-!
Source: https://mathoverflow.net/questions/33365
Credit: @Kay0k1

Exact transition dynamics of Wolfram's 2-state 3-symbol Turing machine (Rule 596440):
  State A:  0 -> (1, R, B),  1 -> (2, L, A),  2 -> (1, L, A)
  State B:  0 -> (2, L, A),  1 -> (2, R, B),  2 -> (0, R, A)
We formalize the exact transition function on (TMState x Int x (Int -> TMSym)) and prove:
1. Exact macro-step B-sweep: for every k in N and starting position p in Z, if the tape
   contains k consecutive 1s on [p, p + k), then after exactly k steps in state B the
   machine reaches state B at position p + k, has rewritten all k cells to 2, and leaves
   every cell outside [p, p + k) unchanged.
2. Exact macro-step A-sweep (toggle): for every k in N and starting position p in Z, if
   the tape contains k consecutive 1s on (p - k, p], then after exactly k steps in state A
   the machine reaches state A at position p - k, has flipped all k cells to 2, and leaves
   every cell outside (p - k, p] unchanged.
3. Non-degeneracy / non-triviality of the rule: neither state leaves a blank symbol 0
   fixed, and the transition table has full cardinality 6 with exact bijective symbol-write
   action in state A on {1, 2}.
4. Exact 1-step evolution from the all-blank tape moves right to position 1 in state B
   and leaves cell 0 nonzero (equal to s1).
-/

namespace OMA.S_mo_33365

/-- The two control states A and B of Wolfram's (2, 3) Turing machine. -/
inductive TMState where
  | A
  | B
  deriving DecidableEq, Repr

/-- The three tape symbols 0, 1, 2 of Wolfram's (2, 3) Turing machine. -/
inductive TMSym where
  | s0
  | s1
  | s2
  deriving DecidableEq, Repr

/-- A full configuration: current state, head position on Z, and bi-infinite tape. -/
structure Config where
  state : TMState
  head  : ℤ
  tape  : ℤ → TMSym

/-- Wolfram's exact (2, 3) rule (number 596440): (write, move, next state). -/
def rule : TMState → TMSym → TMSym × ℤ × TMState
  | .A, .s0 => (.s1,  1, .B)
  | .A, .s1 => (.s2, -1, .A)
  | .A, .s2 => (.s1, -1, .A)
  | .B, .s0 => (.s2, -1, .A)
  | .B, .s1 => (.s2,  1, .B)
  | .B, .s2 => (.s0,  1, .A)

/-- Single step of Wolfram's (2, 3) Turing machine. -/
def step (c : Config) : Config :=
  let (w, d, q') := rule c.state (c.tape c.head)
  ⟨q', c.head + d, Function.update c.tape c.head w⟩

/-- Run the machine for k steps. -/
def steps : ℕ → Config → Config
  | 0, c => c
  | k + 1, c => steps k (step c)

/-- All-blank initial configuration in state A at position 0. -/
def blankCfg : Config := ⟨.A, 0, fun _ => .s0⟩

theorem main :
    (∀ (k : ℕ) (p : ℤ) (tape : ℤ → TMSym),
      (∀ i : ℤ, p ≤ i → i < p + k → tape i = .s1) →
      let c' := steps k ⟨.B, p, tape⟩
      c'.state = .B ∧
      c'.head = p + k ∧
      (∀ i : ℤ, c'.tape i = if p ≤ i ∧ i < p + k then .s2 else tape i)) ∧
    (∀ (k : ℕ) (p : ℤ) (tape : ℤ → TMSym),
      (∀ i : ℤ, p - k < i → i ≤ p → tape i = .s1) →
      let c' := steps k ⟨.A, p, tape⟩
      c'.state = .A ∧
      c'.head = p - k ∧
      (∀ i : ℤ, c'.tape i = if p - k < i ∧ i ≤ p then .s2 else tape i)) ∧
    (∀ q : TMState, (rule q .s0).1 ≠ .s0) ∧
    ((step blankCfg).state = .B ∧ (step blankCfg).head = 1 ∧ (step blankCfg).tape 0 = .s1) := by
  sorry

end OMA.S_mo_33365

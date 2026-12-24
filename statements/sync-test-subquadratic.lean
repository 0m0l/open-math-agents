import Mathlib

/-!
# Can one test in less than quadratic time whether an automaton can be reset?

Source: D. Eppstein, Reset sequences for monotonic automata, SIAM J. Comput. 19 (1990)
(an `O(n²)`-time test); M. V. Volkov, Synchronizing automata and the Černý conjecture,
LATA 2008 (survey).
Problem: https://lefttosolve.com/cs/p/sync-test-subquadratic
Credit: @nlhoahiep

Given two maps `a, b` from `{0, …, n-1}` to itself, decide whether some product of them (a
composition `a`'s and `b`'s in some order) is a constant map, i.e. whether the automaton with
transitions `a, b` is synchronizing. The known algorithm takes time `O(n²)`. Is there an algorithm
with running time `O(n^{2-ε})` for some `ε > 0`?

Conventions (a standard deterministic word RAM):
* The input is a list of `N = 2n + 1` words: `n`, then `a 0, …, a (n-1)`, then `b 0, …, b (n-1)`.
  The word size is `w = B · ⌈log₂ (N + 2)⌉` bits for a constant `B ≥ 1` chosen by the algorithm;
  words are natural numbers below `2 ^ w` and arithmetic results are taken modulo `2 ^ w`.
* A program is a finite list of instructions over registers `r 0, r 1, …` (register numbers are
  literals) and an unbounded memory `mem : ℕ → ℕ` addressed by register values. Instructions: load
  a constant; `+ - * / %`, bitwise and/or/xor and shifts (`/` and `%` by zero give `0`); load and
  store through an address register; read input word number `r a` (`0` past the end); conditional
  jumps on `r a = 0` and on `r a < r b`; halt with a verdict. Each instruction costs one step. A
  program counter outside the program halts with verdict `false`. At the start `r 0 = N`, all
  other registers and memory cells are `0`.
* A word `u` over `{a, b}` is a list of letters (`false` for `a`, `true` for `b`), applied from
  left to right. The automaton is synchronizing if some word maps all states to one state.
* `main` states that one program decides synchronizability within `C (n + 1)^{2-ε}` steps for
  constants `C, ε > 0`. Its negation answers the question too.
-/

namespace OMA.S_sync_test_subquadratic

/-- Arithmetic and bitwise operations of the word RAM (results reduced modulo `2 ^ w`). -/
inductive Op
  | add | sub | mul | div | mod | and | or | xor | shl | shr

/-- The value of an operation on `w`-bit words. -/
def Op.eval (w : ℕ) : Op → ℕ → ℕ → ℕ
  | .add, a, b => (a + b) % 2 ^ w
  | .sub, a, b => (a + 2 ^ w - b) % 2 ^ w
  | .mul, a, b => (a * b) % 2 ^ w
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => (a <<< b) % 2 ^ w
  | .shr, a, b => a >>> b

/-- Instructions; all register numbers and constants are literals of the program. -/
inductive Instr
  | const (d v : ℕ)
  | op (o : Op) (d a b : ℕ)
  | load (d a : ℕ)
  | store (a s : ℕ)
  | input (d a : ℕ)
  | jumpIfZero (a label : ℕ)
  | jumpIfLt (a b label : ℕ)
  | halt (verdict : Bool)

/-- A program: a finite list of instructions. -/
abbrev Program := List Instr

/-- A machine state: program counter, registers and memory. -/
structure State where
  pc : ℕ
  reg : ℕ → ℕ
  mem : ℕ → ℕ

/-- One step on input `x` with word size `w`: either a halt with a verdict or the next state. -/
def step (p : Program) (w : ℕ) (x : List ℕ) (s : State) : Bool ⊕ State :=
  let set (d v : ℕ) : State :=
    { s with pc := s.pc + 1, reg := Function.update s.reg d v }
  match p[s.pc]? with
  | none => .inl false
  | some (.halt b) => .inl b
  | some (.const d v) => .inr (set d (v % 2 ^ w))
  | some (.op o d a b) => .inr (set d (o.eval w (s.reg a) (s.reg b)))
  | some (.load d a) => .inr (set d (s.mem (s.reg a)))
  | some (.store a v) =>
      .inr { s with pc := s.pc + 1, mem := Function.update s.mem (s.reg a) (s.reg v) }
  | some (.input d a) => .inr (set d (x.getD (s.reg a) 0 % 2 ^ w))
  | some (.jumpIfZero a l) => .inr { s with pc := if s.reg a = 0 then l else s.pc + 1 }
  | some (.jumpIfLt a b l) => .inr { s with pc := if s.reg a < s.reg b then l else s.pc + 1 }

/-- Run for at most `t` steps: `some b` if the program halts with verdict `b` within `t` steps. -/
def run (p : Program) (w : ℕ) (x : List ℕ) : ℕ → State → Option Bool
  | 0, _ => none
  | t + 1, s =>
    match step p w x s with
    | .inl b => some b
    | .inr s' => run p w x t s'

/-- The initial state on an input of `N` words: `r 0 = N`, everything else `0`. -/
def init (N : ℕ) : State :=
  ⟨0, Function.update (fun _ => 0) 0 N, fun _ => 0⟩

/-- The state reached from `q` by reading the word `u` (`false` = `a`, `true` = `b`). -/
def apply {n : ℕ} (a b : Fin n → Fin n) (u : List Bool) (q : Fin n) : Fin n :=
  u.foldl (fun q c => if c then b q else a q) q

/-- Some word over `{a, b}` maps every state to the same state. -/
def Synchronizing {n : ℕ} (a b : Fin n → Fin n) : Prop :=
  ∃ (u : List Bool) (c : Fin n), ∀ q, apply a b u q = c

/-- The input words: `n`, then the values of `a`, then those of `b`. -/
def encode {n : ℕ} (a b : Fin n → Fin n) : List ℕ :=
  n :: ((List.finRange n).map fun q => (a q : ℕ)) ++ (List.finRange n).map fun q => (b q : ℕ)

/-- A deterministic word-RAM program decides whether a two-letter automaton with `n` states is
synchronizing in time `C (n + 1)^{2-ε}`. (A proof of the negation answers the question too.) -/
theorem main : ∃ (p : Program) (B : ℕ) (C ε : ℝ), 1 ≤ B ∧ 0 < ε ∧ 0 < C ∧
    ∀ (n : ℕ) (a b : Fin n → Fin n), ∃ v : Bool,
      run p (B * Nat.clog 2 (2 * n + 3)) (encode a b) ⌊C * ((n : ℝ) + 1) ^ (2 - ε)⌋₊
          (init (2 * n + 1)) = some v ∧ (v = true ↔ Synchronizing a b) := by
  sorry

end OMA.S_sync_test_subquadratic

import Mathlib

/-!
# Truly subquadratic exact edit distance

Source: W. J. Masek and M. S. Paterson, A faster algorithm computing string edit distances,
JCSS 20 (1980) (time `O(n² / log n)`); A. Backurs and P. Indyk, Edit distance cannot be computed
in strongly subquadratic time (unless SETH is false), STOC 2015.
Reference: TCS500 (TCS-7179),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupC/Word.lean#L152
Problem: https://lefttosolve.com/cs/p/b2-tcs-7179
Credit: @nlhoahiep

For the binary alphabet, are there constants `0 < ε ≤ 1`, `C > 0` and one uniform deterministic
word-RAM algorithm that, for every `n ≥ 1` and all `x, y ∈ {0,1}ⁿ`, outputs the exact unit-cost
edit distance `ED(x, y)` in at most `C (n + 1)^{2 - ε}` operations?

Conventions (a standard deterministic word RAM):
* The input is a list of `N` words: `n`, then the bits of `x`, then the bits of `y` (each bit a
  word `0` or `1`), so `N = 2n + 1`. The word size is `w = B · ⌈log₂ (N + 2)⌉` bits for a constant
  `B ≥ 1` chosen by the algorithm; words are natural numbers below `2 ^ w` and arithmetic results
  are taken modulo `2 ^ w`.
* A program is a finite list of instructions over registers `r 0, r 1, …` (register numbers are
  literals) and an unbounded memory `mem : ℕ → ℕ` addressed by register values. Instructions: load
  a constant; `+ - * / %`, bitwise and/or/xor and shifts (`/` and `%` by zero give `0`); load and
  store through an address register; read input word number `r a` (`0` past the end); conditional
  jumps on `r a = 0` and on `r a < r b`; halt. Each instruction costs one step. At the start
  `r 0 = N`, all other registers and memory cells are `0`. The output is `r 1` at the halt; a
  program counter outside the program counts as a halt too.
* `ED x y` is the least number of single-symbol insertions, deletions and substitutions turning
  `x` into `y`, by the standard recursion.
* `main` states that such an algorithm exists. Its negation answers the question too.
-/

namespace OMA.S_b2_tcs_7179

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
  | halt

/-- A program: a finite list of instructions. -/
abbrev Program := List Instr

/-- A machine state: program counter, registers and memory. -/
structure State where
  pc : ℕ
  reg : ℕ → ℕ
  mem : ℕ → ℕ

/-- One step on input `x` with word size `w`: either a halt with output `r 1` or the next state. -/
def step (p : Program) (w : ℕ) (x : List ℕ) (s : State) : ℕ ⊕ State :=
  let set (d v : ℕ) : State :=
    { s with pc := s.pc + 1, reg := Function.update s.reg d v }
  match p[s.pc]? with
  | none => .inl (s.reg 1)
  | some .halt => .inl (s.reg 1)
  | some (.const d v) => .inr (set d (v % 2 ^ w))
  | some (.op o d a b) => .inr (set d (o.eval w (s.reg a) (s.reg b)))
  | some (.load d a) => .inr (set d (s.mem (s.reg a)))
  | some (.store a v) =>
      .inr { s with pc := s.pc + 1, mem := Function.update s.mem (s.reg a) (s.reg v) }
  | some (.input d a) => .inr (set d (x.getD (s.reg a) 0 % 2 ^ w))
  | some (.jumpIfZero a l) => .inr { s with pc := if s.reg a = 0 then l else s.pc + 1 }
  | some (.jumpIfLt a b l) => .inr { s with pc := if s.reg a < s.reg b then l else s.pc + 1 }

/-- Run for at most `t` steps: `some y` if the program halts with output `y` within `t` steps. -/
def run (p : Program) (w : ℕ) (x : List ℕ) : ℕ → State → Option ℕ
  | 0, _ => none
  | t + 1, s =>
    match step p w x s with
    | .inl y => some y
    | .inr s' => run p w x t s'

/-- The initial state on an input of `N` words: `r 0 = N`, everything else `0`. -/
def init (N : ℕ) : State :=
  ⟨0, Function.update (fun _ => 0) 0 N, fun _ => 0⟩

/-- Unit-cost edit distance (Levenshtein distance), by the standard recursion. -/
def ED : List Bool → List Bool → ℕ
  | [], ys => ys.length
  | xs, [] => xs.length
  | a :: xs, b :: ys =>
      min (ED xs ys + if a = b then 0 else 1) (min (ED xs (b :: ys) + 1) (ED (a :: xs) ys + 1))
termination_by xs ys => xs.length + ys.length

/-- The input words for `x` and `y` of length `n`. -/
def encode (n : ℕ) (x y : List Bool) : List ℕ :=
  n :: (x ++ y).map Bool.toNat

/-- A deterministic word-RAM program computes the edit distance of two binary strings of length
`n` in time `C (n + 1)^{2 - ε}`. (A proof of the negation answers the question too.) -/
theorem main : ∃ (p : Program) (B : ℕ) (C ε : ℝ), 1 ≤ B ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < C ∧
    ∀ n ≥ 1, ∀ x y : List Bool, x.length = n → y.length = n →
      run p (B * Nat.clog 2 (2 * n + 3)) (encode n x y)
          ⌊C * ((n : ℝ) + 1) ^ (2 - ε)⌋₊ (init (2 * n + 1)) = some (ED x y) := by
  sorry

end OMA.S_b2_tcs_7179

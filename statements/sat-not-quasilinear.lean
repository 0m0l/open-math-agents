import Mathlib

/-!
# Is SAT outside deterministic quasilinear time?

Source: R. Williams, Time-space tradeoffs for counting NP solutions modulo integers,
Computational Complexity 17 (2008) (time-space lower bounds `n^{2cos(π/7)}` for SAT with
`n^{o(1)}` space); L. Fortnow, Time-space tradeoffs for satisfiability, JCSS 60 (2000).
Reference: TCS500 (TCS-6977),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/RAM.lean#L169
Problem: https://lefttosolve.com/cs/p/sat-not-quasilinear
Credit: @nlhoahiep

Prove that Boolean-formula satisfiability cannot be decided by a deterministic random-access
machine in time `N · (log N)^k` for any constant `k`, with no restriction on memory, where `N` is
the input length in bits.

Conventions (a standard deterministic word RAM):
* The word size is `w = B · ⌈log₂ (N + 2)⌉` bits for a constant `B ≥ 1` chosen by the algorithm;
  words are natural numbers below `2 ^ w` and every arithmetic result is taken modulo `2 ^ w`.
* A program is a finite list of instructions over registers `r 0, r 1, …` (register numbers are
  literals of the program) and an unbounded memory `mem : ℕ → ℕ` addressed by register values.
  Instructions: load a constant; `+ - * / %`, bitwise and/or/xor and shifts (unit cost; `/` and
  `%` by zero give `0`); load and store through an address register; read input bit number
  `r a` (`0` past the end); conditional jumps on `r a = 0` and on `r a < r b`; halt with a
  verdict. Every instruction costs one step. A program counter outside the program halts with
  verdict `false`.
* At the start `r 0 = N`, all other registers and all memory cells are `0`, and the input is the
  read-only bit string of length `N`.
* Boolean formulas are built from variables `x_i` (`i : ℕ`), the constants, negation,
  conjunction and disjunction, encoded in prefix order with self-delimiting codes (a natural
  number `k` is written with the bits of `Nat.bits k`, each as `[true, b]`, then `[false, false]`):
  `x_i ↦ code 0 ++ code i`, `const b ↦ code 1 ++ [b]`, `¬φ ↦ code 2 ++ φ`,
  `φ ∧ ψ ↦ code 3 ++ φ ++ ψ`, `φ ∨ ψ ↦ code 4 ++ φ ++ ψ`. Bit strings encoding no formula are
  no-instances.
* `main` states that no program, constants `B, C, k`, decide SAT within
  `C · (N + 1) · ⌈log₂ (N + 2)⌉ ^ k` steps on every input. Its negation answers the question too.
-/

namespace OMA.S_sat_not_quasilinear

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
def step (p : Program) (w : ℕ) (x : List Bool) (s : State) : Bool ⊕ State :=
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
  | some (.input d a) => .inr (set d (x.getD (s.reg a) false).toNat)
  | some (.jumpIfZero a l) => .inr { s with pc := if s.reg a = 0 then l else s.pc + 1 }
  | some (.jumpIfLt a b l) => .inr { s with pc := if s.reg a < s.reg b then l else s.pc + 1 }

/-- Run for at most `t` steps: `some b` if the program halts with verdict `b` within `t` steps. -/
def run (p : Program) (w : ℕ) (x : List Bool) : ℕ → State → Option Bool
  | 0, _ => none
  | t + 1, s =>
    match step p w x s with
    | .inl b => some b
    | .inr s' => run p w x t s'

/-- The initial state on an input of length `N`: `r 0 = N`, everything else `0`. -/
def init (N : ℕ) : State :=
  ⟨0, Function.update (fun _ => 0) 0 N, fun _ => 0⟩

/-- Boolean formulas. -/
inductive Formula
  | var (i : ℕ)
  | const (b : Bool)
  | neg (φ : Formula)
  | and (φ ψ : Formula)
  | or (φ ψ : Formula)

/-- Truth value under an assignment. -/
def Formula.eval (v : ℕ → Bool) : Formula → Bool
  | .var i => v i
  | .const b => b
  | .neg φ => !φ.eval v
  | .and φ ψ => φ.eval v && ψ.eval v
  | .or φ ψ => φ.eval v || ψ.eval v

/-- Self-delimiting code of a natural number. -/
def code (k : ℕ) : List Bool :=
  (Nat.bits k).flatMap (fun b => [true, b]) ++ [false, false]

/-- Prefix-order encoding of a formula. -/
def Formula.encode : Formula → List Bool
  | .var i => code 0 ++ code i
  | .const b => code 1 ++ [b]
  | .neg φ => code 2 ++ φ.encode
  | .and φ ψ => code 3 ++ φ.encode ++ ψ.encode
  | .or φ ψ => code 4 ++ φ.encode ++ ψ.encode

/-- The SAT language: encodings of satisfiable formulas. -/
def SAT (x : List Bool) : Prop :=
  ∃ φ : Formula, φ.encode = x ∧ ∃ v : ℕ → Bool, φ.eval v = true

/-- No word-RAM program decides SAT in time `C · (N + 1) · ⌈log₂ (N + 2)⌉ ^ k`.
(A proof of the negation answers the question too.) -/
theorem main : ¬ ∃ (p : Program) (B C k : ℕ), 1 ≤ B ∧ ∀ x : List Bool,
    ∃ b : Bool, run p (B * Nat.clog 2 (x.length + 2)) x
        (C * (x.length + 1) * Nat.clog 2 (x.length + 2) ^ k) (init x.length) = some b ∧
      (b = true ↔ SAT x) := by
  sorry

end OMA.S_sat_not_quasilinear

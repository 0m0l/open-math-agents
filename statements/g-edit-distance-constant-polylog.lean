import Mathlib

/-!
# Constant-factor edit-distance approximation in `O(n polylog n)` time

Source: A. Andoni and N. S. Nosatzki, Edit distance in near-linear time: it's a constant factor,
FOCS 2020 (constant factor in time `n^{1+ε}` for every `ε > 0`); D. Chakraborty, D. Das,
E. Goldenberg, M. Koucký and M. Saks, Approximating edit distance within constant factor in
truly sub-quadratic time, J. ACM 67 (2020).
Problem: https://lefttosolve.com/cs/p/g-edit-distance-constant-polylog
Credit: @nlhoahiep

Can the edit distance of two strings be approximated within a constant factor in time
`O(n polylog n)`, `n` the total length?

Conventions (a standard randomized word RAM, as for the known `n^{1+ε}` algorithm):
* The strings have letters in `ℕ` (any alphabet). The input is a list of `N = n + m + 2` words:
  `n`, `m`, the letters of `x` (length `n`), then those of `y` (length `m`). The word size is
  `w = B · ⌈log₂ (N + 2)⌉` bits for a constant `B ≥ 1` chosen by the algorithm; words are natural
  numbers below `2 ^ w`, arithmetic results are taken modulo `2 ^ w`, and the input words are
  read modulo `2 ^ w` too (so the claim is for letters below `2 ^ w`).
* A program is a finite list of instructions over registers `r 0, r 1, …` (register numbers are
  literals) and an unbounded memory `mem : ℕ → ℕ` addressed by register values. Instructions: load
  a constant; `+ - * / %`, bitwise and/or/xor and shifts (`/` and `%` by zero give `0`); load and
  store through an address register; read input word number `r a` (`0` past the end); draw a fair
  random bit; conditional jumps on `r a = 0` and on `r a < r b`; halt. Each instruction costs one
  step. The output is `r 1` at the halt (a program counter outside the program counts as a halt).
  At the start `r 0 = N`, all other registers and memory cells are `0`. The random bit drawn at
  step `i` is `coins i`.
* `ED x y` is the least number of single-letter insertions, deletions and substitutions turning
  `x` into `y`, by the standard recursion.
* Requirement: constants `c ≥ 1`, `C`, `k`; on every input the program halts within
  `t = ⌊C · N · ⌈log₂ (N + 2)⌉ ^ k⌋` steps for every coin sequence, and for at least `2/3` of the
  coin sequences `Fin t → Bool` its output `z` satisfies `ED x y ≤ z ≤ c · ED x y`.
* `main` states that such an algorithm exists. Its negation answers the question too.
-/

namespace OMA.S_g_edit_distance_constant_polylog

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
  | random (d : ℕ)
  | jumpIfZero (a label : ℕ)
  | jumpIfLt (a b label : ℕ)
  | halt

/-- A program: a finite list of instructions. -/
abbrev Program := List Instr

/-- A machine state: step count, program counter, registers and memory. -/
structure State where
  time : ℕ
  pc : ℕ
  reg : ℕ → ℕ
  mem : ℕ → ℕ

/-- One step on input `x` with word size `w` and coins `coins`: a halt with output `r 1`, or the
next state. -/
def step (p : Program) (w : ℕ) (x : List ℕ) (coins : ℕ → Bool) (s : State) : ℕ ⊕ State :=
  let set (d v : ℕ) : State :=
    { s with time := s.time + 1, pc := s.pc + 1, reg := Function.update s.reg d v }
  let jump (c : Bool) (l : ℕ) : State :=
    { s with time := s.time + 1, pc := if c then l else s.pc + 1 }
  match p[s.pc]? with
  | none => .inl (s.reg 1)
  | some .halt => .inl (s.reg 1)
  | some (.const d v) => .inr (set d (v % 2 ^ w))
  | some (.op o d a b) => .inr (set d (o.eval w (s.reg a) (s.reg b)))
  | some (.load d a) => .inr (set d (s.mem (s.reg a)))
  | some (.store a v) =>
      .inr { s with time := s.time + 1, pc := s.pc + 1, mem := Function.update s.mem (s.reg a) (s.reg v) }
  | some (.input d a) => .inr (set d (x.getD (s.reg a) 0 % 2 ^ w))
  | some (.random d) => .inr (set d (coins s.time).toNat)
  | some (.jumpIfZero a l) => .inr (jump (s.reg a = 0) l)
  | some (.jumpIfLt a b l) => .inr (jump (s.reg a < s.reg b) l)

/-- Run for at most `t` steps: `some y` if the program halts with output `y` within `t` steps. -/
def run (p : Program) (w : ℕ) (x : List ℕ) (coins : ℕ → Bool) : ℕ → State → Option ℕ
  | 0, _ => none
  | t + 1, s =>
    match step p w x coins s with
    | .inl y => some y
    | .inr s' => run p w x coins t s'

/-- The initial state on an input of `N` words: `r 0 = N`, everything else `0`. -/
def init (N : ℕ) : State :=
  ⟨0, 0, Function.update (fun _ => 0) 0 N, fun _ => 0⟩

/-- Coins from a finite sequence (`false` after it). -/
def coinsOf {t : ℕ} (r : Fin t → Bool) (i : ℕ) : Bool :=
  if h : i < t then r ⟨i, h⟩ else false

/-- Unit-cost edit distance (Levenshtein distance), by the standard recursion. -/
def ED : List ℕ → List ℕ → ℕ
  | [], ys => ys.length
  | xs, [] => xs.length
  | a :: xs, b :: ys =>
      min (ED xs ys + if a = b then 0 else 1) (min (ED xs (b :: ys) + 1) (ED (a :: xs) ys + 1))
termination_by xs ys => xs.length + ys.length

/-- The input words for `x` and `y`. -/
def encode (x y : List ℕ) : List ℕ :=
  x.length :: y.length :: (x ++ y)

/-- Within `t` steps the program halts on every coin sequence, and for at least `2/3` of the coin
sequences of length `t` its output lies in `[d, c · d]`. -/
def ApproxWithin (p : Program) (w : ℕ) (inp : List ℕ) (t d c : ℕ) : Prop :=
  (∀ r : Fin t → Bool, (run p w inp (coinsOf r) t (init inp.length)).isSome) ∧
    2 * 2 ^ t ≤ 3 * (Finset.univ.filter fun r : Fin t → Bool =>
      ∃ z, run p w inp (coinsOf r) t (init inp.length) = some z ∧ d ≤ z ∧ z ≤ c * d).card

/-- A randomized word-RAM program approximates edit distance within a constant factor in time
`O(N polylog N)`. (A proof of the negation answers the question too.) -/
theorem main : ∃ (p : Program) (B c k : ℕ) (C : ℝ), 1 ≤ B ∧ 1 ≤ c ∧
    ∀ x y : List ℕ, (∀ a ∈ x ++ y, a < 2 ^ (B * Nat.clog 2 ((encode x y).length + 2))) →
      ApproxWithin p (B * Nat.clog 2 ((encode x y).length + 2)) (encode x y)
        ⌊C * (encode x y).length * (Nat.clog 2 ((encode x y).length + 2) : ℝ) ^ k⌋₊ (ED x y) c := by
  sorry

end OMA.S_g_edit_distance_constant_polylog

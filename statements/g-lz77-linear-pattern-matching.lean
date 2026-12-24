import Mathlib

/-!
# Linear-time LZ77 pattern matching

Source: P. Gawrychowski, Pattern matching in Lempel-Ziv compressed strings: fast, simple, and
deterministic, ESA 2011 (time `O(z log (N / z) + m)`); J. Ziv and A. Lempel, A universal algorithm
for sequential data compression, IEEE Trans. Inform. Theory 23 (1977).
Problem: https://lefttosolve.com/cs/p/g-lz77-linear-pattern-matching
Credit: @nlhoahiep

Can pattern matching in an LZ77-compressed text be done in time linear in the compressed size
plus the pattern length? Given an LZ77 parse of a text `T` into `z` phrases and a pattern `P` of
length `m`, decide whether `P` occurs in `T`, in time `O(z + m)`.

Conventions:
* Letters are natural numbers. An LZ77 parse is a list of phrases: a literal letter, or a copy
  `(src, len)` of `len ≥ 1` letters starting at an earlier position `src` of the text decoded so
  far (`src` smaller than its length; the copy may overlap itself, letter by letter).
* A standard deterministic word RAM, with word size `w = B · ⌈log₂ (N + 2)⌉` bits for a constant
  `B ≥ 1`, where `N` is the input size plus the length of the decoded text (as usual for
  compressed texts, a word holds a position of `T`); words are natural numbers below `2 ^ w` and
  arithmetic results are taken modulo `2 ^ w`. Instructions: load a constant; `+ - * / %`, bitwise
  and/or/xor and shifts (`/` and `%` by zero give `0`); load and store through an address
  register; read input word number `r a` (`0` past the end); conditional jumps on `r a = 0` and on
  `r a < r b`; halt with a verdict. Each instruction costs one step. A program counter outside the
  program halts with verdict `false`. At the start `r 0` is the number of input words, all other
  registers and memory cells are `0`.
* The input words are `z`, `m`, the phrases (a literal `c` as the three words `0, c, 0`, a copy as
  `1, src, len`), then the letters of `P`; so there are `3z + m + 2` of them.
* `main` states that one program decides `P` occurs in `T` within `C (z + m + 1)` steps on all
  valid inputs whose letters fit in a word. Its negation answers the question too.
-/

namespace OMA.S_g_lz77_linear_pattern_matching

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

/-- An LZ77 phrase. -/
inductive Phrase
  | lit (c : ℕ)
  | copy (src len : ℕ)

/-- Append `len` letters copied from position `src` on, one at a time (overlap allowed). -/
def copyFrom (src : ℕ) : ℕ → List ℕ → List ℕ
  | 0, t => t
  | k + 1, t => copyFrom (src + 1) k (t ++ [t.getD src 0])

/-- Decode a parse, phrase by phrase. -/
def decode (ps : List Phrase) : List ℕ :=
  ps.foldl (fun t ph => match ph with
    | .lit c => t ++ [c]
    | .copy src len => copyFrom src len t) []

/-- Every copy starts before the end of the text decoded so far and has length at least `1`. -/
def Valid : List Phrase → List ℕ → Prop
  | [], _ => True
  | .lit c :: ps, t => Valid ps (t ++ [c])
  | .copy src len :: ps, t => src < t.length ∧ 1 ≤ len ∧ Valid ps (copyFrom src len t)

/-- The input words of a parse and a pattern. -/
def encode (ps : List Phrase) (P : List ℕ) : List ℕ :=
  ps.length :: P.length :: (ps.flatMap fun ph => match ph with
    | .lit c => [0, c, 0]
    | .copy src len => [1, src, len]) ++ P

/-- A deterministic word-RAM program decides whether a pattern occurs in an LZ77-compressed text
in time linear in the number of phrases plus the pattern length. (A proof of the negation
answers the question too.) -/
theorem main : ∃ (p : Program) (B : ℕ) (C : ℝ), 1 ≤ B ∧
    ∀ (ps : List Phrase) (P : List ℕ), Valid ps [] →
      let N := (encode ps P).length + (decode ps).length
      (∀ a ∈ encode ps P, a < 2 ^ (B * Nat.clog 2 (N + 2))) →
      ∃ v : Bool, run p (B * Nat.clog 2 (N + 2)) (encode ps P)
          ⌊C * ((ps.length + P.length + 1 : ℕ) : ℝ)⌋₊ (init (encode ps P).length) = some v ∧
        (v = true ↔ P <:+: decode ps) := by
  sorry

end OMA.S_g_lz77_linear_pattern_matching

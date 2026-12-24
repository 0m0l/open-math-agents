import Mathlib

/-!
# Triangle detection in `(n + m)^{1 + o(1)}` time

Source: N. Alon, R. Yuster and U. Zwick, Finding and counting given length cycles,
Algorithmica 17 (1997) (time `O(m^{2ω/(ω+1)})`); A. Abboud and V. Vassilevska Williams,
Popular conjectures imply strong lower bounds for dynamic problems, FOCS 2014.
Reference: TCS500,
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupC/Word.lean#L179
Problem: https://lefttosolve.com/cs/p/e-triangle-almost-linear
Credit: @nlhoahiep

Is there a randomized algorithm that decides whether a graph with `n` vertices and `m` edges,
given by adjacency lists, contains a triangle, in time `(n + m)^{1 + o(1)}`?

Conventions (a standard randomized word RAM):
* The input is a list of `N` words. The word size is `w = B · ⌈log₂ (N + 2)⌉` bits for a constant
  `B ≥ 1` chosen by the algorithm; words are natural numbers below `2 ^ w` and arithmetic results
  are taken modulo `2 ^ w`.
* A program is a finite list of instructions over registers `r 0, r 1, …` (register numbers are
  literals) and an unbounded memory `mem : ℕ → ℕ` addressed by register values. Instructions: load
  a constant; `+ - * / %`, bitwise and/or/xor and shifts (`/` and `%` by zero give `0`); load and
  store through an address register; read input word number `r a` (`0` past the end); draw a fair
  random bit; conditional jumps on `r a = 0` and on `r a < r b`; halt with a verdict. Each
  instruction costs one step. A program counter outside the program halts with verdict `false`.
  At the start `r 0 = N`, all other registers and memory cells are `0`.
* The random bit drawn at step `i` is `coins i`. Over `t` steps the algorithm is correct if it
  halts within `t` steps on every coin sequence and gives the right verdict for at least `2/3` of
  the `2 ^ t` sequences `Fin t → Bool` (two-sided bounded error); the right verdict is
  `decide (HasTriangle adj)`.
* A graph on `Fin n` is given by adjacency lists `adj v` (no loops, no repeated neighbours,
  `u ∈ adj v ↔ v ∈ adj u`); it is encoded as `n`, then for each vertex `v` in order the length of
  `adj v` followed by its entries. So `N = 1 + n + 2m`.
* Time `(n + m)^{1 + o(1)}`: one program and `B`, and for every `ε > 0` a constant `C` with time at
  most `C · (N + 2)^{1 + ε}` on every graph.
* `main` states that such an algorithm exists. Its negation answers the question too.
-/

namespace OMA.S_e_triangle_almost_linear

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
  | halt (verdict : Bool)

/-- A program: a finite list of instructions. -/
abbrev Program := List Instr

/-- A machine state: step count, program counter, registers and memory. -/
structure State where
  time : ℕ
  pc : ℕ
  reg : ℕ → ℕ
  mem : ℕ → ℕ

/-- One step on input `x` with word size `w` and coins `coins`. -/
def step (p : Program) (w : ℕ) (x : List ℕ) (coins : ℕ → Bool) (s : State) : Bool ⊕ State :=
  let set (d v : ℕ) : State :=
    { s with time := s.time + 1, pc := s.pc + 1, reg := Function.update s.reg d v }
  let jump (c : Bool) (l : ℕ) : State :=
    { s with time := s.time + 1, pc := if c then l else s.pc + 1 }
  match p[s.pc]? with
  | none => .inl false
  | some (.halt b) => .inl b
  | some (.const d v) => .inr (set d (v % 2 ^ w))
  | some (.op o d a b) => .inr (set d (o.eval w (s.reg a) (s.reg b)))
  | some (.load d a) => .inr (set d (s.mem (s.reg a)))
  | some (.store a v) =>
      .inr { s with time := s.time + 1, pc := s.pc + 1, mem := Function.update s.mem (s.reg a) (s.reg v) }
  | some (.input d a) => .inr (set d (x.getD (s.reg a) 0 % 2 ^ w))
  | some (.random d) => .inr (set d (coins s.time).toNat)
  | some (.jumpIfZero a l) => .inr (jump (s.reg a = 0) l)
  | some (.jumpIfLt a b l) => .inr (jump (s.reg a < s.reg b) l)

/-- Run for at most `t` steps: `some b` if the program halts with verdict `b` within `t` steps. -/
def run (p : Program) (w : ℕ) (x : List ℕ) (coins : ℕ → Bool) : ℕ → State → Option Bool
  | 0, _ => none
  | t + 1, s =>
    match step p w x coins s with
    | .inl b => some b
    | .inr s' => run p w x coins t s'

/-- The initial state on an input of `N` words: `r 0 = N`, everything else `0`. -/
def init (N : ℕ) : State :=
  ⟨0, 0, Function.update (fun _ => 0) 0 N, fun _ => 0⟩

/-- Coins from a finite sequence (`false` after it). -/
def coinsOf {t : ℕ} (r : Fin t → Bool) (i : ℕ) : Bool :=
  if h : i < t then r ⟨i, h⟩ else false

/-- Within `t` steps the program halts on every coin sequence and answers `ans` for at least
`2/3` of the coin sequences of length `t`. -/
def DecidesWithin (p : Program) (w : ℕ) (x : List ℕ) (t : ℕ) (ans : Bool) : Prop :=
  (∀ r : Fin t → Bool, (run p w x (coinsOf r) t (init x.length)).isSome) ∧
    2 * 2 ^ t ≤ 3 * (Finset.univ.filter fun r : Fin t → Bool =>
      run p w x (coinsOf r) t (init x.length) = some ans).card

/-- Adjacency lists of a simple undirected graph on `Fin n`. -/
def ValidAdj {n : ℕ} (adj : Fin n → List (Fin n)) : Prop :=
  (∀ v, v ∉ adj v) ∧ (∀ v, (adj v).Nodup) ∧ ∀ u v, u ∈ adj v ↔ v ∈ adj u

/-- The input words of a graph: `n`, then each list with its length. -/
def encode {n : ℕ} (adj : Fin n → List (Fin n)) : List ℕ :=
  n :: (List.finRange n).flatMap fun v => (adj v).length :: (adj v).map (fun u => (u : ℕ))

/-- The graph has a triangle. -/
def HasTriangle {n : ℕ} (adj : Fin n → List (Fin n)) : Prop :=
  ∃ a b c : Fin n, b ∈ adj a ∧ c ∈ adj b ∧ a ∈ adj c

instance {n : ℕ} (adj : Fin n → List (Fin n)) : Decidable (HasTriangle adj) := by
  unfold HasTriangle; infer_instance

/-- A randomized word-RAM program detects triangles in time `(n + m)^{1 + o(1)}`. (A proof of the
negation answers the question too.) -/
theorem main : ∃ (p : Program) (B : ℕ), 1 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
    ∀ (n : ℕ) (adj : Fin n → List (Fin n)), ValidAdj adj →
      DecidesWithin p (B * Nat.clog 2 ((encode adj).length + 2)) (encode adj)
        ⌊C * (((encode adj).length : ℝ) + 2) ^ (1 + ε)⌋₊ (decide (HasTriangle adj)) := by
  sorry

end OMA.S_e_triangle_almost_linear

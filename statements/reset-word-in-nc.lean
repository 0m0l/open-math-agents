import Mathlib

/-!
# Can a reset word be found in parallel?

Source: D. Eppstein, Reset sequences for monotonic automata, SIAM J. Comput. 19 (1990)
(a reset word in polynomial time; deciding whether one exists is in NC); S. Kiefer and
A. Ryzhikov (2026).
Problem: https://lefttosolve.com/cs/p/reset-word-in-nc
Credit: @nlhoahiep

Given a complete deterministic automaton that has a reset word (a word sending all states to one
state), find one. Can this be done in NC, that is, in time polylogarithmic in the size with
polynomially many processors?

Conventions (NC as logspace-uniform circuits of polynomial size and polylogarithmic depth):
* An automaton has states `0, …, n-1` and letters `0, …, k-1` (`n, k ≥ 1`) and a total transition
  map `δ`. A word is applied letter by letter from the left; it is a reset word when it sends
  every state to the same state. The input is `n` and `k` in unary, then for each state `q` and
  letter `a` (`q` outer) the value `δ q a` as a one-hot block of `n` bits.
* Circuits are over the De Morgan basis (fan-in-2 AND and OR, NOT); on `N` inputs wire `i < N` is
  input `i`, wires `N` and `N + 1` are the constants `false` and `true`, and wire `N + 2 + j` is
  gate `j`, reading only earlier wires; a list of wires is the output. The depth is the largest
  number of gates on a path to an output.
* The output bits are cut into blocks of `k`; a block with a `true` at position `a` (the first
  one) is the letter `a`, an all-`false` block is skipped. This gives the word found.
* A family `fam N` (one circuit per input length `N`) is in NC when its size is at most
  `c (N + 1)^e`, its depth at most `c (⌈log₂ (N + 2)⌉ + 1)^e`, and it is logspace-uniform: given
  `N` in unary and `i` (self-delimiting binary), a deterministic logspace machine decides whether
  bit `i` of the standard bit encoding of `fam N` is `true` (the encoding is self-delimiting, so
  these bits determine the circuit).
* Logspace machines have a read-only input tape and a binary work tape whose head stays below
  `c (⌈log₂ (|x| + 2)⌉ + 1)`.
* `main` states that an NC family finds a reset word whenever one exists. Its negation answers
  the question too.
-/

namespace OMA.S_reset_word_in_nc

/-- A gate of a De Morgan circuit, with the indices of the wires it reads. -/
inductive Gate
  | and (i j : ℕ)
  | or (i j : ℕ)
  | not (i : ℕ)

/-- The value of a gate, given the values `v` of the wires before it. -/
def Gate.eval (v : List Bool) : Gate → Bool
  | .and i j => v.getD i false && v.getD j false
  | .or i j => v.getD i false || v.getD j false
  | .not i => !v.getD i false

/-- The wires a gate reads. -/
def Gate.wires : Gate → List ℕ
  | .and i j => [i, j]
  | .or i j => [i, j]
  | .not i => [i]

/-- A circuit: its gates in order and its output wires. -/
structure Circuit where
  gates : List Gate
  outs : List ℕ

/-- On `n` inputs, every gate reads only earlier wires and the outputs are wires. -/
def Circuit.Valid (C : Circuit) (n : ℕ) : Prop :=
  (∀ k : Fin C.gates.length, ∀ w ∈ C.gates[k].wires, w < n + 2 + k.val) ∧
    ∀ o ∈ C.outs, o < n + 2 + C.gates.length

/-- The values of all wires on input `x` (inputs, the constants `false` and `true`, gates). -/
def Circuit.wireValues (C : Circuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun v g => v ++ [g.eval v]) (x ++ [false, true])

/-- The outputs of the circuit on input `x`. -/
def Circuit.eval (C : Circuit) (x : List Bool) : List Bool :=
  C.outs.map fun o => (C.wireValues x).getD o false

/-- Head moves. -/
inductive Move
  | left | stay | right

/-- Move a head position (it cannot go left of `0`). -/
def Move.apply : Move → ℕ → ℕ
  | .left, i => i - 1
  | .stay, i => i
  | .right, i => i + 1

/-- A deterministic machine with `q` states, a read-only input tape and a binary work tape. From
a state, the input symbol and the work symbol it either halts with a verdict or gives the next
state, the bit to write, and the two head moves. -/
structure Machine (q : ℕ) where
  start : Fin q
  δ : Fin q → Option Bool → Bool → Bool ⊕ (Fin q × Bool × Move × Move)

/-- A configuration: state, input head, work tape and work head. -/
structure Config (q : ℕ) where
  state : Fin q
  inHead : ℕ
  work : ℕ → Bool
  workHead : ℕ

/-- One step on input `x`. -/
def Machine.step {q : ℕ} (M : Machine q) (x : List Bool) (c : Config q) : Bool ⊕ Config q :=
  match M.δ c.state x[c.inHead]? (c.work c.workHead) with
  | .inl b => .inl b
  | .inr (s, b, mi, mw) =>
      .inr ⟨s, mi.apply c.inHead, Function.update c.work c.workHead b, mw.apply c.workHead⟩

/-- Run for at most `t` steps: `some (b, m)` if the machine halts with verdict `b` within `t`
steps, `m` the largest work-head position of the configurations it went through. -/
def Machine.run {q : ℕ} (M : Machine q) (x : List Bool) : ℕ → Config q → Option (Bool × ℕ)
  | 0, _ => none
  | t + 1, c =>
    match M.step x c with
    | .inl b => some (b, c.workHead)
    | .inr c' => (M.run x t c').map fun r => (r.1, max c.workHead r.2)

/-- The initial configuration. -/
def Machine.init {q : ℕ} (M : Machine q) : Config q :=
  ⟨M.start, 0, fun _ => false, 0⟩

/-- `L` is decidable in deterministic logarithmic space. -/
def InL (L : List Bool → Prop) : Prop :=
  ∃ (q : ℕ) (M : Machine q) (c : ℕ), ∀ x : List Bool, ∃ (t : ℕ) (b : Bool) (m : ℕ),
    M.run x t M.init = some (b, m) ∧ (b = true ↔ L x) ∧
      m ≤ c * (Nat.clog 2 (x.length + 2) + 1)

/-- Self-delimiting code of a natural number. -/
def code (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false, false]

/-- The depths of all wires (inputs and constants have depth `0`). -/
def Circuit.wireDepths (C : Circuit) (n : ℕ) : List ℕ :=
  C.gates.foldl (fun d g => d ++ [(g.wires.map fun w => d.getD w 0).foldr max 0 + 1])
    (List.replicate (n + 2) 0)

/-- The depth of a circuit on `n` inputs. -/
def Circuit.depth (C : Circuit) (n : ℕ) : ℕ :=
  (C.outs.map fun o => (C.wireDepths n).getD o 0).foldr max 0

/-- The bit encoding of a gate. -/
def Gate.encode : Gate → List Bool
  | .and i j => [true, false, false] ++ code i ++ code j
  | .or i j => [true, false, true] ++ code i ++ code j
  | .not i => [true, true] ++ code i

/-- The bit encoding of a circuit: its gates, a `false`, its outputs, a `false`. -/
def Circuit.encode (C : Circuit) : List Bool :=
  C.gates.flatMap Gate.encode ++ [false] ++ C.outs.flatMap (fun o => true :: code o) ++ [false]

/-- The state reached from `q` by reading the word `w`. -/
def apply {n k : ℕ} (δ : Fin n → Fin k → Fin n) (w : List (Fin k)) (q : Fin n) : Fin n :=
  w.foldl δ q

/-- `w` is a reset word. -/
def IsReset {n k : ℕ} (δ : Fin n → Fin k → Fin n) (w : List (Fin k)) : Prop :=
  ∃ c, ∀ q, apply δ w q = c

/-- `q` as a one-hot block of `n` bits. -/
def oneHot {n : ℕ} (q : Fin n) : List Bool :=
  List.ofFn fun i : Fin n => decide (i = q)

/-- The input bits of an automaton. -/
def encodeAut {n k : ℕ} (δ : Fin n → Fin k → Fin n) : List Bool :=
  List.replicate n true ++ [false] ++ List.replicate k true ++ [false] ++
    (List.finRange n).flatMap fun q => (List.finRange k).flatMap fun a => oneHot (δ q a)

/-- The word read off the output bits, in blocks of `k`. -/
def decodeWord (k : ℕ) (out : List Bool) : List (Fin k) :=
  (out.toChunks k).filterMap fun blk =>
    (blk.findIdx? id).bind fun a => if h : a < k then some ⟨a, h⟩ else none

/-- A logspace-uniform family of De Morgan circuits of polynomial size and polylogarithmic depth
finds a reset word of every automaton that has one. (A proof of the negation answers the
question too.) -/
theorem main : ∃ (fam : ℕ → Circuit) (c e : ℕ),
    (∀ N, (fam N).Valid N ∧ (fam N).gates.length ≤ c * (N + 1) ^ e ∧
      (fam N).depth N ≤ c * (Nat.clog 2 (N + 2) + 1) ^ e) ∧
    InL (fun x => ∃ N i, x = List.replicate N true ++ [false] ++ code i ∧
      (fam N).encode.getD i false = true) ∧
    ∀ (n k : ℕ) (δ : Fin n → Fin k → Fin n), 1 ≤ n → 1 ≤ k → (∃ w, IsReset δ w) →
      IsReset δ (decodeWord k ((fam (encodeAut δ).length).eval (encodeAut δ))) := by
  sorry

end OMA.S_reset_word_in_nc

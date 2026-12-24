import Mathlib

/-!
# Is Tree Evaluation in logspace?

Source: S. Cook, P. McKenzie, D. Wehr, M. Braverman and R. Santhanam, Pebbles and branching
programs for tree evaluation, ACM TOCT 3 (2012); J. Cook and I. Mertz, Tree evaluation is in space
O(log n · log log n), STOC 2024 / SICOMP 2025.
Problem: https://lefttosolve.com/cs/p/tree-evaluation-in-l
Credit: @nlhoahiep

Tree Evaluation: given a complete binary tree of height `h` whose leaves hold values in
`[k] = {0, …, k-1}` and whose internal nodes hold explicit functions `[k] × [k] → [k]`, compute
the value of the root (each internal node applies its function to the values of its two
children). Is it solvable in deterministic space `O(log n)`, `n` the input length? The best known
bound is `O(log n · log log n)` (Cook–Mertz).

Conventions:
* Nodes are numbered as a heap: the root is `1`, the children of `i` are `2i` and `2i + 1`; the
  internal nodes are `1, …, 2^h - 1` and the leaves `2^h, …, 2^(h+1) - 1` (leaf number `j` is node
  `2^h + j`). An instance is `h`, `k`, the leaf values `leaf j` (`j < 2^h`) and the tables
  `fn i a b` (`1 ≤ i < 2^h`, `a, b < k`), all values below `k`.
* Encoding: a natural number `m` is written self-delimiting (`code m`: the bits of `Nat.bits m`,
  each as `[true, b]`, then `[false, false]`). An instance is `code h`, `code k`, the leaf values in
  order, then the tables node by node, `a` then `b` in increasing order. The decision version
  asks, for an instance followed by `code v`, whether the root value is `v`. (It is equivalent
  in logspace to computing the root; any polynomially related encoding gives the same class.)
* Logspace machines: a deterministic machine with finitely many states, a read-only two-way input
  head on the input bit string (reading `none` past its end; it cannot move left of position `0`)
  and one binary work tape, unbounded to the right. Its space is the largest work-head position
  reached. `InL L`: some machine halts on every input, answers `L x`, and uses space at most
  `c · (⌈log₂ (n + 2)⌉ + 1)` on inputs of length `n`.
* `main` states that Tree Evaluation is in L. Its negation answers the question too (and would
  separate L from P, since Tree Evaluation is in P).
-/

namespace OMA.S_tree_evaluation_in_l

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

/-- The value of the subtree of height `r` rooted at node `i` (leaves at height `0`). -/
def nodeValue (h : ℕ) (leaf : ℕ → ℕ) (fn : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => leaf (i - 2 ^ h)
  | r + 1, i => fn i (nodeValue h leaf fn r (2 * i)) (nodeValue h leaf fn r (2 * i + 1))

/-- The value of the root. -/
def rootValue (h : ℕ) (leaf : ℕ → ℕ) (fn : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  nodeValue h leaf fn h 1

/-- All leaf values and table entries are below `k`. -/
def ValidInstance (h k : ℕ) (leaf : ℕ → ℕ) (fn : ℕ → ℕ → ℕ → ℕ) : Prop :=
  (∀ j < 2 ^ h, leaf j < k) ∧ ∀ i, 1 ≤ i → i < 2 ^ h → ∀ a < k, ∀ b < k, fn i a b < k

/-- Encoding of an instance. -/
def encode (h k : ℕ) (leaf : ℕ → ℕ) (fn : ℕ → ℕ → ℕ → ℕ) : List Bool :=
  code h ++ code k ++ (List.range (2 ^ h)).flatMap (fun j => code (leaf j)) ++
    (List.range (2 ^ h - 1)).flatMap fun i =>
      (List.range k).flatMap fun a => (List.range k).flatMap fun b => code (fn (i + 1) a b)

/-- The Tree Evaluation language: an instance followed by `code v`, where `v` is the root value. -/
def TreeEval (x : List Bool) : Prop :=
  ∃ (h k : ℕ) (leaf : ℕ → ℕ) (fn : ℕ → ℕ → ℕ → ℕ) (v : ℕ), ValidInstance h k leaf fn ∧
    x = encode h k leaf fn ++ code v ∧ rootValue h leaf fn = v

/-- Tree Evaluation is in deterministic logarithmic space. (A proof of the negation answers the
question too.) -/
theorem main : InL TreeEval := by
  sorry

end OMA.S_tree_evaluation_in_l

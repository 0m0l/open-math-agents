import Mathlib

/-!
# Improve Savitch's theorem: directed reachability in deterministic space `o(log² n)`?

Source: W. J. Savitch, Relationships between nondeterministic and deterministic tape complexities,
JCSS 4 (1970) (`NSPACE[s] ⊆ SPACE[O(s²)]`); J. Cook and I. Mertz, Tree evaluation is in space
O(log n · log log n), STOC 2024.
Problem: https://lefttosolve.com/cs/p/savitch-subquadratic
Credit: @nlhoahiep

Savitch's theorem decides directed s–t reachability (STCON, NL-complete) on `n`-vertex graphs in
deterministic space `O(log² n)`, and this has not been improved since 1970. The concrete target:
is STCON decidable in deterministic space `o(log² n)`? (A general simulation
`NSPACE[s] ⊆ SPACE[o(s²)]` for space-constructible `s ≥ log n` would give it.)

Conventions:
* Machines have finitely many states, a read-only two-way input head on the input bit string
  (reading `none` past its end; it cannot move left of position `0`) and one binary work tape,
  unbounded to the right, starting blank (`false`) with both heads at `0`. From a state, the input
  symbol and the work symbol the machine either halts with a verdict or gives the next state, the
  bit to write and the two head moves. Its space is the largest work-head position reached.
* Space `o(log² n)`: one machine that halts on every input with the right verdict, such that for
  every `ε > 0` its space is at most `ε · ⌈log₂ (n + 2)⌉²` on all inputs of length `n ≥ N₀(ε)`.
* A directed graph on `Fin n` is a Boolean adjacency matrix. Encoding: a natural number `m` is
  written self-delimiting (`code m`: the bits of `Nat.bits m`, each as `[true, b]`, then
  `[false, false]`); an instance is `code n`, the `n × n` matrix row by row, `code s`, `code t`.
  Bit strings that encode no instance are no-instances.
* `main` states that STCON is in deterministic space `o(log² n)`. Its negation answers the
  question too (and would separate L from NL).
-/

namespace OMA.S_savitch_subquadratic

/-- Head moves. -/
inductive Move
  | left | stay | right
  deriving DecidableEq

/-- Move a head position (it cannot go left of `0`). -/
def Move.apply : Move → ℕ → ℕ
  | .left, i => i - 1
  | .stay, i => i
  | .right, i => i + 1

/-- A deterministic machine with `q` states, a read-only input tape and a binary work tape. -/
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

/-- `L` is decidable in deterministic space `o(log² n)`. -/
def InSpaceLittleOLogSq (L : List Bool → Prop) : Prop :=
  ∃ (q : ℕ) (M : Machine q),
    (∀ x : List Bool, ∃ (t : ℕ) (b : Bool) (m : ℕ),
      M.run x t M.init = some (b, m) ∧ (b = true ↔ L x)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ x : List Bool, N₀ ≤ x.length → ∀ (t : ℕ) (b : Bool) (m : ℕ),
      M.run x t M.init = some (b, m) → (m : ℝ) ≤ ε * (Nat.clog 2 (x.length + 2) : ℝ) ^ 2

/-- Self-delimiting code of a natural number. -/
def code (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false, false]

/-- Encoding of an instance `(G, s, t)`. -/
def encode (n : ℕ) (adj : Fin n → Fin n → Bool) (s t : ℕ) : List Bool :=
  code n ++ ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => adj i j) ++
    code s ++ code t

/-- Directed s–t reachability: `t` is reachable from `s` along edges of `adj`. -/
def STCON (x : List Bool) : Prop :=
  ∃ (n : ℕ) (adj : Fin n → Fin n → Bool) (s t : Fin n), x = encode n adj s t ∧
    Relation.ReflTransGen (fun i j => adj i j = true) s t

/-- Directed reachability is decidable in deterministic space `o(log² n)`. (A proof of the
negation answers the question too.) -/
theorem main : InSpaceLittleOLogSq STCON := by
  sorry

end OMA.S_savitch_subquadratic

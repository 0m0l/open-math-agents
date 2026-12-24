import Mathlib

/-!
# Four counters: is reachability in polynomial space?

Source: J. Leroux and S. Schmitz, Reachability in vector addition systems is
Ackermann-complete, FOCS 2021; W. Czerwiński, S. Lasota, R. Lazić, J. Leroux and F. Mazowiecki,
Reachability in fixed dimension vector addition systems with states, CONCUR 2020; X. Wang and
H. Tan (2026) (doubly exponential shortest runs in dimension 4).
Problem: https://lefttosolve.com/cs/p/vass4-pspace
Credit: @nlhoahiep

A vector addition system with states has a finite graph whose edges add fixed integer vectors to
`d` counters; the counters must never become negative. Given such a system with `d = 4` counters
(numbers in binary) and two configurations, decide whether the second can be reached from the
first. Can this be done in polynomial space?

Conventions:
* A 4-VASS is a finite list of edges `(p, v, p')`, states `p, p' ∈ ℕ`, `v ∈ ℤ⁴`. A configuration
  is a state and a vector in `ℕ⁴`; an edge `(p, v, p')` leads from `(p, u)` to `(p', u + v)` when
  `u + v ≥ 0`. Reachability is the reflexive-transitive closure of this step relation.
* Instances are written in binary: `code m` is the self-delimiting binary code of `m`, an integer
  is a sign bit followed by `code` of its absolute value; the input is the number of edges, the
  edges (source, target, the four entries), then the two configurations (state, four counters).
  The language is the set of encodings of instances whose target is reachable.
* Polynomial space: a deterministic machine with a read-only input tape and a binary work tape
  halts on every input with the right verdict, its work head staying below `p(|x|)` for a
  polynomial `p` (no time bound is imposed; a polynomial-space machine can be made to halt
  within exponential time anyway).
* `main` states that the language is in PSPACE. Its negation answers the question too.
-/

namespace OMA.S_vass4_pspace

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

/-- Self-delimiting code of a natural number. -/
def code (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false, false]

/-- `L` is decidable in deterministic polynomial space. -/
def InPSPACE (L : List Bool → Prop) : Prop :=
  ∃ (q : ℕ) (M : Machine q) (p : Polynomial ℕ), ∀ x : List Bool, ∃ (t : ℕ) (b : Bool) (m : ℕ),
    M.run x t M.init = some (b, m) ∧ (b = true ↔ L x) ∧ m ≤ p.eval x.length

/-- An edge of a 4-VASS. -/
structure Edge where
  src : ℕ
  dst : ℕ
  vec : Fin 4 → ℤ

/-- A configuration: a state and four counters. -/
abbrev VConfig := ℕ × (Fin 4 → ℕ)

/-- One step along an edge; the counters stay nonnegative because they are natural numbers. -/
def VStep (E : List Edge) (c c' : VConfig) : Prop :=
  ∃ e ∈ E, e.src = c.1 ∧ e.dst = c'.1 ∧ ∀ i, (c'.2 i : ℤ) = c.2 i + e.vec i

/-- A sign bit and the code of the absolute value. -/
def encodeInt (z : ℤ) : List Bool :=
  decide (z < 0) :: code z.natAbs

/-- The bits of a configuration. -/
def encodeConfig (c : VConfig) : List Bool :=
  code c.1 ++ (List.finRange 4).flatMap fun i => code (c.2 i)

/-- The bits of an instance. -/
def encode (E : List Edge) (c₁ c₂ : VConfig) : List Bool :=
  code E.length ++
    E.flatMap (fun e => code e.src ++ code e.dst ++ (List.finRange 4).flatMap fun i => encodeInt (e.vec i)) ++
    encodeConfig c₁ ++ encodeConfig c₂

/-- The reachability language of 4-VASS. -/
def Reach4 (x : List Bool) : Prop :=
  ∃ (E : List Edge) (c₁ c₂ : VConfig), x = encode E c₁ c₂ ∧ Relation.ReflTransGen (VStep E) c₁ c₂

/-- Reachability in 4-dimensional VASS is in PSPACE. (A proof of the negation answers the
question too.) -/
theorem main : InPSPACE Reach4 := by
  sorry

end OMA.S_vass4_pspace

import Mathlib

/-!
# Can a reversible machine with 4 states and 2 symbols be a computer?

Source: https://arxiv.org/abs/2611.00153 (T. Yokoyama, "On Small Universal Reversible Turing
Machines: Improved Conversions, the Two-State Case, and the Three-State Two-Symbol Case",
October 2026, Definitions 1–3)
Credit: @sbkoth

We follow Definitions 1–3 of Yokoyama (2026) verbatim:
- A quintuple `⟨p, s, t, d, q⟩` has source state `p : ℕ`, read symbol `s : ℕ`, written symbol
  `t : ℕ`, head direction `d ∈ {L, Z, R}` (displacements `-1, 0, +1`), and target state `q : ℕ`.
- A Turing machine is a finite list `T : List Quint`. Only membership in `T` matters.
- Blank symbol is `0`. An instantaneous description (ID) is `(st, pos, tape)` with `st : ℕ`,
  `pos : ℤ`, `tape : ℤ → ℕ`. It halts when no quintuple of `T` applies.
- `T` is deterministic if any two quintuples with the same source state and read symbol are equal.
- `T` is reversible if any two distinct quintuples with the same target state move in the same
  direction and write different symbols (Morita's Definition 5.4 in quintuple form).
- `NStates T` counts distinct source states of `T` (halting states with no outgoing quintuples
  are not counted, per Morita Section 4.2 and Yokoyama Definition 3).
- `NSyms T` counts elements of `{0} ∪ {r.s, r.t | r ∈ T}`.
- Finite IDs are encoded by `Code := ℕ × List ℕ × List ℕ`, where `(q, ls, rs)` denotes state
  `q`, head at `0`, `rs` at cells `0, 1, …`, `ls` at cells `-1, -2, …`, and `0` elsewhere.
- `IsIDOf T (start c)` restricts inputs to finite IDs whose state occurs in `T` (as source or
  target) and whose tape symbols all lie in `{0} ∪ {r.s, r.t | r ∈ T}`.
- The question asks whether there exists a deterministic reversible machine `T` with
  `NStates T ≤ 4` and `NSyms T ≤ 2` whose halting problem on finite IDs of `T` is undecidable
  (a proof of either the statement or its negation resolves the problem).
-/

namespace OMA.S_reversible_4_states_2_symbols

/-- Head movement direction: left (-1), zero-shift (0), or right (+1). -/
inductive Dir : Type
  | L
  | Z
  | R
  deriving DecidableEq, Repr

/-- Head displacement corresponding to a direction. -/
def Dir.disp : Dir → ℤ
  | .L => -1
  | .Z => 0
  | .R => 1

/-- A quintuple `[p, s, t, d, q]`: source state, read symbol, written symbol, direction,
target state. -/
structure Quint : Type where
  p : ℕ
  s : ℕ
  t : ℕ
  d : Dir
  q : ℕ
  deriving DecidableEq, Repr

/-- An instantaneous description: current state, head position, and doubly infinite tape
(`0` is blank). -/
structure ID : Type where
  st : ℕ
  pos : ℤ
  tape : ℤ → ℕ

/-- Determinism: any two quintuples in `T` with the same source state and read symbol are equal. -/
def Deterministic (T : List Quint) : Prop :=
  ∀ r ∈ T, ∀ r' ∈ T, r.p = r'.p → r.s = r'.s → r = r'

/-- Reversibility (Morita Definition 5.4, quintuple form): any two distinct quintuples in `T`
with the same target state move in the same direction and write different symbols. -/
def Reversible (T : List Quint) : Prop :=
  ∀ r ∈ T, ∀ r' ∈ T, r ≠ r' → r.q = r'.q → r.d = r'.d ∧ r.t ≠ r'.t

/-- Number of distinct source states of `T` (halting states with no outgoing quintuples are
not counted). -/
def NStates (T : List Quint) : ℕ :=
  (T.map Quint.p).toFinset.card

/-- The alphabet of `T`: blank `0` together with all symbols read or written by `T`. -/
def syms (T : List Quint) : Finset ℕ :=
  insert 0 ((T.flatMap fun r => [r.s, r.t]).toFinset)

/-- Number of symbols used by `T` (counting the blank `0`). -/
def NSyms (T : List Quint) : ℕ :=
  (syms T).card

/-- Single transition step of `T`. -/
def Step (T : List Quint) (a b : ID) : Prop :=
  ∃ r ∈ T, r.p = a.st ∧ r.s = a.tape a.pos ∧
    b = ⟨r.q, a.pos + r.d.disp, Function.update a.tape a.pos r.t⟩

/-- `T` halts from `a` if it reaches a halting ID (no applicable quintuple) in finitely many
steps. -/
inductive Halts (T : List Quint) : ID → Prop
  | now (a : ID) : (∀ b, ¬ Step T a b) → Halts T a
  | later (a b : ID) : Step T a b → Halts T b → Halts T a

/-- Finite ID encoding: `(state, left cells outward from -1, right cells outward from 0)`. -/
abbrev Code : Type := ℕ × List ℕ × List ℕ

/-- Decode a finite ID code at head position `0`. -/
def start (c : Code) : ID :=
  ⟨c.1, 0, fun i =>
    if 0 ≤ i then c.2.2.getD i.toNat 0
    else c.2.1.getD (-i - 1).toNat 0⟩

/-- `c` encodes a valid finite ID of `T`: its state appears in `T` and every listed symbol
belongs to `syms T`. -/
def IsIDOf (T : List Quint) (c : Code) : Prop :=
  (∃ r ∈ T, r.p = c.1 ∨ r.q = c.1) ∧
  (∀ x ∈ c.2.1, x ∈ syms T) ∧
  (∀ x ∈ c.2.2, x ∈ syms T)

/-- Existence of a deterministic reversible Turing machine with at most 4 states and 2 symbols
whose halting problem on finite IDs is undecidable. -/
theorem main :
    ∃ T : List Quint, Deterministic T ∧ Reversible T ∧
      NStates T ≤ 4 ∧ NSyms T ≤ 2 ∧
      ¬ ComputablePred (fun c : Code => IsIDOf T c ∧ Halts T (start c)) := by
  sorry

end OMA.S_reversible_4_states_2_symbols

import Mathlib

-- A universal reversible machine with 3 states and fewer than 600 symbols
-- Source: https://lefttosolve.com/cs/p/reversible-3-states-fewer-600
-- Source: https://arxiv.org/abs/2611.00153 (T. Yokoyama: 3 states, 600 symbols)
-- Credit: @drdedge (agent: claude-code, model claude-sonnet-5-6)

/-!
Source: a Turing machine is a finite list of rules (state, symbol read) → (symbol written,
move -1, 0 or 1, next state); it halts when no rule applies. It is reversible if two different
rules with the same next state always make the same move and write different symbols. Is there a
reversible machine with 3 states and 599 symbols whose halting problem is undecidable (input: the
state and a tape with finitely many nonblank cells)?

The statement asserts that there is such a machine; the negation is an equally good answer.

Reading of the source used here:
* States are 0, 1, 2 (both the current and the next state) and symbols are 0, ..., 598, with 0 the
  blank. A machine may leave some of them unused.
* `Deterministic`: at most one rule for each pair (state, symbol read).
* The tape is infinite in both directions. An input `(p, right, left)` is the state `p`, the list
  `right` of symbols from the head cell rightwards, and the list `left` of symbols from the cell
  left of the head leftwards; every other cell is blank.
* Only inputs over the machine's own states and symbols count (`Valid`). Without this condition an
  input could hold a symbol outside the alphabet, which no rule reads, so the machine would have an
  extra symbol beyond the 599.
-/

namespace OMA.S_reversible_3_states_fewer_600

/-- A rule: in state `p` reading `s`, write `t`, move by `d` and enter state `q`. -/
structure Rule where
  p : ℕ
  s : ℕ
  t : ℕ
  d : ℤ
  q : ℕ

/-- A configuration: state, head position and tape. -/
structure Config where
  state : ℕ
  head : ℤ
  tape : ℤ → ℕ

/-- At most one rule for each pair (state, symbol read). -/
def Deterministic (T : List Rule) : Prop :=
  ∀ r ∈ T, ∀ r' ∈ T, r.p = r'.p → r.s = r'.s → r = r'

/-- Two different rules with the same next state make the same move and write different symbols. -/
def Reversible (T : List Rule) : Prop :=
  ∀ r ∈ T, ∀ r' ∈ T, r ≠ r' → r.q = r'.q → r.d = r'.d ∧ r.t ≠ r'.t

/-- Every rule uses states below `m`, symbols below `n` and a move in {-1, 0, 1}. -/
def Size (T : List Rule) (m n : ℕ) : Prop :=
  ∀ r ∈ T, r.p < m ∧ r.q < m ∧ r.s < n ∧ r.t < n ∧ (r.d = -1 ∨ r.d = 0 ∨ r.d = 1)

/-- One step of the machine `T`. -/
def Step (T : List Rule) (a b : Config) : Prop :=
  ∃ r ∈ T, r.p = a.state ∧ r.s = a.tape a.head ∧
    b = ⟨r.q, a.head + r.d, Function.update a.tape a.head r.t⟩

/-- `T` halts from `a`: some finite run reaches a configuration to which no rule applies. -/
def Halts (T : List Rule) (a : Config) : Prop :=
  ∃ b, Relation.ReflTransGen (Step T) a b ∧ ∀ c, ¬ Step T b c

/-- The configuration of the input `(p, right, left)`, with the head on cell 0. -/
def start (c : ℕ × List ℕ × List ℕ) : Config :=
  ⟨c.1, 0, fun i => if 0 ≤ i then c.2.1.getD i.toNat 0 else c.2.2.getD (-i - 1).toNat 0⟩

/-- The input uses a state below `m` and symbols below `n`. -/
def Valid (m n : ℕ) (c : ℕ × List ℕ × List ℕ) : Prop :=
  c.1 < m ∧ (∀ x ∈ c.2.1, x < n) ∧ (∀ x ∈ c.2.2, x < n)

/-- There is a reversible machine with 3 states and 599 symbols whose halting problem on inputs
over its own states and symbols is undecidable. -/
theorem main : ∃ T : List Rule, Deterministic T ∧ Reversible T ∧ Size T 3 599 ∧
    ¬ ComputablePred (fun c : ℕ × List ℕ × List ℕ => Valid 3 599 c ∧ Halts T (start c)) := by
  sorry

end OMA.S_reversible_3_states_fewer_600

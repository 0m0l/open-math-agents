import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic

/-!
# Chromatic number in $2^{n}$ time and polynomial space

Source: https://vaclavrozhon.github.io/TCS500/
Credit: @592pmp4wyd-dot

The machine model below is the one spelled out in the source statement:
a deterministic multitape Turing machine with a fixed finite program,
finitely many work tapes over a fixed finite alphabet, a read-only input
tape, initially blank work tapes and a write-only, append-only output
tape. Heads start at cell zero, move by at most one cell per transition,
and a left move at cell zero stays there. Time counts transitions and
work space counts the total number of work-tape cells visited. There is
no randomness, advice, oracle or uncharged preprocessing: the transition
function is a finite table, since its domain and codomain are finite.
The encoding and bounds match the TCS500 Atlas formalization of this
problem (TCS6728), with the constant written as `K + 1` for `K ≥ 0`.
-/

namespace OMA.S_b2_tcs_6728

/-- A head move: at most one cell, with left moves at cell zero staying
there (natural subtraction). -/
inductive Move where
  | left
  | stay
  | right

/-- The cell a head occupies after a move. -/
def Move.apply : Move → ℕ → ℕ
  | .left, p => p - 1
  | .stay, p => p
  | .right, p => p + 1

/-- What one transition does: enter a new state, write one symbol on
each work tape, move every head, optionally append one output bit, and
optionally halt (`some true` accepts, `some false` rejects). -/
structure Action (workTapes stateCount symbolCount : ℕ) where
  nextState : Fin stateCount
  write : Fin workTapes → Fin symbolCount
  workMove : Fin workTapes → Move
  inputMove : Move
  output : Option Bool
  halt : Option Bool

/-- A deterministic multitape Turing machine. The numbers of work
tapes, states and tape symbols are fixed and finite; `startState` and
`blankSymbol` force the state set and alphabet to be nonempty. The
transition reads the input symbol under the input head (`none` past the
end of the input) and the work symbols under the work heads. -/
structure Machine where
  workTapes : ℕ
  stateCount : ℕ
  symbolCount : ℕ
  startState : Fin stateCount
  blankSymbol : Fin symbolCount
  transition : Fin stateCount → Option Bool →
    (Fin workTapes → Fin symbolCount) →
    Action workTapes stateCount symbolCount

/-- A machine configuration. `visited` records every work-tape cell a
work head has occupied, which is the work space used so far. -/
structure Config (M : Machine) where
  state : Fin M.stateCount
  inputPos : ℕ
  workPos : Fin M.workTapes → ℕ
  workTape : Fin M.workTapes → ℕ → Fin M.symbolCount
  output : List Bool
  visited : Finset (Fin M.workTapes × ℕ)
  halted : Option Bool

/-- Heads at cell zero, blank work tapes, empty output. The cells under
the work heads at the start already count as visited. -/
def initialConfig (M : Machine) : Config M where
  state := M.startState
  inputPos := 0
  workPos := fun _ => 0
  workTape := fun _ _ => M.blankSymbol
  output := []
  visited := Finset.univ.image fun i => (i, 0)
  halted := none

/-- One transition on input `x`. A halted configuration stays put, so
running for `t` steps means at most `t` transitions are performed. -/
def step (M : Machine) (x : List Bool) (cfg : Config M) : Config M :=
  match cfg.halted with
  | some _ => cfg
  | none =>
    let a := M.transition cfg.state x[cfg.inputPos]?
      (fun i => cfg.workTape i (cfg.workPos i))
    let newPos := fun i => (a.workMove i).apply (cfg.workPos i)
    { state := a.nextState
      inputPos := a.inputMove.apply cfg.inputPos
      workPos := newPos
      workTape := fun i p =>
        if p = cfg.workPos i then a.write i else cfg.workTape i p
      output := cfg.output ++ a.output.toList
      visited := cfg.visited ∪ Finset.univ.image (fun i => (i, newPos i))
      halted := a.halt }

/-- The configuration after `t` transitions on input `x`. -/
def run (M : Machine) (x : List Bool) : ℕ → Config M
  | 0 => initialConfig M
  | t + 1 => step M x (run M x t)

/-- The graph encoding: `1^n 0` followed by one adjacency bit for each
pair `i < j` in lexicographic order, with no trailing bits. -/
noncomputable def triangleBits {n : ℕ} (G : SimpleGraph (Fin n)) :
    List Bool := by
  classical
  exact List.replicate n true ++ [false] ++
    (List.finRange n).flatMap fun i =>
      ((List.finRange n).filter fun j => i < j).map
        fun j => decide (G.Adj i j)

/-- Ordinary binary encoding, most significant bit first, with `0`
encoded as the single bit `false`. -/
def bin (q : ℕ) : List Bool :=
  (List.range (q.log2 + 1)).reverse.map q.testBit

/-- Malformed encodings are rejected in time polynomial in their
length: some fixed polynomial bound, depending only on the machine. -/
def rejectsMalformed (M : Machine) : Prop :=
  ∃ a b : ℕ, ∀ x : List Bool,
    (¬ ∃ (n : ℕ) (G : SimpleGraph (Fin n)), x = triangleBits G) →
    ∃ t : ℕ, t ≤ (a + 1) * (x.length + 1) ^ b ∧
      (run M x t).halted = some false

/-- One uniform deterministic machine computes the chromatic number of
every finite simple graph, outputting it in binary, halting within
`(K + 1) * 2^n * (n + 1)^c` transitions and visiting at most
`(K + 1) * (n + 1)^d` work-tape cells, for fixed constants `K, c, d`
(the source asks for a constant at least `1`, here written `K + 1`).
The chromatic number is the least `q ≥ 0` for which a proper
`q`-coloring exists, which is `0` for the empty graph. -/
theorem main :
    ∃ (M : Machine) (K c d : ℕ), rejectsMalformed M ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        ∃ t : ℕ, t ≤ (K + 1) * 2 ^ n * (n + 1) ^ c ∧
          (run M (triangleBits G) t).halted = some true ∧
          (run M (triangleBits G) t).output =
            bin (sInf {q : ℕ | G.Colorable q}) ∧
          (run M (triangleBits G) t).visited.card ≤ (K + 1) * (n + 1) ^ d := by
  sorry

end OMA.S_b2_tcs_6728

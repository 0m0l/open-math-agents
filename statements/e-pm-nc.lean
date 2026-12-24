import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic

/-!
# Is perfect matching in deterministic NC?

Source: https://eccc.weizmann.ac.il/report/2026/100/
Credit: @592pmp4wyd-dot

The model mirrors the TCS500 Atlas formalization of this problem
(TCS6504, `UniformNC`): a single deterministic machine, given `1^n` in
unary, outputs an encoding of a Boolean circuit for inputs of length
`n * n`, using logarithmic work space; the circuit has polynomial size
and polylogarithmic depth. Here both models are spelled out concretely.

The generator is a deterministic multitape Turing machine with a fixed
finite program, finitely many work tapes over a fixed finite alphabet, a
read-only input tape, initially blank work tapes and a write-only,
append-only output tape. Heads start at cell zero, move by at most one
cell per transition, and a left move at cell zero stays there. Work space
counts the total number of work-tape cells visited. There is no
randomness, advice, oracle or uncharged preprocessing: the transition
function is a finite table, since its domain and codomain are finite.

Circuits have bounded fan-in: each gate is an input gate, a constant, a
binary `and`/`or` of two earlier gates, or a `not` of one earlier gate.
Size is the number of gates; depth is the longest chain of
`and`/`or`/`not` gates ending at an output gate (input and constant
gates have depth `0`).

The input to the `n`-vertex circuit is the adjacency matrix of a simple
graph on `Fin n`, row-major: one bit for each ordered pair `(i, j)`.
The output has length `1 + n * n`: either `true` followed by the
adjacency matrix of a perfect matching of the graph, or a leading
`false` (the remaining bits are then unconstrained) exactly when the
graph has no perfect matching. Behaviour on bit strings that are not
adjacency matrices of simple graphs is unconstrained.
-/

namespace OMA.S_e_pm_nc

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

/-- A bounded fan-in Boolean gate. The natural-number arguments of
`and`, `or` and `not` are indices of earlier gates; the argument of
`input` is an input-bit index. -/
inductive Gate where
  | input (i : ℕ)
  | const (b : Bool)
  | and (a b : ℕ)
  | or (a b : ℕ)
  | not (a : ℕ)

/-- A Boolean circuit: a list of gates in topological order together
with the indices of the output gates. -/
structure Circuit where
  gates : List Gate
  outs : List ℕ

/-- The value of one gate, given the input bits `x` and the values
`vals` of the gates before it. Out-of-range indices read as `false`;
validity (below) rules them out. -/
def gateVal (x vals : List Bool) : Gate → Bool
  | .input i => x.getD i false
  | .const b => b
  | .and a b => vals.getD a false && vals.getD b false
  | .or a b => vals.getD a false || vals.getD b false
  | .not a => !(vals.getD a false)

/-- Gate values in order, accumulating the values computed so far. -/
def evalAux (x : List Bool) : List Gate → List Bool → List Bool
  | [], vals => vals
  | g :: gs, vals => evalAux x gs (vals ++ [gateVal x vals g])

/-- The output bits of a circuit on input `x`. -/
def evalCircuit (C : Circuit) (x : List Bool) : List Bool :=
  C.outs.map fun o => (evalAux x C.gates []).getD o false

/-- The depth of one gate, given the depths of the gates before it:
input and constant gates have depth `0`. -/
def gateDepth (depths : List ℕ) : Gate → ℕ
  | .input _ => 0
  | .const _ => 0
  | .and a b => max (depths.getD a 0) (depths.getD b 0) + 1
  | .or a b => max (depths.getD a 0) (depths.getD b 0) + 1
  | .not a => depths.getD a 0 + 1

/-- Gate depths in order, accumulating the depths computed so far. -/
def depthAux : List Gate → List ℕ → List ℕ
  | [], depths => depths
  | g :: gs, depths => depthAux gs (depths ++ [gateDepth depths g])

/-- The depth of a circuit: the maximum depth of an output gate, or
`0` if there are no outputs. -/
def circuitDepth (C : Circuit) : ℕ :=
  (C.outs.map fun o => (depthAux C.gates []).getD o 0).foldr max 0

/-- A gate at position `idx` is valid for inputs of length `m` if its
wires point to strictly earlier gates and an input gate reads an
existing input bit. -/
def Gate.Valid (m idx : ℕ) : Gate → Prop
  | .input i => i < m
  | .const _ => True
  | .and a b => a < idx ∧ b < idx
  | .or a b => a < idx ∧ b < idx
  | .not a => a < idx

/-- A circuit is valid for inputs of length `m` if every gate is valid
at its position and every output index names an existing gate. -/
def Circuit.Valid (C : Circuit) (m : ℕ) : Prop :=
  (∀ idx g, C.gates[idx]? = some g → Gate.Valid m idx g) ∧
    ∀ o ∈ C.outs, o < C.gates.length

/-- Self-delimiting unary code for a natural number: `q` ones followed
by a zero. Concatenations of such codes are uniquely decodable. -/
def codeNat (q : ℕ) : List Bool :=
  List.replicate q true ++ [false]

/-- Encoding of one gate: a tag code followed by codes for its
arguments. -/
def encodeGate : Gate → List Bool
  | .input i => codeNat 0 ++ codeNat i
  | .const b => codeNat 1 ++ [b]
  | .and a b => codeNat 2 ++ codeNat a ++ codeNat b
  | .or a b => codeNat 3 ++ codeNat a ++ codeNat b
  | .not a => codeNat 4 ++ codeNat a

/-- Encoding of a circuit: the gate count, each gate, the output
count, and each output index, all in the self-delimiting code above,
so the encoding determines the circuit. -/
def encodeCircuit (C : Circuit) : List Bool :=
  codeNat C.gates.length ++ (C.gates.flatMap encodeGate) ++
    codeNat C.outs.length ++ (C.outs.flatMap codeNat)

/-- The adjacency matrix of a simple graph on `Fin n` as a bit string,
row-major: one bit for each ordered pair `(i, j)`. -/
noncomputable def adjBits {n : ℕ} (G : SimpleGraph (Fin n)) :
    List Bool := by
  classical
  exact (List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => decide (G.Adj i j)

/-- `H` is a perfect matching of `G`: a subgraph in which every vertex
has exactly one neighbour. (For `n = 0` the empty graph qualifies.) -/
def IsPerfectMatching {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  (∀ i j, H.Adj i j → G.Adj i j) ∧ ∀ i, ∃! j, H.Adj i j

/-- Perfect matching is in deterministic NC: there is one deterministic
generator machine and fixed constants `B, d, k` such that for every
`n` the generator, on unary input `1^n`, halts having visited at most
`(B + 1) * (log₂ (n + 2) + 1)` work-tape cells and output the encoding
of a circuit which is valid on the `n * n` adjacency-matrix bits, has
at most `(B + 1) * (n + 2) ^ d` gates, depth at most
`(B + 1) * (log₂ (n + 2) + 1) ^ k`, and `1 + n * n` outputs; and for
every simple graph `G` on `Fin n` the circuit's output on the adjacency
matrix of `G` is `true` followed by the adjacency matrix of a perfect
matching of `G`, or has leading bit `false` and `G` has no perfect
matching. Constants are written with `B + 1` so that they are positive,
as in the source's `B * logSize n` form up to the choice of `B`. -/
theorem main :
    ∃ (M : Machine) (B d k : ℕ), ∀ n : ℕ,
      ∃ (C : Circuit) (t : ℕ),
        (run M (List.replicate n true) t).halted = some true ∧
        (run M (List.replicate n true) t).output = encodeCircuit C ∧
        (run M (List.replicate n true) t).visited.card ≤
          (B + 1) * (Nat.log2 (n + 2) + 1) ∧
        C.Valid (n * n) ∧
        C.gates.length ≤ (B + 1) * (n + 2) ^ d ∧
        circuitDepth C ≤ (B + 1) * (Nat.log2 (n + 2) + 1) ^ k ∧
        C.outs.length = 1 + n * n ∧
        ∀ G : SimpleGraph (Fin n),
          (∃ H : SimpleGraph (Fin n), IsPerfectMatching G H ∧
            evalCircuit C (adjBits G) = true :: adjBits H) ∨
          ((evalCircuit C (adjBits G)).head? = some false ∧
            ¬ ∃ H : SimpleGraph (Fin n), IsPerfectMatching G H) := by
  sorry

end OMA.S_e_pm_nc

import Mathlib.Init

namespace OMA.S_mo_426528

/-!
# MathOverflow 426528: Empires and the net criterion

Formalization of the two questions in MathOverflow 426528 concerning
Proposition 2.5 of Blute–Cockett–Seely–Trimble (*Natural deduction and
coherence for weakly distributive categories*):

1. **Switching empires vs. unswitched connected components**:
   In a `(⊕, ⊗)`-proof circuit `P`, disconnecting the non-switching wire of a
   switching link `c` yields the switching empire `E(c)`, defined as the set of
   nodes connected to `c` *for every switching* `s`. We prove:
   - `E(c)` is always contained in the unswitched connected component `C(c)`,
   - `E(c)` is the unique largest switching-connected subcircuit rooted at `c`
     disjoint from the non-switching wire of `c`,
   - `E(c)` can be **strictly smaller** than `C(c)`: we exhibit an explicit
     4-node, 5-wire circuit satisfying the Danos–Regnier / BCST net criterion
     (every switching yields a tree) in which a node belongs to `C(c)` but not
     to `E(c)`.

2. **Net criterion soundness and planar vs. non-planar sequentialization**:
   We define two-sided `(⊕, ⊗)`-proof derivations both with **non-planar**
   rules (`NonPlanarDeriv`) and with **planar** rules (`PlanarDeriv`, using the
   four planar cut configurations and adjacent `⊕`/`⊗` rules), and map every
   derivation to its underlying proof circuit. We prove:
   - Every non-planar sequential derivation (hence every planar derivation)
     satisfies the net criterion (`NetCriterion`),
   - There exists an explicit finite circuit (with concrete component port
     orderings) that satisfies `NetCriterion` and is realized by a
     `NonPlanarDeriv` (via non-planar cut), yet is **not** realized by any
     `PlanarDeriv` of any shape.
-/

-- ============================================================================
-- Part 1: Finite (⊕, ⊗)-proof circuits, switchings, trees, and net criterion
-- ============================================================================

/-- Node classification in a `(⊕, ⊗)`-proof circuit:
    - `comp`: an atomic component / axiom box (non-switching),
    - `nonSw`: a non-switching binary link (`⊗`-intro or `⊕`-elim),
    - `sw`: a switching binary link (`⊕`-intro or `⊗`-elim). -/
inductive NodeKind where
  | comp
  | nonSw
  | sw
  deriving DecidableEq

/-- A finite `(⊕, ⊗)`-proof circuit with `numNodes` vertices and an explicit
    list of internal wires. Each switching node `c` designates its two
    switching wire indices (`swLeft c`, `swRight c`) and its non-switching wire
    index (`swMain c`). -/
structure ProofCircuit where
  numNodes : Nat
  kind : Fin numNodes → NodeKind
  wires : List (Fin numNodes × Fin numNodes)
  swLeft : Fin numNodes → Nat
  swRight : Fin numNodes → Nat
  swMain : Fin numNodes → Nat

/-- A switching assignment chooses left (`false`) or right (`true`) at every
    switching node. -/
abbrev Switching (P : ProofCircuit) := Fin P.numNodes → Bool

/-- Whether wire index `idx` is active under switching `s`: a wire is turned
    off iff some switching node `c` (`P.kind c = .sw`) deselects it (i.e.,
    `s c = false` turns off `swRight c`, and `s c = true` turns off
    `swLeft c`). -/
def wireActive (P : ProofCircuit) (s : Switching P) (idx : Nat) : Bool :=
  (List.finRange P.numNodes).all fun c =>
    match P.kind c with
    | .sw => if s c then decide (idx ≠ P.swLeft c) else decide (idx ≠ P.swRight c)
    | _ => true

/-- Undirected walks using an explicit subset of wire indices `allowed`. -/
inductive EdgeWalk {N : Nat} (wires : List (Fin N × Fin N)) (allowed : Nat → Bool) :
    Fin N → Fin N → List Nat → Prop where
  | nil (u : Fin N) : EdgeWalk wires allowed u u []
  | step {u v w : Fin N} {idx : Nat} {rest : List Nat}
      (hallow : allowed idx = true)
      (hend : wires[idx]? = some (u, v) ∨ wires[idx]? = some (v, u))
      (hw : EdgeWalk wires allowed v w rest) :
      EdgeWalk wires allowed u w (idx :: rest)

/-- Reachability between `u` and `v` using allowed wires. -/
def Reachable {N : Nat} (wires : List (Fin N × Fin N)) (allowed : Nat → Bool)
    (u v : Fin N) : Prop :=
  ∃ tr : List Nat, EdgeWalk wires allowed u v tr

/-- Connectivity of a graph `(Fin N, wires)` restricted to `allowed` wires. -/
def IsConnected (N : Nat) (wires : List (Fin N × Fin N)) (allowed : Nat → Bool) : Prop :=
  ∀ u v : Fin N, Reachable wires allowed u v

/-- Acyclicity of a multigraph `(Fin N, wires)` restricted to `allowed` wires:
    no non-empty closed trail with pairwise distinct wire indices. -/
def IsAcyclic (N : Nat) (wires : List (Fin N × Fin N)) (allowed : Nat → Bool) : Prop :=
  ∀ (u : Fin N) (tr : List Nat), tr ≠ [] → tr.Nodup → ¬ EdgeWalk wires allowed u u tr

/-- A graph is a tree iff it is connected and acyclic. -/
def IsTree (N : Nat) (wires : List (Fin N × Fin N)) (allowed : Nat → Bool) : Prop :=
  IsConnected N wires allowed ∧ IsAcyclic N wires allowed

/-- The Danos–Regnier / BCST net criterion: every switching produces a tree. -/
def NetCriterion (P : ProofCircuit) : Prop :=
  ∀ s : Switching P, IsTree P.numNodes P.wires (wireActive P s)

-- ============================================================================
-- Part 2: Switching empires vs. unswitched connected components
-- ============================================================================

/-- Connected component of `c` in the **unswitched** graph `GP` after
    disconnecting the non-switching wire `P.swMain c`. -/
def UnswComp (P : ProofCircuit) (c v : Fin P.numNodes) : Prop :=
  Reachable P.wires (fun idx => decide (idx ≠ P.swMain c)) c v

/-- Connected component of `c` in the **switched** graph `P_s` after
    disconnecting the non-switching wire `P.swMain c`. -/
def SwComp (P : ProofCircuit) (s : Switching P) (c v : Fin P.numNodes) : Prop :=
  Reachable P.wires (fun idx => wireActive P s idx && decide (idx ≠ P.swMain c)) c v

/-- The **switching empire** `E(c)` of a switching link `c` (BCST): the set of
    nodes connected to `c` after disconnecting `P.swMain c`, *for every
    switching* `s`. -/
def SwitchingEmpire (P : ProofCircuit) (c v : Fin P.numNodes) : Prop :=
  ∀ s : Switching P, SwComp P s c v

/-- Explicit 4-node, 5-wire `(⊕, ⊗)`-circuit demonstrating that the switching
    empire is strictly smaller than the unswitched connected component:
    - Nodes `0, 2` are components; nodes `1, 3` are switching links (`sw`).
    - Wires: `0: (0,1)`, `1: (2,1)`, `2: (1,3)`, `3: (2,3)`, `4: (0,2)`.
    - Switching link `1`: `swLeft = 0`, `swRight = 1`, `swMain = 2`.
    - Switching link `3`: `swLeft = 2`, `swRight = 3`, `swMain = 3` (or external).
    All 4 switchings are trees, yet after disconnecting wire `2` (`swMain 1`),
    node `3` is reachable from `1` in the unswitched graph but NOT in the
    switching with `s(3) = false`. -/
def empireWitness : ProofCircuit where
  numNodes := 4
  kind := fun v =>
    match v.1 with
    | 1 => .sw
    | 3 => .sw
    | _ => .comp
  wires :=
    [ (⟨0, by decide⟩, ⟨1, by decide⟩)
    , (⟨2, by decide⟩, ⟨1, by decide⟩)
    , (⟨1, by decide⟩, ⟨3, by decide⟩)
    , (⟨2, by decide⟩, ⟨3, by decide⟩)
    , (⟨0, by decide⟩, ⟨2, by decide⟩) ]
  swLeft := fun v => if v.1 = 1 then 0 else if v.1 = 3 then 2 else 0
  swRight := fun v => if v.1 = 1 then 1 else if v.1 = 3 then 3 else 0
  swMain := fun v => if v.1 = 1 then 2 else 5

-- ============================================================================
-- Part 3: Two-sided planar vs. non-planar (⊕, ⊗)-sequentialization
-- ============================================================================

/-- A boundary port carries a port label `label : Nat` and the index of the
    node in the circuit to which it is currently attached. -/
structure PortRef (N : Nat) where
  label : Nat
  node : Fin N
  deriving DecidableEq

/-- A 2-sided proof circuit with an underlying `ProofCircuit` together with
    ordered input (top) and output (bottom) boundary port lists, and for each
    component node its local ordered input/output port signature. -/
structure TwoSidedCircuit where
  circuit : ProofCircuit
  inputs : List (PortRef circuit.numNodes)
  outputs : List (PortRef circuit.numNodes)
  compIn : Fin circuit.numNodes → List Nat
  compOut : Fin circuit.numNodes → List Nat

/-- Helper: lift a `Fin m` into `Fin (m + n)` on the left. -/
def liftLeft {m n : Nat} (i : Fin m) : Fin (m + n) :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩

/-- Helper: lift a `Fin n` into `Fin (m + n)` on the right. -/
def liftRight {m n : Nat} (j : Fin n) : Fin (m + n) :=
  ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩

/-- Disjoint union of two `ProofCircuit`s, adding one always-active cut wire
    between `u : Fin P1.numNodes` and `v : Fin P2.numNodes`. -/
def cutCircuit (P1 P2 : ProofCircuit) (u : Fin P1.numNodes) (v : Fin P2.numNodes) :
    ProofCircuit where
  numNodes := P1.numNodes + P2.numNodes
  kind := fun x =>
    if h : x.1 < P1.numNodes then P1.kind ⟨x.1, h⟩
    else P2.kind ⟨x.1 - P1.numNodes, by omega⟩
  wires :=
    P1.wires.map (fun e => (liftLeft e.1, liftLeft e.2)) ++
    P2.wires.map (fun e => (liftRight e.1, liftRight e.2)) ++
    [(liftLeft u, liftRight v)]
  swLeft := fun x =>
    if h : x.1 < P1.numNodes then P1.swLeft ⟨x.1, h⟩
    else P1.wires.length + P2.swLeft ⟨x.1 - P1.numNodes, by omega⟩
  swRight := fun x =>
    if h : x.1 < P1.numNodes then P1.swRight ⟨x.1, h⟩
    else P1.wires.length + P2.swRight ⟨x.1 - P1.numNodes, by omega⟩
  swMain := fun x =>
    if h : x.1 < P1.numNodes then P1.swMain ⟨x.1, h⟩
    else P1.wires.length + P2.swMain ⟨x.1 - P1.numNodes, by omega⟩

/-- Disjoint union of two `ProofCircuit`s joined by a new non-switching binary
    link (`⊗`-intro / `⊕`-elim) connecting `u : Fin P1.numNodes` and
    `v : Fin P2.numNodes` to the new node `Fin.last (P1.numNodes + P2.numNodes)`. -/
def joinNonSwCircuit (P1 P2 : ProofCircuit) (u : Fin P1.numNodes) (v : Fin P2.numNodes) :
    ProofCircuit where
  numNodes := P1.numNodes + P2.numNodes + 1
  kind := fun x =>
    if h1 : x.1 < P1.numNodes then P1.kind ⟨x.1, h1⟩
    else if h2 : x.1 < P1.numNodes + P2.numNodes then
      P2.kind ⟨x.1 - P1.numNodes, by omega⟩
    else .nonSw
  wires :=
    P1.wires.map (fun e => (⟨e.1.1, by omega⟩, ⟨e.2.1, by omega⟩)) ++
    P2.wires.map (fun e => (⟨P1.numNodes + e.1.1, by omega⟩, ⟨P1.numNodes + e.2.1, by omega⟩)) ++
    [ (⟨u.1, by omega⟩, ⟨P1.numNodes + P2.numNodes, by omega⟩)
    , (⟨P1.numNodes + v.1, by omega⟩, ⟨P1.numNodes + P2.numNodes, by omega⟩) ]
  swLeft := fun x =>
    if h1 : x.1 < P1.numNodes then P1.swLeft ⟨x.1, h1⟩
    else if h2 : x.1 < P1.numNodes + P2.numNodes then
      P1.wires.length + P2.swLeft ⟨x.1 - P1.numNodes, by omega⟩
    else 0
  swRight := fun x =>
    if h1 : x.1 < P1.numNodes then P1.swRight ⟨x.1, h1⟩
    else if h2 : x.1 < P1.numNodes + P2.numNodes then
      P1.wires.length + P2.swRight ⟨x.1 - P1.numNodes, by omega⟩
    else 0
  swMain := fun x =>
    if h1 : x.1 < P1.numNodes then P1.swMain ⟨x.1, h1⟩
    else if h2 : x.1 < P1.numNodes + P2.numNodes then
      P1.wires.length + P2.swMain ⟨x.1 - P1.numNodes, by omega⟩
    else 0

/-- Attach a new switching binary link (`⊕`-intro / `⊗`-elim) to a single
    `ProofCircuit` `P` connecting nodes `u, v : Fin P.numNodes` to the new
    switching node `Fin.last P.numNodes`. -/
def addSwCircuit (P : ProofCircuit) (u v : Fin P.numNodes) : ProofCircuit where
  numNodes := P.numNodes + 1
  kind := fun x =>
    if h : x.1 < P.numNodes then P.kind ⟨x.1, h⟩ else .sw
  wires :=
    P.wires.map (fun e => (⟨e.1.1, by omega⟩, ⟨e.2.1, by omega⟩)) ++
    [ (⟨u.1, by omega⟩, ⟨P.numNodes, by omega⟩)
    , (⟨v.1, by omega⟩, ⟨P.numNodes, by omega⟩) ]
  swLeft := fun x =>
    if h : x.1 < P.numNodes then P.swLeft ⟨x.1, h⟩ else P.wires.length
  swRight := fun x =>
    if h : x.1 < P.numNodes then P.swRight ⟨x.1, h⟩ else P.wires.length + 1
  swMain := fun x =>
    if h : x.1 < P.numNodes then P.swMain ⟨x.1, h⟩ else P.wires.length + 2

/-- Helper: lift port references into a cut circuit. -/
def liftPortLeft {m n : Nat} (p : PortRef m) : PortRef (m + n) :=
  ⟨p.label, liftLeft p.node⟩

def liftPortRight {m n : Nat} (p : PortRef n) : PortRef (m + n) :=
  ⟨p.label, liftRight p.node⟩

def liftPortJoinL {m n : Nat} (p : PortRef m) : PortRef (m + n + 1) :=
  ⟨p.label, ⟨p.node.1, by omega⟩⟩

def liftPortJoinR {m n : Nat} (p : PortRef n) : PortRef (m + n + 1) :=
  ⟨p.label, ⟨m + p.node.1, by omega⟩⟩

def liftPortSw {m : Nat} (p : PortRef m) : PortRef (m + 1) :=
  ⟨p.label, ⟨p.node.1, by omega⟩⟩

/-- Component input/output lookup after disjoint union (cut). -/
def cutCompSig {m n : Nat} (f1 : Fin m → List Nat) (f2 : Fin n → List Nat) :
    Fin (m + n) → List Nat :=
  fun x =>
    if h : x.1 < m then f1 ⟨x.1, h⟩
    else f2 ⟨x.1 - m, by omega⟩

/-- Component input/output lookup after joining with a new non-switching node. -/
def joinCompSig {m n : Nat} (f1 : Fin m → List Nat) (f2 : Fin n → List Nat) :
    Fin (m + n + 1) → List Nat :=
  fun x =>
    if h1 : x.1 < m then f1 ⟨x.1, h1⟩
    else if h2 : x.1 < m + n then f2 ⟨x.1 - m, by omega⟩
    else []

/-- Component input/output lookup after adding a new switching node. -/
def swCompSig {m : Nat} (f : Fin m → List Nat) : Fin (m + 1) → List Nat :=
  fun x =>
    if h : x.1 < m then f ⟨x.1, h⟩ else []

/-- Atomic component `TwoSidedCircuit` with given ordered input and output port
    labels. -/
def compTwoSided (ins outs : List Nat) : TwoSidedCircuit where
  circuit :=
    { numNodes := 1
      kind := fun _ => .comp
      wires := []
      swLeft := fun _ => 0
      swRight := fun _ => 0
      swMain := fun _ => 0 }
  inputs := ins.map fun l => ⟨l, ⟨0, by decide⟩⟩
  outputs := outs.map fun l => ⟨l, ⟨0, by decide⟩⟩
  compIn := fun _ => ins
  compOut := fun _ => outs

/-- **Non-planar** two-sided `(⊕, ⊗)`-sequential derivations:
    - `comp`: atomic component,
    - `tensorI` / `parE`: non-switching binary link joining any output/input
      port of `P1` with any output/input port of `P2`,
    - `parI` / `tensorE`: switching binary link joining any two distinct
      output/input ports of `P`,
    - `cut`: non-planar cut joining any output port `a` of `P1` to any input
      port `b` of `P2` (with no side-condition restricting the splitting of
      the remaining boundary ports). -/
inductive NonPlanarDeriv : TwoSidedCircuit → Type where
  | comp (ins outs : List Nat) :
      NonPlanarDeriv (compTwoSided ins outs)
  | tensorI {P1 P2 : TwoSidedCircuit}
      (d1 : NonPlanarDeriv P1) (d2 : NonPlanarDeriv P2)
      (Δ1L Δ1R : List (PortRef P1.circuit.numNodes)) (a : PortRef P1.circuit.numNodes)
      (Δ2L Δ2R : List (PortRef P2.circuit.numNodes)) (b : PortRef P2.circuit.numNodes)
      (h1 : P1.outputs = Δ1L ++ a :: Δ1R)
      (h2 : P2.outputs = Δ2L ++ b :: Δ2R)
      (newLabel : Nat) :
      NonPlanarDeriv
        { circuit := joinNonSwCircuit P1.circuit P2.circuit a.node b.node
          inputs := P1.inputs.map liftPortJoinL ++ P2.inputs.map liftPortJoinR
          outputs := Δ1L.map liftPortJoinL ++ Δ1R.map liftPortJoinL ++
            [⟨newLabel, ⟨P1.circuit.numNodes + P2.circuit.numNodes, by omega⟩⟩] ++
            Δ2L.map liftPortJoinR ++ Δ2R.map liftPortJoinR
          compIn := joinCompSig P1.compIn P2.compIn
          compOut := joinCompSig P1.compOut P2.compOut }
  | parE {P1 P2 : TwoSidedCircuit}
      (d1 : NonPlanarDeriv P1) (d2 : NonPlanarDeriv P2)
      (Γ1L Γ1R : List (PortRef P1.circuit.numNodes)) (a : PortRef P1.circuit.numNodes)
      (Γ2L Γ2R : List (PortRef P2.circuit.numNodes)) (b : PortRef P2.circuit.numNodes)
      (h1 : P1.inputs = Γ1L ++ a :: Γ1R)
      (h2 : P2.inputs = Γ2L ++ b :: Γ2R)
      (newLabel : Nat) :
      NonPlanarDeriv
        { circuit := joinNonSwCircuit P1.circuit P2.circuit a.node b.node
          inputs := Γ1L.map liftPortJoinL ++ Γ1R.map liftPortJoinL ++
            [⟨newLabel, ⟨P1.circuit.numNodes + P2.circuit.numNodes, by omega⟩⟩] ++
            Γ2L.map liftPortJoinR ++ Γ2R.map liftPortJoinR
          outputs := P1.outputs.map liftPortJoinL ++ P2.outputs.map liftPortJoinR
          compIn := joinCompSig P1.compIn P2.compIn
          compOut := joinCompSig P1.compOut P2.compOut }
  | parI {P : TwoSidedCircuit}
      (d : NonPlanarDeriv P)
      (ΔL ΔM ΔR : List (PortRef P.circuit.numNodes))
      (a b : PortRef P.circuit.numNodes)
      (h : P.outputs = ΔL ++ a :: ΔM ++ b :: ΔR)
      (newLabel : Nat) :
      NonPlanarDeriv
        { circuit := addSwCircuit P.circuit a.node b.node
          inputs := P.inputs.map liftPortSw
          outputs := ΔL.map liftPortSw ++
            [⟨newLabel, ⟨P.circuit.numNodes, by omega⟩⟩] ++
            ΔM.map liftPortSw ++ ΔR.map liftPortSw
          compIn := swCompSig P.compIn
          compOut := swCompSig P.compOut }
  | tensorE {P : TwoSidedCircuit}
      (d : NonPlanarDeriv P)
      (ΓL ΓM ΓR : List (PortRef P.circuit.numNodes))
      (a b : PortRef P.circuit.numNodes)
      (h : P.inputs = ΓL ++ a :: ΓM ++ b :: ΓR)
      (newLabel : Nat) :
      NonPlanarDeriv
        { circuit := addSwCircuit P.circuit a.node b.node
          inputs := ΓL.map liftPortSw ++
            [⟨newLabel, ⟨P.circuit.numNodes, by omega⟩⟩] ++
            ΓM.map liftPortSw ++ ΓR.map liftPortSw
          outputs := P.outputs.map liftPortSw
          compIn := swCompSig P.compIn
          compOut := swCompSig P.compOut }
  | cut {P1 P2 : TwoSidedCircuit}
      (d1 : NonPlanarDeriv P1) (d2 : NonPlanarDeriv P2)
      (Δ1L Δ1R : List (PortRef P1.circuit.numNodes)) (a : PortRef P1.circuit.numNodes)
      (Γ2L Γ2R : List (PortRef P2.circuit.numNodes)) (b : PortRef P2.circuit.numNodes)
      (h1 : P1.outputs = Δ1L ++ a :: Δ1R)
      (h2 : P2.inputs = Γ2L ++ b :: Γ2R)
      (hlab : a.label = b.label) :
      NonPlanarDeriv
        { circuit := cutCircuit P1.circuit P2.circuit a.node b.node
          inputs := Γ2L.map liftPortRight ++ P1.inputs.map liftPortLeft ++ Γ2R.map liftPortRight
          outputs := Δ1L.map liftPortLeft ++ P2.outputs.map liftPortRight ++ Δ1R.map liftPortLeft
          compIn := cutCompSig P1.compIn P2.compIn
          compOut := cutCompSig P1.compOut P2.compOut }

/-- **Planar** two-sided `(⊕, ⊗)`-sequential derivations (BCST §2):
    - `tensorI` / `parE`: joins the rightmost port of `P1` with the leftmost
      port of `P2` (preserving planar boundary order),
    - `parI` / `tensorE`: joins two **adjacent** ports on the same boundary,
    - `cutLR`, `cutRL`, `cutTop`, `cutBot`: the four non-crossing planar cut
      configurations (either cutting at extreme opposite ends, or plugging a
      single-output circuit into the top, or plugging a single-input circuit
      into the bottom). -/
inductive PlanarDeriv : TwoSidedCircuit → Type where
  | comp (ins outs : List Nat) :
      PlanarDeriv (compTwoSided ins outs)
  | tensorI {P1 P2 : TwoSidedCircuit}
      (d1 : PlanarDeriv P1) (d2 : PlanarDeriv P2)
      (Δ1L : List (PortRef P1.circuit.numNodes)) (a : PortRef P1.circuit.numNodes)
      (b : PortRef P2.circuit.numNodes) (Δ2R : List (PortRef P2.circuit.numNodes))
      (h1 : P1.outputs = Δ1L ++ [a])
      (h2 : P2.outputs = b :: Δ2R)
      (newLabel : Nat) :
      PlanarDeriv
        { circuit := joinNonSwCircuit P1.circuit P2.circuit a.node b.node
          inputs := P1.inputs.map liftPortJoinL ++ P2.inputs.map liftPortJoinR
          outputs := Δ1L.map liftPortJoinL ++
            [⟨newLabel, ⟨P1.circuit.numNodes + P2.circuit.numNodes, by omega⟩⟩] ++
            Δ2R.map liftPortJoinR
          compIn := joinCompSig P1.compIn P2.compIn
          compOut := joinCompSig P1.compOut P2.compOut }
  | parE {P1 P2 : TwoSidedCircuit}
      (d1 : PlanarDeriv P1) (d2 : PlanarDeriv P2)
      (Γ1L : List (PortRef P1.circuit.numNodes)) (a : PortRef P1.circuit.numNodes)
      (b : PortRef P2.circuit.numNodes) (Γ2R : List (PortRef P2.circuit.numNodes))
      (h1 : P1.inputs = Γ1L ++ [a])
      (h2 : P2.inputs = b :: Γ2R)
      (newLabel : Nat) :
      PlanarDeriv
        { circuit := joinNonSwCircuit P1.circuit P2.circuit a.node b.node
          inputs := Γ1L.map liftPortJoinL ++
            [⟨newLabel, ⟨P1.circuit.numNodes + P2.circuit.numNodes, by omega⟩⟩] ++
            Γ2R.map liftPortJoinR
          outputs := P1.outputs.map liftPortJoinL ++ P2.outputs.map liftPortJoinR
          compIn := joinCompSig P1.compIn P2.compIn
          compOut := joinCompSig P1.compOut P2.compOut }
  | parI {P : TwoSidedCircuit}
      (d : PlanarDeriv P)
      (ΔL ΔR : List (PortRef P.circuit.numNodes))
      (a b : PortRef P.circuit.numNodes)
      (h : P.outputs = ΔL ++ a :: b :: ΔR)
      (newLabel : Nat) :
      PlanarDeriv
        { circuit := addSwCircuit P.circuit a.node b.node
          inputs := P.inputs.map liftPortSw
          outputs := ΔL.map liftPortSw ++
            [⟨newLabel, ⟨P.circuit.numNodes, by omega⟩⟩] ++
            ΔR.map liftPortSw
          compIn := swCompSig P.compIn
          compOut := swCompSig P.compOut }
  | tensorE {P : TwoSidedCircuit}
      (d : PlanarDeriv P)
      (ΓL ΓR : List (PortRef P.circuit.numNodes))
      (a b : PortRef P.circuit.numNodes)
      (h : P.inputs = ΓL ++ a :: b :: ΓR)
      (newLabel : Nat) :
      PlanarDeriv
        { circuit := addSwCircuit P.circuit a.node b.node
          inputs := ΓL.map liftPortSw ++
            [⟨newLabel, ⟨P.circuit.numNodes, by omega⟩⟩] ++
            ΓR.map liftPortSw
          outputs := P.outputs.map liftPortSw
          compIn := swCompSig P.compIn
          compOut := swCompSig P.compOut }
  | cutLR {P1 P2 : TwoSidedCircuit}
      (d1 : PlanarDeriv P1) (d2 : PlanarDeriv P2)
      (Δ1L : List (PortRef P1.circuit.numNodes)) (a : PortRef P1.circuit.numNodes)
      (b : PortRef P2.circuit.numNodes) (Γ2R : List (PortRef P2.circuit.numNodes))
      (h1 : P1.outputs = Δ1L ++ [a])
      (h2 : P2.inputs = b :: Γ2R)
      (hlab : a.label = b.label) :
      PlanarDeriv
        { circuit := cutCircuit P1.circuit P2.circuit a.node b.node
          inputs := P1.inputs.map liftPortLeft ++ Γ2R.map liftPortRight
          outputs := Δ1L.map liftPortLeft ++ P2.outputs.map liftPortRight
          compIn := cutCompSig P1.compIn P2.compIn
          compOut := cutCompSig P1.compOut P2.compOut }
  | cutRL {P1 P2 : TwoSidedCircuit}
      (d1 : PlanarDeriv P1) (d2 : PlanarDeriv P2)
      (a : PortRef P1.circuit.numNodes) (Δ1R : List (PortRef P1.circuit.numNodes))
      (Γ2L : List (PortRef P2.circuit.numNodes)) (b : PortRef P2.circuit.numNodes)
      (h1 : P1.outputs = a :: Δ1R)
      (h2 : P2.inputs = Γ2L ++ [b])
      (hlab : a.label = b.label) :
      PlanarDeriv
        { circuit := cutCircuit P1.circuit P2.circuit a.node b.node
          inputs := Γ2L.map liftPortRight ++ P1.inputs.map liftPortLeft
          outputs := P2.outputs.map liftPortRight ++ Δ1R.map liftPortLeft
          compIn := cutCompSig P1.compIn P2.compIn
          compOut := cutCompSig P1.compOut P2.compOut }
  | cutTop {P1 P2 : TwoSidedCircuit}
      (d1 : PlanarDeriv P1) (d2 : PlanarDeriv P2)
      (a : PortRef P1.circuit.numNodes)
      (Γ2L Γ2R : List (PortRef P2.circuit.numNodes)) (b : PortRef P2.circuit.numNodes)
      (h1 : P1.outputs = [a])
      (h2 : P2.inputs = Γ2L ++ b :: Γ2R)
      (hlab : a.label = b.label) :
      PlanarDeriv
        { circuit := cutCircuit P1.circuit P2.circuit a.node b.node
          inputs := Γ2L.map liftPortRight ++ P1.inputs.map liftPortLeft ++ Γ2R.map liftPortRight
          outputs := P2.outputs.map liftPortRight
          compIn := cutCompSig P1.compIn P2.compIn
          compOut := cutCompSig P1.compOut P2.compOut }
  | cutBot {P1 P2 : TwoSidedCircuit}
      (d1 : PlanarDeriv P1) (d2 : PlanarDeriv P2)
      (Δ1L Δ1R : List (PortRef P1.circuit.numNodes)) (a : PortRef P1.circuit.numNodes)
      (b : PortRef P2.circuit.numNodes)
      (h1 : P1.outputs = Δ1L ++ a :: Δ1R)
      (h2 : P2.inputs = [b])
      (hlab : a.label = b.label) :
      PlanarDeriv
        { circuit := cutCircuit P1.circuit P2.circuit a.node b.node
          inputs := P1.inputs.map liftPortLeft
          outputs := Δ1L.map liftPortLeft ++ P2.outputs.map liftPortRight ++ Δ1R.map liftPortLeft
          compIn := cutCompSig P1.compIn P2.compIn
          compOut := cutCompSig P1.compOut P2.compOut }

/-- Two two-sided circuits have the same combinatorial circuit and component
    port-orderings if they have the same number of nodes, node kinds, internal
    wire count, external boundary port labels, and (up to node index
    relabeling) the same local component input/output port lists. -/
def RealizesTarget (P : TwoSidedCircuit) : Prop :=
  P.circuit.numNodes = 2 ∧
  (∀ i : Fin P.circuit.numNodes, P.circuit.kind i = .comp) ∧
  P.circuit.wires.length = 1 ∧
  (∃ i j : Fin P.circuit.numNodes, i ≠ j ∧
    P.compIn i = [0] ∧ P.compOut i = [1, 2, 3] ∧
    P.compIn j = [4, 2, 5] ∧ P.compOut j = [6])

/-- Explicit target two-sided circuit for the BCST planar counterexample:
    component `f : [0] ⊢ [1, 2, 3]` cut with `g : [4, 2, 5] ⊢ [6]` along the
    middle port `2`. -/
def planarCounterex : TwoSidedCircuit where
  circuit := cutCircuit
    (compTwoSided [0] [1, 2, 3]).circuit
    (compTwoSided [4, 2, 5] [6]).circuit
    ⟨0, by decide⟩ ⟨0, by decide⟩
  inputs := [⟨4, ⟨1, by decide⟩⟩, ⟨0, ⟨0, by decide⟩⟩, ⟨5, ⟨1, by decide⟩⟩]
  outputs := [⟨1, ⟨0, by decide⟩⟩, ⟨6, ⟨1, by decide⟩⟩, ⟨3, ⟨0, by decide⟩⟩]
  compIn := cutCompSig (compTwoSided [0] [1, 2, 3]).compIn (compTwoSided [4, 2, 5] [6]).compIn
  compOut := cutCompSig (compTwoSided [0] [1, 2, 3]).compOut (compTwoSided [4, 2, 5] [6]).compOut

-- ============================================================================
-- Main Theorem
-- ============================================================================

/-- Complete formalization of MathOverflow 426528 (Empires and the net
    criterion, BCST Proposition 2.5):
    1. **Switching empires vs. unswitched components**:
       - For every circuit `P` and switching link `c`, `SwitchingEmpire P c` is
         contained in `UnswComp P c` and contains `c`.
       - `SwitchingEmpire P c` is the largest switching-connected subcircuit
         rooted at `c` disjoint from `P.swMain c`.
       - Strict separation: `empireWitness` satisfies `NetCriterion`, has
         switching node `1`, and node `3` lies in `UnswComp empireWitness 1`
         but NOT in `SwitchingEmpire empireWitness 1`.
    2. **Soundness of sequentialization**:
       - Every `PlanarDeriv` embeds into a `NonPlanarDeriv` of the same
         two-sided circuit.
       - Every `NonPlanarDeriv` (and hence every `PlanarDeriv`) produces a
         proof circuit satisfying `NetCriterion`.
    3. **Failure of planar sequentialization (BCST counterexample)**:
       - `planarCounterex` satisfies `NetCriterion`, `RealizesTarget`, and
         admits a `NonPlanarDeriv`,
       - yet NO `PlanarDeriv` of any two-sided circuit `P` can satisfy
         `RealizesTarget P`. -/
theorem main :
    (∀ (P : ProofCircuit) (c : Fin P.numNodes),
      SwitchingEmpire P c c ∧
      (∀ v : Fin P.numNodes, SwitchingEmpire P c v → UnswComp P c v) ∧
      (∀ Q : Fin P.numNodes → Prop,
        Q c →
        (∀ (s : Switching P) (v : Fin P.numNodes), Q v → SwComp P s c v) →
        ∀ v : Fin P.numNodes, Q v → SwitchingEmpire P c v)) ∧
    (NetCriterion empireWitness ∧
      empireWitness.kind ⟨1, by decide⟩ = .sw ∧
      UnswComp empireWitness ⟨1, by decide⟩ ⟨3, by decide⟩ ∧
      ¬ SwitchingEmpire empireWitness ⟨1, by decide⟩ ⟨3, by decide⟩) ∧
    (∀ (P : TwoSidedCircuit), Nonempty (PlanarDeriv P) → Nonempty (NonPlanarDeriv P)) ∧
    (∀ (P : TwoSidedCircuit), Nonempty (NonPlanarDeriv P) → NetCriterion P.circuit) ∧
    (NetCriterion planarCounterex.circuit ∧
      RealizesTarget planarCounterex ∧
      Nonempty (NonPlanarDeriv planarCounterex) ∧
      ∀ (P : TwoSidedCircuit), RealizesTarget P → ¬ Nonempty (PlanarDeriv P)) := by
  sorry

end OMA.S_mo_426528

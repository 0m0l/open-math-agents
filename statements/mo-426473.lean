import Mathlib.Data.Finset.Card

/-!
# Correctness Criteria for Planar and Non-Planar `(⊕, ⊗)`-Proof Circuits (MO-426473)

Following Blute, Cockett, Seely, and Trimble (*Natural deduction and coherence for weakly
distributive categories*, JPAA 1996, Proposition 2.5 and Section 2.2), we formalize two-sided
`(⊕, ⊗)`-proof circuits with sequent boxes and switching links, the Danos–Regnier switching-tree
net criterion, planar and non-planar sequentialization, the BCST planar counterexample, and the
graph-theoretic planar non-trapping correctness criterion.
-/

namespace OMA.S_mo_426473

/-- Reflexive-transitive reachability inside a finite vertex set `V`. -/
inductive Reachable (V : Finset ℕ) (adj : ℕ → ℕ → Prop) : ℕ → ℕ → Prop where
  | refl {u : ℕ} (hu : u ∈ V) : Reachable V adj u u
  | step {u v w : ℕ} (hu : u ∈ V) (hv : v ∈ V) (huv : adj u v)
      (hvw : Reachable V adj v w) : Reachable V adj u w

/-- Undirected adjacency relation obtained by deleting the edge `{a, b}`. -/
def removeEdge (adj : ℕ → ℕ → Prop) (a b : ℕ) (u v : ℕ) : Prop :=
  adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))

/-- A finite undirected graph `(V, adj)` is a tree iff `V` is nonempty, connected,
    and every edge is a bridge (equivalently, connected and acyclic). -/
def IsTree (V : Finset ℕ) (adj : ℕ → ℕ → Prop) : Prop :=
  V.Nonempty ∧
  (∀ u ∈ V, ∀ v ∈ V, Reachable V adj u v) ∧
  (∀ u ∈ V, ∀ v ∈ V, adj u v → ¬ Reachable V (removeEdge adj u v) u v)

/-- Boundary ports on a sequent box in a two-sided `(⊕, ⊗)`-proof circuit. -/
inductive Port where
  | ext (id : ℕ)
  | boxW (v : ℕ)
  | swP (s : ℕ)
  | swL (s : ℕ)
  | swR (s : ℕ)
  deriving DecidableEq

/-- Cyclic rotation equivalence on boundary port lists. -/
def CyclicRot (L₁ L₂ : List Port) : Prop :=
  ∃ a b : List Port, L₁ = a ++ b ∧ L₂ = b ++ a

/-- Ordered cyclic adjacency of two ports `p, q` in a box boundary list `L`. -/
def CyclicAdj (L : List Port) (p q : Port) : Prop :=
  ∃ L', CyclicRot L L' ∧ ∃ rest, L' = p :: q :: rest

/-- Rename box port `b₂` to `b₁` inside a port value. -/
def renameBoxPort (b₁ b₂ : ℕ) : Port → Port
  | Port.boxW v => if v = b₂ then Port.boxW b₁ else Port.boxW v
  | p => p

/-- A two-sided `(⊕, ⊗)`-proof circuit with sequent boxes (`isSwitch v = false`)
    and switching links (`isSwitch s = true`, corresponding to `⊗`-E and `⊕`-I). -/
structure ProofCircuit where
  nodes : Finset ℕ
  isSwitch : ℕ → Bool
  prin : ℕ → ℕ
  auxL : ℕ → ℕ
  auxR : ℕ → ℕ
  boxEdge : ℕ → ℕ → Prop
  boundary : ℕ → List Port
  boxEdge_symm : ∀ u v, boxEdge u v → boxEdge v u
  boxEdge_irrefl : ∀ u, ¬ boxEdge u u
  boxEdge_mem : ∀ u v, boxEdge u v →
    u ∈ nodes ∧ v ∈ nodes ∧ isSwitch u = false ∧ isSwitch v = false
  sw_endpoints : ∀ s ∈ nodes, isSwitch s = true →
    prin s ∈ nodes ∧ auxL s ∈ nodes ∧ auxR s ∈ nodes ∧
    prin s ≠ s ∧ auxL s ≠ s ∧ auxR s ≠ s ∧
    prin s ≠ auxL s ∧ prin s ≠ auxR s
  boundary_nodup : ∀ b ∈ nodes, isSwitch b = false → (boundary b).Nodup
  boundary_boxW : ∀ b ∈ nodes, isSwitch b = false → ∀ v, Port.boxW v ∈ boundary b ↔ boxEdge b v
  boundary_swP : ∀ s ∈ nodes, isSwitch s = true → ∀ b ∈ nodes, isSwitch b = false →
    (Port.swP s ∈ boundary b ↔ prin s = b)
  boundary_swL : ∀ s ∈ nodes, isSwitch s = true → ∀ b ∈ nodes, isSwitch b = false →
    (Port.swL s ∈ boundary b ↔ auxL s = b)
  boundary_swR : ∀ s ∈ nodes, isSwitch s = true → ∀ b ∈ nodes, isSwitch b = false →
    (Port.swR s ∈ boundary b ↔ auxR s = b)
  boundary_disjoint : ∀ b₁ ∈ nodes, isSwitch b₁ = false →
    ∀ b₂ ∈ nodes, isSwitch b₂ = false → b₁ ≠ b₂ →
    ∀ p, p ∈ boundary b₁ → p ∈ boundary b₂ → ∃ v, p = Port.boxW v

/-- Undirected adjacency of the Danos–Regnier switching graph for a switching `σ : ℕ → Bool`. -/
def switchingAdj (C : ProofCircuit) (σ : ℕ → Bool) (u v : ℕ) : Prop :=
  C.boxEdge u v ∨
  (u ∈ C.nodes ∧ C.isSwitch u = true ∧
    (v = C.prin u ∨ (σ u = false ∧ v = C.auxL u) ∨ (σ u = true ∧ v = C.auxR u))) ∨
  (v ∈ C.nodes ∧ C.isSwitch v = true ∧
    (u = C.prin v ∨ (σ v = false ∧ u = C.auxL v) ∨ (σ v = true ∧ u = C.auxR v)))

/-- Danos–Regnier net criterion: every switching graph is a tree. -/
def IsDRNet (C : ProofCircuit) : Prop :=
  ∀ σ : ℕ → Bool, IsTree C.nodes (switchingAdj C σ)

/-- BCST non-triviality condition on sequent boxes: no box is a dead-end 0-port box
    whose boundary consists solely of a single box-to-box wire. -/
def NoDeadEndBox (C : ProofCircuit) : Prop :=
  ∀ b ∈ C.nodes, C.isSwitch b = false →
    2 ≤ (C.boundary b).length ∨ ∃ p ∈ C.boundary b, ∀ v, p ≠ Port.boxW v

/-- Single-step box-cut reduction merging box `b₂` into box `b₁` along `C.boxEdge b₁ b₂`.
    When `planar = true`, the merged boundary of `b₁` must be a cyclic planar splice. -/
def IsCutStep (planar : Bool) (C C' : ProofCircuit) (b₁ b₂ : ℕ) : Prop :=
  C.boxEdge b₁ b₂ ∧
  (∀ w, ¬ (C.boxEdge b₁ w ∧ C.boxEdge b₂ w)) ∧
  C'.nodes = C.nodes.erase b₂ ∧
  (∀ v ∈ C'.nodes, C'.isSwitch v = C.isSwitch v) ∧
  (∀ s ∈ C'.nodes, C'.isSwitch s = true →
    C'.prin s = (if C.prin s = b₂ then b₁ else C.prin s) ∧
    C'.auxL s = (if C.auxL s = b₂ then b₁ else C.auxL s) ∧
    C'.auxR s = (if C.auxR s = b₂ then b₁ else C.auxR s)) ∧
  (∀ u v, C'.boxEdge u v ↔
    u ∈ C'.nodes ∧ v ∈ C'.nodes ∧ u ≠ v ∧
    (C.boxEdge u v ∨ (u = b₁ ∧ C.boxEdge b₂ v) ∨ (v = b₁ ∧ C.boxEdge u b₂))) ∧
  (planar = true →
    (∃ rest₁ rest₂,
      CyclicRot (C.boundary b₁) (Port.boxW b₂ :: rest₁) ∧
      CyclicRot (C.boundary b₂) (Port.boxW b₁ :: rest₂) ∧
      CyclicRot (C'.boundary b₁) (rest₁ ++ rest₂)) ∧
    (∀ c ∈ C'.nodes, C'.isSwitch c = false → c ≠ b₁ →
      C'.boundary c = (C.boundary c).map (renameBoxPort b₁ b₂)))

/-- Single-step switching-link absorption absorbing a switching link `s` whose two auxiliary
    wires attach to the same box `b` (`auxL s = b ∧ auxR s = b`) into `b`.
    When `planar = true`, `Port.swL s` and `Port.swR s` must be cyclically adjacent on `b`. -/
def IsSwAbsorbStep (planar : Bool) (C C' : ProofCircuit) (s b : ℕ) : Prop :=
  s ∈ C.nodes ∧ C.isSwitch s = true ∧
  b ∈ C.nodes ∧ C.isSwitch b = false ∧
  C.auxL s = b ∧ C.auxR s = b ∧ C.prin s ≠ b ∧ C.isSwitch (C.prin s) = false ∧
  (∀ σ : ℕ → Bool, ¬ switchingAdj C σ b (C.prin s)) ∧
  C'.nodes = C.nodes.erase s ∧
  (∀ v ∈ C'.nodes, C'.isSwitch v = C.isSwitch v) ∧
  (∀ u ∈ C'.nodes, C'.isSwitch u = true →
    C'.prin u = (if C.prin u = s then b else C.prin u) ∧
    C'.auxL u = (if C.auxL u = s then b else C.auxL u) ∧
    C'.auxR u = (if C.auxR u = s then b else C.auxR u)) ∧
  (∀ u v, C'.boxEdge u v ↔
    u ∈ C'.nodes ∧ v ∈ C'.nodes ∧
    (C.boxEdge u v ∨ (u = b ∧ v = C.prin s) ∨ (u = C.prin s ∧ v = b))) ∧
  (planar = true →
    CyclicAdj (C.boundary b) (Port.swL s) (Port.swR s))

/-- A single BCST sequentialization step (planar when `planar = true`, non-planar otherwise). -/
def SeqStep (planar : Bool) (C C' : ProofCircuit) : Prop :=
  (∃ b₁ b₂, IsCutStep planar C C' b₁ b₂) ∨
  (∃ s b, IsSwAbsorbStep planar C C' s b)

/-- A circuit is sequentializable (planarly or non-planarly) iff it reduces in finitely many
    steps to a single sequent box. -/
inductive IsSequential (planar : Bool) : ProofCircuit → Prop where
  | single {C : ProofCircuit} (hcard : C.nodes.card = 1)
      (hboxes : ∀ v ∈ C.nodes, C.isSwitch v = false) :
      IsSequential planar C
  | step {C C' : ProofCircuit} (hstep : SeqStep planar C C')
      (hnext : IsSequential planar C') :
      IsSequential planar C

/-- Purely graph-theoretic planar non-trapping condition along a simple box-wire chain:
    from port `p_in` on box `v` to port `p_out` on box `w`, the clockwise side of the chain
    contains no trapped ports or branches. -/
inductive PlanarChain (C : ProofCircuit) : ℕ → Port → ℕ → Port → List ℕ → Prop where
  | single {v : ℕ} {p_in p_out : Port}
      (hv : v ∈ C.nodes) (hb : C.isSwitch v = false)
      (hadj : CyclicAdj (C.boundary v) p_in p_out) :
      PlanarChain C v p_in v p_out [v]
  | step {v u w : ℕ} {p_in p_out : Port} {vs : List ℕ}
      (hv : v ∈ C.nodes) (hb : C.isSwitch v = false)
      (he : C.boxEdge v u) (hnot : v ∉ vs)
      (hadj : CyclicAdj (C.boundary v) p_in (Port.boxW u))
      (hrest : PlanarChain C u (Port.boxW v) w p_out vs) :
      PlanarChain C v p_in w p_out (v :: vs)

/-- Main theorem (MO-426473: Correctness criteria for planar and non-planar `(⊕, ⊗)`-proof nets):
    1. **Soundness (BCST Prop 2.5 `⇒`, planar and non-planar)**: Every planar sequential circuit is
       non-planar sequential, and every non-planar sequential circuit satisfies the Danos–Regnier
       switching-tree net criterion (`IsDRNet`).
    2. **Switching-Free Completeness**: Every switching-free circuit is planarly sequential iff it
       satisfies `IsDRNet` (and iff it is non-planarly sequential).
    3. **BCST Page 23 Planar Counterexample & Separation**: There exists a finite planar circuit
       (with no dead-end boxes) that satisfies `IsDRNet` and is non-planarly sequential, yet is
       not planarly sequential.
    4. **Exact Graph-Theoretic Planar Correctness Criterion (Single-Switch Circuits)**: For any
       circuit with a unique switching link `s` and no dead-end boxes, non-planar sequentialization
       is equivalent to `IsDRNet`, whereas planar sequentialization is equivalent to `IsDRNet`
       together with the purely graph-theoretic planar non-trapping chain condition `PlanarChain`
       between the two auxiliary ports of `s`. -/
theorem main :
    (∀ C : ProofCircuit, IsSequential true C → IsSequential false C) ∧
    (∀ C : ProofCircuit, IsSequential false C → IsDRNet C) ∧
    (∀ C : ProofCircuit, (∀ v ∈ C.nodes, C.isSwitch v = false) →
      (IsSequential true C ↔ IsDRNet C)) ∧
    (∃ C : ProofCircuit, NoDeadEndBox C ∧ IsDRNet C ∧
      IsSequential false C ∧ ¬ IsSequential true C) ∧
    (∀ C : ProofCircuit, ∀ s ∈ C.nodes,
      NoDeadEndBox C →
      (∀ v ∈ C.nodes, C.isSwitch v = true ↔ v = s) →
      (IsSequential false C ↔ IsDRNet C) ∧
      (IsSequential true C ↔
        IsDRNet C ∧ ∃ vs, PlanarChain C (C.auxL s) (Port.swL s) (C.auxR s) (Port.swR s) vs)) := by
  sorry

end OMA.S_mo_426473

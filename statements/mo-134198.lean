import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_134198

/-!
# Self-Modelling Structures for Undirected Graphs and Digraphs (MO #134198)

Formalization of MathOverflow #134198 (*Self-modelling structures*):
- **Part 1 (Undirected Simple Graphs)**:
  - Exact scope of the incidence-overlap property `(*)`: for every simple graph `G` and all
    distinct vertices `v ≠ w`, `v - w ↔ E(v) ∩ E(w) ≠ ∅`.
  - Diagonal characterization: `E(v) ∩ E(v) ≠ ∅ ↔ ∃ u, v - u`, so `(*)` fails on the diagonal
    whenever `v` is non-isolated.
  - Universal single-set self-modelling `F_undir` with relation `relUndir` holding for ALL
    `v, w` (including `v = w` and isolated edges): `v - w ↔ F_undir(v) ≈ F_undir(w)`.
- **Part 2 (Exact Characterization of `(**)` for Digraphs)**:
  - For any directed graph `D`, `(∀ v w, v → w ↔ N_in(v) ⊆ N_in(w))` holds if and only if
    `D.arc` is a preorder (reflexive and transitive) — correcting the OP's claim that
    transitivity alone suffices.
  - Dual characterization via out-neighborhoods:
    `(∀ v w, v → w ↔ N_out(w) ⊆ N_out(v)) ↔ (IsReflRel D.arc ∧ IsTransRel D.arc)`.
- **Part 3 (Universal Self-Modelling for Arbitrary Digraphs)**:
  - Arrow-intersection self-modelling: `v → w ↔ E_out(v) ∩ E_in(w) ≠ ∅` for every digraph `D`
    and all `v, w`.
  - Single-set self-modelling `F_dir` with relation `relDir`: `v → w ↔ F_dir(v) ⇒ F_dir(w)`
    for every digraph `D` and all `v, w`.
- **Part 4 (Concrete Positive & Negative Witnesses)**:
  - Non-symmetric 2-vertex preorder satisfying `(**)`.
  - Transitive irreflexive 2-vertex digraph separating transitivity from `(**)` while
    satisfying universal self-modelling.
  - 2-vertex simple graph `K₂` demonstrating diagonal failure of `(*)` alongside universal
    validity of `F_undir`.
-/

/-- A predicate-encoded set over a carrier type `α`. -/
abbrev PSet (α : Type) : Type := α → Prop

/-- Set inclusion `X ⊆ Y`. -/
def Subset {α : Type} (X Y : PSet α) : Prop :=
  ∀ a : α, X a → Y a

/-- Reflexivity of a binary relation. -/
def IsReflRel {α : Type} (r : α → α → Prop) : Prop :=
  ∀ x : α, r x x

/-- Transitivity of a binary relation. -/
def IsTransRel {α : Type} (r : α → α → Prop) : Prop :=
  ∀ {x y z : α}, r x y → r y z → r x z

/-- Nonempty intersection `X oo Y` (`X ∩ Y ≠ ∅`). -/
def Intersects {α : Type} (X Y : PSet α) : Prop :=
  ∃ a : α, X a ∧ Y a

/-- A simple undirected graph (irreflexive, symmetric adjacency). -/
structure SimpleGraph where
  V : Type
  adj : V → V → Prop
  irrefl : ∀ v : V, ¬ adj v v
  symm : ∀ {v w : V}, adj v w → adj w v

/-- Directed graph `(V, →)` (arbitrary binary relation; loops allowed). -/
structure Digraph where
  V : Type
  arc : V → V → Prop

/-- Incident edge set `E(v)` of a vertex `v` in a simple graph. -/
def incEdges (G : SimpleGraph) (v : G.V) : PSet (G.V × G.V) :=
  fun e => G.adj e.1 e.2 ∧ (e.1 = v ∨ e.2 = v)

/-- In-neighborhood `N_in(v) = { w | w → v }` of a vertex `v` in a digraph. -/
def inNbr (D : Digraph) (v : D.V) : PSet D.V :=
  fun w => D.arc w v

/-- Out-neighborhood `N_out(v) = { w | v → w }` of a vertex `v` in a digraph. -/
def outNbr (D : Digraph) (v : D.V) : PSet D.V :=
  fun w => D.arc v w

/-- In-arrow set `E_in(v) = { (w, v) | w → v }` of a vertex `v` in a digraph. -/
def inArrows (D : Digraph) (v : D.V) : PSet (D.V × D.V) :=
  fun e => D.arc e.1 e.2 ∧ e.2 = v

/-- Out-arrow set `E_out(v) = { (v, w) | v → w }` of a vertex `v` in a digraph. -/
def outArrows (D : Digraph) (v : D.V) : PSet (D.V × D.V) :=
  fun e => D.arc e.1 e.2 ∧ e.1 = v

/-- Universal single-set construction `F_undir(v)` for a simple graph `G`. -/
def F_undir (G : SimpleGraph) (v : G.V) : PSet (Sum G.V (G.V × G.V)) :=
  fun x => match x with
    | Sum.inl u => u = v
    | Sum.inr e => incEdges G v e

/-- Symmetric relation `≈` between `F_undir`-sets capturing exact simple-graph adjacency. -/
def relUndir {V : Type} (X Y : PSet (Sum V (V × V))) : Prop :=
  (∀ u : V, X (Sum.inl u) → ¬ Y (Sum.inl u)) ∧
  (∃ e : V × V, X (Sum.inr e) ∧ Y (Sum.inr e))

/-- Universal single-set construction `F_dir(v)` for a digraph `D`. -/
def F_dir (D : Digraph) (v : D.V) : PSet (Sum (D.V × D.V) (D.V × D.V)) :=
  fun x => match x with
    | Sum.inl e => outArrows D v e
    | Sum.inr e => inArrows D v e

/-- Directed relation `⇒` between `F_dir`-sets capturing exact digraph adjacency. -/
def relDir {V : Type} (X Y : PSet (Sum (V × V) (V × V))) : Prop :=
  ∃ e : V × V, X (Sum.inl e) ∧ Y (Sum.inr e)

/-- Main theorem of MO #134198:
1. Exact off-diagonal and diagonal behavior of `(*)` plus universal single-set self-modelling
   for all undirected simple graphs.
2. Exact preorder characterization of `(**)` (both `N_in` and `N_out` forms) for digraphs.
3. Universal arrow-intersection and single-set self-modelling for arbitrary digraphs.
4. Concrete positive and negative witnesses separating preorders, transitive irreflexive
   digraphs, and diagonal incidence overlap. -/
theorem main :
    -- (1a) Off-diagonal `(*)` for all simple graphs
    (∀ (G : SimpleGraph) (v w : G.V), v ≠ w →
      (G.adj v w ↔ Intersects (incEdges G v) (incEdges G w))) ∧
    -- (1b) Diagonal behavior of `(*)`
    (∀ (G : SimpleGraph) (v : G.V),
      Intersects (incEdges G v) (incEdges G v) ↔ ∃ u : G.V, G.adj v u) ∧
    -- (1c) Universal single-set self-modelling for all simple graphs (all pairs v, w)
    (∀ (G : SimpleGraph) (v w : G.V),
      G.adj v w ↔ relUndir (F_undir G v) (F_undir G w)) ∧
    -- (2a) Exact preorder characterization of `(**)` via `N_in`
    (∀ D : Digraph,
      (∀ v w : D.V, D.arc v w ↔ Subset (inNbr D v) (inNbr D w)) ↔
      (IsReflRel D.arc ∧ IsTransRel D.arc)) ∧
    -- (2b) Dual exact preorder characterization via `N_out`
    (∀ D : Digraph,
      (∀ v w : D.V, D.arc v w ↔ Subset (outNbr D w) (outNbr D v)) ↔
      (IsReflRel D.arc ∧ IsTransRel D.arc)) ∧
    -- (3a) Universal arrow-intersection self-modelling for all digraphs
    (∀ (D : Digraph) (v w : D.V),
      D.arc v w ↔ Intersects (outArrows D v) (inArrows D w)) ∧
    -- (3b) Universal single-set self-modelling for all digraphs
    (∀ (D : Digraph) (v w : D.V),
      D.arc v w ↔ relDir (F_dir D v) (F_dir D w)) ∧
    -- (4a) Positive witness: non-symmetric preorder satisfying `(**)`
    (∃ D : Digraph,
      (∃ v w : D.V, D.arc v w ∧ ¬ D.arc w v) ∧
      (∀ v w : D.V, D.arc v w ↔ Subset (inNbr D v) (inNbr D w))) ∧
    -- (4b) Negative witness: transitive irreflexive digraph failing `(**)` but self-modelling via `F_dir`
    (∃ D : Digraph,
      (∃ v w : D.V, D.arc v w) ∧
      IsTransRel D.arc ∧
      ¬ (∀ v w : D.V, D.arc v w ↔ Subset (inNbr D v) (inNbr D w)) ∧
      (∀ v w : D.V, D.arc v w ↔ relDir (F_dir D v) (F_dir D w))) ∧
    -- (4c) Negative witness: simple graph where `(*)` fails on the diagonal while `F_undir` holds everywhere
    (∃ (G : SimpleGraph) (v : G.V),
      Intersects (incEdges G v) (incEdges G v) ∧
      ¬ G.adj v v ∧
      (∀ x y : G.V, G.adj x y ↔ relUndir (F_undir G x) (F_undir G y))) := by
  sorry

end OMA.S_mo_134198

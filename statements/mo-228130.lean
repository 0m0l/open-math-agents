import Mathlib.Logic.Basic

/-!
# MathOverflow 228130: Contradicting Claims About Complexity of Directed Path Graphs Isomorphism

This formalization resolves the apparent contradiction between Dietz's polynomial-time
algorithm for directed path graph isomorphism (1984) and the Babel–Ponomarenko–Tinhofer
graph-isomorphism completeness theorem for directed path graphs (1996):

1. The two works use strictly different graph classes: Dietz studies **rooted** directed
   path graphs (intersection graphs of directed paths in an arborescence / rooted directed
   tree), whereas Babel–Ponomarenko–Tinhofer study **unrooted** directed path graphs
   (intersection graphs of directed paths in an arbitrarily oriented tree).
2. Every rooted directed path graph is an unrooted directed path graph, but the inclusion
   is strict: the explicit 8-vertex split incidence graph `k22SplitGraph` of `K_{2,2}` is
   an unrooted directed path graph yet is not a rooted directed path graph.
3. Unrooted directed path graph isomorphism is faithfully GI-complete via the explicit
   reduction `bptGraph`: every finite simple graph `G` maps to an unrooted directed path
   graph `bptGraph G` such that `G₁ ≅ G₂ ↔ bptGraph G₁ ≅ bptGraph G₂`.
-/

namespace OMA.S_mo_228130

/-- A simple undirected graph on vertex type `V`. -/
structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

/-- Graph isomorphism between simple undirected graphs. -/
def GraphIso {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ (f : V → W) (g : W → V),
    (∀ v, g (f v) = v) ∧
    (∀ w, f (g w) = w) ∧
    (∀ u v, G.adj u v ↔ H.adj (f u) (f v))

/-- A loopless directed graph on vertex type `W`. -/
structure DirGraph (W : Type) where
  edge : W → W → Prop
  irrefl : ∀ x, ¬ edge x x

/-- A nonempty walk in the underlying undirected graph of `D`. -/
def UndirWalk {W : Type} (D : DirGraph W) : List W → Prop
  | [] => False
  | [_] => True
  | x :: y :: rest => (D.edge x y ∨ D.edge y x) ∧ UndirWalk D (y :: rest)

/-- A simple (vertex-disjoint) path in the underlying undirected graph of `D`. -/
def UndirPath {W : Type} (D : DirGraph W) (p : List W) : Prop :=
  UndirWalk D p ∧ p.Nodup

/-- A nonempty directed walk in `D`. -/
def DirWalk {W : Type} (D : DirGraph W) : List W → Prop
  | [] => False
  | [_] => True
  | x :: y :: rest => D.edge x y ∧ DirWalk D (y :: rest)

/-- A simple directed path in `D`. -/
def DirPath {W : Type} (D : DirGraph W) (p : List W) : Prop :=
  DirWalk D p ∧ p.Nodup

/-- An oriented (unrooted) directed tree: no antiparallel edges, connected, and
with a unique simple undirected path between any two vertices. -/
def IsDirTree {W : Type} (D : DirGraph W) : Prop :=
  (∀ x y, D.edge x y → ¬ D.edge y x) ∧
  (∀ x y, ∃ p : List W, p.head? = some x ∧ p.getLast? = some y ∧ UndirPath D p) ∧
  (∀ p q : List W, UndirPath D p → UndirPath D q →
    p.head? = q.head? → p.getLast? = q.getLast? → p = q)

/-- A rooted directed tree (arborescence / out-tree): a directed tree with a root
from which every vertex is reachable by a directed path. -/
def IsRootedDirTree {W : Type} (D : DirGraph W) : Prop :=
  IsDirTree D ∧
  ∃ r : W, ∀ x : W, ∃ p : List W, p.head? = some r ∧ p.getLast? = some x ∧ DirPath D p

/-- `G` is an unrooted directed path graph (intersection graph of directed paths in
some oriented tree). -/
def IsUnrootedDPG {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (D : DirGraph W) (P : V → List W),
    IsDirTree D ∧
    (∀ v, DirPath D (P v)) ∧
    (∀ u v, u ≠ v → (G.adj u v ↔ ∃ w, w ∈ P u ∧ w ∈ P v))

/-- `G` is a rooted directed path graph (intersection graph of directed paths in
some rooted directed tree / arborescence). -/
def IsRootedDPG {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (D : DirGraph W) (P : V → List W),
    IsRootedDirTree D ∧
    (∀ v, DirPath D (P v)) ∧
    (∀ u v, u ≠ v → (G.adj u v ↔ ∃ w, w ∈ P u ∧ w ∈ P v))

/-- Vertices of the 8-vertex split incidence graph of `K_{2,2}`:
`u i` and `w j` form a 4-vertex independent set; `e i j` form a 4-clique. -/
inductive K22SplitVertex where
  | u (i : Fin 2)
  | w (j : Fin 2)
  | e (i j : Fin 2)
  deriving DecidableEq

/-- Adjacency relation of the 8-vertex split incidence graph of `K_{2,2}`. -/
def k22SplitAdj : K22SplitVertex → K22SplitVertex → Prop
  | .e i₁ j₁, .e i₂ j₂ => i₁ ≠ i₂ ∨ j₁ ≠ j₂
  | .e i _, .u i' => i = i'
  | .u i', .e i _ => i = i'
  | .e _ j, .w j' => j = j'
  | .w j', .e _ j => j = j'
  | _, _ => False

/-- The 8-vertex split incidence graph `I(K_{2,2})`. -/
def k22SplitGraph : SimpleGraph K22SplitVertex where
  adj := k22SplitAdj
  symm x y h := by
    cases x <;> cases y <;> simp only [k22SplitAdj] at h ⊢
    · exact h
    · exact h
    · exact h
    · exact h
    · rcases h with h1 | h2
      · exact Or.inl (Ne.symm h1)
      · exact Or.inr (Ne.symm h2)
  loopless x h := by
    cases x <;> simp only [k22SplitAdj] at h
    rcases h with h1 | h2
    · exact h1 rfl
    · exact h2 rfl

/-- Vertices of the 3-leaf-padded graph `G⁺` associated to a graph `G` on `Fin n`. -/
inductive PaddedVertex (n : Nat) where
  | orig (v : Fin n)
  | leaf (v : Fin n) (i : Fin 3)
  deriving DecidableEq

/-- Undirected edges of the 3-leaf-padded graph `G⁺`: original edges of `G` (oriented
canonically by `u.val < v.val`) plus the three pendant edges attached to each vertex. -/
inductive PaddedEdge {n : Nat} (G : SimpleGraph (Fin n)) where
  | origEdge (u v : Fin n) (hlt : u.val < v.val) (hadj : G.adj u v)
  | leafEdge (v : Fin n) (i : Fin 3)

/-- The two endpoints (`false` and `true`) of an edge in `G⁺`. -/
def paddedEnd {n : Nat} {G : SimpleGraph (Fin n)} : PaddedEdge G → Bool → PaddedVertex n
  | .origEdge u _ _ _, false => .orig u
  | .origEdge _ v _ _, true => .orig v
  | .leafEdge v _, false => .orig v
  | .leafEdge v i, true => .leaf v i

/-- Vertices of the Babel–Ponomarenko–Tinhofer reduction `bptGraph G`:
independent set `pv x` and `pe e`, plus clique `cl e b` encoding the incidences of `G⁺`. -/
inductive ReductionVertex {n : Nat} (G : SimpleGraph (Fin n)) where
  | pv (x : PaddedVertex n)
  | pe (e : PaddedEdge G)
  | cl (e : PaddedEdge G) (b : Bool)

/-- Adjacency relation of `bptGraph G`. -/
def bptAdj {n : Nat} (G : SimpleGraph (Fin n)) :
    ReductionVertex G → ReductionVertex G → Prop
  | .cl e₁ b₁, .cl e₂ b₂ => e₁ ≠ e₂ ∨ b₁ ≠ b₂
  | .cl e b, .pv x => x = paddedEnd e b
  | .pv x, .cl e b => x = paddedEnd e b
  | .cl e _, .pe e' => e = e'
  | .pe e', .cl e _ => e = e'
  | _, _ => False

/-- The Babel–Ponomarenko–Tinhofer unrooted directed path graph associated to `G`. -/
def bptGraph {n : Nat} (G : SimpleGraph (Fin n)) : SimpleGraph (ReductionVertex G) where
  adj := bptAdj G
  symm x y h := by
    cases x <;> cases y <;> simp only [bptAdj] at h ⊢
    · exact h
    · exact h
    · exact h
    · exact h
    · rcases h with h1 | h2
      · exact Or.inl (Ne.symm h1)
      · exact Or.inr (Ne.symm h2)
  loopless x h := by
    cases x <;> simp only [bptAdj] at h
    rcases h with h1 | h2
    · exact h1 rfl
    · exact h2 rfl

/-- Resolution of MathOverflow 228130:
1. Every rooted directed path graph is an unrooted directed path graph.
2. The inclusion is strict: `k22SplitGraph` is an unrooted directed path graph
   but is not a rooted directed path graph.
3. Unrooted directed path graph isomorphism is faithfully GI-complete:
   every finite simple graph `G` maps to an unrooted directed path graph `bptGraph G`
   with `G₁ ≅ G₂ ↔ bptGraph G₁ ≅ bptGraph G₂`. -/
theorem main :
    (∀ (V : Type) (G : SimpleGraph V), IsRootedDPG G → IsUnrootedDPG G) ∧
    (IsUnrootedDPG k22SplitGraph ∧ ¬ IsRootedDPG k22SplitGraph) ∧
    (∀ (n : Nat) (G : SimpleGraph (Fin n)), IsUnrootedDPG (bptGraph G)) ∧
    (∀ (n₁ n₂ : Nat) (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)),
      GraphIso G₁ G₂ ↔ GraphIso (bptGraph G₁) (bptGraph G₂)) := by
  sorry

end OMA.S_mo_228130

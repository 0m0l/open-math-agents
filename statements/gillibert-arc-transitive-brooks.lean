import Mathlib

/-!
# Brooks minus one conjecture for arc-transitive graphs

Source: https://github.com/Gillibert/ConjecturesGillibert/blob/main/arc_transitive_brooks_conjecture.tex (Conjecture (Brooks minus one), the only conjecture of the note)

All graphs are finite and simple. A graph is arc-transitive if its automorphism group acts
transitively on its arcs, the ordered pairs of adjacent vertices. A connected arc-transitive
graph is regular; its degree `d` is called the valency.

Conjecture (Brooks minus one). Let `G` be a connected arc-transitive graph of valency `d ≥ 4`.
Then `χ(G) ≤ d - 1`, unless `G` is the complete graph `K_{d+1}`, the line graph `L(P)` of the
Petersen graph, or the circulant graph `C_13(1,5)`, which has vertex set `ℤ/13`, with `x`
adjacent to `x ± 1` and `x ± 5`.

Conventions:
- A graph is a Mathlib `SimpleGraph` on a finite vertex type `V : Type` (`Fintype V`).
  Connected is Mathlib's `G.Connected`, which includes that `V` is nonempty.
- Arc-transitive (`IsArcTransitive`): for any two arcs `(u, v)` and `(u', v')`, that is
  `G.Adj u v` and `G.Adj u' v'`, some automorphism `φ : G ≃g G` has `φ u = u'` and `φ v = v'`.
  As in the source, vertex-transitivity is not assumed separately (it follows here, since a
  connected graph of valency at least 4 has no isolated vertex).
- Valency `d`: `G.IsRegularOfDegree d` (every vertex has degree `d`), with `4 ≤ d`.
- `χ(G) ≤ d - 1` is `G.chromaticNumber ≤ d - 1` for Mathlib's `ℕ∞`-valued chromatic number
  (equivalently `G.Colorable (d - 1)`). Here `d - 1` is computed in `ℕ` and does not truncate,
  since `d ≥ 4`.
- `G` is `X` means `G` is isomorphic to `X` (`Nonempty (G ≃g X)`). The unless clause is read as
  an implication: if `G` is isomorphic to none of the three exceptions, then `χ(G) ≤ d - 1`.
  The source also notes that the three exceptions do have `χ ≥ d`; that converse is a known
  fact and is not part of `main`.
- `K_{d+1}` is `SimpleGraph.completeGraph (Fin (d + 1))` (that is, `⊤`).
- The Petersen graph `P` is defined as the Kneser graph `KG(5,2)` (`petersenGraph`): its
  vertices are the 2-element subsets of `Fin 5`, two of them adjacent when they are disjoint.
  `L(P)` is Mathlib's `petersenGraph.lineGraph`: its vertices are the edges of `P`, two of them
  adjacent when they are distinct and share an endpoint.
- `C_13(1,5)` is Mathlib's `SimpleGraph.circulantGraph {1, 5}` on `ZMod 13` (`circulant13`):
  `x` and `y` are adjacent when `x ≠ y` and `x - y` or `y - x` lies in `{1, 5}`, that is
  `y = x ± 1` or `y = x ± 5`.

Not stated here: the results the note proves (the clique bound `ω(G) ≤ d/2 + 1`, the case
`d ≥ 13` of the conjecture, and the reduction of the case `d = 4` to its statements (a) and (b)),
and its computational evidence. Only the conjecture is stated.

Credit: @cenyejinxi
-/

namespace OMA.S_gillibert_arc_transitive_brooks

/-- A graph is arc-transitive if its automorphism group acts transitively on its arcs, the
ordered pairs `(u, v)` of adjacent vertices. -/
def IsArcTransitive {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v u' v' : V, G.Adj u v → G.Adj u' v' → ∃ φ : G ≃g G, φ u = u' ∧ φ v = v'

/-- The Petersen graph, as the Kneser graph `KG(5,2)`: its vertices are the 2-element subsets
of `Fin 5`, and two of them are adjacent when they are disjoint. -/
def petersenGraph : SimpleGraph {s : Finset (Fin 5) // s.card = 2} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1

/-- The circulant graph `C_13(1,5)`: vertex set `ZMod 13`, with `x` adjacent to `x ± 1` and
`x ± 5`. -/
def circulant13 : SimpleGraph (ZMod 13) :=
  SimpleGraph.circulantGraph ({1, 5} : Set (ZMod 13))

/-- Brooks minus one: a finite connected arc-transitive graph of valency `d ≥ 4` that is not
isomorphic to `K_{d+1}`, to the line graph of the Petersen graph or to `C_13(1,5)` has chromatic
number at most `d - 1`. -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    G.Connected → IsArcTransitive G → G.IsRegularOfDegree d → 4 ≤ d →
    ¬ Nonempty (G ≃g SimpleGraph.completeGraph (Fin (d + 1))) →
    ¬ Nonempty (G ≃g petersenGraph.lineGraph) →
    ¬ Nonempty (G ≃g circulant13) →
    G.chromaticNumber ≤ ((d - 1 : ℕ) : ℕ∞) := by
  sorry

end OMA.S_gillibert_arc_transitive_brooks

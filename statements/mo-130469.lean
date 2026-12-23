import Mathlib

/-!
# Does the specified edge-colored graph contain a rainbow spanning tree?

Source: https://mathoverflow.net/questions/130469 (question asked by phoenix)
Credit: @EHRobinson

There is a polynomial-time algorithm that finds a rainbow spanning tree in a
finite edge-colored graph whenever one exists, and otherwise reports failure.
Reading used here: the affirmative existence claim implicit in the request for
an algorithm, uniformly over all finite undirected simple graphs.

Vertices are numbered from zero to `n - 1`. An edge is a triple `(u, v, c)`,
with `u < v < n` and natural-number color label `c`; endpoint pairs are distinct.
Every finite edge-colored simple graph admits this representation, since its
finitely many colors can be assigned distinct natural-number labels. A tree is
a sublist in the sense of edge membership, with distinct colors, whose graph
on all `n` vertices is a tree. The empty graph has no spanning tree under
Mathlib's convention; a one-vertex graph has the empty spanning tree.

The computation uses a fixed finite alphabet, binary encodings of natural
numbers, and separators. Running time is polynomial in the input encoding
length, using Mathlib's `Turing.TM2ComputableInPolyTime`. Failure is `none`;
success is `some` of an edge list, including an empty list when appropriate.

Not stated here: an explicit algorithm or its implementation.
-/

namespace OMA.S_mo_130469

abbrev ColoredEdge := ℕ × ℕ × ℕ

abbrev GraphInput := ℕ × List ColoredEdge

/-- Binary natural numbers separated by a third alphabet symbol. -/
def encodeNaturals (xs : List ℕ) : List (Option Bool) :=
  xs.flatMap fun n => (Computability.encodeNat n).map some ++ [none]

/-- The vertex count followed by endpoint-endpoint-color triples. -/
def encodeInput (g : GraphInput) : List (Option Bool) :=
  encodeNaturals (g.1 :: g.2.flatMap (fun e => [e.1, e.2.1, e.2.2]))

/-- A success/failure tag, followed on success by the selected edge triples. -/
def encodeOutput : Option (List ColoredEdge) → List (Option Bool)
  | none => [some false]
  | some es => some true :: encodeNaturals (es.flatMap fun e => [e.1, e.2.1, e.2.2])

/-- A finite simple graph, with one color for each edge. -/
def ValidInput (g : GraphInput) : Prop :=
  (∀ e ∈ g.2, e.1 < e.2.1 ∧ e.2.1 < g.1) ∧
    (g.2.map fun e => (e.1, e.2.1)).Nodup

/-- The graph of an edge list on the entire prescribed vertex set. -/
def edgeGraph (n : ℕ) (es : List ColoredEdge) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => ∃ c, (u.val, v.val, c) ∈ es

/-- The selected edges form a spanning tree and have pairwise distinct colors. -/
def RainbowSpanningTree (g : GraphInput) (es : List ColoredEdge) : Prop :=
  es ⊆ g.2 ∧ (es.map fun e => e.2.2).Nodup ∧ (edgeGraph g.1 es).IsTree

theorem main :
    ∃ solve : GraphInput → Option (List ColoredEdge),
      Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodeOutput solve) ∧
      ∀ g, ValidInput g →
        (∀ es, solve g = some es → RainbowSpanningTree g es) ∧
        (solve g = none ↔ ¬ ∃ es, RainbowSpanningTree g es) := by
  sorry

end OMA.S_mo_130469

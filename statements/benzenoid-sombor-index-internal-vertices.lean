import Mathlib

/-!
# Does packing hexagons more tightly always lower the Sombor index of a benzenoid?

Source: https://match.pmf.kg.ac.rs/electronic_versions/Match94/n1/match94n1_263-285.pdf (Conjecture 1)
Problem page: https://lefttosolve.com/chemistry/p/benzenoid-sombor-index-internal-vertices
Credit: @SpicyTrading

The conjecture: for every benzenoid system `H₁` with `h` hexagons and `nᵢ(H₁) < 2h + 1 - ⌈√(12h - 3)⌉` there is a
benzenoid system `H₂` with `h` hexagons, `nᵢ(H₂) > nᵢ(H₁)` and `SO(H₂) < SO(H₁)`.

`main` states the conjecture itself, so the problem is answered by a proof of `main` or by a proof of its negation.

The definitions follow the text of the problem page: the hexagonal lattice, the simple closed cycles of the lattice, and
the graph formed by the vertices and edges that lie on or inside such a cycle. The number of hexagons, the internal
vertices, the degrees and the Sombor index are all read off that graph.
-/

namespace OMA.S_benzenoid_sombor_index_internal_vertices

/-! ### The hexagonal lattice

Let `a`, `b` be two vectors of the same length at an angle of 60°. The hexagons of the lattice are centred at the points
`x a + y b` with `x`, `y` integers, and hexagon `(x, y)` has the six neighbours `(x ± 1, y)`, `(x, y ± 1)`,
`(x + 1, y - 1)`, `(x - 1, y + 1)`. A vertex of the lattice is a point where three mutually neighbouring hexagons meet:

* `(x, y, true)` is the common corner of the hexagons `(x, y)`, `(x + 1, y)`, `(x, y + 1)`;
* `(x, y, false)` is the common corner of the hexagons `(x + 1, y)`, `(x, y + 1)`, `(x + 1, y + 1)`.
-/

/-- The hexagons (faces) of the hexagonal lattice, named by the integer coordinates of their centres. -/
abbrev Hexagon := ℤ × ℤ

/-- The vertices of the hexagonal lattice. -/
abbrev Vertex := ℤ × ℤ × Bool

/-- The hexagonal lattice as a graph: `(x, y, true)` is joined to `(x, y, false)`, `(x - 1, y, false)` and
`(x, y - 1, false)`, the three vertices with which it has two hexagons in common. There are no other edges. -/
def lattice : SimpleGraph Vertex := SimpleGraph.fromRel fun v w =>
  v.2.2 = true ∧ w.2.2 = false ∧
    ((w.1 = v.1 ∧ w.2.1 = v.2.1) ∨ (w.1 = v.1 - 1 ∧ w.2.1 = v.2.1) ∨ (w.1 = v.1 ∧ w.2.1 = v.2.1 - 1))

/-- The six corners of a hexagon, in cyclic order. -/
def corners (c : Hexagon) : Set Vertex :=
  {(c.1, c.2, true), (c.1 - 1, c.2, false), (c.1 - 1, c.2, true), (c.1 - 1, c.2 - 1, false), (c.1, c.2 - 1, true),
    (c.1, c.2 - 1, false)}

/-- The six sides of a hexagon: the edges of the lattice with both ends among its corners. -/
def sides (c : Hexagon) : Set (Sym2 Vertex) := {e ∈ lattice.edgeSet | ∀ v ∈ e, v ∈ corners c}

/-! ### Benzenoid systems

A simple closed cycle of the lattice is a closed walk `C` in `lattice` with `C.IsCycle`. It is a polygon in the plane,
and a point off the polygon is inside it if it lies in a bounded component of the complement. One can pass from one
hexagon to a neighbouring one without meeting the polygon exactly if their common side does not belong to `C` (a vertex
which is not on `C` lies on three sides which are not on `C`, so passing through vertices gives nothing more). So a
hexagon is inside `C` if only finitely many hexagons can be reached from it by such steps. -/

/-- Two hexagons are joined if they have a common side which is not an edge of the closed walk `C`. -/
def step {v : Vertex} (C : lattice.Walk v v) : SimpleGraph Hexagon := SimpleGraph.fromRel fun c d =>
  ∃ e, e ∈ sides c ∧ e ∈ sides d ∧ e ∉ C.edges

/-- The hexagon `c` is inside `C`: the hexagons that can be reached from it without crossing `C` are finitely many. -/
def Inside {v : Vertex} (C : lattice.Walk v v) (c : Hexagon) : Prop := {d | (step C).Reachable c d}.Finite

/-- The graph formed by the vertices and edges of the lattice lying on or inside `C`: those of `C` itself and those of
the hexagons inside `C`. -/
def onOrInside {v : Vertex} (C : lattice.Walk v v) : lattice.Subgraph where
  verts := {u | u ∈ C.support ∨ ∃ c, Inside C c ∧ u ∈ corners c}
  Adj u w := s(u, w) ∈ C.edges ∨ ∃ c, Inside C c ∧ s(u, w) ∈ sides c
  adj_sub := fun h => h.elim (fun h => C.adj_of_mem_edges h) fun ⟨_, _, h⟩ => h.1
  edge_vert := fun h => h.elim (fun h => .inl (C.fst_mem_support_of_mem_edges h))
    fun ⟨c, hc, h⟩ => .inr ⟨c, hc, h.2 _ (Sym2.mem_mk_left _ _)⟩
  symm := ⟨fun u w h => by rwa [Sym2.eq_swap]⟩

/-- A benzenoid system: the graph formed by the vertices and edges of the hexagonal lattice lying on or inside a simple
closed cycle of the lattice. -/
def IsBenzenoid (G : lattice.Subgraph) : Prop :=
  ∃ (v : Vertex) (C : lattice.Walk v v), C.IsCycle ∧ G = onOrInside C

/-! ### Hexagons, internal vertices and the Sombor index

Benzenoid systems are finite, so `Set.ncard` below is the number of elements and `∑ᶠ` is an ordinary finite sum. -/

/-- The hexagons of `G`: the hexagons of the lattice whose six sides all belong to `G`. -/
def hexagons (G : lattice.Subgraph) : Set Hexagon := {c | sides c ⊆ G.edgeSet}

/-- `h`, the number of hexagons of `G`. -/
noncomputable def numHexagons (G : lattice.Subgraph) : ℕ := (hexagons G).ncard

/-- `nᵢ`, the number of internal vertices of `G`: the vertices that belong to three hexagons of `G`. -/
noncomputable def numInternal (G : lattice.Subgraph) : ℕ :=
  {v : Vertex | {c ∈ hexagons G | v ∈ corners c}.ncard = 3}.ncard

/-- The degree of the vertex `v` in `G`: the number of its neighbours in `G`. -/
noncomputable def deg (G : lattice.Subgraph) (v : Vertex) : ℕ := (G.neighborSet v).ncard

/-- The Sombor index `SO(G)`: the sum of `√(d_u² + d_v²)` over the edges `uv` of `G`. -/
noncomputable def sombor (G : lattice.Subgraph) : ℝ :=
  ∑ᶠ e ∈ G.edgeSet, Sym2.lift ⟨fun u v => √((deg G u : ℝ) ^ 2 + (deg G v : ℝ) ^ 2), fun _ _ => congrArg Real.sqrt (add_comm _ _)⟩ e

/-- Conjecture 1 of the source: every benzenoid system `H₁` with fewer than `2h + 1 - ⌈√(12h - 3)⌉` internal vertices,
`h` being its number of hexagons, admits a benzenoid system `H₂` with the same number of hexagons, more internal
vertices and a smaller Sombor index. -/
theorem main : ∀ H₁ : lattice.Subgraph, IsBenzenoid H₁ →
    (numInternal H₁ : ℤ) < 2 * (numHexagons H₁ : ℤ) + 1 - ⌈√(12 * (numHexagons H₁ : ℝ) - 3)⌉ →
    ∃ H₂ : lattice.Subgraph, IsBenzenoid H₂ ∧ numHexagons H₂ = numHexagons H₁ ∧
      numInternal H₁ < numInternal H₂ ∧ sombor H₂ < sombor H₁ := by
  sorry

end OMA.S_benzenoid_sombor_index_internal_vertices

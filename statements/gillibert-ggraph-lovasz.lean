import Mathlib

/-!
# Lovász conjecture for G-graphs (Hamiltonian paths)

Source: https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex (Conjecture 1)

From the note A Lovász Conjecture for G-graphs (Luc Gillibert and Claude Opus 5.5, 2026): let
`G` be a finite group and `S` a nonempty set of elements of `G`. For `s ∈ S`, the left
translation `x ↦ s x` splits `G` into the cycles `(s)x = (x, s x, …, s^(o(s)-1) x)`, whose
supports are the right cosets `⟨s⟩x`. The G-graph `Φ(G,S)` of Bretto, Faisant and Gillibert has
as vertex set the disjoint union of the sets `V_s`, `s ∈ S`, where `V_s` is the set of cycles of
`s`, and `|⟨s⟩x ∩ ⟨t⟩y|` edges between `(s)x` and `(t)y` for `s ≠ t` (the original definition
also puts `o(s)` loops at each vertex of `V_s`). `Φ̃(G,S)` is the underlying simple graph. A
G-graph is called vertex-transitive, or Hamiltonian, when `Φ̃(G,S)` is. The source notes that
`Φ(G,S)` is connected if and only if `S` generates `G`.

Conjecture. Every connected vertex-transitive G-graph has a Hamiltonian path.

Conventions:
- `G` ranges over all finite groups (`G : Type`, `[Group G] [Finite G]`), written
  multiplicatively; an additive group such as `ℤ/3` enters as `Multiplicative (ZMod 3)`.
  `S : Set G` with `S.Nonempty`, as in the source's definition of a G-graph.
- The cycle `(s)x` is recorded by its support, the right coset `⟨s⟩x` with
  `⟨s⟩ = Subgroup.zpowers s`: `QuotientGroup.rightRel H` relates `x` and `y` iff `y * x⁻¹ ∈ H`,
  that is `H x = H y`, so its quotient `Cycles s` is `V_s` (two cycles of the same `s` are equal
  iff their supports are equal).
- `Vertex G S` is the sigma type `Σ s : S, Cycles s`, so the union is disjoint: for `s ≠ t` the
  parts `V_s` and `V_t` share no vertex even when `⟨s⟩ = ⟨t⟩` (this is how
  `Φ̃(ℤ/3, {1, 2}) = K₂` arises).
- `gGraph G S` is `Φ̃(G,S)` as a Mathlib `SimpleGraph`: `(s, C)` and `(t, D)` are adjacent iff
  `s ≠ t` and some `g : G` lies in both `C` and `D` (the class of `g` is `C` for `s` and `D` for
  `t`), that is iff `Φ(G,S)` has at least one edge between them; loops and parallel edges are
  dropped, and two cycles of the same `s` are never adjacent.
- Connected is Mathlib's `SimpleGraph.Connected` (nonempty and preconnected) of `gGraph G S`;
  loops and parallel edges do not change connectivity, so this is connectivity of `Φ(G,S)`. It is
  kept as the graph condition the conjecture names, not replaced by `S` generating `G`.
- Vertex-transitive (of `Φ̃(G,S)`, as the source specifies): any vertex is mapped to any other by
  an automorphism `Γ ≃g Γ`, the definition used by the merged Lovász conjecture statements.
- A Hamiltonian path is Mathlib's `Walk.IsHamiltonian` (a walk through every vertex exactly once);
  `Φ(G,S)` and `Φ̃(G,S)` have the same Hamiltonian paths. `open Classical in` only supplies the
  decidable equality on vertices that `IsHamiltonian` counts with; the choice does not matter.

Not stated here: the stronger Question 1 (a Hamiltonian cycle when there are at least three
vertices), Proposition 1, Lemma 1 and the computational evidence.

Credit: @cenyejinxi
-/

namespace OMA.S_gillibert_ggraph_lovasz

/-- `V_s`: the cycles of the left translation `x ↦ s * x`, each recorded by its support, the right
coset `⟨s⟩x`; these are the classes of `QuotientGroup.rightRel (Subgroup.zpowers s)`. -/
abbrev Cycles {G : Type} [Group G] (s : G) : Type :=
  Quotient (QuotientGroup.rightRel (Subgroup.zpowers s))

/-- The vertex set of `Φ(G,S)`: the disjoint union of the sets `V_s` over `s ∈ S`. -/
abbrev Vertex (G : Type) [Group G] (S : Set G) : Type :=
  Σ s : S, Cycles (s : G)

/-- `Φ̃(G,S)`, the underlying simple graph of the G-graph `Φ(G,S)`: the vertices `(s, C)` and
`(t, D)` are adjacent iff `s ≠ t` and the right cosets `C` and `D` share an element `g` (the
class of `g` is `C` for `s` and `D` for `t`). -/
def gGraph (G : Type) [Group G] (S : Set G) : SimpleGraph (Vertex G S) where
  Adj a b := a.1 ≠ b.1 ∧ ∃ g : G, Quotient.mk _ g = a.2 ∧ Quotient.mk _ g = b.2
  symm := ⟨fun _ _ ⟨hne, g, ha, hb⟩ => ⟨Ne.symm hne, g, hb, ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A graph is vertex-transitive if any vertex can be mapped to any other by an automorphism. -/
def IsVertexTransitive {V : Type} (Γ : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : Γ ≃g Γ, φ u = v

open Classical in
/-- Lovász conjecture for G-graphs: every connected vertex-transitive G-graph has a Hamiltonian
path. -/
theorem main :
    ∀ (G : Type) [Group G] [Finite G] (S : Set G), S.Nonempty →
      (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
        ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  sorry

end OMA.S_gillibert_ggraph_lovasz

import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1
import Mathlib

/-! Collapsing a vertex set of a minimal counterexample to one vertex.

H1 is the collapsing construction. Let `S` be a set of vertices such that every vertex outside `S`
keeps degree at least three when `S` becomes one vertex, and at least three outside vertices are
adjacent to `S`. The collapsed graph has `|V| - |S| + 1` vertices and minimum degree at least three.
A cycle of power of two length in it is a cycle of `G`, or it opens to a path of the same length
between two distinct vertices of `S` whose inner vertices lie outside `S`.

H2 is the core that remains. It is still the full strength of the open Erdos-Gyarfas conjecture. The
fact it adds holds in every minimal counterexample: each such set `S` with at least two vertices has
two distinct vertices joined by a path of length `2 ^ k`, `k ≥ 2`, that meets `S` only at its ends.
For `S = {x, y}` this gives a path of power of two length between any two vertices that have no
common neighbour of degree three. In particular every edge in no triangle is on a cycle of length
`2 ^ k + 1`. For a vertex in no triangle together with its neighbours, it gives a cycle of length
`2 ^ k + 2` through that vertex. -/
-- Credit: @bigdegenenergy

namespace OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1
open OMA.S_mse_1688329

/-- Collapse `S` to one vertex. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (S : Finset V),
  (∀ u, u ∉ S → 3 ≤ (G.neighborFinset u \ S).card + min 1 (G.neighborFinset u ∩ S).card) →
  3 ≤ (Finset.univ.filter fun u => u ∉ S ∧ (G.neighborFinset u ∩ S).Nonempty).card →
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U) (J : SimpleGraph U)
    (_ : DecidableRel J.Adj), Fintype.card U + S.card = Fintype.card V + 1 ∧
      (∀ u, 3 ≤ J.degree u) ∧
      (HasPowerOfTwoCycle J → HasPowerOfTwoCycle G ∨
        ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ (p : G.Walk x y) (k : ℕ), p.IsPath ∧ p.length = 2 ^ k ∧
          2 ≤ k ∧ ∀ z ∈ p.support, z ∈ S → z = x ∨ z = y)

/-- The remaining core, with the structure that minimality gives. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
  [DecidableRel G.Adj],
  (∀ v, 3 ≤ G.degree v) →
  (∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w ∧ ∀ u, G.Adj v u → ¬ G.Adj u w) →
  (∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
    (J : SimpleGraph U) [DecidableRel J.Adj],
    (Fintype.card U < Fintype.card V ∨
      (Fintype.card U = Fintype.card V ∧ ∑ u, J.degree u < ∑ v, G.degree v)) →
    (∀ u, 3 ≤ J.degree u) → HasPowerOfTwoCycle J) →
  -- two distinct vertices have at most one common neighbour
  (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
  -- every edge has an end of degree three
  (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
  -- no proper nonempty set induces minimum degree three
  (∀ S : Finset V, S.Nonempty → (∀ u ∈ S, 3 ≤ (G.neighborFinset u ∩ S).card) →
    S = Finset.univ) →
  -- a set that fails this at one vertex only has more than half of the vertices
  (∀ (S : Finset V) (v : V), v ∈ S →
    (∀ u ∈ S, u ≠ v → 3 ≤ (G.neighborFinset u ∩ S).card) →
    2 ≤ (G.neighborFinset v ∩ S).card → Fintype.card V + 1 ≤ 2 * S.card) →
  -- connected without a bridge
  G.Connected →
  (∀ a b, G.Adj a b → (G.deleteEdges {s(a, b)}).Reachable a b) →
  -- a cut vertex has degree four and is balanced
  (∀ (S T : Finset V) (v : V), S ∩ T = {v} → S ∪ T = Finset.univ → S ≠ {v} → T ≠ {v} →
    (∀ x ∈ S, ∀ y ∈ T, x ≠ v → y ≠ v → ¬ G.Adj x y) →
    G.degree v = 4 ∧ 2 * S.card = Fintype.card V + 1 ∧ 2 * T.card = Fintype.card V + 1) →
  -- a set that collapses well has two vertices joined by an outside path of length `2 ^ k`
  (∀ S : Finset V, 2 ≤ S.card →
    (∀ u, u ∉ S → 3 ≤ (G.neighborFinset u \ S).card + min 1 (G.neighborFinset u ∩ S).card) →
    3 ≤ (Finset.univ.filter fun u => u ∉ S ∧ (G.neighborFinset u ∩ S).Nonempty).card →
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ (p : G.Walk x y) (k : ℕ), p.IsPath ∧ p.length = 2 ^ k ∧ 2 ≤ k ∧
      ∀ z ∈ p.support, z ∈ S → z = x ∨ z = y) →
  HasPowerOfTwoCycle G

theorem main : H1 → H2 → OMA.R_mse_1688329_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 V _ _ _ G _ hdeg hfar hmin hcod hedge hcrit hhalf hconn hbridge hcut
  by_contra hno
  refine hno (h2 V G hdeg hfar hmin hcod hedge hcrit hhalf hconn hbridge hcut ?_)
  intro S hS hout hnbr
  obtain ⟨U, _, _, _, J, _, hU, hJ, hJG⟩ := h1 V G S hout hnbr
  exact (hJG (hmin U J (Or.inl (by omega)) hJ)).resolve_left hno

end OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1

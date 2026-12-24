import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1
import Mathlib

/-! Closing a vertex set of a minimal counterexample with one new edge.

H1 is the construction. Let `a`, `c` be two non-adjacent vertices of `S` with at least two neighbours
in `S` each, and let every other vertex of `S` have at least three. Then `G[S]` with the new edge `ac`
has minimum degree at least three, and a cycle of power of two length in it is a cycle of `G`, or it
opens to a path of `G[S]` from `a` to `c` with one edge less.

H2 is the core that remains. It is still the full strength of the open Erdos-Gyarfas conjecture. The
fact it adds holds in every minimal counterexample: a proper set `S` as above, with `a` and `c`
adjacent or not, contains a path from `a` to `c` of length `2 ^ k - 1`, `k ≥ 1`. This covers each side
of a cut of two disjoint edges, which the collapsing fact does not reach because it asks for three
outside neighbours. -/
-- Credit: @bigdegenenergy

namespace OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1
open OMA.S_mse_1688329

/-- Add the edge `ac` to `G[S]`. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (S : Finset V) (a c : V), a ∈ S → c ∈ S → a ≠ c → ¬ G.Adj a c →
  (∀ u ∈ S, u ≠ a → u ≠ c → 3 ≤ (G.neighborFinset u ∩ S).card) →
  2 ≤ (G.neighborFinset a ∩ S).card → 2 ≤ (G.neighborFinset c ∩ S).card →
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U) (J : SimpleGraph U)
    (_ : DecidableRel J.Adj), Fintype.card U = S.card ∧ (∀ u, 3 ≤ J.degree u) ∧
      (HasPowerOfTwoCycle J → HasPowerOfTwoCycle G ∨
        ∃ (p : G.Walk a c) (k : ℕ), p.IsPath ∧ p.length + 1 = 2 ^ k ∧ 1 ≤ k ∧
          ∀ z ∈ p.support, z ∈ S)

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
  -- a proper set with two deficient vertices joins them by an inside path of length `2 ^ k - 1`
  (∀ (S : Finset V) (a c : V), S ≠ Finset.univ → a ∈ S → c ∈ S → a ≠ c →
    (∀ u ∈ S, u ≠ a → u ≠ c → 3 ≤ (G.neighborFinset u ∩ S).card) →
    2 ≤ (G.neighborFinset a ∩ S).card → 2 ≤ (G.neighborFinset c ∩ S).card →
    ∃ (p : G.Walk a c) (k : ℕ), p.IsPath ∧ p.length + 1 = 2 ^ k ∧ 1 ≤ k ∧
      ∀ z ∈ p.support, z ∈ S) →
  HasPowerOfTwoCycle G

theorem main : H1 → H2 → OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ _ G _ hdeg hfar hmin hcod hedge hcrit hhalf hconn hbridge hcut hcol
  by_contra hno
  refine hno (h2 V G hdeg hfar hmin hcod hedge hcrit hhalf hconn hbridge hcut hcol ?_)
  intro S a c hS ha hc hac hdS haS hcS
  by_cases h : G.Adj a c
  · refine ⟨.cons h .nil, 1, ?_, rfl, le_rfl, ?_⟩
    · simp [SimpleGraph.Walk.isPath_def, hac]
    · intro z hz
      have hz' : z = a ∨ z = c := by simpa using hz
      rcases hz' with rfl | rfl
      · exact ha
      · exact hc
  · obtain ⟨U, _, _, _, J, _, hU, hJ, hJG⟩ := h1 V G S a c ha hc hac h hdS haS hcS
    refine (hJG (hmin U J (Or.inl ?_) hJ)).resolve_left hno
    rw [hU, ← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS)

end OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1

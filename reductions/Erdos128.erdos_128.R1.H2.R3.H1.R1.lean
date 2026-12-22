import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3

/-!
# Sparse halves: remove the large-degree case

In a triangle-free graph, the neighborhood of a vertex is independent.  Thus, if some
vertex has enough neighbors to supply the prescribed half of the vertex set, its whole
neighborhood is already a solution with internal degree sum zero.  The only remaining
case is the bounded-degree core `H2`.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1

open Finset

/-- In a triangle-free graph, two distinct neighbors of one vertex are nonadjacent. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ∀ v x y : V, G.Adj v x → G.Adj v y → x ≠ y → ¬ G.Adj x y

/-- The sparse-half assertion when every neighborhood is too small to supply a solution. -/
def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3.H1 := by
  classical
  intro hNeighbors hBounded V _ G hTriangle hLower hUpper
  by_cases hLarge : ∃ v : V, Fintype.card V ≤ 2 * (G.neighborFinset v).card + 1
  · obtain ⟨v, hv⟩ := hLarge
    refine ⟨G.neighborFinset v, hv, ?_⟩
    have hzero : ∀ x ∈ G.neighborFinset v,
        ((G.neighborFinset v).filter (G.Adj x)).card = 0 := by
      intro x hx
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy hxy
      have hvx : G.Adj v x := by simpa using hx
      have hvy : G.Adj v y := by simpa using hy
      by_cases hxyEq : x = y
      · subst y
        exact G.irrefl hxy
      · exact hNeighbors V G hTriangle v x y hvx hvy hxyEq hxy
    have hsum : (∑ x ∈ G.neighborFinset v,
        ((G.neighborFinset v).filter (G.Adj x)).card) = 0 :=
      Finset.sum_eq_zero hzero
    rw [hsum]
    simp
  · push Not at hLarge
    exact hBounded V G hTriangle (fun v => by have := hLarge v; omega) hLower hUpper

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1

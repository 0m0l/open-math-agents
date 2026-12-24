import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Suppressing the degree two vertices of a subgraph of a minimal counterexample.

H1 is the construction. Let `K` be a graph without 4-cycles whose degrees are 0, 2 or at least 3, in
which each vertex of degree two lies in no triangle and has both neighbours of degree at least three.
Join the two neighbours of each vertex of degree two by an edge and keep only the vertices of degree at
least three. The new graph has minimum degree at least three, and a cycle of length `2 ^ k` in it comes
from a cycle of `K` whose length is `2 ^ k` plus the number of its vertices of degree two in `K`.

H2 is the core that remains. It is still the full strength of the open Erdos-Gyarfas conjecture. The
fact it adds holds in every minimal counterexample `G`: each proper subgraph `K` as above has a cycle of
length `2 ^ k + j`, where `j` counts the vertices of `K`-degree two on it. It replaces the edge fact of
the parent, which is the case `K = G - uv`. Another case is `K = G - v`, where all neighbours of `v` have
degree three and lie in no triangle: a cycle of length `2 ^ k + j` avoids `v` and meets `j` of its
neighbours. The other hypotheses are those of the parent in the same order; the new fact is the last. -/
-- Credit: @bigdegenenergy

namespace OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mse_1688329

/-- Suppress the vertices of degree two. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj],
  (∃ v, 3 ≤ K.degree v) → (∀ v, K.degree v ≠ 1) →
  (∀ x y z, K.degree x = 2 → K.Adj x y → 3 ≤ K.degree y ∧ (K.Adj x z → ¬ K.Adj y z)) →
  (∀ a b, a ≠ b → (K.neighborFinset a ∩ K.neighborFinset b).card ≤ 1) →
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U) (J : SimpleGraph U)
    (_ : DecidableRel J.Adj), Fintype.card U = (Finset.univ.filter fun v => 3 ≤ K.degree v).card ∧
      (∀ u, 3 ≤ J.degree u) ∧ (HasPowerOfTwoCycle J →
        ∃ (x : V) (p : K.Walk x x) (k : ℕ), p.IsCycle ∧ 2 ≤ k ∧
          p.length = 2 ^ k + (p.support.toFinset.filter fun v => K.degree v = 2).card)

/-- The remaining core, with the structure that minimality gives. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
  [DecidableRel G.Adj], (∀ v, 3 ≤ G.degree v) →
  (∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w ∧ ∀ u, G.Adj v u → ¬ G.Adj u w) →
  (∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
    (J : SimpleGraph U) [DecidableRel J.Adj],
    (Fintype.card U < Fintype.card V ∨
      (Fintype.card U = Fintype.card V ∧ ∑ u, J.degree u < ∑ v, G.degree v)) →
    (∀ u, 3 ≤ J.degree u) → HasPowerOfTwoCycle J) →
  (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
  (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) → G.Connected →
  (∀ (S T : Finset V) (v : V), S ∩ T = {v} → S ∪ T = .univ → S ≠ {v} → T ≠ {v} →
    (∀ x ∈ S, ∀ y ∈ T, x ≠ v → y ≠ v → ¬ G.Adj x y) →
    G.degree v = 4 ∧ 2 * S.card = Fintype.card V + 1 ∧ 2 * T.card = Fintype.card V + 1) →
  (∀ S : Finset V, 2 ≤ S.card →
    (∀ u, u ∉ S → 3 ≤ (G.neighborFinset u \ S).card + min 1 (G.neighborFinset u ∩ S).card) →
    3 ≤ (Finset.univ.filter fun u => u ∉ S ∧ (G.neighborFinset u ∩ S).Nonempty).card →
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ (p : G.Walk x y) (k : ℕ), p.IsPath ∧ p.length = 2 ^ k ∧ 2 ≤ k ∧
      ∀ z ∈ p.support, z ∈ S → z = x ∨ z = y) →
  (∀ (S : Finset V) (a c : V), S ≠ .univ → a ∈ S → c ∈ S → a ≠ c →
    (∀ u ∈ S, u ≠ a → u ≠ c → 3 ≤ (G.neighborFinset u ∩ S).card) →
    2 ≤ (G.neighborFinset a ∩ S).card → 2 ≤ (G.neighborFinset c ∩ S).card →
    ∃ (p : G.Walk a c) (k : ℕ), p.IsPath ∧ p.length + 1 = 2 ^ k ∧ 1 ≤ k ∧
      ∀ z ∈ p.support, z ∈ S) →
  (∀ S : Finset V, S ≠ .univ → 2 ≤ S.card →
    ∑ u ∈ S, (G.neighborFinset u ∩ S).card + 6 ≤ 4 * S.card) →
  (∀ (K : SimpleGraph V) [DecidableRel K.Adj], K < G → (∃ v, 3 ≤ K.degree v) →
    (∀ v, K.degree v ≠ 1) → (∀ x y z, K.degree x = 2 → K.Adj x y →
      3 ≤ K.degree y ∧ (K.Adj x z → ¬ K.Adj y z)) →
    ∃ (x : V) (p : K.Walk x x) (k : ℕ), p.IsCycle ∧ 2 ≤ k ∧
      p.length = 2 ^ k + (p.support.toFinset.filter fun v => K.degree v = 2).card) →
  HasPowerOfTwoCycle G

theorem main : H1 → H2 → OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ _ G _ hdeg hfar hmin hcod hedge hconn hcut hcol hadd _ hsparse
  by_contra hno
  refine hno (h2 V G hdeg hfar hmin hcod hedge hconn hcut hcol hadd hsparse ?_)
  intro K _ hKG hK3 hK1 hK2
  by_cases hall : ∀ v, 3 ≤ K.degree v
  · exfalso
    obtain ⟨x, p, k, hp, hk⟩ := hmin V K (Or.inr ⟨rfl, by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.sum_degrees_eq_twice_card_edges]
      have := Finset.card_lt_card (SimpleGraph.edgeFinset_ssubset_edgeFinset.mpr hKG)
      omega⟩) hall
    exact hno ⟨x, p.mapLe hKG.le, k, hp.mapLe hKG.le,
      (SimpleGraph.Walk.length_map _ p).trans hk⟩
  · push Not at hall
    obtain ⟨w, hw⟩ := hall
    obtain ⟨U, _, _, _, J, _, hU, hJ, hJK⟩ := h1 V K hK3 hK1 hK2 (fun a b hab =>
      (Finset.card_le_card fun t ht => by
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ht ⊢
        exact ⟨hKG.le ht.1, hKG.le ht.2⟩).trans (hcod a b hab))
    refine hJK (hmin U J (Or.inl ?_) hJ)
    rw [hU, ← Finset.card_univ]
    refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have := (Finset.mem_filter.mp (h (Finset.mem_univ w))).2
    omega

end OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

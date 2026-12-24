import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Crossing an edge between two vertices of degree three.

H1 is the construction. Let `uv` be an edge in no triangle, with both ends of degree three. Let `a, b` be
the other neighbours of `u`, and `c, d` those of `v`. Delete `u` and `v`, then add the edges `ac` and
`bd`. The new graph has two vertices fewer and minimum degree at least three. A cycle of length `l` in it
either is a cycle of `G`, or gives a cycle of length `l + 2` through both `u` and `v`, or gives two
disjoint cycles, one through `u` and one through `v`, with `l + 2` vertices together. The last case occurs
when the cycle runs through `ac` and `bd` in the order `a, c, d, b`.

H2 is the core that remains. It is still the full strength of the open Erdos-Gyarfas conjecture. The fact
it adds holds in every minimal counterexample, for every such edge `uv`. Suppressing `u` and `v` gives only
a cycle that avoids `uv` and has length `2 ^ k + 1` or `2 ^ k + 2`. To keep H2 short, three facts of the
parent are not repeated: two vertices have at most one common neighbour, each edge has an end of degree
three, and the edge bound for proper vertex sets. All three follow again from the minimality hypothesis. -/
-- Credit: @bigdegenenergy

namespace OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mse_1688329 Finset

/-- Delete both ends of an edge and join their neighbours crosswise. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  (∀ v, 3 ≤ G.degree v) →
  (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
  ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 → (∀ z, G.Adj u z → ¬ G.Adj v z) →
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U) (J : SimpleGraph U)
    (_ : DecidableRel J.Adj), Fintype.card U + 2 = Fintype.card V ∧ (∀ x, 3 ≤ J.degree x) ∧
      (HasPowerOfTwoCycle J → HasPowerOfTwoCycle G ∨
    ∃ (p : G.Walk u u) (k : ℕ), p.IsCycle ∧ (v ∈ p.support ∧ p.length = 2 ^ k + 2 ∨
      ∃ q : G.Walk v v, q.IsCycle ∧ p.length + q.length = 2 ^ k + 2 ∧
        ∀ z ∈ p.support, z ∉ q.support))

/-- The remaining core, with the structure that minimality gives. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
  [DecidableRel G.Adj], (∀ v, 3 ≤ G.degree v) →
  (∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w ∧ ∀ u, G.Adj v u → ¬ G.Adj u w) →
  (∀ (U : Type) [Fintype U] [Nonempty U] (J : SimpleGraph U) [DecidableRel J.Adj],
  (Fintype.card U < Fintype.card V ∨
  (Fintype.card U = Fintype.card V ∧ ∑ u, J.degree u < ∑ v, G.degree v)) →
  (∀ u, 3 ≤ J.degree u) → HasPowerOfTwoCycle J) →
  (∀ (S T : Finset V) (v : V), S ∩ T = {v} → S ∪ T = univ → S ≠ {v} → T ≠ {v} →
  (∀ x ∈ S, ∀ y ∈ T, x ≠ v → y ≠ v → ¬ G.Adj x y) →
  G.degree v = 4 ∧ #S = #T) →
  (∀ S : Finset V, 2 ≤ #S →
  (∀ u, u ∉ S → 3 ≤ #(G.neighborFinset u \ S) + min 1 #(G.neighborFinset u ∩ S)) →
  3 ≤ #{u | u ∉ S ∧ (G.neighborFinset u ∩ S).Nonempty} →
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ (p : G.Walk x y) (k : ℕ), p.IsPath ∧ p.length = 2 ^ k ∧ 2 ≤ k ∧
  ∀ z ∈ p.support, z ∈ S → z = x ∨ z = y) →
  (∀ (S : Finset V) (a c : V), S ≠ univ → a ∈ S → c ∈ S → a ≠ c →
  (∀ u ∈ S, u ≠ a → u ≠ c → 3 ≤ #(G.neighborFinset u ∩ S)) →
  2 ≤ #(G.neighborFinset a ∩ S) → 2 ≤ #(G.neighborFinset c ∩ S) →
  ∃ (p : G.Walk a c) (k : ℕ), p.IsPath ∧ p.length + 1 = 2 ^ k ∧
  ∀ z ∈ p.support, z ∈ S) →
  (∀ (K : SimpleGraph V) [DecidableRel K.Adj], K < G → (∃ v, 3 ≤ K.degree v) →
  (∀ v, K.degree v ≠ 1) → (∀ x y z, K.degree x = 2 → K.Adj x y →
  3 ≤ K.degree y ∧ (K.Adj x z → ¬ K.Adj y z)) →
  ∃ (x : V) (p : K.Walk x x) (k : ℕ), p.IsCycle ∧ 2 ≤ k ∧
  p.length = 2 ^ k + #{v ∈ p.support.toFinset | K.degree v = 2}) →
  (∃ v, (G.degree v = 3 ∧ ∀ a b, G.Adj v a → G.Adj v b → ¬ G.Adj a b) ∨ ∃ a b c d, G.Adj v a ∧
  G.Adj v b ∧ G.Adj a b ∧ G.Adj v c ∧ G.Adj v d ∧ G.Adj c d ∧ c ≠ a ∧ c ≠ b) →
  (∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 → (∀ z, G.Adj u z → ¬ G.Adj v z) →
  ∃ (p : G.Walk u u) (k : ℕ), p.IsCycle ∧ (v ∈ p.support ∧ p.length = 2 ^ k + 2 ∨
  ∃ q : G.Walk v v, q.IsCycle ∧ p.length + q.length = 2 ^ k + 2 ∧
  ∀ z ∈ p.support, z ∉ q.support)) →
  HasPowerOfTwoCycle G

theorem main : H1 → H2 → OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ _ G _ hdeg hfar hmin hcod _ hcut hcol hadd _ hsup htri
  by_contra hno
  refine hno (h2 V G hdeg hfar hmin hcut hcol (fun S a c h1 h2 h3 h4 h5 h6 h7 => ?_) hsup htri ?_)
  · obtain ⟨p, k, hp, hk, _, hs⟩ := hadd S a c h1 h2 h3 h4 h5 h6 h7
    exact ⟨p, k, hp, hk, hs⟩
  intro u v huv hu hv ht
  obtain ⟨U, _, _, _, J, _, hU, hJ, hJG⟩ := h1 V G hdeg hcod u v huv hu hv ht
  exact (hJG (hmin U J (Or.inl (by omega)) hJ)).resolve_left hno

end OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

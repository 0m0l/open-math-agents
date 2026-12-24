import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Doubling a vertex set across its deficient vertices.

H1 is the construction. Let every vertex of `S` have at least two neighbours in `S`, and let at most three
of them have exactly two. Take two copies of `G[S]` and join the two copies of each vertex that has exactly
two neighbours in `S`. The new graph has `2 |S|` vertices and minimum degree at least three. A cycle in it
stays in one copy, or it crosses exactly twice, since four crossings need four such vertices. In the second
case it is made of two paths of `G[S]` with the same two ends.

H2 is the core that remains. It is still the full strength of the open Erdos-Gyarfas conjecture. The fact
it adds holds in every minimal counterexample, for the smaller side of each edge cut with at most three
pairwise disjoint edges. To keep H2 short, two facts of the parent are not repeated: the one on cut
vertices and the one on triangles. Both follow again from the minimality hypothesis. -/
-- Credit: @bigdegenenergy

namespace OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mse_1688329 Finset

/-- Two copies of `G[S]`, joined at the vertices with exactly two neighbours in `S`. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (S : Finset V), S.Nonempty →
  (∀ u ∈ S, 2 ≤ #(G.neighborFinset u ∩ S)) → #{u ∈ S | #(G.neighborFinset u ∩ S) = 2} ≤ 3 →
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U) (J : SimpleGraph U)
    (_ : DecidableRel J.Adj), Fintype.card U = 2 * #S ∧ (∀ x, 3 ≤ J.degree x) ∧
      (HasPowerOfTwoCycle J → HasPowerOfTwoCycle G ∨
    ∃ a c, a ≠ c ∧ ∃ (p q : G.Walk a c) (k : ℕ), p.IsPath ∧ q.IsPath ∧
      p.length + q.length + 2 = 2 ^ k ∧ ∀ z, z ∈ p.support ∨ z ∈ q.support → z ∈ S)

/-- The remaining core, with the structure that minimality gives. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
  [DecidableRel G.Adj], (∀ v, 3 ≤ G.degree v) →
  (∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w ∧ ∀ u, G.Adj v u → ¬ G.Adj u w) →
  (∀ (U : Type) [Fintype U] [Nonempty U] (J : SimpleGraph U) [DecidableRel J.Adj],
  (Fintype.card U < Fintype.card V ∨
  (Fintype.card U = Fintype.card V ∧ ∑ u, J.degree u < ∑ v, G.degree v)) →
  (∀ u, 3 ≤ J.degree u) → HasPowerOfTwoCycle J) →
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
  (∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 → (∀ z, G.Adj u z → ¬ G.Adj v z) →
  ∃ (p : G.Walk u u) (k : ℕ), p.IsCycle ∧ (v ∈ p.support ∧ p.length = 2 ^ k + 2 ∨
  ∃ q : G.Walk v v, q.IsCycle ∧ p.length + q.length = 2 ^ k + 2 ∧
  ∀ z ∈ p.support, z ∉ q.support)) →
  (∀ S : Finset V, S.Nonempty → 2 * #S < Fintype.card V →
  (∀ u ∈ S, 2 ≤ #(G.neighborFinset u ∩ S)) → #{u ∈ S | #(G.neighborFinset u ∩ S) = 2} ≤ 3 →
  ∃ a c, a ≠ c ∧ ∃ (p q : G.Walk a c) (k : ℕ), p.IsPath ∧ q.IsPath ∧
  p.length + q.length + 2 = 2 ^ k ∧ ∀ z, z ∈ p.support ∨ z ∈ q.support → z ∈ S) →
  HasPowerOfTwoCycle G

theorem main : H1 → H2 → OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ _ G _ hdeg hfar hmin _ hcol hadd hsup _ hcross
  by_contra hno
  refine hno (h2 V G hdeg hfar hmin hcol hadd hsup hcross ?_)
  intro S hS hlt hS2 hS3
  obtain ⟨U, _, _, _, J, _, hU, hJ, hJG⟩ := h1 V G S hS hS2 hS3
  exact (hJG (hmin U J (Or.inl (by omega)) hJ)).resolve_left hno

end OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

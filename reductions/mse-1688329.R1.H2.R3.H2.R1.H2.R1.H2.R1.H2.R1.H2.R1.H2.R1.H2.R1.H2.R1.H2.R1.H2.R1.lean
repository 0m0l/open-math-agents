import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Quotients of subgraphs of a minimal counterexample.

H1 is the quotient construction. Let `f` identify at least two vertices of `K`, and let every class of
`f` be joined by edges of `K` to at least three other classes. The graph on the classes has fewer vertices
and minimum degree at least three. A cycle of length `2 ^ k` in it lifts to `2 ^ k` edges `x i, y i` of `K`,
where `y i` and `x (i + 1)` are in one class and the classes of the `x i` are distinct.

H2 is the core that remains. It is still the full strength of the open Erdos-Gyarfas conjecture. The
quotient fact holds in every minimal counterexample. It replaces the parent fact on the collapse of one set
`S`, which is the case where `S` is the only class with more than one vertex. It also covers the collapse
of several sets at once, for example all triangles or a set of pairs of vertices. The fact that two
vertices have at most one common neighbour is stated again. -/
-- Credit: @bigdegenenergy

namespace OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mse_1688329 Finset

/-- The graph on the classes of `f`. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (K : SimpleGraph V)
  [DecidableRel K.Adj] (f : V → V), ¬ f.Injective →
  (∀ v, 3 ≤ #{w | w ≠ f v ∧ ∃ a b, K.Adj a b ∧ f a = f v ∧ f b = w}) →
  ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (J : SimpleGraph U) (_ : DecidableRel J.Adj),
    Fintype.card U < Fintype.card V ∧ (∀ u, 3 ≤ J.degree u) ∧
      (HasPowerOfTwoCycle J → ∃ (k : ℕ) (x y : ZMod (2 ^ k) → V), 2 ≤ k ∧ (f ∘ x).Injective ∧
        ∀ i, K.Adj (x i) (y i) ∧ f (y i) = f (x (i + 1)))

/-- The remaining core, with the structure that minimality gives. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
  [DecidableRel G.Adj], (∀ v, 3 ≤ G.degree v) →
  (∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w ∧ ∀ u, G.Adj v u → ¬ G.Adj u w) →
  (∀ (U : Type) [Fintype U] [Nonempty U] (J : SimpleGraph U) [DecidableRel J.Adj],
  (Fintype.card U < Fintype.card V ∨
  (Fintype.card U = Fintype.card V ∧ ∑ u, J.degree u < ∑ v, G.degree v)) →
  (∀ u, 3 ≤ J.degree u) → HasPowerOfTwoCycle J) →
  (∀ (K : SimpleGraph V) [DecidableRel K.Adj] (f : V → V), K ≤ G → ¬ f.Injective →
  (∀ v, 3 ≤ #{w | w ≠ f v ∧ ∃ a b, K.Adj a b ∧ f a = f v ∧ f b = w}) →
  ∃ (k : ℕ) (x y : ZMod (2 ^ k) → V), 2 ≤ k ∧ (f ∘ x).Injective ∧
  ∀ i, K.Adj (x i) (y i) ∧ f (y i) = f (x (i + 1))) →
  (∀ a b, a ≠ b → #(G.neighborFinset a ∩ G.neighborFinset b) ≤ 1) →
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

theorem main : H1 → H2 → OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ _ G _ hdeg hfar hmin _ hadd hsup hcross hdbl
  by_contra hno
  refine hno (h2 V G hdeg hfar hmin ?_ ?_ hadd hsup hcross hdbl)
  · intro K _ f _ hf hK
    obtain ⟨U, _, _, J, _, hU, hJ, hJK⟩ := h1 V K f hf hK
    exact hJK (hmin U J (Or.inl hU) hJ)
  · intro a b hab
    by_contra hc
    obtain ⟨c, hc1, d, hd1, hcd⟩ := Finset.one_lt_card.mp (not_le.mp hc)
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hc1 hd1
    exact hno (OMA.R_mse_1688329_R1_H2_R3_H2_R1.four G hc1.1 hc1.2.symm hd1.1 hd1.2.symm hcd
      hab.symm)

end OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

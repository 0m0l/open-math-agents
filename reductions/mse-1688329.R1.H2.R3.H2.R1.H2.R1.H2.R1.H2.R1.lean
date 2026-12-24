import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Suppressing an edge between two vertices of degree three in a minimal counterexample.

H1 is the construction. Let `uv` be an edge, let `u` have the neighbours `v, a, b` and let `v` have the
neighbours `u, c, d`, where `a, b` are not adjacent, `c, d` are not adjacent and the two pairs differ.
Delete `u` and `v` and add the edges `ab` and `cd`. The new graph has two vertices less and minimum
degree at least three. A cycle of power of two length in it is a cycle of `G`, or it opens at `ab`, at
`cd` or at both to a cycle of `G` that is one or two edges longer and does not use the edge `uv`.

H2 is the core that remains. It is still the full strength of the open Erdos-Gyarfas conjecture. The
fact it adds holds in every minimal counterexample: each edge `uv` as above is avoided by a cycle of
length `2 ^ k + 1` through at most one of `u, v`, or by a cycle of length `2 ^ k + 2` through both. The
collapsing fact for `S = {u, v}` gives a cycle of length `2 ^ k + 1` that does use `uv`.
Two facts of the parent are left out of H2 to keep it short, because they follow from its minimality
hypothesis: no proper nonempty set induces minimum degree three (use the induced graph), and a set
that fails this at one vertex only has more than half of the vertices (glue two copies). The other
hypotheses are those of the parent in the same order, and the new fact is the last one. -/
-- Credit: @bigdegenenergy

namespace OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mse_1688329

/-- Delete the ends of the edge `uv` and join the other neighbours of each end. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (u v a b c d : V),
  (∀ w, w ≠ u → w ≠ v → 3 ≤ G.degree w) → G.degree u = 3 → G.degree v = 3 →
  G.neighborFinset u = {v, a, b} → G.neighborFinset v = {u, c, d} →
  ¬ G.Adj a b → ¬ G.Adj c d → s(a, b) ≠ s(c, d) →
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U) (J : SimpleGraph U)
    (_ : DecidableRel J.Adj), Fintype.card U + 2 = Fintype.card V ∧ (∀ u, 3 ≤ J.degree u) ∧
      (HasPowerOfTwoCycle J → HasPowerOfTwoCycle G ∨
    ∃ (x : V) (p : G.Walk x x) (k : ℕ), p.IsCycle ∧ 2 ≤ k ∧ s(u, v) ∉ p.edges ∧
      ((p.length = 2 ^ k + 1 ∧ (u ∉ p.support ∨ v ∉ p.support)) ∨
        (p.length = 2 ^ k + 2 ∧ u ∈ p.support ∧ v ∈ p.support)))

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
  (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
  (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
  G.Connected →
  (∀ a b, G.Adj a b → (G.deleteEdges {s(a, b)}).Reachable a b) →
  (∀ (S T : Finset V) (v : V), S ∩ T = {v} → S ∪ T = Finset.univ → S ≠ {v} → T ≠ {v} →
    (∀ x ∈ S, ∀ y ∈ T, x ≠ v → y ≠ v → ¬ G.Adj x y) →
    G.degree v = 4 ∧ 2 * S.card = Fintype.card V + 1 ∧ 2 * T.card = Fintype.card V + 1) →
  (∀ S : Finset V, 2 ≤ S.card →
    (∀ u, u ∉ S → 3 ≤ (G.neighborFinset u \ S).card + min 1 (G.neighborFinset u ∩ S).card) →
    3 ≤ (Finset.univ.filter fun u => u ∉ S ∧ (G.neighborFinset u ∩ S).Nonempty).card →
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ (p : G.Walk x y) (k : ℕ), p.IsPath ∧ p.length = 2 ^ k ∧ 2 ≤ k ∧
      ∀ z ∈ p.support, z ∈ S → z = x ∨ z = y) →
  (∀ (S : Finset V) (a c : V), S ≠ Finset.univ → a ∈ S → c ∈ S → a ≠ c →
    (∀ u ∈ S, u ≠ a → u ≠ c → 3 ≤ (G.neighborFinset u ∩ S).card) →
    2 ≤ (G.neighborFinset a ∩ S).card → 2 ≤ (G.neighborFinset c ∩ S).card →
    ∃ (p : G.Walk a c) (k : ℕ), p.IsPath ∧ p.length + 1 = 2 ^ k ∧ 1 ≤ k ∧
      ∀ z ∈ p.support, z ∈ S) →
  (∀ u v a b c d : V, G.degree u = 3 → G.degree v = 3 →
    G.neighborFinset u = {v, a, b} → G.neighborFinset v = {u, c, d} →
    ¬ G.Adj a b → ¬ G.Adj c d →
    ∃ (x : V) (p : G.Walk x x) (k : ℕ), p.IsCycle ∧ 2 ≤ k ∧ s(u, v) ∉ p.edges ∧
      ((p.length = 2 ^ k + 1 ∧ (u ∉ p.support ∨ v ∉ p.support)) ∨
        (p.length = 2 ^ k + 2 ∧ u ∈ p.support ∧ v ∈ p.support))) →
  HasPowerOfTwoCycle G

theorem main : H1 → H2 → OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ _ G _ hdeg hfar hmin hcod hedge hcrit hhalf hconn hbridge hcut hcol hadd
  by_contra hno
  refine hno (h2 V G hdeg hfar hmin hcod hedge hconn hbridge hcut hcol hadd ?_)
  intro u v a b c d hu hv hNu hNv hab hcd
  have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp (by rw [hNu]; simp)
  have hab' : a ≠ b := by
    rintro rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu, Finset.pair_eq_singleton] at hu
    have := Finset.card_le_two (a := v) (b := a)
    omega
  have hne : s(a, b) ≠ s(c, d) := by
    intro h
    have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
      rw [hNu, hNv]
      intro t ht
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter] at ht ⊢
          tauto
    have h2' := Finset.card_le_card hsub
    rw [Finset.card_pair hab'] at h2'
    have := hcod u v hadj.ne
    omega
  obtain ⟨U, _, _, _, J, _, hU, hJ, hJG⟩ :=
    h1 V G u v a b c d (fun w _ _ => hdeg w) hu hv hNu hNv hab hcd hne
  exact (hJG (hmin U J (Or.inl (by omega)) hJ)).resolve_left hno

end OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

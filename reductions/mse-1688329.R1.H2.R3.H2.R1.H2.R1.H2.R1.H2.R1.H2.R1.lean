import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! A minimal counterexample is sparse: fewer than twice as many edges as vertices.

H1 is a counting lemma. If every nonempty subset of `S` has a vertex with at most two neighbours in that
subset, then `G[S]` has at most `2 |S| - 3` edges. The proof removes such vertices one at a time.

H2 is the core that remains. It is still the full strength of the open Erdos-Gyarfas conjecture. The
fact it adds holds in every minimal counterexample: each proper vertex set of at least two vertices
spans at most `2 |S| - 3` edges. With `S` the complement of a vertex of degree three, the whole graph
has at most `2 n - 2` edges, so the average degree is below four.
One fact of the parent is left out of H2 to keep it short, because it follows from the others: no edge
is a bridge. One end of a bridge has degree three and is a cut vertex, but a cut vertex has degree
four. The other hypotheses are those of the parent in the same order, and the new fact is the last. -/
-- Credit: @bigdegenenergy

namespace OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mse_1688329

/-- A set in which every nonempty subset has a vertex of inner degree at most two is sparse. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (S : Finset V),
  (∀ T ⊆ S, T.Nonempty → ∃ u ∈ T, (G.neighborFinset u ∩ T).card ≤ 2) → 2 ≤ S.card →
  ∑ u ∈ S, (G.neighborFinset u ∩ S).card + 6 ≤ 4 * S.card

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
  (∀ u v a b c d : V, G.degree u = 3 → G.degree v = 3 →
    G.neighborFinset u = {v, a, b} → G.neighborFinset v = {u, c, d} → ¬ G.Adj a b → ¬ G.Adj c d →
    ∃ (x : V) (p : G.Walk x x) (k : ℕ), p.IsCycle ∧ 2 ≤ k ∧ s(u, v) ∉ p.edges ∧
      ((p.length = 2 ^ k + 1 ∧ (u ∉ p.support ∨ v ∉ p.support)) ∨
        (p.length = 2 ^ k + 2 ∧ u ∈ p.support ∧ v ∈ p.support))) →
  (∀ S : Finset V, S ≠ .univ → 2 ≤ S.card →
    ∑ u ∈ S, (G.neighborFinset u ∩ S).card + 6 ≤ 4 * S.card) →
  HasPowerOfTwoCycle G

theorem main : H1 → H2 → OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ _ G _ hdeg hfar hmin hcod hedge hconn hbridge hcut hcol hadd hsup
  by_contra hno
  refine hno (h2 V G hdeg hfar hmin hcod hedge hconn hcut hcol hadd hsup ?_)
  intro S hS hcard
  refine h1 V G S (fun T hTS hT => ?_) hcard
  by_contra hc
  push Not at hc
  have hTU : T ≠ Finset.univ := by
    rintro rfl
    exact hS (Finset.univ_subset_iff.mp hTS)
  let J : SimpleGraph T := G.comap Subtype.val
  haveI : Nonempty T := hT.to_subtype
  obtain ⟨u, p, k, hp, hk⟩ := hmin T J (Or.inl (by
    rw [Fintype.card_coe, ← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hTU))) (by
    intro u
    refine (Nat.succ_le_of_lt (hc u.1 u.2)).trans ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_map (Function.Embedding.subtype _)]
    refine Finset.card_le_card fun t ht => ?_
    obtain ⟨t1, t2⟩ := Finset.mem_inter.mp ht
    exact Finset.mem_map.mpr ⟨⟨t, t2⟩,
      (J.mem_neighborFinset u ⟨t, t2⟩).mpr ((G.mem_neighborFinset u.1 t).mp t1), rfl⟩)
  let f : J →g G := ⟨Subtype.val, fun h => h⟩
  exact hno ⟨f u, p.map f, k, hp.map (f := f) Subtype.val_injective,
    (SimpleGraph.Walk.length_map f p).trans hk⟩

end OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

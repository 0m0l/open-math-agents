import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count the remainder degrees using the edge partition into two induced subgraphs. -/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ P
  classical
  let Q := (univ : Finset V) \ P
  let C (A B : Finset V) := ∑ x ∈ A, #(B.filter (G.Adj x))
  let E (U : Set V) := (G.induce U).edgeSet.ncard
  have hQ : (↑Q : Set V) = (↑P : Set V)ᶜ := by
    ext x
    simp [Q]
  have hdis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hxQ
    exact (Finset.mem_sdiff.mp hxQ).2 hx
  have hcover : P ∪ Q = univ := union_sdiff_of_subset (subset_univ P)
  have hsplit (A B : Finset V) : C A B = C B A := by
    simp only [C, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [G.adj_comm]
  have hleft (B : Finset V) : C univ B = C P B + C Q B := by
    rw [← hcover]
    exact Finset.sum_union hdis
  have hright (A : Finset V) : C A univ = C A P + C A Q := by
    rw [hsplit A univ, hleft, hsplit P A, hsplit Q A]
  have hPdiag : C P P = 2 * E ↑P := (two_mul_induce_edgeSet_ncard G P).symm
  have hQdiag : C Q Q = 2 * E ↑Q := (two_mul_induce_edgeSet_ncard G Q).symm
  have htotal : C univ univ = 2 * G.edgeSet.ncard := by
    rw [two_mul_edgeSet_ncard G]
    exact Finset.sum_congr rfl fun x _ => (ncard_neighborSet_eq_card_filter G x).symm
  rw [hleft, hright P, hright Q, hPdiag, hQdiag, hsplit Q P, hQ] at htotal
  constructor
  · rw [← hPdiag]
    apply sum_congr rfl
    intro x _
    have hs : (↑(P.filter (G.Adj x)) : Set V) = G.neighborSet x ∩ (↑P : Set V) := by
      ext y
      simp [SimpleGraph.mem_neighborSet, and_comm]
    rw [← Set.ncard_coe_finset, hs]
  · have hdeg : (∑ x ∈ P, (G.neighborSet x).ncard) = C P univ :=
      sum_congr rfl fun x _ => ncard_neighborSet_eq_card_filter G x
    change (∑ x ∈ P, (G.neighborSet x).ncard) = G.edgeSet.ncard + E ↑P - E (↑P : Set V)ᶜ
    rw [hdeg, hright, hPdiag]
    omega

import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1
import Mathlib

/- Split by connectivity of the graph on degree-eleven points.
   Two points are adjacent when no old block contains both. -/
namespace OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∀ S : Finset (Finset (Fin 157)), S.card = 135 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    (∀ A B : Finset (Fin 157),
      A ∪ B = Finset.univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11) →
      Disjoint A B → (∀ x ∈ A, ∀ y ∈ B, ∃ L ∈ S, x ∈ L ∧ y ∈ L) →
      A.Nonempty → B.Nonempty → False) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 136 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c

def H2 : Prop :=
  ∀ S : Finset (Finset (Fin 157)), S.card = 135 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ¬ (∀ A B : Finset (Fin 157),
      A ∪ B = Finset.univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11) →
      Disjoint A B → (∀ x ∈ A, ∀ y ∈ B, ∃ L ∈ S, x ∈ L ∧ y ∈ L) →
      A.Nonempty → B.Nonempty → False) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 136 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1.H2 := by
  intro yes no S hc hs hm hn
  by_cases h : (∀ A B : Finset (Fin 157),
      A ∪ B = Finset.univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11) →
      Disjoint A B → (∀ x ∈ A, ∀ y ∈ B, ∃ L ∈ S, x ∈ L ∧ y ∈ L) →
      A.Nonempty → B.Nonempty → False)
  · exact yes S hc hs hm hn h
  · exact no S hc hs hm hn h

end OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1_H2_R1

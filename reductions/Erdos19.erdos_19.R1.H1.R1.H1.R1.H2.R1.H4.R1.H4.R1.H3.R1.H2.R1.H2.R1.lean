import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1

/-! Split the at-least-thirteen-triples case (maximum pair degree six or seven) into
thirteen or fourteen triples versus fifteen triples. -/

open Finset
open scoped Classical

open private Core Core.triples Core.tripleUpper Fits PairDegree Pairs Triples MatchCertificate
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-- Maximum pair degree six or seven with thirteen or fourteen triples. -/
def H1 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 7) →
  (∃ v, 6 ≤ PairDegree (Pairs M) v) →
  13 ≤ (Triples M).card → (Triples M).card ≤ 14 → MatchCertificate M

/-- Maximum pair degree six or seven with fifteen triples. -/
def H2 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 7) →
  (∃ v, 6 ≤ PairDegree (Pairs M) v) →
  (Triples M).card = 15 → MatchCertificate M

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 L M hC hfit h7 h6 h13
  have h15 : (Triples M).card ≤ 15 := by
    rw [Core.triples hC]; exact Core.tripleUpper hC
  by_cases h14 : (Triples M).card ≤ 14
  · exact h1 L M hC hfit h7 h6 h13 h14
  · exact h2 L M hC hfit h7 h6 (by omega)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1

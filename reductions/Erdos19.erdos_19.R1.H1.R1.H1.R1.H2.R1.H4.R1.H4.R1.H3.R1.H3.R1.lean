import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

/-! Split maximum pair degree eight by triple count: at most twelve versus at least thirteen. -/

open Finset
open scoped Classical

open private Space Core Fits PairDegree Pairs Triples MatchCertificate
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1

/-- Maximum pair degree eight with at most twelve triples. -/
def H1 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 8) →
  (∃ v, PairDegree (Pairs M) v = 8) →
  (Triples M).card ≤ 12 → MatchCertificate M

/-- Maximum pair degree eight with at least thirteen triples. -/
def H2 : Prop := ∀ L M, Core L M → ¬ Fits M →
  (∀ v, PairDegree (Pairs M) v ≤ 8) →
  (∃ v, PairDegree (Pairs M) v = 8) →
  13 ≤ (Triples M).card → MatchCertificate M

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 L M hC hfit h8 hex8
  by_cases h12 : (Triples M).card ≤ 12
  · exact h1 L M hC hfit h8 hex8 h12
  · exact h2 L M hC hfit h8 hex8 (by omega)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1

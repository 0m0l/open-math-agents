import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1

/-! Split the at-most-twelve-triples case (max pair degree 8) via the Tutte-6 dichotomy into:
1. the Tutte-6 coloring theorem;
2. paired six-coloring certificate;
3. the three Tutte-6 violator families. -/

open Finset
open scoped Classical

open private Space Core Core.linear Core.maxSize Core.subset Core.triples Core.full
  Fits PairDegree Pairs Triples MatchCertificate
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1

/-- Tutte-6 dichotomy for linear triple packings of size at most twelve on Fin 12. -/
def H1 : Prop :=
  ∀ K : Space, K.card ≤ 12 → (K.card = 12 → (K.biUnion id).card = 12) →
    (∀ a ∈ K, a.card = 3) → (∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1) →
    (∃ c : ↑K → Fin 6,
      (∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b) ∧
      (∀ i : Fin 6, (K.attach.filter fun a => c a = i).card ≤ 2)) ∨
    (∃ F ⊆ K, F.card = 7 ∧ (F.biUnion id).card = 7 ∧
      ∀ v ∈ F.biUnion id, (F.filter (v ∈ ·)).card = 3) ∨
    (∃ H ⊆ K, (K \ H).card ≤ 2 ∧ (H.biUnion id).card = 9 ∧
      ∀ v ∈ H.biUnion id, 3 ≤ (H.filter (v ∈ ·)).card) ∨
    (K.card = 12 ∧ ∃ t ∈ K, ∀ u ∈ K.erase t, (t ∩ u).Nonempty)

/-- Cores with maximum pair degree eight and a paired six-coloring have a MatchCertificate. -/
def H2 : Prop :=
  ∀ L M, Core L M → (∀ v, PairDegree (Pairs M) v ≤ 8) →
    (∃ v, PairDegree (Pairs M) v = 8) →
    (∃ c : ↑(Triples M) → Fin 6,
      (∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b) ∧
      (∀ i : Fin 6, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)) →
    MatchCertificate M

/-- Cores with maximum pair degree eight, at most twelve triples, and a Tutte-6 violator. -/
def H3 : Prop :=
  ∀ L M, Core L M → (∀ v, PairDegree (Pairs M) v ≤ 8) →
    (∃ v, PairDegree (Pairs M) v = 8) → (Triples M).card ≤ 12 →
    ((∃ F ⊆ Triples M, F.card = 7 ∧ (F.biUnion id).card = 7 ∧
        ∀ v ∈ F.biUnion id, (F.filter (v ∈ ·)).card = 3) ∨
      (∃ H ⊆ Triples M, (Triples M \ H).card ≤ 2 ∧ (H.biUnion id).card = 9 ∧
        ∀ v ∈ H.biUnion id, 3 ≤ (H.filter (v ∈ ·)).card) ∨
      ((Triples M).card = 12 ∧ ∃ t ∈ Triples M, ∀ u ∈ (Triples M).erase t, (t ∩ u).Nonempty)) →
    MatchCertificate M

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 L M hC _hfit h8 hex8 h12
  have hfull12 : (Triples M).card = 12 → ((Triples M).biUnion id).card = 12 := fun _ => by
    rw [Core.triples hC]; exact Core.full hC
  have h3t : ∀ a ∈ Triples M, a.card = 3 := fun a ha => by
    have hge := (mem_filter.mp ha).2
    have hle := Core.maxSize hC a (Core.subset hC (mem_filter.mp ha).1)
    omega
  have hlin : ∀ a ∈ Triples M, ∀ b ∈ Triples M, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    Core.linear hC a (Core.subset hC (mem_filter.mp ha).1) b (Core.subset hC (mem_filter.mp hb).1)
  rcases h1 (Triples M) h12 hfull12 h3t hlin with hp6 | hv
  · exact h2 L M hC h8 hex8 hp6
  · exact h3 L M hC h8 hex8 h12 hv

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1

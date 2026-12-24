import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1_H3_R1

open Finset

/-- Uniformly bound the number of odd prime bases occurring with multiplicity. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter fun q => q ≠ 2 ∧ 1 < n.factorization q).card ≤ K

/-- Bound the residual prime support of a single repeated odd prime component. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 1 < n.factorization q →
      ((1 + q ^ n.factorization q).primeFactors \
        (1 + 2 ^ padicValNat 2 n).primeFactors).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1.H3 := by
  rintro ⟨K, hk⟩ ⟨L, hl⟩
  refine ⟨K * L, fun n hn => ?_⟩
  let bases := n.primeFactors.filter fun q => q ≠ 2 ∧ 1 < n.factorization q
  let residual := fun q : ℕ => (1 + q ^ n.factorization q).primeFactors \
    (1 + 2 ^ padicValNat 2 n).primeFactors
  apply le_trans (b := (bases.biUnion residual).card)
  · apply card_le_card
    intro p hp
    obtain ⟨hm, hout⟩ := mem_sdiff.mp hp
    obtain ⟨q, hq, hpq⟩ := mem_biUnion.mp hm
    exact mem_biUnion.mpr ⟨q, hq, mem_sdiff.mpr ⟨hpq, hout⟩⟩
  · apply le_trans (card_biUnion_le_card_mul bases residual L ?_)
    · exact Nat.mul_le_mul_right L (hk n hn)
    · intro q hq
      obtain ⟨hq, hodd, he⟩ := mem_filter.mp hq
      exact hl n hn q hq hodd he

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1_H3_R1

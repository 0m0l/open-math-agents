import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H1_R2

/-- Bound the number of shifted prime powers having an odd prime square divisor. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (n.primeFactors.filter fun p => ((n.primeFactors.erase 2).filter fun q =>
      2 ≤ (1 + p ^ n.factorization p).factorization q).Nonempty).card ≤ A

/-- Bound the number of distinct odd prime square divisors of a single shifted power. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, ((n.primeFactors.erase 2).filter fun q =>
      2 ≤ (1 + p ^ n.factorization p).factorization q).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3.H1 := by
  rintro ⟨A, hA⟩ ⟨D, hD⟩
  refine ⟨A * D, fun n hn hs => ?_⟩
  let F := fun p => (n.primeFactors.erase 2).filter fun q =>
    2 ≤ (1 + p ^ n.factorization p).factorization q
  let S := n.primeFactors.filter fun p => (F p).Nonempty
  apply (Finset.card_le_card (t := S.biUnion F) ?_).trans
    ((Finset.card_biUnion_le_card_mul S F D fun p hp =>
      hD n hn hs p (Finset.mem_filter.mp hp).1).trans (Nat.mul_le_mul_right D (hA n hn hs)))
  intro q hq
  obtain ⟨hqbase, he⟩ := Finset.mem_filter.mp hq
  have hqn := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hqbase).2
  have hd : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right hqn.2.1 _
  obtain ⟨p, hp, hd'⟩ := (hqn.1.prime.dvd_finsetProd_iff _).mp hd
  have hpos := hqn.1.factorization_pos_of_dvd (by positivity : 1 + p ^ n.factorization p ≠ 0) hd'
  obtain ⟨k, hk⟩ := he p hp
  have hmem : q ∈ F p := Finset.mem_filter.mpr ⟨hqbase, by omega⟩
  exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, q, hmem⟩, hmem⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H1_R2

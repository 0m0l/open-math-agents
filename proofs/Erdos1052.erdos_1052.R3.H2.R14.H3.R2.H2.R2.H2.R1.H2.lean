import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H2_R1

-- Credit: @NathanNT
open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H2_R1.H2 := by
  intro B
  let primes := (range (B + 1)).filter Nat.Prime
  -- Apply the bounded-cardinality lemma from the ancestor reduction
  -- R3.H2.R14.H3.R2 (LTS Wiki 906982) to the actual set of allowed primes.
  have finite :=
    OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2.finite_bounded_card primes.card
  refine ⟨finite.toFinset, ?_⟩
  intro n hn hmax
  apply finite.mem_toFinset.mpr
  refine ⟨hn, card_le_card ?_⟩
  intro q hq
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hmax q hq)),
    Nat.prime_of_mem_primeFactors hq⟩

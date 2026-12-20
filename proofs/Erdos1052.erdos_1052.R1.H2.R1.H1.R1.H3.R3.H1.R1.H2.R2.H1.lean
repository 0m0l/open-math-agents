import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H2_R2

-- Subbarao and Warren (1966), Theorem 4, formalized by @adammcarter
-- in reductions/Erdos1052.erdos_1052.R1.lean, finite_card_primeFactors.
-- Use all support sizes through K, then take the finite image under any statistic.
private theorem uniform_stat (K : ℕ) (f : ℕ → ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K → f n ≤ B := by
  have h := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨B, hB⟩ := (h.image f).bddAbove
  refine ⟨B, ?_⟩
  intro n hn hk
  exact hB (Set.mem_image_of_mem f
    (Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hk) ⟨hn, rfl⟩))

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H2_R2.H1 := by
  obtain ⟨B, hB⟩ := uniform_stat 16 (padicValNat 2)
  refine ⟨B, ?_⟩
  intro n hn hk
  intros
  exact hB n hn hk

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H4_R1
/- References:
M. V. Subbarao and L. J. Warren, Unitary Perfect Numbers (1966), Theorem 4. https://doi.org/10.4153/CMB-1966-018-4
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H4_R1.H1 := by
  have finite := (Set.finite_Iic (16 : ℕ)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, upper⟩ := (finite.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn hcard
  repeat' intro _
  apply upper
  refine ⟨n, ?_, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, hcard, hn, rfl⟩

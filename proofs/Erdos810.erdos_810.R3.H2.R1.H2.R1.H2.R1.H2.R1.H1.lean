import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V inst N n K T P hN hn hT hP U hU
  -- Apply the covering assumption after deleting the forbidden elements.
  obtain ⟨S, hS, hs⟩ := hP (T \ U) sdiff_subset
  let Q := S ∩ (T \ U)
  refine ⟨S, Q, hS, inter_subset_left, ?_, ?_⟩
  · exact disjoint_left.mpr fun a ha hu => (mem_sdiff.mp (mem_inter.mp ha).2).2 hu
  · have hcov : (T \ U).card ≤ N * Q.card :=
      hs.trans (Nat.mul_le_mul_right _ hn)
    have ht : T.card ≤ (T \ U).card + U.card := by
      calc
        T.card ≤ ((T \ U) ∪ U).card := card_le_card (by
          intro a ha
          by_cases h : a ∈ U
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩))
        _ ≤ _ := card_union_le _ _
    have hbound := Nat.mul_le_mul_left (2*K)
      (ht.trans (Nat.add_le_add_right hcov U.card))
    apply le_of_mul_le_mul_left _ hN
    nlinarith only [hbound, hT, hU]

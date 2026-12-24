import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open E19OutsideBoundedTree (cover_form_goal)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

def H1 : Prop := Classical.choose (cover_form_goal 1 6 [] [140])
def H2 : Prop := Classical.choose (cover_form_goal 1 6 [] [148])
def H3 : Prop := Classical.choose (cover_form_goal 1 6 [] [52, 84, 642, 644, 2068, 2180, 2688])
def H4 : Prop := Classical.choose (cover_form_goal 1 6 [] [4108, 4116, 4226, 4228, 4736, 6148, 6272])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.cover_form1_from_first_masks ([140] ++ [148] ++ [52, 84, 642, 644, 2068, 2180, 2688] ++ [4108, 4116, 4226, 4228, 4736, 6148, 6272]) [0, 8, 16, 0, 0, 16, 0, 8, 16, 8, 8, 8, 16, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 16, 16, 8, 8, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 8, 16, 0, 16, 8, 1, 1, 1, 4, 4, 4, 0, 1, 2, 2, 2, 2, 1, 0, 16, 0, 8, 16, 8, 8, 8, 16, 0, 0, 16, 16, 8, 8, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 16, 8, 0, 1, 4, 2]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 1 6 [] _)).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with hm | hm | hm | hm
    · exact (Classical.choose_spec (cover_form_goal 1 6 [] [140])).mp h1 m hm ht
    · exact (Classical.choose_spec (cover_form_goal 1 6 [] [148])).mp h2 m hm ht
    · exact (Classical.choose_spec (cover_form_goal 1 6 [] [52, 84, 642, 644, 2068, 2180, 2688])).mp h3 m hm ht
    · exact (Classical.choose_spec (cover_form_goal 1 6 [] [4108, 4116, 4226, 4228, 4736, 6148, 6272])).mp h4 m hm ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-! Erdős 19 degree-five star branch. -/

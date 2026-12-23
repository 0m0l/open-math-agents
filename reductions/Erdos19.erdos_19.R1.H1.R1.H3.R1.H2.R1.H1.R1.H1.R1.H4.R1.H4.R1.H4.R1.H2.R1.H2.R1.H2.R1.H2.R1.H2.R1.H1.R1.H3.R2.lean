import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open E19OutsideBoundedTree (cover_form_goal)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2

def H1 : Prop := Classical.choose (cover_form_goal 2 5 [] [44])
def H2 : Prop := Classical.choose (cover_form_goal 2 5 [] [52])
def H3 : Prop := Classical.choose (cover_form_goal 2 5 [] [162, 164, 672])
def H4 : Prop := Classical.choose (cover_form_goal 2 5 [] [2068, 2084, 2208])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.cover_form2_from_first_masks ([44] ++ [52] ++ [162, 164, 672] ++ [2068, 2084, 2208]) [0, 96, 0, 2, 2, 2, 32, 32, 32, 0, 0, 96, 96, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 16, 16, 16, 16, 16, 16, 16, 2, 2, 2, 2, 32, 32, 32, 32, 0, 2, 4, 4, 4, 4, 4, 2, 8, 8, 8, 8, 8, 8, 8, 2, 2, 2, 2, 8, 8, 8, 8, 8, 2, 4, 4, 4, 4, 4, 2, 0, 0, 96, 2, 2, 32, 32, 0, 2, 4, 4, 4, 2, 16, 16, 16, 2, 32, 4, 8, 8, 8, 2, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 2 5 [] _)).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with hm | hm | hm | hm
    · exact (Classical.choose_spec (cover_form_goal 2 5 [] [44])).mp h1 m hm ht
    · exact (Classical.choose_spec (cover_form_goal 2 5 [] [52])).mp h2 m hm ht
    · exact (Classical.choose_spec (cover_form_goal 2 5 [] [162, 164, 672])).mp h3 m hm ht
    · exact (Classical.choose_spec (cover_form_goal 2 5 [] [2068, 2084, 2208])).mp h4 m hm ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2

import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [148, 642] [800, 1282, 1284, 1312, 2320, 2576, 3328, 4162, 4164, 4288, 4356, 4624, 4640, 5184, 5376, 6160, 6400])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [148, 642] [776, 1216, 1288, 2128, 2368, 2816, 3200, 4114, 4132, 4176, 4360, 4416, 4864])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [148, 642] [772, 832, 1344, 2240, 2308, 2564, 3088, 3136, 4256, 4354, 4384, 4612, 4616, 5122, 5124, 5128, 5136, 5152, 5248, 6148, 6208, 6656])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [148, 642] [784, 1160, 1184, 1296, 2116, 2624, 3076, 4108, 4144, 4168, 4232, 4368, 4672, 6272, 7168])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [148] [642])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [148, 642] ([800, 1282, 1284, 1312, 2320, 2576, 3328, 4162, 4164, 4288, 4356, 4624, 4640, 5184, 5376, 6160, 6400] ++ [776, 1216, 1288, 2128, 2368, 2816, 3200, 4114, 4132, 4176, 4360, 4416, 4864] ++ [772, 832, 1344, 2240, 2308, 2564, 3088, 3136, 4256, 4354, 4384, 4612, 4616, 5122, 5124, 5128, 5136, 5152, 5248, 6148, 6208, 6656] ++ [784, 1160, 1184, 1296, 2116, 2624, 3076, 4108, 4144, 4168, 4232, 4368, 4672, 6272, 7168])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [148, 642] ([800, 1282, 1284, 1312, 2320, 2576, 3328, 4162, 4164, 4288, 4356, 4624, 4640, 5184, 5376, 6160, 6400] ++ [776, 1216, 1288, 2128, 2368, 2816, 3200, 4114, 4132, 4176, 4360, 4416, 4864] ++ [772, 832, 1344, 2240, 2308, 2564, 3088, 3136, 4256, 4354, 4384, 4612, 4616, 5122, 5124, 5128, 5136, 5152, 5248, 6148, 6208, 6656] ++ [784, 1160, 1184, 1296, 2116, 2624, 3076, 4108, 4144, 4168, 4232, 4368, 4672, 6272, 7168]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 642] [800, 1282, 1284, 1312, 2320, 2576, 3328, 4162, 4164, 4288, 4356, 4624, 4640, 5184, 5376, 6160, 6400])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 642] [776, 1216, 1288, 2128, 2368, 2816, 3200, 4114, 4132, 4176, 4360, 4416, 4864])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 642] [772, 832, 1344, 2240, 2308, 2564, 3088, 3136, 4256, 4354, 4384, 4612, 4616, 5122, 5124, 5128, 5136, 5152, 5248, 6148, 6208, 6656])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 642] [784, 1160, 1184, 1296, 2116, 2624, 3076, 4108, 4144, 4168, 4232, 4368, 4672, 6272, 7168])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [148, 642] ([800, 1282, 1284, 1312, 2320, 2576, 3328, 4162, 4164, 4288, 4356, 4624, 4640, 5184, 5376, 6160, 6400] ++ [776, 1216, 1288, 2128, 2368, 2816, 3200, 4114, 4132, 4176, 4360, 4416, 4864] ++ [772, 832, 1344, 2240, 2308, 2564, 3088, 3136, 4256, 4354, 4384, 4612, 4616, 5122, 5124, 5128, 5136, 5152, 5248, 6148, 6208, 6656] ++ [784, 1160, 1184, 1296, 2116, 2624, 3076, 4108, 4144, 4168, 4232, 4368, 4672, 6272, 7168])
    [0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [148, 642])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1

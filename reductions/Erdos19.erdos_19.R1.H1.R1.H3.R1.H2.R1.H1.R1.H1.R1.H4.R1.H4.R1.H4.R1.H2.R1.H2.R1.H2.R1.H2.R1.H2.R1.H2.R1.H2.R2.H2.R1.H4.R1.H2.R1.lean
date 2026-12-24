import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [148, 772] [1312, 2688, 3200, 3328, 4114, 4132, 4176, 4354, 4640, 5136, 5248, 6160, 6656])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [148, 772] [1296, 1344, 2128, 3136, 4144, 4162, 4226, 4416, 4736, 6208, 7168])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [148, 772] [2116, 2320, 2576, 3088, 4164, 4168, 4256, 4384, 4610, 4616, 4672, 5152, 5376, 6272])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [148, 772] [2240, 2368, 2624, 3076, 4108, 4232, 4288, 4360, 4368, 4624, 5122, 5124, 5128, 5184, 6148, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [148] [772])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [148, 772] ([1312, 2688, 3200, 3328, 4114, 4132, 4176, 4354, 4640, 5136, 5248, 6160, 6656] ++ [1296, 1344, 2128, 3136, 4144, 4162, 4226, 4416, 4736, 6208, 7168] ++ [2116, 2320, 2576, 3088, 4164, 4168, 4256, 4384, 4610, 4616, 4672, 5152, 5376, 6272] ++ [2240, 2368, 2624, 3076, 4108, 4232, 4288, 4360, 4368, 4624, 5122, 5124, 5128, 5184, 6148, 6400])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [148, 772] ([1312, 2688, 3200, 3328, 4114, 4132, 4176, 4354, 4640, 5136, 5248, 6160, 6656] ++ [1296, 1344, 2128, 3136, 4144, 4162, 4226, 4416, 4736, 6208, 7168] ++ [2116, 2320, 2576, 3088, 4164, 4168, 4256, 4384, 4610, 4616, 4672, 5152, 5376, 6272] ++ [2240, 2368, 2624, 3076, 4108, 4232, 4288, 4360, 4368, 4624, 5122, 5124, 5128, 5184, 6148, 6400]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 772] [1312, 2688, 3200, 3328, 4114, 4132, 4176, 4354, 4640, 5136, 5248, 6160, 6656])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 772] [1296, 1344, 2128, 3136, 4144, 4162, 4226, 4416, 4736, 6208, 7168])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 772] [2116, 2320, 2576, 3088, 4164, 4168, 4256, 4384, 4610, 4616, 4672, 5152, 5376, 6272])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 772] [2240, 2368, 2624, 3076, 4108, 4232, 4288, 4360, 4368, 4624, 5122, 5124, 5128, 5184, 6148, 6400])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [148, 772] ([1312, 2688, 3200, 3328, 4114, 4132, 4176, 4354, 4640, 5136, 5248, 6160, 6656] ++ [1296, 1344, 2128, 3136, 4144, 4162, 4226, 4416, 4736, 6208, 7168] ++ [2116, 2320, 2576, 3088, 4164, 4168, 4256, 4384, 4610, 4616, 4672, 5152, 5376, 6272] ++ [2240, 2368, 2624, 3076, 4108, 4232, 4288, 4360, 4368, 4624, 5122, 5124, 5128, 5184, 6148, 6400])
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [148, 772])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1

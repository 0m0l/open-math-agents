import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H4_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [148, 672] [770, 2116, 2240, 2816, 4132, 4226, 4416, 4672, 6148, 6272, 6656])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [148, 672] [772, 1312, 2564, 3076, 4108, 4164, 4610, 4612])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [148, 672] [1216, 1282, 2308, 2368, 3328, 4162, 4356, 4384, 4864])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [148, 672] [832, 1284, 1344, 2624, 3136, 3200, 4288, 4354, 5122, 5124, 5152, 5184, 5248, 5376, 6208, 6400, 7168])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [148] [672])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [148, 672] ([770, 2116, 2240, 2816, 4132, 4226, 4416, 4672, 6148, 6272, 6656] ++ [772, 1312, 2564, 3076, 4108, 4164, 4610, 4612] ++ [1216, 1282, 2308, 2368, 3328, 4162, 4356, 4384, 4864] ++ [832, 1284, 1344, 2624, 3136, 3200, 4288, 4354, 5122, 5124, 5152, 5184, 5248, 5376, 6208, 6400, 7168])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [148, 672] ([770, 2116, 2240, 2816, 4132, 4226, 4416, 4672, 6148, 6272, 6656] ++ [772, 1312, 2564, 3076, 4108, 4164, 4610, 4612] ++ [1216, 1282, 2308, 2368, 3328, 4162, 4356, 4384, 4864] ++ [832, 1284, 1344, 2624, 3136, 3200, 4288, 4354, 5122, 5124, 5152, 5184, 5248, 5376, 6208, 6400, 7168]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 672] [770, 2116, 2240, 2816, 4132, 4226, 4416, 4672, 6148, 6272, 6656])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 672] [772, 1312, 2564, 3076, 4108, 4164, 4610, 4612])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 672] [1216, 1282, 2308, 2368, 3328, 4162, 4356, 4384, 4864])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 672] [832, 1284, 1344, 2624, 3136, 3200, 4288, 4354, 5122, 5124, 5152, 5184, 5248, 5376, 6208, 6400, 7168])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [148, 672] ([770, 2116, 2240, 2816, 4132, 4226, 4416, 4672, 6148, 6272, 6656] ++ [772, 1312, 2564, 3076, 4108, 4164, 4610, 4612] ++ [1216, 1282, 2308, 2368, 3328, 4162, 4356, 4384, 4864] ++ [832, 1284, 1344, 2624, 3136, 3200, 4288, 4354, 5122, 5124, 5152, 5184, 5248, 5376, 6208, 6400, 7168])
    [0, 0, 16, 16, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 16, 16, 0, 0, 0, 16, 0, 0, 16, 0, 0, 16, 0, 0, 0, 16, 0, 0, 0, 0, 16, 0, 16, 0, 0, 16, 16, 0, 16, 0, 0, 0, 16, 16, 0, 0, 0, 0, 16, 16, 0, 0, 0, 0, 16, 16, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [148, 672])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H4_R1_H1_R1

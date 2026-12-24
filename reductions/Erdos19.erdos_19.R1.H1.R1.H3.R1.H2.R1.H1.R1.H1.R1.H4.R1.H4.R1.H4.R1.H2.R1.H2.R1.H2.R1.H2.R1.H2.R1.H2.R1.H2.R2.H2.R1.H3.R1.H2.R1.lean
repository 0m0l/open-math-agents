import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [148, 704] [770, 2368, 2564, 3328, 4226, 4256, 4610, 5124, 5184, 5376, 6208, 6400, 7168])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [148, 704] [772, 1312, 2816, 3076, 4162, 4356, 4612, 4640])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [148, 704] [1282, 1344, 2116, 4108, 4164, 4354, 4416, 4864])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [148, 704] [800, 1284, 2308, 3136, 3200, 4132, 4384, 5122, 5152, 5248, 6148, 6272, 6656])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [148] [704])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [148, 704] ([770, 2368, 2564, 3328, 4226, 4256, 4610, 5124, 5184, 5376, 6208, 6400, 7168] ++ [772, 1312, 2816, 3076, 4162, 4356, 4612, 4640] ++ [1282, 1344, 2116, 4108, 4164, 4354, 4416, 4864] ++ [800, 1284, 2308, 3136, 3200, 4132, 4384, 5122, 5152, 5248, 6148, 6272, 6656])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [148, 704] ([770, 2368, 2564, 3328, 4226, 4256, 4610, 5124, 5184, 5376, 6208, 6400, 7168] ++ [772, 1312, 2816, 3076, 4162, 4356, 4612, 4640] ++ [1282, 1344, 2116, 4108, 4164, 4354, 4416, 4864] ++ [800, 1284, 2308, 3136, 3200, 4132, 4384, 5122, 5152, 5248, 6148, 6272, 6656]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 704] [770, 2368, 2564, 3328, 4226, 4256, 4610, 5124, 5184, 5376, 6208, 6400, 7168])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 704] [772, 1312, 2816, 3076, 4162, 4356, 4612, 4640])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 704] [1282, 1344, 2116, 4108, 4164, 4354, 4416, 4864])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 704] [800, 1284, 2308, 3136, 3200, 4132, 4384, 5122, 5152, 5248, 6148, 6272, 6656])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [148, 704] ([770, 2368, 2564, 3328, 4226, 4256, 4610, 5124, 5184, 5376, 6208, 6400, 7168] ++ [772, 1312, 2816, 3076, 4162, 4356, 4612, 4640] ++ [1282, 1344, 2116, 4108, 4164, 4354, 4416, 4864] ++ [800, 1284, 2308, 3136, 3200, 4132, 4384, 5122, 5152, 5248, 6148, 6272, 6656])
    [0, 0, 16, 16, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 16, 16, 0, 0, 0, 16, 0, 16, 0, 0, 16, 0, 0, 16, 0, 0, 0, 0, 16, 0, 16, 0, 0, 16, 16, 0, 16, 0, 0, 0, 16, 16, 0, 0, 0, 0, 16, 16, 0, 0, 0, 0, 16, 16, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [148, 704])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1

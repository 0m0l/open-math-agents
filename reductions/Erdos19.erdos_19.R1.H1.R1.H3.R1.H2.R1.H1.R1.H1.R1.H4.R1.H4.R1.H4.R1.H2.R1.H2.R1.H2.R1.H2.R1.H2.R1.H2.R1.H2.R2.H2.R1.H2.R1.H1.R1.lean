import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [148, 580] [648, 1296, 2128, 2368, 4114, 4256, 4288, 4416])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [148, 580] [642, 770, 1284, 2308, 4108, 4176, 4226, 4360, 4864, 6160, 6400])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [148, 580] [776, 1288, 2240, 2816, 3328, 4144, 4354, 4384, 4736, 5376, 6148, 6272])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [148, 580] [784, 800, 1282, 2320, 2688, 4232, 4356, 4368])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [148] [580])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [148, 580] ([648, 1296, 2128, 2368, 4114, 4256, 4288, 4416] ++ [642, 770, 1284, 2308, 4108, 4176, 4226, 4360, 4864, 6160, 6400] ++ [776, 1288, 2240, 2816, 3328, 4144, 4354, 4384, 4736, 5376, 6148, 6272] ++ [784, 800, 1282, 2320, 2688, 4232, 4356, 4368])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [148, 580] ([648, 1296, 2128, 2368, 4114, 4256, 4288, 4416] ++ [642, 770, 1284, 2308, 4108, 4176, 4226, 4360, 4864, 6160, 6400] ++ [776, 1288, 2240, 2816, 3328, 4144, 4354, 4384, 4736, 5376, 6148, 6272] ++ [784, 800, 1282, 2320, 2688, 4232, 4356, 4368]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 580] [648, 1296, 2128, 2368, 4114, 4256, 4288, 4416])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 580] [642, 770, 1284, 2308, 4108, 4176, 4226, 4360, 4864, 6160, 6400])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 580] [776, 1288, 2240, 2816, 3328, 4144, 4354, 4384, 4736, 5376, 6148, 6272])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 580] [784, 800, 1282, 2320, 2688, 4232, 4356, 4368])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [148, 580] ([648, 1296, 2128, 2368, 4114, 4256, 4288, 4416] ++ [642, 770, 1284, 2308, 4108, 4176, 4226, 4360, 4864, 6160, 6400] ++ [776, 1288, 2240, 2816, 3328, 4144, 4354, 4384, 4736, 5376, 6148, 6272] ++ [784, 800, 1282, 2320, 2688, 4232, 4356, 4368])
    [0, 0, 12, 0, 0, 0, 0, 2, 2, 2, 2, 2, 12, 12, 12, 12, 12, 12, 0, 0, 0, 0, 12, 12, 0, 0, 0, 0, 0, 12, 0, 0, 12, 12, 12, 12, 0, 0, 0, 12, 0, 12, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 12, 12, 0, 0, 12, 12, 12, 12, 12, 12, 12, 0, 0, 0, 12, 0, 0, 12, 12] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [148, 580])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

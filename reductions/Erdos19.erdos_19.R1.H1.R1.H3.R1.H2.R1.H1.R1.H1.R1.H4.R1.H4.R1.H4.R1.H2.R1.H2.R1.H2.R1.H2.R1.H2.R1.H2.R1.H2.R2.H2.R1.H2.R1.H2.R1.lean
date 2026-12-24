import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [148, 324] [642, 2564, 4114, 4226, 4616, 4736, 6148, 6160, 6272])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [148, 324] [648, 2128, 2240, 4232, 4288, 6656])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [148, 324] [672, 2576, 2688, 4144, 4176, 4624])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [148, 324] [592, 704, 4108, 4256, 4610, 4612])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [148] [324])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [148, 324] ([642, 2564, 4114, 4226, 4616, 4736, 6148, 6160, 6272] ++ [648, 2128, 2240, 4232, 4288, 6656] ++ [672, 2576, 2688, 4144, 4176, 4624] ++ [592, 704, 4108, 4256, 4610, 4612])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [148, 324] ([642, 2564, 4114, 4226, 4616, 4736, 6148, 6160, 6272] ++ [648, 2128, 2240, 4232, 4288, 6656] ++ [672, 2576, 2688, 4144, 4176, 4624] ++ [592, 704, 4108, 4256, 4610, 4612]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 324] [642, 2564, 4114, 4226, 4616, 4736, 6148, 6160, 6272])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 324] [648, 2128, 2240, 4232, 4288, 6656])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 324] [672, 2576, 2688, 4144, 4176, 4624])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [148, 324] [592, 704, 4108, 4256, 4610, 4612])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [148, 324] ([642, 2564, 4114, 4226, 4616, 4736, 6148, 6160, 6272] ++ [648, 2128, 2240, 4232, 4288, 6656] ++ [672, 2576, 2688, 4144, 4176, 4624] ++ [592, 704, 4108, 4256, 4610, 4612])
    [4, 4, 9, 36, 9, 9, 0, 0, 0, 0, 0, 9, 9, 9, 9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 9, 0, 0, 9, 0, 9, 2, 2, 2, 2, 2, 0, 0, 9, 0, 9, 9, 0, 0, 0, 0, 0, 9, 9, 9, 9, 0, 0, 0, 0, 9, 9, 0, 9, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 9, 0, 9, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [148, 324])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

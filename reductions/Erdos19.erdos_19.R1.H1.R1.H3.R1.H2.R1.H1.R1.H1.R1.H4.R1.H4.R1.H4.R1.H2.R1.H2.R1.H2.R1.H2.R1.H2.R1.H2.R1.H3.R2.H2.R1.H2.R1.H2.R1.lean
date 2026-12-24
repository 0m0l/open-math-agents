import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1

/-! Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop := Classical.choose (cover_goal 4 [52, 194] [324, 580, 776, 832, 2180, 2308, 2564])
def H2 : Prop := Classical.choose (cover_goal 4 [52, 194] [328, 584, 592, 770, 2116, 2320, 2576, 2688, 2816])
def H3 : Prop := Classical.choose (cover_goal 4 [52, 194] [648, 672, 772, 784, 2128, 2336, 2368])
def H4 : Prop := Classical.choose (cover_goal 4 [52, 194] [336, 644, 656, 800, 2192, 2208, 2592, 2624])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_goal 5 [52] [194])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_goal 4 [52, 194] ([324, 580, 776, 832, 2180, 2308, 2564] ++ [328, 584, 592, 770, 2116, 2320, 2576, 2688, 2816] ++ [648, 672, 772, 784, 2128, 2336, 2368] ++ [336, 644, 656, 800, 2192, 2208, 2592, 2624])) := by
    apply (Classical.choose_spec (cover_goal 4 [52, 194] ([324, 580, 776, 832, 2180, 2308, 2564] ++ [328, 584, 592, 770, 2116, 2320, 2576, 2688, 2816] ++ [648, 672, 772, 784, 2128, 2336, 2368] ++ [336, 644, 656, 800, 2192, 2208, 2592, 2624]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_goal 4 [52, 194] [324, 580, 776, 832, 2180, 2308, 2564])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_goal 4 [52, 194] [328, 584, 592, 770, 2116, 2320, 2576, 2688, 2816])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_goal 4 [52, 194] [648, 672, 772, 784, 2128, 2336, 2368])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_goal 4 [52, 194] [336, 644, 656, 800, 2192, 2208, 2592, 2624])).mp h4 m h4m ht
  have certified := from_cover_goal 4 [52, 194] ([324, 580, 776, 832, 2180, 2308, 2564] ++ [328, 584, 592, 770, 2116, 2320, 2576, 2688, 2816] ++ [648, 672, 772, 784, 2128, 2336, 2368] ++ [336, 644, 656, 800, 2192, 2208, 2592, 2624])
    [4, 4, 4, 4, 0, 0, 0, 16, 16, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_goal 5 [52, 194])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1_H2_R1

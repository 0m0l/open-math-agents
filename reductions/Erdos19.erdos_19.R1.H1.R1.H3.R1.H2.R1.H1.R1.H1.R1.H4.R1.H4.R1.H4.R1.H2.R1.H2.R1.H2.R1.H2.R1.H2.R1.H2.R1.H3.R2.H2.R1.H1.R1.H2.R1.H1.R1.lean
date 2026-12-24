import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H1_R1_H2_R1

/-! Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop := Classical.choose (cover_goal 4 [162, 548] [592, 1104, 1216, 1284, 1296, 2096, 2192, 2320, 2688, 3088, 3136, 3328])
def H2 : Prop := Classical.choose (cover_goal 4 [162, 548] [704, 770, 784, 1288, 1344, 2068, 2128, 2368, 2624])
def H3 : Prop := Classical.choose (cover_goal 4 [162, 548] [776, 832, 1092, 1156, 1168, 1282, 1312, 2308, 2576])
def H4 : Prop := Classical.choose (cover_goal 4 [162, 548] [648, 656, 1072, 1160, 2116, 2180, 2240, 2336, 2816, 3076, 3104, 3200])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_goal 5 [162] [548])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_goal 4 [162, 548] ([592, 1104, 1216, 1284, 1296, 2096, 2192, 2320, 2688, 3088, 3136, 3328] ++ [704, 770, 784, 1288, 1344, 2068, 2128, 2368, 2624] ++ [776, 832, 1092, 1156, 1168, 1282, 1312, 2308, 2576] ++ [648, 656, 1072, 1160, 2116, 2180, 2240, 2336, 2816, 3076, 3104, 3200])) := by
    apply (Classical.choose_spec (cover_goal 4 [162, 548] ([592, 1104, 1216, 1284, 1296, 2096, 2192, 2320, 2688, 3088, 3136, 3328] ++ [704, 770, 784, 1288, 1344, 2068, 2128, 2368, 2624] ++ [776, 832, 1092, 1156, 1168, 1282, 1312, 2308, 2576] ++ [648, 656, 1072, 1160, 2116, 2180, 2240, 2336, 2816, 3076, 3104, 3200]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_goal 4 [162, 548] [592, 1104, 1216, 1284, 1296, 2096, 2192, 2320, 2688, 3088, 3136, 3328])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_goal 4 [162, 548] [704, 770, 784, 1288, 1344, 2068, 2128, 2368, 2624])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_goal 4 [162, 548] [776, 832, 1092, 1156, 1168, 1282, 1312, 2308, 2576])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_goal 4 [162, 548] [648, 656, 1072, 1160, 2116, 2180, 2240, 2336, 2816, 3076, 3104, 3200])).mp h4 m h4m ht
  have certified := from_cover_goal 4 [162, 548] ([592, 1104, 1216, 1284, 1296, 2096, 2192, 2320, 2688, 3088, 3136, 3328] ++ [704, 770, 784, 1288, 1344, 2068, 2128, 2368, 2624] ++ [776, 832, 1092, 1156, 1168, 1282, 1312, 2308, 2576] ++ [648, 656, 1072, 1160, 2116, 2180, 2240, 2336, 2816, 3076, 3104, 3200])
    [18, 114, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 120, 0, 26, 0, 122, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_goal 5 [162, 548])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1

import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H1_R1_H4_R1

/-! Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1

def H1 : Prop := Classical.choose (cover_goal 4 [162, 560] [704, 770, 1282, 2116, 2128, 2240, 2624, 2816])
def H2 : Prop := Classical.choose (cover_goal 4 [162, 560] [580, 1104, 1168, 1284, 2068, 2180, 2368, 3076, 3088, 3104, 3136, 3200, 3328])
def H3 : Prop := Classical.choose (cover_goal 4 [162, 560] [832, 1092, 1216, 1312, 1344, 2308, 2564, 2688])
def H4 : Prop := Classical.choose (cover_goal 4 [162, 560] [772, 1288, 1296, 2084, 2192, 2320, 2336])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_goal 5 [162] [560])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_goal 4 [162, 560] ([704, 770, 1282, 2116, 2128, 2240, 2624, 2816] ++ [580, 1104, 1168, 1284, 2068, 2180, 2368, 3076, 3088, 3104, 3136, 3200, 3328] ++ [832, 1092, 1216, 1312, 1344, 2308, 2564, 2688] ++ [772, 1288, 1296, 2084, 2192, 2320, 2336])) := by
    apply (Classical.choose_spec (cover_goal 4 [162, 560] ([704, 770, 1282, 2116, 2128, 2240, 2624, 2816] ++ [580, 1104, 1168, 1284, 2068, 2180, 2368, 3076, 3088, 3104, 3136, 3200, 3328] ++ [832, 1092, 1216, 1312, 1344, 2308, 2564, 2688] ++ [772, 1288, 1296, 2084, 2192, 2320, 2336]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_goal 4 [162, 560] [704, 770, 1282, 2116, 2128, 2240, 2624, 2816])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_goal 4 [162, 560] [580, 1104, 1168, 1284, 2068, 2180, 2368, 3076, 3088, 3104, 3136, 3200, 3328])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_goal 4 [162, 560] [832, 1092, 1216, 1312, 1344, 2308, 2564, 2688])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_goal 4 [162, 560] [772, 1288, 1296, 2084, 2192, 2320, 2336])).mp h4 m h4m ht
  have certified := from_cover_goal 4 [162, 560] ([704, 770, 1282, 2116, 2128, 2240, 2624, 2816] ++ [580, 1104, 1168, 1284, 2068, 2180, 2368, 3076, 3088, 3104, 3136, 3200, 3328] ++ [832, 1092, 1216, 1312, 1344, 2308, 2564, 2688] ++ [772, 1288, 1296, 2084, 2192, 2320, 2336])
    [18, 0, 114, 32, 32, 0, 0, 0, 180, 0, 8, 8, 8, 8, 8, 26, 0, 122, 0, 40, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_goal 5 [162, 560])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1

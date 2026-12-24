import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 2 4 [162] [548, 552, 704, 832, 2096, 2368, 2592])
def H2 : Prop := Classical.choose (cover_form_goal 2 4 [162] [196, 322, 328, 336, 592, 2564, 2576, 2624])
def H3 : Prop := Classical.choose (cover_form_goal 2 4 [162] [200, 560, 578, 2068, 2084, 2240])
def H4 : Prop := Classical.choose (cover_form_goal 2 4 [162] [208, 324, 580, 584, 2116, 2128])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 2 5 [] [162])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 2 4 [162] ([548, 552, 704, 832, 2096, 2368, 2592] ++ [196, 322, 328, 336, 592, 2564, 2576, 2624] ++ [200, 560, 578, 2068, 2084, 2240] ++ [208, 324, 580, 584, 2116, 2128])) := by
    apply (Classical.choose_spec (cover_form_goal 2 4 [162] ([548, 552, 704, 832, 2096, 2368, 2592] ++ [196, 322, 328, 336, 592, 2564, 2576, 2624] ++ [200, 560, 578, 2068, 2084, 2240] ++ [208, 324, 580, 584, 2116, 2128]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 2 4 [162] [548, 552, 704, 832, 2096, 2368, 2592])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 2 4 [162] [196, 322, 328, 336, 592, 2564, 2576, 2624])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 2 4 [162] [200, 560, 578, 2068, 2084, 2240])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 2 4 [162] [208, 324, 580, 584, 2116, 2128])).mp h4 m h4m ht
  have certified := from_cover_form_goal 2 4 [162] ([548, 552, 704, 832, 2096, 2368, 2592] ++ [196, 322, 328, 336, 592, 2564, 2576, 2624] ++ [200, 560, 578, 2068, 2084, 2240] ++ [208, 324, 580, 584, 2116, 2128])
    [0, 0, 0, 4, 4, 4, 32, 32, 32, 0, 0, 0, 0, 16, 16, 16, 0, 0, 0, 0, 0, 0, 0, 32, 32, 32, 0, 32, 32, 32, 32, 32, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 32, 32, 0, 32, 32, 32, 0, 0, 0, 0, 0, 32, 32, 8, 8, 8, 8, 8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 2 5 [162])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1_H1_R1

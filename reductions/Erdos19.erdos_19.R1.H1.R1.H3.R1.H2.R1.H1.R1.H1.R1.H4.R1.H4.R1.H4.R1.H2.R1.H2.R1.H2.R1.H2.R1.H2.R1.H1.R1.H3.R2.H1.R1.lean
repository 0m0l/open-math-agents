import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 2 4 [44] [148, 208, 656, 672, 2128])
def H2 : Prop := Classical.choose (cover_form_goal 2 4 [44] [82, 146, 162, 644, 2096, 2116, 2208])
def H3 : Prop := Classical.choose (cover_form_goal 2 4 [44] [50, 84, 194, 196, 704, 2068, 2688])
def H4 : Prop := Classical.choose (cover_form_goal 2 4 [44] [176, 200, 642, 648, 2180, 2192, 2240])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 2 5 [] [44])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 2 4 [44] ([148, 208, 656, 672, 2128] ++ [82, 146, 162, 644, 2096, 2116, 2208] ++ [50, 84, 194, 196, 704, 2068, 2688] ++ [176, 200, 642, 648, 2180, 2192, 2240])) := by
    apply (Classical.choose_spec (cover_form_goal 2 4 [44] ([148, 208, 656, 672, 2128] ++ [82, 146, 162, 644, 2096, 2116, 2208] ++ [50, 84, 194, 196, 704, 2068, 2688] ++ [176, 200, 642, 648, 2180, 2192, 2240]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 2 4 [44] [148, 208, 656, 672, 2128])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 2 4 [44] [82, 146, 162, 644, 2096, 2116, 2208])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 2 4 [44] [50, 84, 194, 196, 704, 2068, 2688])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 2 4 [44] [176, 200, 642, 648, 2180, 2192, 2240])).mp h4 m h4m ht
  have certified := from_cover_form_goal 2 4 [44] ([148, 208, 656, 672, 2128] ++ [82, 146, 162, 644, 2096, 2116, 2208] ++ [50, 84, 194, 196, 704, 2068, 2688] ++ [176, 200, 642, 648, 2180, 2192, 2240])
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 16, 16, 16, 16, 16, 16, 16, 16, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 16, 16, 16, 16, 0, 4, 8, 8, 8, 8, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 2 5 [44])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H1_R1

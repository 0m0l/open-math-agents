import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1

def H1 : Prop := Classical.choose (cover_form_goal 2 5 [] [162])
def H2 : Prop := Classical.choose (cover_form_goal 2 5 [] [164])
def H3 : Prop := Classical.choose (cover_form_goal 2 5 [] [672])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2.H3 := by
  intro h1 h2 h3
  apply (Classical.choose_spec (cover_form_goal 2 5 [] [162, 164, 672])).mpr
  intro m hm ht
  have hparts : ([162, 164, 672] : List Nat).all (fun m => ([162] ++ [164] ++ [672]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m
  · exact (Classical.choose_spec (cover_form_goal 2 5 [] [162])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 2 5 [] [164])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 2 5 [] [672])).mp h3 m h3m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1

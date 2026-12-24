import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-! Split the outside-star prefix certificates by the next block. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

private noncomputable def Need : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec

set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem partition : ([592, 642, 648, 672, 704, 2128, 2240, 2564, 2576, 2688, 4108, 4114, 4144, 4176, 4226, 4232, 4256, 4288, 4610, 4612, 4616, 4624, 4736, 6148, 6160, 6272, 6656] : List Nat).all (fun m => (([642, 2240, 4114, 4232, 4616, 4610, 4736, 6272] : List Nat).contains m || (([648, 2688, 4108, 4144, 4176, 4612] : List Nat).contains m || (([672, 2576, 2564, 4288, 4624] : List Nat).contains m || ([704, 592, 2128, 4226, 4256, 6148, 6160, 6656] : List Nat).contains m)))) = true := by
  decide +kernel

def H1 : Prop := ∀ m ∈ [642, 2240, 4114, 4232, 4616, 4610, 4736, 6272], Need (0,[148, 324] ++ [m])

def H2 : Prop := ∀ m ∈ [648, 2688, 4108, 4144, 4176, 4612], Need (0,[148, 324] ++ [m])

def H3 : Prop := ∀ m ∈ [672, 2576, 2564, 4288, 4624], Need (0,[148, 324] ++ [m])

def H4 : Prop := ∀ m ∈ [704, 592, 2128, 4226, 4256, 6148, 6160, 6656], Need (0,[148, 324] ++ [m])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4

  intro selected hselected
  have he : selected = 324 := List.mem_singleton.mp hselected
  subst selected
  refine (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[148, 324])).mpr ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_children 0 [148, 324] ?_
  intro m hm
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_keys_cover [148, 324] [592, 642, 648, 672, 704, 2128, 2240, 2564, 2576, 2688, 4108, 4114, 4144, 4176, 4226, 4232, 4256, 4288, 4610, 4612, 4616, 4624, 4736, 6148, 6160, 6272, 6656] (by decide +kernel)] at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (0,[148, 324] ++ [m])).mp (h1 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (0,[148, 324] ++ [m])).mp (h2 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (0,[148, 324] ++ [m])).mp (h3 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (0,[148, 324] ++ [m])).mp (h4 m hr)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

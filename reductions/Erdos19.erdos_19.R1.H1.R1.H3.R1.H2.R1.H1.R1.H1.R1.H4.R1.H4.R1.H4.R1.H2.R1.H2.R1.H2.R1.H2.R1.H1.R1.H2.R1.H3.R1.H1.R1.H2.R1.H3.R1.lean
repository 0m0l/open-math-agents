import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-! Split the outside-star prefix certificates by the next block. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1

private noncomputable def Need : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec

set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem partition : ([1344, 2116, 2240, 2308, 2368, 2564, 2624, 2688, 3076, 3136, 3200, 3328, 4108, 4132, 4162, 4164, 4226, 4256, 4288, 4354, 4356, 4416, 4610, 4612, 4672, 4736, 5122, 5124, 5152, 5184, 5248, 5376, 6148, 6208, 6272, 6400, 6656, 7168] : List Nat).all (fun m => (([2116, 2624, 3200, 4108, 4356, 4416] : List Nat).contains m || (([2308, 2368, 3328, 4164, 4256, 4288, 4672] : List Nat).contains m || (([2564, 2240, 3136, 4132, 4354, 4612, 4736] : List Nat).contains m || ([1344, 3076, 2688, 4162, 4226, 4610, 5122, 5124, 5152, 5184, 5248, 5376, 6148, 6208, 6272, 6400, 6656, 7168] : List Nat).contains m)))) = true := by
  decide +kernel

def H1 : Prop := ∀ m ∈ [2116, 2624, 3200, 4108, 4356, 4416], Need (0,[148, 800] ++ [m])

def H2 : Prop := ∀ m ∈ [2308, 2368, 3328, 4164, 4256, 4288, 4672], Need (0,[148, 800] ++ [m])

def H3 : Prop := ∀ m ∈ [2564, 2240, 3136, 4132, 4354, 4612, 4736], Need (0,[148, 800] ++ [m])

def H4 : Prop := ∀ m ∈ [1344, 3076, 2688, 4162, 4226, 4610, 5122, 5124, 5152, 5184, 5248, 5376, 6148, 6208, 6272, 6400, 6656, 7168], Need (0,[148, 800] ++ [m])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4

  intro selected hselected
  have he : selected = 800 := List.mem_singleton.mp hselected
  subst selected
  refine (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[148, 800])).mpr ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_children 0 [148, 800] ?_
  intro m hm
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_keys_cover [148, 800] [1344, 2116, 2240, 2308, 2368, 2564, 2624, 2688, 3076, 3136, 3200, 3328, 4108, 4132, 4162, 4164, 4226, 4256, 4288, 4354, 4356, 4416, 4610, 4612, 4672, 4736, 5122, 5124, 5152, 5184, 5248, 5376, 6148, 6208, 6272, 6400, 6656, 7168] (by decide +kernel)] at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (0,[148, 800] ++ [m])).mp (h1 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (0,[148, 800] ++ [m])).mp (h2 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (0,[148, 800] ++ [m])).mp (h3 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (0,[148, 800] ++ [m])).mp (h4 m hr)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1

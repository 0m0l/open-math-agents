import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-! Split the outside-star prefix certificates by the next block. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

private noncomputable def Need : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec

set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem partition : ([324, 580, 642, 672, 704, 770, 772, 800, 832, 2116, 2240, 2308, 2368, 2564, 2624, 2688, 2816, 4108, 4132, 4162, 4164, 4226, 4256, 4288, 4354, 4356, 4384, 4416, 4610, 4612, 4640, 4672, 4736, 4864, 6148, 6208, 6272, 6400, 6656] : List Nat).all (fun m => (([642, 2116, 2624, 2816] : List Nat).contains m || (([770, 324, 800, 2688, 4108, 4132, 4162, 4164, 4288, 4356, 4384, 4610, 4612, 4640, 4672, 4736, 4864, 6148, 6208, 6272, 6400, 6656] : List Nat).contains m || (([580, 704, 2564, 2240, 2368] : List Nat).contains m || ([672, 772, 832, 2308, 4226, 4256, 4354, 4416] : List Nat).contains m)))) = true := by
  decide +kernel

def H1 : Prop := ∀ m ∈ [642, 2116, 2624, 2816], Need (1,[148] ++ [m])

def H2 : Prop := ∀ m ∈ [770, 324, 800, 2688, 4108, 4132, 4162, 4164, 4288, 4356, 4384, 4610, 4612, 4640, 4672, 4736, 4864, 6148, 6208, 6272, 6400, 6656], Need (1,[148] ++ [m])

def H3 : Prop := ∀ m ∈ [580, 704, 2564, 2240, 2368], Need (1,[148] ++ [m])

def H4 : Prop := ∀ m ∈ [672, 772, 832, 2308, 4226, 4256, 4354, 4416], Need (1,[148] ++ [m])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4

  intro selected hselected
  have he : selected = 148 := List.mem_singleton.mp hselected
  subst selected
  refine (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (2,[148])).mpr ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_children 1 [148] ?_
  intro m hm
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_keys_cover [148] [324, 580, 642, 672, 704, 770, 772, 800, 832, 2116, 2240, 2308, 2368, 2564, 2624, 2688, 2816, 4108, 4132, 4162, 4164, 4226, 4256, 4288, 4354, 4356, 4384, 4416, 4610, 4612, 4640, 4672, 4736, 4864, 6148, 6208, 6272, 6400, 6656] (by decide +kernel)] at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[148] ++ [m])).mp (h1 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[148] ++ [m])).mp (h2 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[148] ++ [m])).mp (h3 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[148] ++ [m])).mp (h4 m hr)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

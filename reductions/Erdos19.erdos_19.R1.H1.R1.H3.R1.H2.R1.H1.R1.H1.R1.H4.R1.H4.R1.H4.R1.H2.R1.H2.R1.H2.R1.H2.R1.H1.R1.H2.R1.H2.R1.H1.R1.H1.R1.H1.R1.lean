import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Split the outside-star prefix certificates by the next block. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

private noncomputable def Need : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec

set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem partition : ([194, 274, 276, 292, 322, 324, 328, 336, 530, 532, 548, 578, 580, 584, 592, 642, 704, 770, 772, 776, 784, 800, 832, 2068, 2116, 2128, 2240, 2308, 2320, 2368, 2564, 2576, 2624, 2688, 2816, 4114, 4116, 4132, 4162, 4164, 4168, 4176, 4226, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6208, 6272, 6400, 6656] : List Nat).all (fun m => (([530, 592, 322, 328, 800, 784, 2816, 2128, 4132, 4168, 4176, 4354, 4356, 4616, 4640] : List Nat).contains m || (([548, 642, 274, 770, 772, 832, 2688, 2116, 2320, 4368, 4612, 4624] : List Nat).contains m || (([532, 580, 292, 324, 776, 2564, 2576, 2068, 2368, 4116, 4226, 4162, 4360, 4416, 4736] : List Nat).contains m || ([578, 584, 704, 276, 336, 194, 2624, 2240, 2308, 4114, 4164, 4288, 4384, 4610, 4672, 4864, 6148, 6160, 6208, 6272, 6400, 6656] : List Nat).contains m)))) = true := by
  decide +kernel

def H1 : Prop := ∀ m ∈ [530, 592, 322, 328, 800, 784, 2816, 2128, 4132, 4168, 4176, 4354, 4356, 4616, 4640], Need (0,[140, 176] ++ [m])

def H2 : Prop := ∀ m ∈ [548, 642, 274, 770, 772, 832, 2688, 2116, 2320, 4368, 4612, 4624], Need (0,[140, 176] ++ [m])

def H3 : Prop := ∀ m ∈ [532, 580, 292, 324, 776, 2564, 2576, 2068, 2368, 4116, 4226, 4162, 4360, 4416, 4736], Need (0,[140, 176] ++ [m])

def H4 : Prop := ∀ m ∈ [578, 584, 704, 276, 336, 194, 2624, 2240, 2308, 4114, 4164, 4288, 4384, 4610, 4672, 4864, 6148, 6160, 6208, 6272, 6400, 6656], Need (0,[140, 176] ++ [m])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4

  intro selected hselected
  have he : selected = 176 := List.mem_singleton.mp hselected
  subst selected
  refine (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140, 176])).mpr ?_
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_children 0 [140, 176] ?_
  intro m hm
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_keys_cover [140, 176] [194, 274, 276, 292, 322, 324, 328, 336, 530, 532, 548, 578, 580, 584, 592, 642, 704, 770, 772, 776, 784, 800, 832, 2068, 2116, 2128, 2240, 2308, 2320, 2368, 2564, 2576, 2624, 2688, 2816, 4114, 4116, 4132, 4162, 4164, 4168, 4176, 4226, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6208, 6272, 6400, 6656] (by decide +kernel)] at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (0,[140, 176] ++ [m])).mp (h1 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (0,[140, 176] ++ [m])).mp (h2 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (0,[140, 176] ++ [m])).mp (h3 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (0,[140, 176] ++ [m])).mp (h4 m hr)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

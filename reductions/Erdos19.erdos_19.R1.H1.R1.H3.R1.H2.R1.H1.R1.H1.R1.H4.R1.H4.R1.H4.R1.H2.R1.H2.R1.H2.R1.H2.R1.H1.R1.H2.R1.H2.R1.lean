import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-! Split the outside-star prefix certificates by the next block. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

private noncomputable def Need : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec

set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem partition : ([146, 176, 208, 274, 276, 292, 304, 324, 328, 336, 530, 532, 548, 560, 580, 584, 592, 642, 656, 672, 704, 770, 772, 776, 784, 800, 832, 2068, 2116, 2128, 2192, 2240, 2308, 2320, 2368, 2564, 2576, 2624, 2688, 2816, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6208, 6272, 6400, 6656] : List Nat).all (fun m => (([176, 642, 672, 770, 584, 776, 800, 2240, 2128, 2308] : List Nat).contains m || (([208, 304, 324, 146, 548, 328, 832, 2192, 2688, 2816] : List Nat).contains m || (([532, 592, 276, 656, 274, 772, 2564, 2576, 2624, 2116, 2368, 4132, 4114, 4144, 4116, 4162, 4176, 4256, 4354, 4360, 4384, 4368, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6208, 6272, 6400, 6656] : List Nat).contains m || ([580, 560, 336, 704, 530, 292, 784, 2068, 2320, 4168, 4164, 4226, 4240, 4288, 4356, 4416] : List Nat).contains m)))) = true := by
  decide +kernel

def H1 : Prop := ∀ m ∈ [176, 642, 672, 770, 584, 776, 800, 2240, 2128, 2308], Need (1,[140] ++ [m])

def H2 : Prop := ∀ m ∈ [208, 304, 324, 146, 548, 328, 832, 2192, 2688, 2816], Need (1,[140] ++ [m])

def H3 : Prop := ∀ m ∈ [532, 592, 276, 656, 274, 772, 2564, 2576, 2624, 2116, 2368, 4132, 4114, 4144, 4116, 4162, 4176, 4256, 4354, 4360, 4384, 4368, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6208, 6272, 6400, 6656], Need (1,[140] ++ [m])

def H4 : Prop := ∀ m ∈ [580, 560, 336, 704, 530, 292, 784, 2068, 2320, 4168, 4164, 4226, 4240, 4288, 4356, 4416], Need (1,[140] ++ [m])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.range_of_paths (fun m => Nat.blt 84 m && Nat.ble m 140) ?_
  intro first hfirst
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.range_keys_cover (fun m => Nat.blt 84 m && Nat.ble m 140) [140] (by decide +kernel)] at hfirst
  have he : first = 140 := List.mem_singleton.mp hfirst
  subst first
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_of_children 1 [140] ?_
  intro m hm
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.path_keys_cover [140] [146, 176, 208, 274, 276, 292, 304, 324, 328, 336, 530, 532, 548, 560, 580, 584, 592, 642, 656, 672, 704, 770, 772, 776, 784, 800, 832, 2068, 2116, 2128, 2192, 2240, 2308, 2320, 2368, 2564, 2576, 2624, 2688, 2816, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6208, 6272, 6400, 6656] (by decide +kernel)] at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140] ++ [m])).mp (h1 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140] ++ [m])).mp (h2 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140] ++ [m])).mp (h3 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec (1,[140] ++ [m])).mp (h4 m hr)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

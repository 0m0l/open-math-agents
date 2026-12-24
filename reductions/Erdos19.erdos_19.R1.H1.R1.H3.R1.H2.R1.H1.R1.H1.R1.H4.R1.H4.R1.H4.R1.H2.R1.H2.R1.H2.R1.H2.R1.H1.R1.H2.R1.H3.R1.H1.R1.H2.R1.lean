import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

/-! Split the outside-star prefix certificates by the next block. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

private noncomputable def Need : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec

set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem partition : ([770, 324, 800, 2688, 4108, 4132, 4162, 4164, 4288, 4356, 4384, 4610, 4612, 4640, 4672, 4736, 4864, 6148, 6208, 6272, 6400, 6656] : List Nat).all (fun m => (([770] : List Nat).contains m || (([324] : List Nat).contains m || (([800] : List Nat).contains m || ([2688, 4108, 4132, 4162, 4164, 4288, 4356, 4384, 4610, 4612, 4640, 4672, 4736, 4864, 6148, 6208, 6272, 6400, 6656] : List Nat).contains m)))) = true := by
  decide +kernel

def H1 : Prop := ∀ m ∈ [770], Need (1,[148] ++ [m])

def H2 : Prop := ∀ m ∈ [324], Need (1,[148] ++ [m])

def H3 : Prop := ∀ m ∈ [800], Need (1,[148] ++ [m])

def H4 : Prop := ∀ m ∈ [2688, 4108, 4132, 4162, 4164, 4288, 4356, 4384, 4610, 4612, 4640, 4672, 4736, 4864, 6148, 6208, 6272, 6400, 6656], Need (1,[148] ++ [m])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([770, 324, 800, 2688, 4108, 4132, 4162, 4164, 4288, 4356, 4384, 4610, 4612, 4640, 4672, 4736, 4864, 6148, 6208, 6272, 6400, 6656] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1

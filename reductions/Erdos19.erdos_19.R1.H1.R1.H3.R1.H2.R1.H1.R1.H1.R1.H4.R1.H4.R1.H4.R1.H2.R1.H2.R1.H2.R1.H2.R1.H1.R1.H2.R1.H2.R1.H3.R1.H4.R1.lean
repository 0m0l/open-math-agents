import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-! Split the outside-star prefix certificates by the next block. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1

private noncomputable def Need : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec

set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem partition : ([656, 274, 4132, 4144, 4116, 4354, 4360, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6208, 6272, 6400, 6656] : List Nat).all (fun m => (([656] : List Nat).contains m || (([274] : List Nat).contains m || (([4132, 4354, 4360, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6208, 6272, 6400, 6656] : List Nat).contains m || ([4144, 4116] : List Nat).contains m)))) = true := by
  decide +kernel

def H1 : Prop := ∀ m ∈ [656], Need (1,[140] ++ [m])

def H2 : Prop := ∀ m ∈ [274], Need (1,[140] ++ [m])

def H3 : Prop := ∀ m ∈ [4132, 4354, 4360, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6208, 6272, 6400, 6656], Need (1,[140] ++ [m])

def H4 : Prop := ∀ m ∈ [4144, 4116], Need (1,[140] ++ [m])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([656, 274, 4132, 4144, 4116, 4354, 4360, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6208, 6272, 6400, 6656] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1

import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Split the outside-star prefix certificates by the next block. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1

private noncomputable def Need : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec

set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem partition : ([580, 560, 336, 704, 530, 292, 784, 2068, 2320, 4168, 4164, 4226, 4240, 4288, 4356, 4416] : List Nat).all (fun m => (([580, 2068, 2320, 4226, 4240, 4356, 4416] : List Nat).contains m || (([560, 784] : List Nat).contains m || (([336, 292] : List Nat).contains m || ([704, 530, 4168, 4164, 4288] : List Nat).contains m)))) = true := by
  decide +kernel

def H1 : Prop := ∀ m ∈ [580, 2068, 2320, 4226, 4240, 4356, 4416], Need (1,[140] ++ [m])

def H2 : Prop := ∀ m ∈ [560, 784], Need (1,[140] ++ [m])

def H3 : Prop := ∀ m ∈ [336, 292], Need (1,[140] ++ [m])

def H4 : Prop := ∀ m ∈ [704, 530, 4168, 4164, 4288], Need (1,[140] ++ [m])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([580, 560, 336, 704, 530, 292, 784, 2068, 2320, 4168, 4164, 4226, 4240, 4288, 4356, 4416] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1

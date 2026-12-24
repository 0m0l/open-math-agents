import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Split the outside-star prefix certificates by the next block. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

private noncomputable def Need : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.prefix_path_spec

set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem partition : ([208, 304, 324, 146, 548, 328, 832, 2192, 2688, 2816] : List Nat).all (fun m => (([208, 2192, 2816] : List Nat).contains m || (([304, 832] : List Nat).contains m || (([324, 328] : List Nat).contains m || ([146, 548, 2688] : List Nat).contains m)))) = true := by
  decide +kernel

def H1 : Prop := ∀ m ∈ [208, 2192, 2816], Need (1,[140] ++ [m])

def H2 : Prop := ∀ m ∈ [304, 832], Need (1,[140] ++ [m])

def H3 : Prop := ∀ m ∈ [324, 328], Need (1,[140] ++ [m])

def H4 : Prop := ∀ m ∈ [146, 548, 2688], Need (1,[140] ++ [m])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([208, 304, 324, 146, 548, 328, 832, 2192, 2688, 2816] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

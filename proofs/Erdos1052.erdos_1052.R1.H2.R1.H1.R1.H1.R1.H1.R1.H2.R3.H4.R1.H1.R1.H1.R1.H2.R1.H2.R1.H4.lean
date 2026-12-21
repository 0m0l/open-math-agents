import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-! A certificate for the level-45 branch starting at 103. Its two successors
are 113 and 127. Each has one successor, and neither level-43 state has any.
For each state we give the cutoffs, rate and costs explicitly. Lean checks the
rational inequalities and enumerates the finite exponent and subset ranges. -/
namespace UnitaryCertificate

private def states : List (ℕ × ℕ × ℕ × ℕ × Finset ℕ) :=
  [(45, 103, 2, 134217728, {19, 31, 43, 103}),
   (44, 113, 1, 268435456, {31, 43, 103, 113}),
   (43, 127, 1, 34359738368, {31, 43, 103, 113, 127}),
   (44, 127, 2, 17179869184, {19, 31, 43, 103, 127}),
   (43, 151, 2, 137438953472, {31, 43, 103, 127, 151})]

private def witness (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  (l,b,c,D,X) ∈ states

private instance (l b c D : ℕ) (X : Finset ℕ) : Decidable (witness l b c D X) :=
  inferInstanceAs (Decidable ((l,b,c,D,X) ∈ states))

end UnitaryCertificate

open UnitaryCertificate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  refine ⟨witness, by decide +kernel, ?_, ?_⟩
  · intro b c D X h
    simp [witness, states] at h
  · intro l b c D X h
    simp only [witness, states, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨hl, rfl, rfl, rfl, rfl⟩
      | ⟨hl, rfl, rfl, rfl, rfl⟩
      | ⟨hl, rfl, rfl, rfl, rfl⟩
      | ⟨hl, rfl, rfl, rfl, rfl⟩
      | ⟨hl, rfl, rfl, rfl, rfl⟩
    · obtain rfl : l = 44 := by omega
      refine Or.inr ⟨128, 1189, 13, 
        (fun f => if f = 19 then 1/75 else if f = 31 then 1/495 else if f = 43 then 1/594 else 1/411), 1/95, ?_⟩
      repeat' apply And.intro
      all_goals try dsimp only [witness]
      all_goals decide +kernel
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨128, 1240, 13, 
        (fun f => if f = 31 then 1/495 else if f = 103 then 1/411 else 2/1239), 1/95, ?_⟩
      repeat' apply And.intro
      all_goals try dsimp only [witness]
      all_goals decide +kernel
    · obtain rfl : l = 42 := by omega
      refine Or.inr ⟨128, 1797, 13, 
        (fun f => if f = 31 then 1/495 else if f = 103 then 1/411 else 1/898), 1/95, ?_⟩
      repeat' apply And.intro
      all_goals try dsimp only [witness]
      all_goals decide +kernel
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨152, 1614, 13, 
        (fun f => if f = 19 then 1/303 else if f = 31 then 1/495 else if f = 103 then 1/411 else 2/1613), 1/95, ?_⟩
      repeat' apply And.intro
      all_goals try dsimp only [witness]
      all_goals decide +kernel
    · obtain rfl : l = 42 := by omega
      refine Or.inr ⟨152, 1921, 13, 
        (fun f => if f = 31 then 1/495 else if f = 103 then 1/411 else 1/960), 1/95, ?_⟩
      repeat' apply And.intro
      all_goals try dsimp only [witness]
      all_goals decide +kernel

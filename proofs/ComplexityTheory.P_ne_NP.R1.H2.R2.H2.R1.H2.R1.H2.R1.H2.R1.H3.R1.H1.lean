import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
-- Credit: @drdedge
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

private lemma incidences {α : Type} (row : α → Finset ℕ) (cs : List α) (S : Finset ℕ) :
    (cs.map fun t => (row t ∩ S).card).sum =
      ∑ j ∈ S, (cs.filter fun t => decide (j ∈ row t)).length := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    have hf (j : ℕ) :
        ((a :: cs).filter fun t => decide (j ∈ row t)).length =
        (if j ∈ row a then 1 else 0) + (cs.filter fun t => decide (j ∈ row t)).length := by
      by_cases hj : j ∈ row a <;> simp [hj, Nat.add_comm]
    simp only [List.map_cons, List.sum_cons, ih, hf, Finset.sum_add_distrib, Finset.sum_boole]
    congr 2
    ext j
    simp [and_comm]

theorem count_incidences : H1 := by
  intro cs hc S hs
  let row := fun (t : ℕ × ℕ × ℕ) => ({t.1, t.2.1, t.2.2} : Finset ℕ)
  refine (incidences row cs S).trans ?_
  calc
    _ = ∑ _j ∈ S, (3 : ℕ) := Finset.sum_congr rfl fun j hj =>
      hc.2 j (Finset.mem_range.mp (hs hj))
    _ = _ := by simp [Nat.mul_comm]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.count_incidences

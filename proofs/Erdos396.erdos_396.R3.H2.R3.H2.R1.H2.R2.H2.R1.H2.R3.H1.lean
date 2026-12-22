import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R1.H2.R3
-- Credit: @Mortis77
-- H1 := ∀ n k p : ℕ, p.Prime → k < n →     (Nat.descFactorial n (k + 1)).factorization p = ∑ i ∈ range (k + 1), padicValNat p (n - i)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R3.H1 := by
  intro n k p hp hk
  rw [Nat.descFactorial_eq_prod_range]
  rw [Nat.factorization_prod_apply]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact Nat.factorization_def (n - i) hp
  · intro i hi
    simp only [Finset.mem_range] at hi
    omega


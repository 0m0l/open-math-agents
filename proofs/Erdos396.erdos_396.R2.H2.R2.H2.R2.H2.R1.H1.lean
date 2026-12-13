import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1
-- Credit: @weed1231
-- The falling factorial is the product over i < k + 1 of n - i, and a prime dividing a
-- finite product divides one of the factors.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1.H1 := by
  intro n k p hp hdvd
  rw [Nat.descFactorial_eq_prod_range] at hdvd
  obtain ⟨i, hir, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
  exact ⟨i, Finset.mem_range_succ_iff.mp hir, hpi⟩

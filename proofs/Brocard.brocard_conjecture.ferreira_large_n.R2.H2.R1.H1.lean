import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R1

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R1.H1 := by
  unfold OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R1.H1
  rw [Filter.eventually_atTop]
  refine ⟨2, fun p hp2 _ hq h3 => ?_⟩
  exfalso
  have hdvd : 3 ∣ p + 2 := by omega
  have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hdvd
  omega

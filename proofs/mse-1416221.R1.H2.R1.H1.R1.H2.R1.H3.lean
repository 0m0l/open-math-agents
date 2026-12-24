import OMAReductions.R_mse_1416221_R1_H2_R1_H1_R1_H2_R1

/-!
Proof of `mse-1416221.R1.H2.R1.H1.R1.H2.R1.H3`:
Vacuously true since the only even prime is `2`, contradicting `2 < q`.
-/

theorem OMA.solution : OMA.R_mse_1416221_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro q heven hq h2lt
  have h2 : 2 ∣ q := even_iff_two_dvd.1 heven
  have hq2 : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h2
  omega

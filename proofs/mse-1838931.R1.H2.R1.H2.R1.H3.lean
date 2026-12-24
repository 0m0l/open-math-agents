import OMAReductions.R_mse_1838931_R1_H2_R1_H2_R1

/-!
Proof of `mse-1838931.R1.H2.R1.H2.R1.H3`:
Vacuously true since the only even prime is `2`, contradicting `5 < p`.
-/

theorem OMA.solution : OMA.R_mse_1838931_R1_H2_R1_H2_R1.H3 := by
  intro p heven hp h5lt
  have h2 : 2 ∣ p := even_iff_two_dvd.1 heven
  have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
  omega

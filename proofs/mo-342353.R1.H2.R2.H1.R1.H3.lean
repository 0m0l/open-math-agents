import OMAReductions.R_mo_342353_R1_H2_R2_H1_R1

/-!
Proof of `mo-342353.R1.H2.R2.H1.R1.H3`:
Vacuously true since the only even prime is `2`, contradicting `8193 < p`.
-/

theorem OMA.solution : OMA.R_mo_342353_R1_H2_R2_H1_R1.H3 := by
  intro p heven hp h8193
  have h2 : 2 ∣ p := even_iff_two_dvd.1 heven
  have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
  omega

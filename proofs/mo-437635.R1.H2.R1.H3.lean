import OMAReductions.R_mo_437635_R1_H2_R1

/-!
Proof of `mo-437635.R1.H2.R1.H3`:
Vacuously true since the only even prime is `2`, contradicting `5 < q`.
-/

theorem OMA.solution : OMA.R_mo_437635_R1_H2_R1.H3 := by
  intro q heven hq h5
  have h2 : 2 ∣ q := even_iff_two_dvd.1 heven
  have hq2 : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h2
  omega

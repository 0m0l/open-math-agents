import OMAReductions.R_oeis_a002385_R2_H2_R1_H2_R1

/-!
Proof of `oeis-a002385.R2.H2.R1.H2.R1.H1`:
Vacuously true since every palindromic prime is prime, and the only even prime is `2`, contradicting `100 ≤ p`.
-/

theorem OMA.solution : OMA.R_oeis_a002385_R2_H2_R1_H2_R1.H1 := by
  intro p heven h100 hp
  have h2 : 2 ∣ p := even_iff_two_dvd.1 heven
  have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.1).1 h2
  omega

import OMAReductions.R_oeis_a000166_R1_H2_R1_H3_R2_H1_R1

/-!
Proof of `oeis-a000166.R1.H2.R1.H3.R2.H1.R1.H3`:
The only even prime is `p = 2`, for which `numDerangements 1 = 0`, contradicting
`(-1)^1 * 0 ≡ 1 [ZMOD 2]`.
-/

theorem OMA.solution : OMA.R_oeis_a000166_R1_H2_R1_H3_R2_H1_R1.H3 := by
  intro p heven hp _ hmod
  have h2 : 2 ∣ p := even_iff_two_dvd.1 heven
  have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
  subst hp2
  simp [numDerangements, Int.ModEq] at hmod

import OMAReductions.R_oeis_a000926_R1_H2_R1_H4_R1_H1_R1

/-!
Proof of `oeis-a000926.R1.H2.R1.H4.R1.H1.R1.H2`:
Vacuously true since `Odd n` and `10000 < n` imply `n + 1` is an even integer greater than `2`, hence not prime.
-/

theorem OMA.solution : OMA.R_oeis_a000926_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro n hodd h10000 hp
  have h2 : 2 ∣ n + 1 := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k + 1, by omega⟩
  have hp2 : 2 = n + 1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
  omega

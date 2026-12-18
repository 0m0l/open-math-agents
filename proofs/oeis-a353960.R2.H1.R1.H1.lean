import OMAReductions.R_oeis_a353960_R2_H1_R1

/-!
Step oeis-a353960.R2.H1.R1.H1. A prime `p` has exactly two divisors, so `10 < p / 2` forces
`22 ≤ p`. In particular `p` does not divide `8`, so `8` and `p` are coprime. Then `x = 8 * p`
has `4 * 2 = 8` divisors by multiplicativity of the divisor count, and `8 * p / 8 = p`.
-/

theorem OMA.solution : OMA.R_oeis_a353960_R2_H1_R1.H1 := by
  intro p hp hq
  have hcard : p.divisors.card = 2 := by
    rw [hp.divisors]
    exact Finset.card_pair hp.one_lt.ne
  rw [hcard] at hq
  have hcop : Nat.Coprime 8 p := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have h8 : (8 : ℕ).divisors.card = 4 := by decide
  refine ⟨8 * p, by omega, ?_⟩
  rw [Nat.Coprime.card_divisors_mul hcop, hcard, h8]
  omega

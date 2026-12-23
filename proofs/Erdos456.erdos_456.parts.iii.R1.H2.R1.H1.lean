import OMAReductions.R_Erdos456_erdos_456_parts_iii_R1_H2_R1

/-! Totient witnesses for the prime divisors of `8 * l` in a Dickson triple. -/

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_iii_R1_H2_R1.H1 := by
  intro l hl hl_ge hp _ r hr hdvd
  have r_cases : r = 2 ∨ r = l := by
    rcases hr.dvd_mul.mp hdvd with h8 | hl'
    · have hpwd : r ∣ 2 ^ 3 := h8
      have h2 : r ∣ 2 := hr.dvd_of_dvd_pow hpwd
      exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hr.ne_one)
    · exact Or.inr ((Nat.dvd_prime hl).mp hl' |>.resolve_left hr.ne_one)
  rcases r_cases with hr2 | hrl
  · subst r
    refine ⟨3 * (2 * l + 1), by omega, by omega, ?_⟩
    have hcop : Nat.Coprime 3 (2 * l + 1) :=
      (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, show Nat.totient 3 = 2 by decide]
    exact dvd_of_eq (by omega)
  · subst r
    refine ⟨16, by decide, by omega, ?_⟩
    rw [Nat.mul_div_cancel _ (by omega : 0 < l), show Nat.totient 16 = 8 by decide]

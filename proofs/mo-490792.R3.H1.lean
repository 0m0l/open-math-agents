import OMAReductions.R_mo_490792_R3

-- Credit: @bigdegenenergy

/-- For odd `n` coprime to `7`, the sum has `7` as a proper divisor. -/
theorem OMA.solution : OMA.R_mo_490792_R3.H1 := by
  intro n hn hOdd hn7
  have hPrime : Nat.Prime 7 := by decide
  have hCoprime : n.Coprime 7 := (hPrime.coprime_iff_not_dvd.mpr hn7).symm
  have hFermat : n ^ 6 ≡ 1 [MOD 7] :=
    Nat.ModEq.pow_card_sub_one_eq_one hPrime hCoprime
  have hOddDvd : 7 ∣ 1 + 6 ^ n := by
    simpa using (hOdd.nat_add_dvd_pow_add_pow (x := 1) (y := 6))
  have hDvd : 7 ∣ n ^ 6 + 6 ^ n :=
    Nat.modEq_zero_iff_dvd.mp ((hFermat.add_right (6 ^ n)).trans hOddDvd.modEq_zero_nat)
  have hBound : (6 : ℕ) ^ 2 ≤ 6 ^ n := pow_le_pow_right' (by decide) (by omega)
  have hProper : 7 < n ^ 6 + 6 ^ n := by
    norm_num at hBound
    omega
  exact Nat.not_prime_of_dvd_of_lt hDvd (by decide) hProper

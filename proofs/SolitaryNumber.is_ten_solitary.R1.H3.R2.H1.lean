import OMAReductions.R_SolitaryNumber_is_ten_solitary_R1_H3_R2

/-! Three prime divisors excluded by monotonicity of the abundancy index. -/

-- Step SolitaryNumber.is_ten_solitary.R1.H3.R2.H1: hypothesis H1 of reduction SolitaryNumber.is_ten_solitary.R1.H3.R2
-- Credit: @DTitovAI

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R2.H1 := by
  intro n hn hbound
  have excluded (p : ℕ) (hp : (9 : ℚ) / 5 < Nat.abundancyIndex (225 * p)) : ¬ p ∣ n := by
    intro hdiv
    have hle := Nat.abundancyIndex_le_of_dvd (Nat.mul_ne_zero (by decide) hn.ne')
      (Nat.mul_dvd_mul_left 225 hdiv)
    exact (not_lt_of_ge hbound) (hp.trans_le hle)
  have h3 : Nat.Coprime 3 n :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (excluded 3 (by decide +kernel))
  have h5 : Nat.Coprime 5 n :=
    (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (excluded 5 (by decide +kernel))
  have h13 : Nat.Coprime 13 n :=
    (show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr (excluded 13 (by decide +kernel))
  exact (h3.mul_left h5).mul_left h13

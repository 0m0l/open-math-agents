import OMAReductions.R_oeis_a281789_R1

/- The two small cube roots differ by an even positive integer.
The resulting comparison with the next root of the same parity
is sharp precisely at the end of the displacement range. -/

theorem OMA.solution : OMA.R_oeis_a281789_R1.H1 := by
  intro t h a b c hp ap eq bound sum diff
  have large : 2 ≤ t := by
    by_contra! e
    interval_cases t <;> norm_num at eq <;> omega
  have id : a^3 + 3*t^4*h + h^3 = (t^2)^3 + 3*t^2*h^2 := by
    rw [show t^4=(t^2)^2 by ring, ← eq]
    ring
  have step : c^3 = b^3 + 6*t^2*h^2 + 2 := by
    nlinarith only [id, sum, diff]
  have lt : b < c := by
    by_contra! ge
    have := Nat.pow_le_pow_left ge 3
    omega
  have sep : b + 2 ≤ c := by
    by_contra! bad
    have e : c = b+1 := by omega
    rw [e] at step
    have clash : 3*(b^2+b) = 6*(t^2*h^2)+1 := by nlinarith only [step]
    omega
  have sq : (b+1)^2 ≤ (t*h)^2 := by
    nlinarith only [step, Nat.pow_le_pow_left sep 3]
  have root : b+1 ≤ t*h := by
    by_contra! bad
    nlinarith [Nat.pow_le_pow_left (show t*h+1 ≤ b+1 by omega) 2]
  obtain ⟨z, hz⟩ := Nat.exists_eq_succ_of_ne_zero (show t*h ≠ 0 by positivity)
  have compare : b^3 + 3*(t*h)^2 + 1 ≤ (t*h)^3 + 3*(t*h) := by
    rw [hz]
    nlinarith only [Nat.pow_le_pow_left (show b ≤ z by omega) 3]
  have final : h^2 = 3*t := by
    by_contra! ne
    have small : h^2 < 3*t := by omega
    have bigger : 1 < t^3 := by nlinarith [Nat.pow_le_pow_left large 3]
    have strict : h^2 * t^3 + 3*t < 3*t*t^3 + h^2 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t^3 ≠ 0)
      rw [hk]
      nlinarith only [Nat.mul_lt_mul_of_pos_right small (show 0<k by omega)]
    nlinarith only [Nat.mul_lt_mul_of_pos_right strict hp, id, sum, compare]
  have dvd : 3 ∣ h^2 := ⟨t, final⟩
  obtain ⟨u, hu⟩ := (by decide : Nat.Prime 3).dvd_of_dvd_pow dvd
  rw [hu] at final
  exact ⟨u, by omega, by nlinarith⟩

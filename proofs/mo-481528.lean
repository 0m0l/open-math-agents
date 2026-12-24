import OMAStatements.S_mo_481528
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

-- Credit: ＠zanperko (Žan Perko), shorter proof

open PowerSeries OMA.S_mo_481528 Nat in
theorem OMA.solution : type_of% @OMA.S_mo_481528.main := by
  intro A h B e n
  have d : ∀ n, coeff n B = coeff (n + 1) A * (n + 1) := coeff_derivative A
  clear_value B
  have b : constantCoeff B = 1 := by simpa [h] using congrArg constantCoeff e
  obtain ⟨W, w⟩ := X_dvd_iff.2 (by simp [b, h] : constantCoeff (B - A) = 0)
  set Z := B⁻¹ * W
  have u : B * Z = W := by rw [← mul_assoc, MvPowerSeries.mul_inv_cancel _ (ne_of_eq_of_ne b one_ne_zero), one_mul]
  have z : Z = 1 + X * Z + X * Z ^ 2 := by
    have : X * B ^ 2 * (Z - 1 - X * Z - X * Z ^ 2) = 0 := by linear_combination e + (A - X * B * Z - X * B) * (X * u - w)
    simp [X_ne_zero, sub_eq_zero] at this; linear_combination this.resolve_left fun h => by simp [h] at b
  have k : ∀ n q, (R n q : ℚ) = n ! * coeff n (B * Z ^ q) := by
    intro n; induction n with
    | zero => simp [R.eq_1, b, (by simpa using congrArg constantCoeff z : constantCoeff Z = 1)]
    | succ n ih => intro q; induction q with
      | zero =>
        have := congrArg (coeff (n + 1)) w
        simp [coeff_succ_X_mul, d, ← u] at this
        rw [R]; push_cast; rw [ih, ih, factorial_succ]; push_cast
        simp [d]; linear_combination -(n ! * (n + 1) : ℚ) * this
      | succ q iq =>
        have := congrArg (coeff (n + 1)) (by linear_combination B * Z ^ q * z : B * Z ^ (q + 1) = B * Z ^ q + X * (B * Z ^ (q + 1) + B * Z ^ (q + 2)))
        rw [R]; push_cast; rw [iq, ih, ih, factorial_succ]; push_cast
        simp [coeff_succ_X_mul] at this; rw [this]; ring
  rw [k, pow_zero, mul_one, d, factorial_succ]; push_cast; ring

import OMAStatements.S_mo_200811
import Mathlib

/-!
Markov's inequality: m * P(m ≤ Z) ≤ E[Z] for the nonnegative integrable Z, then divide by m > 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_200811.main := by
  intro Ω _ μ _ Z hZ m hm
  have h := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (MeasureTheory.ae_of_all μ (fun ω => (Nat.cast_nonneg (Z ω) : (0 : ℝ) ≤ Z ω))) hZ m
  rw [le_div_iff₀ hm, mul_comm]
  exact h

import OMAStatements.S_mo_84019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84019.main := by
  intro x hx y
  have hs0 : 0 ≤ x ^ 2 - 1 := by nlinarith
  set s := Real.sqrt (x ^ 2 - 1) with hs
  have hss : s ^ 2 = x ^ 2 - 1 := Real.sq_sqrt hs0
  have hsn : 0 ≤ s := Real.sqrt_nonneg _
  have hpos : 0 < x + s := by linarith
  have hge : 1 ≤ x + s := by linarith
  have hinv : (x + s)⁻¹ = x - s := by
    exact inv_eq_of_mul_eq_one_right (by nlinarith)
  constructor
  · rintro rfl
    refine ⟨Real.log_nonneg hge, ?_⟩
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hpos, hinv]; ring
  · rintro ⟨hy, hc⟩
    have hsh : Real.sinh y = s := by
      have h1 : Real.sinh y ^ 2 = s ^ 2 := by
        rw [hss, ← hc]; have := Real.cosh_sq y; linarith
      have h2 : 0 ≤ Real.sinh y := Real.sinh_nonneg_iff.mpr hy
      exact (pow_left_inj₀ h2 hsn two_ne_zero).mp h1
    rw [← hc, ← hsh, Real.cosh_add_sinh, Real.log_exp]

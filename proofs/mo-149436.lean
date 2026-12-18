import OMAStatements.S_mo_149436
import Mathlib

open OMA.S_mo_149436


theorem OMA.solution : type_of% @OMA.S_mo_149436.main := by
  intro f
  have hf : ∀ x, HasDerivAt f (-6 * x * Real.exp (-x^2)) x := by
    intro x
    have := (((hasDerivAt_pow 2 x).neg).exp).const_mul 3
    exact this.congr_deriv (by simp only [Pi.neg_apply, Nat.cast_ofNat, show (2:ℕ)-1 = 1 from rfl, pow_one]; ring)
  have df : deriv f = fun x => -6 * x * Real.exp (-x^2) := funext fun x => (hf x).deriv
  have hg : HasDerivAt (fun x : ℝ => -6 * x * Real.exp (-x^2)) (-6) 0 := by
    have := ((hasDerivAt_id' (0:ℝ)).const_mul (-6)).mul (((hasDerivAt_pow 2 (0:ℝ)).neg).exp)
    exact this.congr_deriv (by simp)
  have f0 : f 0 = 3 := by simp [f]
  refine ⟨f0, fun x => ?_, ?_⟩
  · have := Real.exp_le_exp.mpr (neg_nonpos.mpr (sq_nonneg x))
    rw [Real.exp_zero] at this
    simp only [f]
    linarith
  · rw [df, hg.deriv, f0]
    norm_num

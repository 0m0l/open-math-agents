import OMAStatements.S_mo_397027
import Mathlib
open Real

theorem OMA.solution : type_of% @OMA.S_mo_397027.main := by
  intro N hN x hx
  refine ⟨fun l t _ => t * exp l, ?_, ?_, ?_, ?_, ?_⟩
  · intro l t z hz
    simpa using (hasDerivAt_id t).mul_const (exp l)
  · intro l t z hz
    exact hasDerivAt_const z _
  · simp
  · simp
  · rintro ⟨b, hb⟩
    have h := hb (b - 1)
    simp at h
    have hp : (0 : ℝ) < N := by exact_mod_cast hN
    have hs : exp (b - 1) < exp b := exp_lt_exp.mpr (by linarith)
    have hsq : exp (b - 1)^2 < exp b^2 := by nlinarith [exp_pos (b - 1), exp_pos b, sq_nonneg (exp b - exp (b - 1))]
    exact (not_le_of_gt (mul_lt_mul_of_pos_left hsq hp)) h

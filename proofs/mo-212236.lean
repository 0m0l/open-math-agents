import OMAStatements.S_mo_212236
import Mathlib

/-!
Homogeneity with t = 0 gives f 0 = 0. Concavity at the midpoint of x and -x
gives (f x + f (-x)) / 2 ≤ f 0 = 0, and both values are nonnegative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_212236.main := by
  intro E _ _ f hc hn hh x
  have h0 : f 0 = 0 := by
    have := hh 0 le_rfl x
    rwa [zero_smul, zero_mul] at this
  have h1 := hc.2 (Set.mem_univ x) (Set.mem_univ (-x)) (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  rw [smul_neg, add_neg_cancel, h0, smul_eq_mul, smul_eq_mul] at h1
  linarith [hn x, hn (-x)]

import OMAStatements.S_mo_410564

open Pointwise

/-! The equal-set counterexample realizes the obstruction identified by Gabe Conant. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410564.main) := by
  intro h
  let A : Finset ℤ := {0, 1, 3}
  have hle := h ℤ A A (by decide) (by decide)
  have hc : A.card = 3 := by decide
  rw [Finset.union_idempotent, show (A - A).card = 7 by decide, show (A + A).card = 6 by decide, hc] at hle
  have hs : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 * 3 by norm_num, Real.sqrt_mul_self (by norm_num)]
  norm_num [hs] at hle
  exact (not_le_of_gt (Real.log_lt_log (by norm_num) (by norm_num))) hle

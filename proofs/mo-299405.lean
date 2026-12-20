import OMAStatements.S_mo_299405
import Mathlib

private lemma log_density (y : ℝ) : Real.log (OMA.S_mo_299405.density y) = -y^2/2 - Real.log (Real.sqrt (2*Real.pi)) := by
  rw [OMA.S_mo_299405.density, Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp]

theorem OMA.solution : type_of% @OMA.S_mo_299405.main := by
  intro n x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, log_density, Nat.cast_succ]
    ring

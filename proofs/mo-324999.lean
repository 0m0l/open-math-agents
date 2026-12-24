import OMAStatements.S_mo_324999
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_324999

theorem OMA.solution : type_of% @OMA.S_mo_324999.main := by
  intro f _ hs i hi
  have hreflect (n : ℕ) :
      (fun s : ℝ => iteratedDeriv n f (2 - s)) =
        (fun s : ℝ => (-1 : ℝ) ^ n * iteratedDeriv n f s) := by
    induction n with
    | zero =>
      funext s
      simpa only [iteratedDeriv_zero, pow_zero, one_mul] using hs s
    | succ n ih =>
      funext s
      have hd := congrArg (fun g : ℝ → ℝ => deriv g s) ih
      change deriv (fun t => iteratedDeriv n f (2 - t)) s =
        deriv (fun t => (-1 : ℝ) ^ n * iteratedDeriv n f t) s at hd
      rw [deriv_comp_const_sub, deriv_const_mul_field] at hd
      rw [iteratedDeriv_succ, pow_succ, mul_neg_one, neg_mul]
      simpa only [neg_neg] using congrArg (fun z : ℝ => -z) hd
  have h := congrFun (hreflect i) 1
  change iteratedDeriv i f (2 - 1) = (-1 : ℝ) ^ i * iteratedDeriv i f 1 at h
  rw [show (2 : ℝ) - 1 = 1 by norm_num, hi.neg_one_pow, neg_one_mul] at h
  linarith

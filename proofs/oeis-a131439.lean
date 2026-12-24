import OMAStatements.S_oeis_a131439
open OMA.S_oeis_a131439
open fwdDiff

theorem itm (m : ℕ) : (fwdDiff 1)^[m + 2] input = fun k : ℕ => ((k : ℤ) + 7 + 2 * m) * 2 ^ (k + 1) := by
  induction m with
  | zero => funext k; simp [fwdDiff, input]; ring
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, Function.iterate_succ_apply', ih]
    funext k
    simp [fwdDiff]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a131439.main := by
  refine ⟨by decide, by decide, fun k => ?_⟩
  have := congrFun (itm k) 0
  rw [fwdDiff_iter_eq_sum_shift] at this
  simp [OMA.S_oeis_a131439.sequence] at *
  linarith

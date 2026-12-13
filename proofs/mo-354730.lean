import OMAStatements.S_mo_354730
import Mathlib

/-!
Elementary facts on t ↦ exp(-t): value 1 at 0, the semigroup law from exp_add, the derivative
by the chain rule, and 0 < exp(-t) < 1 for t > 0 since -t < 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_354730.main := by
  refine ⟨by simp, fun s t => by rw [neg_add, Real.exp_add], fun t => ?_,
    fun t ht => ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩⟩
  have h := (hasDerivAt_neg' t).exp
  rwa [mul_neg_one] at h

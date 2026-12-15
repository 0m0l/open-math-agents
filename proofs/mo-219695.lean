import OMAStatements.S_mo_219695
import Mathlib

/-!
The intermediate image lies in a closed ball of radius the operator norm.
Its image under the second map is compact and contains the closure.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219695.main := by
  constructor
  · intro Z Y _ _ _ _ _ B
    have h := (isCompact_closedBall (0 : Z) 1).image B.continuous
    exact ⟨h, h.closure⟩
  · intro X Z Y _ _ _ _ _ _ _ T A B h
    subst T
    apply ((isCompact_closedBall (0 : Z) ‖A‖).image B.continuous).of_isClosed_subset
      isClosed_closure
    apply closure_minimal _ ((isCompact_closedBall (0 : Z) ‖A‖).image B.continuous).isClosed
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨A x, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact (A.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)

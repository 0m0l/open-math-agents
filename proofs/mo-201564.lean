import OMAStatements.S_mo_201564
import Mathlib

/-!
Since x > 1 the powers x^n are unbounded: pick n with 1 - M < x^n. Then
n + 1 is nonzero and x^(n+1) ≥ x^n, so 1 - x^(n+1) < M.
-/

theorem OMA.solution : type_of% @OMA.S_mo_201564.main := by
  intro x hx M
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 - M) hx
  refine ⟨n + 1, n.succ_ne_zero, ?_⟩
  have h : x ^ n ≤ x ^ (n + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg (by linarith) n) hx.le
  rw [pow_zero]
  linarith

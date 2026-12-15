import OMAStatements.S_mo_304404
import Mathlib

/-!
The constant mode is killed. On positive modes the two powers are reciprocal and the exponential integrates to the reciprocal rate.
-/

open OMA.S_mo_304404 in
theorem OMA.solution : type_of% @OMA.S_mo_304404.main := by
  intro l a ha h0 hl
  have hn : a / 2 ≠ 0 := by positivity
  unfold spectralFracLap spectralGreen
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have e : (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) = fun _ => 0 := h (by
      funext k
      by_cases hk : k = 0
      · simp [hk, h0, Real.zero_rpow hn]
      · simp [hk])
    have he := congrFun e 0
    norm_num at he
  · intro c hc
    constructor <;> funext k <;> by_cases hk : k = 0
    · simp [hk, hc]
    · have hp := hl k (Nat.pos_of_ne_zero hk)
      rw [if_neg hk, Real.rpow_neg hp.le, ← mul_assoc, mul_inv_cancel₀
        (Real.rpow_pos_of_pos hp _).ne', one_mul]
    · simp [hk, hc]
    · have hp := hl k (Nat.pos_of_ne_zero hk)
      rw [if_neg hk, Real.rpow_neg hp.le, ← mul_assoc, inv_mul_cancel₀
        (Real.rpow_pos_of_pos hp _).ne', one_mul]
  · intro k hk
    have hp := hl k hk
    rw [integral_exp_mul_Ioi (neg_neg_of_pos (Real.rpow_pos_of_pos hp _)), Real.rpow_neg hp.le]
    simp

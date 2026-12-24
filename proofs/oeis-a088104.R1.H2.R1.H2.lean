import OMAReductions.R_oeis_a088104_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev

-- Adapted to the smaller constant and the positive prime index.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8690e791f79bbe0383c1ed9409c1a44fc93ba806/reductions/oeis-a374916.R1.lean#L630-L653 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a088104_R1_H2_R1.H2 := by
  intro n hn
  let k := n - 1
  let x := 100 * k ^ 2
  have hkNat : 1 ≤ k := by dsimp [k]; omega
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hkNat
  have hkSq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (zero_le_one.trans hk)]
  have hx : (x : ℝ) = 100 * (k : ℝ) ^ 2 := by simp [x]
  have hxOne : (1 : ℝ) < x := by rw [hx]; linarith
  have hlog : Real.log x ≤ 20 * k := by
    rw [show (x : ℝ) = (10 * (k : ℝ)) ^ 2 by rw [hx]; ring, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show 0 < 10 * (k : ℝ) by linarith)]
  have hlogSucc : Real.log ((x : ℝ) + 1) ≤ 1 + 20 * k := by
    have h := Real.log_le_log (by linarith : 0 < (x : ℝ) + 1)
      (by linarith : (x : ℝ) + 1 ≤ 2 * x)
    rw [Real.log_mul (by norm_num) (by linarith : (x : ℝ) ≠ 0)] at h
    linarith [Real.log_two_lt_d9]
  have hcount : (k : ℝ) < Nat.primeCounting x := by
    refine lt_of_lt_of_le ?_ (Chebyshev.pi_ge x)
    apply (lt_div_iff₀ (Real.log_pos hxOne)).mpr
    have hhalf : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hmain := mul_lt_mul_of_pos_left hhalf (zero_lt_one.trans hxOne)
    have herr := mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hk)
    nlinarith [hx]
  have hindex : k < Nat.count Nat.Prime (x + 1) := by exact_mod_cast hcount
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hindex)

import OMAStatements.S_mo_161728

-- Credit: @vavo (#215072).
-- Source: https://mathoverflow.net/questions/161728
-- See also Jeff Schenker's answer https://mathoverflow.net/a/168530.
-- Retains @AkiRA-COM-FP's stochastic-matrix estimate from PR #15115,
-- head 27a71bad362f5cfe30b8ef37e7c736fae4d386b9. The existing entry bound
-- now gives the norm bound directly, followed by the scalar squeeze theorem.

open Matrix Finset Filter
open scoped Topology BigOperators Norms.Elementwise

open OMA.S_mo_161728

private theorem bound_pow_difference {d : ℕ} {A B : RealMatrix d} (hA : RowStochastic A)
    (hB : RowStochastic B) {δ : ℝ}
    (hAB : ∀ i j, |A i j - B i j| ≤ δ) (k : ℕ) :
    ∀ i j, |(A ^ k - B ^ k) i j| ≤ (k : ℝ) * d * δ := by
  induction k with
  | zero => intro i j; simp
  | succ k ih =>
    intro i j
    have he : A ^ (k + 1) - B ^ (k + 1) =
        A * (A ^ k - B ^ k) + (A - B) * B ^ k := by
      rw [pow_succ', pow_succ', mul_sub, sub_mul, sub_add_sub_cancel]
    have hPow := pow_mem (mem_rowStochastic_iff_sum.mpr hB) k
    rw [he, Matrix.add_apply, mul_apply, mul_apply, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    -- The first sum averages the previous error. Each summand of the second is bounded by δ.
    calc
      _ ≤ ∑ r, (A i r * ((k : ℝ) * d * δ) + δ) := by
        refine sum_le_sum fun r _ => (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hA.1 i r),
          abs_of_nonneg (nonneg_of_mem_rowStochastic hPow), Matrix.sub_apply A B]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih r j) (hA.1 i r))
          ((mul_le_of_le_one_right (abs_nonneg _) (le_one_of_mem_rowStochastic hPow)).trans
            (hAB i r))
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, hA.2]
        simp [nsmul_eq_mul, add_mul]

theorem OMA.solution : type_of% @OMA.S_mo_161728.main := by
  intro d α hα hα' M seq hM hSeq hRate
  have hBound : Tendsto (fun n : ℕ => (n : ℝ) * d * α ^ n) atTop (𝓝 0) := by
    simpa [mul_right_comm] using
      (tendsto_self_mul_const_pow_of_lt_one hα.le hα').mul_const (d : ℝ)
  apply squeeze_zero (fun _ => norm_nonneg _) _ hBound
  intro n
  have hEntry : ∀ i j, |seq n i j - M i j| ≤ α ^ n := by
    simpa [Real.norm_eq_abs] using (norm_le_iff (pow_nonneg hα.le n)).mp (hRate n)
  apply (norm_le_iff (by positivity)).mpr
  simpa only [Real.norm_eq_abs] using bound_pow_difference (hSeq n) hM hEntry n

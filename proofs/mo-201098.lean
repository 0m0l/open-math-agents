import OMAStatements.S_mo_201098
import Mathlib

open OMA.S_mo_201098 in
theorem OMA.solution : type_of% @OMA.S_mo_201098.main := by
  have hf : ∀ y : ℝ, 0 < y → y < 1 → f (y ^ 2) = y - f y := by
    intro y hy0 hy1
    have hs : Summable (fun k : ℕ => (-1 : ℝ) ^ k * y ^ ((2 : ℕ) ^ k)) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => y ^ k)
        (summable_geometric_of_lt_one hy0.le hy1) ?_
      intro k
      show ‖(-1 : ℝ) ^ k * y ^ ((2 : ℕ) ^ k)‖ ≤ y ^ k
      have h1 : ‖(-1 : ℝ) ^ k * y ^ ((2 : ℕ) ^ k)‖ = y ^ ((2 : ℕ) ^ k) := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg hy0.le _)]
      rw [h1]
      exact pow_le_pow_of_le_one hy0.le hy1.le k.lt_two_pow_self.le
    have e : ∀ k : ℕ, (-1 : ℝ) ^ (k + 1) * y ^ ((2 : ℕ) ^ (k + 1))
        = -((-1 : ℝ) ^ k * (y ^ 2) ^ ((2 : ℕ) ^ k)) := by
      intro k
      rw [pow_succ' 2 k, pow_mul]
      ring
    unfold f
    rw [hs.tsum_eq_zero_add]
    simp only [e]
    rw [tsum_neg]
    simp only [pow_zero, pow_one, one_mul]
    ring
  have hg : ∀ y : ℝ, 0 < y → g (y ^ 2) = y - g y := by
    intro y hy0
    have hsum : ∀ L : ℝ, Summable (fun j : ℕ => L ^ j / ((j.factorial : ℝ) * (1 + 2 ^ j))) := by
      intro L
      refine Summable.of_norm_bounded (g := fun j : ℕ => |L| ^ j / (j.factorial : ℝ))
        (Real.summable_pow_div_factorial |L|) ?_
      intro j
      show ‖L ^ j / ((j.factorial : ℝ) * (1 + 2 ^ j))‖ ≤ |L| ^ j / (j.factorial : ℝ)
      have hpos : (0 : ℝ) < (j.factorial : ℝ) * (1 + 2 ^ j) := by positivity
      have hfac : (0 : ℝ) < (j.factorial : ℝ) := by positivity
      rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
      refine div_le_div_of_nonneg_left (by positivity) hfac ?_
      have h2 : (1 : ℝ) ≤ 1 + 2 ^ j := by
        have : (0 : ℝ) ≤ 2 ^ j := by positivity
        linarith
      exact le_mul_of_one_le_right hfac.le h2
    have hlog : Real.log (y ^ 2) = 2 * Real.log y := by
      rw [Real.log_pow]
      norm_num
    have hadd := (hsum (2 * Real.log y)).tsum_add (hsum (Real.log y))
    have e : ∀ j : ℕ, (2 * Real.log y) ^ j / ((j.factorial : ℝ) * (1 + 2 ^ j))
        + Real.log y ^ j / ((j.factorial : ℝ) * (1 + 2 ^ j))
        = Real.log y ^ j / (j.factorial : ℝ) := by
      intro j
      have h1 : (j.factorial : ℝ) ≠ 0 := by positivity
      have h2 : (1 + 2 ^ j : ℝ) ≠ 0 := by positivity
      rw [mul_pow, ← add_div, div_eq_div_iff (mul_ne_zero h1 h2) h1]
      ring
    have h1 := (NormedSpace.expSeries_div_hasSum_exp (Real.log y)).tsum_eq
    have h2 := congrFun Real.exp_eq_exp_ℝ (Real.log y)
    simp only [e] at hadd
    rw [h1, ← h2, Real.exp_log hy0] at hadd
    unfold g
    rw [hlog]
    linarith [hadd]
  have key : ∀ y : ℝ, 0 < y → y < 1 → d (y ^ 2) = -d y := by
    intro y hy0 hy1
    unfold d
    rw [hf y hy0 hy1, hg y hy0]
    ring
  intro x₀ h0 h1 h
  show d (x₀ ^ ((2 : ℝ) ^ (h + 2))) = d (x₀ ^ ((2 : ℝ) ^ h))
  have hy0 : 0 < x₀ ^ ((2 : ℝ) ^ h) := Real.rpow_pos_of_pos h0 _
  have hy1 : x₀ ^ ((2 : ℝ) ^ h) < 1 :=
    Real.rpow_lt_one h0.le h1 (Real.rpow_pos_of_pos two_pos h)
  have h2 : (2 : ℝ) ^ (h + 2) = (2 : ℝ) ^ h * ((4 : ℕ) : ℝ) := by
    rw [Real.rpow_add two_pos, Real.rpow_two]
    norm_num
  have hy4 : x₀ ^ ((2 : ℝ) ^ (h + 2)) = (x₀ ^ ((2 : ℝ) ^ h)) ^ (4 : ℕ) := by
    rw [h2, Real.rpow_mul h0.le, Real.rpow_natCast]
  have hsq0 : 0 < (x₀ ^ ((2 : ℝ) ^ h)) ^ 2 := by positivity
  have hsq1 : (x₀ ^ ((2 : ℝ) ^ h)) ^ 2 < 1 := by nlinarith [mul_pos hy0 hy0]
  have e4 : (x₀ ^ ((2 : ℝ) ^ h)) ^ (4 : ℕ) = ((x₀ ^ ((2 : ℝ) ^ h)) ^ 2) ^ 2 := by ring
  rw [hy4, e4, key _ hsq0 hsq1, key _ hy0 hy1]
  ring

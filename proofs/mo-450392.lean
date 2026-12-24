import OMAStatements.S_mo_450392

open Finset OMA.S_mo_450392

-- Credit: @ivillar, original proof PR #13206.
-- Alternative remainder argument: @sashaMSU.

-- With t = sqrt(n²+h) - n, the error from the chord, scaled by 2n+1,
-- is exactly t*(1-t). This bounds both sides of the sum at once.
theorem OMA.solution : type_of% @OMA.S_mo_450392.main := by
  intro n _
  let count := 2 * n + 2
  let scale : ℝ := 2 * n + 1
  let t (h : ℕ) := Real.sqrt ((n : ℝ) ^ 2 + h) - n
  have offset_bounds (h : ℕ) (hh : h ∈ range count) : 0 ≤ t h ∧ t h ≤ 1 := by
    have hu : (h : ℝ) ≤ 2 * n + 1 := by
      exact_mod_cast (show h ≤ 2 * n + 1 by simpa [count, Nat.lt_succ_iff] using hh)
    dsimp [t]
    constructor
    · exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (Nat.cast_nonneg h)))
    · have h' : Real.sqrt ((n : ℝ) ^ 2 + h) ≤ n + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      linarith
  have scaled_term (h : ℕ) : scale * Real.sqrt ((n : ℝ) ^ 2 + h) =
      scale * n + h + t h * (1 - t h) := by
    dsimp [scale, t]
    nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) ^ 2 + h by positivity)]
  have error_nonneg := sum_nonneg (s := range count) (f := fun h => t h * (1 - t h))
    (fun h hh => mul_nonneg (offset_bounds h hh).1 (sub_nonneg.mpr (offset_bounds h hh).2))
  have error_upper := sum_le_sum (s := range count)
    (fun h _ => show t h * (1 - t h) ≤ (1 : ℝ) / 4 by nlinarith [sq_nonneg (t h - 1 / 2)])
  have gauss_nat := Finset.sum_range_id_mul_two count
  rw [show count - 1 = 2 * n + 1 by simp [count]] at gauss_nat
  have gauss : (∑ h ∈ range count, (h : ℝ)) * 2 = count * (2 * (n : ℝ) + 1) := by
    simpa using congrArg (Nat.cast (R := ℝ)) gauss_nat
  have total := Finset.sum_congr (s₁ := range count) rfl (fun h _ => scaled_term h)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at total
  simp only [sum_const, card_range, nsmul_eq_mul] at total error_upper
  rw [Nat.floor_eq_iff (sum_nonneg fun _ _ => Real.sqrt_nonneg _)]
  rw [hexagonal, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  push_cast
  change _ ≤ ∑ h ∈ range count, _ ∧ (∑ h ∈ range count, _) < _
  have scale_pos : 0 < scale := by dsimp [scale]; positivity
  have term_count : (count : ℝ) = 2 * n + 2 := by simp [count]
  rw [term_count] at gauss total error_upper
  constructor
  · apply (mul_le_mul_iff_right₀ scale_pos).mp
    dsimp [scale] at *
    nlinarith only [gauss, total, error_nonneg]
  · apply (mul_lt_mul_iff_right₀ scale_pos).mp
    dsimp [scale] at *
    nlinarith only [gauss, total, error_upper, Nat.cast_nonneg (α := ℝ) n]

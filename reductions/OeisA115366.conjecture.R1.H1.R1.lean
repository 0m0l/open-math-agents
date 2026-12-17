import OMAReductions.R_OeisA115366_conjecture_R1

-- Reduction OeisA115366.conjecture.R1.H1.R1 of step OeisA115366.conjecture.R1.H1
-- Credit: @Alewawa

/-! The decadal increments control the quadratic prime count by telescoping. -/

namespace OMA.R_OeisA115366_conjecture_R1_H1_R1

open Filter Asymptotics OeisA115366

private noncomputable def decimalScale (n : ℕ) : ℝ :=
  (10 : ℝ) ^ n / ((n : ℝ) + 1)

/-- The quadratic prime counts in successive decades have a limiting density
relative to the increments of the reference scale. -/
def H1 : Prop :=
  ∃ C : ℝ, Tendsto
    (fun n : ℕ => ((a (n + 1) : ℝ) - (a n : ℝ)) /
      (decimalScale (n + 1) - decimalScale n))
    atTop (nhds C)

/-- The prime number theorem along powers of ten, with the same reference scale. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ => (Nat.primeCounting' (10 ^ n) : ℝ) / decimalScale n)
    atTop (nhds (Real.log 10)⁻¹)

private theorem decimalScale_pos (n : ℕ) : 0 < decimalScale n := by
  unfold decimalScale
  positivity

private theorem decimalScale_step (n : ℕ) : 2 * decimalScale n ≤ decimalScale (n + 1) := by
  simp only [decimalScale, Nat.cast_add, Nat.cast_one, pow_succ, ← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hn : (0 : ℝ) ≤ n := by positivity
  have h : 2 * ((n : ℝ) + 1 + 1) ≤ 10 * ((n : ℝ) + 1) := by linarith
  convert mul_le_mul_of_nonneg_left h (show 0 ≤ (10 : ℝ) ^ n by positivity) using 1 <;> ring

private theorem decimalScale_tendsto : Tendsto decimalScale atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  intro n
  induction n with
  | zero => norm_num [decimalScale]
  | succ n ih =>
    rw [pow_succ, mul_comm]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (decimalScale_step n)

theorem main : H1 → H2 → OMA.R_OeisA115366_conjecture_R1.H1 := by
  rintro ⟨C, hC⟩ hPrimes
  let residual : ℕ → ℝ := fun n => (a n : ℝ) - C * decimalScale n
  let increment : ℕ → ℝ := fun n => decimalScale (n + 1) - decimalScale n
  have hInc (n : ℕ) : 0 < increment n := by
    change 0 < decimalScale (n + 1) - decimalScale n
    linarith [decimalScale_pos n, decimalScale_step n]
  have hError : (fun n => residual (n + 1) - residual n) =o[atTop] increment := by
    apply isLittleO_of_tendsto (fun n hn => ((hInc n).ne' hn).elim)
    apply (tendsto_sub_nhds_zero_iff.mpr hC).congr
    intro n
    change ((a (n + 1) : ℝ) - (a n : ℝ)) / increment n - C =
      (residual (n + 1) - residual n) / increment n
    field_simp [(hInc n).ne']
    dsimp [residual, increment]
    ring
  have hScaleShift : Tendsto (fun n => decimalScale n - decimalScale 0) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-decimalScale 0) decimalScale_tendsto
  have hSum : (fun n => residual n - residual 0) =o[atTop]
      (fun n => decimalScale n - decimalScale 0) := by
    simpa only [increment, Finset.sum_range_sub] using
      hError.sum_range (fun n => (hInc n).le)
        (by simpa only [increment, Finset.sum_range_sub] using hScaleShift)
  have hConst (c : ℝ) : (fun _ : ℕ => c) =o[atTop] decimalScale :=
    isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp decimalScale_tendsto))
  have hShift : (fun n => decimalScale n - decimalScale 0) =O[atTop] decimalScale :=
    (isBigO_refl decimalScale atTop).sub (hConst (decimalScale 0)).isBigO
  have hResidual : residual =o[atTop] decimalScale := by
    simpa only [sub_add_cancel] using
      (hSum.trans_isBigO hShift).add (hConst (residual 0))
  have hNumerator : Tendsto (fun n => (a n : ℝ) / decimalScale n) atTop (nhds C) := by
    apply tendsto_sub_nhds_zero_iff.mp
    apply hResidual.tendsto_div_nhds_zero.congr
    intro n
    dsimp [residual]
    rw [sub_div, mul_div_cancel_right₀ _ (decimalScale_pos n).ne']
  have hLog : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hRatio := hNumerator.div hPrimes (inv_ne_zero hLog)
  refine ⟨C / (Real.log 10)⁻¹, hRatio.congr ?_⟩
  intro n
  exact div_div_div_cancel_right₀ (decimalScale_pos n).ne' _ _

end OMA.R_OeisA115366_conjecture_R1_H1_R1

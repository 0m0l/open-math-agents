import OMAStatements.S_mo_293635

/-!
# Proof of the finite-measure L¹–L² Cauchy-Schwarz inequality

Since `|f x| ≤ 1 + (f x)^2`, `|f|` is integrable on the finite measure space `(Ω, μ)`.
Integrating `0 ≤ (t * |f x| - 1)^2 = t^2 * (f x)^2 - 2 * t * |f x| + 1` for arbitrary `t : ℝ`
gives `0 ≤ t^2 * A - 2 * t * B + M`, whence `B^2 ≤ M * A` and `B ≤ √M * √A`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_293635.main := by
  intro Ω _ μ _ f hmeas hf2
  have h1_int : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have habs_int : Integrable (fun x => |f x|) μ := by
    refine Integrable.mono' (h1_int.add hf2) hmeas.norm (Filter.Eventually.of_forall fun x => ?_)
    have hsq : 0 ≤ (1 - |f x|) ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, abs_abs]
    change |f x| ≤ 1 + (f x) ^ 2
    nlinarith [sq_abs (f x)]
  set A : ℝ := ∫ x, (f x) ^ 2 ∂μ
  set B : ℝ := ∫ x, |f x| ∂μ
  set M : ℝ := μ.real Set.univ
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg (f x)
  have hB : 0 ≤ B := integral_nonneg fun x => abs_nonneg (f x)
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + M := by
    intro t
    have hnn : 0 ≤ ∫ x, (t ^ 2 * (f x) ^ 2 - 2 * t * |f x| + 1) ∂μ := by
      refine integral_nonneg fun x => ?_
      change 0 ≤ t ^ 2 * (f x) ^ 2 - 2 * t * |f x| + 1
      have hsq : 0 ≤ (t * |f x| - 1) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (f x)]
    have h1 : Integrable (fun x => t ^ 2 * (f x) ^ 2) μ := hf2.const_mul (t ^ 2)
    have h2 : Integrable (fun x => 2 * t * |f x|) μ := habs_int.const_mul (2 * t)
    have h12 : Integrable (fun x => t ^ 2 * (f x) ^ 2 - 2 * t * |f x|) μ := h1.sub h2
    rw [integral_add h12 h1_int, integral_sub h1 h2,
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, mul_one] at hnn
    exact hnn
  have hBsq : B ^ 2 ≤ M * A := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hB0 : B = 0 := by
        by_contra hBne
        have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hBne)
        have hq := hquad ((M + 1) / (2 * B))
        rw [← hA0, mul_zero, zero_sub] at hq
        have hmul : 2 * ((M + 1) / (2 * B)) * B = M + 1 := by
          field_simp [ne_of_gt hBpos]
        linarith
      rw [hB0, ← hA0]
      norm_num
    · have hq := hquad (B / A)
      have hA_ne : A ≠ 0 := ne_of_gt hApos
      have hEq : (B / A) ^ 2 * A - 2 * (B / A) * B + M = M - B ^ 2 / A := by
        field_simp [hA_ne]
        ring
      rw [hEq] at hq
      have hdiv : B ^ 2 / A ≤ M := by linarith
      exact (div_le_iff₀ hApos).mp hdiv
  rw [← Real.sqrt_mul hM A]
  exact Real.le_sqrt_of_sq_le hBsq

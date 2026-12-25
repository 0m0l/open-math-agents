import OMAStatements.S_mo_260689

open OMA.S_mo_260689
open Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_260689.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · norm_num [wolpertPath]
  · intro t ht
    have hp : 0 < t + 1 := by linarith
    exact ⟨div_nonneg (by linarith) hp.le, (div_lt_one hp).2 (by linarith)⟩
  · intro x hx y hy hxy
    change 1 ≤ x at hx
    change 1 ≤ y at hy
    unfold wolpertPath
    apply (div_lt_div_iff₀ (by linarith : 0 < x + 1) (by linarith : 0 < y + 1)).2
    nlinarith
  · intro t ht
    have ht' : t + 1 ≠ 0 := by linarith
    have heq : (1 * (t + 1) - (t - 1) * 1) / (t + 1) ^ 2 = 2 / (t + 1) ^ 2 := by ring
    rw [← heq]
    exact ((hasDerivAt_id t).sub_const 1).div ((hasDerivAt_id t).add_const 1) ht'
  · have h : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_id
    have hlim : Tendsto (fun t : ℝ => 1 - 2 * (t + 1)⁻¹) atTop (nhds (1 - 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h))
    simp only [mul_zero, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hn : t + 1 ≠ 0 := by linarith
    unfold wolpertPath
    field_simp
    <;> ring
  · intro R hR
    have hp (t : ℝ) (ht : t ∈ uIcc 1 R) : 0 < t := by
      rw [uIcc_of_le hR] at ht
      linarith [ht.1]
    have hlog (t : ℝ) (ht : t ∈ uIcc 1 R) :
        HasDerivAt (fun x : ℝ => Real.log x / 2) (1 / (2 * t)) t := by
      have hn := (hp t ht).ne'
      have heq : t⁻¹ / 2 = 1 / (2 * t) := by field_simp
      rw [← heq]
      exact (Real.hasDerivAt_log hn).div_const 2
    have hrpow (t : ℝ) (ht : t ∈ uIcc 1 R) :
        HasDerivAt (fun x : ℝ => -2 * x ^ (-(1 / 2 : ℝ))) (t ^ (-(3 / 2 : ℝ))) t := by
      have hn := (hp t ht).ne'
      have heq : -2 * (-(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1)) = t ^ (-(3 / 2 : ℝ)) := by
        rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
        ring
      rw [← heq]
      exact (Real.hasDerivAt_rpow_const (Or.inl hn)).const_mul (-2)
    have hintlog := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog
      (by
        apply ContinuousOn.intervalIntegrable
        exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          (fun t ht => mul_ne_zero (by norm_num) (hp t ht).ne'))
    have hintrpow := intervalIntegral.integral_eq_sub_of_hasDerivAt hrpow
      (by
        apply ContinuousOn.intervalIntegrable
        exact continuousOn_id.rpow_const (fun t ht => Or.inl (hp t ht).ne'))
    rw [Real.log_one, zero_div, sub_zero] at hintlog
    rw [Real.one_rpow] at hintrpow
    refine ⟨hintlog, ?_, ?_⟩
    · rw [hintrpow]
      ring
    · rw [hintrpow]
      have : 0 < R ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
      linarith
  · intro a b ha hab
    have hp (y : ℝ) (hy : y ∈ uIcc a b) : 1 < y := by
      rw [uIcc_of_le hab] at hy
      exact ha.trans_le hy.1
    have hd (y : ℝ) (hy : y ∈ uIcc a b) :
        HasDerivAt (fun t : ℝ => -(Real.log t)⁻¹)
          (y * (Real.log y) ^ 2)⁻¹ y := by
      have hy0 : 0 < y := by linarith [hp y hy]
      have hl := (Real.log_pos (hp y hy)).ne'
      have heq : -(-y⁻¹ / (Real.log y) ^ 2) = (y * (Real.log y) ^ 2)⁻¹ := by
        field_simp [hy0.ne', hl]
      rw [← heq]
      exact ((Real.hasDerivAt_log hy0.ne').inv hl).neg
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by
        apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.inv₀
        · exact continuousOn_id.mul ((Real.continuousOn_log.mono
            (fun y hy => show y ≠ 0 by linarith [hp y hy])).pow 2)
        · intro y hy
          exact mul_ne_zero (by linarith [hp y hy]) (pow_ne_zero _ (Real.log_pos (hp y hy)).ne'))
    have hs : -(Real.log b)⁻¹ - -(Real.log a)⁻¹ = (Real.log a)⁻¹ - (Real.log b)⁻¹ := by ring
    rw [hs] at hi
    exact ⟨hi, hi ▸ sub_lt_self _ (inv_pos.mpr (Real.log_pos (ha.trans_le hab)))⟩
  · intro m w μ φ hw
    let u (i : Fin m) := Real.sqrt (w i) * ‖μ i‖
    let v (i : Fin m) := Real.sqrt (w i) * ‖φ i‖
    have hs (i : Fin m) : Real.sqrt (w i) ^ 2 = w i := Real.sq_sqrt (hw i).le
    have ha : ∑ i, u i ^ 2 = ∑ i, w i * ‖μ i‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [u]
      rw [mul_pow, hs]
    have hb : ∑ i, v i ^ 2 = ∑ i, w i * ‖φ i‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [v]
      rw [mul_pow, hs]
    have hnorm : ‖∑ i, (w i : ℂ) * μ i * star (φ i)‖ ≤ ∑ i, u i * v i := by
      calc
        _ ≤ ∑ i, ‖(w i : ℂ) * μ i * star (φ i)‖ := norm_sum_le _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw i)]
          change w i * ‖μ i‖ * ‖φ i‖ = _
          rw [← hs i]
          dsimp [u, v]
          ring
    have hcs : (∑ i, u i * v i) ^ 2 ≤ (∑ i, u i ^ 2) * (∑ i, v i ^ 2) := by
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    rw [ha, hb] at hcs
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs
    refine ⟨hsq, ?_⟩
    intro _
    have hA : 0 ≤ ∑ i, w i * ‖μ i‖ ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
    have hB : 0 ≤ ∑ i, w i * ‖φ i‖ ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
    by_cases hz : (∑ i, w i * ‖φ i‖ ^ 2) = 0
    · rw [hz, Real.sqrt_zero, div_zero]
      exact Real.sqrt_nonneg _
    · apply (div_le_iff₀ (Real.sqrt_pos.2 (lt_of_le_of_ne hB (Ne.symm hz)))).2
      have hh := mul_nonneg (Real.sqrt_nonneg (∑ i, w i * ‖μ i‖ ^ 2))
        (Real.sqrt_nonneg (∑ i, w i * ‖φ i‖ ^ 2))
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hh
      rwa [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]

import OMAStatements.S_mo_207984

namespace OMA.SincProof

open OMA.S_mo_207984
open scoped BigOperators

private theorem formula (c x y : ℝ) :
    sincKernel c x y =
      if x = y then 2 * c / Real.pi
      else Real.sin (2 * c * (x - y)) / (Real.pi * (x - y)) := by
  by_cases h : x = y
  · subst y
    simp [sincKernel, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have hd : x - y ≠ 0 := sub_ne_zero.mpr h
    have hk : 2 * (x - y) ≠ 0 := mul_ne_zero (by norm_num) hd
    rw [if_neg h, sincKernel]
    have he (t : ℝ) : 2 * t * (x - y) = t * (2 * (x - y)) := by ring
    simp only [he]
    rw [intervalIntegral.integral_comp_mul_right Real.cos hk, integral_cos]
    rw [neg_mul, Real.sin_neg, ← he]
    simp only [smul_eq_mul]
    field_simp [Real.pi_ne_zero, hd]
    ring

private theorem symmetric (c x y : ℝ) :
    sincKernel c x y = sincKernel c y x := by
  unfold sincKernel
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change Real.cos (2 * t * (x - y)) = Real.cos (2 * t * (y - x))
  rw [show 2 * t * (x - y) = -(2 * t * (y - x)) by ring, Real.cos_neg]

private theorem bounded (c x y : ℝ) (hc : 0 < c) :
    |sincKernel c x y| ≤ 2 * c / Real.pi := by
  have hb : |∫ t in (-c)..c, Real.cos (2 * t * (x - y))| ≤ 2 * c := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ c - -c by linarith),
      one_mul, sub_neg_eq_add, abs_of_nonneg (add_nonneg hc.le hc.le), two_mul]
      using (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -c) (b := c) (C := 1) (f := fun t => Real.cos (2 * t * (x - y)))
        (fun t _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (2 * t * (x - y))))
  rw [sincKernel, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  calc
    _ ≤ (1 / Real.pi) * (2 * c) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

private theorem sum_integral {ι : Type*} [Fintype ι] (a b : ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    (∑ i, ∫ t in a..b, f i t) = ∫ t in a..b, ∑ i, f i t := by
  symm
  exact intervalIntegral.integral_finsetSum (fun i _ => (hf i).intervalIntegrable _ _)

private theorem positive (c : ℝ) (hc : 0 < c) (n : ℕ) (x w : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, w i * w j * sincKernel c (x i) (x j) := by
  let f (i j : Fin n) (t : ℝ) := w i * w j / Real.pi * Real.cos (2 * t * (x i - x j))
  have hf (i j : Fin n) : Continuous (f i j) := by
    unfold f
    fun_prop
  have he (i j : Fin n) :
      w i * w j * sincKernel c (x i) (x j) = ∫ t in (-c)..c, f i j t := by
    rw [show (∫ t in (-c)..c, f i j t) = (w i * w j / Real.pi) *
      ∫ t in (-c)..c, Real.cos (2 * t * (x i - x j)) from
      intervalIntegral.integral_const_mul _ _]
    unfold sincKernel
    ring
  simp_rw [he, sum_integral (-c) c (f _) (hf _)]
  rw [sum_integral (-c) c (fun i t => ∑ j, f i j t) (fun i => by fun_prop)]
  apply intervalIntegral.integral_nonneg_of_forall (by linarith)
  intro t
  let a (i : Fin n) := w i * Real.cos (2 * t * x i)
  let b (i : Fin n) := w i * Real.sin (2 * t * x i)
  have hp (i j : Fin n) :
      f i j t = (1 / Real.pi) * (a i * a j + b i * b j) := by
    dsimp [f, a, b]
    rw [mul_sub, Real.cos_sub]
    ring
  simp_rw [hp, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_nonneg (by positivity) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

end OMA.SincProof

theorem OMA.solution : type_of% @OMA.S_mo_207984.main := by
  intro c hc
  exact ⟨OMA.SincProof.formula c, OMA.SincProof.symmetric c,
    fun x y => OMA.SincProof.bounded c x y hc, OMA.SincProof.positive c hc⟩

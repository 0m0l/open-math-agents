import OMAStatements.S_arxiv_2001_09892

open OMA.S_arxiv_2001_09892
open Set MeasureTheory intervalIntegral

private theorem aux_integral (s b c : ℝ) (hs : s < 1) (hb : 1 ≤ b) :
    IntervalIntegrable (fun t : ℝ => t * (t ^ 2 - c) ^ (-s)) volume 1 b ∧
    (∫ t in (1 : ℝ)..b, t * (t ^ 2 - c) ^ (-s)) =
      ((b ^ 2 - c) ^ (1-s) - (1-c) ^ (1-s)) / (2*(1-s)) := by
  have hc : ContinuousOn (fun t : ℝ => t ^ 2 - c) (uIcc 1 b) :=
    ((continuous_id.pow 2).sub continuous_const).continuousOn
  have hd : ∀ t ∈ Ioo (min 1 b) (max 1 b),
      HasDerivAt (fun t : ℝ => t ^ 2 - c) (2*t) t := by
    intro t ht
    simpa using (hasDerivAt_pow 2 t).sub_const c
  have hn : ∀ t ∈ Ioo (min 1 b) (max 1 b), 0 ≤ 2*t := by
    intro t ht
    rw [min_eq_left hb] at ht
    linarith [ht.1]
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (-s)) volume (1^2-c) (b^2-c) :=
    intervalIntegrable_rpow' (by linarith)
  have hcomp := (integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := fun t : ℝ => t ^ (-s)) hc hd hn).2 hi
  have heq : (fun t : ℝ => t * (t^2-c)^(-s)) =
      (fun t : ℝ => (1/2 : ℝ) * (((fun u : ℝ => u ^ (-s)) ∘
        (fun u : ℝ => u^2-c)) t * (2*t))) := by
    funext t
    simp only [Function.comp_apply]
    ring
  constructor
  · rw [heq]
    exact hcomp.const_mul _
  · rw [heq, intervalIntegral.integral_const_mul,
      integral_comp_mul_deriv_of_deriv_nonneg hc hd hn, integral_rpow (Or.inl (by linarith : -1 < -s))]
    norm_num only [one_pow]
    rw [show -s+1 = 1-s by ring]
    field_simp [show 1-s ≠ 0 by linarith] <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_09892.main := by
  intro s r hs hs1 hr hr1
  have hb : 1 ≤ 1/r := (le_div_iff₀ hr).2 (by linarith)
  have hq : 0 ≤ 1-r^2 := by nlinarith
  have hd : 0 < (r ^ (2*(1-s))) := Real.rpow_pos_of_pos hr _
  have hp : 0 < 1-s := by linarith
  obtain ⟨hi1, he1⟩ := aux_integral s (1/r) 1 hs1 hb
  obtain ⟨hi0, he0⟩ := aux_integral s (1/r) 0 hs1 hb
  have heq : EqOn (fun t : ℝ => t * (t^2-0)^(-s))
      (fun t : ℝ => t * t^(-2*s)) (uIoo 1 (1/r)) := by
    intro t ht
    rw [uIoo_of_le hb] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hh : t ^ ((2:ℝ)*(-s)) = (t^2)^(-s) := by
      simpa using Real.rpow_natCast_mul ht0 2 (-s)
    simp only [sub_zero]
    rw [← hh, show (2:ℝ)*(-s) = -2*s by ring]
  have hi2 := hi0.congr_uIoo heq
  have he2 := (integral_congr_uIoo heq).symm.trans he0
  have ht1 : ((1/r)^2-1) ^ (1-s) = (1-r^2)^(1-s) / r^(2*(1-s)) := by
    rw [show (1/r)^2-1 = (1-r^2)/r^2 by field_simp <;> ring,
      Real.div_rpow hq (sq_nonneg r)]
    congr 1
    symm
    simpa using Real.rpow_natCast_mul hr.le 2 (1-s)
  have ht2 : ((1/r)^2) ^ (1-s) = 1 / r^(2*(1-s)) := by
    rw [div_pow, one_pow, Real.div_rpow zero_le_one (sq_nonneg r), Real.one_rpow]
    congr 1
    symm
    simpa using Real.rpow_natCast_mul hr.le 2 (1-s)
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [mul_sub]
    rw [integral_sub hi1 hi2, he1, he2]
    simp only [sub_self, sub_zero, Real.one_rpow, Real.zero_rpow hp.ne', sub_zero] at *
    rw [ht1, ht2]
    ring
  · have h1 := Real.self_le_rpow_of_le_one hq (by nlinarith : 1-r^2 ≤ 1)
        (by linarith : 1-s ≤ 1)
    have h2 := Real.self_le_rpow_of_le_one (sq_nonneg r) (by nlinarith : r^2 ≤ 1)
        (by linarith : 1-s ≤ 1)
    have hrp : r^(2*(1-s)) = (r^2)^(1-s) := by
      simpa using Real.rpow_natCast_mul hr.le 2 (1-s)
    rw [← hrp] at h2
    apply div_nonneg _ (by positivity)
    linarith [(le_div_iff₀ hd).2 (show -1 * r^(2*(1-s)) ≤ (1-r^2)^(1-s)-1 by linarith)]
  · have h1 := Real.rpow_le_one hq (by nlinarith : 1-r^2 ≤ 1) hp.le
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) hd.le]

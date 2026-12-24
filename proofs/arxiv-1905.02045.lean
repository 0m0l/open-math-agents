import OMAStatements.S_arxiv_1905_02045
import Mathlib

open Filter MeasureTheory Set Complex
open MeasureTheory Set Complex

private lemma cut {w : ℂ} (hw : ∀ x : ℝ, x ≤ 1 → w ≠ x) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : 1 - (r : ℂ) / w ∈ slitPlane := by
  rcases hr.eq_or_lt with e|hr
  · simp [← e]
  by_cases hi : w.im = 0
  · have he : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hi])
    have h : 1 < w.re := lt_of_not_ge (fun hn => hw _ hn he)
    have hh : 0 < 1 - r / w.re := sub_pos.mpr ((div_lt_one (lt_trans zero_lt_one h)).mpr (lt_of_le_of_lt hr' h))
    rw [he, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Or.inl hh
  · right
    simp [Complex.div_im, hi, ne_of_gt hr, show w ≠ 0 from fun e => hi (by simp [e])]

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02045.main := by
  intro w hw
  let k := 2 * Real.pi
  have hk : 0 < k := by dsimp [k]; positivity
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hw' : w ≠ 0 := by simpa using hw 0 (by norm_num)
  let f := fun t : ℝ => Real.exp (-(k*t))
  have hd (x : ℝ) : HasDerivAt f (f x * -k) x := by
    simpa [f] using (((hasDerivAt_id x).const_mul k).neg.exp)
  have him : f '' Ioi 0 = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hk hx))⟩
    · intro hy
      refine ⟨-Real.log y / k, div_pos (neg_pos.mpr (Real.log_neg hy.1 hy.2)) hk, ?_⟩
      dsimp [f]; rw [show -(k * (-Real.log y / k)) = Real.log y by field_simp, Real.exp_log hy.1]
  have hinj : InjOn f (Ioi 0) := by
    intro x hx y hy h
    exact mul_left_cancel₀ hk.ne' (neg_injective (Real.exp_injective h))
  let g := fun y : ℝ => (1 : ℂ) / (w - y) / k
  have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun x (_ : x ∈ Ioi 0) => (hd x).hasDerivWithinAt) hinj g
  rw [him, ← integral_Ioc_eq_integral_Ioo] at H
  have hne (y : ℝ) (hy : y ≤ 1) : w - y ≠ 0 := sub_ne_zero.mpr (hw y hy)
  have hind (x : ℝ) (hx : x ∈ Ioi 0) : |f x * -k| • g (f x) = 1 / (w * (Real.exp (k*x) : ℂ) - 1) := by
    have hp : 0 < f x := Real.exp_pos _
    have hq := hne (f x) (le_of_lt ((him ▸ mem_image_of_mem f hx : f x ∈ Ioo 0 1).2))
    rw [abs_mul, abs_of_pos hp, abs_neg, abs_of_pos hk, Complex.real_smul]
    dsimp [g,f] at hq ⊢
    rw [Complex.ofReal_mul, Real.exp_neg, Complex.ofReal_inv]
    rw [Real.exp_neg, Complex.ofReal_inv] at hq
    have he : (Real.exp (k*x) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    field_simp at hq ⊢ <;> grind
  change (∫ x in Ioi 0, 1 / (w * (Real.exp (k*x) : ℂ) - 1)) = _
  rw [← setIntegral_congr_fun measurableSet_Ioi hind, ← H, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have D (x : ℝ) (hx : x ∈ uIcc 0 1) : HasDerivAt (fun y : ℝ => -Complex.log (1 - (y : ℂ)/w) / k) (g x) x := by
    rw [uIcc_of_le (by norm_num)] at hx
    have d := (((((hasDerivAt_id (x:ℂ)).div_const w).const_sub 1).clog (cut hw hx.1 hx.2)).comp_ofReal.neg.div_const (k:ℂ))
    apply d.congr_deriv
    change -(-(1 / w) / (1 - (x:ℂ)/w)) / k = 1 / (w - x) / k
    field_simp [hw', hk', hne x hx.2] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D]
  · simp [k]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div_const
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    exact hne x ((uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)) ▸ hx : x ∈ Icc 0 1).2

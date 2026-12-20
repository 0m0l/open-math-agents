import OMAStatements.S_oeis_a290408
import Mathlib
open Real Set Complex

namespace OMA.A290408Proof

/-- A fixed point `z = (i + z)^(-i)` with `Re z > 1` lies on the spiral: `z = e^((1+i)t) - i` with
`t ∈ (0, π/2)` and `e^t Real.sin t = 1/2`. -/
theorem cr (z : ℂ) (zz : (I + z) ^ (-I) = z) (a1 : 1 < z.re) :
    ∃ t : ℝ, 0 < t ∧ t < π / 2 ∧ Real.exp t * Real.sin t = 1 / 2 ∧
      z.re = Real.exp t * Real.cos t ∧ z.im = -(Real.exp t * Real.sin t) := by
  obtain ⟨w, ww⟩ : ∃ w, w = I + z := ⟨_, rfl⟩
  rw [← ww] at zz
  have wr : w.re = z.re := by rw [ww, add_re, I_re, zero_add]
  have wi : w.im = z.im + 1 := by rw [ww, add_im, I_im]; ring
  have v1 : w ≠ 0 := by
    intro h
    have h' := congrArg re h
    rw [wr, zero_re] at h'
    linarith
  rw [cpow_def_of_ne_zero v1] at zz
  have rr : z.re = Real.exp (arg w) * Real.cos (Real.log ‖w‖) := by
    rw [← zz, exp_re]
    simp [log_re, log_im]
  have ii : z.im = -(Real.exp (arg w) * Real.sin (Real.log ‖w‖)) := by
    rw [← zz, exp_im]
    simp [log_re, log_im]
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr v1
  have v5 : Real.exp (Real.log ‖w‖) = ‖w‖ := exp_log hr
  have lp : 0 < Real.log ‖w‖ := log_pos (by linarith [re_le_norm w])
  have nl := norm_le_abs_re_add_abs_im w
  have ct := norm_mul_cos_arg w
  have st := norm_mul_sin_arg w
  have hp := arg_le_pi w
  rw [← v5] at ct st nl
  obtain ⟨θ, tt⟩ : ∃ θ, arg w = θ := ⟨_, rfl⟩
  rw [tt] at rr ii ct st hp
  obtain ⟨ℓ, ll⟩ : ∃ ℓ, Real.log ‖w‖ = ℓ := ⟨_, rfl⟩
  rw [ll] at rr ii ct st nl lp v5
  -- now: z.re = e^θ Real.cos ℓ = e^ℓ Real.cos θ, z.im = -e^θ Real.sin ℓ, z.im + 1 = e^ℓ Real.sin θ
  have e0 := exp_pos θ
  have e1 := exp_pos ℓ
  have cl : 0 < Real.cos ℓ := by
    by_contra h
    push_neg at h
    have h' := mul_le_mul_of_nonneg_left h e0.le
    rw [mul_zero] at h'
    linarith
  have c0 : 0 < Real.cos θ := by
    by_contra h
    push_neg at h
    have h' := mul_le_mul_of_nonneg_left h e1.le
    rw [mul_zero] at h'
    linarith
  have p0 : 0 < θ := by
    have a2 : Real.exp θ * Real.cos ℓ ≤ Real.exp θ :=
      mul_le_of_le_one_right e0.le (cos_le_one ℓ)
    have a3 : 1 < Real.exp θ := by linarith
    by_contra h
    push_neg at h
    have a4 := exp_le_exp.mpr h
    rw [Real.exp_zero] at a4
    linarith
  -- bound ℓ < 3π/2 through |w| ≤ |Re w| + |Im w| ≤ 1 + 2 e^θ ≤ 1 + 2 e^π < e^(3π/2)
  have xx : 5 / 2 < Real.exp (π / 2) := by
    have := add_one_le_exp (π / 2)
    linarith [pi_gt_three]
  have u3 : Real.exp π = Real.exp (π / 2) * Real.exp (π / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have q3 : Real.exp (3 * π / 2) =
      Real.exp (π / 2) * Real.exp (π / 2) * Real.exp (π / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have v6 : Real.exp θ ≤ Real.exp π := exp_le_exp.mpr hp
  have ra : |w.re| ≤ Real.exp θ := by
    rw [wr, rr, abs_mul, abs_of_pos e0]
    exact mul_le_of_le_one_right e0.le (abs_cos_le_one ℓ)
  have ia : |w.im| ≤ 1 + Real.exp θ := by
    rw [wi, ii, abs_le]
    have u5 := mul_nonneg e0.le (by linarith [neg_one_le_sin ℓ] : (0 : ℝ) ≤ Real.sin ℓ + 1)
    have u6 := mul_nonneg e0.le (by linarith [sin_le_one ℓ] : (0 : ℝ) ≤ 1 - Real.sin ℓ)
    constructor <;> nlinarith
  have x2 : 25 / 4 < Real.exp (π / 2) * Real.exp (π / 2) := by nlinarith
  have x3 : Real.exp (π / 2) * Real.exp (π / 2) * (5 / 2) <
      Real.exp (π / 2) * Real.exp (π / 2) * Real.exp (π / 2) :=
    mul_lt_mul_of_pos_left xx (by positivity)
  have v7 : ℓ < 3 * π / 2 := by
    apply exp_lt_exp.mp
    rw [q3]
    linarith
  have lh : ℓ < π / 2 := by
    by_contra h
    push_neg at h
    have := cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    linarith
  -- injectivity of x ↦ e^(-x) Real.cos x: θ = ℓ
  have tl : θ = ℓ := by
    rcases lt_trichotomy θ ℓ with h | h | h
    · exfalso
      have h0 : Real.cos ℓ < Real.cos θ :=
        cos_lt_cos_of_nonneg_of_le_pi p0.le (by linarith [pi_pos]) h
      have ee : Real.exp θ < Real.exp ℓ := exp_lt_exp.mpr h
      have b1 := mul_lt_mul_of_pos_right ee cl
      have b2 := mul_lt_mul_of_pos_left h0 e1
      linarith
    · exact h
    · exfalso
      have h0 : Real.cos θ < Real.cos ℓ := cos_lt_cos_of_nonneg_of_le_pi lp.le hp h
      have ee : Real.exp ℓ < Real.exp θ := exp_lt_exp.mpr h
      have b1 := mul_lt_mul_of_pos_left h0 e1
      have b2 := mul_lt_mul_of_pos_right ee cl
      linarith
  rw [tl] at rr ii st
  refine ⟨ℓ, lp, lh, ?_, rr, ii⟩
  linarith

/-- `t ↦ e^t Real.sin t` is injective on `(0, π/2)`. -/
theorem gi {t s : ℝ} (u8 : 0 < t) (u9 : t < π / 2) (u4 : 0 < s) (u5 : s < π / 2)
    (u2 : Real.exp t * Real.sin t = 1 / 2) (u1 : Real.exp s * Real.sin s = 1 / 2) : t = s := by
  have v4 : ∀ a b : ℝ, 0 < a → b < π / 2 → a < b →
      Real.exp a * Real.sin a < Real.exp b * Real.sin b := by
    intro a b ha hb u0
    have u7 : 0 < Real.sin a := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
    have hs : Real.sin a < Real.sin b :=
      sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hb.le u0
    have ee : Real.exp a < Real.exp b := exp_lt_exp.mpr u0
    have a1 := mul_lt_mul_of_pos_right ee u7
    have a2 := mul_lt_mul_of_pos_left hs (exp_pos b)
    linarith
  rcases lt_trichotomy t s with h | h | h
  · have := v4 t s u8 u5 h
    linarith
  · exact h
  · have := v4 s t u4 u9 h
    linarith

/-- Two fixed points with real part `> 1` coincide. -/
theorem fu {z y : ℂ} (zz : (I + z) ^ (-I) = z) (v3 : 1 < z.re)
    (yy : (I + y) ^ (-I) = y) (v2 : 1 < y.re) : z = y := by
  obtain ⟨t, u8, u9, u2, zr, zi⟩ := cr z zz v3
  obtain ⟨s, u4, u5, u1, yr, yi⟩ := cr y yy v2
  have v0 := gi u8 u9 u4 u5 u2 u1
  subst v0
  exact ext (zr.trans yr.symm) (zi.trans yi.symm)

/-- Existence: `z₀ = e^((1+i)t₀) - i` with `e^t₀ Real.sin t₀ = 1/2`, `t₀ ∈ (0, 1/2]`. -/
theorem ef : ∃ z : ℂ, (I + z) ^ (-I) = z ∧ 1 < z.re := by
  have co : ContinuousOn (fun t : ℝ => Real.exp t * Real.sin t) (Icc 0 (1 / 2)) :=
    (Real.continuous_exp.mul Real.continuous_sin).continuousOn
  have hf : 1 / 2 < Real.exp (1 / 2) * Real.sin (1 / 2) := by
    have a1 : (1 / 2 : ℝ) - (1 / 2) ^ 3 / 6 < Real.sin (1 / 2) := sin_gt_sub_cube (by norm_num)
    have a2 : (1 / 2 : ℝ) + 1 ≤ Real.exp (1 / 2) := add_one_le_exp (1 / 2)
    nlinarith
  have mm : (1 / 2 : ℝ) ∈ Icc ((fun t : ℝ => Real.exp t * Real.sin t) 0)
      ((fun t : ℝ => Real.exp t * Real.sin t) (1 / 2)) := by
    simp only [mem_Icc, Real.sin_zero]
    exact ⟨by norm_num, hf.le⟩
  obtain ⟨t, ⟨u8, u9⟩, u2⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) co mm
  have v8 : Real.exp t * Real.sin t = 1 / 2 := u2
  have tp : 0 < t := by
    rcases u8.lt_or_eq with h | h
    · exact h
    · rw [← h] at v8
      norm_num at v8
  have ag : (↑t + ↑t * I) * -I = (↑t - ↑t * I : ℂ) := by
    linear_combination (-(t : ℂ)) * I_sq
  refine ⟨exp (↑t + ↑t * I) - I, ?_, ?_⟩
  · have hI : I + (exp (↑t + ↑t * I) - I) =
        exp (↑t + ↑t * I) := by ring
    rw [hI, cpow_def_of_ne_zero (exp_ne_zero _), Complex.log_exp, ag]
    · apply ext
      · simp [exp_re]
      · simp [exp_im] <;> linarith
    · simp
      linarith [pi_pos]
    · simp
      linarith [pi_gt_three]
  · have h0 : 1 - t ^ 2 / 2 ≤ Real.cos t := one_sub_sq_div_two_le_cos
    have ee : t + 1 ≤ Real.exp t := add_one_le_exp t
    have cp : 0 < Real.cos t :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
    have hq : 0 < 1 - t / 2 - t ^ 2 / 2 := by nlinarith
    have rr : (exp (↑t + ↑t * I) - I).re = Real.exp t * Real.cos t := by
      simp [exp_re]
    rw [rr]
    nlinarith [mul_le_mul_of_nonneg_right ee cp.le,
      mul_le_mul_of_nonneg_left h0 (by linarith : (0 : ℝ) ≤ t + 1), mul_pos tp hq]

end OMA.A290408Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a290408.main := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, zz, v3⟩ := OMA.A290408Proof.ef
    exact ⟨z, ⟨zz, v3⟩, fun y yy => OMA.A290408Proof.fu yy.1 yy.2 zz v3⟩
  · intro z zz v3
    obtain ⟨t, -, -, u2, -, zi⟩ := OMA.A290408Proof.cr z zz v3
    linarith [zi, u2]

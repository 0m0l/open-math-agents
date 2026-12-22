import OMAStatements.S_arxiv_2103_04202
import Mathlib

-- ID: arxiv-2103.04202
-- UTC: 2026-12-22T15:44:50Z
-- SHA: acfb291b075a799e7a6e46c61627447acd5aafd2
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_04202.main := by
  intro n horizontal g p κ K x hk hK hg hx lower flatten jacobian
  have hd : 0 < K * κ := mul_pos (by linarith) hk
  let t (y : ℝ) := (y - lower) / (K * κ)
  have cut (z : ℝ) : HasDerivAt (fun u : ℝ => max u 0 ^ 3) (3 * max z 0 ^ 2) z := by
    have ha : HasDerivAt (fun u : ℝ => |u| ^ 3) (3 * |z| * z) z := by
      convert hasDerivAt_abs_rpow z (p := 3) (by norm_num) using 1
      · funext u
        norm_cast
      · norm_num
    have he : (fun u : ℝ => max u 0 ^ 3) = fun u => (u ^ 3 + |u| ^ 3) / 2 := by
      funext u
      rcases le_total u 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]
        ring
      · rw [max_eq_left h, abs_of_nonneg h]
        ring
    rw [he]
    convert! (((hasDerivAt_id' z).pow 3).add ha).div_const 2 using 1
    rcases le_total z 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]
      norm_num
      ring
    · rw [max_eq_left h, abs_of_nonneg h]
      norm_num
      ring
  have ht : HasDerivAt t (1 / (K * κ)) x :=
    ((hasDerivAt_id' x).sub_const lower).div_const _
  have hf : HasDerivAt flatten
      (1 - (p - g) * (3 * max (t x) 0 ^ 2 * (1 / (K * κ)))) x :=
    (hasDerivAt_id' x).sub (((cut (t x)).comp x ht).const_mul (p - g))
  have hu : max (t x) 0 ≤ 1 := by
    apply max_le _ zero_le_one
    apply (div_le_iff₀ hd).mpr
    dsimp [lower]
    linarith
  have hsq : max (t x) 0 ^ 2 ≤ 1 := by
    nlinarith [le_max_right (t x) 0]
  have hb : |(p - g) * (3 * max (t x) 0 ^ 2 * (1 / (K * κ)))| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 3 * max (t x) 0 ^ 2 * (1 / (K * κ)) by positivity),
      ← mul_assoc, ← div_eq_mul_one_div, div_le_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left hsq (abs_nonneg (p - g)),
      mul_lt_mul_of_pos_right hK hk]
  unfold jacobian
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_fin_one]
  change 1 / 2 ≤ deriv flatten x ∧ deriv flatten x ≤ 3 / 2
  rw [hf.deriv]
  rw [abs_le] at hb
  constructor <;> linarith

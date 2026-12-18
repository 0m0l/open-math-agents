import OMAStatements.S_arxiv_2509_17590
import Mathlib
open MeasureTheory

private lemma aux (y : ℝ) (hy : 0 ≤ y) : y^2 ≤ 4 * Real.exp (y-2) := by
  have h := Real.add_one_le_exp (y/2-1)
  have h' : y ≤ 2 * Real.exp (y/2-1) := by linarith
  rw [show y-2 = (y/2-1)+(y/2-1) by ring, Real.exp_add]
  nlinarith [pow_le_pow_left₀ hy h' 2]

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_17590.main := by
  intro Ω _ P _ X σ hX hs H a ha
  let s := |σ|
  have hss : s^2 = σ^2 := sq_abs _
  have sp : 0 < s := lt_of_le_of_ne (abs_nonneg _) (by intro h; rw [← hss, ← h] at hs; norm_num at hs)
  let l := (a+s)/s^2
  have lp : 0 < l := div_pos (by positivity) (by positivity)
  let c := 4*s^2*Real.exp (-l*a-2)
  have cp : 0 ≤ c := by dsimp [c]; positivity
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal c * ENNReal.ofReal (Real.exp (l*X w)) ∂P := by
      apply lintegral_mono
      intro w
      dsimp only
      rw [← ENNReal.ofReal_mul cp]
      apply ENNReal.ofReal_le_ofReal
      by_cases hw : 0 ≤ X w-a
      · rw [max_eq_left hw]
        have hh := aux ((X w-a)/s) (div_nonneg hw sp.le)
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos sp)] at hh
        have he : (X w-a)/s-2 ≤ -l*a-2+l*X w := by
          dsimp [l]; field_simp; nlinarith [mul_nonneg ha.le hw]
        dsimp [c]; rw [mul_assoc, ← Real.exp_add]; nlinarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (sq_nonneg s)]
      · rw [max_eq_right (le_of_not_ge hw)]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    _ = ENNReal.ofReal c * ∫⁻ w, ENNReal.ofReal (Real.exp (l*X w)) ∂P := lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (Real.exp (l^2*σ^2/2)) := mul_le_mul_right (H l lp) _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul cp]; apply ENNReal.ofReal_le_ofReal
      dsimp [c]; rw [mul_assoc, ← Real.exp_add, ← hss]
      have he : -l*a-2+l^2*s^2/2 = -(a^2/(2*s^2)) + (-3/2) := by dsimp [l]; field_simp; ring
      rw [he, Real.exp_add, neg_div, Real.exp_neg (3/2 : ℝ)]
      have hh := Real.add_one_le_exp (3/2 : ℝ)
      have hi : (Real.exp (3/2 : ℝ))⁻¹ ≤ 1/2 := by rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<1/2)]; norm_num; linarith
      nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ 4*s^2*Real.exp (-(a^2/(2*s^2))) by positivity)]

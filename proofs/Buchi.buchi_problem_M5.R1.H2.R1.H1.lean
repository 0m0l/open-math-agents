import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1
import Mathlib

-- Proof of step Buchi.buchi_problem_M5.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `Buchi.buchi_problem_M5.R1.H2.R1.H1`

For positive integers `x, D` and nonnegative integers `y0, …, y4` with `y_k ^ 2 = (x + k) ^ 2 - D`
(`0 ≤ k ≤ 4`), we prove `y0 ^ 7 ≤ 15 * (x + 4) ^ 4`. The case `y0 = 0` is immediate. When
`1 ≤ y0`, the smooth function `f₀(t) = √((x + t) ^ 2 - D)` on `[0, ∞)` has fourth derivative
`f₄(t) = -3 * D * (4 * (x + t) ^ 2 + D) / f₀(t) ^ 7 < 0`. Four applications of Lagrange's mean
value theorem equate the fourth forward difference `y4 - 4 * y3 + 6 * y2 - 4 * y1 + y0` to
`f₄(t₄)` for some `t₄ ∈ (0, 4)`. Since the fourth difference is a strictly negative integer, it is
at most `-1`, yielding `y0 ^ 7 ≤ f₀(t₄) ^ 7 ≤ 3 * D * (4 * (x + t₄) ^ 2 + D) ≤ 15 * (x + 4) ^ 4`.
-/

namespace BuchiR1H2R1H1

private lemma mvt_unit {f f' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t ∈ Set.Icc a (a + 1), HasDerivAt f (f' t) t) :
    ∃ c ∈ Set.Ioo a (a + 1), f (a + 1) - f a = f' c := by
  have hcont : ContinuousOn f (Set.Icc a (a + 1)) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : a < a + 1) hcont
    (fun t ht => hd t ⟨ht.1.le, ht.2.le⟩)
  refine ⟨c, hc, ?_⟩
  have hden : (a + 1) - a = 1 := by ring
  rw [hden, div_one] at hslope
  exact hslope.symm

private lemma hasDerivAt_delta {g g' : ℝ → ℝ}
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (g' t) t) :
    ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s => g (s + 1) - g s) (g' (t + 1) - g' t) t := by
  intro t ht
  have hshift : HasDerivAt (fun s : ℝ => s + 1) 1 t := by
    simpa using (hasDerivAt_id t).add_const (1 : ℝ)
  have h1 : HasDerivAt (fun s => g (s + 1)) (g' (t + 1)) t := by
    simpa only [Function.comp_def, mul_one] using (hd (t + 1) (by linarith)).comp t hshift
  exact h1.sub (hd t ht)

private lemma buchi_diff4 (xr Dr : ℝ) (hxr : 0 < xr) (_hDr : 0 < Dr) (h0 : 0 < xr ^ 2 - Dr) :
    ∃ t4 : ℝ, 0 < t4 ∧ t4 < 4 ∧
      Real.sqrt ((xr + 4) ^ 2 - Dr) - 4 * Real.sqrt ((xr + 3) ^ 2 - Dr) +
        6 * Real.sqrt ((xr + 2) ^ 2 - Dr) - 4 * Real.sqrt ((xr + 1) ^ 2 - Dr) +
        Real.sqrt (xr ^ 2 - Dr) =
        -3 * Dr * (4 * (xr + t4) ^ 2 + Dr) / Real.sqrt ((xr + t4) ^ 2 - Dr) ^ 7 := by
  let f₀ : ℝ → ℝ := fun t => Real.sqrt ((xr + t) ^ 2 - Dr)
  let f₁ : ℝ → ℝ := fun t => (xr + t) / f₀ t
  let f₂ : ℝ → ℝ := fun t => -Dr / f₀ t ^ 3
  let f₃ : ℝ → ℝ := fun t => 3 * Dr * (xr + t) / f₀ t ^ 5
  let f₄ : ℝ → ℝ := fun t => -3 * Dr * (4 * (xr + t) ^ 2 + Dr) / f₀ t ^ 7
  have hsq_pos : ∀ t : ℝ, 0 ≤ t → 0 < (xr + t) ^ 2 - Dr := by
    intro t ht
    nlinarith
  have hf₀_pos : ∀ t : ℝ, 0 ≤ t → 0 < f₀ t := fun t ht => Real.sqrt_pos.mpr (hsq_pos t ht)
  have hf₀_sq : ∀ t : ℝ, 0 ≤ t → f₀ t ^ 2 = (xr + t) ^ 2 - Dr :=
    fun t ht => Real.sq_sqrt (hsq_pos t ht).le
  have hdu : ∀ t : ℝ, HasDerivAt (fun s : ℝ => xr + s) 1 t := fun t => by
    simpa using (hasDerivAt_id t).const_add xr
  have hd0 : ∀ t : ℝ, 0 ≤ t → HasDerivAt f₀ (f₁ t) t := by
    intro t ht
    have h1' : HasDerivAt (fun s : ℝ => (xr + s) ^ 2 - Dr) (2 * (xr + t)) t := by
      have hp := ((hdu t).fun_pow 2).sub (hasDerivAt_const t Dr)
      refine hp.congr_deriv ?_
      norm_num
    have hsqrt := h1'.sqrt (hsq_pos t ht).ne'
    refine hsqrt.congr_deriv ?_
    symm
    dsimp only [f₁, f₀]
    have hne : Real.sqrt ((xr + t) ^ 2 - Dr) ≠ 0 := (hf₀_pos t ht).ne'
    rw [div_eq_div_iff hne (mul_ne_zero (by norm_num) hne)]
    ring
  have hd1 : ∀ t : ℝ, 0 ≤ t → HasDerivAt f₁ (f₂ t) t := by
    intro t ht
    have hne : f₀ t ≠ 0 := (hf₀_pos t ht).ne'
    have hdiv := (hdu t).fun_div (hd0 t ht) hne
    refine hdiv.congr_deriv ?_
    symm
    dsimp only [f₁, f₂]
    rw [div_eq_div_iff (pow_ne_zero 3 hne) (pow_ne_zero 2 hne)]
    apply mul_right_cancel₀ hne
    have hc : (xr + t) / f₀ t * f₀ t = xr + t := div_mul_cancel₀ _ hne
    have hfsq := hf₀_sq t ht
    linear_combination -(f₀ t ^ 3) * hfsq + ((xr + t) * f₀ t ^ 3) * hc
  have hd2 : ∀ t : ℝ, 0 ≤ t → HasDerivAt f₂ (f₃ t) t := by
    intro t ht
    have hne : f₀ t ≠ 0 := (hf₀_pos t ht).ne'
    have hpow3 : HasDerivAt (fun s => f₀ s ^ 3) ((3 : ℕ) * f₀ t ^ (3 - 1) * f₁ t) t :=
      (hd0 t ht).fun_pow 3
    have hdiv := (hasDerivAt_const t (-Dr)).fun_div hpow3 (pow_ne_zero 3 hne)
    refine hdiv.congr_deriv ?_
    symm
    dsimp only [f₃, f₁]
    rw [div_eq_div_iff (pow_ne_zero 5 hne) (pow_ne_zero 2 (pow_ne_zero 3 hne))]
    apply mul_right_cancel₀ hne
    have hc : (xr + t) / f₀ t * f₀ t = xr + t := div_mul_cancel₀ _ hne
    have hnum : (3 - 1 : ℕ) = 2 := rfl
    rw [hnum]
    push_cast
    linear_combination -(3 * Dr * f₀ t ^ 7) * hc
  have hd3 : ∀ t : ℝ, 0 ≤ t → HasDerivAt f₃ (f₄ t) t := by
    intro t ht
    have hne : f₀ t ≠ 0 := (hf₀_pos t ht).ne'
    have hnum3 : HasDerivAt (fun s => 3 * Dr * (xr + s)) (3 * Dr * 1) t :=
      (hdu t).const_mul (3 * Dr)
    have hpow5 : HasDerivAt (fun s => f₀ s ^ 5) ((5 : ℕ) * f₀ t ^ (5 - 1) * f₁ t) t :=
      (hd0 t ht).fun_pow 5
    have hdiv := hnum3.fun_div hpow5 (pow_ne_zero 5 hne)
    refine hdiv.congr_deriv ?_
    symm
    dsimp only [f₄, f₁]
    rw [div_eq_div_iff (pow_ne_zero 7 hne) (pow_ne_zero 2 (pow_ne_zero 5 hne))]
    apply mul_right_cancel₀ hne
    have hc : (xr + t) / f₀ t * f₀ t = xr + t := div_mul_cancel₀ _ hne
    have hfsq := hf₀_sq t ht
    have hnum : (5 - 1 : ℕ) = 4 := rfl
    rw [hnum]
    push_cast
    linear_combination -(3 * Dr * f₀ t ^ 11) * hfsq + (15 * Dr * (xr + t) * f₀ t ^ 11) * hc
  have hΔ3_d0 := hasDerivAt_delta (hasDerivAt_delta (hasDerivAt_delta hd0))
  obtain ⟨t1, ht1, e1⟩ := mvt_unit (a := 0) (fun t ht => hΔ3_d0 t ht.1)
  have hΔ2_d1 := hasDerivAt_delta (hasDerivAt_delta hd1)
  obtain ⟨t2, ht2, e2⟩ := mvt_unit (a := t1) (fun t ht => hΔ2_d1 t (by linarith [ht1.1, ht.1]))
  have hΔ1_d2 := hasDerivAt_delta hd2
  obtain ⟨t3, ht3, e3⟩ := mvt_unit (a := t2)
    (fun t ht => hΔ1_d2 t (by linarith [ht1.1, ht2.1, ht.1]))
  obtain ⟨t4, ht4, e4⟩ := mvt_unit (a := t3)
    (fun t ht => hd3 t (by linarith [ht1.1, ht2.1, ht3.1, ht.1]))
  refine ⟨t4, by linarith [ht1.1, ht2.1, ht3.1, ht4.1], by linarith [ht1.2, ht2.2, ht3.2, ht4.2], ?_⟩
  have hcomb : f₀ (0 + 1 + 1 + 1 + 1) - 4 * f₀ (0 + 1 + 1 + 1) + 6 * f₀ (0 + 1 + 1) -
      4 * f₀ (0 + 1) + f₀ 0 = f₄ t4 := by
    linarith [e1, e2, e3, e4]
  norm_num at hcomb
  simpa only [f₀, f₄, add_zero] using hcomb

end BuchiR1H2R1H1

theorem OMA.solution : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H1 := by
  intro x D y0 y1 y2 y3 y4 hx hD hy0 hy1 hy2 hy3 hy4 h0 h1 h2 h3 h4
  rcases eq_or_lt_of_le hy0 with rfl | hy0_pos
  · have hnn : (0 : ℤ) ≤ (x + 4) ^ 4 := by positivity
    nlinarith
  have hy0_ge1 : (1 : ℤ) ≤ y0 := by omega
  let xr : ℝ := (x : ℝ)
  let Dr : ℝ := (D : ℝ)
  have hxr : 0 < xr := by dsimp only [xr]; exact_mod_cast hx
  have hDr : 0 < Dr := by dsimp only [Dr]; exact_mod_cast hD
  have hy0r_ge1 : (1 : ℝ) ≤ (y0 : ℝ) := by exact_mod_cast hy0_ge1
  have h0r : (y0 : ℝ) ^ 2 = xr ^ 2 - Dr := by dsimp only [xr, Dr]; exact_mod_cast h0
  have h1r : (y1 : ℝ) ^ 2 = (xr + 1) ^ 2 - Dr := by dsimp only [xr, Dr]; exact_mod_cast h1
  have h2r : (y2 : ℝ) ^ 2 = (xr + 2) ^ 2 - Dr := by dsimp only [xr, Dr]; exact_mod_cast h2
  have h3r : (y3 : ℝ) ^ 2 = (xr + 3) ^ 2 - Dr := by dsimp only [xr, Dr]; exact_mod_cast h3
  have h4r : (y4 : ℝ) ^ 2 = (xr + 4) ^ 2 - Dr := by dsimp only [xr, Dr]; exact_mod_cast h4
  let f₀ : ℝ → ℝ := fun t => Real.sqrt ((xr + t) ^ 2 - Dr)
  let f₄ : ℝ → ℝ := fun t => -3 * Dr * (4 * (xr + t) ^ 2 + Dr) / f₀ t ^ 7
  have hsq0_pos : 0 < xr ^ 2 - Dr := by nlinarith [h0r, hy0r_ge1]
  have hsq_pos : ∀ t : ℝ, 0 ≤ t → 0 < (xr + t) ^ 2 - Dr := fun t ht => by nlinarith
  have hf₀_pos : ∀ t : ℝ, 0 ≤ t → 0 < f₀ t := fun t ht => Real.sqrt_pos.mpr (hsq_pos t ht)
  have hf₀_sq : ∀ t : ℝ, 0 ≤ t → f₀ t ^ 2 = (xr + t) ^ 2 - Dr :=
    fun t ht => Real.sq_sqrt (hsq_pos t ht).le
  obtain ⟨t4, ht4_pos, ht4_lt, hΔ4_raw⟩ := BuchiR1H2R1H1.buchi_diff4 xr Dr hxr hDr hsq0_pos
  have hΔ4_eq : f₀ 4 - 4 * f₀ 3 + 6 * f₀ 2 - 4 * f₀ 1 + f₀ 0 = f₄ t4 := by
    simpa only [f₀, f₄, add_zero] using hΔ4_raw
  have hf0_0 : f₀ 0 = (y0 : ℝ) := by
    dsimp only [f₀]
    rw [add_zero, ← h0r, Real.sqrt_sq (by exact_mod_cast hy0)]
  have hf0_1 : f₀ 1 = (y1 : ℝ) := by
    dsimp only [f₀]
    rw [← h1r, Real.sqrt_sq (by exact_mod_cast hy1)]
  have hf0_2 : f₀ 2 = (y2 : ℝ) := by
    dsimp only [f₀]
    rw [← h2r, Real.sqrt_sq (by exact_mod_cast hy2)]
  have hf0_3 : f₀ 3 = (y3 : ℝ) := by
    dsimp only [f₀]
    rw [← h3r, Real.sqrt_sq (by exact_mod_cast hy3)]
  have hf0_4 : f₀ 4 = (y4 : ℝ) := by
    dsimp only [f₀]
    rw [← h4r, Real.sqrt_sq (by exact_mod_cast hy4)]
  set z : ℤ := y4 - 4 * y3 + 6 * y2 - 4 * y1 + y0
  have hz_eq : (z : ℝ) = f₄ t4 := by
    have hcast : (z : ℝ) = (y4 : ℝ) - 4 * (y3 : ℝ) + 6 * (y2 : ℝ) - 4 * (y1 : ℝ) + (y0 : ℝ) := by
      dsimp only [z]
      push_cast
      ring
    rw [hcast, ← hf0_0, ← hf0_1, ← hf0_2, ← hf0_3, ← hf0_4, hΔ4_eq]
  have hf₀_t4_pos : 0 < f₀ t4 := hf₀_pos t4 ht4_pos.le
  have hf₄_neg : f₄ t4 < 0 := by
    dsimp only [f₄]
    have hpos : 0 < 3 * Dr * (4 * (xr + t4) ^ 2 + Dr) := by positivity
    have hnum_neg : -3 * Dr * (4 * (xr + t4) ^ 2 + Dr) < 0 := by linarith
    exact div_neg_of_neg_of_pos hnum_neg (pow_pos hf₀_t4_pos 7)
  have hz_neg : z < 0 := by
    have : (z : ℝ) < 0 := hz_eq ▸ hf₄_neg
    exact_mod_cast this
  have hz_le : (z : ℝ) ≤ -1 := by
    have : z ≤ -1 := by omega
    exact_mod_cast this
  have hone_le : (1 : ℝ) ≤ 3 * Dr * (4 * (xr + t4) ^ 2 + Dr) / f₀ t4 ^ 7 := by
    have hneg_eq : -f₄ t4 = 3 * Dr * (4 * (xr + t4) ^ 2 + Dr) / f₀ t4 ^ 7 := by
      dsimp only [f₄]
      ring
    linarith [hz_eq, hz_le, hneg_eq]
  have hf₀_pow7_le : f₀ t4 ^ 7 ≤ 3 * Dr * (4 * (xr + t4) ^ 2 + Dr) := by
    have h := (le_div_iff₀ (pow_pos hf₀_t4_pos 7)).mp hone_le
    linarith
  have hy0_le_f₀ : (y0 : ℝ) ≤ f₀ t4 := by
    have hsq_le : (y0 : ℝ) ^ 2 ≤ f₀ t4 ^ 2 := by
      rw [h0r, hf₀_sq t4 ht4_pos.le]
      have h1 : xr ^ 2 ≤ (xr + t4) ^ 2 := pow_le_pow_left₀ hxr.le (by linarith) 2
      linarith
    have hfac : 0 ≤ (f₀ t4 - (y0 : ℝ)) * (f₀ t4 + (y0 : ℝ)) := by
      linarith [show (f₀ t4 - (y0 : ℝ)) * (f₀ t4 + (y0 : ℝ)) = f₀ t4 ^ 2 - (y0 : ℝ) ^ 2 by ring]
    have hsum_pos : 0 < f₀ t4 + (y0 : ℝ) := by linarith [hf₀_t4_pos, hy0r_ge1]
    have hsub_nn : 0 ≤ f₀ t4 - (y0 : ℝ) := nonneg_of_mul_nonneg_left hfac hsum_pos
    linarith
  have hy0_pow7_le : (y0 : ℝ) ^ 7 ≤ f₀ t4 ^ 7 :=
    pow_le_pow_left₀ (by exact_mod_cast hy0) hy0_le_f₀ 7
  have hDr_le : Dr ≤ (xr + 4) ^ 2 := by
    have h1 : xr ^ 2 ≤ (xr + 4) ^ 2 := pow_le_pow_left₀ hxr.le (by linarith) 2
    linarith [h0r, sq_nonneg (y0 : ℝ)]
  have hu_le : (xr + t4) ^ 2 ≤ (xr + 4) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hrhs_le : 3 * Dr * (4 * (xr + t4) ^ 2 + Dr) ≤ 15 * (xr + 4) ^ 4 := by
    have h1 : 4 * (xr + t4) ^ 2 + Dr ≤ 5 * (xr + 4) ^ 2 := by linarith
    have h2 : 3 * Dr * (4 * (xr + t4) ^ 2 + Dr) ≤ 3 * (xr + 4) ^ 2 * (5 * (xr + 4) ^ 2) :=
      mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    linarith
  have hfinal_r : ((y0 ^ 7 : ℤ) : ℝ) ≤ ((15 * (x + 4) ^ 4 : ℤ) : ℝ) := by
    push_cast
    change (y0 : ℝ) ^ 7 ≤ 15 * (xr + 4) ^ 4
    linarith [hy0_pow7_le, hf₀_pow7_le, hrhs_le]
  exact_mod_cast hfinal_r

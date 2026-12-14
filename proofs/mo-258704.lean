import OMAStatements.S_mo_258704
import Mathlib

open OMA.S_mo_258704 MeasureTheory SchwartzMap FourierTransform in
theorem X258704_bound {n : ℕ} (B : Set (E n)) (f : E n → ℝ) (g : 𝓢(E n, ℂ)) (hg : Ext B f g)
    (x : E n) (hx : x ∈ B) (y : E n) (hy : y ∈ B) :
    |f x - f y| ≤ 2 * Real.pi * ‖x - y‖ * moment g := by
  set F : E n → ℂ := ((𝓕 g : 𝓢(E n, ℂ)) : E n → ℂ) with hF
  have hF' : F = 𝓕 (g : E n → ℂ) := rfl
  have hFi : Integrable F := (𝓕 g).integrable
  have hinv : ∀ z, g z = ∫ v, Complex.exp (↑(2 * Real.pi * inner ℝ v z) * Complex.I) • F v := by
    intro z
    rw [← Real.fourierInv_eq', hF']
    rw [g.continuous.fourierInv_fourier_eq g.integrable (𝓕 g).integrable]
  have hint : ∀ z, Integrable (fun v => Complex.exp (↑(2 * Real.pi * inner ℝ v z) * Complex.I) • F v) := by
    intro z
    refine hFi.norm.mono' ?_ (Filter.Eventually.of_forall (fun v => ?_))
    · apply Continuous.aestronglyMeasurable
      have hc : Continuous (fun v : E n => Complex.exp (↑(2 * Real.pi * inner ℝ v z) * Complex.I)) := by
        fun_prop
      exact hc.smul (𝓕 g).continuous
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hW : Integrable (fun v : E n => ‖v‖ * ‖F v‖) := by
    have := (𝓕 g).integrable_pow_mul volume 1
    simp only [pow_one] at this
    exact this
  have hdiff : g x - g y = ∫ v, (Complex.exp (↑(2 * Real.pi * inner ℝ v x) * Complex.I) • F v -
      Complex.exp (↑(2 * Real.pi * inner ℝ v y) * Complex.I) • F v) := by
    rw [hinv x, hinv y, integral_sub (hint x) (hint y)]
  have hpt : ∀ v : E n, ‖Complex.exp (↑(2 * Real.pi * inner ℝ v x) * Complex.I) • F v -
      Complex.exp (↑(2 * Real.pi * inner ℝ v y) * Complex.I) • F v‖ ≤
      2 * Real.pi * ‖x - y‖ * (‖v‖ * ‖F v‖) := by
    intro v
    rw [← sub_smul, norm_smul]
    have e : Complex.exp (↑(2 * Real.pi * inner ℝ v x) * Complex.I) -
        Complex.exp (↑(2 * Real.pi * inner ℝ v y) * Complex.I) =
        Complex.exp (↑(2 * Real.pi * inner ℝ v y) * Complex.I) *
          (Complex.exp (Complex.I * ↑(2 * Real.pi * inner ℝ v (x - y))) - 1) := by
      rw [mul_sub, ← Complex.exp_add, inner_sub_right]
      congr 2
      push_cast; ring
      ring
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * inner ℝ v (x - y))
    have h2 : ‖(2 * Real.pi * inner ℝ v (x - y) : ℝ)‖ ≤ 2 * Real.pi * (‖v‖ * ‖x - y‖) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      gcongr
      exact abs_real_inner_le_norm v (x - y)
    have h3 : 0 ≤ ‖F v‖ := norm_nonneg _
    calc ‖Complex.exp (Complex.I * ↑(2 * Real.pi * inner ℝ v (x - y))) - 1‖ * ‖F v‖
        ≤ (2 * Real.pi * (‖v‖ * ‖x - y‖)) * ‖F v‖ := by gcongr; exact h1.trans h2
      _ = _ := by ring
  have hx' := hg.2 x hx
  have hy' := hg.2 y hy
  have hfx : |f x - f y| = ‖g x - g y‖ := by
    rw [hx', hy', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hfx, hdiff]
  calc ‖∫ v, (Complex.exp (↑(2 * Real.pi * inner ℝ v x) * Complex.I) • F v -
      Complex.exp (↑(2 * Real.pi * inner ℝ v y) * Complex.I) • F v)‖
      ≤ ∫ v, ‖Complex.exp (↑(2 * Real.pi * inner ℝ v x) * Complex.I) • F v -
      Complex.exp (↑(2 * Real.pi * inner ℝ v y) * Complex.I) • F v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, 2 * Real.pi * ‖x - y‖ * (‖v‖ * ‖F v‖) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v => norm_nonneg _))
        (hW.const_mul _) (Filter.Eventually.of_forall hpt)
    _ = 2 * Real.pi * ‖x - y‖ * moment g := by
      rw [integral_const_mul]; rfl

open OMA.S_mo_258704 in
theorem OMA.solution : type_of% @OMA.S_mo_258704.main := by
  intro n B f ⟨g0, hg0⟩ x hx y hy hxy
  have hpos : 0 < 2 * Real.pi * ‖x - y‖ := by
    have : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    positivity
  refine le_csInf ?_ ?_
  · exact ⟨moment g0, g0, hg0, rfl⟩
  rintro r ⟨g, hg, rfl⟩
  rw [div_le_iff₀ hpos]
  have := X258704_bound B f g hg x hx y hy
  linarith

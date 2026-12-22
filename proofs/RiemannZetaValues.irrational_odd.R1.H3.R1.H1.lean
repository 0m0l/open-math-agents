import OMAReductions.R_RiemannZetaValues_irrational_odd_R1_H3_R1

-- Credit: @Oceanswave

/-!
# Proof of `RiemannZetaValues.irrational_odd.R1.H3.R1.H1`

We prove both halves of the classical bridge:
1. **Real Dirichlet-series identification**: for `n ≥ 1`, `1 < (2 * n + 1 : ℂ).re`, so
   `zeta_eq_tsum_one_div_nat_add_one_cpow` and `Complex.cpow_natCast` express
   `riemannZeta (2 * n + 1)` as `∑' k : ℕ, 1 / ((k : ℂ) + 1) ^ (2 * n + 1)`, which matches
   `Complex.ofReal_tsum` of the real series `∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (2 * n + 1)`.
2. **Apéry–Dirichlet linear-forms irrationality criterion**: if `α = a / b` with `a, b : ℤ` and
   `b ≠ 0`, setting `ε = 1 / |(b : ℝ)| > 0` yields `p, q : ℤ` with
   `0 < |((q * a - p * b : ℤ) : ℝ)| < 1`, impossible since every nonzero integer has absolute
   value at least `1`.
-/

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_odd_R1_H3_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro n hn
    have hre : 1 < (2 * (n : ℂ) + 1).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, Complex.natCast_im, Complex.one_re]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
    refine tsum_congr fun k => ?_
    have hexp : 2 * (n : ℂ) + 1 = ((2 * n + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [hexp, Complex.cpow_natCast]
    push_cast
    rfl
  · intro α happrox
    rw [irrational_iff_ne_rational]
    intro a b hb hrat
    have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hb_pos : (0 : ℝ) < |(b : ℝ)| := abs_pos.mpr hb_ne
    obtain ⟨p, q, hpos, hlt⟩ := happrox (1 / |(b : ℝ)|) (by positivity)
    have hmul_eq : |(b : ℝ)| * |(q : ℝ) * α - (p : ℝ)| = |((q * a - p * b : ℤ) : ℝ)| := by
      rw [← abs_mul, hrat]
      congr 1
      push_cast
      field_simp [hb_ne]
    have hmul_pos : (0 : ℝ) < |((q * a - p * b : ℤ) : ℝ)| := by
      rw [← hmul_eq]
      exact mul_pos hb_pos hpos
    have hmul_lt : |((q * a - p * b : ℤ) : ℝ)| < 1 := by
      rw [← hmul_eq]
      calc |(b : ℝ)| * |(q : ℝ) * α - (p : ℝ)|
          < |(b : ℝ)| * (1 / |(b : ℝ)|) := mul_lt_mul_of_pos_left hlt hb_pos
        _ = 1 := mul_one_div_cancel hb_pos.ne'
    have hz_ne : (q * a - p * b : ℤ) ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, abs_zero] at hmul_pos
      linarith
    have hz_abs : (1 : ℤ) ≤ |q * a - p * b| := by
      rcases lt_or_gt_of_ne hz_ne with hneg | hpos'
      · rw [abs_of_neg hneg]; omega
      · rw [abs_of_pos hpos']; omega
    have hz_absR : (1 : ℝ) ≤ |((q * a - p * b : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast hz_abs
    linarith

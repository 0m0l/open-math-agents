import OMAReductions.R_wp_generalized_riemann_hypothesis_for_selberg_class_R2_H2_R1

-- Credit: @longvvy

/-!
# Logarithmic moments inside the half-plane of absolute convergence

We use the full open disc about a complex centre s with radius re s - 1.
On this disc the Dirichlet series is holomorphic and the argument of the
normalised logarithm lies in the disc of radius one about 1. This allows us
to expand the two functions separately without any logarithm product law.
-/

open Filter
open scoped Topology

namespace SelbergLocalExpansion

/-- The signed logarithmic moment in the numerator of the Taylor coefficient. -/
private noncomputable def moment (b : ℕ → ℂ) (s : ℂ) (k : ℕ) : ℂ :=
  ∑' n : ℕ, LSeries.term b s n * (-(Real.log n : ℂ)) ^ k

/-- After k applications of logMul the weight on the nth coefficient is log(n)^k. -/
private lemma iterated_weight (b : ℕ → ℂ) (n k : ℕ) :
    (LSeries.logMul^[k] b) n = (Real.log n : ℂ) ^ k * b n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ']
    rw [Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast, mul_assoc]

/-- Moving the sign inside the series also works for the convention at n = 0. -/
private lemma signed_term (b : ℕ → ℂ) (s : ℂ) (n k : ℕ) :
    (-1 : ℂ) ^ k * LSeries.term (LSeries.logMul^[k] b) s n =
      LSeries.term b s n * (-(Real.log n : ℂ)) ^ k := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero, mul_zero, zero_mul]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, iterated_weight,
    neg_eq_neg_one_mul (Real.log n : ℂ), mul_pow]
  ring

/-- Absolute convergence to the right of 1 puts every such centre strictly
to the right of the abscissa, even when the abscissa is minus infinity. -/
private lemma right_of_abscissa {b : ℕ → ℂ}
    (hb : ∀ s : ℂ, 1 < s.re → LSeriesSummable b s) {s : ℂ} (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv b < (s.re : EReal) := by
  have h : LSeries.abscissaOfAbsConv b ≤ ((1 : ℝ) : EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    exact hb y (by simpa using hy)
  exact lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr hs)

/-- Identify the derivative before taking the Taylor series. This avoids
interchanging an infinite sum over n with the power series over k. -/
private lemma deriv_eq_moment {b : ℕ → ℂ}
    (hb : ∀ s : ℂ, 1 < s.re → LSeriesSummable b s) {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    iteratedDeriv k (LSeries b) s = moment b s k := by
  rw [LSeries_iteratedDeriv k (right_of_abscissa hb hs)]
  unfold LSeries moment
  rw [← tsum_mul_left]
  exact tsum_congr fun n => signed_term b s n k

private lemma disc_in_halfPlane {s w : ℂ} (hw : w ∈ Metric.ball s (s.re - 1)) :
    1 < w.re := by
  have hdist : ‖s - w‖ < s.re - 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.mem_ball.mp hw
  have h := (Complex.re_le_norm (s - w)).trans_lt hdist
  rw [Complex.sub_re] at h
  linarith

/-- The Taylor series on the entire disc of guaranteed convergence. -/
private lemma series_expansion {b : ℕ → ℂ}
    (hb : ∀ s : ℂ, 1 < s.re → LSeriesSummable b s)
    {s z : ℂ} (hs : 1 < s.re) (hz : ‖z‖ < s.re - 1) :
    HasSum (fun k : ℕ => moment b s k / (k.factorial : ℂ) * z ^ k)
      (LSeries b (s + z)) := by
  have hd : DifferentiableOn ℂ (LSeries b) (Metric.ball s (s.re - 1)) := by
    apply (LSeries_differentiableOn b).mono
    intro w hw
    exact right_of_abscissa hb (disc_in_halfPlane hw)
  have hmem : s + z ∈ Metric.ball s (s.re - 1) := by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hz
  have h := Complex.hasSum_taylorSeries_on_ball hd hmem
  refine h.congr_fun ?_
  intro k
  rw [deriv_eq_moment hb hs, add_sub_cancel_left, smul_eq_mul, smul_eq_mul]
  ring

/-- The radius is also small enough for the principal logarithm series. -/
private lemma small_ratio {s z : ℂ} (hs : 1 < s.re) (hz : ‖z‖ < s.re - 1) :
    ‖z / (s - 1)‖ < 1 := by
  have hle : s.re - 1 ≤ ‖s - 1‖ := by
    simpa only [Complex.sub_re, Complex.one_re] using Complex.re_le_norm (s - 1)
  have hpos : 0 < ‖s - 1‖ := (sub_pos.mpr hs).trans_le hle
  rw [norm_div, div_lt_iff₀ hpos, one_mul]
  exact hz.trans_le hle

/-- The coefficient of order zero is zero because the logarithm is
normalised at 1. The algebra below uses no cancellation of the index k. -/
private lemma correction_expansion (m : ℕ) {s z : ℂ}
    (hs : 1 < s.re) (hz : ‖z‖ < s.re - 1) :
    HasSum (fun k : ℕ => -((m : ℂ) * (-1 : ℂ) ^ k / (k * (s - 1) ^ k)) * z ^ k)
      ((m : ℂ) * Complex.log ((s + z - 1) / (s - 1))) := by
  have hne : s - 1 ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he, Complex.one_re] at hs
    exact (lt_irrefl _ hs)
  have harg : (s + z - 1) / (s - 1) = 1 + z / (s - 1) := by
    rw [show s + z - 1 = (s - 1) + z by ring, add_div, div_self hne]
  rw [harg]
  have h := (Complex.hasSum_taylorSeries_log (small_ratio hs hz)).mul_left (m : ℂ)
  refine h.congr_fun ?_
  intro k
  rw [pow_succ, div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Both series converge on the same open disc, so their sum gives the
corrected Taylor coefficients directly. -/
private lemma corrected_expansion {b : ℕ → ℂ}
    (hb : ∀ s : ℂ, 1 < s.re → LSeriesSummable b s)
    (m : ℕ) {s z : ℂ} (hs : 1 < s.re) (hz : ‖z‖ < s.re - 1) :
    HasSum (fun k : ℕ =>
      (moment b s k / (k.factorial : ℂ) -
        (m : ℂ) * (-1 : ℂ) ^ k / (k * (s - 1) ^ k)) * z ^ k)
      (LSeries b (s + z) + m * Complex.log ((s + z - 1) / (s - 1))) := by
  have hL := series_expansion hb hs hz
  have hlog := correction_expansion m hs hz
  refine (hL.add hlog).congr_fun ?_
  intro k
  simp only [sub_eq_add_neg, add_mul]

end SelbergLocalExpansion

open SelbergLocalExpansion

theorem OMA.solution :
    OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R2_H2_R1.H1 := by
  intro b hb N m hN
  have hs : 1 < (N : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < N by omega)
  -- For all allowed integer centres the unit disc in the shift variable
  -- lies inside the common region of convergence of the two expansions.
  have hradius : 1 ≤ (N : ℂ).re - 1 := by
    rw [Complex.natCast_re]
    have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  have hnorm : ‖z‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  exact corrected_expansion hb m hs (hnorm.trans_le hradius)

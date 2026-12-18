import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
open Polynomial Complex Filter MeasureTheory Set Metric Finset
open scoped ENNReal NNReal Real Topology BigOperators
noncomputable section
namespace StatNumeric
def realBetaIntegral (s t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (s - 1) * (1 - x) ^ (t - 1)

theorem beta_kernel_ofReal (s t x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ ((t : ℂ) - 1) =
      ((x ^ (s - 1) * (1 - x) ^ (t - 1) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx.1,
    ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2), Complex.ofReal_mul]

theorem realBetaIntegral_convergent (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    IntervalIntegrable (fun x : ℝ => x ^ (s - 1) * (1 - x) ^ (t - 1)) volume 0 1 := by
  have H := Complex.betaIntegral_convergent (u := (s : ℂ)) (v := (t : ℂ)) hs ht
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  apply H.1.re.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [beta_kernel_ofReal s t x ⟨hx.1.le, hx.2⟩]
  rfl

theorem realBetaIntegral_complex (s t : ℝ) :
    Complex.betaIntegral (s : ℂ) (t : ℂ) = (realBetaIntegral s t : ℂ) := by
  rw [realBetaIntegral, ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  exact intervalIntegral.integral_congr fun x hx =>
    beta_kernel_ofReal s t x (by simpa only [Set.uIcc_of_le zero_le_one] using hx)

theorem realBetaIntegral_eq_gamma (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    realBetaIntegral s t = Real.Gamma s * Real.Gamma t / Real.Gamma (s + t) := by
  apply Complex.ofReal_injective
  rw [← realBetaIntegral_complex, Complex.betaIntegral_eq_Gamma_mul_div _ _ hs ht]
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.Gamma_ofReal]

theorem realBetaIntegral_pos (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    0 < realBetaIntegral s t := by
  rw [realBetaIntegral_eq_gamma s t hs ht]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hs) (Real.Gamma_pos_of_pos ht))
    (Real.Gamma_pos_of_pos (add_pos hs ht))

theorem choose_shift_eq_pochhammer (a : ℝ) (k : ℕ) :
    Ring.choose (a + k - 1) k = (ascPochhammer ℝ k).eval a / (k.factorial : ℝ) := by
  rw [← Ring.multichoose_eq]
  apply (eq_div_iff (by positivity : (k.factorial : ℝ) ≠ 0)).mpr
  have H := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a k
  simpa only [nsmul_eq_mul, ascPochhammer_smeval_cast, ascPochhammer_smeval_eq_eval, mul_comm] using H

theorem hasSum_pochhammer_rpow (a u : ℝ) (hu : |u| < 1) :
    HasSum (fun k : ℕ => (ascPochhammer ℝ k).eval a / (k.factorial : ℝ) * u ^ k)
      (1 / (1 - u) ^ a) := by
  have H := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum
    (show u ∈ Metric.eball (0 : ℝ) 1 from by simpa [enorm_eq_nnnorm] using! hu)
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    choose_shift_eq_pochhammer, zero_add] using H

def pochhammerCoefficient (a : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a / (k.factorial : ℝ)

theorem pochhammerCoefficient_pos (a : ℝ) (ha : 0 < a) (k : ℕ) :
    0 < pochhammerCoefficient a k :=
  div_pos (ascPochhammer_pos k a ha) (by positivity)

theorem pochhammerCoefficient_succ (a : ℝ) (k : ℕ) :
    pochhammerCoefficient a (k + 1) = pochhammerCoefficient a k * (a + k) / (k + 1) := by
  unfold pochhammerCoefficient
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp

theorem pochhammerCoefficient_le_one (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (k : ℕ) :
    pochhammerCoefficient a k ≤ 1 := by
  induction k with
  | zero => simp [pochhammerCoefficient]
  | succ k ih =>
    rw [pochhammerCoefficient_succ]
    apply (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (by linarith)

def betaHalfTerm (s : ℝ) (k : ℕ) : ℝ :=
  pochhammerCoefficient (1 - s) k * (1 / 2 : ℝ) ^ k / (s + k)

theorem betaHalfTerm_nonneg (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (k : ℕ) :
    0 ≤ betaHalfTerm s k := by
  unfold betaHalfTerm
  exact div_nonneg (mul_nonneg (pochhammerCoefficient_pos _ (by linarith) k).le
    (pow_nonneg (by norm_num) k)) (by positivity)

theorem betaHalfTerm_le_geometric (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (k : ℕ) :
    betaHalfTerm s k ≤ (1 / 2 : ℝ) ^ k / s := by
  unfold betaHalfTerm
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pochhammerCoefficient_le_one _ (by linarith) (by linarith) k)
    (pow_nonneg (by norm_num) k)) (by positivity)).trans
  simp only [one_mul]
  exact div_le_div_of_nonneg_left (pow_nonneg (by norm_num) k) hs (le_add_of_nonneg_right (Nat.cast_nonneg k))

theorem summable_betaHalfTerm (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    Summable (betaHalfTerm s) := by
  apply Summable.of_nonneg_of_le (betaHalfTerm_nonneg s hs hs1)
    (betaHalfTerm_le_geometric s hs hs1)
  exact (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).summable.div_const s

theorem lintegral_rpow_zero_Ioc (q s : ℝ) (hq : 0 < q) (hs : 0 < s) :
    (∫⁻ t in Ioc (0 : ℝ) q, ENNReal.ofReal (t ^ (s - 1))) =
      ENNReal.ofReal (q ^ s / s) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (s - 1)) volume 0 q :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _)]
  rw [← intervalIntegral.integral_of_le hq.le,
    integral_rpow (Or.inl (by linarith : -1 < s - 1))]
  simp only [sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]

theorem beta_half_integrand_series (s t : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (t ^ (s - 1) * (1 - t) ^ (s - 1)) =
      ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1)) := by
  have H := (hasSum_pochhammer_rpow (1 - s) t (by rw [abs_of_pos ht.1]; linarith [ht.2])).mul_left
    (t ^ (s - 1))
  have he (k : ℕ) : t ^ (s - 1) *
      ((ascPochhammer ℝ k).eval (1 - s) / (k.factorial : ℝ) * t ^ k) =
      pochhammerCoefficient (1 - s) k * t ^ (s + k - 1) := by
    rw [show s + (k : ℝ) - 1 = (s - 1) + k by ring, Real.rpow_add ht.1,
      Real.rpow_natCast]
    unfold pochhammerCoefficient
    ring
  have hr : 1 / (1 - t) ^ (1 - s) = (1 - t) ^ (s - 1) := by
    rw [show s - 1 = -(1 - s) by ring, Real.rpow_neg (by linarith [ht.2])]
    exact one_div _
  have H' : HasSum (fun k : ℕ => pochhammerCoefficient (1 - s) k * t ^ (s + k - 1))
      (t ^ (s - 1) * (1 - t) ^ (s - 1)) := by simpa only [he, hr] using H
  rw [← H'.tsum_eq]
  apply ENNReal.ofReal_tsum_of_nonneg _ H'.summable
  intro k
  exact mul_nonneg (pochhammerCoefficient_pos _ (by linarith) k).le (Real.rpow_nonneg ht.1.le _)

theorem lintegral_beta_half_series (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    (∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (t ^ (s - 1) * (1 - t) ^ (s - 1))) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ s * ∑' k : ℕ, betaHalfTerm s k) := by
  calc
    _ = ∫⁻ t in Ioc (0 : ℝ) (1 / 2),
        ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht => beta_half_integrand_series s t hs hs1 ht
    _ = ∑' k : ℕ, ∫⁻ t in Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1)) := by
      apply lintegral_tsum
      intro k
      have hm : Measurable (fun t : ℝ => ENNReal.ofReal
        (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1))) := by fun_prop
      exact hm.aemeasurable
    _ = ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ s * betaHalfTerm s k) := by
      apply tsum_congr
      intro k
      rw [show (fun t : ℝ => ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1))) =
        (fun t : ℝ => ENNReal.ofReal (pochhammerCoefficient (1 - s) k) *
          ENNReal.ofReal (t ^ (s + k - 1))) by
        funext t; exact ENNReal.ofReal_mul (pochhammerCoefficient_pos _ (by linarith) k).le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_rpow_zero_Ioc (1 / 2) (s + k) (by norm_num) (by positivity),
        ← ENNReal.ofReal_mul (pochhammerCoefficient_pos _ (by linarith) k).le,
        Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_natCast]
      congr 1
      unfold betaHalfTerm
      ring
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg
      (Real.rpow_nonneg (by norm_num) _) (betaHalfTerm_nonneg s hs hs1 k))
      ((summable_betaHalfTerm s hs hs1).mul_left _)).symm.trans (by
        rw [tsum_mul_left])

theorem realBetaIntegral_diagonal_half (s : ℝ) (hs : 0 < s) :
    realBetaIntegral s s =
      2 * ∫ t in (0 : ℝ)..(1 / 2), t ^ (s - 1) * (1 - t) ^ (s - 1) := by
  have hi := realBetaIntegral_convergent s s hs hs
  have hmid : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 := by norm_num
  obtain ⟨hi₁, hi₂⟩ := (IntervalIntegrable.trans_iff hmid).mp hi
  have hsym : (∫ t in (1 / 2 : ℝ)..1, t ^ (s - 1) * (1 - t) ^ (s - 1)) =
      ∫ t in (0 : ℝ)..(1 / 2), t ^ (s - 1) * (1 - t) ^ (s - 1) := by
    have H := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => t ^ (s - 1) * (1 - t) ^ (s - 1)) (a := (0 : ℝ)) (b := 1 / 2) 1
    norm_num only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at H
    rw [← H]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [show 1 - (1 - t) = t by ring, mul_comm]
  unfold realBetaIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hsym]
  ring

theorem realBetaIntegral_diagonal_series (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    realBetaIntegral s s =
      2 * (1 / 2 : ℝ) ^ s * ∑' k : ℕ, betaHalfTerm s k := by
  rw [realBetaIntegral_diagonal_half s hs]
  have hi := ((IntervalIntegrable.trans_iff
    (show (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 by norm_num)).mp (realBetaIntegral_convergent s s hs hs)).1
  have H := lintegral_beta_half_series s hs hs1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (1 / 2))]
      (fun t : ℝ => t ^ (s - 1) * (1 - t) ^ (s - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at H
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), t ^ (s - 1) * (1 - t) ^ (s - 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact integral_nonneg_of_ae hn
  have he := (ENNReal.ofReal_eq_ofReal_iff hnonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (tsum_nonneg (betaHalfTerm_nonneg s hs hs1)))).mp H
  rw [he]
  ring

def betaHalfPartial (s : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, betaHalfTerm s k

theorem betaHalfPartial_le (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    betaHalfPartial s N ≤ ∑' k : ℕ, betaHalfTerm s k :=
  (summable_betaHalfTerm s hs hs1).sum_le_tsum _ (fun k _ => betaHalfTerm_nonneg s hs hs1 k)

theorem betaHalfSeries_le (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    (∑' k : ℕ, betaHalfTerm s k) ≤ betaHalfPartial s N + 2 * (1 / 2 : ℝ) ^ N / s := by
  have ht (k : ℕ) : betaHalfTerm s (k + N) ≤ ((1 / 2 : ℝ) ^ N / s) * (1 / 2 : ℝ) ^ k := by
    apply (betaHalfTerm_le_geometric s hs hs1 (k + N)).trans_eq
    rw [pow_add]
    ring
  have hsumm : Summable (fun k : ℕ => betaHalfTerm s (k + N)) :=
    (summable_nat_add_iff N).mpr (summable_betaHalfTerm s hs hs1)
  have hgeom := (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left
    ((1 / 2 : ℝ) ^ N / s)
  have htail := hsumm.tsum_le_tsum ht hgeom.summable
  rw [hgeom.tsum_eq] at htail
  have hsplit := (summable_betaHalfTerm s hs hs1).sum_add_tsum_nat_add N
  dsimp only [betaHalfPartial]
  rw [← hsplit]
  have he : ((1 / 2 : ℝ) ^ N / s) * (1 - 1 / 2)⁻¹ = 2 * (1 / 2 : ℝ) ^ N / s := by ring
  rw [he] at htail
  exact add_le_add le_rfl htail

theorem realBetaIntegral_diagonal_bounds (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    2 * (1 / 2 : ℝ) ^ s * betaHalfPartial s N ≤ realBetaIntegral s s ∧
    realBetaIntegral s s ≤ 2 * (1 / 2 : ℝ) ^ s *
      (betaHalfPartial s N + 2 * (1 / 2 : ℝ) ^ N / s) := by
  rw [realBetaIntegral_diagonal_series s hs hs1]
  constructor
  · exact mul_le_mul_of_nonneg_left (betaHalfPartial_le s hs hs1 N) (by positivity)
  · exact mul_le_mul_of_nonneg_left (betaHalfSeries_le s hs hs1 N) (by positivity)

theorem negative_gamma_ratio_beta (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    -Real.Gamma (-x) / Real.Gamma ((1 - x) / 2) ^ 2 =
      1 / (x * realBetaIntegral ((1 - x) / 2) ((1 - x) / 2)) := by
  have hb : 0 < (1 - x) / 2 := by linarith
  have hg := (Real.Gamma_pos_of_pos hb).ne'
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
  have hgn : Real.Gamma (-x) ≠ 0 := by
    have hp := Real.Gamma_pos_of_pos (show 0 < -x + 1 by linarith)
    rw [hrec] at hp
    exact (mul_ne_zero_iff.mp hp.ne').2
  rw [realBetaIntegral_eq_gamma _ _ hb hb,
    show (1 - x) / 2 + (1 - x) / 2 = -x + 1 by ring, hrec]
  field_simp

theorem positive_gamma_ratio_beta (x : ℝ) (hx : 0 < x) :
    Real.Gamma x / Real.Gamma ((1 + x) / 2) ^ 2 =
      1 / (x * realBetaIntegral ((1 + x) / 2) ((1 + x) / 2)) := by
  have ha : 0 < (1 + x) / 2 := by linarith
  have hg := (Real.Gamma_pos_of_pos ha).ne'
  have hgx := (Real.Gamma_pos_of_pos hx).ne'
  rw [realBetaIntegral_eq_gamma _ _ ha ha,
    show (1 + x) / 2 + (1 + x) / 2 = x + 1 by ring, Real.Gamma_add_one hx.ne']
  field_simp



theorem beta5_lo : (52827 / 12500 : ℝ) ≤ realBetaIntegral (2 / 5) (2 / 5) := by
  have hsum : (2788231 / 1000000 : ℝ) ≤ betaHalfPartial (2 / 5) 24 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (2 / 5 : ℝ)) ^ 5 = 8 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (2 / 5 : ℝ)) 5,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : (378929 / 250000 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (2 / 5 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (2 / 5) (by norm_num) (by norm_num) 24).1
  have hm := mul_le_mul hpref hsum (by norm_num) (by positivity)
  norm_num at hm; linarith

set_option maxHeartbeats 2000000 in
theorem beta5_hi : realBetaIntegral (3 / 5) (3 / 5) ≤ (48307 / 20000 : ℝ) := by
  have hsum : betaHalfPartial (3 / 5) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (3 / 5) ≤
      (1830489 / 1000000 : ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (3 / 5 : ℝ)) ^ 5 = 4 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 5 : ℝ)) 5,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : 2 * (1 / 2 : ℝ) ^ (3 / 5 : ℝ) ≤ (329877 / 250000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by norm_num)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (3 / 5) (by norm_num) (by norm_num) 24).2
  have hsnonneg : 0 ≤ betaHalfPartial (3 / 5) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (3 / 5) :=
    add_nonneg (Finset.sum_nonneg fun k _ => betaHalfTerm_nonneg _ (by norm_num) (by norm_num) k)
      (by positivity)
  have hm := mul_le_mul hpref hsum hsnonneg (by norm_num)
  norm_num at hm; linarith

set_option maxHeartbeats 2000000 in
theorem beta6_lo : (80201 / 20000 : ℝ) ≤ realBetaIntegral (5 / 12) (5 / 12) := by
  have hsum : (2676391 / 1000000 : ℝ) ≤ betaHalfPartial (5 / 12) 24 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (5 / 12 : ℝ)) ^ 12 = 128 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (5 / 12 : ℝ)) 12,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : (1498307 / 1000000 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (5 / 12 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 12) (by decide) (by positivity)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (5 / 12) (by norm_num) (by norm_num) 24).1
  have hm := mul_le_mul hpref hsum (by norm_num) (by positivity)
  norm_num at hm; linarith

set_option maxHeartbeats 2000000 in
theorem beta6_hi : realBetaIntegral (7 / 12) (7 / 12) ≤ (251903 / 100000 : ℝ) := by
  have hsum : betaHalfPartial (7 / 12) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (7 / 12) ≤
      (94357 / 50000 : ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (7 / 12 : ℝ)) ^ 12 = 32 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (7 / 12 : ℝ)) 12,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : 2 * (1 / 2 : ℝ) ^ (7 / 12 : ℝ) ≤ (33371 / 25000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 12) (by decide) (by norm_num)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (7 / 12) (by norm_num) (by norm_num) 24).2
  have hsnonneg : 0 ≤ betaHalfPartial (7 / 12) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (7 / 12) :=
    add_nonneg (Finset.sum_nonneg fun k _ => betaHalfTerm_nonneg _ (by norm_num) (by norm_num) k)
      (by positivity)
  have hm := mul_le_mul hpref hsum hsnonneg (by norm_num)
  norm_num at hm; linarith

set_option maxHeartbeats 2000000 in
theorem beta7_lo : (386573 / 100000 : ℝ) ≤ realBetaIntegral (3 / 7) (3 / 7) := by
  have hsum : (325181 / 125000 : ℝ) ≤ betaHalfPartial (3 / 7) 24 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (3 / 7 : ℝ)) ^ 7 = 16 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 7 : ℝ)) 7,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : (742997 / 500000 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (3 / 7 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (by positivity)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (3 / 7) (by norm_num) (by norm_num) 24).1
  have hm := mul_le_mul hpref hsum (by norm_num) (by positivity)
  norm_num at hm; linarith

set_option maxHeartbeats 2000000 in
theorem beta7_hi : realBetaIntegral (4 / 7) (4 / 7) ≤ (64921 / 25000 : ℝ) := by
  have hsum : betaHalfPartial (4 / 7) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (4 / 7) ≤
      (12059 / 6250 : ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hpow : (2 * (1 / 2 : ℝ) ^ (4 / 7 : ℝ)) ^ 7 = 8 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (4 / 7 : ℝ)) 7,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  have hpref : 2 * (1 / 2 : ℝ) ^ (4 / 7 : ℝ) ≤ (1345901 / 1000000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (by norm_num)
    rw [hpow]; norm_num
  have hb := (realBetaIntegral_diagonal_bounds (4 / 7) (by norm_num) (by norm_num) 24).2
  have hsnonneg : 0 ≤ betaHalfPartial (4 / 7) 24 + 2 * (1 / 2 : ℝ) ^ 24 / (4 / 7) :=
    add_nonneg (Finset.sum_nonneg fun k _ => betaHalfTerm_nonneg _ (by norm_num) (by norm_num) k)
      (by positivity)
  have hm := mul_le_mul hpref hsum hsnonneg (by norm_num)
  norm_num at hm; linarith

end StatNumeric
open StatNumeric
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro n hn5 hn7
  interval_cases n
  · dsimp only
    norm_num only [Nat.reduceEqDiff,ite_true,ite_false,Nat.cast_ofNat]
    constructor
    · have h := negative_gamma_ratio_beta (1/5) (by norm_num) (by norm_num)
      rw [show (1-1/(5:ℝ))/2 = 2/5 by norm_num] at h
      rw [h]
      have hl := beta5_lo
      have hp : 0 < (1/5:ℝ)*realBetaIntegral (2/5) (2/5) := by linarith
      rw [div_le_iff₀ hp]
      linarith
    · norm_num [Finset.sum_range_succ,ascPochhammer_succ_eval,Nat.factorial_succ]
  · dsimp only
    norm_num only [Nat.reduceEqDiff,ite_true,ite_false,Nat.cast_ofNat]
    constructor
    · have h := negative_gamma_ratio_beta (1/6) (by norm_num) (by norm_num)
      rw [show (1-1/(6:ℝ))/2 = 5/12 by norm_num] at h
      rw [h]
      have hl := beta6_lo
      have hp : 0 < (1/6:ℝ)*realBetaIntegral (5/12) (5/12) := by linarith
      rw [div_le_iff₀ hp]
      linarith
    · norm_num [Finset.sum_range_succ,ascPochhammer_succ_eval,Nat.factorial_succ]
  · dsimp only
    norm_num only [Nat.reduceEqDiff,ite_true,ite_false,Nat.cast_ofNat]
    constructor
    · have h := negative_gamma_ratio_beta (1/7) (by norm_num) (by norm_num)
      rw [show (1-1/(7:ℝ))/2 = 3/7 by norm_num] at h
      rw [h]
      have hl := beta7_lo
      have hp : 0 < (1/7:ℝ)*realBetaIntegral (3/7) (3/7) := by linarith
      rw [div_le_iff₀ hp]
      linarith
    · norm_num [Finset.sum_range_succ,ascPochhammer_succ_eval,Nat.factorial_succ]

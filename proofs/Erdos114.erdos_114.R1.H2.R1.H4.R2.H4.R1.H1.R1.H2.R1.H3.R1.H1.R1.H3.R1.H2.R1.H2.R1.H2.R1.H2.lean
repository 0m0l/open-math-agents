import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

noncomputable section
section





open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal

namespace EHP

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
    beta_kernel_ofReal s t x (by simpa only [uIcc_of_le zero_le_one] using hx)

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

theorem realBetaIntegral_add_one_left (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    realBetaIntegral (s + 1) t = s / (s + t) * realBetaIntegral s t := by
  rw [realBetaIntegral_eq_gamma (s + 1) t (by linarith) ht,
    realBetaIntegral_eq_gamma s t hs ht,
    show s + 1 + t = (s + t) + 1 by ring,
    Real.Gamma_add_one hs.ne', Real.Gamma_add_one (add_pos hs ht).ne']
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem realBetaIntegral_add_nat (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (k : ℕ) :
    realBetaIntegral (s + k) t =
      (ascPochhammer ℝ k).eval s / (ascPochhammer ℝ k).eval (s + t) * realBetaIntegral s t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      realBetaIntegral_add_one_left (s + k) t (by positivity) ht, ih,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have h₁ : s + (k : ℝ) + t ≠ 0 := by positivity
    have h₂ : s + t + (k : ℝ) ≠ 0 := by positivity
    have h₃ := (ascPochhammer_pos k (s + t) (add_pos hs ht)).ne'
    field_simp
    ring

theorem realBetaIntegral_unit_sum_moment (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (k : ℕ) :
    realBetaIntegral (a + k) (1 - a) =
      (ascPochhammer ℝ k).eval a / (k.factorial : ℝ) * realBetaIntegral a (1 - a) := by
  rw [realBetaIntegral_add_nat a (1 - a) ha (by linarith) k]
  simp only [add_sub_cancel, ascPochhammer_eval_one]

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

end EHP

end
section





open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal

namespace EHP

def pochhammerCoefficient (a : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a / (k.factorial : ℝ)

theorem pochhammerCoefficient_pos (a : ℝ) (ha : 0 < a) (k : ℕ) :
    0 < pochhammerCoefficient a k :=
  div_pos (ascPochhammer_pos k a ha) (by positivity)

def hypergeometricSquareSeries (a u : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient a k ^ 2 * u ^ k)

theorem lintegral_beta_kernel (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ (s - 1) * (1 - x) ^ (t - 1))) =
      ENNReal.ofReal (realBetaIntegral s t) := by
  rw [realBetaIntegral, intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_eq_lintegral_ofReal (realBetaIntegral_convergent s t hs ht).1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)

theorem euler_integrand_series (a u t : ℝ) (ha : 0 < a)
    (hu : 0 ≤ u) (hu1 : u < 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a) =
      ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient a k * u ^ k *
        (t ^ (a + k - 1) * (1 - t) ^ (-a))) := by
  have hut : |u * t| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hu ht.1.le)]
    exact (mul_le_of_le_one_right hu ht.2).trans_lt hu1
  have H := (hasSum_pochhammer_rpow a (u * t) hut).mul_left
    (t ^ (a - 1) * (1 - t) ^ (-a))
  have he (k : ℕ) : t ^ (a - 1) * (1 - t) ^ (-a) *
      ((ascPochhammer ℝ k).eval a / (k.factorial : ℝ) * (u * t) ^ k) =
      pochhammerCoefficient a k * u ^ k * (t ^ (a + k - 1) * (1 - t) ^ (-a)) := by
    rw [show a + (k : ℝ) - 1 = (a - 1) + k by ring,
      Real.rpow_add ht.1, Real.rpow_natCast, mul_pow]
    dsimp only [pochhammerCoefficient]
    ring
  have H' : HasSum (fun k : ℕ => pochhammerCoefficient a k * u ^ k *
        (t ^ (a + k - 1) * (1 - t) ^ (-a)))
      (t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a) := by
    simpa only [he, mul_one_div] using H
  rw [← H'.tsum_eq]
  apply ENNReal.ofReal_tsum_of_nonneg _ H'.summable
  intro k
  exact mul_nonneg (mul_nonneg (pochhammerCoefficient_pos a ha k).le (pow_nonneg hu k))
    (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))

/-- Euler's integral for the particular hypergeometric series in the
parameter Parseval formula, proved by nonnegative termwise integration. -/
theorem hypergeometricSquareSeries_euler (a u : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hu : 0 ≤ u) (hu1 : u < 1) :
    (∫⁻ t in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a)) =
      ENNReal.ofReal (realBetaIntegral a (1 - a)) * hypergeometricSquareSeries a u := by
  have hbeta : 0 < realBetaIntegral a (1 - a) := realBetaIntegral_pos a (1 - a) ha (by linarith)
  calc
    _ = ∫⁻ t in Ioc (0 : ℝ) 1,
        ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient a k * u ^ k *
          (t ^ (a + k - 1) * (1 - t) ^ (-a))) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      exact fun t ht => euler_integrand_series a u t ha hu hu1 ht
    _ = ∑' k : ℕ, ∫⁻ t in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (pochhammerCoefficient a k * u ^ k *
          (t ^ (a + k - 1) * (1 - t) ^ (-a))) := by
      apply lintegral_tsum
      intro k
      have hm : Measurable (fun t : ℝ => ENNReal.ofReal (pochhammerCoefficient a k * u ^ k *
          (t ^ (a + k - 1) * (1 - t) ^ (-a)))) := by fun_prop
      exact hm.aemeasurable
    _ = ∑' k : ℕ, ENNReal.ofReal (realBetaIntegral a (1 - a)) *
        ENNReal.ofReal (pochhammerCoefficient a k ^ 2 * u ^ k) := by
      apply tsum_congr
      intro k
      have hc : 0 ≤ pochhammerCoefficient a k * u ^ k :=
        mul_nonneg (pochhammerCoefficient_pos a ha k).le (pow_nonneg hu k)
      simp_rw [ENNReal.ofReal_mul hc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have Hb := lintegral_beta_kernel (a + k) (1 - a) (by positivity) (by linarith)
      rw [show 1 - a - 1 = -a by ring] at Hb
      rw [Hb, realBetaIntegral_unit_sum_moment a ha ha1 k]
      change ENNReal.ofReal (pochhammerCoefficient a k * u ^ k) *
        ENNReal.ofReal (pochhammerCoefficient a k * realBetaIntegral a (1 - a)) = _
      rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hbeta.le]
      congr 1
      ring
    _ = _ := ENNReal.tsum_mul_left

end EHP

end
section





open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

namespace EHP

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

end EHP

end
section





open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

namespace EHP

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

end EHP

end
namespace EHP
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


end EHP




open Polynomial
open scoped BigOperators

namespace EHP

set_option maxHeartbeats 1200000 in
private theorem octic_beta_lower :
    (376253741/100000000 : ℝ) ≤ realBetaIntegral (7/16) (7/16) := by
  have hp : (2*(1/2 : ℝ)^(7/16 : ℝ))^16 = 512 := by
    rw [mul_pow, ←Real.rpow_natCast ((1/2 : ℝ)^(7/16 : ℝ)) 16,
      ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [Real.rpow_natCast]
  have hfac : (73841307/50000000 : ℝ) ≤ 2*(1/2 : ℝ)^(7/16 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=16) (by decide) (by positivity)
    rw [hp]
    norm_num
  have hpart : (254771859/100000000 : ℝ) ≤ betaHalfPartial (7/16) 20 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hh := (mul_le_mul hfac hpart (by norm_num) (by positivity)).trans
    (realBetaIntegral_diagonal_bounds (7/16) (by norm_num) (by norm_num) 20).1
  linarith only [hh]


end EHP
open Polynomial
theorem Arc2OcticEnergy : (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2)/(2*Real.pi)-1 ≤ (21263/10000:ℝ) := by
  have hb := EHP.octic_beta_lower
  have hid := EHP.negative_gamma_ratio_beta (1/(8:ℝ)) (by norm_num) (by norm_num)
  norm_num only [show (1-(1/(8:ℝ)))/2 = 7/16 by norm_num] at hid
  have hden : 0 < EHP.realBetaIntegral (7/16) (7/16) := by linarith
  have hdiv := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (0:ℝ) < 376253741/100000000) hb).trans
    (by norm_num : (8:ℝ)/(376253741/100000000) ≤ 21263/10000)
  change (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2)/(2*Real.pi)-1 ≤ (21263/10000:ℝ)
  have he : (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2)/(2*Real.pi)-1 =
      -Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2 := by field_simp [Real.pi_ne_zero]; ring
  rw [he]
  norm_num only [show (1-(1/(8:ℝ)))/2 = 7/16 by norm_num]
  rw [hid]
  have heq : 1 / (1 / (8:ℝ) * EHP.realBetaIntegral (7/16) (7/16)) = (8:ℝ) / EHP.realBetaIntegral (7/16) (7/16) := by
    field_simp [hden.ne']
  rw [heq]
  exact hdiv

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro τ hτp ht
  have hτ := hτp.le
  change ((τ*3/Real.sqrt (1-(τ*3)^2)) + (τ*3/Real.sqrt (1-(τ*3)^2))^2) * ((2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2) * (3/2:ℝ)^(1/8:ℝ)/(1-(1/8:ℝ))) + (1+(1/8:ℝ))*τ^2*(3:ℝ)^(2+(1/8:ℝ))/(2+(1/8:ℝ)) ≤ 1/8
  have ht2 := pow_le_pow_left₀ hτ ht 2
  have hrad : 0≤1-(τ*3)^2 := by nlinarith only [ht2]
  have hd : 19/20 ≤ Real.sqrt (1-(τ*3)^2) := by
    nlinarith only [Real.sq_sqrt hrad,Real.sqrt_nonneg (1-(τ*3)^2),ht2]
  have he : τ*3/Real.sqrt (1-(τ*3)^2) ≤ 1/250 := by
    apply (div_le_iff₀ (by linarith only [hd])).mpr
    linarith only [hd,ht]
  have ha : 0≤τ*3/Real.sqrt (1-(τ*3)^2) := by positivity
  have hef : ((τ*3/Real.sqrt (1-(τ*3)^2))+(τ*3/Real.sqrt (1-(τ*3)^2))^2) ≤ 1/250+(1/250:ℝ)^2 := by
    linarith only [he,pow_le_pow_left₀ ha he 2]
  have hU : (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2) ≤ 20 := by
    have h := (div_le_iff₀ Real.two_pi_pos).mp
      (show (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2)/(2*Real.pi) ≤ 1+21263/10000 by linarith only [Arc2OcticEnergy])
    linarith only [h,Real.pi_lt_d4]
  have hs : (3/2:ℝ)^(1/8:ℝ) ≤ 9/8 := by
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 8,←Real.rpow_mul (by norm_num : (0:ℝ)≤3/2)]
    norm_num
  have hM : (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2)*(3/2:ℝ)^(1/8:ℝ)/(1-(1/8:ℝ)) ≤ 26 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<1-1/8)).mpr
    have h := mul_le_mul hU hs (Real.rpow_nonneg (by norm_num : (0:ℝ)≤3/2) _) (by norm_num)
    linarith only [h]
  have hU0 : 0 ≤ (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2) := by
    have hg := Real.Gamma_add_one (by norm_num : -(1 / (8 : ℝ)) ≠ 0)
    have hp := Real.Gamma_pos_of_pos (by norm_num : 0 < -(1 / (8 : ℝ)) + 1)
    rw [hg] at hp
    have hneg : Real.Gamma (-(1 / (8 : ℝ))) ≤ 0 := by nlinarith only [hp]
    have hd := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * Real.pi) hneg) (sq_nonneg (Real.Gamma ((1 - 1 / (8 : ℝ)) / 2)))
    linarith [Real.pi_pos]
  have hM0 : 0≤(2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2)*(3/2:ℝ)^(1/8:ℝ)/(1-(1/8:ℝ)) :=
    div_nonneg (mul_nonneg hU0 (by positivity)) (by norm_num)
  have hfirst := mul_le_mul hef hM hM0 (by norm_num)
  have hpow : (3:ℝ)^(2+(1/8:ℝ)) ≤ 27 := by
    calc
      _ ≤ (3:ℝ)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have hsecond := mul_le_mul ht2 hpow (by positivity) (by positivity)
  have hsecond' := mul_le_mul_of_nonneg_left hsecond
    (by norm_num : (0:ℝ)≤(1+1/8)/(2+1/8))
  calc
    _ = ((τ*3/Real.sqrt (1-(τ*3)^2))+(τ*3/Real.sqrt (1-(τ*3)^2))^2)*((2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2)*(3/2:ℝ)^(1/8:ℝ)/(1-1/8)) +
      ((1+1/8)/(2+1/8):ℝ)*(τ^2*(3:ℝ)^(2+(1/8:ℝ))) := by ring
    _ ≤ _ := add_le_add hfirst hsecond'
    _ ≤ _ := by norm_num


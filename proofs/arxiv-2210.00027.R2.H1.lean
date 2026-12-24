import OMAReductions.R_arxiv_2210_00027_R2
import Mathlib

namespace Arxiv2210Team
open Real Set Filter MeasureTheory Finset
open scoped Topology ComplexConjugate Matrix

private lemma exp_I_mul_re (φ : ℝ) : (Complex.exp (Complex.I * φ)).re = Real.cos φ := by
  rw [mul_comm, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma exp_I_mul_im (φ : ℝ) : (Complex.exp (Complex.I * φ)).im = Real.sin φ := by
  rw [mul_comm, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma exp_I_mul_two_pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
  rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

/-!
Module 2: Nonnegative logarithmic determinant defect Psi(A, B, x, y) for
Hermitian A, B with nilpotent T = A + i B, elementary 1D Jensen formula,
Weyl's Hermitian eigenvalue perturbation bound, and exact 1D coordinate
projections yielding Tr |A|^p and Tr |B|^p as 2D integrals against Psi.
-/

/-! ### Section 1: Elementary 1D Jensen formula -/

/-- For 0 <= r < 1, int_0^{2pi} log ‖1 - r exp(i phi)‖ dphi = 0. -/
private lemma integral_log_norm_one_sub_exp_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)‖ = 0 := by
  by_cases hrz : r = 0
  · subst hrz; simp
  have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
  -- Express log ‖1 - r e^{i φ}‖ = -(∑' k : ℕ, r^(k+1) / (k+1) * cos ((k+1) * φ))
  -- by integrating F'(t) = (-2 cos φ + 2 t) / (1 - 2 t cos φ + t^2) = -2 ∑' k, t^k cos((k+1) φ) from 0 to r.
  have hseries : ∀ φ : ℝ,
      Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)‖ =
        -∑' k : ℕ, (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
    intro φ
    have hnorm_sq : ∀ t : ℝ,
        ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * φ)‖ ^ 2 =
          1 - 2 * t * Real.cos φ + t ^ 2 := by
      intro t
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : ((1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * φ)).re = 1 - t * Real.cos φ := by
        simp [exp_I_mul_re]
      have him : ((1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * φ)).im = -(t * Real.sin φ) := by
        simp [exp_I_mul_im]
      rw [hre, him]
      have hsc := Real.sin_sq_add_cos_sq φ
      linear_combination t ^ 2 * hsc
    have hpos : ∀ t ∈ Icc (0 : ℝ) r, 0 < 1 - 2 * t * Real.cos φ + t ^ 2 := by
      intro t ht
      have h1 : (1 - t) ^ 2 ≤ 1 - 2 * t * Real.cos φ + t ^ 2 := by
        have hcos : Real.cos φ ≤ 1 := Real.cos_le_one φ
        nlinarith [ht.1]
      have h2 : 0 < (1 - t) ^ 2 := sq_pos_of_pos (by linarith [ht.2])
      linarith
    have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) r,
        HasDerivAt (fun s => Real.log (1 - 2 * s * Real.cos φ + s ^ 2))
          ((-2 * Real.cos φ + 2 * t) / (1 - 2 * t * Real.cos φ + t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hr0] at ht
      have hd1 : HasDerivAt (fun s => 1 - 2 * s * Real.cos φ + s ^ 2)
          (-2 * Real.cos φ + 2 * t) t := by
        have ha : HasDerivAt (fun s => 1 - 2 * s * Real.cos φ) (-2 * Real.cos φ) t :=
          ((((hasDerivAt_id t).const_mul 2).mul_const (Real.cos φ)).const_sub 1).congr_deriv (by ring)
        have hb : HasDerivAt (fun s => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        exact (ha.add hb).congr_deriv (by ring)
      exact hd1.log (hpos t ht).ne'
    have hF_int : IntervalIntegrable
        (fun t => (-2 * Real.cos φ + 2 * t) / (1 - 2 * t * Real.cos φ + t ^ 2)) volume 0 r := by
      refine ContinuousOn.intervalIntegrable_of_Icc hr0 fun t ht => ?_
      have h1 : ContinuousAt (fun s => -2 * Real.cos φ + 2 * s) t := by fun_prop
      have h2 : ContinuousAt (fun s => 1 - 2 * s * Real.cos φ + s ^ 2) t := by fun_prop
      exact (h1.div h2 (hpos t ht).ne').continuousWithinAt
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
    have hF0 : Real.log (1 - 2 * 0 * Real.cos φ + 0 ^ 2) = 0 := by norm_num
    rw [hF0, sub_zero] at hFTC
    -- Expand integrand as -2 * ∑' k, t^k * cos ((k+1) * φ) via geometric series on ℂ
    have hgeom : ∀ t ∈ Icc (0 : ℝ) r,
        (-2 * Real.cos φ + 2 * t) / (1 - 2 * t * Real.cos φ + t ^ 2) =
          -2 * ∑' k : ℕ, t ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
      intro t ht
      set z : ℂ := (t : ℂ) * Complex.exp (Complex.I * φ)
      have hz_norm : ‖z‖ < 1 := by
        dsimp only [z]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1,
          Complex.norm_exp_I_mul_ofReal, mul_one]
        linarith [ht.2]
      have hgs := (hasSum_geometric_of_norm_lt_one hz_norm).mul_left (Complex.exp (Complex.I * φ))
      have hre_sum : HasSum (fun k : ℕ => (Complex.exp (Complex.I * φ) * z ^ k).re)
          ((Complex.exp (Complex.I * φ) * (1 - z)⁻¹).re) :=
        Complex.reCLM.hasSum hgs
      have hterm : ∀ k : ℕ, (Complex.exp (Complex.I * φ) * z ^ k).re =
          t ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
        intro k
        dsimp only [z]
        rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc,
          ← Complex.exp_add]
        have hexp : Complex.I * ↑φ + ↑k * (Complex.I * ↑φ) = Complex.I * ↑(((k + 1 : ℕ) : ℝ) * φ) := by
          push_cast; ring
        rw [hexp, ← Complex.ofReal_pow, Complex.re_ofReal_mul, exp_I_mul_re]
      have hval : (Complex.exp (Complex.I * φ) * (1 - z)⁻¹).re =
          (Real.cos φ - t) / (1 - 2 * t * Real.cos φ + t ^ 2) := by
        rw [Complex.inv_def, ← mul_assoc, mul_comm (Complex.exp (Complex.I * φ) * conj (1 - z)),
          Complex.re_ofReal_mul, ← div_eq_inv_mul]
        have hnsq : Complex.normSq (1 - z) = 1 - 2 * t * Real.cos φ + t ^ 2 := by
          rw [← Complex.sq_norm]; exact hnorm_sq t
        rw [hnsq]
        congr 1
        dsimp only [z]
        rw [map_sub, map_one, map_mul, Complex.conj_ofReal]
        simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
          Complex.mul_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im, exp_I_mul_re, exp_I_mul_im]
        have hsc := Real.sin_sq_add_cos_sq φ
        linear_combination -t * hsc
      simp_rw [hterm] at hre_sum
      rw [hre_sum.tsum_eq, hval]
      ring
    -- Swap integral over [0, r] with tsum over k : ℕ
    have hswap : ∫ t in (0 : ℝ)..r, (-2 * ∑' k : ℕ, t ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * φ)) =
        -2 * ∑' k : ℕ, (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_of_le hr0]
      have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm
        (μ := volume.restrict (Ioc 0 r))
        (F := fun k t => t ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * φ))
        (fun k => (by fun_prop : Continuous fun t : ℝ => t ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * φ)).integrableOn_Ioc) ?_
      · rw [← htsum_eq]
        congr 1; ext k
        rw [← intervalIntegral.integral_of_le hr0, intervalIntegral.integral_mul_const,
          integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
        push_cast; rfl
      · refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
          (fun k => ?_) ((summable_geometric_of_lt_one hr0 hr1).mul_left r)
        calc ∫ t in Ioc 0 r, ‖t ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * φ)‖
            ≤ ∫ _ in Ioc 0 r, r ^ k := by
              refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => ?_
              · exact (by fun_prop : Continuous fun t : ℝ => ‖t ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * φ)‖).integrableOn_Ioc
              · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le k)]
                exact mul_le_of_le_one_right (pow_nonneg ht.1.le k) (Real.abs_cos_le_one _)
                  |>.trans (pow_le_pow_left₀ ht.1.le ht.2 k)
          _ = r * r ^ k := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hr0, sub_zero]
    have hlog_eq : Real.log (1 - 2 * r * Real.cos φ + r ^ 2) =
        -2 * ∑' k : ℕ, (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
      rw [← hFTC, ← hswap]
      exact intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hr0] at ht; exact hgeom t ht
    have hnorm_pos : 0 < ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)‖ := by
      have hsq := hnorm_sq r
      have hp := hpos r ⟨hr0, le_rfl⟩
      rw [← hsq] at hp
      exact lt_of_le_of_ne (norm_nonneg _) fun h => by rw [← h] at hp; norm_num at hp
    have h2log : 2 * Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)‖ =
        Real.log (1 - 2 * r * Real.cos φ + r ^ 2) := by
      rw [← hnorm_sq r, Real.log_pow]; ring
    linarith
  -- Now integrate the uniformly convergent cosine series over [0, 2pi]
  simp_rw [hseries]
  rw [intervalIntegral.integral_neg, neg_eq_zero, intervalIntegral.integral_of_le (by positivity)]
  have htsum_phi := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioc 0 (2 * Real.pi)))
    (F := fun k φ => (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ))
    (fun k => (by fun_prop : Continuous fun φ : ℝ =>
      (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ)).integrableOn_Ioc) ?_
  · rw [← htsum_phi]
    have hzero : ∀ k : ℕ,
        ∫ φ in Ioc (0 : ℝ) (2 * Real.pi),
          (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) = 0 := by
      intro k
      rw [← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const_mul]
      have hcos : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (((k + 1 : ℕ) : ℝ) * φ) = 0 := by
        set m : ℝ := ((k + 1 : ℕ) : ℝ)
        have hm : m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hd : ∀ φ ∈ uIcc (0 : ℝ) (2 * Real.pi),
            HasDerivAt (fun t => Real.sin (m * t) / m) (Real.cos (m * φ)) φ := fun φ _ => by
          have hl : HasDerivAt (fun t => m * t) m φ := by
            simpa using (hasDerivAt_id φ).const_mul m
          refine (((Real.hasDerivAt_sin (m * φ)).comp φ hl).div_const m).congr_deriv ?_
          field_simp [hm]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        have hsin0 : Real.sin (m * 0) = 0 := by simp
        have hsin2 : Real.sin (m * (2 * Real.pi)) = 0 := by
          dsimp only [m]
          rw [show ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (k + 1) : ℕ) : ℝ) * Real.pi by
            push_cast; ring, Real.sin_nat_mul_pi]
        rw [hsin0, hsin2]; ring
      rw [hcos, mul_zero]
    simp_rw [hzero]
    simp
  · refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_left (2 * Real.pi))
    calc ∫ φ in Ioc (0 : ℝ) (2 * Real.pi),
          ‖(r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ)‖
        ≤ ∫ _ in Ioc (0 : ℝ) (2 * Real.pi), r * r ^ k := by
          refine setIntegral_mono_on ?_ (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun φ _ => ?_
          · exact (by fun_prop : Continuous fun φ : ℝ =>
              ‖(r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ)‖).integrableOn_Ioc
          · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (pow_nonneg hr0 _),
              abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k))]
            have hdiv : r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ r ^ (k + 1) :=
              div_le_self (pow_nonneg hr0 _) (by exact_mod_cast Nat.succ_pos k)
            calc r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * |Real.cos (((k + 1 : ℕ) : ℝ) * φ)|
                ≤ r ^ (k + 1) * 1 := mul_le_mul hdiv (Real.abs_cos_le_one _) (abs_nonneg _)
                  (pow_nonneg hr0 _)
              _ = r * r ^ k := by rw [mul_one, pow_succ']
      _ = 2 * Real.pi * (r * r ^ k) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by positivity), sub_zero]

/-- Elementary integrability of Real.log on [0, c] for any c >= 0 via |log x| <= c + 2 * x^(-1/2). -/
lemma intervalIntegrable_log_zero_to {c : ℝ} (hc : 0 ≤ c) :
    IntervalIntegrable Real.log volume 0 c := by
  have hrpow : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 c :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
  have hdom : IntervalIntegrable (fun x : ℝ => c + 2 * x ^ (-(1 / 2 : ℝ))) volume 0 c :=
    intervalIntegrable_const.add (hrpow.const_mul 2)
  refine hdom.mono_fun' Real.measurable_log.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Set.uIoc_of_le hc] at hx
  rw [Real.norm_eq_abs, abs_le]
  have hxpos : 0 < x := hx.1
  have hup : Real.log x ≤ c :=
    le_trans (Real.log_le_sub_one_of_pos hxpos) (by linarith [hx.2])
  have hlow : -(2 * x ^ (-(1 / 2 : ℝ))) ≤ Real.log x := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (-(1 / 2 : ℝ)))
    rw [Real.log_rpow hxpos] at h1
    linarith
  have hrnn : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hxpos.le _
  exact ⟨by linarith, by linarith⟩

/-- Integrability of log ‖1 - exp(i phi)‖ on [0, 2pi]. -/
private lemma intervalIntegrable_log_norm_one_sub_exp :
    IntervalIntegrable (fun φ : ℝ => Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖)
      volume 0 (2 * Real.pi) := by
  have hnorm_eq : ∀ φ : ℝ, ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ = 2 * |Real.sin (φ / 2)| := by
    intro φ
    have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ ^ 2 = (2 * |Real.sin (φ / 2)|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs]
      have hre : ((1 : ℂ) - Complex.exp (Complex.I * φ)).re = 1 - Real.cos φ := by
        simp [exp_I_mul_re]
      have him : ((1 : ℂ) - Complex.exp (Complex.I * φ)).im = -Real.sin φ := by
        simp [exp_I_mul_im]
      rw [hre, him]
      have hsc := Real.sin_sq_add_cos_sq φ
      have hhalf : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
        have := Real.cos_two_mul' (φ / 2)
        have h2 : 2 * (φ / 2) = φ := by ring
        rw [h2] at this
        have hsc2 := Real.sin_sq_add_cos_sq (φ / 2)
        linarith
      linear_combination hsc - 2 * hhalf
    nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I * φ)), abs_nonneg (Real.sin (φ / 2))]
  have hmeas : AEStronglyMeasurable
      (fun φ : ℝ => Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖)
      (volume.restrict (uIoc 0 (2 * Real.pi))) := by
    have hm : Measurable (fun φ : ℝ => Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖) := by
      fun_prop
    exact hm.aestronglyMeasurable
  have hdom : IntervalIntegrable
      (fun φ : ℝ => Real.log 2 + |Real.log (φ / Real.pi)| + |Real.log ((2 * Real.pi - φ) / Real.pi)|)
      volume 0 (2 * Real.pi) := by
    have hlog0 : IntervalIntegrable Real.log volume 0 (2 * Real.pi) :=
      intervalIntegrable_log_zero_to (by positivity)
    have hlog1 : IntervalIntegrable (fun φ : ℝ => Real.log (φ / Real.pi)) volume 0 (2 * Real.pi) := by
      have h1 : IntervalIntegrable (fun φ : ℝ => Real.log φ - Real.log Real.pi) volume 0 (2 * Real.pi) :=
        hlog0.sub intervalIntegrable_const
      refine h1.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with φ hφ
      rw [Set.uIoc_of_le (by positivity)] at hφ
      exact (Real.log_div hφ.1.ne' Real.pi_pos.ne').symm
    have hlog2 : IntervalIntegrable (fun φ : ℝ => Real.log ((2 * Real.pi - φ) / Real.pi))
        volume 0 (2 * Real.pi) := by
      have h1 : IntervalIntegrable (fun φ : ℝ => Real.log (2 * Real.pi - φ) - Real.log Real.pi)
          volume 0 (2 * Real.pi) := by
        have hsub : IntervalIntegrable (fun φ : ℝ => Real.log (2 * Real.pi - φ)) volume 0 (2 * Real.pi) := by
          simpa using (hlog0.comp_sub_left (2 * Real.pi)).symm
        exact hsub.sub intervalIntegrable_const
      refine h1.congr_ae ?_
      have hne0 : ∀ᵐ φ : ℝ ∂volume, φ ≠ 2 * Real.pi := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne0] with φ hφ hφne
      rw [Set.uIoc_of_le (by positivity)] at hφ
      have hpos : 2 * Real.pi - φ ≠ 0 := sub_ne_zero.mpr (Ne.symm hφne)
      exact (Real.log_div hpos Real.pi_pos.ne').symm
    exact (intervalIntegrable_const.add hlog1.abs).add hlog2.abs
  refine hdom.mono_fun' hmeas ?_
  have hne0 : ∀ᵐ φ : ℝ ∂volume, φ ≠ 2 * Real.pi := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne0] with φ hφ hφne
  rw [Set.uIoc_of_le (by positivity)] at hφ
  rw [Real.norm_eq_abs, hnorm_eq φ]
  have hφlt : φ < 2 * Real.pi := lt_of_le_of_ne hφ.2 hφne
  have hsin_pos : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith)
  have hsin_le : 2 * |Real.sin (φ / 2)| ≤ 2 := by
    rw [abs_of_pos hsin_pos]; linarith [Real.sin_le_one (φ / 2)]
  have hlow : min (φ / Real.pi) ((2 * Real.pi - φ) / Real.pi) ≤ 2 * |Real.sin (φ / 2)| := by
    rw [abs_of_pos hsin_pos]
    by_cases hmid : φ ≤ Real.pi
    · have h1 := Real.mul_le_sin (by linarith [hφ.1] : 0 ≤ φ / 2) (by linarith : φ / 2 ≤ Real.pi / 2)
      have h2 : φ / Real.pi ≤ 2 * Real.sin (φ / 2) := by
        have : 2 / Real.pi * (φ / 2) = φ / Real.pi := by ring
        linarith
      exact le_trans (min_le_left _ _) h2
    · push Not at hmid
      have h1 := Real.mul_le_sin (by linarith : 0 ≤ Real.pi - φ / 2)
        (by linarith : Real.pi - φ / 2 ≤ Real.pi / 2)
      rw [Real.sin_pi_sub] at h1
      have h2 : (2 * Real.pi - φ) / Real.pi ≤ 2 * Real.sin (φ / 2) := by
        have : 2 / Real.pi * (Real.pi - φ / 2) = (2 * Real.pi - φ) / Real.pi := by
          field_simp [Real.pi_pos.ne']
        linarith
      exact le_trans (min_le_right _ _) h2
  have hmin_pos : 0 < min (φ / Real.pi) ((2 * Real.pi - φ) / Real.pi) :=
    lt_min (div_pos hφ.1 Real.pi_pos) (div_pos (by linarith) Real.pi_pos)
  have hlog_upper : Real.log (2 * |Real.sin (φ / 2)|) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) hsin_le
  have hlog_lower : -( |Real.log (φ / Real.pi)| + |Real.log ((2 * Real.pi - φ) / Real.pi)| ) ≤
      Real.log (2 * |Real.sin (φ / 2)|) := by
    have hle := Real.log_le_log hmin_pos hlow
    rcases min_cases (φ / Real.pi) ((2 * Real.pi - φ) / Real.pi) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at hle
      linarith [neg_abs_le (Real.log (φ / Real.pi)), abs_nonneg (Real.log ((2 * Real.pi - φ) / Real.pi))]
    · rw [hm] at hle
      linarith [neg_abs_le (Real.log ((2 * Real.pi - φ) / Real.pi)), abs_nonneg (Real.log (φ / Real.pi))]
  rw [abs_le]
  constructor
  · linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  · linarith [abs_nonneg (Real.log (φ / Real.pi)), abs_nonneg (Real.log ((2 * Real.pi - φ) / Real.pi))]

/-- Unit-circle case of 1D Jensen via the 3-line doubling trick:
I = int log |1 - e^{2i phi}| = int log |1 - e^{i phi}| + int log |1 + e^{i phi}| = I + I => I = 0. -/
private lemma integral_log_norm_one_sub_exp_eq_one :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ = 0 := by
  let f : ℝ → ℝ := fun φ => Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖
  have hper : Function.Periodic f (2 * Real.pi) := by
    intro φ
    dsimp only [f]
    congr 2
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_mul_two_pi, mul_one]
  have hf_int : IntervalIntegrable f volume 0 (2 * Real.pi) :=
    intervalIntegrable_log_norm_one_sub_exp
  have hshift : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * φ)‖ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ := by
    have heq : (fun φ : ℝ => Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * φ)‖) =
        fun φ => f (φ + Real.pi) := by
      ext φ; dsimp only [f]
      congr 2
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
        Complex.exp_pi_mul_I]
      ring
    rw [heq, intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) Real.pi]
    simpa using hper.intervalIntegral_add_eq Real.pi 0
  have hdouble : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (2 * φ))‖ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ := by
    have hcomp : ∫ φ in (0 : ℝ)..(2 * Real.pi), f (2 * φ) =
        (2 : ℝ)⁻¹ * ∫ u in (0 : ℝ)..(4 * Real.pi), f u := by
      have h := intervalIntegral.integral_comp_mul_left f (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (2 : ℝ))
        (by norm_num : (2 : ℝ) ≠ 0)
      simp only [mul_zero, smul_eq_mul, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring] at h
      exact h
    have heq : (fun φ : ℝ => Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (2 * φ))‖) =
        fun φ => f (2 * φ) := by
      ext φ; dsimp only [f]; push_cast; rfl
    rw [heq, hcomp]
    have hf_int2 : IntervalIntegrable f volume (2 * Real.pi) (4 * Real.pi) := by
      have := hf_int.comp_sub_right (2 * Real.pi)
      have hper_eq : (fun x => f (x - 2 * Real.pi)) = f := funext fun x => hper.sub_eq x
      rw [hper_eq] at this
      simpa [show (0 : ℝ) + 2 * Real.pi = 2 * Real.pi by ring,
        show (2 * Real.pi : ℝ) + 2 * Real.pi = 4 * Real.pi by ring] using this
    rw [← intervalIntegral.integral_add_adjacent_intervals hf_int hf_int2]
    have hper2 : ∫ u in (2 * Real.pi)..(4 * Real.pi), f u = ∫ u in (0 : ℝ)..(2 * Real.pi), f u := by
      have := hper.intervalIntegral_add_eq (2 * Real.pi) 0
      simpa [show (2 * Real.pi : ℝ) + 2 * Real.pi = 4 * Real.pi by ring] using this
    rw [hper2]; ring
  have hfactor : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (2 * φ))‖ =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ) +
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * φ)‖ := by
    have hint_plus : IntervalIntegrable
        (fun φ : ℝ => Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * φ)‖) volume 0 (2 * Real.pi) := by
      have heq : (fun φ : ℝ => Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * φ)‖) =
          fun φ => f (φ + Real.pi) := by
        ext φ; dsimp only [f]
        congr 2
        rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
          Complex.exp_pi_mul_I]
        ring
      rw [heq]
      have hper_int : IntervalIntegrable f volume Real.pi (3 * Real.pi) := by
        have h1 : IntervalIntegrable f volume Real.pi (2 * Real.pi) :=
          hf_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)))
        have h2 : IntervalIntegrable f volume (2 * Real.pi) (3 * Real.pi) := by
          have := (hf_int.mono_set (uIcc_subset_uIcc_left
            (mem_uIcc.mpr (Or.inl ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)))).comp_sub_right (2 * Real.pi)
          have hper_eq : (fun x => f (x - 2 * Real.pi)) = f := funext fun x => hper.sub_eq x
          rw [hper_eq] at this
          simpa [show (0 : ℝ) + 2 * Real.pi = 2 * Real.pi by ring,
            show (Real.pi : ℝ) + 2 * Real.pi = 3 * Real.pi by ring] using this
        exact h1.trans h2
      have hsh := hper_int.comp_add_right Real.pi
      simpa [show (Real.pi : ℝ) - Real.pi = 0 by ring,
        show (3 * Real.pi : ℝ) - Real.pi = 2 * Real.pi by ring] using hsh
    rw [← intervalIntegral.integral_add hf_int hint_plus]
    refine intervalIntegral.integral_congr_ae ?_
    have hbad : ∀ᵐ φ ∂volume, φ ≠ 0 ∧ φ ≠ Real.pi ∧ φ ≠ 2 * Real.pi := by
      have h0 : ∀ᵐ φ : ℝ ∂volume, φ ≠ 0 := by rw [ae_iff]; simp
      have h1 : ∀ᵐ φ : ℝ ∂volume, φ ≠ Real.pi := by rw [ae_iff]; simp
      have h2 : ∀ᵐ φ : ℝ ∂volume, φ ≠ 2 * Real.pi := by rw [ae_iff]; simp
      filter_upwards [h0, h1, h2] with φ a b c using ⟨a, b, c⟩
    filter_upwards [hbad] with φ ⟨h0, h1, h2⟩ hmem
    rw [Set.uIoc_of_le (by positivity)] at hmem
    have hprod : (1 : ℂ) - Complex.exp (Complex.I * (2 * φ)) =
        ((1 : ℂ) - Complex.exp (Complex.I * φ)) * ((1 : ℂ) + Complex.exp (Complex.I * φ)) := by
      have hsq : Complex.exp (Complex.I * (2 * φ)) = Complex.exp (Complex.I * φ) ^ 2 := by
        rw [sq, ← Complex.exp_add]; congr 1; ring
      rw [hsq]; ring
    have hne1 : ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ ≠ 0 := by
      rw [norm_ne_zero_iff, sub_ne_zero]
      intro heq
      have hsin : Real.sin φ = 0 := by
        have := congrArg Complex.im heq.symm
        simpa [exp_I_mul_im] using this
      rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
      have hk_gt : (0 : ℤ) < k := by
        by_contra hle; push Not at hle
        have : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) Real.pi_pos.le
        linarith [hmem.1]
      have hk_lt : k < 2 := by
        by_contra hge; push Not at hge
        have : 2 * Real.pi ≤ (k : ℝ) * Real.pi := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
          nlinarith [Real.pi_pos]
        exact h2 (by linarith [hmem.2])
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [Int.cast_one, one_mul] at hk
      exact h1 hk.symm
    have hne2 : ‖(1 : ℂ) + Complex.exp (Complex.I * φ)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      intro heq
      have hsin : Real.sin φ = 0 := by
        have := congrArg Complex.im heq
        simpa [exp_I_mul_im] using this
      rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
      have hk_gt : (0 : ℤ) < k := by
        by_contra hle; push Not at hle
        have : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) Real.pi_pos.le
        linarith [hmem.1]
      have hk_lt : k < 2 := by
        by_contra hge; push Not at hge
        have : 2 * Real.pi ≤ (k : ℝ) * Real.pi := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
          nlinarith [Real.pi_pos]
        exact h2 (by linarith [hmem.2])
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [Int.cast_one, one_mul] at hk
      exact h1 hk.symm
    rw [hprod, norm_mul, Real.log_mul hne1 hne2]
  linarith

/-- Full 1D Jensen formula for all w : ℂ:
int_0^{2pi} log ‖1 - w * exp(I * phi)‖ dphi = 2 * pi * max 0 (log ‖w‖). -/
private lemma jensen_linear_one (w : ℂ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) - w * Complex.exp (Complex.I * φ)‖ =
      2 * Real.pi * max 0 (Real.log ‖w‖) := by
  by_cases hz0 : w = 0
  · subst hz0; simp
  set r : ℝ := ‖w‖
  have hrpos : 0 < r := norm_pos_iff.mpr hz0
  set α : ℝ := Complex.arg w
  have hz_polar : w = (r : ℂ) * Complex.exp (Complex.I * α) := by
    have := Complex.norm_mul_exp_arg_mul_I w
    simpa [r, α, mul_comm Complex.I] using this.symm
  have hshift : ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖(1 : ℂ) - w * Complex.exp (Complex.I * φ)‖ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)‖ := by
    let g : ℝ → ℝ := fun φ => Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)‖
    have hper : Function.Periodic g (2 * Real.pi) := by
      intro φ; dsimp only [g]; congr 3
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_mul_two_pi, mul_one]
    have heq : (fun φ : ℝ => Real.log ‖(1 : ℂ) - w * Complex.exp (Complex.I * φ)‖) =
        fun φ => g (φ + α) := by
      ext φ; dsimp only [g]; rw [hz_polar, mul_assoc, ← Complex.exp_add]
      congr 3; push_cast; ring
    rw [heq, intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) α]
    simpa using hper.intervalIntegral_add_eq α 0
  rw [hshift]
  rcases lt_trichotomy r 1 with hr1 | hr1 | hr1
  · rw [integral_log_norm_one_sub_exp_lt_one hrpos.le hr1,
      max_eq_left (Real.log_nonpos hrpos.le hr1.le), mul_zero]
  · rw [hr1]
    simp only [Complex.ofReal_one, one_mul, Real.log_one, max_self, mul_zero]
    exact integral_log_norm_one_sub_exp_eq_one
  · have hinv0 : 0 < r⁻¹ := inv_pos.mpr hrpos
    have hinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
    have hne_inv : ∀ φ : ℝ, ‖(1 : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (-φ : ℝ))‖ ≠ 0 := by
      intro φ
      rw [norm_ne_zero_iff]
      intro h0
      have hnorm := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hinv0,
        Complex.norm_exp_I_mul_ofReal, mul_one] at hnorm
      linarith
    have hfac : ∀ φ : ℝ,
        Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)‖ =
          Real.log r + Real.log ‖(1 : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (-φ : ℝ))‖ := by
      intro φ
      have hrew : (1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ) =
          -(r : ℂ) * Complex.exp (Complex.I * φ) *
            ((1 : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (-φ : ℝ))) := by
        have hexp : Complex.exp (Complex.I * φ) * Complex.exp (Complex.I * (-φ : ℝ)) = 1 := by
          rw [← Complex.exp_add, show Complex.I * ↑φ + Complex.I * ↑(-φ) = 0 by push_cast; ring,
            Complex.exp_zero]
        calc (1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)
            = (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * φ) * Complex.exp (Complex.I * (-φ : ℝ))) -
                (r : ℂ) * Complex.exp (Complex.I * φ) := by
              rw [hexp, ← Complex.ofReal_mul, mul_inv_cancel₀ hrpos.ne',
                Complex.ofReal_one, mul_one]
          _ = -(r : ℂ) * Complex.exp (Complex.I * φ) *
                ((1 : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (-φ : ℝ))) := by ring
      rw [hrew, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hrpos, Complex.norm_exp_I_mul_ofReal, mul_one]
      exact Real.log_mul hrpos.ne' (hne_inv φ)
    simp_rw [hfac]
    have hcont : Continuous (fun φ : ℝ =>
        Real.log ‖(1 : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (-φ : ℝ))‖) :=
      Continuous.log (by fun_prop) hne_inv
    rw [intervalIntegral.integral_add intervalIntegrable_const (hcont.intervalIntegrable _ _)]
    have hneg_int : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(1 : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (-φ : ℝ))‖ = 0 := by
      let h0 : ℝ → ℝ := fun φ => Real.log ‖(1 : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * φ)‖
      have hper : Function.Periodic h0 (2 * Real.pi) := by
        intro φ; dsimp only [h0]; congr 3
        rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_mul_two_pi, mul_one]
      change ∫ φ in (0 : ℝ)..(2 * Real.pi), h0 (-φ) = 0
      rw [intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2 * Real.pi), neg_zero]
      have hsh := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
      simp only [neg_add_cancel, zero_add] at hsh
      rw [hsh]
      exact integral_log_norm_one_sub_exp_lt_one hinv0.le hinv1
    rw [hneg_int, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      max_eq_right (Real.log_nonneg hr1.le)]

/-- Integrability of log ‖1 + z * exp(2 * I * theta)‖ on [0, 2pi] for every z : ℂ. -/
lemma intervalIntegrable_log_norm_one_add_exp_two (z : ℂ) :
    IntervalIntegrable (fun θ : ℝ => Real.log ‖(1 : ℂ) + z * Complex.exp (2 * Complex.I * θ)‖)
      volume 0 (2 * Real.pi) := by
  let g : ℝ → ℝ := fun φ => Real.log ‖(1 : ℂ) - (-z) * Complex.exp (Complex.I * φ)‖
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro φ; dsimp only [g]; congr 3
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_mul_two_pi, mul_one]
  have hg_int : IntervalIntegrable g volume 0 (2 * Real.pi) := by
    by_cases hz0 : ‖z‖ = 1
    · set α := Complex.arg (-z)
      have hnz : -z = Complex.exp (Complex.I * α) := by
        have := Complex.norm_mul_exp_arg_mul_I (-z)
        rw [norm_neg, hz0, Complex.ofReal_one, one_mul] at this
        simpa [α, mul_comm Complex.I] using this.symm
      have heq2 : g = fun φ : ℝ => Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((φ + α : ℝ) : ℂ))‖ := by
        ext φ; dsimp only [g]; rw [hnz, ← Complex.exp_add]; congr 3; push_cast; ring
      rw [heq2]
      let f0 : ℝ → ℝ := fun φ => Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖
      have hper0 : Function.Periodic f0 (2 * Real.pi) := by
        intro φ; dsimp only [f0]; congr 2
        rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_mul_two_pi, mul_one]
      have hf0 : IntervalIntegrable f0 volume 0 (2 * Real.pi) := intervalIntegrable_log_norm_one_sub_exp
      have hper_all : ∀ a b : ℝ, IntervalIntegrable f0 volume a b := by
        intro a b
        have hshift_int : ∀ k : ℤ, IntervalIntegrable f0 volume (k * (2 * Real.pi)) ((k + 1) * (2 * Real.pi)) := by
          intro k
          have hk : (fun x => f0 (x - k * (2 * Real.pi))) = f0 := funext fun x => by
            have := hper0.int_mul (-k) x
            simpa [sub_eq_add_neg, neg_mul] using this
          have h := hf0.comp_sub_right (k * (2 * Real.pi))
          rw [hk] at h
          simpa [show (0 : ℝ) + k * (2 * Real.pi) = k * (2 * Real.pi) by ring,
            show 2 * Real.pi + k * (2 * Real.pi) = (k + 1) * (2 * Real.pi) by ring] using h
        have hcov : ∀ m : ℕ, ∀ k : ℤ,
            IntervalIntegrable f0 volume (k * (2 * Real.pi)) ((k + m) * (2 * Real.pi)) := by
          intro m; induction m with
          | zero => intro k; simp
          | succ m ih =>
            intro k
            have hstep := hshift_int (k + (m : ℤ))
            refine (ih k).trans ?_
            convert hstep using 1 <;> (push_cast; ring)
        set k0 : ℤ := ⌊min a b / (2 * Real.pi)⌋
        set k1 : ℤ := ⌈max a b / (2 * Real.pi)⌉
        have hk0 : (k0 : ℝ) * (2 * Real.pi) ≤ min a b :=
          (le_div_iff₀ (by positivity)).mp (Int.floor_le _)
        have hk1 : max a b ≤ (k1 : ℝ) * (2 * Real.pi) :=
          (div_le_iff₀ (by positivity)).mp (Int.le_ceil _)
        have hle : k0 ≤ k1 := by
          have : (k0 : ℝ) * (2 * Real.pi) ≤ (k1 : ℝ) * (2 * Real.pi) :=
            le_trans hk0 (le_trans min_le_max hk1)
          have : (k0 : ℝ) ≤ (k1 : ℝ) := le_of_mul_le_mul_right this (by positivity)
          exact_mod_cast this
        have hbig := hcov (k1 - k0).toNat k0
        have heq_end : (k0 : ℝ) + ((k1 - k0).toNat : ℝ) = (k1 : ℝ) := by
          have h1 : k0 + ((k1 - k0).toNat : ℤ) = k1 := by omega
          exact_mod_cast h1
        rw [heq_end] at hbig
        refine hbig.mono_set ?_
        rw [Set.uIcc_of_le (le_trans hk0 (le_trans min_le_max hk1))]
        intro x hx
        rw [Set.mem_uIcc] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨le_trans hk0 (le_trans (min_le_left a b) h1), le_trans h2 (le_trans (le_max_right a b) hk1)⟩
        · exact ⟨le_trans hk0 (le_trans (min_le_right a b) h1), le_trans h2 (le_trans (le_max_left a b) hk1)⟩
      have hsh := (hper_all α (2 * Real.pi + α)).comp_add_right α
      dsimp only [f0] at hsh
      simp only [Complex.ofReal_add] at hsh
      simpa [show (α : ℝ) - α = 0 by ring, show (2 * Real.pi + α) - α = 2 * Real.pi by ring] using hsh
    · refine Continuous.intervalIntegrable ?_ _ _
      refine Continuous.log (by fun_prop) fun φ => ?_
      rw [norm_ne_zero_iff]
      intro h0
      have hnorm := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_one, norm_mul, norm_neg, Complex.norm_exp_I_mul_ofReal, mul_one] at hnorm
      exact hz0 hnorm.symm
  have hg_int2 : IntervalIntegrable g volume (2 * Real.pi) (4 * Real.pi) := by
    have h := hg_int.comp_sub_right (2 * Real.pi)
    have hper_eq : (fun x => g (x - 2 * Real.pi)) = g := funext fun x => hper.sub_eq x
    rw [hper_eq] at h
    simpa [show (0 : ℝ) + 2 * Real.pi = 2 * Real.pi by ring,
      show (2 * Real.pi : ℝ) + 2 * Real.pi = 4 * Real.pi by ring] using h
  have hg_04 : IntervalIntegrable g volume 0 (4 * Real.pi) := hg_int.trans hg_int2
  have hcomp : IntervalIntegrable (fun θ : ℝ => g (2 * θ)) volume 0 (2 * Real.pi) := by
    have h := IntervalIntegrable.comp_mul_left (c := (2 : ℝ)) hg_04
    simpa [show (0 : ℝ) / 2 = 0 by norm_num, show (4 * Real.pi : ℝ) / 2 = 2 * Real.pi by ring] using h
  have heq : (fun θ : ℝ => Real.log ‖(1 : ℂ) + z * Complex.exp (2 * Complex.I * θ)‖) =
      fun θ => g (2 * θ) := by
    ext θ; dsimp only [g]; congr 2; push_cast; ring_nf
  rw [heq]
  exact hcomp

/-- Full 1D Jensen formula for all z : ℂ:
(1 / (2pi)) * int_0^{2pi} log ‖1 + z * exp(2 * I * theta)‖ dtheta = max 0 (log ‖z‖). -/
theorem jensen_linear_two (z : ℂ) :
    (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) + z * Complex.exp (2 * Complex.I * θ)‖ =
      max 0 (Real.log ‖z‖) := by
  let g : ℝ → ℝ := fun φ => Real.log ‖(1 : ℂ) - (-z) * Complex.exp (Complex.I * φ)‖
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro φ; dsimp only [g]; congr 3
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_mul_two_pi, mul_one]
  have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖(1 : ℂ) + z * Complex.exp (2 * Complex.I * θ)‖ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
    have heq : (fun θ : ℝ => Real.log ‖(1 : ℂ) + z * Complex.exp (2 * Complex.I * θ)‖) =
        fun θ => g (2 * θ) := by
      ext θ; dsimp only [g]; congr 2; push_cast; ring_nf
    rw [heq]
    have hcomp := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (2 : ℝ))
      (by norm_num : (2 : ℝ) ≠ 0)
    simp only [mul_zero, smul_eq_mul] at hcomp
    rw [hcomp, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring]
    have hg_04 : IntervalIntegrable g volume 0 (4 * Real.pi) := by
      have h02 := intervalIntegrable_log_norm_one_add_exp_two z
      rw [heq] at h02
      have h := IntervalIntegrable.comp_mul_left (c := (1 / 2 : ℝ)) h02
      convert h using 1
      · ext x; congr 1; ring
      · norm_num
      · ring
    have hg_int : IntervalIntegrable g volume 0 (2 * Real.pi) :=
      hg_04.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith [Real.pi_pos]⟩)))
    have hg_int2 : IntervalIntegrable g volume (2 * Real.pi) (4 * Real.pi) :=
      hg_04.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith [Real.pi_pos]⟩)))
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_int hg_int2]
    have hper2 : ∫ u in (2 * Real.pi)..(4 * Real.pi), g u = ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
      have := hper.intervalIntegral_add_eq (2 * Real.pi) 0
      simpa [show (2 * Real.pi : ℝ) + 2 * Real.pi = 4 * Real.pi by ring] using this
    rw [hper2]; ring
  rw [h2, jensen_linear_one (-z), norm_neg]
  field_simp [Real.pi_pos.ne']

/-! ### Section 2: Frobenius norm, Weyl's eigenvalue inequality, and charpoly factorization -/

noncomputable def frobNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  √(∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2)

lemma frobNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

lemma frobNorm_neg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : frobNorm (-M) = frobNorm M := by
  unfold frobNorm
  congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

lemma frobNorm_add_le {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (P + Q) ≤ frobNorm P + frobNorm Q := by
  unfold frobNorm
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
    (fun p => ‖P p.1 p.2‖) (fun p => ‖Q p.1 p.2‖)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hCS
  have h1 : ∑ i : Fin d, ∑ j : Fin d, ‖(P + Q) i j‖ ^ 2 ≤
      (∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2) +
        2 * (∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ * ‖Q i j‖) +
        (∑ i : Fin d, ∑ j : Fin d, ‖Q i j‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have htri : ‖P i j + Q i j‖ ≤ ‖P i j‖ + ‖Q i j‖ := norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    simp only [Matrix.add_apply]; linarith
  have hP_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hQ_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖Q i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : (√(∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2) +
      √(∑ i : Fin d, ∑ j : Fin d, ‖Q i j‖ ^ 2)) ^ 2 =
      (∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2) +
        2 * (√(∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2) * √(∑ i : Fin d, ∑ j : Fin d, ‖Q i j‖ ^ 2)) +
        (∑ i : Fin d, ∑ j : Fin d, ‖Q i j‖ ^ 2) := by
    nlinarith [Real.sq_sqrt hP_nn, Real.sq_sqrt hQ_nn]
  linarith

lemma quadForm_le_frobNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    ‖∑ i : Fin d, ∑ j : Fin d, conj (v i) * M i j * v j‖ ≤ frobNorm M * ‖v‖ ^ 2 := by
  have h1 : ‖∑ i : Fin d, ∑ j : Fin d, conj (v i) * M i j * v j‖ ≤
      ∑ p : Fin d × Fin d, ‖M p.1 p.2‖ * (‖v p.1‖ * ‖v p.2‖) := by
    rw [Fintype.sum_prod_type]
    calc ‖∑ i : Fin d, ∑ j : Fin d, conj (v i) * M i j * v j‖
        ≤ ∑ i : Fin d, ‖∑ j : Fin d, conj (v i) * M i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖conj (v i) * M i j * v j‖ :=
          Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * (‖v i‖ * ‖v j‖) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_mul, RCLike.norm_conj]; ring
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
    (fun p => ‖M p.1 p.2‖) (fun p => ‖v p.1‖ * ‖v p.2‖)
  have hv_sq : √(∑ p : Fin d × Fin d, (‖v p.1‖ * ‖v p.2‖) ^ 2) = ‖v‖ ^ 2 := by
    have hsum : ∑ p : Fin d × Fin d, (‖v p.1‖ * ‖v p.2‖) ^ 2 = (‖v‖ ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type]
      have hnorm : ∑ i : Fin d, ‖v i‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ∑ j : Fin d, (‖v i‖ * ‖v j‖) ^ 2
          = (∑ i : Fin d, ‖v i‖ ^ 2) * (∑ j : Fin d, ‖v j‖ ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = (‖v‖ ^ 2) ^ 2 := by rw [hnorm]; ring
    rw [hsum, Real.sqrt_sq (sq_nonneg _)]
  have hM_sq : √(∑ p : Fin d × Fin d, ‖M p.1 p.2‖ ^ 2) = frobNorm M := by
    unfold frobNorm; rw [Fintype.sum_prod_type]
  rw [hM_sq, hv_sq] at hCS
  exact le_trans h1 hCS

/-- Sorted real eigenvalues of a Hermitian matrix. -/
noncomputable def sortedEig {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    Fin d → ℝ :=
  hH.eigenvalues ∘ Tuple.sort hH.eigenvalues

lemma sortedEig_monotone {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    Monotone (sortedEig hH) :=
  Tuple.monotone_sort hH.eigenvalues

lemma sortedEig_congr {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (h : X = Y) (k : Fin d) :
    sortedEig hX k = sortedEig hY k := by
  subst h; rfl

lemma sum_sortedEig {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    ∑ i : Fin d, f (sortedEig hH i) = ∑ i : Fin d, f (hH.eigenvalues i) := by
  unfold sortedEig
  exact Equiv.sum_comp (Tuple.sort hH.eigenvalues) (fun j => f (hH.eigenvalues j))

lemma abs_sortedEig_le_frobNorm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (k : Fin d) :
    |sortedEig hH k| ≤ frobNorm H := by
  set j := Tuple.sort hH.eigenvalues k
  set v : EuclideanSpace ℂ (Fin d) := hH.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
  have hquad : ∑ a : Fin d, ∑ b : Fin d, conj (v a) * H a b * v b = (hH.eigenvalues j : ℂ) := by
    have hmul := hH.mulVec_eigenvectorBasis j
    have h1 : ∀ a : Fin d, ∑ b : Fin d, conj (v a) * H a b * v b =
        (hH.eigenvalues j : ℂ) * (conj (v a) * v a) := by
      intro a
      have ha := congrFun hmul a
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul] at ha
      have hfac : ∑ b : Fin d, conj (v a) * H a b * v b =
          conj (v a) * ∑ b : Fin d, H a b * v b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hfac, ha]; ring
    simp_rw [h1, ← Finset.mul_sum]
    have hsum1 : ∑ a : Fin d, conj (v a) * v a = 1 := by
      have h := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j j
      rw [if_pos rfl, PiLp.inner_apply] at h
      convert h using 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [RCLike.inner_apply, mul_comm]
    rw [hsum1, mul_one]
  have hbd := quadForm_le_frobNorm H v
  rw [hquad, hv_norm, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs] at hbd
  exact hbd

/-- Quadratic form of a Hermitian matrix expanded in its eigenvector basis. -/
private lemma hermitian_quadForm_eq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (v : EuclideanSpace ℂ (Fin d)) :
    (∑ i : Fin d, ∑ j : Fin d, conj (v i) * H i j * v j) =
      ∑ k : Fin d, ((hH.eigenvalues k : ℝ) : ℂ) *
        ((‖@inner ℂ _ _ (hH.eigenvectorBasis k) v‖ ^ 2 : ℝ) : ℂ) := by
  let b := hH.eigenvectorBasis
  have hv_inner : (∑ i : Fin d, ∑ j : Fin d, conj (v i) * H i j * v j) =
      @inner ℂ _ _ v (WithLp.toLp 2 (H.mulVec v.ofLp)) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hv_inner]
  have hrep : v = ∑ k : Fin d, (@inner ℂ _ _ (b k) v) • b k := (b.sum_repr' v).symm
  have hHv : WithLp.toLp 2 (H.mulVec v.ofLp) =
      ∑ k : Fin d, ((@inner ℂ _ _ (b k) v) * (hH.eigenvalues k : ℂ)) • b k := by
    ext i
    conv_lhs => rw [hrep]
    have hmul : H.mulVec (∑ k : Fin d, (@inner ℂ _ _ (b k) v) • (b k)).ofLp =
        ∑ k : Fin d, ((@inner ℂ _ _ (b k) v) * (hH.eigenvalues k : ℂ)) • (b k).ofLp := by
      have hof : (∑ k : Fin d, (@inner ℂ _ _ (b k) v) • (b k)).ofLp =
          ∑ k : Fin d, (@inner ℂ _ _ (b k) v) • (b k).ofLp := by
        ext r; simp
      rw [hof, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul]
      have heig : H.mulVec (b k).ofLp = (hH.eigenvalues k : ℂ) • (b k).ofLp :=
        hH.mulVec_eigenvectorBasis k
      rw [heig, smul_smul]
    simpa using congrFun hmul i
  rw [hHv, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconj : @inner ℂ _ _ v (b k) = conj (@inner ℂ _ _ (b k) v) := (inner_conj_symm _ _).symm
  rw [inner_smul_right, hconj]
  have hsq : conj (@inner ℂ _ _ (b k) v) * @inner ℂ _ _ (b k) v =
      ((‖@inner ℂ _ _ (b k) v‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  linear_combination (hH.eigenvalues k : ℂ) * hsq

/-- Weyl's eigenvalue perturbation inequality for Hermitian matrices:
|lambda_k(P + Q) - lambda_k(P)| <= frobNorm Q for all k : Fin d. -/
theorem weyl_sortedEig {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (k : Fin d) :
    |sortedEig (hP.add hQ) k - sortedEig hP k| ≤ frobNorm Q := by
  have hone : ∀ (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      sortedEig (hA.add hB) k ≤ sortedEig hA k + frobNorm B := by
    intro A B hA hB
    set hAB := hA.add hB
    let bA := hA.eigenvectorBasis
    let bAB := hAB.eigenvectorBasis
    let σ := Tuple.sort hA.eigenvalues
    let τ := Tuple.sort hAB.eigenvalues
    let U : Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
      Submodule.span ℂ (Set.range fun j : {j : Fin d // j ≤ k} => bA (σ j.1))
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
      Submodule.span ℂ (Set.range fun j : {j : Fin d // k ≤ j} => bAB (τ j.1))
    have hliU : LinearIndependent ℂ (fun j : {j : Fin d // j ≤ k} => bA (σ j.1)) := by
      have hinj : Function.Injective (fun j : {j : Fin d // j ≤ k} => σ j.1) :=
        σ.injective.comp Subtype.val_injective
      exact (bA.orthonormal.comp _ hinj).linearIndependent
    have hliW : LinearIndependent ℂ (fun j : {j : Fin d // k ≤ j} => bAB (τ j.1)) := by
      have hinj : Function.Injective (fun j : {j : Fin d // k ≤ j} => τ j.1) :=
        τ.injective.comp Subtype.val_injective
      exact (bAB.orthonormal.comp _ hinj).linearIndependent
    have hdimU : Module.finrank ℂ U = Fintype.card {j : Fin d // j ≤ k} :=
      finrank_span_eq_card hliU
    have hdimW : Module.finrank ℂ W = Fintype.card {j : Fin d // k ≤ j} :=
      finrank_span_eq_card hliW
    have hcard_sum : Fintype.card {j : Fin d // j ≤ k} + Fintype.card {j : Fin d // k ≤ j} = d + 1 := by
      have h1 : Fintype.card {j : Fin d // j ≤ k} = (Finset.univ.filter (fun j : Fin d => j ≤ k)).card :=
        Fintype.card_subtype _
      have h2 : Fintype.card {j : Fin d // k ≤ j} = (Finset.univ.filter (fun j : Fin d => k ≤ j)).card :=
        Fintype.card_subtype _
      rw [h1, h2]
      have hunion : Finset.univ.filter (fun j : Fin d => j ≤ k) ∪
          Finset.univ.filter (fun j : Fin d => k ≤ j) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact le_total j k
      have hinter : Finset.univ.filter (fun j : Fin d => j ≤ k) ∩
          Finset.univ.filter (fun j : Fin d => k ≤ j) = {k} := by
        ext j; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact (le_antisymm_iff (a := j) (b := k)).symm
      have hcu := Finset.card_union_add_card_inter
        (Finset.univ.filter (fun j : Fin d => j ≤ k))
        (Finset.univ.filter (fun j : Fin d => k ≤ j))
      rw [hunion, hinter, Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcu
      exact hcu.symm
    have hdim_tot : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    have hinf_pos : 0 < Module.finrank ℂ (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) := by
      have hsub := Submodule.finrank_sup_add_finrank_inf_eq U W
      have hsup_le : Module.finrank ℂ (U ⊔ W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) ≤ d :=
        (Submodule.finrank_le _).trans_eq hdim_tot
      omega
    obtain ⟨z, hz_mem, hz_ne⟩ : ∃ z ∈ (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin d))), z ≠ 0 := by
      by_contra h
      push Not at h
      have hbot : (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) = ⊥ := by
        rw [Submodule.eq_bot_iff]; exact h
      rw [hbot, finrank_bot] at hinf_pos
      exact lt_irrefl 0 hinf_pos
    have hzU : z ∈ U := hz_mem.1
    have hzW : z ∈ W := hz_mem.2
    have hnorm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
    -- On U, Re(z^* A z) <= sortedEig A hA k * ‖z‖^2
    have hU_orth : ∀ m : Fin d, k < m → @inner ℂ _ _ (bA (σ m)) z = 0 := by
      intro m hm
      refine Submodule.span_induction (p := fun v _ => @inner ℂ _ _ (bA (σ m)) v = 0) ?_ ?_ ?_ ?_ hzU
      · rintro _ ⟨⟨j, hj⟩, rfl⟩
        have hne : σ m ≠ σ j := fun h => by
          have := σ.injective h; exact (lt_of_le_of_lt hj hm).ne this.symm
        exact bA.orthonormal.2 hne
      · exact inner_zero_right _
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    have hW_orth : ∀ m : Fin d, m < k → @inner ℂ _ _ (bAB (τ m)) z = 0 := by
      intro m hm
      refine Submodule.span_induction (p := fun v _ => @inner ℂ _ _ (bAB (τ m)) v = 0) ?_ ?_ ?_ ?_ hzW
      · rintro _ ⟨⟨j, hj⟩, rfl⟩
        have hne : τ m ≠ τ j := fun h => by
          have := τ.injective h; exact (lt_of_lt_of_le hm hj).ne this
        exact bAB.orthonormal.2 hne
      · exact inner_zero_right _
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    have hA_le : (∑ i : Fin d, ∑ j : Fin d, conj (z i) * A i j * z j).re ≤
        sortedEig hA k * ‖z‖ ^ 2 := by
      rw [hermitian_quadForm_eq hA z, Complex.re_sum]
      simp_rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [← Equiv.sum_comp σ (fun m => hA.eigenvalues m * ‖@inner ℂ _ _ (bA m) z‖ ^ 2)]
      have hparseval : ∑ m : Fin d, ‖@inner ℂ _ _ (bA (σ m)) z‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [Equiv.sum_comp σ (fun m => ‖@inner ℂ _ _ (bA m) z‖ ^ 2)]
        have := bA.sum_sq_norm_inner_right z
        simpa using this
      rw [← hparseval, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      by_cases hmk : m ≤ k
      · exact mul_le_mul_of_nonneg_right (sortedEig_monotone hA hmk) (sq_nonneg _)
      · push Not at hmk
        rw [hU_orth m hmk, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    have hAB_ge : sortedEig hAB k * ‖z‖ ^ 2 ≤
        (∑ i : Fin d, ∑ j : Fin d, conj (z i) * (A + B) i j * z j).re := by
      rw [hermitian_quadForm_eq hAB z, Complex.re_sum]
      simp_rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [← Equiv.sum_comp τ (fun m => hAB.eigenvalues m * ‖@inner ℂ _ _ (bAB m) z‖ ^ 2)]
      have hparseval : ∑ m : Fin d, ‖@inner ℂ _ _ (bAB (τ m)) z‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [Equiv.sum_comp τ (fun m => ‖@inner ℂ _ _ (bAB m) z‖ ^ 2)]
        have := bAB.sum_sq_norm_inner_right z
        simpa using this
      rw [← hparseval, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      by_cases hkm : k ≤ m
      · exact mul_le_mul_of_nonneg_right (sortedEig_monotone hAB hkm) (sq_nonneg _)
      · push Not at hkm
        rw [hW_orth m hkm, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    have hB_le : (∑ i : Fin d, ∑ j : Fin d, conj (z i) * B i j * z j).re ≤ frobNorm B * ‖z‖ ^ 2 :=
      le_trans (Complex.re_le_norm _) (quadForm_le_frobNorm B z)
    have hadd_re : (∑ i : Fin d, ∑ j : Fin d, conj (z i) * (A + B) i j * z j).re =
        (∑ i : Fin d, ∑ j : Fin d, conj (z i) * A i j * z j).re +
        (∑ i : Fin d, ∑ j : Fin d, conj (z i) * B i j * z j).re := by
      rw [← Complex.add_re]
      congr 1
      simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    have htot : sortedEig hAB k * ‖z‖ ^ 2 ≤ (sortedEig hA k + frobNorm B) * ‖z‖ ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right htot hnorm_pos
  rw [abs_le]
  constructor
  · have h2 := hone (P + Q) (-Q) (hP.add hQ) hQ.neg
    have hPQ_eq : sortedEig ((hP.add hQ).add hQ.neg) k = sortedEig hP k :=
      sortedEig_congr _ _ (add_neg_cancel_right P Q) k
    rw [hPQ_eq, frobNorm_neg] at h2
    linarith
  · linarith [hone P Q hP hQ]

/-- Splitting factorization: det (1 + z * K) = prod_{mu in K.charpoly.roots} (1 + z * mu). -/
lemma det_one_add_smul_eq_prod_roots {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    ((1 : Matrix (Fin d) (Fin d) ℂ) + z • K).det =
      (K.charpoly.roots.map (fun μ => (1 : ℂ) + z * μ)).prod := by
  by_cases hz : z = 0
  · subst hz
    simp only [zero_smul, add_zero, Matrix.det_one, zero_mul, add_zero]
    rw [Multiset.map_const', Multiset.prod_replicate, one_pow]
  have hspl : K.charpoly.Splits := IsAlgClosed.splits K.charpoly
  have hcard_deg : K.charpoly.roots.card = K.charpoly.natDegree :=
    hspl.natDegree_eq_card_roots.symm
  have hcard : K.charpoly.roots.card = d := by
    rw [hcard_deg, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hfac : K.charpoly = (K.charpoly.roots.map fun μ => Polynomial.X - Polynomial.C μ).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq K.charpoly_monic hcard_deg).symm
  have heval : K.charpoly.eval (-z⁻¹) = (K.charpoly.roots.map fun μ => -z⁻¹ - μ).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1; ext μ; simp
  have hdet_eq : ((1 : Matrix (Fin d) (Fin d) ℂ) + z • K).det = (-z) ^ d * K.charpoly.eval (-z⁻¹) := by
    rw [Matrix.eval_charpoly]
    have hsc : Matrix.scalar (Fin d) (-z⁻¹) = (-z⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
      Algebra.algebraMap_eq_smul_one (-z⁻¹)
    rw [hsc]
    have hmat : (1 : Matrix (Fin d) (Fin d) ℂ) + z • K =
        (-z) • ((-z⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) - K) := by
      rw [smul_sub, smul_smul, neg_mul_neg, mul_inv_cancel₀ hz, one_smul, sub_eq_add_neg,
        neg_smul, neg_neg]
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  rw [hdet_eq, heval]
  have hmul_prod : ∀ (s : Multiset ℂ),
      (-z) ^ s.card * (s.map fun μ => -z⁻¹ - μ).prod = (s.map fun μ => (1 : ℂ) + z * μ).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_cons, Multiset.prod_cons, ← ih]
      have h1 : (-z) * (-z⁻¹ - a) = 1 + z * a := by
        rw [mul_sub, neg_mul_neg, mul_inv_cancel₀ hz]; ring
      linear_combination (s.map fun μ => -z⁻¹ - μ).prod * (-z) ^ s.card * h1
  have hfinal := hmul_prod K.charpoly.roots
  rw [hcard] at hfinal
  exact hfinal

/-- Nilpotent determinant identity implies zero trace for both T and its Hermitian part A. -/
lemma trace_eq_zero_of_det_sub {d : ℕ} {T : Matrix (Fin d) (Fin d) ℂ}
    (hdet : ∀ w : ℂ, (T - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d) :
    T.trace = 0 := by
  by_cases hd0 : d = 0
  · subst hd0; simp [Matrix.trace]
  haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
  have hchar : T.charpoly = Polynomial.X ^ d := by
    apply Polynomial.funext
    intro w
    rw [Polynomial.eval_pow, Polynomial.eval_X, Matrix.eval_charpoly]
    have hsc : Matrix.scalar (Fin d) w = w • (1 : Matrix (Fin d) (Fin d) ℂ) :=
      Algebra.algebraMap_eq_smul_one w
    rw [hsc]
    have hmat : w • (1 : Matrix (Fin d) (Fin d) ℂ) - T =
        (-1 : ℂ) • (T - w • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      rw [neg_one_smul, neg_sub]
    rw [hmat, Matrix.det_smul, Fintype.card_fin, hdet w, ← mul_pow, neg_one_mul, neg_neg]
  have htr := Matrix.trace_eq_neg_charpoly_coeff T
  rw [hchar, Polynomial.coeff_X_pow, Fintype.card_fin] at htr
  have hne : d - 1 ≠ d := by omega
  rw [if_neg hne, neg_zero] at htr
  exact htr

lemma sum_eigenvalues_eq_zero_of_nilpotent {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d) :
    ∑ i : Fin d, hA.eigenvalues i = 0 := by
  have htrT : (A + Complex.I • B).trace = 0 := trace_eq_zero_of_det_sub hdet
  have htrA_re : (A.trace).re = ∑ i : Fin d, hA.eigenvalues i := by
    rw [hA.trace_eq_sum_eigenvalues]; simp
  have htrB_im : (B.trace).im = 0 := by
    rw [hB.trace_eq_sum_eigenvalues]; simp
  have h0 : ((A + Complex.I • B).trace).re = 0 := by rw [htrT]; simp
  rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, htrB_im, sub_zero, add_zero] at h0
  linarith

/-! ### Section 3: Nonnegative logarithmic determinant defect Psi(A, B, x, y) -/

noncomputable def hermitianSlice {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (Real.cos θ : ℂ) • A + (Real.sin θ : ℂ) • B

lemma hermitianSlice_isHermitian {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (θ : ℝ) :
    (hermitianSlice A B θ).IsHermitian := by
  unfold hermitianSlice
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, hA.eq, hB.eq]
  simp only [RCLike.star_def, Complex.conj_ofReal]

noncomputable def Psi {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (x y : ℝ) : ℝ :=
  if x = 0 ∧ y = 0 then 0
  else
    (d : ℝ) * Real.log 2 +
      (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(hermitianSlice A B θ -
          ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖) -
      ((d : ℝ) / 2) * Real.log (x ^ 2 + y ^ 2)

/-- Exact representation of Psi(A, B, x, y) as sum of log^+ |mu| over roots mu of (E⁻¹ E^*).charpoly. -/
theorem Psi_eq_sum_roots_and_integrable {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {x y : ℝ} (hxy : ¬ (x = 0 ∧ y = 0)) :
    let w : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
    let E : Matrix (Fin d) (Fin d) ℂ := A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)
    let K : Matrix (Fin d) (Fin d) ℂ := E⁻¹ * Eᴴ
    IntervalIntegrable (fun θ : ℝ => Real.log ‖(hermitianSlice A B θ -
      ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖)
      volume 0 (2 * Real.pi) ∧
    Psi A B x y = (K.charpoly.roots.map (fun μ => max 0 (Real.log ‖μ‖))).sum := by
  intro w E K
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hxy
    have hre := congrArg Complex.re hw0
    have him := congrArg Complex.im hw0
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, one_mul, zero_add, Complex.zero_im] at hre him
    exact ⟨hre, him⟩
  have hE_det : E.det = (-w) ^ d := hdet w
  have hE_det_ne : E.det ≠ 0 := by rw [hE_det]; exact pow_ne_zero d (neg_ne_zero.mpr hw_ne)
  have hE_unit : IsUnit E.det := isUnit_iff_ne_zero.mpr hE_det_ne
  have hEEinv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hE_unit
  -- Factor M_θ = (1/2) * e^{-iθ} * E * (1 + e^{2iθ} * K)
  have hM_fac : ∀ θ : ℝ,
      hermitianSlice A B θ - ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        ((1 / 2 : ℂ) * Complex.exp (-Complex.I * θ)) • (E * (1 + Complex.exp (2 * Complex.I * θ) • K)) := by
    intro θ
    have hE_conj : Eᴴ = A - Complex.I • B - (conj w) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      dsimp only [E]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hA.eq, hB.eq]
      simp [Complex.star_def, sub_eq_add_neg]
    have hEK : E * (1 + Complex.exp (2 * Complex.I * θ) • K) =
        E + Complex.exp (2 * Complex.I * θ) • Eᴴ := by
      dsimp only [K]
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hEEinv, Matrix.one_mul]
    rw [hEK, smul_add, smul_smul]
    have hexp_mul : ((1 / 2 : ℂ) * Complex.exp (-Complex.I * θ)) * Complex.exp (2 * Complex.I * θ) =
        (1 / 2 : ℂ) * Complex.exp (Complex.I * θ) := by
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; ring
    rw [hexp_mul]
    ext i j
    simp only [hermitianSlice, E, hE_conj, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    have hexp_p : Complex.exp (Complex.I * θ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have hexp_m : Complex.exp (-Complex.I * θ) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
    have hw_c : conj w = (x : ℂ) - Complex.I * (y : ℂ) := by
      dsimp only [w]; simp [map_add, map_mul]; ring
    rw [hexp_p, hexp_m, hw_c]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    dsimp only [w]
    split_ifs
    · linear_combination
        (1 / 2 : ℂ) * (Real.sin θ : ℂ) * (B i j - (y : ℂ)) * hI2 -
        (1 / 2 : ℂ) * (Real.sin θ : ℂ) * (B i j - (y : ℂ)) * (-hI2)
    · linear_combination (Real.sin θ : ℂ) * B i j * hI2
  -- For any μ : ℂ, 1 + e^{2iθ} * μ ≠ 0 for a.e. θ : ℝ
  have hae_factor : ∀ μ : ℂ, ∀ᵐ θ : ℝ ∂volume, (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * μ ≠ 0 := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ; exact Filter.Eventually.of_forall fun _ => by simp
    -- Set of zeros is countable since exp(2 i θ) = -μ⁻¹ determines θ up to k * π (k : ℤ)
    have hcount : {θ : ℝ | (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * μ = 0}.Countable := by
      let S := {θ : ℝ | (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * μ = 0}
      by_cases hne : S.Nonempty
      · obtain ⟨θ₀, hθ₀⟩ := hne
        have hsub : S ⊆ Set.range (fun k : ℤ => θ₀ + (k : ℝ) * Real.pi) := by
          intro θ hθ
          have h1 : Complex.exp (2 * Complex.I * θ) = Complex.exp (2 * Complex.I * θ₀) := by
            have e1 : Complex.exp (2 * Complex.I * θ) * μ = -1 := eq_neg_of_add_eq_zero_right hθ
            have e0 : Complex.exp (2 * Complex.I * θ₀) * μ = -1 := eq_neg_of_add_eq_zero_right hθ₀
            exact mul_right_cancel₀ hμ (e1.trans e0.symm)
          rw [Complex.exp_eq_exp_iff_exists_int] at h1
          obtain ⟨k, hk⟩ := h1
          refine ⟨k, ?_⟩
          have h2 : (2 : ℂ) * Complex.I * ((θ : ℂ) - (θ₀ + (k : ℝ) * Real.pi : ℝ)) = 0 := by
            push_cast; linear_combination hk
          have h3 : (θ : ℂ) = ((θ₀ + (k : ℝ) * Real.pi : ℝ) : ℂ) := by
            have hne2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
            exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hne2)
          exact (Complex.ofReal_injective h3).symm
        exact (Set.countable_range _).mono hsub
      · rw [Set.not_nonempty_iff_eq_empty] at hne; change S.Countable; rw [hne]; exact Set.countable_empty
    rw [ae_iff]
    simpa [not_not] using hcount.measure_zero volume
  have hae_all : ∀ᵐ θ : ℝ ∂volume, ∀ μ ∈ K.charpoly.roots,
      (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * μ ≠ 0 := by
    induction K.charpoly.roots using Multiset.induction_on with
    | empty => exact Filter.Eventually.of_forall fun _ _ h => absurd h (Multiset.notMem_zero _)
    | cons a s ih =>
      filter_upwards [hae_factor a, ih] with θ ha hs μ hμ
      rw [Multiset.mem_cons] at hμ
      rcases hμ with rfl | hmem
      · exact ha
      · exact hs μ hmem
  -- Express log ‖det M_θ‖ as sum of logs a.e.
  have hae_log : ∀ᵐ θ : ℝ ∂volume,
      Real.log ‖(hermitianSlice A B θ -
        ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ =
        (-(d : ℝ) * Real.log 2 + ((d : ℝ) / 2) * Real.log (x ^ 2 + y ^ 2)) +
          (K.charpoly.roots.map fun μ => Real.log ‖(1 : ℂ) + μ * Complex.exp (2 * Complex.I * θ)‖).sum := by
    filter_upwards [hae_all] with θ hθ
    rw [hM_fac θ, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hE_det,
      det_one_add_smul_eq_prod_roots]
    have hnorm_fac : ‖((1 / 2 : ℂ) * Complex.exp (-Complex.I * θ)) ^ d * (-w) ^ d‖ =
        (2 : ℝ)⁻¹ ^ d * ‖w‖ ^ d := by
      rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_mul,
        show (-Complex.I * (θ : ℂ)) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one, norm_div, norm_one,
        Complex.norm_ofNat, one_div]
    rw [← mul_assoc, norm_mul, hnorm_fac]
    have hpos1 : (2 : ℝ)⁻¹ ^ d * ‖w‖ ^ d ≠ 0 :=
      mul_ne_zero (pow_ne_zero d (by norm_num)) (pow_ne_zero d (norm_pos_iff.mpr hw_ne).ne')
    have hprod_ne : ∀ (s : Multiset ℂ), (∀ μ ∈ s, (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * μ ≠ 0) →
        ‖(s.map fun μ => (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * μ).prod‖ ≠ 0 ∧
        Real.log ‖(s.map fun μ => (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * μ).prod‖ =
          (s.map fun μ => Real.log ‖(1 : ℂ) + μ * Complex.exp (2 * Complex.I * θ)‖).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hs
        have ha : (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * a ≠ 0 := hs a (Multiset.mem_cons_self _ _)
        obtain ⟨hsne, hslog⟩ := ih fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ)
        rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.map_cons, Multiset.sum_cons]
        refine ⟨mul_ne_zero (norm_ne_zero_iff.mpr ha) hsne, ?_⟩
        rw [Real.log_mul (norm_ne_zero_iff.mpr ha) hsne, hslog, mul_comm (Complex.exp _) a]
    obtain ⟨hpne, hplog⟩ := hprod_ne K.charpoly.roots hθ
    rw [Real.log_mul hpos1 hpne, hplog,
      Real.log_mul (pow_ne_zero d (by norm_num)) (pow_ne_zero d (norm_pos_iff.mpr hw_ne).ne'),
      Real.log_pow, Real.log_pow, Real.log_inv]
    have hwnorm : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [w]; ring
    have hlogw : Real.log ‖w‖ = (1 / 2) * Real.log (x ^ 2 + y ^ 2) := by
      rw [← hwnorm, Real.log_pow]; ring
    rw [hlogw]; ring
  -- Integrate the multiset sum term-by-term and apply jensen_linear_two
  have hint_mset : ∀ (s : Multiset ℂ),
      IntervalIntegrable
        (fun θ : ℝ => (s.map fun μ => Real.log ‖(1 : ℂ) + μ * Complex.exp (2 * Complex.I * θ)‖).sum)
        volume 0 (2 * Real.pi) ∧
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (s.map fun μ => Real.log ‖(1 : ℂ) + μ * Complex.exp (2 * Complex.I * θ)‖).sum =
        (s.map fun μ => max 0 (Real.log ‖μ‖)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      obtain ⟨hs_int, hs_eq⟩ := ih
      have ha_int := intervalIntegrable_log_norm_one_add_exp_two a
      have hfun : (fun θ : ℝ => ((a ::ₘ s).map fun μ =>
          Real.log ‖(1 : ℂ) + μ * Complex.exp (2 * Complex.I * θ)‖).sum) =
          fun θ : ℝ => Real.log ‖(1 : ℂ) + a * Complex.exp (2 * Complex.I * θ)‖ +
            (s.map fun μ => Real.log ‖(1 : ℂ) + μ * Complex.exp (2 * Complex.I * θ)‖).sum := by
        ext θ; simp
      rw [hfun]
      refine ⟨ha_int.add hs_int, ?_⟩
      rw [intervalIntegral.integral_add ha_int hs_int, mul_add, jensen_linear_two a, hs_eq,
        Multiset.map_cons, Multiset.sum_cons]
  obtain ⟨hK_int, hK_eq⟩ := hint_mset K.charpoly.roots
  refine ⟨?_, ?_⟩
  · exact (intervalIntegrable_const.add hK_int).congr_ae
      (MeasureTheory.ae_restrict_of_ae (hae_log.mono fun _ h => h.symm))
  · unfold Psi
    rw [if_neg hxy]
    have hint_congr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(hermitianSlice A B θ -
          ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((-(d : ℝ) * Real.log 2 + ((d : ℝ) / 2) * Real.log (x ^ 2 + y ^ 2)) +
            (K.charpoly.roots.map fun μ => Real.log ‖(1 : ℂ) + μ * Complex.exp (2 * Complex.I * θ)‖).sum) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_log] with θ hθ _
      exact hθ
    rw [hint_congr, intervalIntegral.integral_add intervalIntegrable_const hK_int,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_add, hK_eq]
    field_simp [Real.pi_pos.ne']
    ring

theorem Psi_eq_sum_roots {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {x y : ℝ} (hxy : ¬ (x = 0 ∧ y = 0)) :
    let w : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
    let E : Matrix (Fin d) (Fin d) ℂ := A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)
    let K : Matrix (Fin d) (Fin d) ℂ := E⁻¹ * Eᴴ
    Psi A B x y = (K.charpoly.roots.map (fun μ => max 0 (Real.log ‖μ‖))).sum :=
  (Psi_eq_sum_roots_and_integrable hA hB hdet hxy).2

theorem Psi_nonneg {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    (x y : ℝ) : 0 ≤ Psi A B x y := by
  by_cases hxy : x = 0 ∧ y = 0
  · unfold Psi; rw [if_pos hxy]
  · rw [Psi_eq_sum_roots hA hB hdet hxy]
    exact Multiset.sum_nonneg fun r hr => by
      obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hr
      exact le_max_left 0 _

/-- Compact support of Psi: Psi(A, B, x, y) = 0 whenever sqrt(x^2 + y^2) > frobNorm A + frobNorm B. -/
theorem Psi_eq_zero_of_large {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {x y : ℝ} (hbig : frobNorm A + frobNorm B < √(x ^ 2 + y ^ 2)) :
    Psi A B x y = 0 := by
  have hrpos : 0 < √(x ^ 2 + y ^ 2) := lt_of_le_of_lt (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)) hbig
  have hxy : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨rfl, rfl⟩; simp at hrpos
  rw [Psi_eq_sum_roots hA hB hdet hxy]
  set w : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
  set E : Matrix (Fin d) (Fin d) ℂ := A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)
  set K : Matrix (Fin d) (Fin d) ℂ := E⁻¹ * Eᴴ
  have hw_norm : ‖w‖ = √(x ^ 2 + y ^ 2) := by
    have hsq : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [w]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg w)]
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (by rw [hw_norm]; exact hrpos)
  have hE_unit : IsUnit E.det := isUnit_iff_ne_zero.mpr (by rw [hdet w]; exact pow_ne_zero d (neg_ne_zero.mpr hw_ne))
  -- Every root μ of K.charpoly satisfies ‖μ‖ = 1
  have hroot_norm : ∀ μ ∈ K.charpoly.roots, max 0 (Real.log ‖μ‖) = 0 := by
    intro μ hμ
    have hdet0 : (μ • (1 : Matrix (Fin d) (Fin d) ℂ) - K).det = 0 := by
      have hsc : μ • (1 : Matrix (Fin d) (Fin d) ℂ) = Matrix.scalar (Fin d) μ :=
        (Algebra.algebraMap_eq_smul_one μ).symm
      rw [hsc, ← Matrix.eval_charpoly, ← Polynomial.IsRoot.def]
      exact Polynomial.isRoot_of_mem_roots hμ
    have hdet2 : (μ • E - Eᴴ).det = 0 := by
      have hfac : μ • E - Eᴴ = E * (μ • (1 : Matrix (Fin d) (Fin d) ℂ) - K) := by
        dsimp only [K]
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv E hE_unit, Matrix.one_mul]
      rw [hfac, Matrix.det_mul, hdet0, mul_zero]
    obtain ⟨v0, hv0_ne, hv0_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet2
    let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 v0
    have hv_ne : v ≠ 0 := fun h => hv0_ne (by ext i; exact congrFun (congrArg WithLp.ofLp h) i)
    have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    -- (μ E - Eᴴ) v = 0 => μ (v^* E v) = v^* Eᴴ v = conj(v^* E v)
    set q : ℂ := ∑ i : Fin d, ∑ j : Fin d, conj (v i) * E i j * v j
    have hq_conj : conj q = ∑ i : Fin d, ∑ j : Fin d, conj (v i) * Eᴴ i j * v j := by
      dsimp only [q]
      rw [map_sum]
      simp_rw [map_sum, map_mul, Complex.conj_conj, Matrix.conjTranspose_apply, Complex.star_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hq_eq : μ * q = conj q := by
      rw [hq_conj]
      have h0 : ∑ i : Fin d, conj (v i) * ((μ • E - Eᴴ).mulVec v0) i = 0 := by
        rw [hv0_ker]; simp
      have hexp : ∑ i : Fin d, conj (v i) * ((μ • E - Eᴴ).mulVec v0) i =
          μ * q - ∑ i : Fin d, ∑ j : Fin d, conj (v i) * Eᴴ i j * v j := by
        dsimp only [q]
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change conj (v0 i) * ((μ * E i j - Eᴴ i j) * v0 j) =
          μ * (conj (v0 i) * E i j * v0 j) - conj (v0 i) * Eᴴ i j * v0 j
        ring
      rw [hexp] at h0
      exact sub_eq_zero.mp h0
    have hq_ne : q ≠ 0 := by
      have hq_split : q = (∑ i, ∑ j, conj (v i) * A i j * v j) +
          Complex.I * (∑ i, ∑ j, conj (v i) * B i j * v j) - w * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        have hvn : ((‖v‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin d, conj (v i) * v i := by
          rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.ofReal_pow]
          exact (Complex.conj_mul' (v i)).symm
        rw [hvn]
        dsimp only [q, E]
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_sub, mul_add, sub_mul, add_mul, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          ring
      have hAB_le : ‖(∑ i, ∑ j, conj (v i) * A i j * v j) +
          Complex.I * (∑ i, ∑ j, conj (v i) * B i j * v j)‖ ≤
          (frobNorm A + frobNorm B) * ‖v‖ ^ 2 := by
        calc ‖(∑ i, ∑ j, conj (v i) * A i j * v j) +
              Complex.I * (∑ i, ∑ j, conj (v i) * B i j * v j)‖
            ≤ ‖∑ i, ∑ j, conj (v i) * A i j * v j‖ +
              ‖Complex.I * (∑ i, ∑ j, conj (v i) * B i j * v j)‖ := norm_add_le _ _
          _ = ‖∑ i, ∑ j, conj (v i) * A i j * v j‖ +
              ‖∑ i, ∑ j, conj (v i) * B i j * v j‖ := by rw [norm_mul, Complex.norm_I, one_mul]
          _ ≤ frobNorm A * ‖v‖ ^ 2 + frobNorm B * ‖v‖ ^ 2 :=
              add_le_add (quadForm_le_frobNorm A v) (quadForm_le_frobNorm B v)
          _ = (frobNorm A + frobNorm B) * ‖v‖ ^ 2 := by ring
      have hlt : ‖(∑ i, ∑ j, conj (v i) * A i j * v j) +
          Complex.I * (∑ i, ∑ j, conj (v i) * B i j * v j)‖ <
          ‖w * ((‖v‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_norm_pos, hw_norm]
        exact lt_of_le_of_lt hAB_le (mul_lt_mul_of_pos_right hbig hv_norm_pos)
      intro hq0
      rw [hq_split, sub_eq_zero] at hq0
      rw [hq0] at hlt
      exact lt_irrefl _ hlt
    have hμ_norm : ‖μ‖ = 1 := by
      have h1 := congrArg norm hq_eq
      rw [norm_mul, RCLike.norm_conj] at h1
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hq_ne) (by linarith [h1])
    rw [hμ_norm, Real.log_one, max_self]
  exact Multiset.sum_eq_zero fun r hr => by
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hr
    exact hroot_norm μ hμ

/-- Upper bound on Psi near 0: Psi(A, B, x, y) <= C0 + d * max 0 (-log sqrt(x^2 + y^2)). -/
theorem Psi_le_log_bound {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ x y : ℝ, ¬ (x = 0 ∧ y = 0) →
      Psi A B x y ≤ C0 + (d : ℝ) * max 0 (-Real.log √(x ^ 2 + y ^ 2)) := by
  set R0 : ℝ := frobNorm A + frobNorm B
  set M1 : ℝ := 1 + R0 + frobNorm A + frobNorm B
  have hM1 : 1 ≤ M1 := by
    dsimp only [M1, R0]; linarith [frobNorm_nonneg A, frobNorm_nonneg B]
  set C0 : ℝ := (d : ℝ) * Real.log 2 + Real.log ((Nat.factorial d : ℝ) * M1 ^ d)
  have hfac_ge : (1 : ℝ) ≤ (Nat.factorial d : ℝ) * M1 ^ d := by
    have h1 : (1 : ℝ) ≤ (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
    have h2 : (1 : ℝ) ≤ M1 ^ d := one_le_pow₀ hM1
    nlinarith
  have hC0_nn : 0 ≤ C0 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg hfac_ge)
  refine ⟨C0, hC0_nn, fun x y hxy => ?_⟩
  by_cases hbig : R0 < √(x ^ 2 + y ^ 2)
  · rw [Psi_eq_zero_of_large hA hB hdet hbig]
    exact add_nonneg hC0_nn (mul_nonneg (Nat.cast_nonneg d) (le_max_left 0 _))
  push Not at hbig
  -- On r <= R0, every entry of M_θ(x, y) has norm <= M1, so ‖det M_θ‖ <= d! * M1^d
  have hentry : ∀ θ : ℝ, ∀ i j : Fin d,
      ‖(hermitianSlice A B θ -
        ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) i j‖ ≤ M1 := by
    intro θ i j
    have hAij : ‖A i j‖ ≤ frobNorm A := by
      unfold frobNorm
      rw [← Real.sqrt_sq (norm_nonneg (A i j))]
      apply Real.sqrt_le_sqrt
      have hinner : ‖A i j‖ ^ 2 ≤ ∑ k : Fin d, ‖A i k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin d => ‖A i k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      exact le_trans hinner (Finset.single_le_sum (f := fun k : Fin d => ∑ l : Fin d, ‖A k l‖ ^ 2)
        (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i))
    have hBij : ‖B i j‖ ≤ frobNorm B := by
      unfold frobNorm
      rw [← Real.sqrt_sq (norm_nonneg (B i j))]
      apply Real.sqrt_le_sqrt
      have hinner : ‖B i j‖ ^ 2 ≤ ∑ k : Fin d, ‖B i k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin d => ‖B i k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      exact le_trans hinner (Finset.single_le_sum (f := fun k : Fin d => ∑ l : Fin d, ‖B k l‖ ^ 2)
        (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i))
    have hdot : |x * Real.cos θ + y * Real.sin θ| ≤ √(x ^ 2 + y ^ 2) := by
      have hsq : (x * Real.cos θ + y * Real.sin θ) ^ 2 ≤ x ^ 2 + y ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        have hnn : 0 ≤ (x * Real.sin θ - y * Real.cos θ) ^ 2 := sq_nonneg _
        have heq : (x * Real.cos θ + y * Real.sin θ) ^ 2 + (x * Real.sin θ - y * Real.cos θ) ^ 2 =
            x ^ 2 + y ^ 2 := by linear_combination (x ^ 2 + y ^ 2) * hsc
        linarith
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    simp only [hermitianSlice, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    calc ‖(Real.cos θ : ℂ) * A i j + (Real.sin θ : ℂ) * B i j -
          ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) * (if i = j then 1 else 0)‖
        ≤ ‖(Real.cos θ : ℂ) * A i j‖ + ‖(Real.sin θ : ℂ) * B i j‖ +
          ‖((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) * (if i = j then 1 else 0)‖ := by
            calc _ ≤ ‖(Real.cos θ : ℂ) * A i j + (Real.sin θ : ℂ) * B i j‖ +
                  ‖((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) * (if i = j then 1 else 0)‖ :=
                  norm_sub_le _ _
              _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ frobNorm A + frobNorm B + R0 := by
          have hc1 : ‖(Real.cos θ : ℂ) * A i j‖ ≤ frobNorm A := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ)) hAij
          have hs1 : ‖(Real.sin θ : ℂ) * B i j‖ ≤ frobNorm B := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one θ)) hBij
          have hd1 : ‖((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) * (if i = j then 1 else 0)‖ ≤ R0 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            split_ifs
            · rw [norm_one, mul_one]; exact le_trans hdot hbig
            · rw [norm_zero, mul_zero]; exact add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
          linarith
      _ ≤ M1 := by dsimp only [M1]; linarith
  have hdet_le : ∀ θ : ℝ,
      Real.log ‖(hermitianSlice A B θ -
        ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ ≤
        Real.log ((Nat.factorial d : ℝ) * M1 ^ d) := by
    intro θ
    set M := hermitianSlice A B θ -
      ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
    by_cases hM0 : M.det = 0
    · rw [hM0, norm_zero, Real.log_zero]; exact Real.log_nonneg hfac_ge
    have hnorm_le : ‖M.det‖ ≤ (Nat.factorial d : ℝ) * M1 ^ d := by
      rw [Matrix.det_apply]
      calc ‖∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i‖
          ≤ ∑ σ : Equiv.Perm (Fin d), ‖Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i‖ := norm_sum_le _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin d), M1 ^ d := by
            refine Finset.sum_le_sum fun σ _ => ?_
            have hsign : ‖Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i‖ = ‖∏ i : Fin d, M (σ i) i‖ := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [hsign, norm_prod]
            calc ∏ i : Fin d, ‖M (σ i) i‖ ≤ ∏ _i : Fin d, M1 :=
                  Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hentry θ (σ i) i)
              _ = M1 ^ d := by simp
        _ = (Nat.factorial d : ℝ) * M1 ^ d := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    exact Real.log_le_log (norm_pos_iff.mpr hM0) hnorm_le
  -- Bound the integral in Psi
  unfold Psi
  rw [if_neg hxy]
  have hint_M : IntervalIntegrable (fun θ : ℝ => Real.log ‖(hermitianSlice A B θ -
      ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖)
      volume 0 (2 * Real.pi) :=
    (Psi_eq_sum_roots_and_integrable hA hB hdet hxy).1
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖(hermitianSlice A B θ -
        ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ ≤
      2 * Real.pi * Real.log ((Nat.factorial d : ℝ) * M1 ^ d) := by
    have h := intervalIntegral.integral_mono_on (by positivity) hint_M intervalIntegrable_const
      (fun θ _ => hdet_le θ)
    simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h
  have hlogr : ((d : ℝ) / 2) * Real.log (x ^ 2 + y ^ 2) = (d : ℝ) * Real.log √(x ^ 2 + y ^ 2) := by
    have hrpos : 0 < x ^ 2 + y ^ 2 := by
      by_cases hx : x = 0
      · have hy : y ≠ 0 := fun hy => hxy ⟨hx, hy⟩
        nlinarith [sq_pos_of_ne_zero hy]
      · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
    rw [Real.log_sqrt hrpos.le]; ring
  have h1 : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖(hermitianSlice A B θ -
        ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ ≤
      Real.log ((Nat.factorial d : ℝ) * M1 ^ d) := by
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / (2 * Real.pi))
    have hcan : (1 / (2 * Real.pi)) * (2 * Real.pi * Real.log ((Nat.factorial d : ℝ) * M1 ^ d)) =
        Real.log ((Nat.factorial d : ℝ) * M1 ^ d) := by field_simp [Real.pi_pos.ne']
    linarith
  rw [hlogr, sub_eq_add_neg, ← mul_neg]
  have hneg_le : -Real.log √(x ^ 2 + y ^ 2) ≤ max 0 (-Real.log √(x ^ 2 + y ^ 2)) := le_max_right _ _
  have hd_mul : (d : ℝ) * (-Real.log √(x ^ 2 + y ^ 2)) ≤ (d : ℝ) * max 0 (-Real.log √(x ^ 2 + y ^ 2)) :=
    mul_le_mul_of_nonneg_left hneg_le (Nat.cast_nonneg d)
  dsimp only [C0]
  linarith

/-- Rotation symmetry: Psi(B, -A, y, -x) = Psi(A, B, x, y). -/
theorem Psi_rot_symm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (x y : ℝ) :
    Psi B (-A) y (-x) = Psi A B x y := by
  unfold Psi
  have hcond : (y = 0 ∧ -x = 0) ↔ (x = 0 ∧ y = 0) := by constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hxy : x = 0 ∧ y = 0
  · rw [if_pos (hcond.mpr hxy), if_pos hxy]
  · rw [if_neg (mt hcond.mp hxy), if_neg hxy]
    have hsq : y ^ 2 + (-x) ^ 2 = x ^ 2 + y ^ 2 := by ring
    have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(hermitianSlice B (-A) θ -
          ((y * Real.cos θ + -x * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(hermitianSlice A B θ -
          ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ := by
      let f : ℝ → ℝ := fun θ => Real.log ‖(hermitianSlice A B θ -
        ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖
      have hper : Function.Periodic f (2 * Real.pi) := by
        intro θ; dsimp only [f, hermitianSlice]
        simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
      have heq : (fun θ : ℝ => Real.log ‖(hermitianSlice B (-A) θ -
          ((y * Real.cos θ + -x * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖) =
          fun θ => f (θ + Real.pi / 2) := by
        ext θ; dsimp only [f, hermitianSlice]
        rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        congr 3
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
          Matrix.one_apply, smul_eq_mul, Complex.ofReal_neg]
        push_cast; ring
      rw [heq, intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi)]
      simpa only [zero_add] using hper.intervalIntegral_add_eq (Real.pi / 2) 0
    rw [hsq, hint_eq]

/-! ### Section 4: The auxiliary function gLog and its exact 1/s^2 integral -/

noncomputable def gLog (v : ℝ) : ℝ :=
  (1 - v) * Real.log |1 - v| + (1 + v) * Real.log |1 + v|

lemma gLog_zero : gLog 0 = 0 := by unfold gLog; simp

lemma gLog_neg (v : ℝ) : gLog (-v) = gLog v := by
  unfold gLog; ring_nf

private lemma continuous_mul_log_abs : Continuous (fun x : ℝ => x * Real.log |x|) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ => t * Real.log |t|) =ᶠ[𝓝 x] fun t => t * Real.log (-t) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      rw [abs_of_neg ht]
    have hc : ContinuousAt (fun t : ℝ => t * Real.log (-t)) x :=
      continuousAt_id.mul (continuousAt_id.neg.log (by dsimp; linarith))
    exact hc.congr hev.symm
  · rw [ContinuousAt, abs_zero, Real.log_zero, mul_zero]
    have hc0 : Tendsto (fun t : ℝ => |(|t| * Real.log |t|)|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h := ((Real.continuous_mul_log.comp continuous_abs).abs).continuousAt (x := (0 : ℝ))
      simpa only [Function.comp_def, abs_zero, Real.log_zero, mul_zero] using h.tendsto
    refine squeeze_zero_norm (fun t => ?_) hc0
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs]
  · have hev : (fun t : ℝ => t * Real.log |t|) =ᶠ[𝓝 x] fun t => t * Real.log t := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [abs_of_pos ht]
    exact (Real.continuous_mul_log.continuousAt).congr hev.symm

lemma continuous_gLog : Continuous gLog := by
  unfold gLog
  have h1 : Continuous (fun v : ℝ => (1 - v) * Real.log |1 - v|) :=
    continuous_mul_log_abs.comp (continuous_const.sub continuous_id)
  have h2 : Continuous (fun v : ℝ => (1 + v) * Real.log |1 + v|) :=
    continuous_mul_log_abs.comp (continuous_const.add continuous_id)
  exact h1.add h2

private lemma hasDerivAt_mul_log_abs {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t * Real.log |t|) (Real.log |x| + 1) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hev : (fun t : ℝ => t * Real.log |t|) =ᶠ[𝓝 x] fun t => t * Real.log (-t) := by
      filter_upwards [Iio_mem_nhds hneg] with t ht
      rw [abs_of_neg ht]
    have hd_log : HasDerivAt (fun t : ℝ => Real.log (-t)) (x⁻¹) x := by
      have h1 := (hasDerivAt_neg x).log (by linarith : -x ≠ 0)
      refine h1.congr_deriv ?_
      field_simp [hx]
    have hd := (hasDerivAt_id x).mul hd_log
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [id]
    rw [abs_of_neg hneg]
    field_simp [hx]
  · have hev : (fun t : ℝ => t * Real.log |t|) =ᶠ[𝓝 x] fun t => t * Real.log t := by
      filter_upwards [Ioi_mem_nhds hpos] with t ht
      rw [abs_of_pos ht]
    have hd := (hasDerivAt_id x).mul (Real.hasDerivAt_log hpos.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [id]
    rw [abs_of_pos hpos]
    field_simp [hx]

lemma hasDerivAt_gLog {v : ℝ} (h1 : v ≠ 1) (h2 : v ≠ -1) :
    HasDerivAt gLog (Real.log |(1 + v) / (1 - v)|) v := by
  have hd_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub (1 : ℝ)
  have hd_add : HasDerivAt (fun t : ℝ => 1 + t) 1 v := by
    simpa using (hasDerivAt_id v).const_add (1 : ℝ)
  have h1ne : 1 - v ≠ 0 := sub_ne_zero.mpr h1.symm
  have h2ne : 1 + v ≠ 0 := by intro h; apply h2; linarith
  have ha := (hasDerivAt_mul_log_abs h1ne).comp v hd_sub
  have hb := (hasDerivAt_mul_log_abs h2ne).comp v hd_add
  refine (ha.add hb).congr_deriv ?_
  rw [abs_div, Real.log_div (abs_pos.mpr h2ne).ne' (abs_pos.mpr h1ne).ne']
  ring

lemma gLog_mono : MonotoneOn gLog (Ici 0) := by
  have h01 : MonotoneOn gLog (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) continuous_gLog.continuousOn
    · intro v hv
      rw [interior_Icc] at hv
      exact (hasDerivAt_gLog hv.2.ne (by linarith [hv.1])).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      rw [(hasDerivAt_gLog hv.2.ne (by linarith [hv.1])).deriv]
      apply Real.log_nonneg
      rw [abs_of_pos (div_pos (by linarith [hv.1]) (by linarith [hv.2])), one_le_div (by linarith [hv.2])]
      linarith [hv.1]
  have h1inf : MonotoneOn gLog (Ici (1 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1) continuous_gLog.continuousOn
    · intro v hv
      rw [interior_Ici, Set.mem_Ioi] at hv
      exact (hasDerivAt_gLog hv.ne' (by linarith)).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Ici, Set.mem_Ioi] at hv
      rw [(hasDerivAt_gLog hv.ne' (by linarith)).deriv]
      apply Real.log_nonneg
      have hneg : 1 - v < 0 := by linarith
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 + v), abs_of_neg hneg,
        one_le_div (by linarith : 0 < -(1 - v))]
      linarith
  intro x hx y hy hxy
  by_cases hy1 : y ≤ 1
  · exact h01 ⟨hx, le_trans hxy hy1⟩ ⟨hy, hy1⟩ hxy
  · push Not at hy1
    by_cases hx1 : x ≤ 1
    · exact le_trans (h01 ⟨hx, hx1⟩ ⟨zero_le_one, le_rfl⟩ hx1)
        (h1inf (Set.mem_Ici.mpr le_rfl) hy1.le hy1.le)
    · push Not at hx1
      exact h1inf hx1.le hy1.le hxy

lemma gLog_nonneg (v : ℝ) : 0 ≤ gLog v := by
  have h1 : gLog v = gLog |v| := by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]
    · rw [abs_of_nonpos hv, gLog_neg]
  rw [h1, ← gLog_zero]
  exact gLog_mono (Set.mem_Ici.mpr le_rfl) (abs_nonneg v) (abs_nonneg v)

lemma gLog_le_sqrt (v : ℝ) : gLog v ≤ 6 * √|v| + 6 := by
  have h1 : gLog v = gLog |v| := by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]
    · rw [abs_of_nonpos hv, gLog_neg]
  rw [h1]
  set u := |v|
  have hu : 0 ≤ u := abs_nonneg v
  by_cases hu2 : u ≤ 2
  · have hmono : gLog u ≤ gLog 2 := gLog_mono hu (by norm_num) hu2
    have hg2 : gLog 2 ≤ 6 := by
      unfold gLog
      have h1 : |(1 : ℝ) - 2| = 1 := by norm_num
      have h3 : |(1 : ℝ) + 2| = 3 := by norm_num
      rw [h1, h3, Real.log_one, mul_zero, zero_add]
      have hlog3 : Real.log 3 ≤ 2 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
      linarith
    have hsq : 0 ≤ 6 * √u := by positivity
    linarith
  · push Not at hu2
    have hup : 0 < u := by linarith
    have hum : 0 < u - 1 := by linarith
    have hup1 : 0 < u + 1 := by linarith
    have hg_eq : gLog u = 2 * Real.log (u + 1) + (u - 1) * Real.log ((u + 1) / (u - 1)) := by
      unfold gLog
      rw [abs_of_neg (by linarith : 1 - u < 0), abs_of_pos (by linarith : 0 < 1 + u),
        Real.log_div hup1.ne' hum.ne']
      have h1u : -(1 - u) = u - 1 := by ring
      have hu1 : 1 + u = u + 1 := by ring
      rw [h1u, hu1]
      ring
    have hterm2 : (u - 1) * Real.log ((u + 1) / (u - 1)) ≤ 2 := by
      have hlog : Real.log ((u + 1) / (u - 1)) ≤ (u + 1) / (u - 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hup1 hum)
      have hmul := mul_le_mul_of_nonneg_left hlog hum.le
      have hrhs : (u - 1) * ((u + 1) / (u - 1) - 1) = 2 := by field_simp [hum.ne']; ring
      linarith
    have hterm1 : 2 * Real.log (u + 1) ≤ 6 * √u := by
      have hlog : Real.log (u + 1) = 2 * Real.log (√(u + 1)) := by
        rw [Real.log_sqrt hup1.le]; ring
      have hle1 : Real.log (√(u + 1)) ≤ √(u + 1) :=
        le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hup1)) (by linarith)
      have hle2 : √(u + 1) ≤ (3 / 2) * √u := by
        have hsq : u + 1 ≤ ((3 / 2) * √u) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hu]; nlinarith
        exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
      linarith
    linarith

lemma gLog_le_sq (v : ℝ) : gLog v ≤ 24 * v ^ 2 := by
  have h1 : gLog v = gLog |v| := by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]
    · rw [abs_of_nonpos hv, gLog_neg]
  rw [h1, ← sq_abs]
  set u := |v|
  have hu : 0 ≤ u := abs_nonneg v
  by_cases hhalf : u ≤ 1 / 2
  · have hmono : MonotoneOn (fun t : ℝ => 2 * t ^ 2 - gLog t) (Icc (0 : ℝ) (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        ((continuous_const.mul (continuous_pow 2)).sub continuous_gLog).continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        have hd1 : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
          simpa [mul_assoc] using ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).congr_deriv (by ring)
        exact (hd1.sub (hasDerivAt_gLog (by linarith [ht.2]) (by linarith [ht.1]))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hd1 : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
          simpa [mul_assoc] using ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).congr_deriv (by ring)
        have hd : HasDerivAt (fun s : ℝ => 2 * s ^ 2 - gLog s)
            (4 * t - Real.log |(1 + t) / (1 - t)|) t :=
          hd1.sub (hasDerivAt_gLog (by linarith [ht.2]) (by linarith [ht.1]))
        change 0 ≤ deriv (fun s : ℝ => 2 * s ^ 2 - gLog s) t
        rw [hd.deriv]
        have hpos : 0 < (1 + t) / (1 - t) := div_pos (by linarith [ht.1]) (by linarith [ht.2])
        rw [abs_of_pos hpos]
        have hlog := Real.log_le_sub_one_of_pos hpos
        have hrat : (1 + t) / (1 - t) - 1 ≤ 4 * t := by
          have h1t : 0 < 1 - t := by linarith [ht.2]
          rw [show (1 + t) / (1 - t) - 1 = 2 * t / (1 - t) by field_simp [h1t.ne']; ring]
          rw [div_le_iff₀ h1t]
          nlinarith [ht.1, ht.2]
        linarith
    have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨hu, hhalf⟩ hu
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, gLog_zero, sub_self] at hge
    nlinarith [sq_nonneg u]
  · push Not at hhalf
    by_cases hu2 : u ≤ 2
    · have hm : gLog u ≤ gLog 2 := gLog_mono hu (by norm_num) hu2
      have hg2 : gLog 2 ≤ 6 := by
        unfold gLog
        have h1' : |(1 : ℝ) - 2| = 1 := by norm_num
        have h3' : |(1 : ℝ) + 2| = 3 := by norm_num
        rw [h1', h3', Real.log_one, mul_zero, zero_add]
        have hlog3 : Real.log 3 ≤ 2 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
        linarith
      nlinarith
    · push Not at hu2
      have hsq := gLog_le_sqrt u
      rw [abs_of_nonneg hu] at hsq
      have hrt : √u ≤ u := by
        rw [Real.sqrt_le_left hu]; nlinarith
      nlinarith

lemma intervalIntegrable_log_abs_sub (a b c : ℝ) :
    IntervalIntegrable (fun y : ℝ => Real.log |y - c|) volume a b := by
  have hlog_abs : ∀ R : ℝ, 0 ≤ R → IntervalIntegrable (fun t : ℝ => Real.log |t|) volume (-R) R := by
    intro R hR
    have hpos : IntervalIntegrable (fun t : ℝ => Real.log |t|) volume 0 R := by
      refine (intervalIntegrable_log_zero_to hR).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hR] at ht
      rw [abs_of_pos ht.1]
    have hneg : IntervalIntegrable (fun t : ℝ => Real.log |t|) volume (-R) 0 := by
      have h := (hpos.comp_sub_left 0).symm
      simpa only [zero_sub, abs_neg, neg_zero] using h
    exact hneg.trans hpos
  set R : ℝ := max |a - c| |b - c| + 1
  have hR : 0 ≤ R := by positivity
  have ha_mem : a - c ∈ uIcc (-R) R := by
    rw [Set.uIcc_of_le (by linarith)]
    exact ⟨by have := neg_abs_le (a - c); have := le_max_left |a - c| |b - c|; linarith,
      by have := le_abs_self (a - c); have := le_max_left |a - c| |b - c|; linarith⟩
  have hb_mem : b - c ∈ uIcc (-R) R := by
    rw [Set.uIcc_of_le (by linarith)]
    exact ⟨by have := neg_abs_le (b - c); have := le_max_right |a - c| |b - c|; linarith,
      by have := le_abs_self (b - c); have := le_max_right |a - c| |b - c|; linarith⟩
  have hsub := (hlog_abs R hR).mono_set (uIcc_subset_uIcc ha_mem hb_mem)
  have hsh := hsub.comp_sub_right c
  simpa [sub_add_cancel] using hsh

lemma integral_log_abs_sub {M : ℝ} (hM : 0 < M) (c : ℝ) :
    ∫ y in (-M)..M, Real.log |c - y| = 2 * M * Real.log M - 2 * M + M * gLog (c / M) := by
  have hswap : (fun y : ℝ => Real.log |c - y|) = fun y => Real.log |y - c| := by
    ext y; rw [abs_sub_comm]
  rw [hswap]
  let F : ℝ → ℝ := fun y => (y - c) * Real.log |y - c| - y
  have hF_cont : Continuous F :=
    (continuous_mul_log_abs.comp (continuous_id.sub continuous_const)).sub continuous_id
  have hF_deriv : ∀ y : ℝ, y ≠ c → HasDerivAt F (Real.log |y - c|) y := by
    intro y hy
    have hsub : HasDerivAt (fun t : ℝ => t - c) 1 y := by
      simpa using (hasDerivAt_id y).sub_const c
    have h1 := (hasDerivAt_mul_log_abs (sub_ne_zero.mpr hy)).comp y hsub
    exact (h1.sub (hasDerivAt_id y)).congr_deriv (by ring)
  have hint := intervalIntegrable_log_abs_sub (-M) M c
  have hFTC : ∫ y in (-M)..M, Real.log |y - c| = F M - F (-M) := by
    by_cases hc : c ∈ Ioo (-M) M
    · have hint1 : IntervalIntegrable (fun y => Real.log |y - c|) volume (-M) c :=
        intervalIntegrable_log_abs_sub (-M) c c
      have hint2 : IntervalIntegrable (fun y => Real.log |y - c|) volume c M :=
        intervalIntegrable_log_abs_sub c M c
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have h1 : ∫ y in (-M)..c, Real.log |y - c| = F c - F (-M) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hc.1
          (fun y hy => hF_deriv y hy.2.ne) hint1
          (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      have h2 : ∫ y in c..M, Real.log |y - c| = F M - F c :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hc.2
          (fun y hy => hF_deriv y hy.1.ne') hint2
          (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      rw [h1, h2]; ring
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by linarith)
        (fun y hy => hF_deriv y fun hyc => hc (hyc ▸ hy)) hint
        (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hFTC]
  dsimp only [F, gLog]
  have hterm1 : (M - c) * Real.log |M - c| =
      (M - c) * Real.log M + M * ((1 - c / M) * Real.log |1 - c / M|) := by
    by_cases hMc : M - c = 0
    · have hcM : c = M := by linarith
      subst hcM
      simp [div_self hM.ne']
    · have h1c : 1 - c / M ≠ 0 := by
        intro h; apply hMc
        have := congrArg (· * M) h; field_simp [hM.ne'] at this; linarith
      have hfac : |M - c| = M * |1 - c / M| := by
        rw [show M - c = M * (1 - c / M) by field_simp [hM.ne'], abs_mul, abs_of_pos hM]
      rw [hfac, Real.log_mul hM.ne' (abs_pos.mpr h1c).ne']
      field_simp [hM.ne']
  have hterm2 : (-M - c) * Real.log |-M - c| =
      -(M + c) * Real.log M - M * ((1 + c / M) * Real.log |1 + c / M|) := by
    by_cases hMc : M + c = 0
    · have hcM : c = -M := by linarith
      subst hcM
      have hdiv : -M / M = -1 := by field_simp [hM.ne']
      rw [hdiv]
      simp
    · have h1c : 1 + c / M ≠ 0 := by
        intro h; apply hMc
        have := congrArg (· * M) h; field_simp [hM.ne'] at this; linarith
      have hfac : |-M - c| = M * |1 + c / M| := by
        rw [show -M - c = -(M * (1 + c / M)) by field_simp [hM.ne']; ring,
          abs_neg, abs_mul, abs_of_pos hM]
      rw [hfac, Real.log_mul hM.ne' (abs_pos.mpr h1c).ne']
      field_simp [hM.ne']
      ring
  linarith

lemma integral_half_log_sq_add {x M : ℝ} (hx : x ≠ 0) (hM : 0 < M) :
    ∫ y in (-M)..M, (1 / 2 : ℝ) * Real.log (x ^ 2 + y ^ 2) =
      2 * M * Real.log M - 2 * M + M * Real.log (1 + (x / M) ^ 2) +
        2 * |x| * Real.arctan (M / |x|) := by
  let G : ℝ → ℝ := fun y => (y / 2) * Real.log (x ^ 2 + y ^ 2) - y + |x| * Real.arctan (y / |x|)
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hG_deriv : ∀ y ∈ uIcc (-M) M, HasDerivAt G ((1 / 2 : ℝ) * Real.log (x ^ 2 + y ^ 2)) y := by
    intro y _
    have hsq : 0 < x ^ 2 + y ^ 2 := by nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
    have hd1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) y := by
      simpa using (hasDerivAt_id y).div_const (2 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (x ^ 2 + t ^ 2)) ((2 * y) / (x ^ 2 + y ^ 2)) y := by
      have hp : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
      exact hp.log hsq.ne'
    have hd3 : HasDerivAt (fun t : ℝ => |x| * Real.arctan (t / |x|)) (x ^ 2 / (x ^ 2 + y ^ 2)) y := by
      have hd_div : HasDerivAt (fun t : ℝ => t / |x|) (|x|⁻¹) y := by
        simpa using (hasDerivAt_id y).div_const |x|
      have hd_arc := ((Real.hasDerivAt_arctan (y / |x|)).comp y hd_div).const_mul |x|
      refine hd_arc.congr_deriv ?_
      have hsqx : |x| ^ 2 = x ^ 2 := sq_abs x
      field_simp [hxpos.ne', hsq.ne']
      rw [hsqx]
      ring
    refine ((hd1.mul hd2).sub (hasDerivAt_id y) |>.add hd3).congr_deriv ?_
    field_simp [hsq.ne']
    ring
  have hcont : Continuous (fun y : ℝ => (1 / 2 : ℝ) * Real.log (x ^ 2 + y ^ 2)) :=
    continuous_const.mul ((continuous_const.add (continuous_pow 2)).log fun y =>
      (by nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y] : x ^ 2 + y ^ 2 ≠ 0))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont.intervalIntegrable _ _)]
  dsimp only [G]
  rw [neg_sq, show -M / |x| = -(M / |x|) by ring, Real.arctan_neg]
  have hlog : Real.log (x ^ 2 + M ^ 2) = 2 * Real.log M + Real.log (1 + (x / M) ^ 2) := by
    have hfac : x ^ 2 + M ^ 2 = M ^ 2 * (1 + (x / M) ^ 2) := by field_simp [hM.ne']; ring
    rw [hfac, Real.log_mul (sq_pos_of_pos hM).ne' (by positivity), Real.log_pow]
    push_cast; ring
  rw [hlog]; ring

private lemma tsum_odd_inv_sq_ld :
    ∑' k : ℕ, 1 / ((2 * (k : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 8 := by
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) ^ 2)
  have hzeta : HasSum f (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hsum_all : Summable f := hzeta.summable
  have hcomp1 : Summable (fun k : ℕ => f (2 * k)) :=
    hsum_all.comp_injective (fun a b h => by omega)
  have hcomp2 : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hsum_all.comp_injective (fun a b h => by omega)
  have hsplit := tsum_even_add_odd hcomp1 hcomp2
  have heven : ∑' k : ℕ, f (2 * k) = Real.pi ^ 2 / 24 := by
    have heq : (fun k : ℕ => f (2 * k)) = fun k : ℕ => (1 / 4 : ℝ) * f k := by
      ext k; dsimp only [f]; push_cast; ring
    rw [heq, tsum_mul_left, hzeta.tsum_eq]; ring
  have hodd_eq : (fun k : ℕ => f (2 * k + 1)) = fun k : ℕ => 1 / ((2 * (k : ℝ) + 1) ^ 2) := by
    ext k; dsimp only [f]; push_cast; rfl
  rw [heven, hodd_eq, hzeta.tsum_eq] at hsplit
  linarith

private lemma integral_log_ratio_div_Ioc_zero_one :
    IntegrableOn (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / u) (Ioc 0 1) volume ∧
    ∫ u in Ioc (0 : ℝ) 1, Real.log ((1 + u) / (1 - u)) / u = Real.pi ^ 2 / 4 := by
  -- For u ∈ (0, 1), log((1+u)/(1-u)) / u = 2 * ∑' k, u^(2k) / (2k+1)
  have hseries : ∀ u ∈ Ioo (0 : ℝ) 1,
      Real.log ((1 + u) / (1 - u)) / u = 2 * ∑' k : ℕ, u ^ (2 * k) / ((2 * k + 1 : ℕ) : ℝ) := by
    intro u hu
    have hlog_eq : Real.log ((1 + u) / (1 - u)) =
        2 * ∑' k : ℕ, u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
      have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) u,
          HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
        intro t ht
        rw [Set.uIcc_of_le hu.1.le] at ht
        have h1p : 0 < 1 + t := by linarith [ht.1]
        have h1m : 0 < 1 - t := by linarith [ht.2, hu.2]
        have hd1 : HasDerivAt (fun s => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add (1 : ℝ)
        have hd2 : HasDerivAt (fun s => 1 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        refine ((hd1.div hd2 h1m.ne').log (div_pos h1p h1m).ne').congr_deriv ?_
        dsimp only [Pi.div_apply]
        have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hu.2]
        field_simp [h1p.ne', h1m.ne', h1t2]
        ring
      have hF_int : IntervalIntegrable (fun t => 2 / (1 - t ^ 2)) volume 0 u := by
        refine ContinuousOn.intervalIntegrable_of_Icc hu.1.le fun t ht => ?_
        have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hu.2]
        exact (continuousAt_const.div (continuousAt_const.sub ((continuous_pow 2).continuousAt)) hne).continuousWithinAt
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
      have h0 : Real.log ((1 + 0) / (1 - 0)) = 0 := by norm_num
      rw [h0, sub_zero] at hFTC
      have hgeom : ∀ t ∈ Icc (0 : ℝ) u, 2 / (1 - t ^ 2) = 2 * ∑' k : ℕ, t ^ (2 * k) := by
        intro t ht
        have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2, hu.2]
        have hgs := hasSum_geometric_of_lt_one (sq_nonneg t) ht2
        have hpow : (fun k : ℕ => (t ^ 2) ^ k) = fun k : ℕ => t ^ (2 * k) := by
          ext k; rw [← pow_mul]
        rw [hpow] at hgs
        rw [hgs.tsum_eq]; ring
      have hswap : ∫ t in (0 : ℝ)..u, (2 * ∑' k : ℕ, t ^ (2 * k)) =
          2 * ∑' k : ℕ, u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        rw [intervalIntegral.integral_of_le hu.1.le]
        have hts := MeasureTheory.integral_tsum_of_summable_integral_norm
          (μ := volume.restrict (Ioc 0 u)) (F := fun k t => t ^ (2 * k))
          (fun k => (continuous_pow (2 * k)).integrableOn_Ioc) ?_
        · rw [← hts]
          congr 1; ext k
          rw [← intervalIntegral.integral_of_le hu.1.le, integral_pow,
            zero_pow (Nat.succ_ne_zero _), sub_zero]
          push_cast; rfl
        · have hu2 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
          refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
            (fun k => ?_) ((summable_geometric_of_lt_one (sq_nonneg u) hu2).mul_left u)
          calc ∫ t in Ioc 0 u, ‖t ^ (2 * k)‖
              ≤ ∫ _ in Ioc 0 u, (u ^ 2) ^ k := by
                refine setIntegral_mono_on (continuous_pow (2 * k)).norm.integrableOn_Ioc
                  (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun t ht => ?_
                rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1.le _), ← pow_mul]
                exact pow_le_pow_left₀ ht.1.le ht.2 _
            _ = u * (u ^ 2) ^ k := by
                rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hu.1.le, sub_zero]
      rw [← hFTC, ← hswap]
      exact intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hu.1.le] at ht; exact hgeom t ht
    rw [hlog_eq, mul_div_assoc, ← tsum_div_const]
    congr 1; congr 1; ext k
    rw [pow_succ, mul_div_right_comm, mul_div_cancel_right₀ _ hu.1.ne']
  -- Integrate the nonnegative power series term-by-term over Ioc 0 1
  have hF_int : ∀ k : ℕ, Integrable (fun u : ℝ => 2 * (u ^ (2 * k) / ((2 * k + 1 : ℕ) : ℝ)))
      (volume.restrict (Ioc 0 1)) := fun k =>
    (((continuous_pow (2 * k)).div_const _).const_mul 2).integrableOn_Ioc
  have hF_norm : ∀ k : ℕ,
      ∫ u in Ioc (0 : ℝ) 1, ‖2 * (u ^ (2 * k) / ((2 * k + 1 : ℕ) : ℝ))‖ =
        2 * (1 / ((2 * (k : ℝ) + 1) ^ 2)) := by
    intro k
    have hnn : ∀ u ∈ Ioc (0 : ℝ) 1, ‖2 * (u ^ (2 * k) / ((2 * k + 1 : ℕ) : ℝ))‖ =
        (2 / ((2 * k + 1 : ℕ) : ℝ)) * u ^ (2 * k) := by
      intro u hu
      have hu0 : 0 ≤ u := hu.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hnn, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  have hsum_norm : Summable (fun k : ℕ =>
      ∫ u in Ioc (0 : ℝ) 1, ‖2 * (u ^ (2 * k) / ((2 * k + 1 : ℕ) : ℝ))‖) := by
    simp_rw [hF_norm]
    have hbase : Summable (fun k : ℕ => 1 / ((2 * (k : ℝ) + 1) ^ 2)) := by
      have h := (hasSum_zeta_two.summable.comp_injective (fun a b (hab : 2 * a + 1 = 2 * b + 1) => by omega))
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_mul, one_div] using h
    exact hbase.mul_left 2
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm
  have hlog_int : IntegrableOn (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / u) (Ioc 0 1) volume := by
    have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / u)
        (volume.restrict (Ioc 0 1)) := by
      have hm : Measurable (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / u) := by fun_prop
      exact hm.aestronglyMeasurable
    have hdom_int : IntervalIntegrable (fun u : ℝ => (4 : ℝ) + 2 * (Real.log 2 + |Real.log (|1 - u|)|))
        volume 0 1 := by
      have hlog1 : IntervalIntegrable (fun u : ℝ => Real.log |1 - u|) volume 0 1 := by
        simpa [abs_sub_comm] using intervalIntegrable_log_abs_sub 0 1 1
      exact intervalIntegrable_const.add ((intervalIntegrable_const.add hlog1.abs).const_mul 2)
    refine hdom_int.1.mono' hmeas ?_
    have hne1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne1] with u hu hu1
    have hu0 : 0 < u := hu.1
    have hult : u < 1 := lt_of_le_of_ne hu.2 hu1
    have h1p : 0 < 1 + u := by linarith
    have h1m : 0 < 1 - u := by linarith
    have hlog_nn : 0 ≤ Real.log ((1 + u) / (1 - u)) :=
      Real.log_nonneg ((one_le_div h1m).mpr (by linarith))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlog_nn hu0.le)]
    by_cases hhalf : u ≤ 1 / 2
    · have h1 := Real.log_le_sub_one_of_pos (div_pos h1p h1m)
      have h2 : (1 + u) / (1 - u) - 1 ≤ 4 * u := by
        rw [show (1 + u) / (1 - u) - 1 = 2 * u / (1 - u) by field_simp [h1m.ne']; ring,
          div_le_iff₀ h1m]
        nlinarith
      have h3 : Real.log ((1 + u) / (1 - u)) / u ≤ 4 := (div_le_iff₀ hu0).mpr (by linarith)
      have hnn2 : 0 ≤ 2 * (Real.log 2 + |Real.log (|1 - u|)|) :=
        mul_nonneg zero_le_two (add_nonneg (Real.log_nonneg (by norm_num)) (abs_nonneg _))
      linarith
    · push Not at hhalf
      rw [Real.log_div h1p.ne' h1m.ne']
      have h1 : Real.log (1 + u) ≤ Real.log 2 := Real.log_le_log h1p (by linarith)
      have h2 : -Real.log (1 - u) ≤ |Real.log (|1 - u|)| := by
        rw [abs_of_pos h1m]; exact neg_le_abs _
      have h3 : Real.log (1 + u) - Real.log (1 - u) ≤ Real.log 2 + |Real.log (|1 - u|)| := by linarith
      have h4 : (Real.log (1 + u) - Real.log (1 - u)) / u ≤ 2 * (Real.log 2 + |Real.log (|1 - u|)|) := by
        rw [div_le_iff₀ hu0]; nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), abs_nonneg (Real.log (|1 - u|))]
      linarith
  have hae : (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / u) =ᵐ[volume.restrict (Ioc 0 1)]
      fun u => ∑' k : ℕ, 2 * (u ^ (2 * k) / ((2 * k + 1 : ℕ) : ℝ)) := by
    have hne1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne1] with u hu hu1
    rw [hseries u ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩, tsum_mul_left]
  refine ⟨hlog_int, ?_⟩
  rw [integral_congr_ae hae, ← htsum_int]
  have heach : ∀ k : ℕ, ∫ u in Ioc (0 : ℝ) 1, 2 * (u ^ (2 * k) / ((2 * k + 1 : ℕ) : ℝ)) =
      2 * (1 / ((2 * (k : ℝ) + 1) ^ 2)) := by
    intro k
    have h := hF_norm k
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hu0 : 0 ≤ u := hu.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp_rw [heach]
  rw [tsum_mul_left, tsum_odd_inv_sq_ld]
  ring

/-- Core 1D constant evaluation: int_R gLog(s) / s^2 ds = pi^2. -/
theorem integral_gLog_div_sq_one :
    Integrable (fun s : ℝ => gLog s / s ^ 2) volume ∧
    ∫ s : ℝ, gLog s / s ^ 2 = Real.pi ^ 2 := by
  have hint : Integrable (fun s : ℝ => gLog s / s ^ 2) volume := by
    have hmeas : AEStronglyMeasurable (fun s : ℝ => gLog s / s ^ 2) volume :=
      (continuous_gLog.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable
    have hdom_int : Integrable (fun s : ℝ => if |s| ≤ 1 then (24 : ℝ) else 12 * |s| ^ (-(3 / 2 : ℝ))) volume := by
      have h1 : IntegrableOn (fun _ : ℝ => (24 : ℝ)) (Icc (-1 : ℝ) 1) volume :=
        integrableOn_const measure_Icc_lt_top.ne
      have h2 : IntegrableOn (fun s : ℝ => 12 * s ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul 12
      have h3 : IntegrableOn (fun s : ℝ => 12 * |s| ^ (-(3 / 2 : ℝ))) (Iio (-1 : ℝ)) volume := by
        have h := h2.comp_neg
        have heq : -(Ioi (1 : ℝ)) = Iio (-1 : ℝ) := by ext x; simp [Set.mem_neg, lt_neg]
        rw [heq] at h
        refine h.congr_fun (fun s hs => ?_) measurableSet_Iio
        rw [Set.mem_Iio] at hs
        simp [abs_of_neg (by linarith : s < 0)]
      have h2' : IntegrableOn (fun s : ℝ => 12 * |s| ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) volume :=
        h2.congr_fun (fun s hs => by rw [abs_of_pos (lt_trans zero_lt_one hs)]) measurableSet_Ioi
      have h1_ind := h1.integrable_indicator measurableSet_Icc
      have h2_ind := h2'.integrable_indicator measurableSet_Ioi
      have h3_ind := h3.integrable_indicator measurableSet_Iio
      refine ((h1_ind.add h2_ind).add h3_ind).congr (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : |s| ≤ 1
      · have hm : s ∈ Icc (-1 : ℝ) 1 := abs_le.mp hs
        have hni1 : s ∉ Ioi (1 : ℝ) := by simp [Set.mem_Ioi]; linarith [hm.2]
        have hni2 : s ∉ Iio (-1 : ℝ) := by simp [Set.mem_Iio]; linarith [hm.1]
        simp [Set.indicator, hm, hni1, hni2, hs]
      · have hgt : 1 < |s| := not_le.mp hs
        have hnm : s ∉ Icc (-1 : ℝ) 1 := fun h => hs (abs_le.mpr h)
        rcases lt_or_gt_of_ne (abs_pos.mp (lt_trans zero_lt_one hgt)) with hneg | hpos
        · have hi2 : s ∈ Iio (-1 : ℝ) := by
            rw [abs_of_neg hneg] at hgt; rw [Set.mem_Iio]; linarith
          have hni1 : s ∉ Ioi (1 : ℝ) := by simp [Set.mem_Ioi]; linarith
          simp [Set.indicator, hnm, hni1, hi2, hs]
        · have hi1 : s ∈ Ioi (1 : ℝ) := by rw [abs_of_pos hpos] at hgt; exact hgt
          have hni2 : s ∉ Iio (-1 : ℝ) := by simp [Set.mem_Iio]; linarith
          simp [Set.indicator, hnm, hi1, hni2, hs]
    refine hdom_int.mono' hmeas (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (gLog_nonneg s) (sq_nonneg s))]
    split_ifs with hs
    · by_cases hs0 : s = 0
      · subst hs0; simp [gLog_zero]
      · rw [div_le_iff₀ (sq_pos_of_ne_zero hs0)]
        exact gLog_le_sq s
    · have hgt : 1 < |s| := not_le.mp hs
      have hspos : 0 < |s| := lt_trans zero_lt_one hgt
      have hsqrt_le : 1 ≤ √|s| := by rw [Real.le_sqrt zero_le_one hspos.le]; linarith
      have hnum : gLog s ≤ 12 * √|s| := le_trans (gLog_le_sqrt s) (by linarith)
      calc gLog s / s ^ 2 ≤ (12 * √|s|) / s ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg s)
        _ = (12 * √|s|) / |s| ^ 2 := by rw [sq_abs]
        _ = 12 * |s| ^ (-(3 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_natCast |s| 2,
              ← Real.rpow_sub hspos]
            norm_num
  refine ⟨hint, ?_⟩
  -- Reduce to 2 * ∫ s in Ioi 0, gLog s / s^2 by evenness
  have heven : ∫ s : ℝ, gLog s / s ^ 2 = 2 * ∫ s in Ioi (0 : ℝ), gLog s / s ^ 2 := by
    have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint
    have hcompl : (Ioi (0 : ℝ))ᶜ = Iic (0 : ℝ) := Set.compl_Ioi
    rw [hcompl] at hsplit
    have hIic : ∫ s in Iic (0 : ℝ), gLog s / s ^ 2 = ∫ s in Ioi (0 : ℝ), gLog s / s ^ 2 := by
      rw [MeasureTheory.integral_Iic_eq_integral_Iio]
      have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) (volume : Measure ℝ) :=
        Measure.measurePreserving_neg volume
      have himg : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext t; simp
      have hneg := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun s => gLog s / s ^ 2) (Iio (0 : ℝ))
      rw [himg] at hneg
      simp only [gLog_neg, neg_sq] at hneg
      exact hneg.symm
    linarith
  rw [heven]
  -- Evaluate ∫ s in Ioi 0, gLog s / s^2 = pi^2 / 2 by IBP on [ε, 1/ε] as ε → 0+
  have hIoi_val : ∫ s in Ioi (0 : ℝ), gLog s / s ^ 2 = Real.pi ^ 2 / 2 := by
    have hIBP : ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∫ s in ε..(1 / ε), gLog s / s ^ 2 =
          gLog ε / ε - ε * gLog (1 / ε) +
            2 * ∫ u in ε..1, Real.log ((1 + u) / (1 - u)) / u := by
      intro ε hε0 hε1
      have h1ε : 1 < 1 / ε := (one_lt_div hε0).mpr hε1
      let H : ℝ → ℝ := fun t => -gLog t / t
      have hH_cont : ContinuousOn H (Ioi 0) :=
        continuous_gLog.continuousOn.neg.div continuousOn_id fun t ht => ht.ne'
      have hH_deriv : ∀ t : ℝ, 0 < t → t ≠ 1 →
          HasDerivAt H (gLog t / t ^ 2 - Real.log |(1 + t) / (1 - t)| / t) t := by
        intro t ht0 ht1
        have hg := (hasDerivAt_gLog ht1 (by linarith)).neg
        have hd := hg.div (hasDerivAt_id t) ht0.ne'
        refine hd.congr_deriv ?_
        dsimp only [Pi.neg_apply, id]
        field_simp [ht0.ne']
        ring
      have hint_g1 : IntervalIntegrable (fun t : ℝ => gLog t / t ^ 2) volume ε 1 :=
        (hint.integrableOn).intervalIntegrable
      have hint_g2 : IntervalIntegrable (fun t : ℝ => gLog t / t ^ 2) volume 1 (1 / ε) :=
        (hint.integrableOn).intervalIntegrable
      have hint_r1 : IntervalIntegrable (fun t : ℝ => Real.log |(1 + t) / (1 - t)| / t) volume ε 1 := by
        have h1 : IntervalIntegrable (fun t : ℝ => Real.log (1 + t)) volume ε 1 :=
          (ContinuousOn.intervalIntegrable_of_Icc hε1.le fun t ht =>
            ((continuousAt_const.add continuousAt_id).log (by dsimp; linarith [ht.1])).continuousWithinAt)
        have h2 : IntervalIntegrable (fun t : ℝ => Real.log |1 - t|) volume ε 1 := by
          simpa [abs_sub_comm] using intervalIntegrable_log_abs_sub ε 1 1
        have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc ε 1) := by
          rw [Set.uIcc_of_le hε1.le]
          exact continuousOn_inv₀.mono fun t ht => (lt_of_lt_of_le hε0 ht.1).ne'
        have hmul := (h1.sub h2).mul_continuousOn hinv
        refine hmul.congr_ae ?_
        have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne1] with t ht ht1
        rw [Set.uIoc_of_le hε1.le] at ht
        have h1p : 0 < 1 + t := by linarith [ht.1]
        have h1m : 0 < 1 - t := by linarith [lt_of_le_of_ne ht.2 ht1]
        rw [abs_div, abs_of_pos h1p, abs_of_pos h1m, Real.log_div h1p.ne' h1m.ne', div_eq_mul_inv]
      have hint_r2 : IntervalIntegrable (fun t : ℝ => Real.log |(1 + t) / (1 - t)| / t) volume 1 (1 / ε) := by
        have h1 : IntervalIntegrable (fun t : ℝ => Real.log (1 + t)) volume 1 (1 / ε) :=
          (ContinuousOn.intervalIntegrable_of_Icc h1ε.le fun t ht =>
            ((continuousAt_const.add continuousAt_id).log (by dsimp; linarith [ht.1])).continuousWithinAt)
        have h2 : IntervalIntegrable (fun t : ℝ => Real.log |1 - t|) volume 1 (1 / ε) := by
          simpa [abs_sub_comm] using intervalIntegrable_log_abs_sub 1 (1 / ε) 1
        have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc 1 (1 / ε)) := by
          rw [Set.uIcc_of_le h1ε.le]
          exact continuousOn_inv₀.mono fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne'
        have hmul := (h1.sub h2).mul_continuousOn hinv
        refine hmul.congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        rw [Set.uIoc_of_le h1ε.le] at ht
        have h1p : 0 < 1 + t := by linarith [ht.1]
        have h1m : 1 - t ≠ 0 := by linarith [ht.1]
        rw [abs_div, abs_of_pos h1p, Real.log_div h1p.ne' (abs_pos.mpr h1m).ne', div_eq_mul_inv]
      have hFTC1 : ∫ t in ε..1, (gLog t / t ^ 2 - Real.log |(1 + t) / (1 - t)| / t) = H 1 - H ε :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hε1
          (fun t ht => hH_deriv t (lt_trans hε0 ht.1) ht.2.ne) (hint_g1.sub hint_r1)
          ((hH_cont.continuousAt (Ioi_mem_nhds hε0)).tendsto.mono_left nhdsWithin_le_nhds)
          ((hH_cont.continuousAt (Ioi_mem_nhds zero_lt_one)).tendsto.mono_left nhdsWithin_le_nhds)
      have hFTC2 : ∫ t in (1 : ℝ)..(1 / ε), (gLog t / t ^ 2 - Real.log |(1 + t) / (1 - t)| / t) =
          H (1 / ε) - H 1 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto h1ε
          (fun t ht => hH_deriv t (lt_trans zero_lt_one ht.1) ht.1.ne') (hint_g2.sub hint_r2)
          ((hH_cont.continuousAt (Ioi_mem_nhds zero_lt_one)).tendsto.mono_left nhdsWithin_le_nhds)
          ((hH_cont.continuousAt (Ioi_mem_nhds (by positivity : 0 < 1 / ε))).tendsto.mono_left nhdsWithin_le_nhds)
      rw [intervalIntegral.integral_sub hint_g1 hint_r1] at hFTC1
      rw [intervalIntegral.integral_sub hint_g2 hint_r2] at hFTC2
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_g1 hint_g2]
      -- Substitute t = 1/u in ∫ t in 1..(1/ε), log |(1+t)/(1-t)| / t
      have hinv_eq : ∫ t in (1 : ℝ)..(1 / ε), Real.log |(1 + t) / (1 - t)| / t =
          ∫ u in ε..1, Real.log |(1 + u) / (1 - u)| / u := by
        rw [intervalIntegral.integral_of_le h1ε.le, intervalIntegral.integral_of_le hε1.le]
        rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have himg : Inv.inv '' Ioo ε 1 = Ioo (1 : ℝ) (1 / ε) := by
          ext t; simp only [Set.mem_image, Set.mem_Ioo]
          constructor
          · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
            have hu0 : 0 < u := lt_trans hε0 hu1
            exact ⟨(one_lt_inv₀ hu0).mpr hu2, by rw [one_div]; exact inv_strictAnti₀ hε0 hu1⟩
          · rintro ⟨ht1, ht2⟩
            have ht0 : 0 < t := lt_trans zero_lt_one ht1
            refine ⟨t⁻¹, ⟨?_, (inv_lt_one₀ ht0).mpr ht1⟩, inv_inv t⟩
            rw [one_div] at ht2
            have h := inv_strictAnti₀ ht0 ht2
            rwa [inv_inv] at h
        rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
          (fun u hu => (hasDerivAt_inv (lt_trans hε0 hu.1).ne').hasDerivWithinAt)
          (fun a _ b _ h => inv_injective h)]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := lt_trans hε0 hu.1
        have hu1 : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
        rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0))]
        have hrat : |(1 + u⁻¹) / (1 - u⁻¹)| = |(1 + u) / (1 - u)| := by
          have hnum : 1 + u⁻¹ = (1 + u) / u := by field_simp [hu0.ne']; ring
          have hden : 1 - u⁻¹ = -(1 - u) / u := by field_simp [hu0.ne']; ring
          rw [hnum, hden, div_div_div_cancel_right₀ hu0.ne', div_neg, abs_neg]
        rw [hrat]
        field_simp [hu0.ne']
      have hpos_ratio : ∫ u in ε..1, Real.log |(1 + u) / (1 - u)| / u =
          ∫ u in ε..1, Real.log ((1 + u) / (1 - u)) / u := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by rw [ae_iff]; simp
        filter_upwards [hne1] with u hu1 hu
        rw [Set.uIoc_of_le hε1.le] at hu
        rw [abs_of_pos (div_pos (by linarith [hu.1]) (by linarith [lt_of_le_of_ne hu.2 hu1]))]
      have hH_eps : H (1 / ε) = -ε * gLog (1 / ε) := by dsimp only [H]; field_simp [hε0.ne']
      have hH_e : H ε = -(gLog ε / ε) := by dsimp only [H]; rw [neg_div]
      linarith
    -- Pass to the limit as n → ∞ with ε_n = 1 / (n + 2)
    let ε : ℕ → ℝ := fun n => 1 / ((n + 2 : ℕ) : ℝ)
    have hε0 : ∀ n : ℕ, 0 < ε n := fun n => by dsimp only [ε]; positivity
    have hε1 : ∀ n : ℕ, ε n < 1 := fun n => by
      dsimp only [ε]; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < n + 2)
    have hε_lim : Tendsto ε atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
        dsimp only [ε, Function.comp_def]; push_cast; ring
    -- LHS limit: ∫ s in ε n .. (1 / ε n), gLog s / s^2 → ∫ s in Ioi 0, gLog s / s^2
    have hLHS_lim : Tendsto (fun n : ℕ => ∫ s in ε n..(1 / ε n), gLog s / s ^ 2)
        atTop (𝓝 (∫ s in Ioi (0 : ℝ), gLog s / s ^ 2)) := by
      have heq : ∀ n : ℕ, ∫ s in ε n..(1 / ε n), gLog s / s ^ 2 =
          ∫ s in Ioi (0 : ℝ), (Ioc (ε n) (1 / ε n)).indicator (fun t => gLog t / t ^ 2) s := by
        intro n
        rw [intervalIntegral.integral_of_le (by linarith [hε1 n, (one_lt_div (hε0 n)).mpr (hε1 n)]),
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
        congr 1; ext s
        by_cases h1 : s ∈ Ioc (ε n) (1 / ε n)
        · have h2 : s ∈ Ioi (0 : ℝ) := lt_trans (hε0 n) h1.1
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h1]
        · rw [Set.indicator_of_notMem h1]
          by_cases h2 : s ∈ Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
          · rw [Set.indicator_of_notMem h2]
      simp_rw [heq]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun s => gLog s / s ^ 2)
        (fun n => (hint.aestronglyMeasurable.indicator measurableSet_Ioc).restrict)
        hint.integrableOn
        (fun n => Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs]
          by_cases h : s ∈ Ioc (ε n) (1 / ε n)
          · rw [Set.indicator_of_mem h, abs_of_nonneg (div_nonneg (gLog_nonneg s) (sq_nonneg s))]
          · rw [Set.indicator_of_notMem h, abs_zero]
            exact div_nonneg (gLog_nonneg s) (sq_nonneg s))
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Set.mem_Ioi] at hs
      refine tendsto_const_nhds.congr' ?_
      have h1 : ∀ᶠ n : ℕ in atTop, ε n < s := hε_lim.eventually (Iio_mem_nhds hs)
      have h2 : ∀ᶠ n : ℕ in atTop, s ≤ 1 / ε n := by
        have htop : Tendsto (fun n : ℕ => 1 / ε n) atTop atTop := by
          have : (fun n : ℕ => 1 / ε n) = fun n : ℕ => ((n + 2 : ℕ) : ℝ) := by
            ext n; dsimp only [ε]; field_simp
          rw [this]
          exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
        exact htop.eventually (Filter.eventually_ge_atTop s)
      filter_upwards [h1, h2] with n hn1 hn2
      exact (Set.indicator_of_mem (show s ∈ Ioc (ε n) (1 / ε n) from ⟨hn1, hn2⟩)
        (fun t => gLog t / t ^ 2)).symm
    -- RHS limit: 0 - 0 + 2 * (pi^2 / 4) = pi^2 / 2
    have hterm1_lim : Tendsto (fun n : ℕ => gLog (ε n) / ε n) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => div_nonneg (gLog_nonneg _) (hε0 n).le) (fun n => ?_)
        (by simpa using hε_lim.const_mul (24 : ℝ))
      rw [div_le_iff₀ (hε0 n)]
      have := gLog_le_sq (ε n)
      linarith [sq (ε n)]
    have hterm2_lim : Tendsto (fun n : ℕ => ε n * gLog (1 / ε n)) atTop (𝓝 0) := by
      have hbd_lim : Tendsto (fun n : ℕ => 6 * √(ε n) + 6 * ε n) atTop (𝓝 0) := by
        have hsq : Tendsto (fun n : ℕ => √(ε n)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Real.sqrt_zero] using
            (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hε_lim
        simpa using (hsq.const_mul 6).add (hε_lim.const_mul 6)
      refine squeeze_zero (fun n => mul_nonneg (hε0 n).le (gLog_nonneg _)) (fun n => ?_) hbd_lim
      have h1 := gLog_le_sqrt (1 / ε n)
      rw [abs_of_pos (div_pos zero_lt_one (hε0 n))] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (hε0 n).le
      have hsp : 0 < √(ε n) := Real.sqrt_pos.mpr (hε0 n)
      have hsq_eq : ε n * √(1 / ε n) = √(ε n) := by
        calc ε n * √(1 / ε n) = (√(ε n) * √(ε n)) * (√(ε n))⁻¹ := by
              rw [Real.mul_self_sqrt (hε0 n).le, one_div, Real.sqrt_inv]
          _ = √(ε n) := by field_simp [hsp.ne']
      nlinarith
    have hterm3_lim : Tendsto (fun n : ℕ => ∫ u in ε n..1, Real.log ((1 + u) / (1 - u)) / u)
        atTop (𝓝 (Real.pi ^ 2 / 4)) := by
      obtain ⟨hlog_int, hlog_val⟩ := integral_log_ratio_div_Ioc_zero_one
      rw [← hlog_val]
      have heq : ∀ n : ℕ, ∫ u in ε n..1, Real.log ((1 + u) / (1 - u)) / u =
          ∫ u in Ioc (0 : ℝ) 1, (Ioc (ε n) 1).indicator (fun t => Real.log ((1 + t) / (1 - t)) / t) u := by
        intro n
        rw [intervalIntegral.integral_of_le (hε1 n).le,
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        congr 1; ext u
        by_cases h1 : u ∈ Ioc (ε n) 1
        · have h2 : u ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans (hε0 n) h1.1, h1.2⟩
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h1]
        · rw [Set.indicator_of_notMem h1]
          by_cases h2 : u ∈ Ioc (0 : ℝ) 1
          · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
          · rw [Set.indicator_of_notMem h2]
      simp_rw [heq]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun u => ‖Real.log ((1 + u) / (1 - u)) / u‖)
        (fun n => hlog_int.aestronglyMeasurable.indicator measurableSet_Ioc)
        hlog_int.norm
        (fun n => Filter.Eventually.of_forall fun u => by
          by_cases h : u ∈ Ioc (ε n) 1
          · rw [Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hε_lim.eventually (Iio_mem_nhds hu.1)] with n hn
      exact (Set.indicator_of_mem (show u ∈ Ioc (ε n) 1 from ⟨hn, hu.2⟩) _).symm
    have hRHS_lim : Tendsto (fun n : ℕ =>
        gLog (ε n) / ε n - ε n * gLog (1 / ε n) +
          2 * ∫ u in ε n..1, Real.log ((1 + u) / (1 - u)) / u)
        atTop (𝓝 (Real.pi ^ 2 / 2)) := by
      have h := (hterm1_lim.sub hterm2_lim).add (hterm3_lim.const_mul 2)
      convert h using 2; ring
    have hRHS_eq : (fun n : ℕ => ∫ s in ε n..(1 / ε n), gLog s / s ^ 2) =
        fun n => gLog (ε n) / ε n - ε n * gLog (1 / ε n) +
          2 * ∫ u in ε n..1, Real.log ((1 + u) / (1 - u)) / u :=
      funext fun n => hIBP (ε n) (hε0 n) (hε1 n)
    rw [hRHS_eq] at hLHS_lim
    exact tendsto_nhds_unique hLHS_lim hRHS_lim
  rw [hIoi_val]; ring

/-- Scaled 1D gLog integral for every real a: int_R gLog(a * s) / s^2 ds = pi^2 * |a|. -/
theorem integral_gLog_div_sq (a : ℝ) :
    ∫ s : ℝ, gLog (a * s) / s ^ 2 = Real.pi ^ 2 * |a| := by
  by_cases ha : a = 0
  · subst ha; simp [gLog_zero]
  have hapos : 0 < |a| := abs_pos.mpr ha
  have heq : (fun s : ℝ => gLog (a * s) / s ^ 2) = fun s => |a| ^ 2 * (gLog (|a| * s) / (|a| * s) ^ 2) := by
    ext s
    have hg : gLog (a * s) = gLog (|a| * s) := by
      rcases lt_or_gt_of_ne ha with hneg | hpos
      · rw [abs_of_neg hneg, neg_mul, gLog_neg]
      · rw [abs_of_pos hpos]
    rw [hg, mul_pow, mul_div_assoc', mul_div_mul_left _ _ (sq_pos_of_pos hapos).ne']
  rw [heq, MeasureTheory.integral_const_mul,
    Measure.integral_comp_mul_left (fun t : ℝ => gLog t / t ^ 2) |a|,
    abs_inv, abs_of_pos hapos, smul_eq_mul, integral_gLog_div_sq_one.2]
  field_simp [hapos.ne']

/-! ### Section 5: 1D projection of Psi and trace identity for Tr |A|^p and Tr |B|^p -/

private lemma integral_log_sin_zero_pi :
    IntervalIntegrable (fun θ : ℝ => Real.log (Real.sin θ)) volume 0 Real.pi ∧
    ∫ θ in (0 : ℝ)..Real.pi, Real.log (Real.sin θ) = -Real.pi * Real.log 2 := by
  have hnorm_eq : ∀ φ : ℝ, ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ = 2 * |Real.sin (φ / 2)| := by
    intro φ
    have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ ^ 2 = (2 * |Real.sin (φ / 2)|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs]
      have hre : ((1 : ℂ) - Complex.exp (Complex.I * φ)).re = 1 - Real.cos φ := by
        simp [exp_I_mul_re]
      have him : ((1 : ℂ) - Complex.exp (Complex.I * φ)).im = -Real.sin φ := by
        simp [exp_I_mul_im]
      rw [hre, him]
      have hsc := Real.sin_sq_add_cos_sq φ
      have hhalf : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
        have := Real.cos_two_mul' (φ / 2)
        have h2 : 2 * (φ / 2) = φ := by ring
        rw [h2] at this
        have hsc2 := Real.sin_sq_add_cos_sq (φ / 2)
        linarith
      linear_combination hsc - 2 * hhalf
    nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I * φ)), abs_nonneg (Real.sin (φ / 2))]
  have hae : ∀ᵐ φ : ℝ ∂volume.restrict (uIoc 0 (2 * Real.pi)),
      Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ - Real.log 2 = Real.log (Real.sin (φ / 2)) := by
    have hne : ∀ᵐ φ : ℝ ∂volume, φ ≠ 2 * Real.pi := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with φ hφ hφne
    rw [Set.uIoc_of_le (by positivity)] at hφ
    have hsin : 0 < Real.sin (φ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [lt_of_le_of_ne hφ.2 hφne])
    rw [hnorm_eq φ, abs_of_pos hsin, Real.log_mul two_ne_zero hsin.ne']
    ring
  have hint_half : IntervalIntegrable (fun φ : ℝ => Real.log (Real.sin (φ / 2))) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_log_norm_one_sub_exp.sub intervalIntegrable_const).congr_ae hae
  have hint_sin : IntervalIntegrable (fun θ : ℝ => Real.log (Real.sin θ)) volume 0 Real.pi := by
    have h := IntervalIntegrable.comp_mul_left (c := (2 : ℝ)) hint_half
    convert h using 1
    · ext θ; congr 2; ring
    · norm_num
    · ring
  refine ⟨hint_sin, ?_⟩
  have hval_half : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log (Real.sin (φ / 2)) =
      -(2 * Real.pi) * Real.log 2 := by
    have hcongr : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log (Real.sin (φ / 2)) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ - Real.log 2) :=
      intervalIntegral.integral_congr_ae (by
        have hne : ∀ᵐ φ : ℝ ∂volume, φ ≠ 2 * Real.pi := by rw [ae_iff]; simp
        filter_upwards [hne] with φ hφne hφ
        rw [Set.uIoc_of_le (by positivity)] at hφ
        have hsin : 0 < Real.sin (φ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [lt_of_le_of_ne hφ.2 hφne])
        rw [hnorm_eq φ, abs_of_pos hsin, Real.log_mul two_ne_zero hsin.ne']; ring)
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_log_norm_one_sub_exp
      intervalIntegrable_const, integral_log_norm_one_sub_exp_eq_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hcomp := intervalIntegral.integral_comp_mul_left (fun φ => Real.log (Real.sin (φ / 2)))
    (a := (0 : ℝ)) (b := Real.pi) (c := (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 0)
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hrew : (fun θ : ℝ => Real.log (Real.sin (2 * θ / 2))) = fun θ => Real.log (Real.sin θ) := by
    ext θ; congr 2; ring
  rw [hrew, hval_half] at hcomp
  linarith

private lemma norm_det_hermitian_sub_real {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    ‖(H - (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ =
      ∏ k : Fin d, |sortedEig hH k - t| := by
  let Q : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => hH.eigenvectorBasis j i
  have hQ_unit : Qᴴ * Q = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, Q, Matrix.of_apply, RCLike.star_def]
    have hinner : ∑ i : Fin d, conj (hH.eigenvectorBasis j i) * hH.eigenvectorBasis k i =
        @inner ℂ _ _ (hH.eigenvectorBasis j) (hH.eigenvectorBasis k) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ => by simp [RCLike.inner_apply, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j k]
  have hQ_isUnit : IsUnit Q.det := by
    have h1 := congrArg Matrix.det hQ_unit
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero))
  have hHQ : H * Q = Q * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Q, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have heig := congrFun (hH.mulVec_eigenvectorBasis j) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply] at heig
    rw [heig, Complex.real_smul]; ring
  have hsim : Q⁻¹ * (H - (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) * Q =
      Matrix.diagonal (fun i => ((hH.eigenvalues i - t : ℝ) : ℂ)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Q⁻¹ H Q, hHQ, ← Matrix.mul_assoc Q⁻¹ Q,
      Matrix.nonsing_inv_mul Q hQ_isUnit, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.nonsing_inv_mul Q hQ_isUnit]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, hij]
  have hdet_eq : (H - (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det =
      ∏ i : Fin d, ((hH.eigenvalues i - t : ℝ) : ℂ) := by
    have h1 := congrArg Matrix.det hsim
    rw [Matrix.det_diagonal, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      mul_comm (Ring.inverse Q.det) _, mul_assoc, mul_comm (Ring.inverse Q.det) Q.det,
      Ring.mul_inverse_cancel Q.det hQ_isUnit, mul_one] at h1
    exact h1
  rw [hdet_eq, norm_prod]
  have hre : ∏ i : Fin d, ‖((hH.eigenvalues i - t : ℝ) : ℂ)‖ =
      ∏ i : Fin d, |hH.eigenvalues i - t| :=
    Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hre]
  unfold sortedEig
  exact (Equiv.prod_comp (Tuple.sort hH.eigenvalues) (fun i => |hH.eigenvalues i - t|)).symm

private lemma charpoly_hermitian_eq_prod {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    H.charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (sortedEig hH i : ℂ)) := by
  let Q : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => hH.eigenvectorBasis j i
  have hQ_unit : Qᴴ * Q = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, Q, Matrix.of_apply, RCLike.star_def]
    have hinner : ∑ i : Fin d, conj (hH.eigenvectorBasis j i) * hH.eigenvectorBasis k i =
        @inner ℂ _ _ (hH.eigenvectorBasis j) (hH.eigenvectorBasis k) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ => by simp [RCLike.inner_apply, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j k]
  have hQ_isUnit : IsUnit Q.det := by
    have h1 := congrArg Matrix.det hQ_unit
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero))
  have hHQ : H * Q = Q * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Q, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have heig := congrFun (hH.mulVec_eigenvectorBasis j) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply] at heig
    rw [heig, Complex.real_smul]; ring
  have hQ_sim : Q⁻¹ * H * Q = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    rw [Matrix.mul_assoc, hHQ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQ_isUnit, Matrix.one_mul]
  have hsim : (Q⁻¹ * H * Q).charpoly = H.charpoly := by
    rw [Matrix.charpoly_mul_comm (Q⁻¹ * H) Q, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Q hQ_isUnit, Matrix.one_mul]
  have hdiag : (Matrix.diagonal (fun i : Fin d => (hH.eigenvalues i : ℂ))).charpoly =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ)) := by
    rw [Matrix.charpoly, Matrix.charmatrix]
    have hdeq : Matrix.scalar (Fin d) Polynomial.X -
        Polynomial.C.mapMatrix (Matrix.diagonal (fun i : Fin d => (hH.eigenvalues i : ℂ))) =
        Matrix.diagonal (fun i => Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rw [hdeq, Matrix.det_diagonal]
  rw [← hsim, hQ_sim, hdiag]
  unfold sortedEig
  exact (Equiv.prod_comp (Tuple.sort hH.eigenvalues)
    (fun i => Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ))).symm

private lemma monotone_eq_of_map_eq {d : ℕ} {f g : Fin d → ℝ}
    (hf : Monotone f) (hg : Monotone g)
    (hmap : Finset.univ.val.map f = Finset.univ.val.map g) : f = g := by
  have hcount : ∀ c : ℝ,
      (Finset.univ.filter fun i : Fin d => f i ≤ c).card =
      (Finset.univ.filter fun i : Fin d => g i ≤ c).card := by
    intro c
    have hcf : ∀ h : Fin d → ℝ,
        (Finset.univ.filter fun i : Fin d => h i ≤ c).card =
        Multiset.countP (fun x : ℝ => decide (x ≤ c)) (Finset.univ.val.map h) := by
      intro h
      rw [Multiset.countP_map, Finset.card_def, Finset.filter_val]
      simp only [Multiset.countP_eq_card_filter, Function.comp_def, decide_eq_true_eq]
    rw [hcf f, hcf g, hmap]
  ext k
  by_contra hne
  have hstep : ∀ n : ℕ, ∀ j : Fin d, j.1 < n → f j = g j → True := fun _ _ _ _ => trivial
  -- Find minimal index where f and g differ via Nat.find
  have hex : ∃ m : ℕ, ∃ hm : m < d, f ⟨m, hm⟩ ≠ g ⟨m, hm⟩ := ⟨k.1, k.2, hne⟩
  classical
  let m := Nat.find hex
  obtain ⟨hm, hne_m⟩ := Nat.find_spec hex
  have hprev : ∀ j : Fin d, j.1 < m → f j = g j := fun j hj => by
    by_contra hjne
    exact Nat.find_min hex hj ⟨j.2, hjne⟩
  rcases lt_or_gt_of_ne hne_m with hlt | hgt
  · have hcf : m + 1 ≤ (Finset.univ.filter fun i : Fin d => f i ≤ f ⟨m, hm⟩).card := by
      have hsub : (Finset.univ.filter fun i : Fin d => i.1 ≤ m) ⊆
          (Finset.univ.filter fun i : Fin d => f i ≤ f ⟨m, hm⟩) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hf (show i ≤ ⟨m, hm⟩ from hi)
      have hcard_le : (Finset.univ.filter fun i : Fin d => i.1 ≤ m).card = m + 1 := by
        have hbij : (Finset.univ.filter fun i : Fin d => i.1 ≤ m).card = (Finset.range (m + 1)).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_range]; omega
          · intro a _ b _ h; exact Fin.ext h
          · intro r hr; simp only [Finset.mem_range] at hr
            exact ⟨⟨r, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
        rw [hbij, Finset.card_range]
      rw [← hcard_le]
      exact Finset.card_le_card hsub
    have hcg : (Finset.univ.filter fun i : Fin d => g i ≤ f ⟨m, hm⟩).card ≤ m := by
      have hsub : (Finset.univ.filter fun i : Fin d => g i ≤ f ⟨m, hm⟩) ⊆
          (Finset.univ.filter fun i : Fin d => i.1 < m) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hge; push Not at hge
        have : g ⟨m, hm⟩ ≤ g i := hg (show ⟨m, hm⟩ ≤ i from hge)
        linarith
      have hcard_lt : (Finset.univ.filter fun i : Fin d => i.1 < m).card = m := by
        have hbij : (Finset.univ.filter fun i : Fin d => i.1 < m).card = (Finset.range m).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_range]; exact hi
          · intro a _ b _ h; exact Fin.ext h
          · intro r hr; simp only [Finset.mem_range] at hr
            exact ⟨⟨r, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hr, rfl⟩
        rw [hbij, Finset.card_range]
      exact (Finset.card_le_card hsub).trans_eq hcard_lt
    have := hcount (f ⟨m, hm⟩)
    omega
  · have hcg : m + 1 ≤ (Finset.univ.filter fun i : Fin d => g i ≤ g ⟨m, hm⟩).card := by
      have hsub : (Finset.univ.filter fun i : Fin d => i.1 ≤ m) ⊆
          (Finset.univ.filter fun i : Fin d => g i ≤ g ⟨m, hm⟩) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hg (show i ≤ ⟨m, hm⟩ from hi)
      have hcard_le : (Finset.univ.filter fun i : Fin d => i.1 ≤ m).card = m + 1 := by
        have hbij : (Finset.univ.filter fun i : Fin d => i.1 ≤ m).card = (Finset.range (m + 1)).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_range]; omega
          · intro a _ b _ h; exact Fin.ext h
          · intro r hr; simp only [Finset.mem_range] at hr
            exact ⟨⟨r, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
        rw [hbij, Finset.card_range]
      rw [← hcard_le]
      exact Finset.card_le_card hsub
    have hcf : (Finset.univ.filter fun i : Fin d => f i ≤ g ⟨m, hm⟩).card ≤ m := by
      have hsub : (Finset.univ.filter fun i : Fin d => f i ≤ g ⟨m, hm⟩) ⊆
          (Finset.univ.filter fun i : Fin d => i.1 < m) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hge; push Not at hge
        have : f ⟨m, hm⟩ ≤ f i := hf (show ⟨m, hm⟩ ≤ i from hge)
        linarith
      have hcard_lt : (Finset.univ.filter fun i : Fin d => i.1 < m).card = m := by
        have hbij : (Finset.univ.filter fun i : Fin d => i.1 < m).card = (Finset.range m).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_range]; exact hi
          · intro a _ b _ h; exact Fin.ext h
          · intro r hr; simp only [Finset.mem_range] at hr
            exact ⟨⟨r, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hr, rfl⟩
        rw [hbij, Finset.card_range]
      exact (Finset.card_le_card hsub).trans_eq hcard_lt
    have := hcount (g ⟨m, hm⟩)
    omega

private lemma sortedEig_smul_pos {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {c : ℝ} (hc : 0 < c) (hHc : ((c : ℂ) • H).IsHermitian) (k : Fin d) :
    sortedEig hHc k = c * sortedEig hH k := by
  have hroots : Finset.univ.val.map (fun i : Fin d => (sortedEig hHc i : ℂ)) =
      Finset.univ.val.map (fun i : Fin d => ((c * sortedEig hH i : ℝ) : ℂ)) := by
    have hpoly_smul : ((c : ℂ) • H).charpoly =
        ∏ i : Fin d, (Polynomial.X - Polynomial.C ((c * sortedEig hH i : ℝ) : ℂ)) := by
      let Q : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => hH.eigenvectorBasis j i
      have hQ_unit : Qᴴ * Q = 1 := by
        ext j k
        rw [Matrix.mul_apply, Matrix.one_apply]
        simp only [Matrix.conjTranspose_apply, Q, Matrix.of_apply, RCLike.star_def]
        have hinner : ∑ i : Fin d, conj (hH.eigenvectorBasis j i) * hH.eigenvectorBasis k i =
            @inner ℂ _ _ (hH.eigenvectorBasis j) (hH.eigenvectorBasis k) := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ => by simp [RCLike.inner_apply, mul_comm]
        rw [hinner, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j k]
      have hQ_isUnit : IsUnit Q.det := by
        have h1 := congrArg Matrix.det hQ_unit
        rw [Matrix.det_mul, Matrix.det_one] at h1
        exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero))
      have hHQ : ((c : ℂ) • H) * Q = Q * Matrix.diagonal (fun i => ((c * hH.eigenvalues i : ℝ) : ℂ)) := by
        ext i j
        rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply]
        simp only [Q, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, smul_eq_mul, Complex.ofReal_mul]
        have heig := congrFun (hH.mulVec_eigenvectorBasis j) i
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply] at heig
        rw [heig, Complex.real_smul]; ring
      have hQ_sim : Q⁻¹ * ((c : ℂ) • H) * Q = Matrix.diagonal (fun i => ((c * hH.eigenvalues i : ℝ) : ℂ)) := by
        rw [Matrix.mul_assoc, hHQ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQ_isUnit, Matrix.one_mul]
      have hsim : (Q⁻¹ * ((c : ℂ) • H) * Q).charpoly = ((c : ℂ) • H).charpoly := by
        rw [Matrix.charpoly_mul_comm (Q⁻¹ * ((c : ℂ) • H)) Q, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv Q hQ_isUnit, Matrix.one_mul]
      rw [← hsim, hQ_sim, Matrix.charpoly, Matrix.charmatrix]
      have hdeq : Matrix.scalar (Fin d) Polynomial.X -
          Polynomial.C.mapMatrix (Matrix.diagonal (fun i : Fin d => ((c * hH.eigenvalues i : ℝ) : ℂ))) =
          Matrix.diagonal (fun i => Polynomial.X - Polynomial.C ((c * hH.eigenvalues i : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
      rw [hdeq, Matrix.det_diagonal]
      unfold sortedEig
      exact (Equiv.prod_comp (Tuple.sort hH.eigenvalues)
        (fun i => Polynomial.X - Polynomial.C ((c * hH.eigenvalues i : ℝ) : ℂ))).symm
    have hprod_roots : ∀ (f : Fin d → ℂ),
        (∏ i : Fin d, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
      intro f
      rw [Polynomial.roots_prod (fun i => Polynomial.X - Polynomial.C (f i)) Finset.univ
        (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (f i))]
      simp [Polynomial.roots_X_sub_C]
    rw [← hprod_roots, ← charpoly_hermitian_eq_prod hHc, hpoly_smul, hprod_roots]
  have hmap_re : Finset.univ.val.map (sortedEig hHc) =
      Finset.univ.val.map (fun i : Fin d => c * sortedEig hH i) := by
    have h := congrArg (Multiset.map Complex.re) hroots
    simpa [Multiset.map_map, Function.comp_def] using h
  have hmono1 : Monotone (sortedEig hHc) := sortedEig_monotone hHc
  have hmono2 : Monotone (fun i : Fin d => c * sortedEig hH i) := fun a b hab =>
    mul_le_mul_of_nonneg_left (sortedEig_monotone hH hab) hc.le
  exact congrFun (monotone_eq_of_map_eq hmono1 hmono2 hmap_re) k

private lemma sum_sortedEig_neg {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (hHn : (-H).IsHermitian) (f : ℝ → ℝ) :
    ∑ k : Fin d, f (sortedEig hHn k) = ∑ k : Fin d, f (-sortedEig hH k) := by
  have hroots : Finset.univ.val.map (fun i : Fin d => (sortedEig hHn i : ℂ)) =
      Finset.univ.val.map (fun i : Fin d => ((-sortedEig hH i : ℝ) : ℂ)) := by
    have hpoly_neg : (-H).charpoly =
        ∏ i : Fin d, (Polynomial.X - Polynomial.C ((-sortedEig hH i : ℝ) : ℂ)) := by
      let Q : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => hH.eigenvectorBasis j i
      have hQ_unit : Qᴴ * Q = 1 := by
        ext j k
        rw [Matrix.mul_apply, Matrix.one_apply]
        simp only [Matrix.conjTranspose_apply, Q, Matrix.of_apply, RCLike.star_def]
        have hinner : ∑ i : Fin d, conj (hH.eigenvectorBasis j i) * hH.eigenvectorBasis k i =
            @inner ℂ _ _ (hH.eigenvectorBasis j) (hH.eigenvectorBasis k) := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ => by simp [RCLike.inner_apply, mul_comm]
        rw [hinner, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j k]
      have hQ_isUnit : IsUnit Q.det := by
        have h1 := congrArg Matrix.det hQ_unit
        rw [Matrix.det_mul, Matrix.det_one] at h1
        exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero))
      have hHQ : (-H) * Q = Q * Matrix.diagonal (fun i => ((-hH.eigenvalues i : ℝ) : ℂ)) := by
        ext i j
        rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
        simp only [Q, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Complex.ofReal_neg]
        have heig := congrFun (hH.mulVec_eigenvectorBasis j) i
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply] at heig
        rw [heig, Complex.real_smul]; ring
      have hQ_sim : Q⁻¹ * (-H) * Q = Matrix.diagonal (fun i => ((-hH.eigenvalues i : ℝ) : ℂ)) := by
        rw [Matrix.mul_assoc, hHQ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQ_isUnit, Matrix.one_mul]
      have hsim : (Q⁻¹ * (-H) * Q).charpoly = (-H).charpoly := by
        rw [Matrix.charpoly_mul_comm (Q⁻¹ * (-H)) Q, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv Q hQ_isUnit, Matrix.one_mul]
      rw [← hsim, hQ_sim, Matrix.charpoly, Matrix.charmatrix]
      have hdeq : Matrix.scalar (Fin d) Polynomial.X -
          Polynomial.C.mapMatrix (Matrix.diagonal (fun i : Fin d => ((-hH.eigenvalues i : ℝ) : ℂ))) =
          Matrix.diagonal (fun i => Polynomial.X - Polynomial.C ((-hH.eigenvalues i : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
      rw [hdeq, Matrix.det_diagonal]
      unfold sortedEig
      exact (Equiv.prod_comp (Tuple.sort hH.eigenvalues)
        (fun i => Polynomial.X - Polynomial.C ((-hH.eigenvalues i : ℝ) : ℂ))).symm
    have hprod_roots : ∀ (f : Fin d → ℂ),
        (∏ i : Fin d, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
      intro f
      rw [Polynomial.roots_prod (fun i => Polynomial.X - Polynomial.C (f i)) Finset.univ
        (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (f i))]
      simp [Polynomial.roots_X_sub_C]
    rw [← hprod_roots, ← charpoly_hermitian_eq_prod hHn, hpoly_neg, hprod_roots]
  have h := congrArg (fun m : Multiset ℂ => (m.map fun z => f z.re).sum) hroots
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at h
  exact h

private lemma integral_inv_sqrt_abs_sub_le {M : ℝ} (hM : 0 < M) (c : ℝ) :
    ∫ y in Ioc (-M) M, |y - c| ^ (-(1 / 2 : ℝ)) ≤ 4 * √(2 * M) := by
  have hint_pos : ∀ a b : ℝ, a ≤ b → c ≤ a →
      ∫ y in a..b, |y - c| ^ (-(1 / 2 : ℝ)) = 2 * √(b - c) - 2 * √(a - c) := by
    intro a b hab hca
    have hcont : Continuous (fun y : ℝ => 2 * √(y - c)) := by fun_prop
    have hderiv : ∀ y ∈ Ioo a b,
        HasDerivAt (fun t : ℝ => 2 * √(t - c)) (|y - c| ^ (-(1 / 2 : ℝ))) y := by
      intro y hy
      have hyc : 0 < y - c := by linarith [hy.1]
      have hd1 : HasDerivAt (fun t : ℝ => t - c) 1 y := by
        simpa using (hasDerivAt_id y).sub_const c
      refine ((hd1.sqrt hyc.ne').const_mul 2).congr_deriv ?_
      rw [abs_of_pos hyc, Real.rpow_neg hyc.le, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr hyc).ne']
    have hint : IntervalIntegrable (fun y : ℝ => |y - c| ^ (-(1 / 2 : ℝ))) volume a b := by
      have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume (a - c) (b - c) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
      have hsh : IntervalIntegrable (fun y : ℝ => (y - c) ^ (-(1 / 2 : ℝ))) volume a b := by
        simpa only [sub_add_cancel] using h0.comp_sub_right c
      refine hsh.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      rw [Set.uIoc_of_le hab] at hy
      rw [abs_of_pos (by linarith [hy.1])]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hderiv hint
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hint_neg : ∀ a b : ℝ, a ≤ b → b ≤ c →
      ∫ y in a..b, |y - c| ^ (-(1 / 2 : ℝ)) = 2 * √(c - a) - 2 * √(c - b) := by
    intro a b hab hbc
    have hcont : Continuous (fun y : ℝ => -2 * √(c - y)) := by fun_prop
    have hderiv : ∀ y ∈ Ioo a b,
        HasDerivAt (fun t : ℝ => -2 * √(c - t)) (|y - c| ^ (-(1 / 2 : ℝ))) y := by
      intro y hy
      have hcy : 0 < c - y := by linarith [hy.2]
      have hd1 : HasDerivAt (fun t : ℝ => c - t) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub c
      refine ((hd1.sqrt hcy.ne').const_mul (-2)).congr_deriv ?_
      rw [abs_of_neg (by linarith : y - c < 0), show -(y - c) = c - y by ring,
        Real.rpow_neg hcy.le, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr hcy).ne']
    have hint : IntervalIntegrable (fun y : ℝ => |y - c| ^ (-(1 / 2 : ℝ))) volume a b := by
      have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume (c - b) (c - a) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
      have hsh : IntervalIntegrable (fun y : ℝ => (c - y) ^ (-(1 / 2 : ℝ))) volume a b := by
        simpa only [sub_sub_cancel] using (h0.comp_sub_left c).symm
      refine hsh.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      rw [Set.uIoc_of_le hab] at hy
      rw [abs_of_nonpos (by linarith [hy.2]), show -(y - c) = c - y by ring]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hderiv hint
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      linarith
  have hsqrt_sub : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → √(u + v) - √u ≤ √v := by
    intro u v hu hv
    have hle : √(u + v) ≤ √u + √v := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v]
    linarith
  rw [← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  by_cases h1 : c ≤ -M
  · rw [hint_pos (-M) M (by linarith) h1]
    have h := hsqrt_sub (-M - c) (2 * M) (by linarith) (by positivity)
    rw [show -M - c + 2 * M = M - c by ring] at h
    have hnn : 0 ≤ √(2 * M) := Real.sqrt_nonneg _
    linarith
  · push Not at h1
    by_cases h2 : M ≤ c
    · rw [hint_neg (-M) M (by linarith) h2]
      have h := hsqrt_sub (c - M) (2 * M) (by linarith) (by positivity)
      rw [show c - M + 2 * M = c - -M by ring] at h
      have hnn : 0 ≤ √(2 * M) := Real.sqrt_nonneg _
      linarith
    · push Not at h2
      have hi1 : IntervalIntegrable (fun y : ℝ => |y - c| ^ (-(1 / 2 : ℝ))) volume (-M) c := by
        have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 (c - (-M)) :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
        have hsh : IntervalIntegrable (fun y : ℝ => (c - y) ^ (-(1 / 2 : ℝ))) volume (-M) c := by
          simpa only [sub_sub_cancel, sub_zero] using (h0.comp_sub_left c).symm
        refine hsh.congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
        rw [Set.uIoc_of_le h1.le] at hy
        rw [abs_of_nonpos (by linarith [hy.2]), show -(y - c) = c - y by ring]
      have hi2 : IntervalIntegrable (fun y : ℝ => |y - c| ^ (-(1 / 2 : ℝ))) volume c M := by
        have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 (M - c) :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
        have hsh : IntervalIntegrable (fun y : ℝ => (y - c) ^ (-(1 / 2 : ℝ))) volume c M := by
          simpa only [zero_add, sub_add_cancel] using h0.comp_sub_right c
        refine hsh.congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
        rw [Set.uIoc_of_le h2.le] at hy
        rw [abs_of_pos (by linarith [hy.1])]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        hint_neg (-M) c h1.le le_rfl, hint_pos c M h2.le le_rfl]
      simp only [sub_self, Real.sqrt_zero, mul_zero, sub_zero]
      have ha : √(c - -M) ≤ √(2 * M) := Real.sqrt_le_sqrt (by linarith)
      have hb : √(M - c) ≤ √(2 * M) := Real.sqrt_le_sqrt (by linarith)
      linarith

private lemma hermitian_add_smul {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (u : ℝ) :
    (B + (u : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA.eq, hB.eq]
  simp only [RCLike.star_def, Complex.conj_ofReal]

/-- Finite-window Fubini identity for Psi(A, B, x, y) on [-M, M]. -/
private lemma Psi_integral_Icc {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {x : ℝ} (hx : x ≠ 0) {M : ℝ} (hM : 0 < M) :
    ∫ y in (-M)..M, Psi A B x y =
      (1 / Real.pi) * (∫ s : ℝ,
        (∑ k : Fin d, gLog ((sortedEig (hermitian_add_smul hA hB (M * s)) k - x * (M * s)) / M)) *
          (M ^ 2 / (1 + (M * s) ^ 2))) -
      (d : ℝ) * (M * Real.log (1 + (x / M) ^ 2) + 2 * |x| * Real.arctan (M / |x|)) := by
  let hBuA : ∀ u : ℝ, (B + (u : ℂ) • A).IsHermitian := hermitian_add_smul hA hB
  have hxy : ∀ y : ℝ, ¬ (x = 0 ∧ y = 0) := fun y h => hx h.1
  -- Express Psi on [-M, M] with integral over [0, pi] using pi-periodicity
  have hpi_half : ∀ y : ℝ,
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(hermitianSlice A B θ -
          ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.log ‖(hermitianSlice A B θ -
          ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ := by
    intro y
    let f : ℝ → ℝ := fun θ => Real.log ‖(hermitianSlice A B θ -
      ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖
    have hper : Function.Periodic f Real.pi := by
      intro θ
      dsimp only [f, hermitianSlice]
      have hneg : ((Real.cos (θ + Real.pi) : ℂ) • A + (Real.sin (θ + Real.pi) : ℂ) • B -
          ((x * Real.cos (θ + Real.pi) + y * Real.sin (θ + Real.pi) : ℝ) : ℂ) •
            (1 : Matrix (Fin d) (Fin d) ℂ)) =
          -( (Real.cos θ : ℂ) • A + (Real.sin θ : ℂ) • B -
            ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ) := by
        rw [Real.cos_add_pi, Real.sin_add_pi]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
          Matrix.one_apply, smul_eq_mul, Complex.ofReal_neg]
        push_cast; ring
      rw [hneg, Matrix.det_neg, Fintype.card_fin, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul]
    have hf_int : IntervalIntegrable f volume 0 (2 * Real.pi) :=
      (Psi_eq_sum_roots_and_integrable hA hB hdet (hxy y)).1
    have h1 : IntervalIntegrable f volume 0 Real.pi :=
      hf_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith [Real.pi_pos]⟩)))
    have h2 : IntervalIntegrable f volume Real.pi (2 * Real.pi) :=
      hf_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith [Real.pi_pos]⟩)))
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hper2 : ∫ θ in Real.pi..(2 * Real.pi), f θ = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
      simpa [show Real.pi + Real.pi = 2 * Real.pi by ring] using hper.intervalIntegral_add_eq Real.pi 0
    rw [hper2]; ring
  -- Joint integrability of log ‖det(...)‖ on Ioc 0 pi × Ioc (-M) M
  let Fdet : ℝ × ℝ → ℝ := fun p =>
    Real.log ‖(hermitianSlice A B p.1 -
      ((x * Real.cos p.1 + p.2 * Real.sin p.1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖
  have hFdet_fac : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      let u := Real.cos θ / Real.sin θ
      ∀ᵐ y : ℝ ∂volume, Fdet (θ, y) =
        (d : ℝ) * Real.log (Real.sin θ) +
          ∑ k : Fin d, Real.log |sortedEig (hBuA u) k - x * u - y| := by
    intro θ hθ u
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hae_y : ∀ᵐ y : ℝ ∂volume, ∀ k : Fin d, sortedEig (hBuA u) k - x * u - y ≠ 0 := by
      have hfin : ({y : ℝ | ∃ k : Fin d, sortedEig (hBuA u) k - x * u - y = 0}).Finite := by
        refine (Set.finite_range (fun k : Fin d => sortedEig (hBuA u) k - x * u)).subset ?_
        rintro y ⟨k, hk⟩; exact ⟨k, by linarith⟩
      rw [ae_iff]
      have hsub : {y : ℝ | ¬ ∀ k : Fin d, sortedEig (hBuA u) k - x * u - y ≠ 0} ⊆
          {y : ℝ | ∃ k : Fin d, sortedEig (hBuA u) k - x * u - y = 0} := by
        intro y hy; push Not at hy; exact hy
      exact measure_mono_null hsub (hfin.countable.measure_zero volume)
    filter_upwards [hae_y] with y hy
    dsimp only [Fdet]
    have hmat : hermitianSlice A B θ -
        ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        (Real.sin θ : ℂ) • (B + (u : ℂ) • A - ((x * u + y : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      ext i j
      simp only [hermitianSlice, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, u]
      have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
      split_ifs
      · simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
        field_simp [hsinC]; ring
      · simp only [Complex.ofReal_div]
        field_simp [hsinC]; ring
    rw [hmat, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hsin, norm_det_hermitian_sub_real (hBuA u) (x * u + y)]
    have hprod_pos : ∏ k : Fin d, |sortedEig (hBuA u) k - (x * u + y)| ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k _
      rw [abs_ne_zero, show sortedEig (hBuA u) k - (x * u + y) = sortedEig (hBuA u) k - x * u - y by ring]
      exact hy k
    rw [Real.log_mul (pow_pos hsin d).ne' hprod_pos, Real.log_pow,
      Real.log_prod fun k _ => by
        rw [abs_ne_zero, show sortedEig (hBuA u) k - (x * u + y) = sortedEig (hBuA u) k - x * u - y by ring]
        exact hy k]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; ring
  have hFdet_joint : Integrable Fdet ((volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc (-M) M))) := by
    have hmeas : AEStronglyMeasurable Fdet
        ((volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc (-M) M))) := by
      have hcont_det : Continuous (fun p : ℝ × ℝ => (hermitianSlice A B p.1 -
          ((x * Real.cos p.1 + p.2 * Real.sin p.1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det) := by
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        simp only [hermitianSlice, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        fun_prop
      exact (Real.measurable_log.comp (continuous_norm.comp hcont_det).measurable).aestronglyMeasurable
    rw [MeasureTheory.integrable_prod_iff hmeas]
    have hne_pi : ∀ᵐ θ : ℝ ∂volume, θ ≠ Real.pi := by rw [ae_iff]; simp
    have hθ_int : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc 0 Real.pi),
        Integrable (fun y => Fdet (θ, y)) (volume.restrict (Ioc (-M) M)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_pi] with θ hθ hθne
      have hθoo : θ ∈ Ioo (0 : ℝ) Real.pi := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθne⟩
      set u := Real.cos θ / Real.sin θ
      have hsum_int : Integrable (fun y => (d : ℝ) * Real.log (Real.sin θ) +
          ∑ k : Fin d, Real.log |sortedEig (hBuA u) k - x * u - y|)
          (volume.restrict (Ioc (-M) M)) := by
        refine (integrableOn_const measure_Ioc_lt_top.ne).add (integrable_finset_sum _ fun k _ => ?_)
        have h := intervalIntegrable_log_abs_sub (-M) M (sortedEig (hBuA u) k - x * u)
        refine (h.1).congr (Filter.Eventually.of_forall fun y => ?_)
        dsimp only; rw [abs_sub_comm]
      exact hsum_int.congr (ae_restrict_of_ae ((hFdet_fac θ hθoo).mono fun _ h => h.symm))
    refine ⟨hθ_int, ?_⟩
    -- Bound ∫ y in Ioc (-M) M, ‖Fdet (θ, y)‖ by C1 + C2 * |log (sin θ)|
    set C0 : ℝ := 1 + frobNorm B + frobNorm A + |x| + M
    have hC0_ge : 1 ≤ C0 := by
      have := frobNorm_nonneg A; have := frobNorm_nonneg B; have := abs_nonneg x; linarith
    have hdom_θ : Integrable (fun θ : ℝ =>
        (d : ℝ) * (2 * M * |Real.log (Real.sin θ)| + 2 * M * Real.log C0 +
          2 * M * |Real.log (Real.sin θ)| + 8 * √(2 * M))) (volume.restrict (Ioc 0 Real.pi)) := by
      have hls : Integrable (fun θ : ℝ => |Real.log (Real.sin θ)|) (volume.restrict (Ioc 0 Real.pi)) :=
        integral_log_sin_zero_pi.1.1.abs
      have hc : ∀ c : ℝ, Integrable (fun _ : ℝ => c) (volume.restrict (Ioc 0 Real.pi)) := fun c =>
        integrableOn_const measure_Ioc_lt_top.ne
      exact (((hls.const_mul (2 * M)).add (hc (2 * M * Real.log C0))).add
        (hls.const_mul (2 * M)) |>.add (hc (8 * √(2 * M)))).const_mul (d : ℝ)
    refine hdom_θ.mono' (AEStronglyMeasurable.integral_prod_right' hmeas.norm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_pi] with θ hθ hθne
    have hθoo : θ ∈ Ioo (0 : ℝ) Real.pi := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθne⟩
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθoo.1 hθoo.2
    have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
    set u := Real.cos θ / Real.sin θ
    have hu_le : |u| ≤ 1 / Real.sin θ := by
      dsimp only [u]; rw [abs_div, abs_of_pos hsin]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one θ) hsin.le
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hcongr : ∫ y in Ioc (-M) M, ‖Fdet (θ, y)‖ =
        ∫ y in Ioc (-M) M, |(d : ℝ) * Real.log (Real.sin θ) +
          ∑ k : Fin d, Real.log (|sortedEig (hBuA u) k - x * u - y|)| := by
      refine integral_congr_ae (ae_restrict_of_ae ((hFdet_fac θ hθoo).mono fun y hy => ?_))
      dsimp only; rw [hy, Real.norm_eq_abs]
    rw [hcongr]
    have hlog_k_int : ∀ k : Fin d, Integrable (fun y : ℝ => Real.log |sortedEig (hBuA u) k - x * u - y|)
        (volume.restrict (Ioc (-M) M)) := fun k =>
      (intervalIntegrable_log_abs_sub (-M) M (sortedEig (hBuA u) k - x * u)).1.congr
        (Filter.Eventually.of_forall fun y => by dsimp only; rw [abs_sub_comm])
    have hconst_y : ∀ c : ℝ, Integrable (fun _ : ℝ => c) (volume.restrict (Ioc (-M) M)) := fun c =>
      integrableOn_const measure_Ioc_lt_top.ne
    have hint_rhs : Integrable (fun y : ℝ => (d : ℝ) * |Real.log (Real.sin θ)| +
        ∑ k : Fin d, |Real.log (|sortedEig (hBuA u) k - x * u - y|)|) (volume.restrict (Ioc (-M) M)) :=
      (hconst_y _).add (integrable_finset_sum _ fun k _ => (hlog_k_int k).abs)
    have hmono := integral_mono_ae
      (((hconst_y _).add (integrable_finset_sum Finset.univ fun k _ => hlog_k_int k)).abs)
      hint_rhs (ae_restrict_of_ae (Filter.Eventually.of_forall fun y => by
        calc |(d : ℝ) * Real.log (Real.sin θ) + ∑ k : Fin d, Real.log (|sortedEig (hBuA u) k - x * u - y|)|
            ≤ |(d : ℝ) * Real.log (Real.sin θ)| + |∑ k : Fin d, Real.log (|sortedEig (hBuA u) k - x * u - y|)| :=
              abs_add_le _ _
          _ ≤ (d : ℝ) * |Real.log (Real.sin θ)| + ∑ k : Fin d, |Real.log (|sortedEig (hBuA u) k - x * u - y|)| := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
              exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)))
    have hint_term : ∀ k : Fin d,
        ∫ y in Ioc (-M) M, |Real.log (|sortedEig (hBuA u) k - x * u - y|)| ≤
          2 * M * Real.log C0 + 2 * M * |Real.log (Real.sin θ)| + 8 * √(2 * M) := by
      intro k
      set ck := sortedEig (hBuA u) k - x * u
      have hck_bd : |ck| + M ≤ C0 / Real.sin θ := by
        have heig_le : |sortedEig (hBuA u) k| ≤ frobNorm (B + (u : ℂ) • A) :=
          abs_sortedEig_le_frobNorm (hBuA u) k
        have hfrob_le : frobNorm (B + (u : ℂ) • A) ≤ frobNorm B + |u| * frobNorm A := by
          have htri := frobNorm_add_le B ((u : ℂ) • A)
          have hsm : frobNorm ((u : ℂ) • A) = |u| * frobNorm A := by
            unfold frobNorm
            have hsum : ∑ i : Fin d, ∑ j : Fin d, ‖((u : ℂ) • A) i j‖ ^ 2 =
                |u| ^ 2 * ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              simp [Matrix.smul_apply, norm_mul, mul_pow]
            rw [hsum, Real.sqrt_mul (sq_nonneg |u|), Real.sqrt_sq (abs_nonneg u)]
          linarith
        have hck1 : |ck| + M ≤ frobNorm B + |u| * (frobNorm A + |x|) + M := by
          have : |ck| ≤ |sortedEig (hBuA u) k| + |x * u| := abs_sub _ _
          rw [abs_mul] at this
          linarith
        have h1s : 1 ≤ 1 / Real.sin θ := (one_le_div hsin).mpr hsin_le
        have hstep : frobNorm B + |u| * (frobNorm A + |x|) + M ≤
            (frobNorm B + frobNorm A + |x| + M) * (1 / Real.sin θ) := by
          have hA_nn : 0 ≤ frobNorm A + |x| := add_nonneg (frobNorm_nonneg A) (abs_nonneg x)
          have hB_nn : 0 ≤ frobNorm B + M := add_nonneg (frobNorm_nonneg B) hM.le
          nlinarith
        calc |ck| + M ≤ (frobNorm B + frobNorm A + |x| + M) * (1 / Real.sin θ) := le_trans hck1 hstep
          _ ≤ C0 * (1 / Real.sin θ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              dsimp only [C0]; linarith
          _ = C0 / Real.sin θ := by ring
      have hinv_sqrt_int : Integrable (fun y : ℝ => 2 * |y - ck| ^ (-(1 / 2 : ℝ)))
          (volume.restrict (Ioc (-M) M)) := by
        have h0 : IntervalIntegrable (fun y : ℝ => |y - ck| ^ (-(1 / 2 : ℝ))) volume (-M) M := by
          have hpos : ∀ R : ℝ, 0 ≤ R → IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume (-R) R := by
            intro R hR
            have hp : IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume 0 R := by
              refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
              rw [Set.uIoc_of_le hR] at ht; rw [abs_of_pos ht.1]
            have hn : IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume (-R) 0 := by
              simpa only [zero_sub, abs_neg, neg_zero] using (hp.comp_sub_left 0).symm
            exact hn.trans hp
          set R := max |-M - ck| |M - ck| + 1
          have hRnn : 0 ≤ R := by positivity
          have h1 : IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume (-M - ck) (M - ck) :=
            (hpos R hRnn).mono_set (uIcc_subset_uIcc
              (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by have := neg_abs_le (-M - ck); have := le_max_left |-M - ck| |M - ck|; linarith,
                by have := le_abs_self (-M - ck); have := le_max_left |-M - ck| |M - ck|; linarith⟩)
              (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by have := neg_abs_le (M - ck); have := le_max_right |-M - ck| |M - ck|; linarith,
                by have := le_abs_self (M - ck); have := le_max_right |-M - ck| |M - ck|; linarith⟩))
          simpa [sub_add_cancel] using h1.comp_sub_right ck
        exact (h0.const_mul 2).1
      have hdom_y : Integrable (fun y : ℝ => Real.log (C0 / Real.sin θ) + 2 * |y - ck| ^ (-(1 / 2 : ℝ)))
          (volume.restrict (Ioc (-M) M)) :=
        (hconst_y _).add hinv_sqrt_int
      have hle_y : ∫ y in Ioc (-M) M, |Real.log (|ck - y|)| ≤
          ∫ y in Ioc (-M) M, (Real.log (C0 / Real.sin θ) + 2 * |y - ck| ^ (-(1 / 2 : ℝ))) := by
        refine integral_mono_ae (hlog_k_int k).abs hdom_y ?_
        have hne_ck : ∀ᵐ y : ℝ ∂volume, y ≠ ck := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_ck] with y hy hyne
        have hpos_d : 0 < |ck - y| := abs_pos.mpr (sub_ne_zero.mpr hyne.symm)
        have hle_B : |ck - y| ≤ C0 / Real.sin θ := by
          have hy_abs : |y| ≤ M := abs_le.mpr ⟨hy.1.le, hy.2⟩
          calc |ck - y| ≤ |ck| + |y| := abs_sub ck y
            _ ≤ |ck| + M := by linarith
            _ ≤ C0 / Real.sin θ := hck_bd
        have hlog_up : Real.log |ck - y| ≤ Real.log (C0 / Real.sin θ) := Real.log_le_log hpos_d hle_B
        have hlog_lo : -(2 * |y - ck| ^ (-(1 / 2 : ℝ))) ≤ Real.log |ck - y| := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos_d (-(1 / 2 : ℝ)))
          rw [Real.log_rpow hpos_d] at h1
          rw [abs_sub_comm y ck]
          linarith
        have hlogB_nn : 0 ≤ Real.log (C0 / Real.sin θ) :=
          Real.log_nonneg ((one_le_div hsin).mpr (le_trans hsin_le hC0_ge))
        have hr_nn : 0 ≤ 2 * |y - ck| ^ (-(1 / 2 : ℝ)) := by positivity
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      have hsplit_dom : ∫ y in Ioc (-M) M, (Real.log (C0 / Real.sin θ) + 2 * |y - ck| ^ (-(1 / 2 : ℝ))) =
          2 * M * Real.log (C0 / Real.sin θ) + 2 * ∫ y in Ioc (-M) M, |y - ck| ^ (-(1 / 2 : ℝ)) := by
        rw [integral_add (hconst_y _) hinv_sqrt_int,
          setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith), integral_const_mul]
        ring
      have hlog_div : Real.log (C0 / Real.sin θ) = Real.log C0 + |Real.log (Real.sin θ)| := by
        rw [Real.log_div (by linarith) hsin.ne', abs_of_nonpos (Real.log_nonpos hsin.le hsin_le)]
        ring
      have hsqrt_bd := integral_inv_sqrt_abs_sub_le hM ck
      rw [hsplit_dom, hlog_div] at hle_y
      linarith
    calc ∫ y in Ioc (-M) M, |(d : ℝ) * Real.log (Real.sin θ) +
            ∑ k : Fin d, Real.log (|sortedEig (hBuA u) k - x * u - y|)|
        ≤ ∫ y in Ioc (-M) M, ((d : ℝ) * |Real.log (Real.sin θ)| +
            ∑ k : Fin d, |Real.log (|sortedEig (hBuA u) k - x * u - y|)|) := hmono
      _ = (d : ℝ) * (2 * M * |Real.log (Real.sin θ)|) +
            ∑ k : Fin d, ∫ y in Ioc (-M) M, |Real.log (|sortedEig (hBuA u) k - x * u - y|)| := by
          rw [integral_add (hconst_y _) (integrable_finset_sum _ fun k _ => (hlog_k_int k).abs),
            setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
            integral_finset_sum _ fun k _ => (hlog_k_int k).abs]
          ring
      _ ≤ (d : ℝ) * (2 * M * |Real.log (Real.sin θ)|) +
            ∑ _k : Fin d, (2 * M * Real.log C0 + 2 * M * |Real.log (Real.sin θ)| + 8 * √(2 * M)) :=
          add_le_add le_rfl (Finset.sum_le_sum fun k _ => hint_term k)
      _ = (d : ℝ) * (2 * M * |Real.log (Real.sin θ)| + 2 * M * Real.log C0 +
            2 * M * |Real.log (Real.sin θ)| + 8 * √(2 * M)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Now expand ∫_{-M}^M Psi(A, B, x, y) dy and apply Fubini!
  have hPsi_rew : ∀ y : ℝ, Psi A B x y =
      ((d : ℝ) * Real.log 2 - ((d : ℝ) * ((1 / 2 : ℝ) * Real.log (x ^ 2 + y ^ 2)))) +
        (1 / Real.pi) * ∫ θ in Ioc (0 : ℝ) Real.pi, Fdet (θ, y) := by
    intro y
    unfold Psi
    rw [if_neg (hxy y), hpi_half y, intervalIntegral.integral_of_le Real.pi_pos.le]
    dsimp only [Fdet]; ring
  have hcont_part1 : IntervalIntegrable (fun y : ℝ =>
      (d : ℝ) * Real.log 2 - (d : ℝ) * ((1 / 2 : ℝ) * Real.log (x ^ 2 + y ^ 2))) volume (-M) M := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.sub (continuous_const.mul (continuous_const.mul
      ((continuous_const.add (continuous_pow 2)).log fun y =>
        (by nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y] : x ^ 2 + y ^ 2 ≠ 0))))
  have hpart2_int : IntervalIntegrable (fun y : ℝ =>
      (1 / Real.pi) * ∫ θ in Ioc (0 : ℝ) Real.pi, Fdet (θ, y)) volume (-M) M := by
    have h := hFdet_joint.integral_prod_right
    have h2 := h.const_mul (1 / Real.pi)
    exact intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith) |>.mpr h2
  simp_rw [hPsi_rew]
  rw [intervalIntegral.integral_add hcont_part1 hpart2_int]
  -- Compute Part 1 directly
  have hpart1_val : ∫ y in (-M)..M,
      ((d : ℝ) * Real.log 2 - (d : ℝ) * ((1 / 2 : ℝ) * Real.log (x ^ 2 + y ^ 2))) =
      2 * M * (d : ℝ) * Real.log 2 - (d : ℝ) * (2 * M * Real.log M - 2 * M +
        M * Real.log (1 + (x / M) ^ 2) + 2 * |x| * Real.arctan (M / |x|)) := by
    have hlog_int : IntervalIntegrable (fun y : ℝ => (1 / 2 : ℝ) * Real.log (x ^ 2 + y ^ 2)) volume (-M) M :=
      (continuous_const.mul ((continuous_const.add (continuous_pow 2)).log fun y =>
        (by nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y] : x ^ 2 + y ^ 2 ≠ 0))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hlog_int.const_mul (d : ℝ)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_half_log_sq_add hx hM, smul_eq_mul]
    ring
  -- Compute Part 2 via Fubini swap!
  have hpart2_val : ∫ y in (-M)..M, ((1 / Real.pi) * ∫ θ in Ioc (0 : ℝ) Real.pi, Fdet (θ, y)) =
      -2 * M * (d : ℝ) * Real.log 2 + (d : ℝ) * (2 * M * Real.log M - 2 * M) +
        (M / Real.pi) * ∫ θ in Ioo (0 : ℝ) Real.pi,
          ∑ k : Fin d, gLog ((sortedEig (hBuA (Real.cos θ / Real.sin θ)) k -
            x * (Real.cos θ / Real.sin θ)) / M) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_integral_swap hFdet_joint]
    have hinner_θ : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc 0 Real.pi),
        ∫ y in Ioc (-M) M, Fdet (θ, y) =
          2 * M * (d : ℝ) * Real.log (Real.sin θ) + (d : ℝ) * (2 * M * Real.log M - 2 * M) +
            M * ∑ k : Fin d, gLog ((sortedEig (hBuA (Real.cos θ / Real.sin θ)) k -
              x * (Real.cos θ / Real.sin θ)) / M) := by
      have hne_pi : ∀ᵐ θ : ℝ ∂volume, θ ≠ Real.pi := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_pi] with θ hθ hθne
      have hθoo : θ ∈ Ioo (0 : ℝ) Real.pi := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθne⟩
      set u := Real.cos θ / Real.sin θ
      have hlog_k_int : ∀ k : Fin d, Integrable (fun y : ℝ => Real.log |sortedEig (hBuA u) k - x * u - y|)
          (volume.restrict (Ioc (-M) M)) := fun k =>
        (intervalIntegrable_log_abs_sub (-M) M (sortedEig (hBuA u) k - x * u)).1.congr
          (Filter.Eventually.of_forall fun y => by dsimp only; rw [abs_sub_comm])
      have hconst_d : Integrable (fun _ : ℝ => (d : ℝ) * Real.log (Real.sin θ))
          (volume.restrict (Ioc (-M) M)) := integrableOn_const measure_Ioc_lt_top.ne
      rw [integral_congr_ae (ae_restrict_of_ae (hFdet_fac θ hθoo)),
        integral_add hconst_d (integrable_finset_sum _ fun k _ => hlog_k_int k),
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
        integral_finset_sum _ fun k _ => hlog_k_int k]
      have hsum_k : ∑ k : Fin d, ∫ y in Ioc (-M) M, Real.log |sortedEig (hBuA u) k - x * u - y| =
          (d : ℝ) * (2 * M * Real.log M - 2 * M) +
            M * ∑ k : Fin d, gLog ((sortedEig (hBuA u) k - x * u) / M) := by
        have heach : ∀ k : Fin d,
            ∫ y in Ioc (-M) M, Real.log |sortedEig (hBuA u) k - x * u - y| =
              (2 * M * Real.log M - 2 * M) + M * gLog ((sortedEig (hBuA u) k - x * u) / M) := by
          intro k
          rw [← intervalIntegral.integral_of_le (by linarith)]
          exact integral_log_abs_sub hM (sortedEig (hBuA u) k - x * u)
        simp_rw [heach, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      rw [hsum_k]; ring
    rw [integral_congr_ae hinner_θ]
    have hint_ls : Integrable (fun θ : ℝ => 2 * M * (d : ℝ) * Real.log (Real.sin θ))
        (volume.restrict (Ioc 0 Real.pi)) :=
      (integral_log_sin_zero_pi.1.1).const_mul (2 * M * (d : ℝ))
    have hint_c : Integrable (fun _ : ℝ => (d : ℝ) * (2 * M * Real.log M - 2 * M))
        (volume.restrict (Ioc 0 Real.pi)) := integrableOn_const measure_Ioc_lt_top.ne
    have hint_ls_c : Integrable (fun θ : ℝ => 2 * M * (d : ℝ) * Real.log (Real.sin θ) +
        (d : ℝ) * (2 * M * Real.log M - 2 * M)) (volume.restrict (Ioc 0 Real.pi)) :=
      hint_ls.add hint_c
    have hint_g : Integrable (fun θ : ℝ => M * ∑ k : Fin d,
        gLog ((sortedEig (hBuA (Real.cos θ / Real.sin θ)) k -
          x * (Real.cos θ / Real.sin θ)) / M)) (volume.restrict (Ioc 0 Real.pi)) := by
      have htot : Integrable (fun θ : ℝ => ∫ y in Ioc (-M) M, Fdet (θ, y))
          (volume.restrict (Ioc 0 Real.pi)) := hFdet_joint.integral_prod_left
      have htot' := htot.congr hinner_θ
      have hsub := htot'.sub hint_ls_c
      refine hsub.congr (Filter.Eventually.of_forall fun θ => by dsimp only [Pi.sub_apply]; ring)
    rw [integral_add hint_ls_c hint_g, integral_add hint_ls hint_c,
      integral_const_mul, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_log_sin_zero_pi.2, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le Real.pi_pos.le, sub_zero, integral_const_mul,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    set S := ∫ θ in Ioo (0 : ℝ) Real.pi,
      ∑ k : Fin d, gLog ((sortedEig (hBuA (Real.cos θ / Real.sin θ)) k -
        x * (Real.cos θ / Real.sin θ)) / M)
    field_simp [Real.pi_pos.ne']
  -- Substitute θ = pi/2 - arctan(M * s) in ∫_{Ioo 0 pi}
  have hsub_s : (M / Real.pi) * ∫ θ in Ioo (0 : ℝ) Real.pi,
      (∑ k : Fin d, gLog ((sortedEig (hBuA (Real.cos θ / Real.sin θ)) k -
        x * (Real.cos θ / Real.sin θ)) / M)) =
      (1 / Real.pi) * ∫ s : ℝ,
        (∑ k : Fin d, gLog ((sortedEig (hBuA (M * s)) k - x * (M * s)) / M)) *
          (M ^ 2 / (1 + (M * s) ^ 2)) := by
    let φ : ℝ → ℝ := fun s => Real.pi / 2 - Real.arctan (M * s)
    have hφ_img : φ '' Set.univ = Ioo (0 : ℝ) Real.pi := by
      ext θ; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioo, φ]
      constructor
      · rintro ⟨s, rfl⟩
        have h1 := Real.neg_pi_div_two_lt_arctan (M * s)
        have h2 := Real.arctan_lt_pi_div_two (M * s)
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Real.tan (Real.pi / 2 - θ) / M, ?_⟩
        rw [mul_div_cancel₀ _ hM.ne', Real.arctan_tan (by linarith) (by linarith)]
        ring
    have hφ_inj : Set.InjOn φ Set.univ := fun a _ b _ h => by
      dsimp only [φ] at h
      have h1 : Real.arctan (M * a) = Real.arctan (M * b) := by linarith
      exact mul_left_cancel₀ hM.ne' (Real.arctan_strictMono.injective h1)
    have hφ_deriv : ∀ s ∈ (Set.univ : Set ℝ),
        HasDerivWithinAt φ (-(M / (1 + (M * s) ^ 2))) Set.univ s := fun s _ => by
      have hm : HasDerivAt (fun t : ℝ => M * t) M s := by
        simpa using (hasDerivAt_id s).const_mul M
      have hd := ((Real.hasDerivAt_arctan (M * s)).comp s hm).const_sub (Real.pi / 2)
      exact (hd.congr_deriv (by ring)).hasDerivWithinAt
    rw [← hφ_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      hφ_deriv hφ_inj, MeasureTheory.setIntegral_univ, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    have hcot : Real.cos (φ s) / Real.sin (φ s) = M * s := by
      dsimp only [φ]
      rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, ← Real.tan_eq_sin_div_cos,
        Real.tan_arctan]
    have hse_eq : ∀ k : Fin d, sortedEig (hBuA (Real.cos (φ s) / Real.sin (φ s))) k =
        sortedEig (hBuA (M * s)) k := fun k => by rw [hcot]
    simp_rw [hse_eq, hcot]
    rw [smul_eq_mul, abs_neg, abs_of_pos (div_pos hM (by positivity))]
    ring
  rw [hpart1_val, hpart2_val, hsub_s]
  ring

/-- Exact 1D projection of Psi along y for any x != 0:
int_R Psi(A, B, x, y) dy = pi * sum_k |eig(A)_k - x| - pi * d * |x|. -/
theorem Psi_integral_y {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {x : ℝ} (hx : x ≠ 0) :
    ∫ y : ℝ, Psi A B x y =
      Real.pi * (∑ k : Fin d, |sortedEig hA k - x|) - Real.pi * (d : ℝ) * |x| := by
  set R0 : ℝ := frobNorm A + frobNorm B
  have hR0_nn : 0 ≤ R0 := add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  have htrunc : ∀ M : ℝ, R0 < M →
      ∫ y : ℝ, Psi A B x y = ∫ y in (-M)..M, Psi A B x y := by
    intro M hM
    have hMpos : 0 < M := lt_of_le_of_lt hR0_nn hM
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    congr 1; ext y
    by_cases hy : y ∈ Ioc (-M) M
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      apply Psi_eq_zero_of_large hA hB hdet
      have hge : M ≤ |y| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
        rw [le_abs]
        rcases hy with h1 | h2
        · right; linarith
        · left; linarith
      calc R0 < M := hM
        _ ≤ |y| := hge
        _ = √(y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
        _ ≤ √(x ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
  let hBuA : ∀ u : ℝ, (B + (u : ℂ) • A).IsHermitian := hermitian_add_smul hA hB
  -- Pass to the limit along M_n = R0 + n + 1 as n → ∞
  let M : ℕ → ℝ := fun n => R0 + (n : ℝ) + 1
  have hM_gt : ∀ n : ℕ, R0 < M n := fun n => by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hM_ge1 : ∀ n : ℕ, 1 ≤ M n := fun n => by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) n, hR0_nn]
  have hM_pos : ∀ n : ℕ, 0 < M n := fun n => lt_of_lt_of_le zero_lt_one (hM_ge1 n)
  have hM_top : Tendsto M atTop atTop := by
    dsimp only [M]
    exact (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  -- Limit of the second term: d * (0 + pi * |x|) = pi * d * |x|
  have hlim_sub : Tendsto (fun n : ℕ =>
      (d : ℝ) * (M n * Real.log (1 + (x / M n) ^ 2) + 2 * |x| * Real.arctan (M n / |x|)))
      atTop (𝓝 (Real.pi * (d : ℝ) * |x|)) := by
    have hlog_lim : Tendsto (fun n : ℕ => M n * Real.log (1 + (x / M n) ^ 2)) atTop (𝓝 0) := by
      have hbd : Tendsto (fun n : ℕ => x ^ 2 / M n) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hM_top).const_mul (x ^ 2)
      refine squeeze_zero (fun n => mul_nonneg (hM_pos n).le
        (Real.log_nonneg (by linarith [sq_nonneg (x / M n)]))) (fun n => ?_) hbd
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (x / M n) ^ 2)
      have hmul := mul_le_mul_of_nonneg_left h1 (hM_pos n).le
      have hrhs : M n * (1 + (x / M n) ^ 2 - 1) = x ^ 2 / M n := by
        field_simp [(hM_pos n).ne']; ring
      linarith
    have harc_lim : Tendsto (fun n : ℕ => Real.arctan (M n / |x|)) atTop (𝓝 (Real.pi / 2)) := by
      have htop : Tendsto (fun n : ℕ => M n / |x|) atTop atTop :=
        hM_top.atTop_div_const (abs_pos.mpr hx)
      exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htop
    have h := (hlog_lim.add (harc_lim.const_mul (2 * |x|))).const_mul (d : ℝ)
    convert h using 2; ring
  -- Dominated convergence for the s-integral as n → ∞
  set L0 : ℝ := frobNorm B
  set L1 : ℝ := frobNorm A + |x|
  have hL0 : 0 ≤ L0 := frobNorm_nonneg B
  have hL1 : 0 ≤ L1 := add_nonneg (frobNorm_nonneg A) (abs_nonneg x)
  let domS : ℝ → ℝ := fun s =>
    (d : ℝ) * (if |s| ≤ 1 then 48 * (L0 ^ 2 + L1 ^ 2)
      else (6 * √(L0 + L1) + 6) * |s| ^ (-(3 / 2 : ℝ)))
  have hdomS_int : Integrable domS volume := by
    have h1 : IntegrableOn (fun _ : ℝ => 48 * (L0 ^ 2 + L1 ^ 2)) (Icc (-1 : ℝ) 1) volume :=
      integrableOn_const measure_Icc_lt_top.ne
    have h2 : IntegrableOn (fun s : ℝ => (6 * √(L0 + L1) + 6) * s ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul _
    have h2' : IntegrableOn (fun s : ℝ => (6 * √(L0 + L1) + 6) * |s| ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) volume :=
      h2.congr_fun (fun s hs => by rw [abs_of_pos (lt_trans zero_lt_one hs)]) measurableSet_Ioi
    have h3 : IntegrableOn (fun s : ℝ => (6 * √(L0 + L1) + 6) * |s| ^ (-(3 / 2 : ℝ))) (Iio (-1 : ℝ)) volume := by
      have h := h2.comp_neg
      have heq : -(Ioi (1 : ℝ)) = Iio (-1 : ℝ) := by ext t; simp [lt_neg]
      rw [heq] at h
      refine h.congr_fun (fun s hs => ?_) measurableSet_Iio
      rw [Set.mem_Iio] at hs; simp [abs_of_neg (by linarith : s < 0)]
    have hsum := ((h1.integrable_indicator measurableSet_Icc).add
      (h2'.integrable_indicator measurableSet_Ioi)).add (h3.integrable_indicator measurableSet_Iio)
    refine (hsum.const_mul (d : ℝ)).congr (Filter.Eventually.of_forall fun s => ?_)
    dsimp only [domS, Pi.add_apply]; congr 1
    by_cases hs : |s| ≤ 1
    · have hm : s ∈ Icc (-1 : ℝ) 1 := abs_le.mp hs
      have hni1 : s ∉ Ioi (1 : ℝ) := by simp [Set.mem_Ioi]; linarith [hm.2]
      have hni2 : s ∉ Iio (-1 : ℝ) := by simp [Set.mem_Iio]; linarith [hm.1]
      rw [Set.indicator_of_mem hm, Set.indicator_of_notMem hni1, Set.indicator_of_notMem hni2, if_pos hs]
      ring
    · have hgt : 1 < |s| := not_le.mp hs
      have hnm : s ∉ Icc (-1 : ℝ) 1 := fun h => hs (abs_le.mpr h)
      rw [Set.indicator_of_notMem hnm, if_neg hs]
      rcases lt_or_gt_of_ne (abs_pos.mp (lt_trans zero_lt_one hgt)) with hneg | hpos
      · have hi2 : s ∈ Iio (-1 : ℝ) := by rw [abs_of_neg hneg] at hgt; rw [Set.mem_Iio]; linarith
        have hni1 : s ∉ Ioi (1 : ℝ) := by simp [Set.mem_Ioi]; linarith
        rw [Set.indicator_of_notMem hni1, Set.indicator_of_mem hi2]; ring
      · have hi1 : s ∈ Ioi (1 : ℝ) := by rw [abs_of_pos hpos] at hgt; exact hgt
        have hni2 : s ∉ Iio (-1 : ℝ) := by simp [Set.mem_Iio]; linarith
        rw [Set.indicator_of_mem hi1, Set.indicator_of_notMem hni2]; ring
  have hAneg : (-A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hA.eq]
  have hlim_int : Tendsto (fun n : ℕ =>
      ∫ s : ℝ, (∑ k : Fin d, gLog ((sortedEig (hBuA (M n * s)) k - x * (M n * s)) / M n)) *
        ((M n) ^ 2 / (1 + (M n * s) ^ 2)))
      atTop (𝓝 (∫ s : ℝ, ∑ k : Fin d, gLog (s * (sortedEig hA k - x)) / s ^ 2)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence domS ?_ hdomS_int ?_ ?_
    · intro n
      have hMn := hM_pos n
      have hfA := frobNorm_nonneg A
      have hcont_k : ∀ k : Fin d, Continuous (fun s : ℝ => sortedEig (hBuA (M n * s)) k) := by
        intro k
        rw [Metric.continuous_iff]
        intro s ε hε
        refine ⟨ε / (M n * frobNorm A + 1), by positivity, fun t ht => ?_⟩
        rw [Real.dist_eq] at ht ⊢
        have hdiff : B + ((M n * t : ℝ) : ℂ) • A =
            (B + ((M n * s : ℝ) : ℂ) • A) + (((M n * (t - s) : ℝ) : ℂ) • A) := by
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
        have hQ_herm : (((M n * (t - s) : ℝ) : ℂ) • A).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]
          simp only [RCLike.star_def, Complex.conj_ofReal]
        have hweyl := weyl_sortedEig (hBuA (M n * s)) hQ_herm k
        have heq_s : sortedEig (hBuA (M n * t)) k = sortedEig ((hBuA (M n * s)).add hQ_herm) k :=
          sortedEig_congr _ _ hdiff k
        rw [heq_s]
        have hfrob : frobNorm (((M n * (t - s) : ℝ) : ℂ) • A) = |M n * (t - s)| * frobNorm A := by
          unfold frobNorm
          have hsum : ∑ i : Fin d, ∑ j : Fin d, ‖(((M n * (t - s) : ℝ) : ℂ) • A) i j‖ ^ 2 =
              |M n * (t - s)| ^ 2 * ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
          rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
        have hle1 : |sortedEig ((hBuA (M n * s)).add hQ_herm) k - sortedEig (hBuA (M n * s)) k| ≤
            M n * frobNorm A * |t - s| := by
          rw [hfrob, abs_mul, abs_of_pos hMn] at hweyl
          nlinarith
        have hlt2 : M n * frobNorm A * |t - s| < ε := by
          have h1 : |t - s| * (M n * frobNorm A + 1) < ε := (lt_div_iff₀ (by positivity)).mp ht
          have hnn : 0 ≤ |t - s| := abs_nonneg _
          nlinarith
        exact lt_of_le_of_lt hle1 hlt2
      have hcont : Continuous (fun s : ℝ =>
          (∑ k : Fin d, gLog ((sortedEig (hBuA (M n * s)) k - x * (M n * s)) / M n)) *
            ((M n) ^ 2 / (1 + (M n * s) ^ 2))) := by
        refine (continuous_finset_sum _ fun k _ =>
          continuous_gLog.comp (((hcont_k k).sub (continuous_const.mul (continuous_const.mul continuous_id))).div_const _)).mul ?_
        exact continuous_const.div (continuous_const.add ((continuous_const.mul continuous_id).pow 2))
          (fun s => by positivity)
      exact hcont.aestronglyMeasurable
    · intro n
      have hMn := hM_pos n
      refine Filter.Eventually.of_forall fun s => ?_
      have hnn : 0 ≤ (∑ k : Fin d, gLog ((sortedEig (hBuA (M n * s)) k - x * (M n * s)) / M n)) *
          ((M n) ^ 2 / (1 + (M n * s) ^ 2)) :=
        mul_nonneg (Finset.sum_nonneg fun k _ => gLog_nonneg _) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hv_bd : ∀ k : Fin d,
          |(sortedEig (hBuA (M n * s)) k - x * (M n * s)) / M n| ≤ L0 / M n + L1 * |s| := by
        intro k
        have heig : |sortedEig (hBuA (M n * s)) k| ≤ frobNorm B + |M n * s| * frobNorm A := by
          have h0 := abs_sortedEig_le_frobNorm (hBuA (M n * s)) k
          have htri := frobNorm_add_le B (((M n * s : ℝ) : ℂ) • A)
          have hsm : frobNorm (((M n * s : ℝ) : ℂ) • A) = |M n * s| * frobNorm A := by
            unfold frobNorm
            have hsum : ∑ i : Fin d, ∑ j : Fin d, ‖(((M n * s : ℝ) : ℂ) • A) i j‖ ^ 2 =
                |M n * s| ^ 2 * ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              simp [Matrix.smul_apply, norm_mul, mul_pow]
            rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
          linarith
        rw [abs_div, abs_of_pos hMn, div_le_iff₀ hMn]
        have hsub : |sortedEig (hBuA (M n * s)) k - x * (M n * s)| ≤
            |sortedEig (hBuA (M n * s)) k| + |x| * |M n * s| := by
          rw [← abs_mul]; exact abs_sub _ _
        have hMs : |M n * s| = M n * |s| := by rw [abs_mul, abs_of_pos hMn]
        rw [hMs] at heig hsub
        have hrhs : (L0 / M n + L1 * |s|) * M n = frobNorm B + (frobNorm A + |x|) * (M n * |s|) := by
          dsimp only [L0, L1]; field_simp [hMn.ne']
        linarith
      dsimp only [domS]
      by_cases hs : |s| ≤ 1
      · rw [if_pos hs, Finset.sum_mul]
        calc ∑ k : Fin d, gLog ((sortedEig (hBuA (M n * s)) k - x * (M n * s)) / M n) *
                ((M n) ^ 2 / (1 + (M n * s) ^ 2))
            ≤ ∑ _k : Fin d, 48 * (L0 ^ 2 + L1 ^ 2) := by
              refine Finset.sum_le_sum fun k _ => ?_
              set v := (sortedEig (hBuA (M n * s)) k - x * (M n * s)) / M n
              have hv1 : gLog v ≤ 24 * v ^ 2 := gLog_le_sq v
              have hv2 : v ^ 2 ≤ 2 * ((L0 / M n) ^ 2 + (L1 * |s|) ^ 2) := by
                have h1 : |v| ^ 2 ≤ (L0 / M n + L1 * |s|) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg v) (hv_bd k) 2
                rw [sq_abs] at h1
                nlinarith [sq_nonneg (L0 / M n - L1 * |s|)]
              have hfac : 2 * ((L0 / M n) ^ 2 + (L1 * |s|) ^ 2) * ((M n) ^ 2 / (1 + (M n * s) ^ 2)) ≤
                  2 * (L0 ^ 2 + L1 ^ 2) := by
                have hden : 0 < 1 + (M n * s) ^ 2 := by positivity
                have hlhs : ((L0 / M n) ^ 2 + (L1 * |s|) ^ 2) * (M n) ^ 2 =
                    L0 ^ 2 + L1 ^ 2 * (M n * s) ^ 2 := by
                  rw [div_pow, mul_pow, sq_abs]
                  field_simp [hMn.ne']
                rw [mul_assoc, ← mul_div_assoc, hlhs]
                apply mul_le_mul_of_nonneg_left _ zero_le_two
                rw [div_le_iff₀ hden]
                nlinarith [sq_nonneg L0, sq_nonneg L1, sq_nonneg (M n * s)]
              have hpos_f : 0 ≤ (M n) ^ 2 / (1 + (M n * s) ^ 2) := by positivity
              nlinarith
          _ = (d : ℝ) * (48 * (L0 ^ 2 + L1 ^ 2)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · rw [if_neg hs, Finset.sum_mul]
        have hgt : 1 < |s| := not_le.mp hs
        have hspos : 0 < |s| := lt_trans zero_lt_one hgt
        calc ∑ k : Fin d, gLog ((sortedEig (hBuA (M n * s)) k - x * (M n * s)) / M n) *
                ((M n) ^ 2 / (1 + (M n * s) ^ 2))
            ≤ ∑ _k : Fin d, (6 * √(L0 + L1) + 6) * |s| ^ (-(3 / 2 : ℝ)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              set v := (sortedEig (hBuA (M n * s)) k - x * (M n * s)) / M n
              have hv1 : gLog v ≤ 6 * √|v| + 6 := gLog_le_sqrt v
              have hv2 : |v| ≤ (L0 + L1) * |s| := by
                have hM1 : L0 / M n ≤ L0 := div_le_self hL0 (hM_ge1 n)
                have hL0s : L0 ≤ L0 * |s| := le_mul_of_one_le_right hL0 hgt.le
                linarith [hv_bd k]
              have hrt : √|v| ≤ √(L0 + L1) * √|s| := by
                rw [← Real.sqrt_mul (by linarith)]
                exact Real.sqrt_le_sqrt hv2
              have h1rt : 1 ≤ √|s| := by rw [Real.le_sqrt zero_le_one hspos.le]; linarith
              have hnum : gLog v ≤ (6 * √(L0 + L1) + 6) * √|s| := by nlinarith
              have hfac : (M n) ^ 2 / (1 + (M n * s) ^ 2) ≤ 1 / s ^ 2 := by
                rw [div_le_div_iff₀ (by positivity) (sq_pos_of_ne_zero (abs_pos.mp hspos))]
                nlinarith
              calc gLog v * ((M n) ^ 2 / (1 + (M n * s) ^ 2))
                  ≤ ((6 * √(L0 + L1) + 6) * √|s|) * (1 / s ^ 2) :=
                    mul_le_mul hnum hfac (by positivity) (by positivity)
                _ = (6 * √(L0 + L1) + 6) * |s| ^ (-(3 / 2 : ℝ)) := by
                    rw [← sq_abs s, Real.sqrt_eq_rpow |s|, mul_assoc, mul_one_div,
                      ← Real.rpow_natCast |s| 2, ← Real.rpow_sub hspos]
                    norm_num
          _ = (d : ℝ) * ((6 * √(L0 + L1) + 6) * |s| ^ (-(3 / 2 : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · -- Pointwise limit for a.e. s (all s ≠ 0)
      have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with s hs
      have hfac_lim : Tendsto (fun n : ℕ => (M n) ^ 2 / (1 + (M n * s) ^ 2))
          atTop (𝓝 (1 / s ^ 2)) := by
        have hrew : ∀ n : ℕ, (M n) ^ 2 / (1 + (M n * s) ^ 2) = 1 / ((M n)⁻¹ ^ 2 + s ^ 2) := by
          intro n; field_simp [(hM_pos n).ne']
        simp_rw [hrew]
        have hinv : Tendsto (fun n : ℕ => (M n)⁻¹ ^ 2 + s ^ 2) atTop (𝓝 (0 ^ 2 + s ^ 2)) :=
          ((tendsto_inv_atTop_zero.comp hM_top).pow 2).add tendsto_const_nhds
        simpa [one_div] using hinv.inv₀ (by positivity : (0 : ℝ) ^ 2 + s ^ 2 ≠ 0)
      have hsum_lim : Tendsto (fun n : ℕ =>
          ∑ k : Fin d, gLog ((sortedEig (hBuA (M n * s)) k - x * (M n * s)) / M n))
          atTop (𝓝 (∑ k : Fin d, gLog (s * (sortedEig hA k - x)))) := by
        rcases lt_or_gt_of_ne hs with hneg | hpos
        · -- s < 0: compare against (-A) via sum_sortedEig_neg and evenness of gLog
          have hneg_sum : ∑ k : Fin d, gLog (s * (sortedEig hA k - x)) =
              ∑ k : Fin d, gLog ((-s) * (sortedEig hAneg k + x)) := by
            rw [sum_sortedEig_neg hA hAneg (fun t => gLog ((-s) * (t + x)))]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [show (-s) * (-sortedEig hA k + x) = s * (sortedEig hA k - x) by ring]
          rw [hneg_sum]
          refine tendsto_finset_sum Finset.univ fun k _ => ?_
          refine continuous_gLog.continuousAt.tendsto.comp ?_
          have hdist : ∀ n : ℕ,
              |(sortedEig (hBuA (M n * s)) k - x * (M n * s)) / M n -
                (-s) * (sortedEig hAneg k + x)| ≤ frobNorm B / M n := by
            intro n
            set c := M n * (-s)
            have hc : 0 < c := mul_pos (hM_pos n) (by linarith)
            have hP_herm : ((c : ℂ) • (-A)).IsHermitian := by
              rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hAneg.eq]
              simp only [RCLike.star_def, Complex.conj_ofReal]
            have heq_mat : B + ((M n * s : ℝ) : ℂ) • A = (c : ℂ) • (-A) + B := by
              ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, c]
              push_cast; ring
            have hweyl := weyl_sortedEig hP_herm hB k
            have hse1 : sortedEig (hBuA (M n * s)) k = sortedEig (hP_herm.add hB) k :=
              sortedEig_congr _ _ heq_mat k
            have hse2 := sortedEig_smul_pos hAneg hc hP_herm k
            rw [hse1]
            have halg : (sortedEig (hP_herm.add hB) k - x * (M n * s)) / M n -
                (-s) * (sortedEig hAneg k + x) =
                (sortedEig (hP_herm.add hB) k - sortedEig hP_herm k) / M n := by
              rw [hse2]; dsimp only [c]; field_simp [(hM_pos n).ne']; ring
            rw [halg, abs_div, abs_of_pos (hM_pos n)]
            exact div_le_div_of_nonneg_right hweyl (hM_pos n).le
          rw [Metric.tendsto_atTop]
          intro ε hε
          have hbd_lim : Tendsto (fun n : ℕ => frobNorm B / M n) atTop (𝓝 0) := by
            simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hM_top).const_mul (frobNorm B)
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd_lim) ε hε
          refine ⟨N, fun n hn => ?_⟩
          rw [Real.dist_eq]
          have h1 := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (frobNorm_nonneg B) (hM_pos n).le)] at h1
          exact lt_of_le_of_lt (hdist n) h1
        · -- s > 0: compare against A directly
          refine tendsto_finset_sum Finset.univ fun k _ => ?_
          refine continuous_gLog.continuousAt.tendsto.comp ?_
          have hdist : ∀ n : ℕ,
              |(sortedEig (hBuA (M n * s)) k - x * (M n * s)) / M n -
                s * (sortedEig hA k - x)| ≤ frobNorm B / M n := by
            intro n
            set c := M n * s
            have hc : 0 < c := mul_pos (hM_pos n) hpos
            have hP_herm : ((c : ℂ) • A).IsHermitian := by
              rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]
              simp only [RCLike.star_def, Complex.conj_ofReal]
            have heq_mat : B + ((M n * s : ℝ) : ℂ) • A = (c : ℂ) • A + B := by
              rw [add_comm]
            have hweyl := weyl_sortedEig hP_herm hB k
            have hse1 : sortedEig (hBuA (M n * s)) k = sortedEig (hP_herm.add hB) k :=
              sortedEig_congr _ _ heq_mat k
            have hse2 := sortedEig_smul_pos hA hc hP_herm k
            rw [hse1]
            have halg : (sortedEig (hP_herm.add hB) k - x * (M n * s)) / M n -
                s * (sortedEig hA k - x) =
                (sortedEig (hP_herm.add hB) k - sortedEig hP_herm k) / M n := by
              rw [hse2]; dsimp only [c]; field_simp [(hM_pos n).ne']; ring
            rw [halg, abs_div, abs_of_pos (hM_pos n)]
            exact div_le_div_of_nonneg_right hweyl (hM_pos n).le
          rw [Metric.tendsto_atTop]
          intro ε hε
          have hbd_lim : Tendsto (fun n : ℕ => frobNorm B / M n) atTop (𝓝 0) := by
            simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hM_top).const_mul (frobNorm B)
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd_lim) ε hε
          refine ⟨N, fun n hn => ?_⟩
          rw [Real.dist_eq]
          have h1 := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (frobNorm_nonneg B) (hM_pos n).le)] at h1
          exact lt_of_le_of_lt (hdist n) h1
      have hprod := hsum_lim.mul hfac_lim
      convert hprod using 2
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
  -- Evaluate the limit integral using integral_gLog_div_sq!
  have hlim_val : (1 / Real.pi) * ∫ s : ℝ, ∑ k : Fin d, gLog (s * (sortedEig hA k - x)) / s ^ 2 =
      Real.pi * ∑ k : Fin d, |sortedEig hA k - x| := by
    have hint_k : ∀ k : Fin d, Integrable (fun s : ℝ => gLog (s * (sortedEig hA k - x)) / s ^ 2) volume := by
      intro k
      set a := sortedEig hA k - x
      by_cases ha : a = 0
      · simp [ha, gLog_zero]
      · have hapos : 0 < |a| := abs_pos.mpr ha
        have hcomp : Integrable (fun s : ℝ => gLog (|a| * s) / (|a| * s) ^ 2) volume :=
          (integral_gLog_div_sq_one.1).comp_mul_left' hapos.ne'
        refine (hcomp.const_mul (|a| ^ 2)).congr (Filter.Eventually.of_forall fun s => ?_)
        dsimp only
        have hg : gLog (s * a) = gLog (|a| * s) := by
          rw [mul_comm s a]
          rcases lt_or_gt_of_ne ha with hneg | hpos
          · rw [abs_of_neg hneg, neg_mul, gLog_neg]
          · rw [abs_of_pos hpos]
        rw [hg, mul_pow, mul_div_assoc', mul_div_mul_left _ _ (sq_pos_of_pos hapos).ne']
    rw [integral_finset_sum Finset.univ fun k _ => hint_k k]
    have heach : ∀ k : Fin d, ∫ s : ℝ, gLog (s * (sortedEig hA k - x)) / s ^ 2 =
        Real.pi ^ 2 * |sortedEig hA k - x| := by
      intro k
      have heq : (fun s : ℝ => gLog (s * (sortedEig hA k - x)) / s ^ 2) =
          fun s => gLog ((sortedEig hA k - x) * s) / s ^ 2 := by ext s; rw [mul_comm]
      rw [heq]
      exact integral_gLog_div_sq (sortedEig hA k - x)
    simp_rw [heach, ← Finset.mul_sum]
    field_simp [Real.pi_pos.ne']
  -- Combine LHS = const and RHS → limit!
  have hRHS_lim : Tendsto (fun n : ℕ => ∫ y in (-M n)..(M n), Psi A B x y)
      atTop (𝓝 (Real.pi * (∑ k : Fin d, |sortedEig hA k - x|) - Real.pi * (d : ℝ) * |x|)) := by
    have heq_n : (fun n : ℕ => ∫ y in (-M n)..(M n), Psi A B x y) = fun n =>
        (1 / Real.pi) * (∫ s : ℝ, (∑ k : Fin d, gLog ((sortedEig (hBuA (M n * s)) k - x * (M n * s)) / M n)) *
          ((M n) ^ 2 / (1 + (M n * s) ^ 2))) -
        (d : ℝ) * (M n * Real.log (1 + (x / M n) ^ 2) + 2 * |x| * Real.arctan (M n / |x|)) :=
      funext fun n => Psi_integral_Icc hA hB hdet hx (hM_pos n)
    rw [heq_n, ← hlim_val]
    exact (hlim_int.const_mul (1 / Real.pi)).sub hlim_sub
  have hLHS_lim : Tendsto (fun n : ℕ => ∫ y in (-M n)..(M n), Psi A B x y)
      atTop (𝓝 (∫ y : ℝ, Psi A B x y)) := by
    have heq_c : (fun n : ℕ => ∫ y in (-M n)..(M n), Psi A B x y) = fun _ => ∫ y : ℝ, Psi A B x y :=
      funext fun n => (htrunc (M n) (hM_gt n)).symm
    rw [heq_c]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

private lemma integral_abs_rpow_sub_abs {p R lam : ℝ} (hp : 2 < p) (hR : |lam| ≤ R) :
    ∫ x in (-R)..R, p * (p - 1) * |x| ^ (p - 2) * (|lam - x| - |x|) = 2 * |lam| ^ p := by
  have hRnn : 0 ≤ R := le_trans (abs_nonneg lam) hR
  -- First reduce to lam >= 0 by substituting x ↦ -x
  suffices hnonneg : ∀ μ : ℝ, 0 ≤ μ → μ ≤ R →
      ∫ x in (-R)..R, p * (p - 1) * |x| ^ (p - 2) * (|μ - x| - |x|) = 2 * μ ^ p by
    rcases le_total 0 lam with hpos | hneg
    · rw [abs_of_nonneg hpos] at hR ⊢
      exact hnonneg lam hpos hR
    · rw [abs_of_nonpos hneg] at hR ⊢
      have h1 := hnonneg (-lam) (by linarith) hR
      have hswap : ∫ x in (-R)..R, p * (p - 1) * |x| ^ (p - 2) * (|-lam - x| - |x|) =
          ∫ x in (-R)..R, p * (p - 1) * |x| ^ (p - 2) * (|lam - x| - |x|) := by
        have h := intervalIntegral.integral_comp_neg
          (fun x : ℝ => p * (p - 1) * |x| ^ (p - 2) * (|lam - x| - |x|)) (a := -R) (b := R)
        simp only [neg_neg, abs_neg] at h
        rw [← h]
        refine intervalIntegral.integral_congr fun x _ => ?_
        have hab : |lam - -x| = |-lam - x| := by
          rw [show lam - -x = -(-lam - x) by ring, abs_neg]
        rw [hab]
      linarith
  intro μ hμ0 hμR
  have hcont : Continuous (fun x : ℝ => p * (p - 1) * |x| ^ (p - 2) * (|μ - x| - |x|)) :=
    (continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by linarith))).mul
      ((continuous_abs.comp (continuous_const.sub continuous_id)).sub continuous_abs)
  have hsplit1 : ∫ x in (-R)..R, p * (p - 1) * |x| ^ (p - 2) * (|μ - x| - |x|) =
      (∫ x in (-R)..(0 : ℝ), p * (p - 1) * |x| ^ (p - 2) * (|μ - x| - |x|)) +
      ((∫ x in (0 : ℝ)..μ, p * (p - 1) * |x| ^ (p - 2) * (|μ - x| - |x|)) +
       ∫ x in μ..R, p * (p - 1) * |x| ^ (p - 2) * (|μ - x| - |x|)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  rw [hsplit1]
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith
  have h1 : ∫ x in (-R)..(0 : ℝ), p * (p - 1) * |x| ^ (p - 2) * (|μ - x| - |x|) = μ * p * R ^ (p - 1) := by
    have hcongr : ∫ x in (-R)..(0 : ℝ), p * (p - 1) * |x| ^ (p - 2) * (|μ - x| - |x|) =
        ∫ x in (-R)..(0 : ℝ), μ * (p * (p - 1) * (-x) ^ (p - 2)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      rw [abs_of_nonpos hx.2, abs_of_nonneg (by linarith [hx.2])]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_neg (fun t : ℝ => p * (p - 1) * t ^ (p - 2)) (a := -R) (b := 0)
    simp only [neg_neg, neg_zero] at hcomp
    rw [hcomp, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero]
    rw [show p - 2 + 1 = p - 1 by ring]
    field_simp [hp1]
  have h2 : ∫ x in (0 : ℝ)..μ, p * (p - 1) * |x| ^ (p - 2) * (|μ - x| - |x|) = (2 - p) * μ ^ p := by
    have hcongr : ∫ x in (0 : ℝ)..μ, p * (p - 1) * |x| ^ (p - 2) * (|μ - x| - |x|) =
        ∫ x in (0 : ℝ)..μ, (μ * p * (p - 1) * x ^ (p - 2) - 2 * p * (p - 1) * x ^ (p - 1)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hμ0] at hx
      rw [abs_of_nonneg hx.1, abs_of_nonneg (by linarith [hx.2])]
      have hxp : x ^ (p - 2) * x = x ^ (p - 1) := by
        by_cases hx0 : x = 0
        · subst hx0; simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
        · rw [← Real.rpow_add_one hx0, show p - 2 + 1 = p - 1 by ring]
      linear_combination -2 * p * (p - 1) * hxp
    have hi1 : IntervalIntegrable (fun x : ℝ => μ * p * (p - 1) * x ^ (p - 2)) volume 0 μ :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    have hi2 : IntervalIntegrable (fun x : ℝ => 2 * p * (p - 1) * x ^ (p - 1)) volume 0 μ :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
      sub_zero, sub_zero, show p - 2 + 1 = p - 1 by ring, show p - 1 + 1 = p by ring]
    have hμp : μ * μ ^ (p - 1) = μ ^ p := by
      by_cases hμz : μ = 0
      · subst hμz; simp [Real.zero_rpow hp0]
      · rw [mul_comm, ← Real.rpow_add_one hμz, sub_add_cancel]
    field_simp [hp0, hp1]
    rw [← hμp]; ring
  have h3 : ∫ x in μ..R, p * (p - 1) * |x| ^ (p - 2) * (|μ - x| - |x|) =
      -μ * p * R ^ (p - 1) + p * μ ^ p := by
    have hcongr : ∫ x in μ..R, p * (p - 1) * |x| ^ (p - 2) * (|μ - x| - |x|) =
        ∫ x in μ..R, (-μ * p * (p - 1)) * x ^ (p - 2) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hμR] at hx
      rw [abs_of_nonneg (le_trans hμ0 hx.1), abs_of_nonpos (by linarith [hx.1])]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      show p - 2 + 1 = p - 1 by ring]
    have hμp : μ * μ ^ (p - 1) = μ ^ p := by
      by_cases hμz : μ = 0
      · subst hμz; simp [Real.zero_rpow hp0]
      · rw [mul_comm, ← Real.rpow_add_one hμz, sub_add_cancel]
    field_simp [hp1]
    rw [← hμp]; ring
  rw [h1, h2, h3]; ring

/-- Joint integrability of Psi(A, B, x, y) * f(x, y) whenever f is bounded on the support ball of Psi. -/
theorem integrable_Psi_mul_of_bounded {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {f : ℝ × ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.prod volume))
    {M : ℝ} (hf_bd : ∀ z : ℝ × ℝ, √(z.1 ^ 2 + z.2 ^ 2) ≤ frobNorm A + frobNorm B → |f z| ≤ M) :
    Integrable (fun z : ℝ × ℝ => Psi A B z.1 z.2 * f z) (volume.prod volume) := by
  set R0 : ℝ := frobNorm A + frobNorm B
  have hR0_nn : 0 ≤ R0 := add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  obtain ⟨C0, hC0_nn, hPsi_bd⟩ := Psi_le_log_bound hA hB hdet
  have hPsi_meas : AEStronglyMeasurable (fun z : ℝ × ℝ => Psi A B z.1 z.2) (volume.prod volume) := by
    have hcont_det : Continuous (fun q : (ℝ × ℝ) × ℝ => (hermitianSlice A B q.2 -
        ((q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det) := by
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      simp only [hermitianSlice, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      fun_prop
    have hm_int : StronglyMeasurable (fun z : ℝ × ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(hermitianSlice A B θ -
          ((z.1 * Real.cos θ + z.2 * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖) := by
      have h1 : Measurable (fun q : (ℝ × ℝ) × ℝ =>
          Real.log ‖(hermitianSlice A B q.2 -
            ((q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖) :=
        Real.measurable_log.comp (continuous_norm.comp hcont_det).measurable
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact h1.stronglyMeasurable.integral_prod_right
    have hm_Psi : Measurable (fun z : ℝ × ℝ => Psi A B z.1 z.2) := by
      unfold Psi
      refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const |>.inter
        (measurableSet_eq_fun measurable_snd measurable_const)) measurable_const ?_
      exact (measurable_const.add (measurable_const.mul hm_int.measurable)).sub
        (measurable_const.mul (Real.measurable_log.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))))
    exact hm_Psi.aestronglyMeasurable
  set R1 : ℝ := R0 + 1
  have hR1 : 0 < R1 := by positivity
  set M0 : ℝ := max 0 M
  let gx : ℝ → ℝ := (Icc (-R1) R1).indicator (fun x => M0 * (C0 + (d : ℝ) * |Real.log (|x|)|))
  let gy : ℝ → ℝ := (Icc (-R1) R1).indicator (fun _ => (1 : ℝ))
  have hgx : Integrable gx volume := by
    have hlog := (intervalIntegrable_log_abs_sub (-R1) R1 0).abs
    have h1 : IntegrableOn (fun x : ℝ => M0 * (C0 + (d : ℝ) * |Real.log (|x|)|)) (Ioc (-R1) R1) volume := by
      have h2 := ((intervalIntegrable_const (c := C0)).add (hlog.const_mul (d : ℝ))).const_mul M0
      simpa using h2.1
    have h3 : IntegrableOn (fun x : ℝ => M0 * (C0 + (d : ℝ) * |Real.log (|x|)|)) (Icc (-R1) R1) volume :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mpr h1
    exact h3.integrable_indicator measurableSet_Icc
  have hgy : Integrable gy volume :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hdom : Integrable (fun z : ℝ × ℝ => gx z.1 * gy z.2) (volume.prod volume) := hgx.mul_prod hgy
  refine hdom.mono' (hPsi_meas.mul hf_meas) ?_
  have hne0 : ∀ᵐ z : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), z.1 ≠ 0 := by
    have h1 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    exact Measure.quasiMeasurePreserving_fst.ae h1
  filter_upwards [hne0] with z hz1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Psi_nonneg hA hB hdet z.1 z.2)]
  by_cases hball : √(z.1 ^ 2 + z.2 ^ 2) ≤ R0
  · have hx_mem : z.1 ∈ Icc (-R1) R1 := by
      have h1 : |z.1| ≤ R0 := by
        calc |z.1| = √(z.1 ^ 2) := (Real.sqrt_sq_eq_abs z.1).symm
          _ ≤ √(z.1 ^ 2 + z.2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.2])
          _ ≤ R0 := hball
      have := abs_le.mp h1; exact ⟨by linarith, by linarith⟩
    have hy_mem : z.2 ∈ Icc (-R1) R1 := by
      have h1 : |z.2| ≤ R0 := by
        calc |z.2| = √(z.2 ^ 2) := (Real.sqrt_sq_eq_abs z.2).symm
          _ ≤ √(z.1 ^ 2 + z.2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.1])
          _ ≤ R0 := hball
      have := abs_le.mp h1; exact ⟨by linarith, by linarith⟩
    dsimp only [gx, gy]
    rw [Set.indicator_of_mem hx_mem, Set.indicator_of_mem hy_mem, mul_one]
    have hPsi_le : Psi A B z.1 z.2 ≤ C0 + (d : ℝ) * |Real.log (|z.1|)| := by
      have h1 := hPsi_bd z.1 z.2 (fun h => hz1 h.1)
      have h2 : max 0 (-Real.log √(z.1 ^ 2 + z.2 ^ 2)) ≤ |Real.log (|z.1|)| := by
        have hxpos : 0 < |z.1| := abs_pos.mpr hz1
        have hle_r : |z.1| ≤ √(z.1 ^ 2 + z.2 ^ 2) := by
          calc |z.1| = √(z.1 ^ 2) := (Real.sqrt_sq_eq_abs z.1).symm
            _ ≤ √(z.1 ^ 2 + z.2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.2])
        have hlog_le : Real.log |z.1| ≤ Real.log √(z.1 ^ 2 + z.2 ^ 2) := Real.log_le_log hxpos hle_r
        exact max_le (abs_nonneg _) (by linarith [neg_le_abs (Real.log (|z.1|))])
      have hd_mul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)
      linarith
    have hf_le : |f z| ≤ M0 := le_trans (hf_bd z hball) (le_max_right 0 M)
    calc Psi A B z.1 z.2 * |f z| ≤ (C0 + (d : ℝ) * |Real.log (|z.1|)|) * M0 :=
          mul_le_mul hPsi_le hf_le (abs_nonneg _) (by positivity)
      _ = M0 * (C0 + (d : ℝ) * |Real.log (|z.1|)|) := by ring
  · push Not at hball
    rw [Psi_eq_zero_of_large hA hB hdet hball, zero_mul]
    have hgx_nn : 0 ≤ gx z.1 := by
      dsimp only [gx]; by_cases h : z.1 ∈ Icc (-R1) R1
      · rw [Set.indicator_of_mem h]; positivity
      · rw [Set.indicator_of_notMem h]
    have hgy_nn : 0 ≤ gy z.2 := by
      dsimp only [gy]; by_cases h : z.2 ∈ Icc (-R1) R1
      · rw [Set.indicator_of_mem h]; exact zero_le_one
      · rw [Set.indicator_of_notMem h]
    exact mul_nonneg hgx_nn hgy_nn

/-- Exact 2D trace representation for Tr |A|^p (for all p > 2):
(1 / (2 pi)) * int_{R^2} Psi(A, B, x, y) * (p * (p - 1) * |x|^(p - 2)) = sum_k |eig(A)_k|^p. -/
theorem trace_abs_rpow_A_eq_integral_Psi {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {p : ℝ} (hp : 2 < p) :
    (1 / (2 * Real.pi)) * ∫ z : ℝ × ℝ, Psi A B z.1 z.2 * (p * (p - 1) * |z.1| ^ (p - 2)) =
      ∑ k : Fin d, |hA.eigenvalues k| ^ p := by
  set R0 : ℝ := frobNorm A + frobNorm B
  have hR0_nn : 0 ≤ R0 := add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  have hint : Integrable (fun z : ℝ × ℝ => Psi A B z.1 z.2 * (p * (p - 1) * |z.1| ^ (p - 2)))
      (volume.prod volume) := by
    refine integrable_Psi_mul_of_bounded hA hB hdet
      (M := p * (p - 1) * R0 ^ (p - 2)) ?_ ?_
    · have hc : Continuous (fun z : ℝ × ℝ => p * (p - 1) * |z.1| ^ (p - 2)) :=
        continuous_const.mul ((continuous_abs.comp continuous_fst).rpow_const fun _ => Or.inr (by linarith))
      exact hc.aestronglyMeasurable
    · intro z hz
      rw [abs_of_nonneg (mul_nonneg (by nlinarith) (Real.rpow_nonneg (abs_nonneg _) _))]
      have hx_le : |z.1| ≤ R0 := by
        calc |z.1| = √(z.1 ^ 2) := (Real.sqrt_sq_eq_abs z.1).symm
          _ ≤ √(z.1 ^ 2 + z.2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.2])
          _ ≤ R0 := hz
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hx_le (by linarith)) (by nlinarith)
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint]
  set R : ℝ := R0 + 1
  have hR : 0 < R := by positivity
  -- Reduce outer x-integral to [-R, R] since Psi(A, B, x, y) = 0 for |x| > R0
  have houter : ∫ x : ℝ, (∫ y : ℝ, Psi A B x y * (p * (p - 1) * |x| ^ (p - 2))) =
      ∫ x in (-R)..R, p * (p - 1) * |x| ^ (p - 2) *
        (Real.pi * (∑ k : Fin d, |sortedEig hA k - x|) - Real.pi * (d : ℝ) * |x|) := by
    have hcut : ∫ x : ℝ, (∫ y : ℝ, Psi A B x y * (p * (p - 1) * |x| ^ (p - 2))) =
        ∫ x in (-R)..R, (∫ y : ℝ, Psi A B x y * (p * (p - 1) * |x| ^ (p - 2))) := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
      congr 1; ext x
      by_cases hx : x ∈ Ioc (-R) R
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have hx_big : R0 < |x| := by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
          rw [lt_abs]
          rcases hx with h1 | h2
          · right; linarith
          · left; linarith
        have hzero : ∀ y : ℝ, Psi A B x y = 0 := fun y =>
          Psi_eq_zero_of_large hA hB hdet (by
            calc R0 < |x| := hx_big
              _ = √(x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
              _ ≤ √(x ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y]))
        simp [hzero]
    rw [hcut]
    refine intervalIntegral.integral_congr_ae ?_
    have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with x hx _
    rw [MeasureTheory.integral_mul_const, Psi_integral_y hA hB hdet hx, mul_comm]
  rw [houter]
  have heig_le_R : ∀ k : Fin d, |sortedEig hA k| ≤ R := by
    intro k
    have h0 := abs_sortedEig_le_frobNorm hA k
    have := frobNorm_nonneg B
    dsimp only [R, R0]; linarith
  have hrew : ∀ x : ℝ, p * (p - 1) * |x| ^ (p - 2) *
      (Real.pi * (∑ k : Fin d, |sortedEig hA k - x|) - Real.pi * (d : ℝ) * |x|) =
      Real.pi * ∑ k : Fin d, p * (p - 1) * |x| ^ (p - 2) * (|sortedEig hA k - x| - |x|) := by
    intro x
    rw [Finset.mul_sum]
    have hd_sum : Real.pi * (d : ℝ) * |x| = ∑ _k : Fin d, Real.pi * |x| := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hd_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum fun k _ => by
    refine Continuous.intervalIntegrable ?_ _ _
    exact (continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by linarith))).mul
      ((continuous_abs.comp (continuous_const.sub continuous_id)).sub continuous_abs)]
  have heach : ∀ k : Fin d,
      ∫ x in (-R)..R, p * (p - 1) * |x| ^ (p - 2) * (|sortedEig hA k - x| - |x|) =
        2 * |sortedEig hA k| ^ p := fun k => integral_abs_rpow_sub_abs hp (heig_le_R k)
  simp_rw [heach, ← Finset.mul_sum]
  have hperm : ∑ k : Fin d, |sortedEig hA k| ^ p = ∑ k : Fin d, |hA.eigenvalues k| ^ p := by
    unfold sortedEig
    exact Equiv.sum_comp (Tuple.sort hA.eigenvalues) (fun i => |hA.eigenvalues i| ^ p)
  rw [hperm]
  field_simp [Real.pi_pos.ne']

/-- Exact 2D trace representation for Tr |B|^p (for all p > 2), obtained from
trace_abs_rpow_A_eq_integral_Psi via Psi_rot_symm. -/
theorem trace_abs_rpow_B_eq_integral_Psi {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {p : ℝ} (hp : 2 < p) :
    (1 / (2 * Real.pi)) * ∫ z : ℝ × ℝ, Psi A B z.1 z.2 * (p * (p - 1) * |z.2| ^ (p - 2)) =
      ∑ k : Fin d, |hB.eigenvalues k| ^ p := by
  have hAneg : (-A).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hA.eq]
  have hdet_rot : ∀ w : ℂ, (B + Complex.I • (-A) - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d := by
    intro w
    have hmat : B + Complex.I • (-A) - w • (1 : Matrix (Fin d) (Fin d) ℂ) =
        (-Complex.I) • (A + Complex.I • B - (Complex.I * w) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.one_apply, smul_eq_mul]
      have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
      split_ifs
      · linear_combination (B i j - w) * hI2
      · linear_combination B i j * hI2
    rw [hmat, Matrix.det_smul, Fintype.card_fin, hdet (Complex.I * w), ← mul_pow]
    congr 1
    have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
    linear_combination w * hI2
  have hB_eq := trace_abs_rpow_A_eq_integral_Psi hB hAneg hdet_rot hp
  rw [← hB_eq]
  congr 1
  -- Measure-preserving change of variables (x, y) ↦ (y, -x) on ℝ × ℝ
  have hswap_int : ∫ z : ℝ × ℝ, Psi B (-A) z.1 z.2 * (p * (p - 1) * |z.1| ^ (p - 2)) =
      ∫ z : ℝ × ℝ, Psi A B z.1 z.2 * (p * (p - 1) * |z.2| ^ (p - 2)) := by
    rw [Measure.volume_eq_prod]
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      MeasurableEquiv.prodComm.trans ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ))
    have hmp1 : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)
        ((volume : Measure ℝ).prod (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      Measure.measurePreserving_swap
    have hmp2 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
    have hmp : MeasurePreserving e
        ((volume : Measure ℝ).prod (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      hmp2.comp hmp1
    rw [← hmp.integral_comp' (g := fun z : ℝ × ℝ => Psi B (-A) z.1 z.2 * (p * (p - 1) * |z.1| ^ (p - 2)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change Psi B (-A) z.2 (-z.1) * (p * (p - 1) * |z.2| ^ (p - 2)) =
      Psi A B z.1 z.2 * (p * (p - 1) * |z.2| ^ (p - 2))
    rw [Psi_rot_symm A B z.1 z.2]
  exact hswap_int.symm

end Arxiv2210Team


theorem OMA.solution : OMA.R_arxiv_2210_00027_R2.H1 := by
  intro p hp d A B hA hB hdet
  exact ⟨Arxiv2210Team.trace_abs_rpow_A_eq_integral_Psi hA hB hdet hp,
    Arxiv2210Team.trace_abs_rpow_B_eq_integral_Psi hA hB hdet hp⟩

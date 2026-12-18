import OMAReductions.R_wp_generalized_riemann_hypothesis_for_selberg_class_R2
import Mathlib

/-!
# Logarithmic moments on expanding discs

At an integer centre N the Taylor coefficients of the Euler logarithm
are weighted logarithmic moments. Subtracting the pole contribution from
the positive orders permits a radius larger than N - 1. We only need
control on a cofinal set of centres, with no uniform constants in N.

The local expansion concerns absolute convergence alone. The open
cancellation estimate concerns finite blocks of moments. The proof
converts it into a radius bound and uses the entire continuation after
cross multiplication, so the exponent used in the estimate need not be
the exponent of the given entire continuation.
-/

namespace OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R2_H2_R1

open OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class
open Filter Metric
open scoped Topology NNReal ENNReal

/-- Local logarithmic expansion strictly inside the region of absolute convergence.
The correction at order zero vanishes by division by zero. -/
def H1 : Prop :=
  ∀ b : ℕ → ℂ, (∀ s : ℂ, 1 < s.re → LSeriesSummable b s) →
    ∀ N m : ℕ, 2 ≤ N →
    let c : ℕ → ℂ := fun k =>
      (∑' n : ℕ, LSeries.term b (N : ℂ) n * (-(Real.log n : ℂ)) ^ k) /
        (k.factorial : ℂ) - (m : ℂ) * (-1 : ℂ) ^ k / (k * ((N : ℂ) - 1) ^ k)
    ∀ᶠ z : ℂ in 𝓝 0,
      HasSum (fun k => c k * z ^ k)
        (LSeries b (N + z) + m * Complex.log (((N : ℂ) + z - 1) / (N - 1)))

/-- Dyadic square bounds for the pole-corrected logarithmic moments.
The constants can depend on both centre and interior radius. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℂ) (F : ℂ → ℂ), InSelbergClass a F →
    (∃ (k : ℕ) (Q : ℝ) (lam : Fin k → ℝ) (mu : Fin k → ℂ) (ω : ℂ),
       0 < Q ∧ (∀ i, 0 < lam i) ∧ (∀ i, 0 ≤ (mu i).re) ∧ ‖ω‖ = 1 ∧
       0 < 2 * ∑ i, lam i ∧
       ∀ s : ℂ, 0 < s.re → s.re < 1 →
         (Q : ℂ) ^ s * (∏ i, Complex.Gamma (lam i * s + mu i)) * F s =
           ω * starRingEnd ℂ
             ((Q : ℂ) ^ (1 - starRingEnd ℂ s) *
               (∏ i, Complex.Gamma (lam i * (1 - starRingEnd ℂ s) + mu i)) *
               F (1 - starRingEnd ℂ s))) →
    ∀ b : ℕ → ℂ, (∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧
      F s = Complex.exp (LSeries b s)) →
    ∀ B : ℕ, ∃ N m : ℕ, B ≤ N ∧ 2 ≤ N ∧
      let c : ℕ → ℂ := fun k =>
        (∑' n : ℕ, LSeries.term b (N : ℂ) n * (-(Real.log n : ℂ)) ^ k) /
          (k.factorial : ℂ) - (m : ℂ) * (-1 : ℂ) ^ k / (k * ((N : ℂ) - 1) ^ k)
      ∀ r : ℝ, 0 < r → r < (N : ℝ) - 1 / 2 → ∃ C : ℝ, ∀ j : ℕ,
        ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (‖c k‖ * r ^ k) ^ 2 ≤ C

theorem analytic_of_blocks (c : ℕ → ℂ) (r : ℝ) (hr : 0 < r)
    (bound : ∃ C : ℝ, ∀ j : ℕ,
      ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (‖c k‖ * r ^ k) ^ 2 ≤ C) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' k, c k * z ^ k) (ball 0 r) := by
  obtain ⟨C, hC⟩ := bound
  let p := FormalMultilinearSeries.ofScalars ℂ c
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hrad : (R : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound (max ‖c 0‖ (C + 1))
    intro k
    change ‖FormalMultilinearSeries.ofScalars ℂ c k‖ * r ^ k ≤ _
    rw [FormalMultilinearSeries.ofScalars_norm]
    by_cases hk : k = 0
    · simp [hk]
    have hmem : k ∈ Finset.Ico (2 ^ Nat.log 2 k) (2 ^ (Nat.log 2 k + 1)) :=
      Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hk, Nat.lt_pow_succ_log_self (by decide) k⟩
    have hsq : (‖c k‖ * r ^ k) ^ 2 ≤ C :=
      (Finset.single_le_sum (f := fun i => (‖c i‖ * r ^ i) ^ 2)
        (fun _ _ => sq_nonneg _) hmem).trans (hC _)
    exact le_max_of_le_right (by nlinarith [sq_nonneg (‖c k‖ * r ^ k - 1)])
  have hp : 0 < p.radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.mpr (show 0 < R from hr)) hrad
  have hsub : ball (0 : ℂ) r ⊆ eball 0 p.radius := by
    have h := eball_subset_eball (x := (0 : ℂ)) hrad
    rw [eball_coe] at h
    exact h
  have ha := (p.hasFPowerSeriesOnBall hp).analyticOnNhd.mono hsub
  change AnalyticOnNhd ℂ (FormalMultilinearSeries.ofScalarsSum c) (ball (0 : ℂ) r) at ha
  have heq : (fun z : ℂ => ∑' k, c k * z ^ k) =
      FormalMultilinearSeries.ofScalarsSum c := by
    funext z
    simp only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul]
  rw [heq]
  exact ha

theorem disc_threshold (s : ℂ) (hs : 1 / 2 < s.re) :
    ∃ B : ℕ, ∀ N : ℕ, B ≤ N → ‖s - N‖ < (N : ℝ) - 1 / 2 := by
  obtain ⟨B, hB⟩ := exists_nat_gt (max (1 : ℝ) (Complex.normSq s / (2 * s.re - 1)))
  refine ⟨B, fun N hN => ?_⟩
  have h := max_lt_iff.mp (hB.trans_le (Nat.cast_le.mpr hN))
  have hmul := (div_lt_iff₀ (by linarith : 0 < 2 * s.re - 1)).mp h.2
  have hsq : ‖s - N‖ ^ 2 < ((N : ℝ) - 1 / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.natCast_re, Complex.natCast_im]
    rw [Complex.normSq_apply] at hmul
    nlinarith
  nlinarith [h.1, norm_nonneg (s - (N : ℂ))]

theorem main : H1 → H2 → OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R2.H2 := by
  intro expand moments a F hF hd s hs ht
  obtain ⟨B, hB⟩ := disc_threshold s hs
  obtain ⟨b, _, _, _, _, hb⟩ := hF.2.2.2.2.2
  obtain ⟨N, m, hBN, hN, hbound⟩ := moments a F hF hd b hb B
  obtain ⟨r, hsr, hrN⟩ := exists_between (hB N hBN)
  have hr : 0 < r := (norm_nonneg _).trans_lt hsr
  let c : ℕ → ℂ := fun k =>
    (∑' n : ℕ, LSeries.term b (N : ℂ) n * (-(Real.log n : ℂ)) ^ k) /
      (k.factorial : ℂ) - (m : ℂ) * (-1 : ℂ) ^ k / (k * ((N : ℂ) - 1) ^ k)
  let L : ℂ → ℂ := fun z => ∑' k, c k * z ^ k
  have hL : AnalyticOnNhd ℂ L (ball 0 r) :=
    analytic_of_blocks c r hr (hbound r hr hrN)
  obtain ⟨d, G, hG, hGF, _⟩ := hF.2.2.1
  let P : ℂ → ℂ := fun z => (N : ℂ) + z - 1
  have hP : Differentiable ℂ P := by unfold P; fun_prop
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have h0 : (N : ℂ) - 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re (sub_eq_zero.mp h)
    simp only [Complex.natCast_re, Complex.one_re] at h'
    linarith
  have hright : ∀ᶠ z : ℂ in 𝓝 0, 1 < ((N : ℂ) + z).re := by
    have hc : Continuous (fun z : ℂ => ((N : ℂ) + z).re) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hN'))
  let U : ℂ → ℂ := fun z => P z ^ m * G (N + z)
  let V : ℂ → ℂ := fun z => P z ^ d * ((N : ℂ) - 1) ^ m * Complex.exp (L z)
  have hU : AnalyticOnNhd ℂ U (ball 0 r) := by
    have hu : Differentiable ℂ U := by unfold U; fun_prop
    exact fun z _ => hu.analyticAt z
  have hV : AnalyticOnNhd ℂ V (ball 0 r) := by
    have hv : Differentiable ℂ (fun z => P z ^ d * ((N : ℂ) - 1) ^ m) := by fun_prop
    exact AnalyticOnNhd.mul (fun z _ => hv.analyticAt z) hL.cexp
  have he : U =ᶠ[𝓝 0] V := by
    filter_upwards [hright, expand b (fun w hw => (hb w hw).1) N m hN] with z hz hsum
    have hne : (N : ℂ) + z ≠ 1 := by
      intro heq
      rw [heq, Complex.one_re] at hz
      exact lt_irrefl _ hz
    have hpz : P z ≠ 0 := sub_ne_zero.mpr hne
    have hl : L z = LSeries b (N + z) + m * Complex.log (P z / (N - 1)) :=
      hsum.tsum_eq
    change P z ^ m * G (N + z) = P z ^ d * ((N : ℂ) - 1) ^ m * Complex.exp (L z)
    rw [hGF _ hne, (hb _ hz).2, hl, Complex.exp_add, Complex.exp_nat_mul,
      Complex.exp_log (div_ne_zero hpz h0), div_pow]
    change P z ^ m * (P z ^ d * _) = _
    field_simp
  have hmem : s - N ∈ ball (0 : ℂ) r := by simpa [mem_ball] using hsr
  have heq := hU.eqOn_of_preconnected_of_eventuallyEq hV
    (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) he hmem
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at ht
    exact lt_irrefl _ ht
  intro hz
  have hzero : U (s - N) = 0 := by
    simp [U, hGF s hs1, hz]
  have hnonzero : V (s - N) ≠ 0 := by
    have hps : P (s - N) ≠ 0 := by simpa [P] using sub_ne_zero.mpr hs1
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hps) (pow_ne_zero _ h0))
      (Complex.exp_ne_zero _)
  exact hnonzero (heq.symm.trans hzero)

end OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R2_H2_R1

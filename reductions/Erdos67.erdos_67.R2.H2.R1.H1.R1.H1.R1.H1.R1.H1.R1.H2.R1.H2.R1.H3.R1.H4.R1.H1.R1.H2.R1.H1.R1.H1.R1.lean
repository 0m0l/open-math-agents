import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Reduction of Vinogradov–Korobov Zero-Free Region & `-ζ'/ζ` Bound
(`Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1`)

Reduces the Vinogradov–Korobov zero-free region and polynomial `-ζ'/ζ` bound to:
1. `H1`: Richert / Vinogradov–Korobov zeta growth bound
   `‖ζ(σ + iτ)‖ ≤ C * |τ|^(B * (max (1 - σ) 0)^(3/2)) * log |τ|` (`1/2 ≤ σ ≤ 2`, `3 ≤ |τ|`).
2. `H2`: Möbius Dirichlet-series reciprocal zeta bound
   `‖ζ(1 + δ + iτ)‖⁻¹ ≤ 1 + 1 / δ` (`0 < δ`).
-/

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-- Richert / Vinogradov–Korobov zeta growth bound. -/
def H1 : Prop :=
  ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ σ τ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 → 3 ≤ |τ| →
      ‖riemannZeta (σ + Complex.I * τ)‖ ≤
        C * |τ| ^ (B * (max (1 - σ) 0) ^ (3 / 2 : ℝ)) * Real.log |τ|

/-- Reciprocal Riemann zeta bound on `Re(s) > 1` via Möbius Dirichlet series. -/
def H2 : Prop :=
  ∀ δ τ : ℝ, 0 < δ → ‖riemannZeta (1 + (δ : ℂ) + Complex.I * (τ : ℂ))‖⁻¹ ≤ 1 + 1 / δ

section Helpers

open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt ComplexConjugate
open Complex MeasureTheory Filter Metric Set Topology


/-! ### Section 1: Holomorphic logarithm on a ball -/

private lemma exists_holo_log_on_ball {c : ℂ} {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball c r))
    (hne : ∀ z ∈ ball c r, h z ≠ 0) (hc : h c = 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball c r) ∧ F c = 0 ∧
      (∀ z ∈ ball c r, Complex.exp (F z) = h z) ∧
      (∀ z ∈ ball c r, deriv F z = deriv h z / h z) := by
  let q : ℂ → ℂ := fun z => deriv h z / h z
  have hq_diff : DifferentiableOn ℂ q (ball c r) := by
    intro z hz
    have hdh : DifferentiableAt ℂ h z := hh.differentiableAt (isOpen_ball.mem_nhds hz)
    have hdh' : DifferentiableAt ℂ (deriv h) z :=
      (hh.deriv isOpen_ball z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    exact (hdh'.div hdh (hne z hz)).differentiableWithinAt
  let a : ℕ → ℂ := fun n => iteratedDeriv n q c / (Nat.factorial n : ℂ)
  let F : ℂ → ℂ := fun z => ∑' n : ℕ, (a n / ((n + 1 : ℕ) : ℂ)) * (z - c) ^ (n + 1)
  have hq_ps : ∀ r' : ℝ, 0 < r' → r' < r →
      HasFPowerSeriesOnBall q (FormalMultilinearSeries.ofScalars ℂ a) c (ENNReal.ofReal r') := by
    intro r' hr' hr'r
    have hsub : closedBall c r' ⊆ ball c r := closedBall_subset_ball hr'r
    let r'nn : NNReal := ⟨r', hr'.le⟩
    have hps := (hq_diff.mono hsub).hasFPowerSeriesOnBall (R := r'nn) (by exact_mod_cast hr')
    have hcoeff : ∀ n : ℕ, cauchyPowerSeries q c r'nn n =
        FormalMultilinearSeries.ofScalars ℂ a n := by
      intro n
      have h4 := hps.factorial_smul 1 n
      have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      simp only [nsmul_eq_mul] at h4
      rw [← iteratedDeriv_eq_iteratedFDeriv] at h4
      have h5 : cauchyPowerSeries q c r'nn n (fun _ => 1) =
          iteratedDeriv n q c / (Nat.factorial n : ℂ) := by
        rw [eq_div_iff hfac, mul_comm]; exact h4
      ext
      simp [FormalMultilinearSeries.ofScalars, a, h5]
    have heq : cauchyPowerSeries q c r'nn = FormalMultilinearSeries.ofScalars ℂ a := by
      ext n; exact congr_arg (fun f => f (fun _ => 1)) (hcoeff n)
    rw [heq] at hps
    rw [ENNReal.ofReal_eq_coe_nnreal hr'.le]
    exact hps
  have ha_summable : ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Summable (fun n : ℕ => ‖a n‖ * ρ ^ n) := by
    intro ρ hρ hρr
    obtain ⟨r', hρr', hr'r⟩ := exists_between hρr
    have hr' : 0 < r' := lt_of_le_of_lt hρ hρr'
    have hps := hq_ps r' hr' hr'r
    let ρnn : NNReal := ⟨ρ, hρ⟩
    have hlt : (ρnn : ENNReal) < (FormalMultilinearSeries.ofScalars ℂ a).radius := by
      refine lt_of_lt_of_le ?_ hps.r_le
      rw [ENNReal.ofReal_eq_coe_nnreal hr'.le]
      exact_mod_cast hρr'
    have hs := (FormalMultilinearSeries.ofScalars ℂ a).summable_norm_mul_pow hlt
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
    have hnorm : ‖a n‖ ≤ ‖FormalMultilinearSeries.ofScalars ℂ a n‖ := by
      have h1 := (FormalMultilinearSeries.ofScalars ℂ a n).le_opNorm (fun _ => (1 : ℂ))
      simpa [FormalMultilinearSeries.ofScalars] using h1
    exact mul_le_mul_of_nonneg_right hnorm (pow_nonneg hρ n)
  let S : ℕ → ℂ → ℂ := fun N z => ∑ n ∈ Finset.range N, (a n / ((n + 1 : ℕ) : ℂ)) * (z - c) ^ (n + 1)
  have hS_tlu : TendstoLocallyUniformlyOn S F atTop (ball c r) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_comp
    by_cases hKne : K.Nonempty
    · have hcont : ContinuousOn (fun z => ‖z - c‖) K :=
        (continuous_id.sub continuous_const).norm.continuousOn
      obtain ⟨z₀, hz₀K, hz₀max⟩ := hK_comp.exists_isMaxOn hKne hcont
      set ρ : ℝ := ‖z₀ - c‖
      have hρ0 : 0 ≤ ρ := norm_nonneg _
      have hρr : ρ < r := by
        have := hK_sub hz₀K
        rwa [mem_ball, dist_eq_norm] at this
      have hsumM : Summable (fun n : ℕ => ‖a n‖ * ρ ^ (n + 1)) := by
        have := (ha_summable ρ hρ0 hρr).mul_right ρ
        refine this.congr fun n => ?_; ring
      have hbound : ∀ n : ℕ, ∀ z ∈ K,
          ‖(a n / ((n + 1 : ℕ) : ℂ)) * (z - c) ^ (n + 1)‖ ≤ ‖a n‖ * ρ ^ (n + 1) := by
        intro n z hz
        have hzc : ‖z - c‖ ≤ ρ := hz₀max hz
        rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
        have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        have hdiv : ‖a n‖ / ((n + 1 : ℕ) : ℝ) ≤ ‖a n‖ := div_le_self (norm_nonneg _) hn1
        exact mul_le_mul hdiv (pow_le_pow_left₀ (norm_nonneg _) hzc _) (by positivity) (norm_nonneg _)
      exact tendstoUniformlyOn_tsum_nat hsumM hbound
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
      exact tendstoUniformlyOn_empty
  have hS_diff : ∀ N : ℕ, DifferentiableOn ℂ (S N) (ball c r) := by
    intro N
    refine Differentiable.differentiableOn ?_
    refine Differentiable.fun_sum fun n _ => ?_
    exact (differentiable_const _).mul ((differentiable_id.sub (differentiable_const c)).pow (n + 1))
  have hF_diff : DifferentiableOn ℂ F (ball c r) :=
    hS_tlu.differentiableOn (Eventually.of_forall hS_diff) isOpen_ball
  have hF_deriv : ∀ z ∈ ball c r, deriv F z = q z := by
    intro z hz
    have hdt := hS_tlu.deriv (Eventually.of_forall hS_diff) isOpen_ball
    have hpt := hdt.tendsto_at hz
    have hS_deriv : ∀ N : ℕ, deriv (S N) z = ∑ n ∈ Finset.range N, a n * (z - c) ^ n := by
      intro N
      have hhd : HasDerivAt (S N) (∑ n ∈ Finset.range N, a n * (z - c) ^ n) z := by
        refine HasDerivAt.fun_sum fun n _ => ?_
        have h1 : HasDerivAt (fun w : ℂ => (w - c) ^ (n + 1))
            (((n + 1 : ℕ) : ℂ) * (z - c) ^ n) z := by
          simpa using ((hasDerivAt_id z).sub_const c).fun_pow (n + 1)
        have h2 := h1.const_mul (a n / ((n + 1 : ℕ) : ℂ))
        have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have h3 : (a n / ((n + 1 : ℕ) : ℂ)) * (((n + 1 : ℕ) : ℂ) * (z - c) ^ n) =
            a n * (z - c) ^ n := by
          rw [← mul_assoc, div_mul_cancel₀ _ hn1]
        have h2' : HasDerivAt (fun w : ℂ => a n / ((n + 1 : ℕ) : ℂ) * (w - c) ^ (n + 1))
            (a n * (z - c) ^ n) z := by
          rw [← h3]; exact h2
        exact h2'
      exact hhd.deriv
    have hsum_q : HasSum (fun n : ℕ => a n * (z - c) ^ n) (q z) := by
      set ρ : ℝ := ‖z - c‖
      have hρr : ρ < r := by rwa [mem_ball, dist_eq_norm] at hz
      obtain ⟨r', hρr', hr'r⟩ := exists_between hρr
      have hr' : 0 < r' := lt_of_le_of_lt (norm_nonneg _) hρr'
      have hps := hq_ps r' hr' hr'r
      have hmem : z - c ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r') := by
        rw [Metric.mem_eball, edist_dist, dist_zero_right]
        exact (ENNReal.ofReal_lt_ofReal_iff hr').mpr hρr'
      have hs := hps.hasSum hmem
      rw [add_sub_cancel] at hs
      refine hs.congr_fun fun n => ?_
      simp [FormalMultilinearSeries.ofScalars, smul_eq_mul, mul_comm]
    have htq : Tendsto (fun N => deriv (S N) z) atTop (𝓝 (q z)) := by
      simp_rw [hS_deriv]
      exact hsum_q.tendsto_sum_nat
    exact tendsto_nhds_unique hpt htq
  have hFc : F c = 0 := by simp [F]
  have hexp : ∀ z ∈ ball c r, Complex.exp (F z) = h z := by
    let ψ : ℂ → ℂ := fun z => h z * Complex.exp (-F z)
    have hψ_deriv : ∀ z ∈ ball c r, deriv ψ z = 0 := by
      intro z hz
      have hh' : HasDerivAt h (deriv h z) z :=
        (hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hF' : HasDerivAt F (q z) z := by
        rw [← hF_deriv z hz]
        exact (hF_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have he' : HasDerivAt (fun w => Complex.exp (-F w)) (Complex.exp (-F z) * (-q z)) z := by
        simpa using hF'.neg.cexp
      have hmul : HasDerivAt ψ (deriv h z * Complex.exp (-F z) + h z * (Complex.exp (-F z) * (-q z))) z :=
        hh'.fun_mul he'
      rw [hmul.deriv]
      have hhz : h z ≠ 0 := hne z hz
      simp only [q]
      field_simp [hhz]
      ring
    have hψ_const : ∀ z ∈ ball c r, ψ z = ψ c := by
      intro z hz
      exact (convex_ball c r).is_const_of_fderivWithin_eq_zero
        (by
          intro w hw
          have hh' := hh.differentiableAt (isOpen_ball.mem_nhds hw)
          have hF' := hF_diff.differentiableAt (isOpen_ball.mem_nhds hw)
          exact (hh'.fun_mul hF'.neg.cexp).differentiableWithinAt)
        (by
          intro w hw
          have h1 : HasFDerivAt ψ (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv ψ w)) w :=
            ((hh.differentiableAt (isOpen_ball.mem_nhds hw)).fun_mul
              (hF_diff.differentiableAt (isOpen_ball.mem_nhds hw)).neg.cexp).hasDerivAt.hasFDerivAt
          rw [h1.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffOn w hw), hψ_deriv w hw]
          simp)
        hz (mem_ball_self hr)
    intro z hz
    have h1 := hψ_const z hz
    simp only [ψ, hc, hFc, neg_zero, Complex.exp_zero, mul_one] at h1
    have h2 := congr_arg (· * Complex.exp (F z)) h1
    simp only [one_mul, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at h2
    exact h2.symm
  exact ⟨F, hF_diff, hFc, hexp, hF_deriv⟩

/-! ### Section 2: Borel–Carathéodory on a ball -/

private lemma borel_caratheodory_aux {c : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball c r)) (hFc : F c = 0)
    (hre : ∀ z ∈ ball c r, (F z).re < M) :
    ‖deriv F c‖ ≤ 2 * M / r ∧
    ∀ z ∈ ball c r, ‖F z‖ ≤ 2 * M * ‖z - c‖ / (r - ‖z - c‖) := by
  let g : ℂ → ℂ := fun z => F z / ((2 * M : ℂ) - F z)
  have hden_ne : ∀ z ∈ ball c r, (2 * M : ℂ) - F z ≠ 0 := by
    intro z hz h0
    have h1 := congr_arg Complex.re h0
    simp only [sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero,
      zero_re] at h1
    linarith [hre z hz]
  have hg_diff : DifferentiableOn ℂ g (ball c r) := by
    intro z hz
    have hFz := hF.differentiableAt (isOpen_ball.mem_nhds hz)
    exact (hFz.div ((differentiableAt_const _).sub hFz) (hden_ne z hz)).differentiableWithinAt
  have hg_c : g c = 0 := by simp [g, hFc]
  have hg_maps : MapsTo g (ball c r) (ball 0 1) := by
    intro z hz
    rw [mem_ball, dist_zero_right]
    simp only [g, norm_div]
    have hden_pos : 0 < ‖(2 * M : ℂ) - F z‖ := norm_pos_iff.mpr (hden_ne z hz)
    rw [div_lt_one hden_pos]
    have hsq : ‖F z‖ ^ 2 < ‖(2 * M : ℂ) - F z‖ ^ 2 := by
      have h1 : ‖(2 * M : ℂ) - F z‖ ^ 2 = (2 * M - (F z).re) ^ 2 + (-(F z).im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      have h2 : ‖F z‖ ^ 2 = (F z).re ^ 2 + (F z).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [h1, h2]
      nlinarith [hre z hz]
    nlinarith [norm_nonneg (F z), norm_nonneg ((2 * M : ℂ) - F z)]
  have hg_deriv : ‖deriv g c‖ ≤ 1 / r :=
    Complex.norm_deriv_le_div_of_mapsTo_ball hg_diff
      (hg_maps.mono_right (by simpa [hg_c] using ball_subset_closedBall)) hr
  have hdg_eq : deriv g c = deriv F c / (2 * M : ℂ) := by
    have hFc_d : HasDerivAt F (deriv F c) c :=
      (hF.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    have hden_d : HasDerivAt (fun z => (2 * M : ℂ) - F z) (-deriv F c) c := by
      simpa using (hasDerivAt_const c (2 * M : ℂ)).fun_sub hFc_d
    have hdiv := hFc_d.fun_div hden_d (hden_ne c (mem_ball_self hr))
    rw [hdiv.deriv]
    simp only [hFc, zero_mul, sub_zero]
    have h2M : (2 * M : ℂ) ≠ 0 := by
      exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hM.ne')
    field_simp [h2M]
  constructor
  · have h1 : ‖deriv F c‖ / (2 * M) ≤ 1 / r := by
      have h2 : ‖deriv g c‖ = ‖deriv F c‖ / (2 * M) := by
        rw [hdg_eq, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hM.le]
      linarith
    have h2M_pos : 0 < 2 * M := by positivity
    rw [div_le_iff₀ h2M_pos] at h1
    calc ‖deriv F c‖ ≤ 1 / r * (2 * M) := h1
      _ = 2 * M / r := by ring
  · intro z hz
    have hgz : ‖g z‖ ≤ ‖z - c‖ / r := by
      have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg_diff
        (hg_maps.mono_right (by simpa [hg_c] using ball_subset_closedBall)) hz
      simpa [hg_c, dist_eq_norm, div_eq_inv_mul] using h1
    have hzc_lt : ‖z - c‖ < r := by rwa [mem_ball, dist_eq_norm] at hz
    have hgz_lt : ‖g z‖ < 1 := lt_of_le_of_lt hgz ((div_lt_one hr).mpr hzc_lt)
    have h1g : 1 + g z ≠ 0 := by
      intro h0
      have : g z = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one] at hgz_lt
      linarith
    have hFeq : F z = (2 * M : ℂ) * g z / (1 + g z) := by
      have hne := hden_ne z hz
      have hMne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
      simp only [g]
      field_simp [hne, hMne]
      ring
    have hlow : 1 - ‖g z‖ ≤ ‖1 + g z‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-g z)
      simpa [sub_neg_eq_add] using this
    have hlow2 : 0 < 1 - ‖z - c‖ / r := by
      have : ‖z - c‖ / r < 1 := (div_lt_one hr).mpr hzc_lt
      linarith
    have hlow3 : 1 - ‖z - c‖ / r ≤ ‖1 + g z‖ := by linarith
    rw [hFeq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hM.le]
    calc 2 * M * ‖g z‖ / ‖1 + g z‖
        ≤ 2 * M * (‖z - c‖ / r) / (1 - ‖z - c‖ / r) := by
          apply div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hgz (by positivity)) hlow2 hlow3
      _ = 2 * M * ‖z - c‖ / (r - ‖z - c‖) := by
          have hr_ne : r ≠ 0 := hr.ne'
          have hsub_ne : r - ‖z - c‖ ≠ 0 := sub_ne_zero.mpr hzc_lt.ne'
          field_simp [hr_ne, hsub_ne]

private lemma borel_caratheodory_center {c : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball c r)) (hFc : F c = 0)
    (hre : ∀ z ∈ ball c r, (F z).re ≤ M) :
    ‖deriv F c‖ ≤ 2 * M / r := by
  by_contra hlt
  push_neg at hlt
  set ε : ℝ := (‖deriv F c‖ - 2 * M / r) * r / 4
  have hε : 0 < ε := by
    have : 0 < ‖deriv F c‖ - 2 * M / r := by linarith
    positivity
  have h1 := (borel_caratheodory_aux hr (by linarith : 0 < M + ε) hF hFc
    (fun z hz => by linarith [hre z hz])).1
  have h2 : 2 * (M + ε) / r = 2 * M / r + (‖deriv F c‖ - 2 * M / r) / 2 := by
    simp only [ε]; field_simp [hr.ne']; ring
  linarith

private lemma borel_caratheodory_ball {c : ℂ} {r r₁ M : ℝ} (hr : 0 < r) (hr₁ : 0 ≤ r₁)
    (hr₁r : r₁ < r) (hM : 0 ≤ M) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball c r)) (hFc : F c = 0)
    (hre : ∀ z ∈ ball c r, (F z).re ≤ M) :
    ∀ z ∈ closedBall c r₁, ‖deriv F z‖ ≤ 8 * M * r / (r - r₁) ^ 2 := by
  intro z hz
  have hzc : ‖z - c‖ ≤ r₁ := by rwa [mem_closedBall, dist_eq_norm] at hz
  set ρ : ℝ := (r - r₁) / 2
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  have hsub : closedBall z ρ ⊆ ball c r := by
    intro w hw
    rw [mem_ball, dist_eq_norm]
    rw [mem_closedBall, dist_eq_norm] at hw
    have htri : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (w - z) (z - c)
    linarith [show ρ = (r - r₁) / 2 from rfl]
  have hbound_eps : ∀ ε > 0, ‖deriv F z‖ ≤ 8 * (M + ε) * r / (r - r₁) ^ 2 := by
    intro ε hε
    have haux := (borel_caratheodory_aux hr (by linarith : 0 < M + ε) hF hFc
      (fun w hw => by linarith [hre w hw])).2
    have hF_diff : DiffContOnCl ℂ F (ball z ρ) :=
      (hF.mono (subset_trans closure_ball_subset_closedBall hsub)).diffContOnCl
    have hC : ∀ w ∈ sphere z ρ, ‖F w‖ ≤ 2 * (M + ε) * ((r + r₁) / 2) / ((r - r₁) / 2) := by
      intro w hw
      have hw_ball : w ∈ ball c r := hsub (sphere_subset_closedBall hw)
      have hwc : ‖w - c‖ ≤ (r + r₁) / 2 := by
        rw [mem_sphere, dist_eq_norm] at hw
        have htri : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (w - z) (z - c)
        linarith [show ρ = (r - r₁) / 2 from rfl]
      have h1 := haux w hw_ball
      have hnum : 2 * (M + ε) * ‖w - c‖ ≤ 2 * (M + ε) * ((r + r₁) / 2) :=
        mul_le_mul_of_nonneg_left hwc (by positivity)
      have hden : (r - r₁) / 2 ≤ r - ‖w - c‖ := by linarith
      exact h1.trans (div_le_div₀ (by positivity) hnum (by linarith) hden)
    have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hF_diff hC
    calc ‖deriv F z‖
        ≤ 2 * (M + ε) * ((r + r₁) / 2) / ((r - r₁) / 2) / ρ := hd
      _ = 4 * (M + ε) * (r + r₁) / (r - r₁) ^ 2 := by
          simp only [ρ]
          have hne : r - r₁ ≠ 0 := sub_ne_zero.mpr hr₁r.ne'
          field_simp [hne]; ring
      _ ≤ 8 * (M + ε) * r / (r - r₁) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          nlinarith
  by_contra hlt
  push_neg at hlt
  set diff := ‖deriv F z‖ - 8 * M * r / (r - r₁) ^ 2
  have hdiff : 0 < diff := by linarith
  set ε : ℝ := diff * (r - r₁) ^ 2 / (16 * r)
  have hε : 0 < ε := by
    have : 0 < (r - r₁) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  have h1 := hbound_eps ε hε
  have h2 : 8 * (M + ε) * r / (r - r₁) ^ 2 = 8 * M * r / (r - r₁) ^ 2 + diff / 2 := by
    simp only [ε]
    have hne : r - r₁ ≠ 0 := sub_ne_zero.mpr hr₁r.ne'
    field_simp [hr.ne', hne]; ring
  linarith

/-! ### Section 3: Landau's Lemma via Canonical (Blaschke) Decomposition -/

private lemma blaschke_factor_norm_sphere {R : ℝ} (hR : 0 < R) {u z : ℂ}
    (hu : u ∈ ball 0 R) (hz : z ∈ sphere 0 R) :
    ‖(R : ℂ) * (z - u) / ((R : ℂ) ^ 2 - conj u * z)‖ = 1 := by
  have h1 := Complex.norm_canonicalFactor_eval_circle_eq_one hu hz
  rw [Complex.canonicalFactor_apply] at h1
  have hinv : (R : ℂ) * (z - u) / ((R : ℂ) ^ 2 - conj u * z) =
      (((R : ℂ) ^ 2 - conj u * z) / ((R : ℂ) * (z - u)))⁻¹ := by
    rw [inv_div]
  rw [hinv, norm_inv, h1, inv_one]

private lemma blaschke_den_ne_zero {R : ℝ} (hR : 0 < R) {u z : ℂ}
    (hu : u ∈ ball 0 R) (hz : z ∈ closedBall 0 R) :
    (R : ℂ) ^ 2 - conj u * z ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = conj u * z := sub_eq_zero.mp h0
  have hn := congr_arg norm heq
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
  rw [mem_ball, dist_zero_right] at hu
  rw [mem_closedBall, dist_zero_right] at hz
  have : ‖u‖ * ‖z‖ < R * R := by nlinarith [norm_nonneg u, norm_nonneg z]
  nlinarith

private lemma blaschke_logderiv_zero {R : ℝ} (hR : 0 < R) {u : ℂ} (hu : u ∈ ball 0 R) (hu0 : u ≠ 0) :
    let b : ℂ → ℂ := fun z => (R : ℂ) * (z - u) / ((R : ℂ) ^ 2 - conj u * z)
    HasDerivAt b (b 0 * (-(1 / u) + conj u / (R : ℂ) ^ 2)) 0 := by
  intro b
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hR2_ne : (R : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hR_ne
  have hnum : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - u)) (R : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).sub_const u).const_mul (R : ℂ)
  have hden : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - conj u * z) (-conj u) 0 := by
    simpa using (hasDerivAt_const (0 : ℂ) ((R : ℂ) ^ 2)).fun_sub ((hasDerivAt_id (0 : ℂ)).const_mul (conj u))
  have hdiv := hnum.fun_div hden (by simpa using hR2_ne)
  refine hdiv.congr_deriv ?_
  simp only [b, zero_sub, mul_zero, sub_zero]
  field_simp [hR_ne, hu0]
  ring

private lemma hasDerivAt_finset_prod_logderiv {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (l : ι → ℂ) {z : ℂ} (hf : ∀ i ∈ S, HasDerivAt (f i) (f i z * l i) z) :
    HasDerivAt (fun w => ∏ i ∈ S, f i w) ((∏ i ∈ S, f i z) * ∑ i ∈ S, l i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := hfa.fun_mul hfs
    have hprod : (fun w => ∏ i ∈ insert a s, f i w) = fun w => f a w * ∏ i ∈ s, f i w := by
      ext w; exact Finset.prod_insert ha
    rw [hprod, Finset.prod_insert ha, Finset.sum_insert ha]
    exact hmul.congr_deriv (by ring)

private lemma landau_logderiv_bound {s₀ : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall s₀ R)) (hf0 : f s₀ ≠ 0)
    (hbound : ∀ z ∈ closedBall s₀ R, ‖f z‖ ≤ ‖f s₀‖ * Real.exp M)
    (hzeros : ∀ ρ ∈ ball s₀ R, f ρ = 0 → ρ.re ≤ s₀.re) :
    -(deriv f s₀ / f s₀).re ≤ 2 * M / R ∧
    ∀ ρ₀ ∈ ball s₀ (R / 3), f ρ₀ = 0 →
      -(deriv f s₀ / f s₀).re ≤ 2 * M / R - (8 / 9 : ℝ) * (1 / (s₀ - ρ₀)).re := by
  -- Shift to center 0: f₀(z) = f(s₀ + z)
  let f₀ : ℂ → ℂ := fun z => f (s₀ + z)
  have hf₀_an : AnalyticOnNhd ℂ f₀ (closedBall 0 R) := by
    intro z hz
    have h1 : s₀ + z ∈ closedBall s₀ R := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      rwa [mem_closedBall, dist_zero_right] at hz
    exact (hf (s₀ + z) h1).comp (analyticAt_const.add analyticAt_id)
  have hf₀_0 : f₀ 0 ≠ 0 := by simpa [f₀] using hf0
  have hf₀_ne_top : ∀ z : closedBall (0 : ℂ) R, meromorphicOrderAt f₀ z ≠ ⊤ := by
    intro ⟨z, hz⟩ htop
    have hne : f₀ =ᶠ[𝓝[≠] z] 0 := meromorphicOrderAt_eq_top_iff.mp htop
    have hz0 : f₀ z = 0 := by
      have ht1 : Tendsto f₀ (𝓝[≠] z) (𝓝 (f₀ z)) :=
        (hf₀_an z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto f₀ (𝓝[≠] z) (𝓝 0) :=
        tendsto_const_nhds.congr' hne.symm
      exact tendsto_nhds_unique ht1 ht2
    have hev : f₀ =ᶠ[𝓝 z] 0 := by
      rw [eventuallyEq_iff_exists_mem] at hne ⊢
      obtain ⟨U, hU, hUeq⟩ := hne
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hVopen, hzV, hVU⟩ := hU
      refine ⟨V, hVopen.mem_nhds hzV, fun w hw => ?_⟩
      by_cases hwz : w = z
      · rw [hwz, hz0]; rfl
      · exact hUeq (hVU ⟨hw, hwz⟩)
    have h0eq : f₀ 0 = 0 :=
      hf₀_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall 0 R).isPreconnected
        hz hev (mem_closedBall_self hR.le)
    exact hf₀_0 h0eq
  obtain ⟨g, D⟩ := hf₀_an.meromorphicOn.exists_canonicalDecomp hf₀_ne_top
  -- Divisor of f₀ on ball 0 R is nonnegative
  let divF := MeromorphicOn.divisor f₀ (ball 0 R)
  have hf₀_mer_ball : MeromorphicOn f₀ (ball 0 R) :=
    fun x hx => (hf₀_an x (ball_subset_closedBall hx)).meromorphicAt
  have hdiv_nonneg : ∀ u : ℂ, 0 ≤ divF u := by
    intro u
    by_cases hu : u ∈ ball (0 : ℂ) R
    · rw [MeromorphicOn.divisor_apply hf₀_mer_ball hu]
      have h1 := (hf₀_an u (ball_subset_closedBall hu)).meromorphicOrderAt_nonneg
      cases h : meromorphicOrderAt f₀ u with
      | top => simp
      | coe k =>
        rw [h] at h1
        change (0 : ℤ) ≤ k
        exact_mod_cast h1
    · simp [divF, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hdiv_0 : divF 0 = 0 := by
    rw [MeromorphicOn.divisor_apply hf₀_mer_ball (mem_ball_self hR)]
    have h1 := (hf₀_an 0 (mem_closedBall_self hR.le)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hf₀_0
    simp [h1]
  have hsupp_fin : divF.support.Finite :=
    hf₀_an.meromorphicOn.divisor_ball_support_finite
  let S : Finset ℂ := hsupp_fin.toFinset
  have hS_mem : ∀ u ∈ S, u ∈ ball (0 : ℂ) R ∧ u ≠ 0 ∧ 0 < divF u := by
    intro u hu
    have hus : u ∈ divF.support := hsupp_fin.mem_toFinset.mp hu
    have hne0 : divF u ≠ 0 := Function.mem_support.mp hus
    have hball : u ∈ ball (0 : ℂ) R := divF.supportWithinDomain hus
    have hu0 : u ≠ 0 := fun h => hne0 (h ▸ hdiv_0)
    have hpos : 0 < divF u := lt_of_le_of_ne (hdiv_nonneg u) hne0.symm
    exact ⟨hball, hu0, hpos⟩
  -- Define finite Blaschke product B
  let b : ℂ → ℂ → ℂ := fun u z => (R : ℂ) * (z - u) / ((R : ℂ) ^ 2 - conj u * z)
  let B : ℂ → ℂ := fun z => ∏ u ∈ S, (b u z) ^ (divF u).toNat
  -- g is analytic on closedBall 0 R
  have hg_an : AnalyticOnNhd ℂ g (closedBall 0 R) := by
    intro x hx
    have hnf := D.meromorphicNFOn hx
    have hord : 0 ≤ meromorphicOrderAt g x := by
      have hd := D.divisor_eq_divisor hR (x := x)
      rw [MeromorphicOn.divisor_apply D.meromorphicNFOn.meromorphicOn hx] at hd
      have hge0 : 0 ≤ MeromorphicOn.divisor f₀ (sphere 0 R) x := by
        by_cases hxs : x ∈ sphere (0 : ℂ) R
        · rw [MeromorphicOn.divisor_apply (fun y hy => (hf₀_an y (sphere_subset_closedBall hy)).meromorphicAt) hxs]
          have h1 := (hf₀_an x (sphere_subset_closedBall hxs)).meromorphicOrderAt_nonneg
          cases h : meromorphicOrderAt f₀ x with
          | top => simp
          | coe k =>
            rw [h] at h1
            change (0 : ℤ) ≤ k
            exact_mod_cast h1
        · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hxs]
      cases h : meromorphicOrderAt g x with
      | top => exact le_top
      | coe k =>
        rw [h] at hd
        change k = MeromorphicOn.divisor f₀ (sphere 0 R) x at hd
        have : (0 : ℤ) ≤ k := by linarith
        exact_mod_cast this
    rcases hnf with hzero | ⟨n, g₁, hg₁_an, hg₁_ne, hgeq⟩
    · exact analyticAt_const.congr hzero.symm
    · have hn0 : 0 ≤ n := by
        have hmo : meromorphicOrderAt g x = (n : WithTop ℤ) :=
          (meromorphicOrderAt_eq_int_iff (D.meromorphicNFOn.meromorphicOn x hx)).mpr
            ⟨g₁, hg₁_an, hg₁_ne, hgeq.filter_mono nhdsWithin_le_nhds⟩
        rw [hmo] at hord
        exact_mod_cast hord
      have htoNat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
      have han : AnalyticAt ℂ (fun w => (w - x) ^ n.toNat * g₁ w) x :=
        ((analyticAt_id.sub analyticAt_const).pow n.toNat).mul hg₁_an
      refine han.congr (hgeq.mono fun w hw => ?_)
      rw [hw]
      simp only [Pi.smul_apply', Pi.pow_apply, smul_eq_mul]
      rw [← htoNat, zpow_natCast]
      simp only [Int.toNat_natCast]
  -- B is analytic on closedBall 0 R
  have hB_an : AnalyticOnNhd ℂ B (closedBall 0 R) := by
    intro z hz
    have hfac : ∀ u ∈ S, AnalyticAt ℂ (fun w => (b u w) ^ (divF u).toNat) z := fun u hu => by
      have hball := (hS_mem u hu).1
      have hden := blaschke_den_ne_zero hR hball hz
      exact ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hden).pow _
    have hprod_an : ∀ T : Finset ℂ, (∀ u ∈ T, AnalyticAt ℂ (fun w => (b u w) ^ (divF u).toNat) z) →
        AnalyticAt ℂ (fun w => ∏ u ∈ T, (b u w) ^ (divF u).toNat) z := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simpa using analyticAt_const
      | insert a s ha ih =>
        intro hT
        have h1 := hT a (Finset.mem_insert_self a s)
        have h2 := ih (fun u hu => hT u (Finset.mem_insert_of_mem hu))
        have heq : (fun w => ∏ u ∈ insert a s, (b u w) ^ (divF u).toNat) =
            fun w => (b a w) ^ (divF a).toNat * ∏ u ∈ s, (b u w) ^ (divF u).toNat := by
          ext w; exact Finset.prod_insert ha
        rw [heq]
        exact h1.mul h2
    exact hprod_an S hfac
  -- f₀ z = B z * g z everywhere on closedBall 0 R
  have hf₀_eq : ∀ z ∈ closedBall (0 : ℂ) R, f₀ z = B z * g z := by
    have hev_cod : f₀ =ᶠ[codiscreteWithin (closedBall 0 R)] fun z => B z * g z := by
      filter_upwards [D.eventuallyEq,
        codiscreteWithin_mono (Set.subset_univ (closedBall (0 : ℂ) R)) hsupp_fin.compl_mem_codiscrete] with z hz hznS
      rw [hz]
      simp only [Pi.smul_apply', smul_eq_mul]
      congr 1
      have hmulsupp : Function.mulSupport (fun u => Complex.canonicalFactor R u ^ (-divF u)) ⊆
          divF.support := by
        intro u hu
        simp only [Function.mem_mulSupport, Function.mem_support] at hu ⊢
        intro h0; exact hu (by simp [h0])
      change (∏ᶠ u, Complex.canonicalFactor R u ^ (-divF u)) z = B z
      rw [finprod_eq_prod_of_mulSupport_subset_of_finite _ hmulsupp hsupp_fin]
      simp only [Finset.prod_apply, Pi.pow_apply]
      refine Finset.prod_congr rfl fun u hu => ?_
      have ⟨_, _, hpos⟩ := hS_mem u hu
      have htoNat : (divF u).toNat = divF u := Int.toNat_of_nonneg hpos.le
      rw [← htoNat, zpow_neg, zpow_natCast, ← inv_pow]
      congr 1
      simp only [Complex.canonicalFactor_apply, b, inv_div]
    intro z hz
    have hperf : Preperfect (closedBall (0 : ℂ) R) := by
      rw [← closure_ball 0 hR.ne']
      exact isOpen_ball.perfect_closure.2
    have hne : f₀ =ᶠ[𝓝[≠] z] fun w => B w * g w :=
      MeromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
        (hf₀_an z hz).meromorphicAt ((hB_an z hz).mul (hg_an z hz)).meromorphicAt hz hperf hev_cod
    have ht1 : Tendsto f₀ (𝓝[≠] z) (𝓝 (f₀ z)) :=
      (hf₀_an z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto f₀ (𝓝[≠] z) (𝓝 (B z * g z)) :=
      ((hB_an z hz).continuousAt.mul (hg_an z hz).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        |>.congr' hne.symm
    exact tendsto_nhds_unique ht1 ht2
  -- On sphere 0 R, ‖B z‖ = 1, so ‖g z‖ = ‖f₀ z‖ ≤ ‖f s₀‖ * exp M
  have hg_sphere : ∀ z ∈ sphere (0 : ℂ) R, ‖g z‖ ≤ ‖f s₀‖ * Real.exp M := by
    intro z hz
    have hBz : ‖B z‖ = 1 := by
      simp only [B, norm_prod, norm_pow]
      refine Finset.prod_eq_one fun u hu => ?_
      rw [blaschke_factor_norm_sphere hR (hS_mem u hu).1 hz, one_pow]
    have hfeq := hf₀_eq z (sphere_subset_closedBall hz)
    have hn : ‖f₀ z‖ = ‖g z‖ := by rw [hfeq, norm_mul, hBz, one_mul]
    rw [← hn]
    have hmem : s₀ + z ∈ closedBall s₀ R := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      rw [mem_sphere, dist_zero_right] at hz
      exact hz.le
    exact hbound (s₀ + z) hmem
  -- Maximum modulus principle: ‖g z‖ ≤ ‖f s₀‖ * exp M on closedBall 0 R
  have hg_bound : ∀ z ∈ closedBall (0 : ℂ) R, ‖g z‖ ≤ ‖f s₀‖ * Real.exp M := by
    intro z hz
    have hdiff : DiffContOnCl ℂ g (ball 0 R) :=
      (hg_an.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
    have hfr : ∀ w ∈ frontier (ball (0 : ℂ) R), ‖g w‖ ≤ ‖f s₀‖ * Real.exp M := by
      intro w hw
      rw [frontier_ball 0 hR.ne'] at hw
      exact hg_sphere w hw
    have hzcl : z ∈ closure (ball (0 : ℂ) R) := by rwa [closure_ball 0 hR.ne']
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfr hzcl
  -- At z = 0: ‖B 0‖ ≤ 1, so ‖f s₀‖ ≤ ‖g 0‖
  have hB0_le : ‖B 0‖ ≤ 1 := by
    simp only [B, norm_prod, norm_pow]
    refine Finset.prod_le_one (fun u _ => by positivity) fun u hu => ?_
    have hball := (hS_mem u hu).1
    rw [mem_ball, dist_zero_right] at hball
    have hb0 : ‖b u 0‖ = ‖u‖ / R := by
      simp only [b, zero_sub, mul_zero, sub_zero, norm_div, norm_mul, norm_neg, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hR.le]
      field_simp [hR.ne']
    rw [hb0]
    exact pow_le_one₀ (by positivity) ((div_le_one hR).mpr hball.le)
  have hg0_ne : g 0 ≠ 0 := D.ne_zero 0 (mem_ball_self hR)
  have hf0_le_g0 : ‖f s₀‖ ≤ ‖g 0‖ := by
    have h1 := hf₀_eq 0 (mem_closedBall_self hR.le)
    have h2 : ‖f s₀‖ = ‖B 0‖ * ‖g 0‖ := by simpa [f₀, norm_mul] using congr_arg norm h1
    nlinarith [norm_nonneg (g 0)]
  -- Apply holomorphic log + Borel–Carathéodory to z ↦ g z / g 0 on ball 0 R
  let h : ℂ → ℂ := fun z => g z / g 0
  have hh_diff : DifferentiableOn ℂ h (ball 0 R) :=
    (hg_an.differentiableOn.mono ball_subset_closedBall).div_const (g 0)
  have hh_ne : ∀ z ∈ ball (0 : ℂ) R, h z ≠ 0 := fun z hz =>
    div_ne_zero (D.ne_zero z hz) hg0_ne
  have hh_0 : h 0 = 1 := div_self hg0_ne
  obtain ⟨F, hF_diff, hF0, hF_exp, hF_deriv⟩ := exists_holo_log_on_ball hR hh_diff hh_ne hh_0
  have hF_re : ∀ z ∈ ball (0 : ℂ) R, (F z).re ≤ M := by
    intro z hz
    have h1 : Real.exp (F z).re = ‖h z‖ := by
      rw [← Complex.norm_exp, hF_exp z hz]
    have h2 : ‖h z‖ ≤ Real.exp M := by
      simp only [h, norm_div]
      rw [div_le_iff₀ (norm_pos_iff.mpr hg0_ne)]
      calc ‖g z‖ ≤ ‖f s₀‖ * Real.exp M := hg_bound z (ball_subset_closedBall hz)
        _ ≤ ‖g 0‖ * Real.exp M := mul_le_mul_of_nonneg_right hf0_le_g0 (Real.exp_pos M).le
        _ = Real.exp M * ‖g 0‖ := mul_comm _ _
    rw [← h1] at h2
    exact Real.exp_le_exp.mp h2
  have hbc : ‖deriv F 0‖ ≤ 2 * M / R :=
    borel_caratheodory_center hR hM hF_diff hF0 hF_re
  have hdF0 : deriv F 0 = deriv g 0 / g 0 := by
    rw [hF_deriv 0 (mem_ball_self hR)]
    have hhd : deriv h 0 = deriv g 0 / g 0 := by
      have := ((hg_an 0 (mem_closedBall_self hR.le)).differentiableAt.hasDerivAt.div_const (g 0)).deriv
      exact this
    rw [hhd, hh_0, div_one]
  have hdg0_bound : ‖deriv g 0 / g 0‖ ≤ 2 * M / R := by rwa [← hdF0]
  -- Compute deriv f s₀ / f s₀ = deriv g 0 / g 0 + ∑ u ∈ S, (divF u).toNat * (-(1/u) + conj u / R^2)
  have hB_deriv : HasDerivAt B (B 0 * ∑ u ∈ S, ((divF u).toNat : ℂ) * (-(1 / u) + conj u / (R : ℂ) ^ 2)) 0 := by
    refine hasDerivAt_finset_prod_logderiv S (fun u z => (b u z) ^ (divF u).toNat)
      (fun u => ((divF u).toNat : ℂ) * (-(1 / u) + conj u / (R : ℂ) ^ 2)) fun u hu => ?_
    have ⟨hball, hu0, hpos⟩ := hS_mem u hu
    have hb_d := blaschke_logderiv_zero hR hball hu0
    have hpow := hb_d.fun_pow (divF u).toNat
    have hnat_pos : 0 < (divF u).toNat := Int.lt_toNat.mpr hpos
    refine hpow.congr_deriv ?_
    have hpow_eq : b u 0 ^ (divF u).toNat = b u 0 ^ ((divF u).toNat - 1) * b u 0 := by
      rw [← pow_succ, Nat.sub_add_cancel hnat_pos]
    rw [hpow_eq]
    ring
  have hf₀_deriv : HasDerivAt f₀ (deriv B 0 * g 0 + B 0 * deriv g 0) 0 := by
    have heq_nhds : f₀ =ᶠ[𝓝 (0 : ℂ)] fun z => B z * g z := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) hR] with z hz
      exact hf₀_eq z hz
    have hmul := hB_deriv.fun_mul (hg_an 0 (mem_closedBall_self hR.le)).differentiableAt.hasDerivAt
    rw [hB_deriv.deriv]
    exact hmul.congr_of_eventuallyEq heq_nhds
  have hlogderiv : deriv f s₀ / f s₀ =
      deriv g 0 / g 0 + ∑ u ∈ S, ((divF u).toNat : ℂ) * (-(1 / u) + conj u / (R : ℂ) ^ 2) := by
    have hfs₀_d : deriv f s₀ = deriv f₀ 0 := by
      have h1 : HasDerivAt f₀ (deriv f s₀) 0 := by
        have hfat : HasDerivAt f (deriv f (s₀ + 0)) (s₀ + 0) := by
          rw [add_zero]; exact (hf s₀ (mem_closedBall_self hR.le)).differentiableAt.hasDerivAt
        have hcomp := hfat.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add s₀)
        exact hcomp.congr_deriv (by simp [add_zero])
      exact h1.deriv.symm
    have hB0_ne : B 0 ≠ 0 := by
      intro h0
      have h1 := hf₀_eq 0 (mem_closedBall_self hR.le)
      rw [h0, zero_mul] at h1
      exact hf₀_0 h1
    rw [hfs₀_d, hf₀_deriv.deriv, hB_deriv.deriv]
    have hfeq0 : f s₀ = B 0 * g 0 := by simpa [f₀] using hf₀_eq 0 (mem_closedBall_self hR.le)
    rw [hfeq0]
    field_simp [hB0_ne, hg0_ne]
    ring
  -- Real part of each Blaschke term is nonnegative!
  have hterm_re : ∀ u ∈ S,
      (((divF u).toNat : ℂ) * (-(1 / u) + conj u / (R : ℂ) ^ 2)).re =
      ((divF u).toNat : ℝ) * (-u).re * (1 / ‖u‖ ^ 2 - 1 / R ^ 2) := by
    intro u hu
    have ⟨_, hu0, _⟩ := hS_mem u hu
    have h1 : (-(1 / u)).re = (-u).re / ‖u‖ ^ 2 := by
      rw [neg_re, one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, neg_re, neg_div]
    have h2 : (conj u / (R : ℂ) ^ 2).re = -(-u).re / R ^ 2 := by
      have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hR2, Complex.div_ofReal_re, Complex.conj_re, neg_re, neg_neg]
    have hnat : ((divF u).toNat : ℂ) = (((divF u).toNat : ℝ) : ℂ) := by push_cast; rfl
    rw [hnat, Complex.re_ofReal_mul, add_re, h1, h2]
    ring
  have hterm_nonneg : ∀ u ∈ S,
      0 ≤ (((divF u).toNat : ℂ) * (-(1 / u) + conj u / (R : ℂ) ^ 2)).re := by
    intro u hu
    rw [hterm_re u hu]
    have ⟨hball, hu0, hpos⟩ := hS_mem u hu
    have hu_norm : ‖u‖ < R := by rwa [mem_ball, dist_zero_right] at hball
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hinv_ge : 0 ≤ 1 / ‖u‖ ^ 2 - 1 / R ^ 2 := by
      have : ‖u‖ ^ 2 < R ^ 2 := sq_lt_sq' (by linarith) hu_norm
      have : 1 / R ^ 2 ≤ 1 / ‖u‖ ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hu_pos) this.le
      linarith
    have hre_ge : 0 ≤ (-u).re := by
      -- f₀ u = 0 since divF u > 0
      have hfu0 : f₀ u = 0 := by
        by_contra hne
        have hord := (hf₀_an u (ball_subset_closedBall hball)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne
        have hdiv0 : divF u = 0 := by
          rw [MeromorphicOn.divisor_apply hf₀_mer_ball hball, hord]
          simp
        linarith
      have hs₀u : s₀ + u ∈ ball s₀ R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hu_norm
      have hle := hzeros (s₀ + u) hs₀u hfu0
      simp only [add_re, neg_re] at hle ⊢
      linarith
    positivity
  have hre_main : -(deriv f s₀ / f s₀).re =
      -(deriv g 0 / g 0).re - ∑ u ∈ S, (((divF u).toNat : ℂ) * (-(1 / u) + conj u / (R : ℂ) ^ 2)).re := by
    rw [hlogderiv, add_re, Complex.re_sum]
    ring
  have hg_re_le : -(deriv g 0 / g 0).re ≤ 2 * M / R := by
    calc -(deriv g 0 / g 0).re ≤ |-(deriv g 0 / g 0).re| := le_abs_self _
      _ = |(deriv g 0 / g 0).re| := abs_neg _
      _ ≤ ‖deriv g 0 / g 0‖ := Complex.abs_re_le_norm _
      _ ≤ 2 * M / R := hdg0_bound
  constructor
  · rw [hre_main]
    have hsum_nn : 0 ≤ ∑ u ∈ S, (((divF u).toNat : ℂ) * (-(1 / u) + conj u / (R : ℂ) ^ 2)).re :=
      Finset.sum_nonneg hterm_nonneg
    linarith
  · intro ρ₀ hρ₀ hfρ₀
    let u₀ : ℂ := ρ₀ - s₀
    have hu₀_ball3 : ‖u₀‖ < R / 3 := by
      simpa [u₀, mem_ball, dist_eq_norm] using hρ₀
    have hu₀_ball : u₀ ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right]; linarith
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      have : ρ₀ = s₀ := sub_eq_zero.mp h0
      exact hf0 (this ▸ hfρ₀)
    have hfu₀ : f₀ u₀ = 0 := by simpa [f₀, u₀] using hfρ₀
    have hdiv_u₀_pos : 0 < divF u₀ := by
      rw [MeromorphicOn.divisor_apply hf₀_mer_ball hu₀_ball]
      have hne_top := hf₀_ne_top ⟨u₀, ball_subset_closedBall hu₀_ball⟩
      have hord_pos : 0 < meromorphicOrderAt f₀ u₀ := by
        have hge := (hf₀_an u₀ (ball_subset_closedBall hu₀_ball)).meromorphicOrderAt_nonneg
        have hne0 : meromorphicOrderAt f₀ u₀ ≠ 0 := fun h0 =>
          ((hf₀_an u₀ (ball_subset_closedBall hu₀_ball)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp h0) hfu₀
        exact lt_of_le_of_ne hge hne0.symm
      cases h : meromorphicOrderAt f₀ u₀ with
      | top => exact absurd h hne_top
      | coe k =>
        rw [h] at hord_pos
        change (0 : ℤ) < k
        exact_mod_cast hord_pos
    have hu₀_mem : u₀ ∈ S := hsupp_fin.mem_toFinset.mpr (Function.mem_support.mpr hdiv_u₀_pos.ne')
    have hsingle : (((divF u₀).toNat : ℂ) * (-(1 / u₀) + conj u₀ / (R : ℂ) ^ 2)).re ≤
        ∑ u ∈ S, (((divF u).toNat : ℂ) * (-(1 / u) + conj u / (R : ℂ) ^ 2)).re :=
      Finset.single_le_sum hterm_nonneg hu₀_mem
    have hterm_u₀_ge : (8 / 9 : ℝ) * (1 / (s₀ - ρ₀)).re ≤
        (((divF u₀).toNat : ℂ) * (-(1 / u₀) + conj u₀ / (R : ℂ) ^ 2)).re := by
      rw [hterm_re u₀ hu₀_mem]
      have hnat1 : (1 : ℝ) ≤ ((divF u₀).toNat : ℝ) := by
        exact_mod_cast Int.lt_toNat.mpr hdiv_u₀_pos
      have hre_ge : 0 ≤ (-u₀).re := by
        have hle := hzeros ρ₀ (by rw [mem_ball, dist_eq_norm]; exact lt_trans hu₀_ball3 (by linarith)) hfρ₀
        simp only [u₀, neg_sub, sub_re] at hle ⊢; linarith
      have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
      have hinv89 : (8 / 9 : ℝ) / ‖u₀‖ ^ 2 ≤ 1 / ‖u₀‖ ^ 2 - 1 / R ^ 2 := by
        have hsq : 9 * ‖u₀‖ ^ 2 ≤ R ^ 2 := by nlinarith
        have h1 : 1 / R ^ 2 ≤ 1 / (9 * ‖u₀‖ ^ 2) :=
          one_div_le_one_div_of_le (by positivity) hsq
        have h2 : 1 / ‖u₀‖ ^ 2 - 1 / (9 * ‖u₀‖ ^ 2) = (8 / 9 : ℝ) / ‖u₀‖ ^ 2 := by
          field_simp [hu₀_pos.ne']; ring
        linarith
      have hreq : (1 / (s₀ - ρ₀)).re = (-u₀).re / ‖u₀‖ ^ 2 := by
        have : s₀ - ρ₀ = -u₀ := by simp [u₀]
        rw [this, one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, norm_neg]
      rw [hreq]
      calc (8 / 9 : ℝ) * ((-u₀).re / ‖u₀‖ ^ 2)
          = 1 * (-u₀).re * ((8 / 9 : ℝ) / ‖u₀‖ ^ 2) := by ring
        _ ≤ ((divF u₀).toNat : ℝ) * (-u₀).re * (1 / ‖u₀‖ ^ 2 - 1 / R ^ 2) := by
            have h1 : 1 * (-u₀).re ≤ ((divF u₀).toNat : ℝ) * (-u₀).re :=
              mul_le_mul_of_nonneg_right hnat1 hre_ge
            exact mul_le_mul h1 hinv89 (by positivity) (by positivity)
    rw [hre_main]
    linarith

/-! ### Section 4: Zeta 3-4-1, Entire Factor, Compactness, and Richert → VK Zero-Free Region -/

private noncomputable def zetaFactor (s : ℂ) : ℂ :=
  if s = 1 then 1 else (s - 1) * riemannZeta s

private lemma differentiable_zetaFactor : Differentiable ℂ zetaFactor := by
  have hdiff_ne : DifferentiableOn ℂ zetaFactor ({1}ᶜ) := by
    intro s hs
    have hs1 : s ≠ 1 := Set.mem_compl_singleton_iff.mp hs
    have h1 : DifferentiableAt ℂ (fun w => (w - 1) * riemannZeta w) s :=
      ((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hs1))
    have hev : zetaFactor =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs] with w hw
      simp [zetaFactor, Set.mem_compl_singleton_iff.mp hw]
    exact (h1.congr_of_eventuallyEq hev).differentiableWithinAt
  have hcont1 : ContinuousAt zetaFactor 1 := by
    have hres : Tendsto zetaFactor (𝓝[≠] 1) (𝓝 (zetaFactor 1)) := by
      have h1 : zetaFactor 1 = 1 := by simp [zetaFactor]
      rw [h1]
      refine riemannZeta_residue_one.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs1 : s ≠ 1 := Set.mem_compl_singleton_iff.mp hs
      simp [zetaFactor, hs1]
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hres' := (Metric.tendsto_nhds.mp hres) ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hres'
    obtain ⟨δ, hδ, hball⟩ := hres'
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun s hs => ?_⟩
    by_cases hs1 : s = 1
    · simp [hs1, hε]
    · exact hball hs (Set.mem_compl_singleton_iff.mpr hs1)
  intro s
  by_cases hs : s = 1
  · subst hs
    have hdiff_univ : DifferentiableOn ℂ zetaFactor (Set.univ \ {1}) := by
      simpa [Set.compl_eq_univ_sdiff] using hdiff_ne
    have h1 := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (s := Set.univ) (c := (1 : ℂ)) (f := zetaFactor) Filter.univ_mem).mp
      ⟨hdiff_univ, hcont1⟩
    exact h1.differentiableAt Filter.univ_mem
  · exact hdiff_ne.differentiableAt (isOpen_compl_singleton.mem_nhds hs)

private lemma zetaFactor_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : zetaFactor s ≠ 0 := by
  by_cases h1 : s = 1
  · simp [zetaFactor, h1]
  · simp only [zetaFactor, if_neg h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs)

private lemma neg_logderiv_zetaFactor_eq {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    -deriv zetaFactor s / zetaFactor s =
      -deriv riemannZeta s / riemannZeta s - 1 / (s - 1) := by
  have hev : zetaFactor =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hs1)] with w hw
    simp [zetaFactor, Set.mem_compl_singleton_iff.mp hw]
  have hd : HasDerivAt zetaFactor (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s := by
    have h1 := ((hasDerivAt_id s).sub_const 1).fun_mul (differentiableAt_riemannZeta hs1).hasDerivAt
    exact h1.congr_of_eventuallyEq hev
  rw [hd.deriv]
  simp only [zetaFactor, if_neg hs1, one_mul]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hs1', hz]
  ring

private lemma three_four_one_zeta {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (1 + (δ : ℂ)) / riemannZeta (1 + (δ : ℂ))).re +
        4 * (-deriv riemannZeta (1 + (δ : ℂ) + Complex.I * (τ : ℂ)) /
              riemannZeta (1 + (δ : ℂ) + Complex.I * (τ : ℂ))).re +
        (-deriv riemannZeta (1 + (δ : ℂ) + Complex.I * ((2 * τ : ℝ) : ℂ)) /
          riemannZeta (1 + (δ : ℂ) + Complex.I * ((2 * τ : ℝ) : ℂ))).re := by
  have hre0 : 1 < (1 + (δ : ℂ)).re := by simp [hδ]
  have hre1 : 1 < (1 + (δ : ℂ) + Complex.I * (τ : ℂ)).re := by simp [hδ]
  have hre2 : 1 < (1 + (δ : ℂ) + Complex.I * ((2 * τ : ℝ) : ℂ)).re := by simp [hδ]
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre0,
      ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre1,
      ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre2]
  have hs0 : Summable (LSeries.term (fun n => (Λ n : ℂ)) (1 + (δ : ℂ))) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre0
  have hs1 : Summable (LSeries.term (fun n => (Λ n : ℂ)) (1 + (δ : ℂ) + Complex.I * (τ : ℂ))) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre1
  have hs2 : Summable (LSeries.term (fun n => (Λ n : ℂ)) (1 + (δ : ℂ) + Complex.I * ((2 * τ : ℝ) : ℂ))) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre2
  have hs0r : Summable (fun n => (LSeries.term (fun n => (Λ n : ℂ)) (1 + (δ : ℂ)) n).re) :=
    Complex.reCLM.summable hs0
  have hs1r : Summable (fun n => (LSeries.term (fun n => (Λ n : ℂ)) (1 + (δ : ℂ) + Complex.I * (τ : ℂ)) n).re) :=
    Complex.reCLM.summable hs1
  have hs2r : Summable (fun n => (LSeries.term (fun n => (Λ n : ℂ)) (1 + (δ : ℂ) + Complex.I * ((2 * τ : ℝ) : ℂ)) n).re) :=
    Complex.reCLM.summable hs2
  unfold LSeries
  rw [Complex.re_tsum hs0, Complex.re_tsum hs1, Complex.re_tsum hs2,
      ← tsum_mul_left, ← tsum_mul_left,
      ← (hs0r.mul_left 3).tsum_add (hs1r.mul_left 4),
      ← ((hs0r.mul_left 3).add (hs1r.mul_left 4)).tsum_add hs2r]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp only [LSeries.term, if_neg hn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hterm : ∀ t : ℝ,
        ((Λ n : ℂ) / (n : ℂ) ^ (1 + (δ : ℂ) + Complex.I * (t : ℂ))).re =
        Λ n * (n : ℝ) ^ (-(1 + δ)) * Real.cos (t * Real.log (n : ℝ)) := by
      intro t
      have hdiv : (Λ n : ℂ) / (n : ℂ) ^ (1 + (δ : ℂ) + Complex.I * (t : ℂ)) =
          ((Λ n * (n : ℝ) ^ (-(1 + δ)) : ℝ) : ℂ) *
            Complex.exp (((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        rw [div_eq_mul_inv, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
        rw [Real.rpow_def_of_pos hn_pos, Complex.ofReal_mul, Complex.ofReal_exp,
            Complex.ofReal_mul, Complex.ofReal_log hn_pos.le]
        rw [mul_assoc, ← Complex.exp_add]
        congr 1; congr 1
        push_cast; ring
      rw [hdiv, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have h0 : ((Λ n : ℂ) / (n : ℂ) ^ (1 + (δ : ℂ))).re = Λ n * (n : ℝ) ^ (-(1 + δ)) := by
      have := hterm 0
      simpa using this
    rw [h0, hterm τ, hterm (2 * τ)]
    have hcos : 3 + 4 * Real.cos (τ * Real.log (n : ℝ)) + Real.cos (2 * τ * Real.log (n : ℝ)) =
        2 * (1 + Real.cos (τ * Real.log (n : ℝ))) ^ 2 := by
      have h2 : 2 * τ * Real.log (n : ℝ) = 2 * (τ * Real.log (n : ℝ)) := by ring
      rw [h2, Real.cos_two_mul]
      ring
    have hfac : 3 * (Λ n * (n : ℝ) ^ (-(1 + δ))) +
        4 * (Λ n * (n : ℝ) ^ (-(1 + δ)) * Real.cos (τ * Real.log (n : ℝ))) +
        Λ n * (n : ℝ) ^ (-(1 + δ)) * Real.cos (2 * τ * Real.log (n : ℝ)) =
        Λ n * (n : ℝ) ^ (-(1 + δ)) *
          (3 + 4 * Real.cos (τ * Real.log (n : ℝ)) + Real.cos (2 * τ * Real.log (n : ℝ))) := by ring
    rw [hfac, hcos]
    have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    positivity

private lemma norm_neg_logderiv_zeta_le_real {σ τ : ℝ} (hσ : 1 < σ) :
    ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) /
        riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ))‖ ≤
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re := by
  have hre1 : 1 < ((σ : ℂ) + Complex.I * (τ : ℂ)).re := by simp [hσ]
  have hre0 : 1 < ((σ : ℂ)).re := by simp [hσ]
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre1,
      ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre0]
  have hs1 : Summable (LSeries.term (fun n => (Λ n : ℂ)) ((σ : ℂ) + Complex.I * (τ : ℂ))) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre1
  have hs0 : Summable (LSeries.term (fun n => (Λ n : ℂ)) (σ : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre0
  unfold LSeries
  rw [Complex.re_tsum hs0]
  calc ‖∑' n : ℕ, LSeries.term (fun n => (Λ n : ℂ)) ((σ : ℂ) + Complex.I * (τ : ℂ)) n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) ((σ : ℂ) + Complex.I * (τ : ℂ)) n‖ :=
        norm_tsum_le_tsum_norm hs1.norm
    _ = ∑' n : ℕ, (LSeries.term (fun n => (Λ n : ℂ)) (σ : ℂ) n).re := by
        refine tsum_congr fun n => ?_
        by_cases hn : n = 0
        · simp [LSeries.term, hn]
        · simp only [LSeries.term, if_neg hn, norm_div]
          have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
          have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
          have hnp1 : ‖(n : ℂ) ^ ((σ : ℂ) + Complex.I * (τ : ℂ))‖ = (n : ℝ) ^ σ := by
            rw [Complex.norm_natCast_cpow_of_pos hn_pos]; simp
          have hnp0 : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
            rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp
          rw [hnp1, hnp0, Complex.norm_real, Real.norm_of_nonneg hΛ, Complex.div_ofReal_re,
              Complex.ofReal_re]

private lemma log_le_rpow_div (y α : ℝ) (hy : 1 ≤ y) (hα : 0 < α) :
    Real.log y ≤ y ^ α / α := by
  have hy0 : 0 < y := by linarith
  have h1 : α * Real.log y = Real.log (y ^ α) := (Real.log_rpow hy0 α).symm
  have h2 : Real.log (y ^ α) ≤ y ^ α := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 α)).trans (by linarith)
  rw [le_div_iff₀ hα, mul_comm]
  linarith

/-- Compactness zero-free strip for `zetaFactor` on `|τ| ≤ T₀`. -/
private lemma zetaFactor_compact_zfr (T₀ : ℝ) (hT₀ : 0 ≤ T₀) :
    ∃ δ₀ A₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ 0 < A₀ ∧
      ∀ σ τ : ℝ, |τ| ≤ T₀ → 1 - δ₀ ≤ σ → σ ≤ 2 →
        zetaFactor ((σ : ℂ) + Complex.I * (τ : ℂ)) ≠ 0 ∧
        ‖-deriv zetaFactor ((σ : ℂ) + Complex.I * (τ : ℂ)) /
          zetaFactor ((σ : ℂ) + Complex.I * (τ : ℂ))‖ ≤ A₀ := by
  let g : ℂ → ℂ := fun s => -deriv zetaFactor s / zetaFactor s
  have hg_diff_of_ne : ∀ s : ℂ, zetaFactor s ≠ 0 → DifferentiableAt ℂ g s := by
    intro s hs
    have hd1 : DifferentiableAt ℂ (deriv zetaFactor) s :=
      (differentiable_zetaFactor.differentiableOn.deriv isOpen_univ s (Set.mem_univ s)).differentiableAt
        Filter.univ_mem
    exact hd1.neg.div (differentiable_zetaFactor s) hs
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
  have hφ_cont : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  let K : Set ℂ := φ '' (Set.Icc 1 2 ×ˢ Set.Icc (-T₀) T₀)
  have hK_comp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hφ_cont
  let U : Set ℂ := {z | zetaFactor z ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage differentiable_zetaFactor.continuous
  have hKU : K ⊆ U := by
    rintro z ⟨⟨a, b⟩, ⟨⟨ha1, _⟩, _⟩, rfl⟩
    exact zetaFactor_ne_zero_of_one_le_re (by simp [φ, ha1])
  obtain ⟨δ₁, hδ₁_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hU_open hKU
  set δ₀ : ℝ := min (1 / 4) (δ₁ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_left _ _
  let K' : Set ℂ := φ '' (Set.Icc (1 - δ₀) 2 ×ˢ Set.Icc (-T₀) T₀)
  have hK'_comp : IsCompact K' := (isCompact_Icc.prod isCompact_Icc).image hφ_cont
  have hK'_sub : K' ⊆ U := by
    rintro z ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, hb⟩, rfl⟩
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨φ (max 1 a, b), ⟨⟨max 1 a, b⟩, ⟨⟨le_max_left _ _, max_le (by norm_num) ha2⟩, hb⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : φ (a, b) - φ (max 1 a, b) = ((a - max 1 a : ℝ) : ℂ) := by
      simp only [φ]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |a - max 1 a| ≤ δ₀ := by
      by_cases h : 1 ≤ a
      · rw [max_eq_right h, sub_self, abs_zero]; exact hδ₀_pos.le
      · rw [max_eq_left (le_of_not_ge h), abs_of_nonpos (by linarith)]; linarith
    have h2 : δ₀ ≤ δ₁ / 2 := min_le_right _ _
    linarith
  have hg_cont' : ContinuousOn (fun z => ‖g z‖) K' := fun z hz =>
    (hg_diff_of_ne z (hK'_sub hz)).continuousAt.norm.continuousWithinAt
  have hKne : K'.Nonempty :=
    ⟨φ (1, 0), ⟨⟨1, 0⟩, ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, hT₀⟩⟩, rfl⟩⟩
  obtain ⟨z₀, _, hz₀_max⟩ := hK'_comp.exists_isMaxOn hKne hg_cont'
  refine ⟨δ₀, max 1 ‖g z₀‖, hδ₀_pos, hδ₀_le, by positivity, fun σ τ hτ hσ1 hσ2 => ?_⟩
  have hzK' : (σ : ℂ) + Complex.I * (τ : ℂ) ∈ K' :=
    ⟨⟨σ, τ⟩, ⟨⟨hσ1, hσ2⟩, abs_le.mp hτ⟩, rfl⟩
  exact ⟨hK'_sub hzK', (hz₀_max hzK').trans (le_max_right _ _)⟩

/-- Large-`|τ|` zero-free region from Richert's growth bound via Landau's lemma and 3-4-1. -/
private lemma richert_zfr_large {B C C₀ : ℝ} (hB : 0 < B) (hC : 0 < C) (hC₀_ge1 : 1 ≤ C₀)
    (hinv_zeta : ∀ δ τ : ℝ, 0 < δ → ‖riemannZeta (1 + (δ : ℂ) + Complex.I * (τ : ℂ))‖⁻¹ ≤ 1 + 1 / δ)
    (hR_bound : ∀ σ τ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 → 3 ≤ |τ| →
      ‖riemannZeta (σ + Complex.I * τ)‖ ≤
        C * |τ| ^ (B * (max (1 - σ) 0) ^ (3 / 2 : ℝ)) * Real.log |τ|)
    (hreal_z : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (-deriv riemannZeta (1 + (δ : ℂ)) / riemannZeta (1 + (δ : ℂ))).re ≤ 1 / δ + C₀) :
    let K_const : ℝ := max 100 (max C₀ (40000 * C * Real.exp (3 * B) + 100))
    let T₀ : ℝ := Real.exp (Real.exp K_const)
    ∀ σ τ : ℝ, T₀ / 2 ≤ |τ| →
      1 - (Real.log |τ|) ^ (-(2 / 3 : ℝ)) / (2000 * (10 * Real.log (Real.log |τ|))) ≤ σ →
      σ ≤ 2 → riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) ≠ 0 := by
  intro K_const T₀ σ τ hτ hσ_lo hσ_hi
  have hK_ge100 : 100 ≤ K_const := le_max_left _ _
  have hC₀_leK : C₀ ≤ K_const := (le_max_left _ _).trans (le_max_right _ _)
  have hCB_leK : 40000 * C * Real.exp (3 * B) + 100 ≤ K_const :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hlogT₀ : Real.log T₀ = Real.exp K_const := Real.log_exp _
  have hT₀_ge100 : 100 ≤ T₀ := by
    have h1 : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    have h2 : Real.exp 100 ≤ Real.exp K_const := Real.exp_le_exp.mpr hK_ge100
    have h3 : Real.exp K_const ≤ Real.exp (Real.exp K_const) := by linarith [Real.add_one_le_exp (Real.exp K_const)]
    linarith
  by_cases hσ1 : 1 ≤ σ
  · exact riemannZeta_ne_zero_of_one_le_re (by simp [hσ1])
  push Not at hσ1
  have hτ_pos : 0 < |τ| := by linarith
  have hlogτ_ge : Real.exp K_const - 1 ≤ Real.log |τ| := by
    have h1 : Real.log (T₀ / 2) ≤ Real.log |τ| := Real.log_le_log (by linarith) hτ
    have h2 : Real.log (T₀ / 2) = Real.log T₀ - Real.log 2 := Real.log_div (by linarith) (by norm_num)
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hlogT₀] at h2; linarith
  have hexpK_ge : 1000 ≤ Real.exp K_const := by
    have h2 : Real.exp 10 ≤ Real.exp K_const := Real.exp_le_exp.mpr (by linarith)
    have h3 : (1000 : ℝ) ≤ Real.exp 10 := by
      have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h5 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h4 10
      rw [← Real.exp_nat_mul] at h5; norm_num at h5; linarith
    linarith
  have hlogτ_ge100 : 100 ≤ Real.log |τ| := by linarith
  have hlogτ_pos : 0 < Real.log |τ| := by linarith
  have hloglogτ_ge : K_const - 1 ≤ Real.log (Real.log |τ|) := by
    have h1 : Real.exp K_const / 2 ≤ Real.log |τ| := by linarith
    have h2 : Real.log (Real.exp K_const / 2) ≤ Real.log (Real.log |τ|) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h2
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hloglogτ_ge40 : 40 ≤ Real.log (Real.log |τ|) := by linarith
  set R : ℝ := (Real.log |τ|) ^ (-(2 / 3 : ℝ))
  set M₀ : ℝ := 10 * Real.log (Real.log |τ|)
  set δ : ℝ := R / (100 * M₀)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hlogτ_pos _
  have hM₀_ge400 : 400 ≤ M₀ := by simp only [M₀]; linarith
  have hR_le : R ≤ 1 / 4 := by
    have h1 : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 : 4 ≤ (Real.log |τ|) ^ (2 / 3 : ℝ) := by
      rw [← h1]
      exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    rw [show R = ((Real.log |τ|) ^ (2 / 3 : ℝ))⁻¹ from Real.rpow_neg hlogτ_pos.le _, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 4 := by
    have : R / (100 * M₀) ≤ R / 1 := div_le_div_of_nonneg_left hR_pos.le (by norm_num) (by linarith)
    linarith
  have hball_bound : ∀ t : ℝ, |τ| ≤ |t| → |t| ≤ 2 * |τ| →
      ∀ z ∈ closedBall (1 + (δ : ℂ) + Complex.I * (t : ℂ)) R,
        ‖riemannZeta z‖ ≤ ‖riemannZeta (1 + (δ : ℂ) + Complex.I * (t : ℂ))‖ * Real.exp M₀ := by
    intro t ht_lo ht_hi z hz
    have hdist : ‖z - (1 + (δ : ℂ) + Complex.I * (t : ℂ))‖ ≤ R := by
      rwa [mem_closedBall, dist_eq_norm] at hz
    have hre_diff : |z.re - (1 + δ)| ≤ R := by
      calc |z.re - (1 + δ)| = |(z - (1 + (δ : ℂ) + Complex.I * (t : ℂ))).re| := by simp
        _ ≤ ‖z - (1 + (δ : ℂ) + Complex.I * (t : ℂ))‖ := Complex.abs_re_le_norm _
        _ ≤ R := hdist
    have him_diff : |z.im - t| ≤ R := by
      calc |z.im - t| = |(z - (1 + (δ : ℂ) + Complex.I * (t : ℂ))).im| := by simp
        _ ≤ ‖z - (1 + (δ : ℂ) + Complex.I * (t : ℂ))‖ := Complex.abs_im_le_norm _
        _ ≤ R := hdist
    have hz_re_lo : 1 / 2 ≤ z.re := by linarith [(abs_le.mp hre_diff).1]
    have hz_re_hi : z.re ≤ 2 := by linarith [(abs_le.mp hre_diff).2]
    have hz_im_lo : 3 ≤ |z.im| := by
      have h1 := abs_sub_abs_le_abs_sub t z.im
      rw [abs_sub_comm] at h1
      linarith
    have hz_im_hi : |z.im| ≤ 4 * |τ| := by
      have h1 := abs_sub_abs_le_abs_sub z.im t
      linarith
    have hz_eq : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp
    have hrich := hR_bound z.re z.im hz_re_lo hz_re_hi hz_im_lo
    rw [← hz_eq] at hrich
    have hmax_le : max (1 - z.re) 0 ≤ R := by
      apply max_le _ hR_pos.le
      linarith [(abs_le.mp hre_diff).1]
    have hpow32 : (max (1 - z.re) 0) ^ (3 / 2 : ℝ) ≤ (Real.log |τ|)⁻¹ := by
      calc (max (1 - z.re) 0) ^ (3 / 2 : ℝ)
          ≤ R ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (le_max_right _ _) hmax_le (by norm_num)
        _ = (Real.log |τ|) ^ (-(2 / 3 : ℝ) * (3 / 2 : ℝ)) := by
            simp only [R]; rw [← Real.rpow_mul hlogτ_pos.le]
        _ = (Real.log |τ|)⁻¹ := by norm_num [Real.rpow_neg_one]
    have hzim_pow : |z.im| ^ (B * (max (1 - z.re) 0) ^ (3 / 2 : ℝ)) ≤ Real.exp (3 * B) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      apply Real.exp_le_exp.mpr
      have hlogz : Real.log |z.im| ≤ 2 * Real.log |τ| := by
        calc Real.log |z.im| ≤ Real.log (4 * |τ|) := Real.log_le_log (by linarith) hz_im_hi
          _ = Real.log 4 + Real.log |τ| := Real.log_mul (by norm_num) hτ_pos.ne'
          _ ≤ 2 * Real.log |τ| := by
              have : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
              linarith
      calc Real.log |z.im| * (B * (max (1 - z.re) 0) ^ (3 / 2 : ℝ))
          ≤ (2 * Real.log |τ|) * (B * (Real.log |τ|)⁻¹) := by
            apply mul_le_mul hlogz (mul_le_mul_of_nonneg_left hpow32 hB.le) (by positivity) (by positivity)
        _ = 2 * B := by field_simp [hlogτ_pos.ne']
        _ ≤ 3 * B := by linarith
    have hlogz_le : Real.log |z.im| ≤ 2 * Real.log |τ| := by
      calc Real.log |z.im| ≤ Real.log (4 * |τ|) := Real.log_le_log (by linarith) hz_im_hi
        _ = Real.log 4 + Real.log |τ| := Real.log_mul (by norm_num) hτ_pos.ne'
        _ ≤ 2 * Real.log |τ| := by
            have : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
            linarith
    have hzeta_le : ‖riemannZeta z‖ ≤ 2 * C * Real.exp (3 * B) * Real.log |τ| := by
      calc ‖riemannZeta z‖
          ≤ C * |z.im| ^ (B * (max (1 - z.re) 0) ^ (3 / 2 : ℝ)) * Real.log |z.im| := hrich
        _ ≤ C * Real.exp (3 * B) * (2 * Real.log |τ|) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hzim_pow hC.le) hlogz_le
              (Real.log_nonneg (by linarith)) (by positivity)
        _ = 2 * C * Real.exp (3 * B) * Real.log |τ| := by ring
    have hinv := hinv_zeta δ t hδ_pos
    have hinv2 : ‖riemannZeta (1 + (δ : ℂ) + Complex.I * (t : ℂ))‖⁻¹ ≤ 2 / δ := by
      have h1 : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
      have h2 : 1 / δ + 1 / δ = 2 / δ := by ring
      linarith
    have hzt_pos : 0 < ‖riemannZeta (1 + (δ : ℂ) + Complex.I * (t : ℂ))‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simp [hδ_pos.le]))
    rw [← div_le_iff₀' hzt_pos, div_eq_inv_mul]
    have h2d : 2 / δ = 200 * M₀ * (Real.log |τ|) ^ (2 / 3 : ℝ) := by
      simp only [δ, R]
      rw [Real.rpow_neg hlogτ_pos.le, ← one_div]
      field_simp [(Real.rpow_pos_of_pos hlogτ_pos _).ne']
      ring
    have hprod_le : (2 / δ) * (2 * C * Real.exp (3 * B) * Real.log |τ|) ≤ Real.exp M₀ := by
      rw [h2d]
      have hexpM : Real.exp M₀ = (Real.log |τ|) ^ (10 : ℕ) := by
        simp only [M₀]
        rw [show (10 : ℝ) * Real.log (Real.log |τ|) = ((10 : ℕ) : ℝ) * Real.log (Real.log |τ|) by norm_num,
            Real.exp_nat_mul, Real.exp_log hlogτ_pos]
      rw [hexpM]
      have hM₀_le : M₀ ≤ 10 * Real.log |τ| := by
        simp only [M₀]
        linarith [Real.log_le_sub_one_of_pos hlogτ_pos]
      have hpow_le : (Real.log |τ|) ^ (2 / 3 : ℝ) ≤ Real.log |τ| := by
        conv_rhs => rw [← Real.rpow_one (Real.log |τ|)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hCB_le : 4000 * C * Real.exp (3 * B) ≤ Real.log |τ| := by
        have : K_const ≤ Real.exp K_const - 1 := by linarith [Real.add_one_le_exp K_const]
        linarith
      calc 200 * M₀ * (Real.log |τ|) ^ (2 / 3 : ℝ) * (2 * C * Real.exp (3 * B) * Real.log |τ|)
          = (400 * C * Real.exp (3 * B)) * M₀ * (Real.log |τ|) ^ (2 / 3 : ℝ) * Real.log |τ| := by ring
        _ ≤ (400 * C * Real.exp (3 * B)) * (10 * Real.log |τ|) * Real.log |τ| * Real.log |τ| := by
            have h1 : (400 * C * Real.exp (3 * B)) * M₀ ≤ (400 * C * Real.exp (3 * B)) * (10 * Real.log |τ|) :=
              mul_le_mul_of_nonneg_left hM₀_le (by positivity)
            have h2 := mul_le_mul h1 hpow_le (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h2 hlogτ_pos.le
        _ = (4000 * C * Real.exp (3 * B)) * (Real.log |τ|) ^ 3 := by ring
        _ ≤ Real.log |τ| * (Real.log |τ|) ^ 3 :=
            mul_le_mul_of_nonneg_right hCB_le (by positivity)
        _ = (Real.log |τ|) ^ 4 := by ring
        _ ≤ (Real.log |τ|) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc ‖riemannZeta (1 + (δ : ℂ) + Complex.I * (t : ℂ))‖⁻¹ * ‖riemannZeta z‖
        ≤ (2 / δ) * (2 * C * Real.exp (3 * B) * Real.log |τ|) :=
          mul_le_mul hinv2 hzeta_le (norm_nonneg _) (by positivity)
      _ ≤ Real.exp M₀ := hprod_le
  intro hzero
  have han_ball : ∀ t : ℝ, |τ| ≤ |t| →
      AnalyticOnNhd ℂ riemannZeta (closedBall (1 + (δ : ℂ) + Complex.I * (t : ℂ)) R) := by
    intro t ht z hz
    have hne1 : z ≠ 1 := by
      intro h1
      rw [h1, mem_closedBall, dist_eq_norm] at hz
      have him : |t| ≤ R := by
        have : |((1 : ℂ) - (1 + (δ : ℂ) + Complex.I * (t : ℂ))).im| ≤
            ‖(1 : ℂ) - (1 + (δ : ℂ) + Complex.I * (t : ℂ))‖ := Complex.abs_im_le_norm _
        simp at this
        linarith
      linarith
    have hdiff_compl : DifferentiableOn ℂ riemannZeta ({1}ᶜ) := fun w hw =>
      (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hw)).differentiableWithinAt
    exact hdiff_compl.analyticAt (isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hne1))
  have hlandau1 := (landau_logderiv_bound hR_pos (by linarith) (han_ball τ le_rfl)
    (riemannZeta_ne_zero_of_one_le_re (by simp [hδ_pos.le]))
    (hball_bound τ le_rfl (by linarith))
    (fun ρ _ hρ => by
      by_contra hlt; push Not at hlt
      exact riemannZeta_ne_zero_of_one_le_re (by linarith [show (1 + (δ : ℂ) + Complex.I * (τ : ℂ)).re = 1 + δ by simp]) hρ)).2
    ((σ : ℂ) + Complex.I * (τ : ℂ))
    (by
      rw [mem_ball, dist_eq_norm]
      have hsub : ((σ : ℂ) + Complex.I * (τ : ℂ)) - (1 + (δ : ℂ) + Complex.I * (τ : ℂ)) =
          (((σ - 1 - δ : ℝ) : ℂ)) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      have h1 : 1 - σ ≤ R / (2000 * M₀) := by linarith
      have h2 : δ = R / (100 * M₀) := rfl
      have h3 : R / (2000 * M₀) + R / (100 * M₀) < R / 3 := by
        nlinarith [div_le_div_of_nonneg_left hR_pos.le (by norm_num : (0 : ℝ) < 100) (by linarith : 100 ≤ 100 * M₀),
                   div_le_div_of_nonneg_left hR_pos.le (by norm_num : (0 : ℝ) < 2000) (by linarith : 2000 ≤ 2000 * M₀)]
      linarith)
    hzero
  have hlandau2 := (landau_logderiv_bound hR_pos (by linarith) (han_ball (2 * τ) (by rw [abs_mul]; norm_num; linarith))
    (riemannZeta_ne_zero_of_one_le_re (by simp [hδ_pos.le]))
    (hball_bound (2 * τ) (by rw [abs_mul]; norm_num; linarith) (by rw [abs_mul]; norm_num))
    (fun ρ _ hρ => by
      by_contra hlt; push Not at hlt
      exact riemannZeta_ne_zero_of_one_le_re (by linarith [show (1 + (δ : ℂ) + Complex.I * ((2 * τ : ℝ) : ℂ)).re = 1 + δ by simp]) hρ)).1
  have h341 := three_four_one_zeta hδ_pos τ
  have hre_real := hreal_z δ hδ_pos (by linarith)
  have hneg_re : ∀ s : ℂ, (-deriv riemannZeta s / riemannZeta s).re = -(deriv riemannZeta s / riemannZeta s).re := by
    intro s; rw [neg_div, neg_re]
  rw [hneg_re (1 + (δ : ℂ) + Complex.I * (τ : ℂ)),
      hneg_re (1 + (δ : ℂ) + Complex.I * ((2 * τ : ℝ) : ℂ))] at h341
  have hinv_re : (1 / (1 + (δ : ℂ) + Complex.I * (τ : ℂ) - ((σ : ℂ) + Complex.I * (τ : ℂ)))).re =
      1 / (1 + δ - σ) := by
    have hsub : 1 + (δ : ℂ) + Complex.I * (τ : ℂ) - ((σ : ℂ) + Complex.I * (τ : ℂ)) =
        ((1 + δ - σ : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hinv_re] at hlandau1
  have hC₀_le : C₀ ≤ M₀ / R := by
    have h1 : C₀ ≤ M₀ := by simp only [M₀]; linarith
    calc C₀ ≤ M₀ := h1
      _ ≤ M₀ / R := le_div_self (by positivity) hR_pos (by linarith)
  have h1d : 1 / δ = 100 * M₀ / R := by
    simp only [δ]; field_simp [hR_pos.ne', (by linarith : M₀ ≠ 0)]
  have hcomb : (32 / 9 : ℝ) / (1 + δ - σ) ≤ 313 * M₀ / R := by
    have hmul1 : 4 * (-(deriv riemannZeta (1 + (δ : ℂ) + Complex.I * (τ : ℂ)) /
        riemannZeta (1 + (δ : ℂ) + Complex.I * (τ : ℂ))).re) ≤
        8 * M₀ / R - (32 / 9 : ℝ) / (1 + δ - σ) := by
      have ha : (32 / 9 : ℝ) / (1 + δ - σ) = 4 * ((8 / 9 : ℝ) * (1 / (1 + δ - σ))) := by ring
      have hb : 8 * M₀ / R = 4 * (2 * M₀ / R) := by ring
      linarith only [hlandau1, ha, hb]
    have hmul0 : 3 * (-deriv riemannZeta (1 + (δ : ℂ)) / riemannZeta (1 + (δ : ℂ))).re ≤
        303 * M₀ / R := by
      have ha : 3 * (100 * M₀ / R + M₀ / R) = 303 * M₀ / R := by ring
      linarith only [hre_real, h1d, hC₀_le, ha]
    have hsum : 303 * M₀ / R + 8 * M₀ / R + 2 * M₀ / R = 313 * M₀ / R := by ring
    linarith only [h341, hmul0, hmul1, hlandau2, hsum]
  have hpos_d : 0 < 1 + δ - σ := by linarith only [hδ_pos, hσ1]
  have hgap : (32 / 2817 : ℝ) * (R / M₀) ≤ 1 + δ - σ := by
    have h1 : (32 / 9 : ℝ) * R ≤ 313 * M₀ * (1 + δ - σ) :=
      (div_le_div_iff₀ hpos_d hR_pos).mp hcomb
    have hM_pos : 0 < M₀ := by linarith only [hM₀_ge400]
    have h2 : (32 / 2817 : ℝ) * R ≤ M₀ * (1 + δ - σ) := by linarith only [h1]
    rw [mul_div_assoc', div_le_iff₀ hM_pos]
    linarith only [h2]
  have hupper : 1 + δ - σ ≤ (21 / 2000 : ℝ) * (R / M₀) := by
    have h1 : 1 - σ ≤ R / (2000 * M₀) := by linarith only [hσ_lo]
    have h2 : δ = R / (100 * M₀) := rfl
    have h3 : R / (2000 * M₀) + R / (100 * M₀) = (21 / 2000 : ℝ) * (R / M₀) := by ring
    linarith only [h1, h2, h3]
  have hRM_pos : 0 < R / M₀ := div_pos hR_pos (by linarith only [hM₀_ge400])
  nlinarith only [hgap, hupper, hRM_pos]

/-- Borel–Carathéodory `-ζ'/ζ` bound in the strip `1 - η ≤ σ < 1 + η` for `|τ| > T₀`. -/
private lemma richert_logderiv_strip {B C T₀ c L_bc σ τ η : ℝ}
    (hinv_zeta : ∀ δ τ : ℝ, 0 < δ → ‖riemannZeta (1 + (δ : ℂ) + Complex.I * (τ : ℂ))‖⁻¹ ≤ 1 + 1 / δ)
    (hB : 0 < B) (hC : 0 < C) (hT₀_ge100 : 100 ≤ T₀) (hc_pos : 0 < c) (hc_le : c ≤ 1 / 4)
    (hL_bc : L_bc = Real.log (4 * C * Real.exp (3 * B) / c + 2))
    (hR_bound : ∀ σ τ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 → 3 ≤ |τ| →
      ‖riemannZeta (σ + Complex.I * τ)‖ ≤
        C * |τ| ^ (B * (max (1 - σ) 0) ^ (3 / 2 : ℝ)) * Real.log |τ|)
    (hZFR_large : ∀ σ τ : ℝ, T₀ / 2 ≤ |τ| →
      1 - (Real.log |τ|) ^ (-(2 / 3 : ℝ)) / (2000 * (10 * Real.log (Real.log |τ|))) ≤ σ →
      σ ≤ 2 → riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) ≠ 0)
    (h2c_le_large : ∀ τ : ℝ, T₀ / 2 ≤ |τ| →
      2 * (c / Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ)) ≤
        (Real.log |τ|) ^ (-(2 / 3 : ℝ)) / (2000 * (10 * Real.log (Real.log |τ|))))
    (hτ : T₀ < |τ|) (hη_def : η = c / Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ))
    (hσ_lo : 1 - η ≤ σ) (hσ_lt : σ < 1 + η)
    (hs1 : ((σ : ℂ) + Complex.I * (τ : ℂ)) ≠ 1)
    (hzne : riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) ≠ 0) :
    ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) /
        riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ))‖ ≤
      80 * (10 * Real.log (|τ| + 3) + L_bc) / η := by
  have hlog3_ge1 : 1 ≤ Real.log (|τ| + 3) := by
    have h1 : Real.exp 1 ≤ |τ| + 3 := by linarith [Real.exp_one_lt_d9, abs_nonneg τ]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (|τ| + 3) := Real.log_le_log (Real.exp_pos 1) h1
  have hlog3_pos : 0 < Real.log (|τ| + 3) := by linarith
  have hη_pos : 0 < η := by rw [hη_def]; positivity
  have hη_le : η ≤ 1 / 4 := by
    rw [hη_def]
    have h1 : 1 ≤ Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) := Real.one_le_rpow hlog3_ge1 (by norm_num)
    calc c / Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) ≤ c / 1 := div_le_div_of_nonneg_left hc_pos.le one_pos h1
      _ = c := div_one c
      _ ≤ 1 / 4 := hc_le
  have hinvη_le : 1 / η ≤ (1 / c) * Real.log (|τ| + 3) ^ (1 : ℕ) := by
    rw [hη_def]; simp only [one_div, inv_div, pow_one]
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    conv_rhs => rw [← Real.rpow_one (Real.log (|τ| + 3))]
    exact Real.rpow_le_rpow_of_exponent_le hlog3_ge1 (by norm_num)
  have hL_bc_nn : 0 ≤ L_bc := by
    rw [hL_bc]
    exact Real.log_nonneg (by linarith [show 0 < 4 * C * Real.exp (3 * B) / c by positivity])
  set s₀ : ℂ := 1 + (η : ℂ) + Complex.I * (τ : ℂ)
  set r_bc : ℝ := (5 / 2 : ℝ) * η
  have hr_pos : 0 < r_bc := by positivity
  have hr_le : r_bc ≤ 5 / 8 := by simp only [r_bc]; linarith
  have hball_ne : ∀ z ∈ ball s₀ r_bc, riemannZeta z ≠ 0 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hre_diff : |z.re - (1 + η)| < r_bc :=
      lt_of_le_of_lt (by simpa [s₀] using Complex.abs_re_le_norm (z - s₀)) hz
    have him_diff : |z.im - τ| < r_bc :=
      lt_of_le_of_lt (by simpa [s₀] using Complex.abs_im_le_norm (z - s₀)) hz
    have hz_im_ge : T₀ / 2 ≤ |z.im| := by
      have := abs_sub_abs_le_abs_sub τ z.im
      rw [abs_sub_comm] at this
      linarith
    have hz_re_hi : z.re ≤ 2 := by linarith [(abs_lt.mp hre_diff).2]
    have hlog_comp : Real.log (|z.im| + 3) ^ (66668 / 100000 : ℝ) ≤
        (4 / 3 : ℝ) * Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) := by
      have h1 : |z.im| + 3 ≤ 2 * (|τ| + 3) := by
        have := abs_sub_abs_le_abs_sub z.im τ
        linarith
      have h2 : Real.log (|z.im| + 3) ≤ (4 / 3 : ℝ) * Real.log (|τ| + 3) := by
        calc Real.log (|z.im| + 3) ≤ Real.log (2 * (|τ| + 3)) := Real.log_le_log (by positivity) h1
          _ = Real.log 2 + Real.log (|τ| + 3) := Real.log_mul (by norm_num) (by positivity)
          _ ≤ (4 / 3 : ℝ) * Real.log (|τ| + 3) := by
              have hlog_big : 3 ≤ Real.log (|τ| + 3) := by
                have he3_le : Real.exp 3 ≤ |τ| + 3 := by
                  have he3 : Real.exp 3 ≤ 30 := by
                    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
                    have h33 : (Real.exp 1) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 3
                    rw [← Real.exp_nat_mul] at h33; norm_num at h33; linarith
                  linarith
                calc (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
                  _ ≤ Real.log (|τ| + 3) := Real.log_le_log (Real.exp_pos 3) he3_le
              have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith
      calc Real.log (|z.im| + 3) ^ (66668 / 100000 : ℝ)
          ≤ ((4 / 3 : ℝ) * Real.log (|τ| + 3)) ^ (66668 / 100000 : ℝ) :=
            Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg z.im])) h2 (by norm_num)
        _ = (4 / 3 : ℝ) ^ (66668 / 100000 : ℝ) * Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) :=
            Real.mul_rpow (by norm_num) hlog3_pos.le
        _ ≤ (4 / 3 : ℝ) * Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            conv_rhs => rw [← Real.rpow_one (4 / 3 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h15_le : (3 / 2 : ℝ) * η ≤ 2 * (c / Real.log (|z.im| + 3) ^ (66668 / 100000 : ℝ)) := by
      rw [hη_def, mul_div_assoc', mul_div_assoc',
          div_le_div_iff₀ (Real.rpow_pos_of_pos hlog3_pos _)
            (Real.rpow_pos_of_pos (Real.log_pos (by linarith [abs_nonneg z.im])) _)]
      calc (3 / 2 : ℝ) * c * Real.log (|z.im| + 3) ^ (66668 / 100000 : ℝ)
          ≤ (3 / 2 : ℝ) * c * ((4 / 3 : ℝ) * Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_comp (by positivity)
        _ = 2 * c * Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) := by ring
    have hz_re_lo : 1 - (Real.log |z.im|) ^ (-(2 / 3 : ℝ)) / (2000 * (10 * Real.log (Real.log |z.im|))) ≤ z.re := by
      have h1 := h2c_le_large z.im hz_im_ge
      have hr_eq : r_bc = (5 / 2 : ℝ) * η := rfl
      have h2 : 1 - (3 / 2 : ℝ) * η ≤ z.re := by linarith [(abs_lt.mp hre_diff).1, hr_eq]
      linarith
    have hz_eq : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp
    rw [hz_eq]
    exact hZFR_large z.re z.im hz_im_ge hz_re_lo hz_re_hi
  let hbc : ℂ → ℂ := fun z => riemannZeta z / riemannZeta s₀
  have hs₀_ne : riemannZeta s₀ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [s₀, hη_pos.le])
  have hhbc_diff : DifferentiableOn ℂ hbc (ball s₀ r_bc) := by
    intro z hz
    have hne1 : z ≠ 1 := by
      intro h1
      rw [h1, mem_ball, dist_eq_norm] at hz
      have : |τ| ≤ ‖(1 : ℂ) - s₀‖ := by
        have := Complex.abs_im_le_norm ((1 : ℂ) - s₀)
        simpa [s₀] using this
      linarith
    exact ((differentiableAt_riemannZeta hne1).div_const (riemannZeta s₀)).differentiableWithinAt
  have hhbc_ne : ∀ z ∈ ball s₀ r_bc, hbc z ≠ 0 := fun z hz => div_ne_zero (hball_ne z hz) hs₀_ne
  obtain ⟨F, hF_diff, hF0, hF_exp, hF_deriv⟩ :=
    exists_holo_log_on_ball hr_pos hhbc_diff hhbc_ne (div_self hs₀_ne)
  set M_bc : ℝ := 10 * Real.log (|τ| + 3) + L_bc
  have hM_bc_nn : 0 ≤ M_bc := by positivity
  have hF_re : ∀ z ∈ ball s₀ r_bc, (F z).re ≤ M_bc := by
    intro z hz
    have h1 : Real.exp (F z).re = ‖hbc z‖ := by rw [← Complex.norm_exp, hF_exp z hz]
    rw [← Real.exp_le_exp, h1]
    simp only [hbc, norm_div]
    rw [div_eq_inv_mul]
    rw [mem_ball, dist_eq_norm] at hz
    have hre_diff : |z.re - (1 + η)| < r_bc :=
      lt_of_le_of_lt (by simpa [s₀] using Complex.abs_re_le_norm (z - s₀)) hz
    have him_diff : |z.im - τ| < r_bc :=
      lt_of_le_of_lt (by simpa [s₀] using Complex.abs_im_le_norm (z - s₀)) hz
    have hr_eq : r_bc = (5 / 2 : ℝ) * η := rfl
    have hz_re_lo : 1 / 2 ≤ z.re := by linarith [(abs_lt.mp hre_diff).1, hr_eq, hη_le]
    have hz_re_hi : z.re ≤ 2 := by linarith [(abs_lt.mp hre_diff).2, hr_eq, hη_le]
    have hz_im_lo : 3 ≤ |z.im| := by
      have := abs_sub_abs_le_abs_sub τ z.im; rw [abs_sub_comm] at this; linarith
    have hz_im_hi : |z.im| ≤ 2 * |τ| := by
      have := abs_sub_abs_le_abs_sub z.im τ; linarith
    have hz_eq : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp
    have hrich := hR_bound z.re z.im hz_re_lo hz_re_hi hz_im_lo
    rw [← hz_eq] at hrich
    have hmax_le : max (1 - z.re) 0 ≤ (3 / 2 : ℝ) * η := by
      apply max_le _ (by positivity); linarith [(abs_lt.mp hre_diff).1, hr_eq]
    have hmax_pow : (max (1 - z.re) 0) ^ (3 / 2 : ℝ) ≤ (Real.log (|τ| + 3))⁻¹ := by
      have h32η : (3 / 2 : ℝ) * η ≤ (Real.log (|τ| + 3)) ^ (-(2 / 3 : ℝ)) := by
        rw [hη_def, Real.rpow_neg hlog3_pos.le, ← one_div]
        have hpow : Real.log (|τ| + 3) ^ (2 / 3 : ℝ) ≤ Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog3_ge1 (by norm_num)
        have h32c : (3 / 2 : ℝ) * c ≤ 1 := by linarith
        calc (3 / 2 : ℝ) * (c / Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ))
            = ((3 / 2 : ℝ) * c) / Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) := by ring
          _ ≤ 1 / Real.log (|τ| + 3) ^ (2 / 3 : ℝ) :=
            div_le_div₀ zero_le_one h32c (by positivity) hpow
      calc (max (1 - z.re) 0) ^ (3 / 2 : ℝ)
          ≤ ((Real.log (|τ| + 3)) ^ (-(2 / 3 : ℝ))) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (le_max_right _ _) (hmax_le.trans h32η) (by norm_num)
        _ = (Real.log (|τ| + 3))⁻¹ := by
            rw [← Real.rpow_mul hlog3_pos.le]; norm_num [Real.rpow_neg_one]
    have hlogz_le : Real.log |z.im| ≤ 2 * Real.log (|τ| + 3) := by
      calc Real.log |z.im| ≤ Real.log (2 * (|τ| + 3)) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + Real.log (|τ| + 3) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * Real.log (|τ| + 3) := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hzim_pow : |z.im| ^ (B * (max (1 - z.re) 0) ^ (3 / 2 : ℝ)) ≤ Real.exp (3 * B) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      apply Real.exp_le_exp.mpr
      calc Real.log |z.im| * (B * (max (1 - z.re) 0) ^ (3 / 2 : ℝ))
          ≤ (2 * Real.log (|τ| + 3)) * (B * (Real.log (|τ| + 3))⁻¹) :=
            mul_le_mul hlogz_le (mul_le_mul_of_nonneg_left hmax_pow hB.le) (by positivity) (by positivity)
        _ = 2 * B := by field_simp [hlog3_pos.ne']
        _ ≤ 3 * B := by linarith
    have hinv := hinv_zeta η τ hη_pos
    have hinv2 : ‖riemannZeta s₀‖⁻¹ ≤ 2 / η := by
      have h1 : (1 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη_pos]; linarith
      have h2 : 1 / η + 1 / η = 2 / η := by ring
      linarith only [hinv, h1, h2]
    have hzeta_le : ‖riemannZeta z‖ ≤ 2 * C * Real.exp (3 * B) * Real.log (|τ| + 3) := by
      calc ‖riemannZeta z‖
          ≤ C * |z.im| ^ (B * (max (1 - z.re) 0) ^ (3 / 2 : ℝ)) * Real.log |z.im| := hrich
        _ ≤ C * Real.exp (3 * B) * (2 * Real.log (|τ| + 3)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hzim_pow hC.le) hlogz_le
              (Real.log_nonneg (by linarith)) (by positivity)
        _ = 2 * C * Real.exp (3 * B) * Real.log (|τ| + 3) := by ring
    have hexp_bc : Real.exp M_bc =
        Real.exp (10 * Real.log (|τ| + 3)) * (4 * C * Real.exp (3 * B) / c + 2) := by
      simp only [M_bc, hL_bc, Real.exp_add, Real.exp_log (by positivity : 0 < 4 * C * Real.exp (3 * B) / c + 2)]
    have hexp10 : Real.log (|τ| + 3) ^ (2 : ℕ) ≤ Real.exp (10 * Real.log (|τ| + 3)) := by
      have h1 : Real.log (|τ| + 3) ≤ Real.exp (Real.log (|τ| + 3)) := by
        linarith only [Real.add_one_le_exp (Real.log (|τ| + 3))]
      have h2 : Real.log (|τ| + 3) ^ (2 : ℕ) ≤ Real.exp (Real.log (|τ| + 3)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ hlog3_pos.le h1 2
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2
      exact h2.trans (Real.exp_le_exp.mpr (by linarith only [hlog3_pos]))
    rw [hexp_bc]
    calc ‖riemannZeta s₀‖⁻¹ * ‖riemannZeta z‖
        ≤ (2 / η) * (2 * C * Real.exp (3 * B) * Real.log (|τ| + 3)) :=
          mul_le_mul hinv2 hzeta_le (norm_nonneg _) (by positivity)
      _ ≤ (2 * ((1 / c) * Real.log (|τ| + 3) ^ (1 : ℕ))) * (2 * C * Real.exp (3 * B) * Real.log (|τ| + 3)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : 2 / η = 2 * (1 / η) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hinvη_le (by norm_num)
      _ = Real.log (|τ| + 3) ^ (2 : ℕ) * (4 * C * Real.exp (3 * B) / c) := by ring
      _ ≤ Real.exp (10 * Real.log (|τ| + 3)) * (4 * C * Real.exp (3 * B) / c + 2) := by
          apply mul_le_mul hexp10 (by linarith) (by positivity) (by positivity)
  have hz_mem : (σ : ℂ) + Complex.I * (τ : ℂ) ∈ closedBall s₀ (2 * η) := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : ((σ : ℂ) + Complex.I * (τ : ℂ)) - s₀ = (((σ - 1 - η : ℝ) : ℂ)) := by
      simp only [s₀]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith only [hσ_lt])]
    linarith only [hσ_lo]
  have hbc_deriv := borel_caratheodory_ball hr_pos (by positivity : 0 ≤ 2 * η)
    (by simp only [r_bc]; linarith only [hη_pos]) hM_bc_nn hF_diff hF0 hF_re _ hz_mem
  have hdF_eq : deriv F ((σ : ℂ) + Complex.I * (τ : ℂ)) =
      deriv riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) /
        riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) := by
    rw [hF_deriv _ (closedBall_subset_ball (by simp only [r_bc]; linarith only [hη_pos]) hz_mem)]
    have hhd : deriv hbc ((σ : ℂ) + Complex.I * (τ : ℂ)) =
        deriv riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) / riemannZeta s₀ :=
      ((differentiableAt_riemannZeta hs1).hasDerivAt.div_const (riemannZeta s₀)).deriv
    rw [hhd]
    simp only [hbc]
    field_simp [hs₀_ne, hzne]
  rw [neg_div, norm_neg, ← hdF_eq]
  calc ‖deriv F ((σ : ℂ) + Complex.I * (τ : ℂ))‖
      ≤ 8 * M_bc * r_bc / (r_bc - 2 * η) ^ 2 := hbc_deriv
    _ = 80 * M_bc / η := by
        simp only [r_bc]; field_simp [hη_pos.ne']; ring

theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro hRich hinv_zeta
  obtain ⟨B, C, hB, hC, hR_bound⟩ := hRich
  let g : ℂ → ℂ := fun s => -deriv zetaFactor s / zetaFactor s
  have hg_diff_of_ne : ∀ s : ℂ, zetaFactor s ≠ 0 → DifferentiableAt ℂ g s := by
    intro s hs
    have hd1 : DifferentiableAt ℂ (deriv zetaFactor) s :=
      (differentiable_zetaFactor.differentiableOn.deriv isOpen_univ s (Set.mem_univ s)).differentiableAt
        Filter.univ_mem
    exact hd1.neg.div (differentiable_zetaFactor s) hs
  -- Step 1: Real-axis bound C₀ on [1, 2]
  have hreal_cont : ContinuousOn (fun x : ℝ => ‖g (x : ℂ)‖) (Set.Icc 1 2) := by
    intro x hx
    have hne : zetaFactor (x : ℂ) ≠ 0 := zetaFactor_ne_zero_of_one_le_re (by simpa using hx.1)
    exact ((hg_diff_of_ne (x : ℂ) hne).continuousAt.comp Complex.continuous_ofReal.continuousAt).norm.continuousWithinAt
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨1, by norm_num⟩ hreal_cont
  set C₀ : ℝ := max 1 ‖g (x₀ : ℂ)‖
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
  have hreal_g : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → ‖g (x : ℂ)‖ ≤ C₀ := fun x h1 h2 =>
    (hx₀_max ⟨h1, h2⟩).trans (le_max_right _ _)
  have hreal_z : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (-deriv riemannZeta (1 + (δ : ℂ)) / riemannZeta (1 + (δ : ℂ))).re ≤ 1 / δ + C₀ := by
    intro δ hδ hδ1
    have hs1 : (1 + (δ : ℂ)) ≠ 1 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hzne : riemannZeta (1 + (δ : ℂ)) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [hδ.le])
    have heq := neg_logderiv_zetaFactor_eq hs1 hzne
    have h1 : -deriv riemannZeta (1 + (δ : ℂ)) / riemannZeta (1 + (δ : ℂ)) =
        g (1 + (δ : ℂ)) + 1 / (δ : ℂ) := by
      simp only [g, heq, add_sub_cancel_left]; ring
    rw [h1, add_re]
    have hre_inv : (1 / (δ : ℂ)).re = 1 / δ := by
      have : (1 / (δ : ℂ)) = ((1 / δ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hre_g : (g (1 + (δ : ℂ))).re ≤ C₀ := by
      have hcast : (1 + (δ : ℂ)) = ((1 + δ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]
      calc (g ((1 + δ : ℝ) : ℂ)).re ≤ ‖g ((1 + δ : ℝ) : ℂ)‖ := Complex.re_le_norm _
        _ ≤ C₀ := hreal_g (1 + δ) (by linarith) (by linarith)
    linarith
  -- Step 2: Large threshold T₀ ≥ 100 and large-|τ| zero-free region
  set K_const : ℝ := max 100 (max C₀ (40000 * C * Real.exp (3 * B) + 100))
  set T₀ : ℝ := Real.exp (Real.exp K_const)
  have hK_ge100 : 100 ≤ K_const := le_max_left _ _
  have hlogT₀ : Real.log T₀ = Real.exp K_const := Real.log_exp _
  have hT₀_ge100 : 100 ≤ T₀ := by
    have h1 : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    have h2 : Real.exp 100 ≤ Real.exp K_const := Real.exp_le_exp.mpr hK_ge100
    have h3 : Real.exp K_const ≤ Real.exp (Real.exp K_const) := by linarith [Real.add_one_le_exp (Real.exp K_const)]
    linarith
  have hZFR_large := richert_zfr_large hB hC hC₀_ge1 hinv_zeta hR_bound hreal_z
  -- Step 4: Compactness for |τ| ≤ T₀
  obtain ⟨δ₀, A₀, hδ₀_pos, hδ₀_le, hA₀_pos, hsmall⟩ := zetaFactor_compact_zfr T₀ (by linarith)
  -- Step 5: Choose c and A
  set c₁ : ℝ := 1 / (4000000000 : ℝ)
  set c : ℝ := min (min (1 / 4) (δ₀ * Real.log 3 ^ (66668 / 100000 : ℝ))) c₁
  have hc_pos : 0 < c := by
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  have hc_le : c ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hc_le_c₁ : c ≤ c₁ := min_le_right _ _
  have hc_le_small : ∀ τ : ℝ, c / Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) ≤ δ₀ := by
    intro τ
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog_ge : Real.log 3 ≤ Real.log (|τ| + 3) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg τ])
    have hpow_ge : Real.log 3 ^ (66668 / 100000 : ℝ) ≤ Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) :=
      Real.rpow_le_rpow hlog3.le hlog_ge (by norm_num)
    have hc_le_d : c ≤ δ₀ * Real.log 3 ^ (66668 / 100000 : ℝ) :=
      (min_le_left _ _).trans (min_le_right _ _)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le hlog3 hlog_ge) _)]
    calc c ≤ δ₀ * Real.log 3 ^ (66668 / 100000 : ℝ) := hc_le_d
      _ ≤ δ₀ * Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow_ge hδ₀_pos.le
  have h2c_le_large : ∀ τ : ℝ, T₀ / 2 ≤ |τ| →
      2 * (c / Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ)) ≤
        (Real.log |τ|) ^ (-(2 / 3 : ℝ)) / (2000 * (10 * Real.log (Real.log |τ|))) := by
    intro τ hτ
    have hlogτ_ge1 : 1 ≤ Real.log |τ| := by
      have : Real.exp 1 ≤ |τ| := by linarith [Real.exp_one_lt_d9]
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
    have hlogτ_pos : 0 < Real.log |τ| := by linarith
    have hlog_le : Real.log |τ| ≤ Real.log (|τ| + 3) := Real.log_le_log (by linarith) (by linarith)
    have hloglog : Real.log (Real.log |τ|) ≤ 75000 * (Real.log |τ|) ^ (1 / 75000 : ℝ) := by
      have := log_le_rpow_div (Real.log |τ|) (1 / 75000) hlogτ_ge1 (by norm_num)
      linarith
    have hexp_add : (Real.log |τ|) ^ (2 / 3 : ℝ) * (Real.log |τ|) ^ (1 / 75000 : ℝ) =
        (Real.log |τ|) ^ (66668 / 100000 : ℝ) := by
      rw [← Real.rpow_add hlogτ_pos]; norm_num
    have hden_le : 2000 * (10 * Real.log (Real.log |τ|)) * (Real.log |τ|) ^ (2 / 3 : ℝ) ≤
        1500000000 * Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) := by
      calc 2000 * (10 * Real.log (Real.log |τ|)) * (Real.log |τ|) ^ (2 / 3 : ℝ)
          ≤ 2000 * (10 * (75000 * (Real.log |τ|) ^ (1 / 75000 : ℝ))) * (Real.log |τ|) ^ (2 / 3 : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hloglog (by norm_num : (0 : ℝ) ≤ 10)
            have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2000)
            exact mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 1500000000 * ((Real.log |τ|) ^ (2 / 3 : ℝ) * (Real.log |τ|) ^ (1 / 75000 : ℝ)) := by ring
        _ = 1500000000 * (Real.log |τ|) ^ (66668 / 100000 : ℝ) := by rw [hexp_add]
        _ ≤ 1500000000 * Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Real.rpow_le_rpow hlogτ_pos.le hlog_le (by norm_num)
    have hll_pos : 0 < Real.log (Real.log |τ|) := by
      have h1 : Real.exp 1 ≤ Real.log |τ| := by
        have h2 : Real.log (T₀ / 2) ≤ Real.log |τ| := Real.log_le_log (by linarith) hτ
        rw [Real.log_div (by linarith) (by norm_num), hlogT₀] at h2
        have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h4 : Real.exp 1 + 1 ≤ Real.exp K_const := by
          have : (2 : ℝ) ≤ K_const := by linarith
          have := Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ K_const)
          have h5 : Real.exp 1 + 1 ≤ Real.exp 2 := by
            have he1 := Real.exp_one_gt_d9
            have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            nlinarith
          linarith
        linarith
      exact Real.log_pos (by linarith [Real.exp_one_gt_d9])
    rw [Real.rpow_neg hlogτ_pos.le, ← one_div, div_div, mul_div_assoc',
        div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) (by positivity)]
    have hc2 : 2 * c * (1500000000 : ℝ) ≤ 1 := by
      have : c ≤ 1 / 4000000000 := hc_le_c₁
      linarith
    calc 2 * c * ((Real.log |τ|) ^ (2 / 3 : ℝ) * (2000 * (10 * Real.log (Real.log |τ|))))
        = 2 * c * (2000 * (10 * Real.log (Real.log |τ|)) * (Real.log |τ|) ^ (2 / 3 : ℝ)) := by ring
      _ ≤ 2 * c * (1500000000 * Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = (2 * c * 1500000000) * Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) := by ring
      _ ≤ 1 * Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) :=
          mul_le_mul_of_nonneg_right hc2 (Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg τ])) _)
  -- Step 6: Assemble final A and verify all three properties
  set L_bc : ℝ := Real.log (4 * C * Real.exp (3 * B) / c + 2)
  have hL_bc_nn : 0 ≤ L_bc := Real.log_nonneg (by linarith [show 0 < 4 * C * Real.exp (3 * B) / c by positivity])
  set A : ℝ := max (A₀ + 1) (max (1000 / c + C₀ + 10) (100000 / c + 80 * L_bc / c + 10))
  have hA_pos : 0 < A := by positivity
  refine ⟨c, A, g, hc_pos, hc_le, hA_pos, fun σ τ hσ_lo hσ_hi => ?_⟩
  have hlog3_ge1 : 1 ≤ Real.log (|τ| + 3) := by
    have : Real.exp 1 ≤ |τ| + 3 := by linarith [Real.exp_one_lt_d9, abs_nonneg τ]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  have hlog3_pos : 0 < Real.log (|τ| + 3) := by linarith
  by_cases hτ : |τ| ≤ T₀
  · -- Small |τ| ≤ T₀
    have hσ_lo' : 1 - δ₀ ≤ σ := by linarith [hc_le_small τ]
    obtain ⟨hzf_ne, hg_le⟩ := hsmall σ τ hτ hσ_lo' hσ_hi
    refine ⟨hg_diff_of_ne _ hzf_ne, ?_, fun hne => ?_⟩
    · calc ‖g ((σ : ℂ) + Complex.I * (τ : ℂ))‖
          ≤ A₀ := hg_le
        _ ≤ A := by linarith [le_max_left (A₀ + 1) (max (1000 / c + C₀ + 10) (100000 / c + 80 * L_bc / c + 10))]
        _ = A * 1 := (mul_one A).symm
        _ ≤ A * Real.log (|τ| + 3) ^ (9 : ℕ) :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hlog3_ge1) hA_pos.le
    · have hs1 : ((σ : ℂ) + Complex.I * (τ : ℂ)) ≠ 1 := by
        intro h1
        apply hne
        have hr := congr_arg Complex.re h1
        have hi := congr_arg Complex.im h1
        simp at hr hi
        exact Prod.ext hr hi
      have hzne : riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) ≠ 0 := by
        intro h0
        apply hzf_ne
        simp [zetaFactor, hs1, h0]
      exact ⟨hzne, neg_logderiv_zetaFactor_eq hs1 hzne⟩
  · -- Large |τ| > T₀
    push Not at hτ
    set η : ℝ := c / Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ)
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 4 := by
      have h1 : 1 ≤ Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) := Real.one_le_rpow hlog3_ge1 (by norm_num)
      calc η ≤ c / 1 := div_le_div_of_nonneg_left hc_pos.le one_pos h1
        _ = c := div_one c
        _ ≤ 1 / 4 := hc_le
    have hzne : riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) ≠ 0 := by
      have h2c : 2 * η ≤ (Real.log |τ|) ^ (-(2 / 3 : ℝ)) / (2000 * (10 * Real.log (Real.log |τ|))) :=
        h2c_le_large τ (by linarith)
      have hσ_lo' : 1 - η ≤ σ := hσ_lo
      have hσ_lo2 : 1 - 2 * η ≤ σ := by linarith only [hσ_lo', hη_pos]
      exact hZFR_large σ τ (by linarith) (by linarith only [h2c, hσ_lo2]) hσ_hi
    have hs1 : ((σ : ℂ) + Complex.I * (τ : ℂ)) ≠ 1 := by
      intro h1
      have him := congr_arg Complex.im h1
      simp at him
      subst him
      simp at hτ
      linarith
    have hzf_ne : zetaFactor ((σ : ℂ) + Complex.I * (τ : ℂ)) ≠ 0 := by
      simp only [zetaFactor, if_neg hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) hzne
    have hgeq := neg_logderiv_zetaFactor_eq hs1 hzne
    refine ⟨hg_diff_of_ne _ hzf_ne, ?_, fun _ => ⟨hzne, hgeq⟩⟩
    -- Bound ‖g(σ + I*τ)‖ ≤ ‖-ζ'/ζ‖ + ‖1/(s-1)‖
    have hpole_le : ‖1 / (((σ : ℂ) + Complex.I * (τ : ℂ)) - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have hge1 : 1 ≤ ‖((σ : ℂ) + Complex.I * (τ : ℂ)) - 1‖ := by
        calc (1 : ℝ) ≤ |τ| := by linarith
          _ = |(((σ : ℂ) + Complex.I * (τ : ℂ)) - 1).im| := by simp
          _ ≤ ‖((σ : ℂ) + Complex.I * (τ : ℂ)) - 1‖ := Complex.abs_im_le_norm _
      exact (div_le_one (by linarith)).mpr hge1
    have hgtri : ‖g ((σ : ℂ) + Complex.I * (τ : ℂ))‖ ≤
        ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) /
          riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ))‖ + 1 := by
      rw [show g ((σ : ℂ) + Complex.I * (τ : ℂ)) =
          -deriv riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) /
            riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) -
            1 / (((σ : ℂ) + Complex.I * (τ : ℂ)) - 1) from hgeq]
      exact (norm_sub_le _ _).trans (by linarith)
    have hinvη_le : 1 / η ≤ (1 / c) * Real.log (|τ| + 3) ^ (1 : ℕ) := by
      simp only [η, one_div, inv_div, pow_one]
      rw [div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      conv_rhs => rw [← Real.rpow_one (Real.log (|τ| + 3))]
      exact Real.rpow_le_rpow_of_exponent_le hlog3_ge1 (by norm_num)
    by_cases hσ_ge : 1 + η ≤ σ
    · -- Case 1: 1 + η ≤ σ ≤ 2, direct Dirichlet series bound
      have hld := norm_neg_logderiv_zeta_le_real (τ := τ) (by linarith : 1 < σ)
      have hreal := hreal_z (σ - 1) (by linarith) (by linarith)
      have hcast : (1 + ((σ - 1 : ℝ) : ℂ)) = (σ : ℂ) := by push_cast; ring
      rw [hcast] at hreal
      have h1d : 1 / (σ - 1) ≤ 1 / η := one_div_le_one_div_of_le hη_pos (by linarith)
      have hlog_pow : Real.log (|τ| + 3) ≤ Real.log (|τ| + 3) ^ (9 : ℕ) := by
        simpa using pow_le_pow_right₀ hlog3_ge1 (show 1 ≤ 9 by norm_num)
      have h1_pow : 1 ≤ Real.log (|τ| + 3) ^ (9 : ℕ) := one_le_pow₀ hlog3_ge1
      have hA1 : 1 / c + C₀ + 1 ≤ A := by
        have h1 : 1000 / c + C₀ + 10 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
        have h2 : 1 / c ≤ 1000 / c := div_le_div_of_nonneg_right (by norm_num) hc_pos.le
        linarith
      calc ‖g ((σ : ℂ) + Complex.I * (τ : ℂ))‖
          ≤ 1 / η + C₀ + 1 := by linarith
        _ ≤ (1 / c) * Real.log (|τ| + 3) ^ (9 : ℕ) + (C₀ + 1) * Real.log (|τ| + 3) ^ (9 : ℕ) := by
            have h1 : 1 / η ≤ (1 / c) * Real.log (|τ| + 3) ^ (9 : ℕ) := by
              calc 1 / η ≤ (1 / c) * Real.log (|τ| + 3) := by simpa using hinvη_le
                _ ≤ (1 / c) * Real.log (|τ| + 3) ^ (9 : ℕ) := mul_le_mul_of_nonneg_left hlog_pow (by positivity)
            have h2 : C₀ + 1 ≤ (C₀ + 1) * Real.log (|τ| + 3) ^ (9 : ℕ) := by
              nlinarith [hC₀_ge1]
            linarith
        _ = (1 / c + C₀ + 1) * Real.log (|τ| + 3) ^ (9 : ℕ) := by ring
        _ ≤ A * Real.log (|τ| + 3) ^ (9 : ℕ) := mul_le_mul_of_nonneg_right hA1 (by positivity)
    · -- Case 2: 1 - η ≤ σ < 1 + η, Borel–Carathéodory via richert_logderiv_strip
      push Not at hσ_ge
      have hld_le := richert_logderiv_strip hinv_zeta hB hC hT₀_ge100 hc_pos hc_le rfl hR_bound hZFR_large
        h2c_le_large hτ rfl hσ_lo hσ_ge hs1 hzne
      have hfinal : 80 * (10 * Real.log (|τ| + 3) + L_bc) / η + 1 ≤ A * Real.log (|τ| + 3) ^ (9 : ℕ) := by
        have h1 : 80 * (10 * Real.log (|τ| + 3) + L_bc) / η =
            (800 * Real.log (|τ| + 3) + 80 * L_bc) * (1 / η) := by ring
        rw [h1]
        have h2 : (800 * Real.log (|τ| + 3) + 80 * L_bc) * (1 / η) ≤
            (800 / c + 80 * L_bc / c) * Real.log (|τ| + 3) ^ (2 : ℕ) := by
          have hstep1 : (800 * Real.log (|τ| + 3) + 80 * L_bc) * (1 / η) ≤
              (800 * Real.log (|τ| + 3) + 80 * L_bc) * ((1 / c) * Real.log (|τ| + 3) ^ (1 : ℕ)) :=
            mul_le_mul_of_nonneg_left hinvη_le (by positivity)
          have hle12 : Real.log (|τ| + 3) ^ (1 : ℕ) ≤ Real.log (|τ| + 3) ^ (2 : ℕ) :=
            pow_le_pow_right₀ hlog3_ge1 (by norm_num)
          have hstep2 : (80 * L_bc / c) * Real.log (|τ| + 3) ^ (1 : ℕ) ≤
              (80 * L_bc / c) * Real.log (|τ| + 3) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_left hle12 (by positivity)
          have hdist : (800 * Real.log (|τ| + 3) + 80 * L_bc) * ((1 / c) * Real.log (|τ| + 3) ^ (1 : ℕ)) =
              (800 / c) * Real.log (|τ| + 3) ^ (2 : ℕ) + (80 * L_bc / c) * Real.log (|τ| + 3) ^ (1 : ℕ) := by ring
          have hrhs : (800 / c + 80 * L_bc / c) * Real.log (|τ| + 3) ^ (2 : ℕ) =
              (800 / c) * Real.log (|τ| + 3) ^ (2 : ℕ) + (80 * L_bc / c) * Real.log (|τ| + 3) ^ (2 : ℕ) := by ring
          linarith only [hstep1, hstep2, hdist, hrhs]
        have h3 : Real.log (|τ| + 3) ^ (2 : ℕ) ≤ Real.log (|τ| + 3) ^ (9 : ℕ) :=
          pow_le_pow_right₀ hlog3_ge1 (by norm_num)
        have h4 : (1 : ℝ) ≤ Real.log (|τ| + 3) ^ (9 : ℕ) := one_le_pow₀ hlog3_ge1
        have hA2 : 800 / c + 80 * L_bc / c + 1 ≤ A := by
          have ha : 100000 / c + 80 * L_bc / c + 10 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
          have hb : 800 / c ≤ 100000 / c := div_le_div_of_nonneg_right (by norm_num) hc_pos.le
          linarith only [ha, hb]
        have h3m := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 800 / c + 80 * L_bc / c by positivity)
        calc (800 * Real.log (|τ| + 3) + 80 * L_bc) * (1 / η) + 1
            ≤ (800 / c + 80 * L_bc / c) * Real.log (|τ| + 3) ^ (9 : ℕ) + 1 * Real.log (|τ| + 3) ^ (9 : ℕ) := by
              linarith only [h2, h3m, h4]
          _ = (800 / c + 80 * L_bc / c + 1) * Real.log (|τ| + 3) ^ (9 : ℕ) := by ring
          _ ≤ A * Real.log (|τ| + 3) ^ (9 : ℕ) := mul_le_mul_of_nonneg_right hA2 (by positivity)
      calc ‖g ((σ : ℂ) + Complex.I * (τ : ℂ))‖
          ≤ ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ)) /
              riemannZeta ((σ : ℂ) + Complex.I * (τ : ℂ))‖ + 1 := hgtri
        _ ≤ 80 * (10 * Real.log (|τ| + 3) + L_bc) / η + 1 := by exact add_le_add hld_le le_rfl
        _ ≤ A * Real.log (|τ| + 3) ^ (9 : ℕ) := hfinal


end Helpers

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1

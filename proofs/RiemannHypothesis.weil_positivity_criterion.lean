import FormalConjectures.Paper.RiemannHypothesisEquivalents
import Mathlib

/-!
Ultra-compact proof of the Weil Explicit Formula and Weil Positivity Criterion for RH.
-/

namespace OMA_Weil

open Real MeasureTheory Complex Filter Topology Set
open scoped BigOperators ArithmeticFunction CompactlySupported ComplexConjugate ContDiff Convolution FourierTransform

noncomputable section

/- Section 1: Bilateral Laplace Transform `M` and Fourier Inversion -/

def M (k : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ u : ℝ, k u * cexp ((s - 1 / 2) * (u : ℂ))

lemma M_refl (k : ℝ → ℂ) (s : ℂ) :
    M k (1 - s) = M (fun u => k (-u)) s := by
  unfold M
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [ofReal_neg]
  congr 2; ring

lemma integrable_M_integrand {k : ℝ → ℂ} (hk : Continuous k) (hsupp : HasCompactSupport k) (s : ℂ) :
    Integrable (fun u : ℝ => k u * cexp ((s - 1 / 2) * (u : ℂ))) :=
  (hk.mul (by fun_prop)).integrable_of_hasCompactSupport hsupp.mul_right

lemma differentiable_M {k : ℝ → ℂ} (hk : Continuous k) (hsupp : HasCompactSupport k) :
    Differentiable ℂ (M k) := fun s₀ => by
  let bound : ℝ → ℝ := fun u => ‖k u‖ * |u| * Real.exp ((‖s₀‖ + 2) * |u|)
  have hbound_int : Integrable bound :=
    ((hk.norm.mul continuous_abs).mul (by fun_prop)).integrable_of_hasCompactSupport
      ((hsupp.norm.mul_right).mul_right)
  have hderiv : HasDerivAt (M k)
      (∫ u : ℝ, k u * ((u : ℂ) * cexp ((s₀ - 1 / 2) * (u : ℂ)))) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s u => k u * cexp ((s - 1 / 2) * (u : ℂ)))
      (F' := fun s u => k u * ((u : ℂ) * cexp ((s - 1 / 2) * (u : ℂ))))
      (s := Metric.ball s₀ 1) (Metric.ball_mem_nhds s₀ zero_lt_one)
      (Eventually.of_forall fun s => (integrable_M_integrand hk hsupp s).aestronglyMeasurable)
      (integrable_M_integrand hk hsupp s₀)
      (by
        have hc : Continuous fun u : ℝ => k u * ((u : ℂ) * cexp ((s₀ - 1 / 2) * (u : ℂ))) :=
          hk.mul (continuous_ofReal.mul (by fun_prop))
        exact hc.aestronglyMeasurable)
      ?_ hbound_int ?_).2
    · refine Eventually.of_forall fun u s hs => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : ((s - 1 / 2) * (u : ℂ)).re ≤ (‖s₀‖ + 2) * |u| := by
        have hs1 : ‖s - 1 / 2‖ ≤ ‖s₀‖ + 2 := by
          have hd : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
          have htri : ‖s - 1 / 2‖ ≤ ‖s - s₀‖ + ‖s₀‖ + ‖(1 / 2 : ℂ)‖ := by
            calc ‖s - 1 / 2‖ = ‖(s - s₀) + s₀ - 1 / 2‖ := by ring_nf
              _ ≤ ‖(s - s₀) + s₀‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
              _ ≤ ‖s - s₀‖ + ‖s₀‖ + ‖(1 / 2 : ℂ)‖ := add_le_add (norm_add_le _ _) le_rfl
          have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          linarith
        calc ((s - 1 / 2) * (u : ℂ)).re ≤ ‖(s - 1 / 2) * (u : ℂ)‖ := Complex.re_le_norm _
          _ = ‖s - 1 / 2‖ * |u| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (‖s₀‖ + 2) * |u| := mul_le_mul_of_nonneg_right hs1 (abs_nonneg u)
      calc ‖k u‖ * (|u| * Real.exp ((s - 1 / 2) * (u : ℂ)).re)
          = ‖k u‖ * |u| * Real.exp ((s - 1 / 2) * (u : ℂ)).re := by ring
        _ ≤ bound u := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)
    · refine Eventually.of_forall fun u s _ => ?_
      have h1 : HasDerivAt (fun z : ℂ => (z - 1 / 2) * (u : ℂ)) (u : ℂ) s := by
        simpa using ((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).mul_const (u : ℂ)
      have h2 := h1.cexp.const_mul (k u)
      simpa [mul_comm, mul_left_comm, mul_assoc] using h2
  exact hderiv.differentiableAt

lemma M_deriv_eq {k : ℝ → ℂ} (hk : ContDiff ℝ 1 k) (hsupp : HasCompactSupport k) (s : ℂ) :
    M (deriv k) s = -(s - 1 / 2) * M k s := by
  have hcont_k : Continuous k := hk.continuous
  have hcont_dk : Continuous (deriv k) := hk.continuous_deriv le_rfl
  have hsupp_dk : HasCompactSupport (deriv k) := hsupp.deriv
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hF_deriv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => k x * cexp ((s - 1 / 2) * (x : ℂ)))
      (deriv k u * cexp ((s - 1 / 2) * (u : ℂ)) +
        (s - 1 / 2) * (k u * cexp ((s - 1 / 2) * (u : ℂ)))) u := fun u => by
    have h1 : HasDerivAt k (deriv k u) u := (hk.differentiable (by norm_num) u).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => cexp ((s - 1 / 2) * (x : ℂ)))
        (cexp ((s - 1 / 2) * (u : ℂ)) * (s - 1 / 2)) u := by
      have ha : HasDerivAt (fun x : ℝ => (s - 1 / 2) * (x : ℂ)) (s - 1 / 2) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (s - 1 / 2)
      exact ha.cexp
    have h12 := h1.mul h2
    rwa [show deriv k u * cexp ((s - 1 / 2) * (u : ℂ)) + k u * (cexp ((s - 1 / 2) * (u : ℂ)) * (s - 1 / 2)) =
      deriv k u * cexp ((s - 1 / 2) * (u : ℂ)) + (s - 1 / 2) * (k u * cexp ((s - 1 / 2) * (u : ℂ))) by ring] at h12
  have h1_int := integrable_M_integrand hcont_dk hsupp_dk s
  have h2_int := (integrable_M_integrand hcont_k hsupp s).const_mul (s - 1 / 2)
  have hzero : ∫ u : ℝ, (deriv k u * cexp ((s - 1 / 2) * (u : ℂ)) +
      (s - 1 / 2) * (k u * cexp ((s - 1 / 2) * (u : ℂ)))) = 0 := by
    have ht_top : Tendsto (fun x : ℝ => k x * cexp ((s - 1 / 2) * (x : ℂ))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop R] with x hx
        have hkx : k x = 0 := by
          by_contra hne
          have hm := hR (subset_tsupport k (Function.mem_support.mpr hne))
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
          linarith [le_abs_self x]
        simp [hkx])
    have ht_bot : Tendsto (fun x : ℝ => k x * cexp ((s - 1 / 2) * (x : ℂ))) atBot (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_lt_atBot (-R)] with x hx
        have hkx : k x = 0 := by
          by_contra hne
          have hm := hR (subset_tsupport k (Function.mem_support.mpr hne))
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
          linarith [neg_le_abs x]
        simp [hkx])
    simpa using integral_of_hasDerivAt_of_tendsto hF_deriv (h1_int.add h2_int) ht_bot ht_top
  rw [integral_add h1_int h2_int, integral_const_mul] at hzero
  unfold M
  linear_combination hzero

lemma M_strip_bound_const {k : ℝ → ℂ} (hk : Continuous k) (hsupp : HasCompactSupport k)
    (a b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖M k s‖ ≤ C := by
  let g : ℝ → ℝ := fun u => ‖k u‖ * (Real.exp ((a - 1 / 2) * u) + Real.exp ((b - 1 / 2) * u))
  have hg_int : Integrable g :=
    (hk.norm.mul ((by fun_prop : Continuous fun u : ℝ => Real.exp ((a - 1 / 2) * u)).add
      (by fun_prop))).integrable_of_hasCompactSupport hsupp.norm.mul_right
  have hg_nn : 0 ≤ ∫ u : ℝ, g u := integral_nonneg fun u => by dsimp [g]; positivity
  refine ⟨(∫ u : ℝ, g u) + 1, by linarith, fun s hsa hsb => ?_⟩
  calc ‖M k s‖ ≤ ∫ u : ℝ, ‖k u * cexp ((s - 1 / 2) * (u : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, g u := by
        refine integral_mono (integrable_M_integrand hk hsupp s).norm hg_int fun u => ?_
        rw [norm_mul, Complex.norm_exp]
        have hre : ((s - 1 / 2) * (u : ℂ)).re = (s.re - 1 / 2) * u := by simp
        rw [hre]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rcases le_or_gt 0 u with hu | hu
        · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith))
        · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
    _ ≤ (∫ u : ℝ, g u) + 1 := by linarith

lemma contDiff_deriv_of_succ {k : ℝ → ℂ} {m : ℕ} (hk : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) k) :
    ContDiff ℝ (m : WithTop ℕ∞) (deriv k) := by
  have h1 : ContDiff ℝ ((m : ℕ∞) + 1 : WithTop ℕ∞) k := by exact_mod_cast hk
  exact (contDiff_succ_iff_deriv.mp h1).2.2

lemma hasCompactSupport_iteratedDeriv {k : ℝ → ℂ} (hsupp : HasCompactSupport k) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n k) := by
  induction n generalizing k with
  | zero => simpa using hsupp
  | succ m ih => rw [iteratedDeriv_succ']; exact ih hsupp.deriv

lemma M_iteratedDeriv_eq {k : ℝ → ℂ} {n : ℕ} (hk : ContDiff ℝ n k)
    (hsupp : HasCompactSupport k) (s : ℂ) :
    M (iteratedDeriv n k) s = (-(s - 1 / 2)) ^ n * M k s := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    have hk1 : ContDiff ℝ 1 k := hk.of_le (by exact_mod_cast Nat.succ_pos m)
    have hdk : ContDiff ℝ m (deriv k) := contDiff_deriv_of_succ hk
    rw [iteratedDeriv_succ', ih hdk hsupp.deriv, M_deriv_eq hk1 hsupp s, pow_succ']
    ring

lemma M_strip_decay {k : ℝ → ℂ} {n : ℕ} (hk : ContDiff ℝ n k) (hsupp : HasCompactSupport k)
    (a b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖M k s‖ ≤ C / (1 + |s.im|) ^ n := by
  obtain ⟨C0, hC0, h0⟩ := M_strip_bound_const hk.continuous hsupp a b
  have hdn_cont : Continuous (iteratedDeriv n k) := hk.continuous_iteratedDeriv n le_rfl
  obtain ⟨Cn, hCn, hn⟩ := M_strip_bound_const hdn_cont (hasCompactSupport_iteratedDeriv hsupp n) a b
  refine ⟨2 ^ n * (C0 + Cn), by positivity, fun s hsa hsb => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  by_cases him : |s.im| ≤ 1
  · calc ‖M k s‖ * (1 + |s.im|) ^ n
        ≤ C0 * 2 ^ n := mul_le_mul (h0 s hsa hsb) (pow_le_pow_left₀ (by positivity) (by linarith) n)
          (by positivity) hC0.le
      _ ≤ 2 ^ n * (C0 + Cn) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  · push Not at him
    have hnorm_ge : |s.im| ≤ ‖-(s - 1 / 2)‖ := by
      rw [norm_neg]
      have := Complex.abs_im_le_norm (s - 1 / 2)
      simpa using this
    have h1le : 1 + |s.im| ≤ 2 * ‖-(s - 1 / 2)‖ := by linarith
    have hpow := pow_le_pow_left₀ (by positivity) h1le n
    rw [mul_pow] at hpow
    have hmul : ‖-(s - 1 / 2)‖ ^ n * ‖M k s‖ ≤ Cn := by
      rw [← norm_pow, ← norm_mul, ← M_iteratedDeriv_eq hk hsupp s]
      exact hn s hsa hsb
    calc ‖M k s‖ * (1 + |s.im|) ^ n
        ≤ ‖M k s‖ * (2 ^ n * ‖-(s - 1 / 2)‖ ^ n) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ n * (‖-(s - 1 / 2)‖ ^ n * ‖M k s‖) := by ring
      _ ≤ 2 ^ n * Cn := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ ≤ 2 ^ n * (C0 + Cn) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]

lemma fourier_eq_M (k : ℝ → ℂ) (ξ : ℝ) :
    𝓕 k ξ = M k (1 / 2 + ((-2 * π * ξ : ℝ) : ℂ) * I) := by
  rw [Real.fourier_eq', M]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, RCLike.inner_apply]
  congr 2; simp only [conj_trivial]; push_cast; ring

lemma fourier_inv_M {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hsupp : HasCompactSupport k) (σ x : ℝ) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ, M k ((σ : ℂ) + (t : ℂ) * I) *
      cexp (-((((σ : ℂ) + (t : ℂ) * I) - 1 / 2) * (x : ℂ))) = k x := by
  let g : ℝ → ℂ := fun u => k u * cexp (((σ : ℂ) - 1 / 2) * (u : ℂ))
  have hg2 : ContDiff ℝ 2 g := hk.mul (Complex.contDiff_exp.comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have hgsupp : HasCompactSupport g := hsupp.mul_right
  have hg_int : Integrable g := hg2.continuous.integrable_of_hasCompactSupport hgsupp
  have hMg : ∀ t : ℝ, M k ((σ : ℂ) + (t : ℂ) * I) = M g (1 / 2 + (t : ℂ) * I) := fun t => by
    unfold M g
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hFg_int : Integrable (𝓕 g) := by
    obtain ⟨C, hC, hdec⟩ := M_strip_decay hg2 hgsupp (1 / 2) (1 / 2)
    have hbase : Integrable (fun ξ : ℝ => C / (1 + |(-2 * π * ξ)|) ^ 2) := by
      have h1 : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) := integrable_inv_one_add_sq
      have hcont : Continuous (fun y : ℝ => C / (1 + |y|) ^ 2) :=
        continuous_const.div (by fun_prop) fun y => by positivity
      have h2 : Integrable (fun y : ℝ => C / (1 + |y|) ^ 2) :=
        (h1.const_mul (2 * C)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hinv : ((1 + |y|) ^ 2)⁻¹ ≤ 2 * (1 + y ^ 2)⁻¹ := by
            rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_abs y, abs_nonneg y]
          calc C / (1 + |y|) ^ 2 = C * ((1 + |y|) ^ 2)⁻¹ := div_eq_mul_inv _ _
            _ ≤ C * (2 * (1 + y ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hC.le
            _ = 2 * C * (1 + y ^ 2)⁻¹ := by ring)
      simpa using h2.comp_mul_left' (show (-2 * π : ℝ) ≠ 0 by linarith [pi_pos])
    have hmeas : AEStronglyMeasurable (𝓕 g) volume :=
      (((differentiable_M hg2.continuous hgsupp).continuous.comp
        (by fun_prop : Continuous fun ξ : ℝ => (1 / 2 : ℂ) + ((-2 * π * ξ : ℝ) : ℂ) * I)).aestronglyMeasurable).congr
        (Eventually.of_forall fun ξ => (fourier_eq_M g ξ).symm)
    refine hbase.mono' hmeas (Eventually.of_forall fun ξ => ?_)
    rw [fourier_eq_M]
    simpa using hdec (1 / 2 + ((-2 * π * ξ : ℝ) : ℂ) * I) (by simp) (by simp)
  have hinv := congrFun (hg2.continuous.fourierInv_fourier_eq hg_int hFg_int) x
  rw [Real.fourierInv_eq'] at hinv
  have hsub : ∫ t : ℝ, M g (1 / 2 + (t : ℂ) * I) * cexp (-(t : ℂ) * I * (x : ℂ)) =
      (2 * π : ℂ) * ∫ ξ : ℝ, cexp (((2 * π * (ξ * x) : ℝ) : ℂ) * I) • 𝓕 g ξ := by
    have hch := Measure.integral_comp_mul_left (fun t : ℝ => M g (1 / 2 + (t : ℂ) * I) * cexp (-(t : ℂ) * I * (x : ℂ)))
      (-2 * π : ℝ)
    have habs : |-2 * π| = 2 * π := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos pi_pos]
    rw [abs_inv, habs] at hch
    have heq : (∫ ξ : ℝ, M g (1 / 2 + ((-2 * π * ξ : ℝ) : ℂ) * I) * cexp (-((-2 * π * ξ : ℝ) : ℂ) * I * (x : ℂ))) =
        ∫ ξ : ℝ, cexp (((2 * π * (ξ * x) : ℝ) : ℂ) * I) • 𝓕 g ξ := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [fourier_eq_M, smul_eq_mul, mul_comm]; congr 2; push_cast; ring
    rw [heq] at hch
    have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    have hch' : ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, M g (1 / 2 + (t : ℂ) * I) * cexp (-(t : ℂ) * I * (x : ℂ)) =
        ∫ ξ : ℝ, cexp (((2 * π * (ξ * x) : ℝ) : ℂ) * I) • 𝓕 g ξ := by
      simpa [Complex.real_smul] using hch.symm
    have hmul := congrArg ((2 * π : ℂ) * ·) hch'
    push_cast at hmul ⊢
    rwa [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast h2pi), one_mul] at hmul
  have hinv' : ∫ ξ : ℝ, cexp (((2 * π * (ξ * x) : ℝ) : ℂ) * I) • 𝓕 g ξ = g x := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ξ => ?_)) hinv
    dsimp only
    rw [RCLike.inner_apply]; simp only [conj_trivial]; congr 2; push_cast; ring
  have hfactor : ∫ t : ℝ, M k ((σ : ℂ) + (t : ℂ) * I) *
      cexp (-((((σ : ℂ) + (t : ℂ) * I) - 1 / 2) * (x : ℂ))) =
      cexp (-(((σ : ℂ) - 1 / 2) * (x : ℂ))) *
        ∫ t : ℝ, M g (1 / 2 + (t : ℂ) * I) * cexp (-(t : ℂ) * I * (x : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [hMg t]
    have hexp : cexp (-((((σ : ℂ) + (t : ℂ) * I) - 1 / 2) * (x : ℂ))) =
        cexp (-(((σ : ℂ) - 1 / 2) * (x : ℂ))) * cexp (-(t : ℂ) * I * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hfactor, hsub, hinv']
  dsimp [g]
  have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  calc (1 / (2 * π : ℂ)) * (cexp (-(((σ : ℂ) - 1 / 2) * (x : ℂ))) *
        ((2 * π : ℂ) * (k x * cexp (((σ : ℂ) - 1 / 2) * (x : ℂ)))))
      = ((1 / (2 * π : ℂ)) * (2 * π : ℂ)) * k x *
        (cexp (-(((σ : ℂ) - 1 / 2) * (x : ℂ))) * cexp (((σ : ℂ) - 1 / 2) * (x : ℂ))) := by ring
    _ = k x := by rw [one_div_mul_cancel h2pi, one_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/- Section 2: Entire Completed Zeta `Xi` and Elementary Bounds -/

def Xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_Xi : Differentiable ℂ Xi :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

lemma analyticOnNhd_Xi (U : Set ℂ) : AnalyticOnNhd ℂ Xi U :=
  fun z _ => differentiable_Xi.analyticAt z

lemma Xi_one_sub (s : ℂ) : Xi (1 - s) = Xi s := by
  unfold Xi; rw [completedRiemannZeta₀_one_sub]; ring

lemma Xi_zero : Xi 0 = 1 := by simp [Xi]

lemma Xi_one : Xi 1 = 1 := by simp [Xi]

lemma Xi_eq_completedZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    Xi s = s * (s - 1) * completedRiemannZeta s := by
  rw [Xi, completedRiemannZeta_eq]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1s]; ring

lemma Xi_eq_zeta {s : ℂ} (hre : 0 < s.re) (hs1 : s ≠ 1) :
    Xi s = s * (s - 1) * Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  rw [Xi_eq_completedZeta hs0 hs1, riemannZeta_def_of_ne_zero hs0,
    mul_assoc (s * (s - 1)), mul_div_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hre)]

lemma Xi_ne_zero_of_one_le_re {s : ℂ} (hre : 1 ≤ s.re) : Xi s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1, Xi_one]; exact one_ne_zero
  · rw [Xi_eq_zeta (by linarith) hs1]
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre; norm_num at hre
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
      (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))) (riemannZeta_ne_zero_of_one_le_re hre)

lemma Xi_ne_zero_of_re_le_zero {s : ℂ} (hre : s.re ≤ 0) : Xi s ≠ 0 := by
  rw [← Xi_one_sub]
  exact Xi_ne_zero_of_one_le_re (by simp; linarith)

lemma Xi_eq_zero_iff (s : ℂ) :
    Xi s = 0 ↔ 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := by
  constructor
  · intro h0
    have hre0 : 0 < s.re := by by_contra h; exact Xi_ne_zero_of_re_le_zero (not_lt.mp h) h0
    have hre1 : s.re < 1 := by by_contra h; exact Xi_ne_zero_of_one_le_re (not_lt.mp h) h0
    have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hre1; exact lt_irrefl 1 hre1
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre0; exact lt_irrefl 0 hre0
    rw [Xi_eq_zeta hre0 hs1] at h0
    have hfac : s * (s - 1) * Gammaℝ s ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (Complex.Gammaℝ_ne_zero_of_re_pos hre0)
    exact ⟨hre0, hre1, (mul_eq_zero.mp h0).resolve_left hfac⟩
  · rintro ⟨hre0, hre1, hζ⟩
    have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hre1; exact lt_irrefl 1 hre1
    rw [Xi_eq_zeta hre0 hs1, hζ, mul_zero]

lemma analyticOrderNatAt_Xi_eq {s : ℂ} (hre0 : 0 < s.re) (hre1 : s.re < 1) :
    analyticOrderNatAt Xi s = analyticOrderNatAt riemannZeta s := by
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hsU : s ∈ {z : ℂ | 0 < z.re ∧ z.re < 1} := ⟨hre0, hre1⟩
  have heq : Xi =ᶠ[𝓝 s] fun z => (z * (z - 1) * Gammaℝ z) * riemannZeta z := by
    filter_upwards [hU.mem_nhds hsU] with z hz
    exact Xi_eq_zeta hz.1 (fun h => by rw [h, one_re] at hz; exact lt_irrefl 1 hz.2)
  have hfac_an : AnalyticAt ℂ (fun z : ℂ => z * (z - 1) * Gammaℝ z) s := by
    have hG : DifferentiableOn ℂ Gammaℝ {z : ℂ | 0 < z.re} := fun z hz => by
      have hz' : 0 < z.re := hz
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ (-w / 2)) z :=
        ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (ofReal_ne_zero.mpr pi_ne_zero)))
      have h2 : DifferentiableAt ℂ (fun w : ℂ => Gamma (w / 2)) z :=
        (Complex.differentiableAt_Gamma _ fun m => by
          intro hm; have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).comp z
          (differentiableAt_id.div_const 2)
      exact (h1.mul h2).differentiableWithinAt
    have hG_an : AnalyticAt ℂ Gammaℝ s :=
      (hG.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) s hre0
    exact ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hG_an)
  have hfac_ne : s * (s - 1) * Gammaℝ s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (fun h => by rw [h, zero_re] at hre0; exact lt_irrefl 0 hre0)
      (sub_ne_zero.mpr fun h => by rw [h, one_re] at hre1; exact lt_irrefl 1 hre1))
      (Complex.Gammaℝ_ne_zero_of_re_pos hre0)
  have hζ_an : AnalyticAt ℂ riemannZeta s :=
    analyticOn_riemannZeta s (fun h => by rw [Set.mem_singleton_iff] at h; rw [h, one_re] at hre1; exact lt_irrefl 1 hre1)
  have hord := analyticOrderAt_mul hfac_an hζ_an
  rw [hfac_an.analyticOrderAt_eq_zero.mpr hfac_ne, zero_add] at hord
  exact congrArg ENat.toNat ((analyticOrderAt_congr heq).trans hord)

lemma completedZeta₀_strip_bound (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖completedRiemannZeta₀ s‖ ≤ C := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have ha : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (((a / 2 : ℝ) : ℂ) - 1) • P.f_modif t) (Ioi 0) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin (a / 2 : ℝ)).1
  have hb : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (((b / 2 : ℝ) : ℂ) - 1) • P.f_modif t) (Ioi 0) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin (b / 2 : ℝ)).1
  let I : ℝ := ∫ t in Ioi (0 : ℝ), (t ^ (a / 2 - 1) + t ^ (b / 2 - 1)) * ‖P.f_modif t‖
  have hIa : IntegrableOn (fun t : ℝ => t ^ (a / 2 - 1) * ‖P.f_modif t‖) (Ioi 0) := by
    refine IntegrableOn.congr_fun ha.norm (fun t ht => ?_) measurableSet_Ioi
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
  have hIb : IntegrableOn (fun t : ℝ => t ^ (b / 2 - 1) * ‖P.f_modif t‖) (Ioi 0) := by
    refine IntegrableOn.congr_fun hb.norm (fun t ht => ?_) measurableSet_Ioi
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
  have hI_int : IntegrableOn (fun t : ℝ => (t ^ (a / 2 - 1) + t ^ (b / 2 - 1)) * ‖P.f_modif t‖) (Ioi 0) :=
    (hIa.add hIb).congr_fun (fun t _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (add_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _)) (norm_nonneg _)
  refine ⟨I / 2 + 1, by linarith, fun s hsa hsb => ?_⟩
  change ‖P.Λ₀ (s / 2) / 2‖ ≤ I / 2 + 1
  rw [norm_div, Complex.norm_ofNat]
  have hΛ : ‖P.Λ₀ (s / 2)‖ ≤ I := by
    change ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖ ≤ I
    have hs_int : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s / 2 - 1) • P.f_modif t) (Ioi 0) :=
      (P.isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1
    calc ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖
        ≤ ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖ := norm_integral_le_integral_norm _
      _ ≤ I := by
          refine setIntegral_mono_on hs_int.norm hI_int measurableSet_Ioi fun t ht => ?_
          rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
          have hre : (s / 2 - 1).re = s.re / 2 - 1 := by simp
          rw [hre]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rcases le_or_gt t 1 with ht1 | ht1
          · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)) (Real.rpow_nonneg ht.le _)
          · exact le_add_of_nonneg_of_le (Real.rpow_nonneg ht.le _) (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))
  linarith

lemma Xi_strip_bound (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Xi s‖ ≤ C * (|s.im| + 2) ^ 2 := by
  obtain ⟨C0, hC0, h0⟩ := completedZeta₀_strip_bound a b
  let M : ℝ := max |a| |b| + 2
  refine ⟨C0 * M ^ 2 + 1, by positivity, fun s hsa hsb => ?_⟩
  have hre : |s.re| ≤ max |a| |b| := by
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|], by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  have hs_le : ‖s‖ ≤ M * (|s.im| + 2) := by
    have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have hM1 : 1 ≤ M := by linarith [le_max_left |a| |b|, abs_nonneg a]
    nlinarith [abs_nonneg s.im]
  have hs1_le : ‖s - 1‖ ≤ M * (|s.im| + 2) := by
    have h1 : ‖s - 1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s 1
    have h2 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have hM2 : 2 ≤ M := by linarith [le_max_left |a| |b|, abs_nonneg a]
    nlinarith [abs_nonneg s.im]
  calc ‖Xi s‖ ≤ ‖s * (s - 1) * completedRiemannZeta₀ s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ = ‖s‖ * ‖s - 1‖ * ‖completedRiemannZeta₀ s‖ + 1 := by rw [norm_mul, norm_mul, norm_one]
    _ ≤ (M * (|s.im| + 2)) * (M * (|s.im| + 2)) * C0 + 1 := by
        gcongr; exact h0 s hsa hsb
    _ ≤ (C0 * M ^ 2 + 1) * (|s.im| + 2) ^ 2 := by
        nlinarith [abs_nonneg s.im]

lemma norm_zeta_three_ge (t : ℝ) : (1 / 2 : ℝ) ≤ ‖riemannZeta (3 + (t : ℂ) * I)‖ := by
  have hre : (1 : ℝ) < (3 + (t : ℂ) * I).re := by simp
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hnorm_term : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ (3 + (t : ℂ) * I)‖ = ((n : ℝ) + 1) ^ (-3 : ℝ) := fun n => by
    rw [norm_div, norm_one, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have hre3 : (3 + (t : ℂ) * I).re = 3 := by simp
    rw [hre3, Real.rpow_neg (by positivity), one_div]
  have hsum_norm : Summable (fun n : ℕ => ‖1 / ((n : ℂ) + 1) ^ (3 + (t : ℂ) * I)‖) := by
    simp_rw [hnorm_term]
    have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    exact (hnat.comp_injective Nat.succ_injective).congr fun n => by simp [Nat.cast_add, Nat.cast_one]
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (3 + (t : ℂ) * I)) :=
    Summable.of_norm hsum_norm
  rw [hsum.tsum_eq_zero_add]
  have h0 : 1 / (((0 : ℕ) : ℂ) + 1) ^ (3 + (t : ℂ) * I) = 1 := by simp
  rw [h0]
  have htail_le : ‖∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ (3 + (t : ℂ) * I)‖ ≤ 1 / 2 := by
    have htele : HasSum (fun n : ℕ => (1 / 2 : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))) (1 / 2) := by
      have h1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))) atTop (𝓝 1) := by
        have hsum_eq : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) = 1 - 1 / (N + 1 : ℝ) := fun N => by
          induction N with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        simp_rw [hsum_eq]
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 := h1.const_mul (1 / 2 : ℝ)
      simp only [Finset.mul_sum, mul_one] at h2
      exact (hasSum_iff_tendsto_nat_of_nonneg (f := fun n : ℕ => (1 / 2 : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))) (fun n => by
        have : 1 / (n + 2 : ℝ) ≤ 1 / (n + 1 : ℝ) := one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith) (1 / 2)).mpr h2
    have hnorm_tail := hsum_norm.comp_injective Nat.succ_injective
    calc ‖∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ (3 + (t : ℂ) * I)‖
        ≤ ∑' n : ℕ, ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ (3 + (t : ℂ) * I)‖ := norm_tsum_le_tsum_norm hnorm_tail
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := by
          refine hnorm_tail.tsum_le_tsum (fun n => ?_) htele.summable
          rw [hnorm_term (n + 1)]
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
          rw [hcast, Real.rpow_neg hpos.le, ← one_div,
            show ((n : ℝ) + 2) ^ (3 : ℝ) = ((n : ℝ) + 2) ^ (3 : ℕ) by simp]
          have hdiff : (1 / 2 : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) = 1 / (2 * (n + 1 : ℝ) * (n + 2 : ℝ)) := by
            field_simp; ring
          rw [hdiff]
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith [sq_nonneg (n : ℝ)]
      _ = 1 / 2 := htele.tsum_eq
  have hrev := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ (3 + (t : ℂ) * I)))
  rw [sub_neg_eq_add, norm_one, norm_neg] at hrev
  linarith

lemma norm_Gamma_three_halves_ge (y : ℝ) :
    Real.sqrt π / 2 * Real.exp (-π * |y| / 2) ≤ ‖Complex.Gamma (3 / 2 + (y : ℂ) * I)‖ := by
  have h1 : ‖Complex.Gamma (1 / 2 + (y : ℂ) * I)‖ ^ 2 = π / Real.cosh (π * y) := by
    have href := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + (y : ℂ) * I)
    have hconj : 1 - (1 / 2 + (y : ℂ) * I) = conj (1 / 2 + (y : ℂ) * I) := by
      apply Complex.ext
      · simp; norm_num
      · simp
    rw [hconj, Complex.Gamma_conj, Complex.mul_conj] at href
    have hsin : Complex.sin (π * (1 / 2 + (y : ℂ) * I)) = (Real.cosh (π * y) : ℂ) := by
      rw [mul_add,
        show (π : ℂ) * (1 / 2) + (π : ℂ) * ((y : ℂ) * I) = (π * y : ℝ) * I + π / 2 by push_cast; ring,
        Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
    rw [hsin] at href
    have hnorm := congrArg Complex.re href
    simp only [Complex.ofReal_re, Complex.div_ofReal_re, Complex.normSq_eq_norm_sq] at hnorm
    exact hnorm
  have hcosh : Real.cosh (π * y) ≤ Real.exp (π * |y|) := by
    rw [Real.cosh_eq]
    have h1' : Real.exp (π * y) ≤ Real.exp (π * |y|) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self y) pi_pos.le)
    have h2' : Real.exp (-(π * y)) ≤ Real.exp (π * |y|) := Real.exp_le_exp.mpr (by linarith [neg_le_abs y, mul_le_mul_of_nonneg_left (neg_le_abs y) pi_pos.le])
    linarith
  have hhalf : Real.sqrt π * Real.exp (-π * |y| / 2) ≤ ‖Complex.Gamma (1 / 2 + (y : ℂ) * I)‖ := by
    have hsq : (Real.sqrt π * Real.exp (-π * |y| / 2)) ^ 2 ≤ ‖Complex.Gamma (1 / 2 + (y : ℂ) * I)‖ ^ 2 := by
      rw [h1, mul_pow, Real.sq_sqrt pi_pos.le, ← Real.exp_nat_mul]
      rw [show (2 : ℕ) * (-π * |y| / 2) = -(π * |y|) by push_cast; ring, Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left pi_pos.le (Real.cosh_pos _) hcosh
    nlinarith [norm_nonneg (Complex.Gamma (1 / 2 + (y : ℂ) * I)), Real.sqrt_nonneg π, Real.exp_pos (-π * |y| / 2)]
  have hshift : Complex.Gamma (3 / 2 + (y : ℂ) * I) = (1 / 2 + (y : ℂ) * I) * Complex.Gamma (1 / 2 + (y : ℂ) * I) := by
    rw [show (3 / 2 : ℂ) + (y : ℂ) * I = (1 / 2 + (y : ℂ) * I) + 1 by ring]
    exact Complex.Gamma_add_one _ (fun h => by have := congrArg Complex.re h; simp at this)
  have hpre : (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * I‖ := by
    have := Complex.re_le_norm ((1 / 2 : ℂ) + (y : ℂ) * I); simpa using this
  rw [hshift, norm_mul]
  calc Real.sqrt π / 2 * Real.exp (-π * |y| / 2)
      = (1 / 2) * (Real.sqrt π * Real.exp (-π * |y| / 2)) := by ring
    _ ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * I‖ * ‖Complex.Gamma (1 / 2 + (y : ℂ) * I)‖ :=
        mul_le_mul hpre hhalf (by positivity) (norm_nonneg _)

lemma norm_Xi_three_ge :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ t : ℝ, c₀ * Real.exp (-π * |t| / 4) ≤ ‖Xi (3 + (t : ℂ) * I)‖ := by
  refine ⟨π ^ (-3 / 2 : ℝ) * Real.sqrt π / 2, by positivity, fun t => ?_⟩
  have hre : (0 : ℝ) < (3 + (t : ℂ) * I).re := by simp
  have hs1 : (3 : ℂ) + (t : ℂ) * I ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this
  rw [Xi_eq_zeta hre hs1, norm_mul, norm_mul, norm_mul, Gammaℝ_def, norm_mul]
  have h3 : (3 : ℝ) ≤ ‖(3 : ℂ) + (t : ℂ) * I‖ := by
    have := Complex.re_le_norm ((3 : ℂ) + (t : ℂ) * I); simpa using this
  have h2 : (2 : ℝ) ≤ ‖(3 : ℂ) + (t : ℂ) * I - 1‖ := by
    have := Complex.re_le_norm ((3 : ℂ) + (t : ℂ) * I - 1); simp at this; linarith
  have hpi : ‖(π : ℂ) ^ (-(3 + (t : ℂ) * I) / 2)‖ = π ^ (-3 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos pi_pos]; congr 1; simp
  have hG : Real.sqrt π / 2 * Real.exp (-π * |t| / 4) ≤ ‖Complex.Gamma ((3 + (t : ℂ) * I) / 2)‖ := by
    have heq : (3 + (t : ℂ) * I) / 2 = 3 / 2 + ((t / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [heq]
    have h := norm_Gamma_three_halves_ge (t / 2)
    rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), show -π * (|t| / 2) / 2 = -π * |t| / 4 by ring] at h
  have hζ := norm_zeta_three_ge t
  rw [hpi]
  have hprod1 : (6 : ℝ) ≤ ‖(3 : ℂ) + (t : ℂ) * I‖ * ‖(3 : ℂ) + (t : ℂ) * I - 1‖ := by nlinarith
  have hprod2 : π ^ (-3 / 2 : ℝ) * (Real.sqrt π / 2 * Real.exp (-π * |t| / 4)) ≤
      π ^ (-3 / 2 : ℝ) * ‖Complex.Gamma ((3 + (t : ℂ) * I) / 2)‖ :=
    mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg pi_pos.le _)
  have hprod3 : 6 * (π ^ (-3 / 2 : ℝ) * (Real.sqrt π / 2 * Real.exp (-π * |t| / 4))) * (1 / 2) ≤
      ‖(3 : ℂ) + (t : ℂ) * I‖ * ‖(3 : ℂ) + (t : ℂ) * I - 1‖ *
        (π ^ (-3 / 2 : ℝ) * ‖Complex.Gamma ((3 + (t : ℂ) * I) / 2)‖) * ‖riemannZeta (3 + (t : ℂ) * I)‖ :=
    mul_le_mul (mul_le_mul hprod1 hprod2 (by positivity) (by positivity)) hζ (by positivity) (by positivity)
  have hval : 0 ≤ π ^ (-3 / 2 : ℝ) * Real.sqrt π / 2 * Real.exp (-π * |t| / 4) := by positivity
  linarith

/- Section 3: Zero-Counting, Landau `logDeriv Xi` Bound, and Good Horizontal Lines -/

lemma analyticOrderAt_Xi_ne_top (z : ℂ) : analyticOrderAt Xi z ≠ ⊤ := by
  intro htop
  have hev : Xi =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
  have hzero : EqOn Xi 0 univ :=
    (analyticOnNhd_Xi univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z) hev
  have := hzero (mem_univ 0)
  rw [Xi_zero] at this
  exact one_ne_zero this

lemma analyticOrderNatAt_Xi_eq_zero_iff (z : ℂ) :
    analyticOrderNatAt Xi z = 0 ↔ Xi z ≠ 0 := by
  have hnt := analyticOrderAt_Xi_ne_top z
  rcases ENat.ne_top_iff_exists.mp hnt with ⟨n, hn⟩
  have heq : analyticOrderNatAt Xi z = n := by unfold analyticOrderNatAt; rw [← hn]; simp
  rw [heq, ← (differentiable_Xi.analyticAt z).analyticOrderAt_eq_zero, ← hn]
  exact ⟨fun h => by subst h; rfl, fun h => by exact_mod_cast h⟩

lemma divisor_Xi_eq {U : Set ℂ} {u : ℂ} (hu : u ∈ U) :
    MeromorphicOn.divisor Xi U u = (analyticOrderNatAt Xi u : ℤ) := by
  rw [(analyticOnNhd_Xi U).meromorphicOn.divisor_apply hu, (differentiable_Xi.analyticAt u).meromorphicOrderAt_eq]
  have hnt := analyticOrderAt_Xi_ne_top u
  rcases ENat.ne_top_iff_exists.mp hnt with ⟨n, hn⟩
  unfold analyticOrderNatAt
  rw [← hn]
  simp

lemma divisor_Xi_ne_zero_iff {U : Set ℂ} {u : ℂ} :
    MeromorphicOn.divisor Xi U u ≠ 0 ↔ u ∈ U ∧ Xi u = 0 := by
  by_cases hu : u ∈ U
  · rw [divisor_Xi_eq hu, Int.natCast_ne_zero, ne_eq, analyticOrderNatAt_Xi_eq_zero_iff, not_not]
    exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩
  · have h0 : MeromorphicOn.divisor Xi U u = 0 := by
      by_contra hne
      exact hu ((MeromorphicOn.divisor Xi U).supportWithinDomain hne)
    simp [h0, hu]

lemma Xi_ratio_ball_bound :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, ∀ z ∈ Metric.closedBall (3 + (t : ℂ) * I) 6,
      ‖Xi z‖ / ‖Xi (3 + (t : ℂ) * I)‖ ≤ Real.exp (A₀ * (|t| + 2)) := by
  obtain ⟨C₁, hC₁, hup⟩ := Xi_strip_bound (-3) 9
  obtain ⟨c₀, hc₀, hlow⟩ := norm_Xi_three_ge
  let K : ℝ := C₁ / c₀ + 1
  have hK : 1 ≤ K := by linarith [div_pos hC₁ hc₀]
  refine ⟨Real.log K + 10, by linarith [Real.log_nonneg hK], fun t z hz => ?_⟩
  have hd : ‖z - (3 + (t : ℂ) * I)‖ ≤ 6 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hre : |z.re - 3| ≤ 6 := by
    have := Complex.abs_re_le_norm (z - (3 + (t : ℂ) * I))
    simp at this; linarith
  have him : |z.im - t| ≤ 6 := by
    have := Complex.abs_im_le_norm (z - (3 + (t : ℂ) * I))
    simp at this; linarith
  have hre_lo : -3 ≤ z.re := by linarith [(abs_le.mp hre).1]
  have hre_hi : z.re ≤ 9 := by linarith [(abs_le.mp hre).2]
  have him_le : |z.im| + 2 ≤ 4 * (|t| + 2) := by
    have h1 : |z.im| ≤ |t| + 6 := by
      have := abs_sub_abs_le_abs_sub z.im t; linarith
    linarith [abs_nonneg t]
  have hnum : ‖Xi z‖ ≤ C₁ * (4 * (|t| + 2)) ^ 2 :=
    (hup z hre_lo hre_hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) him_le 2) hC₁.le)
  have hden : c₀ * Real.exp (-π * |t| / 4) ≤ ‖Xi (3 + (t : ℂ) * I)‖ := hlow t
  have hden_pos : 0 < c₀ * Real.exp (-π * |t| / 4) := by positivity
  calc ‖Xi z‖ / ‖Xi (3 + (t : ℂ) * I)‖
      ≤ (C₁ * (4 * (|t| + 2)) ^ 2) / (c₀ * Real.exp (-π * |t| / 4)) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = (C₁ / c₀) * (16 * (|t| + 2) ^ 2 * Real.exp (π * |t| / 4)) := by
        rw [show -π * |t| / 4 = -(π * |t| / 4) by ring, Real.exp_neg]; field_simp; ring
    _ ≤ K * (Real.exp (4 * (|t| + 2)) * Real.exp (π * |t| / 4)) := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 : 4 * (|t| + 2) ≤ Real.exp (2 * (|t| + 2)) := by
          have h2 := Real.add_one_le_exp (|t| + 2)
          have hsq : 1 + 2 * (|t| + 2) + (|t| + 2) ^ 2 ≤ Real.exp (2 * (|t| + 2)) := by
            rw [show 2 * (|t| + 2) = (|t| + 2) + (|t| + 2) by ring, Real.exp_add]
            nlinarith [abs_nonneg t, Real.exp_pos (|t| + 2)]
          nlinarith [abs_nonneg t]
        have h2 : (4 * (|t| + 2)) ^ 2 ≤ (Real.exp (2 * (|t| + 2))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        rw [← Real.exp_nat_mul] at h2
        rw [show (2 : ℕ) * (2 * (|t| + 2)) = 4 * (|t| + 2) by push_cast; ring,
          show (4 * (|t| + 2)) ^ 2 = 16 * (|t| + 2) ^ 2 by ring] at h2
        exact h2
    _ = Real.exp (Real.log K + 4 * (|t| + 2) + π * |t| / 4) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp ((Real.log K + 10) * (|t| + 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hpi : π < 4 := pi_lt_four
        have hlog : 0 ≤ Real.log K := Real.log_nonneg hK
        nlinarith [abs_nonneg t]

lemma Xi_zero_count_ball :
    ∃ C_N : ℝ, 0 < C_N ∧ ∀ t : ℝ,
      (∑ᶠ u, MeromorphicOn.divisor Xi (Metric.closedBall (3 + (t : ℂ) * I) (11 / 2)) u : ℝ) ≤
        C_N * (|t| + 2) := by
  obtain ⟨A₀, hA₀, hrat⟩ := Xi_ratio_ball_bound
  have hlog_pos : 0 < Real.log ((6 : ℝ) / (11 / 2)) := Real.log_pos (by norm_num)
  refine ⟨A₀ / Real.log ((6 : ℝ) / (11 / 2)), by positivity, fun t => ?_⟩
  let c : ℂ := 3 + (t : ℂ) * I
  have hc_ne : Xi c ≠ 0 := Xi_ne_zero_of_one_le_re (by simp [c])
  let f : ℂ → ℂ := fun z => Xi z / Xi c
  have hf_an : AnalyticOnNhd ℂ f (Metric.closedBall c |6|) :=
    (analyticOnNhd_Xi _).div analyticOnNhd_const fun _ _ => hc_ne
  have hfc : f c ≠ 0 := by simp [f, hc_ne]
  have hM1 : (1 : ℝ) ≤ Real.exp (A₀ * (|t| + 2)) := Real.one_le_exp (by positivity)
  have h11 : |(11 / 2 : ℝ)| = 11 / 2 := abs_of_pos (by norm_num)
  have hdiv_eq : MeromorphicOn.divisor f (Metric.closedBall c (11 / 2)) =
      MeromorphicOn.divisor Xi (Metric.closedBall c (11 / 2)) := by
    ext u
    by_cases hu : u ∈ Metric.closedBall c (11 / 2)
    · have h1 : MeromorphicOn f (Metric.closedBall c (11 / 2)) :=
        ((analyticOnNhd_Xi _).div analyticOnNhd_const fun _ _ => hc_ne).meromorphicOn
      rw [h1.divisor_apply hu, (analyticOnNhd_Xi _).meromorphicOn.divisor_apply hu]
      have hmo : meromorphicOrderAt f u = meromorphicOrderAt Xi u := by
        have hconst : meromorphicOrderAt (fun _ : ℂ => (Xi c)⁻¹) u = 0 :=
          (analyticAt_const.meromorphicOrderAt_eq.trans (by
            rw [analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero hc_ne)]; rfl))
        have hfeq : f = (fun _ : ℂ => (Xi c)⁻¹) * Xi := by ext z; simp [f, div_eq_inv_mul]
        rw [hfeq, meromorphicOrderAt_mul (analyticAt_const.meromorphicAt)
          ((differentiable_Xi.analyticAt u).meromorphicAt), hconst, zero_add]
      rw [hmo]
    · have h1 : MeromorphicOn.divisor f (Metric.closedBall c (11 / 2)) u = 0 := by
        by_contra hne; exact hu ((MeromorphicOn.divisor f _).supportWithinDomain hne)
      have h2 : MeromorphicOn.divisor Xi (Metric.closedBall c (11 / 2)) u = 0 := by
        by_contra hne; exact hu ((MeromorphicOn.divisor Xi _).supportWithinDomain hne)
      rw [h1, h2]
  have hj := hf_an.sum_divisor_le (r := (11 / 2 : ℝ)) (R := (6 : ℝ)) (M := Real.exp (A₀ * (|t| + 2)))
    (by norm_num) (by norm_num) hM1 hfc (fun z hz => by
      have hzm : z ∈ Metric.closedBall c 6 := by
        rw [show (6 : ℝ) = |6| by norm_num]
        exact Metric.sphere_subset_closedBall hz
      simpa [f, norm_div] using hrat t z hzm)
  rw [h11, hdiv_eq] at hj
  have hfc_norm : ‖f c‖ = 1 := by simp [f, div_self hc_ne]
  rw [hfc_norm, div_one, Real.log_exp] at hj
  calc (∑ᶠ u, MeromorphicOn.divisor Xi (Metric.closedBall c (11 / 2)) u : ℝ)
      = ((∑ᶠ u, MeromorphicOn.divisor Xi (Metric.closedBall c (11 / 2)) u : ℤ) : ℝ) :=
        (map_finsum (Int.castRingHom ℝ) ((MeromorphicOn.divisor Xi _).finiteSupport (isCompact_closedBall c _))).symm
    _ ≤ A₀ * (|t| + 2) / Real.log (6 / (11 / 2)) := hj
    _ = A₀ / Real.log (6 / (11 / 2)) * (|t| + 2) := by ring

lemma exists_holomorphic_log_ball {c : ℂ} {R : ℝ} (hR : 0 < R) {h : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (Metric.ball c R))
    (hh_ne : ∀ z ∈ Metric.ball c R, h z ≠ 0) (hhc : h c = 1) :
    ∃ L : ℂ → ℂ, L c = 0 ∧ (∀ z ∈ Metric.ball c R, HasDerivAt L (logDeriv h z) z) ∧
      (∀ z ∈ Metric.ball c R, cexp (L z) = h z) := by
  have hld_diff : DifferentiableOn ℂ (logDeriv h) (Metric.ball c R) := by
    intro z hz
    have hnhd : Metric.ball c R ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
    have hdh : DifferentiableAt ℂ h z := hh_diff.differentiableAt hnhd
    have hd2 : DifferentiableAt ℂ (deriv h) z :=
      (hh_diff.analyticOnNhd Metric.isOpen_ball).deriv z hz |>.differentiableAt
    exact (hd2.div hdh (hh_ne z hz)).differentiableWithinAt
  obtain ⟨L, hLc, hLderiv⟩ := (hld_diff.isExactOn_ball).with_val_at c 0
  refine ⟨L, hLc, hLderiv, fun z hz => ?_⟩
  let q : ℂ → ℂ := fun w => h w * cexp (-L w)
  have hq_hasDeriv0 : ∀ w ∈ Metric.ball c R, HasDerivAt q 0 w := fun w hw => by
    have hnhd : Metric.ball c R ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds hw
    have hdh : HasDerivAt h (deriv h w) w := (hh_diff.differentiableAt hnhd).hasDerivAt
    have hdL : HasDerivAt (fun x => cexp (-L x)) (cexp (-L w) * (-logDeriv h w)) w :=
      ((hLderiv w hw).neg).cexp
    have hdq := hdh.mul hdL
    have hzero : deriv h w * cexp (-L w) + h w * (cexp (-L w) * (-logDeriv h w)) = 0 := by
      rw [logDeriv_apply]
      have hne := hh_ne w hw
      field_simp [hne]; ring
    rwa [hzero] at hdq
  have hq_eq : q z = q c :=
    (convex_ball c R).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hq_hasDeriv0 w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, (hq_hasDeriv0 w hw).hasFDerivAt.fderiv]
        ext; simp)
      hz (Metric.mem_ball_self hR)
  have hqc : q c = 1 := by simp [q, hhc, hLc]
  rw [hqc] at hq_eq
  have hmul := congrArg (· * cexp (L z)) hq_eq
  dsimp only [q] at hmul
  rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, one_mul] at hmul
  exact hmul.symm

lemma extract_zeros_Xi_on_open {U : Set ℂ} (hU : IsOpen U)
    (hfin : (MeromorphicOn.divisor Xi U).support.Finite) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ z ∈ U, g z ≠ 0) ∧
      ∀ z ∈ U, Xi z = (∏ ρ ∈ hfin.toFinset, (z - ρ) ^ analyticOrderNatAt Xi ρ) * g z := by
  obtain ⟨g₀, hg₀_an, hg₀_ne, hg₀_eq⟩ :=
    (analyticOnNhd_Xi U).meromorphicOn.extract_zeros_poles
      (fun ⟨u, _⟩ => by
        rw [(differentiable_Xi.analyticAt u).meromorphicOrderAt_eq]
        intro htop
        exact analyticOrderAt_Xi_ne_top u (by simpa using htop))
      hfin
  refine ⟨g₀, hg₀_an, fun z hz => hg₀_ne ⟨z, hz⟩, fun z hz => ?_⟩
  let S := hfin.toFinset
  have hS_spec : ∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ U ∧ Xi ρ = 0 := fun ρ => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, divisor_Xi_ne_zero_iff]
  have hRHS_cont : ContinuousAt (fun w : ℂ => (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) * g₀ w) z :=
    (continuous_finsetProd S fun ρ _ => (continuous_id.sub continuous_const).pow _).continuousAt.mul
      (hg₀_an z hz).continuousAt
  have hev_nhds : ∀ᶠ w in 𝓝[≠] z,
      Xi w = (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) * g₀ w := by
    have hcod : {w | Xi w = ((∏ᶠ u, (· - u) ^ MeromorphicOn.divisor Xi U u) • g₀) w} ∈ Filter.codiscreteWithin U :=
      hg₀_eq
    have hmem := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hcod) z hz
    have hUmem : U ∈ 𝓝[≠] z := nhdsWithin_le_nhds (hU.mem_nhds hz)
    filter_upwards [hmem, hUmem] with w hw hwU
    rcases hw with hw | hw
    · change Xi w = _ at hw
      rw [hw, Pi.smul_apply', smul_eq_mul]
      congr 1
      have hmul_sub : Function.mulSupport (fun u => (fun x : ℂ => x - u) ^ MeromorphicOn.divisor Xi U u) ⊆ S := by
        intro u hu
        rw [Function.mem_mulSupport] at hu
        rw [Finset.mem_coe, hS_spec]
        by_contra hnot
        have h0 : MeromorphicOn.divisor Xi U u = 0 := by
          by_contra hne; exact hnot (divisor_Xi_ne_zero_iff.mp hne)
        rw [h0, zpow_zero] at hu; exact hu rfl
      rw [finprod_eq_prod_of_mulSupport_subset _ hmul_sub, Finset.prod_apply]
      refine Finset.prod_congr rfl fun ρ hρ => ?_
      simp [divisor_Xi_eq ((hS_spec ρ).mp hρ).1]
    · exact False.elim (hw hwU)
  have ht1 : Tendsto Xi (𝓝[≠] z) (𝓝 (Xi z)) :=
    differentiable_Xi.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun w => (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) * g₀ w) (𝓝[≠] z)
      (𝓝 ((∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Xi ρ) * g₀ z)) :=
    hRHS_cont.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique ht1 (ht2.congr' (hev_nhds.mono fun _ h => h.symm))

lemma blaschke_norm_on_sphere {c ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ‖ρ - c‖ < R) (hz : z ∈ Metric.sphere c R) :
    ‖((R : ℂ) * (z - ρ)) / ((R : ℂ) ^ 2 - conj (ρ - c) * (z - c))‖ = 1 := by
  have hzc : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hzr : z ≠ ρ := fun h => by subst h; linarith
  have hw_sq : conj (z - c) * (z - c) = (R : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hzc]; push_cast; rfl
  have hden : (R : ℂ) ^ 2 - conj (ρ - c) * (z - c) = conj (z - ρ) * (z - c) := by
    rw [← hw_sq, ← sub_mul, ← map_sub]; congr 2; ring
  rw [hden, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    Complex.norm_conj, hzc, mul_comm R ‖z - ρ‖]
  exact div_self (mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzr)) hR.ne')

lemma logDeriv_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hd : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) (hne : ∀ i ∈ s, f i z ≠ 0) :
    logDeriv (fun w => ∏ i ∈ s, f i w) z = ∑ i ∈ s, logDeriv (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logDeriv]
  | @insert a t ha ih =>
    have hprod_ne : (∏ i ∈ t, f i z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hne i (Finset.mem_insert_of_mem hi)
    have hprod_diff : DifferentiableAt ℂ (fun w => ∏ i ∈ t, f i w) z :=
      DifferentiableAt.fun_finsetProd fun i hi => hd i (Finset.mem_insert_of_mem hi)
    have heq : (fun w => ∏ i ∈ insert a t, f i w) = (fun w => f a w * ∏ i ∈ t, f i w) := by
      ext w; exact Finset.prod_insert ha
    rw [heq, logDeriv_mul z (hne a (Finset.mem_insert_self a t)) hprod_ne
      (hd a (Finset.mem_insert_self a t)) hprod_diff,
      ih (fun i hi => hd i (Finset.mem_insert_of_mem hi)) (fun i hi => hne i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

lemma Xi_logDeriv_landau :
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ t : ℝ,
      ∃ S : Finset ℂ,
        (∀ ρ ∈ S, Xi ρ = 0 ∧ ρ ∈ Metric.closedBall (3 + (t : ℂ) * I) (11 / 2)) ∧
        (∀ ρ : ℂ, Xi ρ = 0 → ρ ∈ Metric.closedBall (3 + (t : ℂ) * I) (26 / 5) → ρ ∈ S) ∧
        ((∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℝ)) ≤ C_L * (|t| + 2)) ∧
        (∀ z ∈ Metric.closedBall (3 + (t : ℂ) * I) (22 / 5), Xi z ≠ 0 →
          ‖logDeriv Xi z - ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) / (z - ρ)‖ ≤ C_L * (|t| + 2)) := by
  obtain ⟨A₀, hA₀, hrat⟩ := Xi_ratio_ball_bound
  obtain ⟨C_N, hC_N, hcnt⟩ := Xi_zero_count_ball
  refine ⟨max C_N (100 * A₀ + 10 * C_N), by positivity, fun t => ?_⟩
  let c : ℂ := 3 + (t : ℂ) * I
  have hc_ne : Xi c ≠ 0 := Xi_ne_zero_of_one_le_re (by simp [c])
  have hc_pos : 0 < ‖Xi c‖ := norm_pos_iff.mpr hc_ne
  have hSfin : (MeromorphicOn.divisor Xi (Metric.closedBall c (11 / 2))).support.Finite :=
    (MeromorphicOn.divisor Xi (Metric.closedBall c (11 / 2))).finiteSupport (isCompact_closedBall c _)
  let Sall : Finset ℂ := hSfin.toFinset
  let D : Finset ℝ := (Sall.image fun ρ => ‖ρ - c‖).filter (fun d => (26 / 5 : ℝ) < d)
  let F : Finset ℝ := insert (11 / 2 : ℝ) D
  have hFne : F.Nonempty := Finset.insert_nonempty _ _
  let m : ℝ := F.min' hFne
  have hm_le : m ≤ 11 / 2 := Finset.min'_le F (11 / 2) (Finset.mem_insert_self _ _)
  have hm_gt : (26 / 5 : ℝ) < m := by
    have hmem : m ∈ F := Finset.min'_mem F hFne
    rcases Finset.mem_insert.mp hmem with h11 | hD
    · rw [h11]; norm_num
    · exact (Finset.mem_filter.mp hD).2
  let R₁ : ℝ := (26 / 5 + m) / 2
  let R₂ : ℝ := (R₁ + m) / 2
  have hR1_gt : (26 / 5 : ℝ) < R₁ := by dsimp [R₁]; linarith
  have hR1_lt_R2 : R₁ < R₂ := by dsimp [R₂, R₁]; linarith
  have hR2_lt_m : R₂ < m := by dsimp [R₂, R₁]; linarith
  have hR2_le : R₂ ≤ 11 / 2 := by dsimp [R₂, R₁]; linarith
  have hR1_pos : (0 : ℝ) < R₁ := by linarith
  have hno_ring : ∀ ρ : ℂ, Xi ρ = 0 → ρ ∈ Metric.ball c R₂ → ‖ρ - c‖ ≤ 26 / 5 := fun ρ hρ0 hρb => by
    by_contra hgt
    push Not at hgt
    have hρm : ρ ∈ Metric.closedBall c (11 / 2) := by
      have : dist ρ c < R₂ := Metric.mem_ball.mp hρb
      rw [Metric.mem_closedBall]; linarith
    have hρS : ρ ∈ Sall := by
      rw [Set.Finite.mem_toFinset, Function.mem_support, divisor_Xi_ne_zero_iff]
      exact ⟨hρm, hρ0⟩
    have hle : m ≤ ‖ρ - c‖ :=
      Finset.min'_le F _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hρS, hgt⟩))
    have hlt : ‖ρ - c‖ < R₂ := by simpa [Metric.mem_ball, dist_eq_norm] using hρb
    linarith
  have hdiv_fin : (MeromorphicOn.divisor Xi (Metric.ball c R₂)).support.Finite := by
    refine hSfin.subset fun u hu => ?_
    rw [Function.mem_support, divisor_Xi_ne_zero_iff] at hu ⊢
    exact ⟨Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR2_le) hu.1, hu.2⟩
  let S : Finset ℂ := hdiv_fin.toFinset
  have hS_spec : ∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ Metric.ball c R₂ ∧ Xi ρ = 0 := fun ρ => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, divisor_Xi_ne_zero_iff]
  have hS_sub_all : S ⊆ Sall := fun ρ hρ => by
    rw [hS_spec] at hρ
    rw [Set.Finite.mem_toFinset, Function.mem_support, divisor_Xi_ne_zero_iff]
    exact ⟨Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR2_le) hρ.1, hρ.2⟩
  have hS_norm_le : ∀ ρ ∈ S, ‖ρ - c‖ ≤ 26 / 5 := fun ρ hρ =>
    hno_ring ρ ((hS_spec ρ).mp hρ).2 ((hS_spec ρ).mp hρ).1
  have hS_cnt : ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℝ) ≤ C_N * (|t| + 2) := by
    have hsum1 : (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℝ)) ≤
        ∑ ρ ∈ Sall, (analyticOrderNatAt Xi ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub_all fun _ _ _ => Nat.cast_nonneg _
    have hsum2 : (∑ ρ ∈ Sall, (analyticOrderNatAt Xi ρ : ℝ)) =
        (∑ᶠ u, MeromorphicOn.divisor Xi (Metric.closedBall c (11 / 2)) u : ℝ) := by
      have hsupp_sub : Function.support (fun u => ((MeromorphicOn.divisor Xi (Metric.closedBall c (11 / 2)) u : ℤ) : ℝ)) ⊆ Sall := by
        intro u hu
        rw [Function.mem_support, Int.cast_ne_zero] at hu
        exact hSfin.mem_toFinset.mpr (Function.mem_support.mpr hu)
      rw [finsum_eq_sum_of_support_subset _ hsupp_sub]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hρm : ρ ∈ Metric.closedBall c (11 / 2) := by
        rw [Set.Finite.mem_toFinset, Function.mem_support, divisor_Xi_ne_zero_iff] at hρ; exact hρ.1
      rw [divisor_Xi_eq hρm]; norm_cast
    linarith [hcnt t]
  obtain ⟨g₀, hg₀_an, hg₀_ne, hg₀_eq⟩ := extract_zeros_Xi_on_open Metric.isOpen_ball hdiv_fin
  -- Define Blaschke-adjusted zero-free function g on ball c R₂' (containing closedBall c R₁)
  let Q : ℂ → ℂ := fun z => ∏ ρ ∈ S, (((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c)) / (R₁ : ℂ)) ^ analyticOrderNatAt Xi ρ
  let g : ℂ → ℂ := fun z => Q z * g₀ z
  have hden_ne : ∀ ρ ∈ S, ∀ z ∈ Metric.closedBall c R₁, (R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c) ≠ 0 := by
    intro ρ hρ z hz
    have hρle : ‖ρ - c‖ ≤ 26 / 5 := hS_norm_le ρ hρ
    have hzle : ‖z - c‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hlt : ‖conj (ρ - c) * (z - c)‖ < ‖(R₁ : ℂ) ^ 2‖ := by
      rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR1_pos]
      nlinarith [norm_nonneg (ρ - c), norm_nonneg (z - c)]
    intro h0
    have heq : (R₁ : ℂ) ^ 2 = conj (ρ - c) * (z - c) := sub_eq_zero.mp h0
    rw [heq] at hlt; exact lt_irrefl _ hlt
  have hQ_ne : ∀ z ∈ Metric.closedBall c R₁, Q z ≠ 0 := fun z hz =>
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (div_ne_zero (hden_ne ρ hρ z hz) (ofReal_ne_zero.mpr hR1_pos.ne'))
  have hg_diff : DiffContOnCl ℂ g (Metric.ball c R₁) := by
    have hsub : Metric.closedBall c R₁ ⊆ Metric.ball c R₂ := Metric.closedBall_subset_ball hR1_lt_R2
    have hQd : Differentiable ℂ Q := Differentiable.fun_finsetProd fun ρ _ =>
      (((differentiable_const _).sub ((differentiable_const _).mul (differentiable_id.sub_const c))).div_const _).pow _
    have hg₀d : DifferentiableOn ℂ g₀ (Metric.closedBall c R₁) := (hg₀_an.differentiableOn).mono hsub
    refine ⟨(hQd.differentiableOn.mul hg₀d).mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball c hR1_pos.ne']
    exact (hQd.continuous.continuousOn.mul hg₀d.continuousOn)
  have hg_ne_ball : ∀ z ∈ Metric.closedBall c R₁, g z ≠ 0 := fun z hz =>
    mul_ne_zero (hQ_ne z hz) (hg₀_ne z (Metric.closedBall_subset_ball hR1_lt_R2 hz))
  -- On sphere c R₁, ‖g z‖ = ‖Xi z‖ ≤ ‖Xi c‖ * exp (A₀ * (|t| + 2))
  have hg_sphere : ∀ z ∈ Metric.sphere c R₁, ‖g z‖ ≤ ‖Xi c‖ * Real.exp (A₀ * (|t| + 2)) := by
    intro z hz
    have hzm : z ∈ Metric.closedBall c R₁ := Metric.sphere_subset_closedBall hz
    have hzb : z ∈ Metric.ball c R₂ := Metric.closedBall_subset_ball hR1_lt_R2 hzm
    have hB_prod : ‖∏ ρ ∈ S, (((R₁ : ℂ) * (z - ρ)) / ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))) ^
        analyticOrderNatAt Xi ρ‖ = 1 := by
      rw [norm_prod]
      refine Finset.prod_eq_one fun ρ hρ => ?_
      rw [norm_pow, blaschke_norm_on_sphere hR1_pos (lt_of_le_of_lt (hS_norm_le ρ hρ) hR1_gt) hz, one_pow]
    have hXi_eq : Xi z = (∏ ρ ∈ S, (((R₁ : ℂ) * (z - ρ)) / ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))) ^
        analyticOrderNatAt Xi ρ) * g z := by
      rw [hg₀_eq z hzb]
      dsimp [g, Q]
      rw [← mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ρ hρ => ?_
      rw [← mul_pow]
      congr 1
      have hdne := hden_ne ρ hρ z hzm
      have hR1c : (R₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR1_pos.ne'
      field_simp [hdne, hR1c]
    have hnorm_eq : ‖g z‖ = ‖Xi z‖ := by
      calc ‖g z‖ = 1 * ‖g z‖ := (one_mul _).symm
        _ = ‖∏ ρ ∈ S, (((R₁ : ℂ) * (z - ρ)) / ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))) ^
              analyticOrderNatAt Xi ρ‖ * ‖g z‖ := by rw [hB_prod]
        _ = ‖(∏ ρ ∈ S, (((R₁ : ℂ) * (z - ρ)) / ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))) ^
              analyticOrderNatAt Xi ρ) * g z‖ := (norm_mul _ _).symm
        _ = ‖Xi z‖ := by rw [← hXi_eq]
    rw [hnorm_eq]
    have hz6 : z ∈ Metric.closedBall c 6 :=
      Metric.closedBall_subset_closedBall (by linarith) hzm
    have := hrat t z hz6
    rwa [div_le_iff₀ hc_pos, mul_comm] at this
  -- By Maximum Modulus Principle, ‖g z‖ ≤ ‖Xi c‖ * exp (A₀ * (|t| + 2)) on closedBall c R₁
  have hg_le : ∀ z ∈ Metric.closedBall c R₁, ‖g z‖ ≤ ‖Xi c‖ * Real.exp (A₀ * (|t| + 2)) := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hg_diff ?_
      (by rwa [closure_ball c hR1_pos.ne'])
    intro w hw
    rw [frontier_ball c hR1_pos.ne'] at hw
    exact hg_sphere w hw
  -- Lower bound ‖g c‖ ≥ ‖Xi c‖
  have hgc_ge : ‖Xi c‖ ≤ ‖g c‖ := by
    have hcm : c ∈ Metric.closedBall c R₁ := Metric.mem_closedBall_self hR1_pos.le
    have hcb : c ∈ Metric.ball c R₂ := Metric.mem_ball_self (by linarith)
    have hXi_c : Xi c = (∏ ρ ∈ S, ((c - ρ) / (R₁ : ℂ)) ^ analyticOrderNatAt Xi ρ) * g c := by
      rw [hg₀_eq c hcb]
      dsimp [g, Q]
      rw [← mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [← mul_pow]
      congr 1
      have hR1c : (R₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR1_pos.ne'
      simp [sub_self, mul_zero, sub_zero, sq]
      field_simp [hR1c]
    have hprod_le1 : ‖∏ ρ ∈ S, ((c - ρ) / (R₁ : ℂ)) ^ analyticOrderNatAt Xi ρ‖ ≤ 1 := by
      rw [norm_prod]
      refine Finset.prod_le_one (fun ρ _ => norm_nonneg _) fun ρ hρ => ?_
      rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR1_pos, norm_sub_rev]
      exact pow_le_one₀ (by positivity) ((div_le_one hR1_pos).mpr (le_trans (hS_norm_le ρ hρ) hR1_gt.le))
    rw [hXi_c, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hprod_le1
  -- Apply exists_holomorphic_log_ball + Borel-Caratheodory + Cauchy derivative bound to h = g / g c
  let h : ℂ → ℂ := fun z => g z / g c
  have hgc_ne : g c ≠ 0 := hg_ne_ball c (Metric.mem_closedBall_self hR1_pos.le)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball c R₁) := hg_diff.differentiableOn.div_const (g c)
  have hh_ne : ∀ z ∈ Metric.ball c R₁, h z ≠ 0 := fun z hz =>
    div_ne_zero (hg_ne_ball z (Metric.ball_subset_closedBall hz)) hgc_ne
  obtain ⟨L, hLc, hLderiv, hLexp⟩ := exists_holomorphic_log_ball hR1_pos hh_diff hh_ne (div_self hgc_ne)
  let A : ℝ := A₀ * (|t| + 2)
  have hA_pos : 0 < A := by positivity
  have hL_re_le : ∀ z ∈ Metric.ball c R₁, (L z).re ≤ A := fun z hz => by
    have hexp_norm : Real.exp (L z).re = ‖h z‖ := by rw [← Complex.norm_exp, hLexp z hz]
    have hhz_le : ‖h z‖ ≤ Real.exp A := by
      dsimp [h]
      rw [norm_div]
      calc ‖g z‖ / ‖g c‖ ≤ (‖Xi c‖ * Real.exp A) / ‖Xi c‖ :=
            div_le_div₀ (by positivity) (hg_le z (Metric.ball_subset_closedBall hz)) hc_pos hgc_ge
        _ = Real.exp A := mul_div_cancel_left₀ _ hc_pos.ne'
    rw [← Real.exp_le_exp, hexp_norm]
    exact hhz_le
  have hL_bound : ∀ z ∈ Metric.closedBall c (24 / 5), ‖L z‖ ≤ 24 * A := fun z hz => by
    let L0 : ℂ → ℂ := fun w => L (c + w)
    have hL0_diff : DifferentiableOn ℂ L0 (Metric.ball 0 (26 / 5)) := fun w hw => by
      have hwR : c + w ∈ Metric.ball c R₁ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        have : ‖w‖ < 26 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        linarith
      exact ((hLderiv (c + w) hwR).comp w ((hasDerivAt_id w).const_add c)).differentiableAt.differentiableWithinAt
    have hL0_re : Set.MapsTo L0 (Metric.ball 0 (26 / 5)) {w : ℂ | w.re ≤ A} := fun w hw => by
      have hwR : c + w ∈ Metric.ball c R₁ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        have : ‖w‖ < 26 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        linarith
      exact hL_re_le (c + w) hwR
    have hzw : z - c ∈ Metric.ball 0 (26 / 5) := by
      rw [Metric.mem_ball, dist_zero_right]
      have : ‖z - c‖ ≤ 24 / 5 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      linarith
    have hbc := Complex.borelCaratheodory_zero hA_pos hL0_diff hL0_re (by norm_num) hzw (by simp [L0, hLc])
    have hzc_le : ‖z - c‖ ≤ 24 / 5 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hL0_eq : L0 (z - c) = L z := by simp [L0]
    rw [hL0_eq] at hbc
    calc ‖L z‖ ≤ 2 * A * ‖z - c‖ / (26 / 5 - ‖z - c‖) := hbc
      _ ≤ 2 * A * (24 / 5) / (26 / 5 - 24 / 5) :=
          div_le_div₀ (by positivity) (by nlinarith) (by norm_num) (by linarith)
      _ = 24 * A := by ring
  have hlogg_bound : ∀ z ∈ Metric.closedBall c (22 / 5), ‖logDeriv g z‖ ≤ 60 * A := fun z hz => by
    have hzR : z ∈ Metric.ball c R₁ := by
      have : ‖z - c‖ ≤ 22 / 5 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    have hld_eq : deriv L z = logDeriv g z := by
      rw [(hLderiv z hzR).deriv]
      dsimp [h]
      rw [logDeriv_apply, logDeriv_apply, deriv_div_const, div_div_div_cancel_right₀ hgc_ne]
    rw [← hld_eq]
    have hsub : Metric.closedBall z (2 / 5) ⊆ Metric.closedBall c (24 / 5) := fun w hw => by
      have h1 : ‖w - z‖ ≤ 2 / 5 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have h2 : ‖z - c‖ ≤ 22 / 5 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        _ ≤ 24 / 5 := by linarith
    have hL_dc : DiffContOnCl ℂ L (Metric.ball z (2 / 5)) := by
      have hL_diff_cb : DifferentiableOn ℂ L (Metric.closedBall z (2 / 5)) := fun w hw => by
        have hwR : w ∈ Metric.ball c R₁ := by
          have : ‖w - c‖ ≤ 24 / 5 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hsub hw
          rw [Metric.mem_ball, dist_eq_norm]; linarith
        exact (hLderiv w hwR).differentiableAt.differentiableWithinAt
      refine ⟨hL_diff_cb.mono Metric.ball_subset_closedBall, ?_⟩
      rw [closure_ball z (by norm_num)]
      exact hL_diff_cb.continuousOn
    have hcd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 2 / 5) (C := 24 * A)
      (by norm_num) hL_dc fun w hw => hL_bound w (hsub (Metric.sphere_subset_closedBall hw))
    linarith
  -- Assemble the final statement
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    exact ⟨((hS_spec ρ).mp hρ).2,
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR2_le) ((hS_spec ρ).mp hρ).1⟩
  · intro ρ hρ0 hρm
    rw [hS_spec]
    have : ‖ρ - c‖ ≤ 26 / 5 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρm
    exact ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith, hρ0⟩
  · exact hS_cnt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro z hz hz_ne
    have hzb : z ∈ Metric.ball c R₂ := by
      have : ‖z - c‖ ≤ 22 / 5 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    have hzm : z ∈ Metric.closedBall c R₁ := by
      have : ‖z - c‖ ≤ 22 / 5 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    have hzr_ne : ∀ ρ ∈ S, z - ρ ≠ 0 := fun ρ hρ h0 => by
      have : z = ρ := sub_eq_zero.mp h0
      rw [this] at hz_ne
      exact hz_ne ((hS_spec ρ).mp hρ).2
    -- Compute logDeriv Xi z = ∑_{ρ ∈ S} m_ρ/(z - ρ) + logDeriv g₀ z
    have hld_Xi : logDeriv Xi z = (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) / (z - ρ)) + logDeriv g₀ z := by
      have hev : Xi =ᶠ[𝓝 z] fun w => (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) * g₀ w := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hzb] with w hw
        exact hg₀_eq w hw
      have hld_eq : logDeriv Xi z = logDeriv (fun w => (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) * g₀ w) z := by
        rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
      rw [hld_eq]
      have hP_ne : (∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Xi ρ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hzr_ne ρ hρ)
      have hP_diff : DifferentiableAt ℂ (fun w => ∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) z :=
        DifferentiableAt.fun_finsetProd fun ρ _ => ((differentiableAt_id.sub_const ρ).pow _)
      rw [logDeriv_mul z hP_ne (hg₀_ne z hzb) hP_diff (hg₀_an z hzb).differentiableAt,
        show logDeriv (fun w => ∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) z =
            ∑ ρ ∈ S, logDeriv (fun w => (w - ρ) ^ analyticOrderNatAt Xi ρ) z from
          logDeriv_finset_prod S (fun ρ _ => (differentiableAt_id.sub_const ρ).pow _)
            (fun ρ hρ => pow_ne_zero _ (hzr_ne ρ hρ))]
      congr 1
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hd : HasDerivAt (fun w : ℂ => (w - ρ) ^ analyticOrderNatAt Xi ρ)
          ((analyticOrderNatAt Xi ρ : ℂ) * (z - ρ) ^ (analyticOrderNatAt Xi ρ - 1)) z := by
        simpa using ((hasDerivAt_id z).sub_const ρ).fun_pow (analyticOrderNatAt Xi ρ)
      rw [logDeriv_apply, hd.deriv]
      cases hm : analyticOrderNatAt Xi ρ with
      | zero => simp
      | succ k =>
        rw [Nat.succ_sub_one, pow_succ]
        have hne := hzr_ne ρ hρ
        have hpk : (z - ρ) ^ k ≠ 0 := pow_ne_zero k hne
        field_simp [hne, hpk]
    -- Compute logDeriv g z = logDeriv Q z + logDeriv g₀ z
    have hld_g : logDeriv g z = (∑ ρ ∈ S, -(analyticOrderNatAt Xi ρ : ℂ) * conj (ρ - c) /
        ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))) + logDeriv g₀ z := by
      have hQd : DifferentiableAt ℂ Q z :=
        DifferentiableAt.fun_finsetProd fun ρ _ =>
          (((differentiableAt_const _).sub ((differentiableAt_const _).mul (differentiableAt_id.sub_const c))).div_const _).pow _
      rw [show g = fun w => Q w * g₀ w from rfl,
        logDeriv_mul z (hQ_ne z hzm) (hg₀_ne z hzb) hQd (hg₀_an z hzb).differentiableAt,
        show logDeriv Q z = ∑ ρ ∈ S, logDeriv (fun w => (((R₁ : ℂ) ^ 2 - conj (ρ - c) * (w - c)) / (R₁ : ℂ)) ^ analyticOrderNatAt Xi ρ) z from
          logDeriv_finset_prod S
            (fun ρ _ => (((differentiableAt_const _).sub ((differentiableAt_const _).mul (differentiableAt_id.sub_const c))).div_const _).pow _)
            (fun ρ hρ => pow_ne_zero _ (div_ne_zero (hden_ne ρ hρ z hzm) (ofReal_ne_zero.mpr hR1_pos.ne')))]
      congr 1
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      let u : ℂ → ℂ := fun w => ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (w - c)) / (R₁ : ℂ)
      have hu_ne : u z ≠ 0 := div_ne_zero (hden_ne ρ hρ z hzm) (ofReal_ne_zero.mpr hR1_pos.ne')
      have hu_d : HasDerivAt u (-conj (ρ - c) / (R₁ : ℂ)) z := by
        have h1 : HasDerivAt (fun w : ℂ => (R₁ : ℂ) ^ 2 - conj (ρ - c) * (w - c)) (-conj (ρ - c)) z := by
          simpa using ((hasDerivAt_id z).sub_const c).const_mul (conj (ρ - c)) |>.const_sub ((R₁ : ℂ) ^ 2)
        exact h1.div_const (R₁ : ℂ)
      have hd : HasDerivAt (fun w => u w ^ analyticOrderNatAt Xi ρ)
          ((analyticOrderNatAt Xi ρ : ℂ) * u z ^ (analyticOrderNatAt Xi ρ - 1) * (-conj (ρ - c) / (R₁ : ℂ))) z :=
        hu_d.pow (analyticOrderNatAt Xi ρ)
      rw [logDeriv_apply, hd.deriv]
      cases hm : analyticOrderNatAt Xi ρ with
      | zero => simp
      | succ k =>
        rw [Nat.succ_sub_one, pow_succ]
        have hpk : u z ^ k ≠ 0 := pow_ne_zero k hu_ne
        have hR1c : (R₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR1_pos.ne'
        have hdne := hden_ne ρ hρ z hzm
        dsimp [u] at hpk hu_ne ⊢
        field_simp [hpk, hu_ne, hR1c, hdne]
    -- Hence logDeriv Xi z - ∑ m_ρ/(z - ρ) = logDeriv g z - logDeriv Q z
    have hdiff_eq : logDeriv Xi z - ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) / (z - ρ) =
        logDeriv g z - ∑ ρ ∈ S, -(analyticOrderNatAt Xi ρ : ℂ) * conj (ρ - c) /
          ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c)) := by
      rw [hld_Xi, hld_g]; ring
    rw [hdiff_eq]
    have hQ_sum : ‖∑ ρ ∈ S, -(analyticOrderNatAt Xi ρ : ℂ) * conj (ρ - c) /
        ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))‖ ≤ 2 * C_N * (|t| + 2) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ ρ ∈ S, ‖-(analyticOrderNatAt Xi ρ : ℂ) * conj (ρ - c) /
          ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))‖ ≤ 2 * (analyticOrderNatAt Xi ρ : ℝ) := fun ρ hρ => by
        rw [norm_div, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_conj]
        have hρle : ‖ρ - c‖ ≤ 26 / 5 := hS_norm_le ρ hρ
        have hzle : ‖z - c‖ ≤ 22 / 5 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hden_ge : (4 : ℝ) ≤ ‖(R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c)‖ := by
          have h1 := norm_sub_norm_le ((R₁ : ℂ) ^ 2) (conj (ρ - c) * (z - c))
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR1_pos,
            norm_mul, Complex.norm_conj] at h1
          nlinarith [norm_nonneg (ρ - c), norm_nonneg (z - c)]
        have hnum_le : (analyticOrderNatAt Xi ρ : ℝ) * ‖ρ - c‖ ≤ (analyticOrderNatAt Xi ρ : ℝ) * (26 / 5) :=
          mul_le_mul_of_nonneg_left hρle (Nat.cast_nonneg _)
        calc (analyticOrderNatAt Xi ρ : ℝ) * ‖ρ - c‖ / ‖(R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c)‖
            ≤ ((analyticOrderNatAt Xi ρ : ℝ) * (26 / 5)) / 4 :=
              div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
          _ ≤ 2 * (analyticOrderNatAt Xi ρ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt Xi ρ)]
      calc ∑ ρ ∈ S, ‖-(analyticOrderNatAt Xi ρ : ℂ) * conj (ρ - c) / ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))‖
          ≤ ∑ ρ ∈ S, 2 * (analyticOrderNatAt Xi ρ : ℝ) := Finset.sum_le_sum hterm
        _ = 2 * ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (C_N * (|t| + 2)) := mul_le_mul_of_nonneg_left hS_cnt (by norm_num)
        _ = 2 * C_N * (|t| + 2) := by ring
    calc ‖logDeriv g z - ∑ ρ ∈ S, -(analyticOrderNatAt Xi ρ : ℂ) * conj (ρ - c) /
          ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))‖
        ≤ ‖logDeriv g z‖ + ‖∑ ρ ∈ S, -(analyticOrderNatAt Xi ρ : ℂ) * conj (ρ - c) /
            ((R₁ : ℂ) ^ 2 - conj (ρ - c) * (z - c))‖ := norm_sub_le _ _
      _ ≤ 60 * A + 2 * C_N * (|t| + 2) := add_le_add (hlogg_bound z hz) hQ_sum
      _ ≤ max C_N (100 * A₀ + 10 * C_N) * (|t| + 2) := by
          have hle : 100 * A₀ + 10 * C_N ≤ max C_N (100 * A₀ + 10 * C_N) := le_max_right _ _
          dsimp [A]
          nlinarith [abs_nonneg t]

lemma exists_avoiding_point (Y : Finset ℝ) (n : ℕ) :
    ∃ T : ℝ, (n : ℝ) < T ∧ T < (n : ℝ) + 1 ∧
      ∀ y ∈ Y, (1 : ℝ) / (2 * ((Y.card : ℝ) + 1)) ≤ |T - y| := by
  let M : ℕ := Y.card
  let I : ℕ → Set ℝ := fun k => Ioo ((n : ℝ) + (k : ℝ) / (M + 1 : ℝ)) ((n : ℝ) + ((k : ℝ) + 1) / (M + 1 : ℝ))
  have hdisj : ∀ j k : ℕ, j ≠ k → Disjoint (I j) (I k) := fun j k hjk => by
    rw [Set.disjoint_left]
    intro x hxj hxk
    have hM : (0 : ℝ) < M + 1 := by positivity
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hj1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      have : (n : ℝ) + ((j : ℝ) + 1) / (M + 1 : ℝ) ≤ (n : ℝ) + (k : ℝ) / (M + 1 : ℝ) :=
        add_le_add le_rfl (div_le_div_of_nonneg_right hj1 hM.le)
      linarith [hxj.2, hxk.1]
    · have hk1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hgt
      have : (n : ℝ) + ((k : ℝ) + 1) / (M + 1 : ℝ) ≤ (n : ℝ) + (j : ℝ) / (M + 1 : ℝ) :=
        add_le_add le_rfl (div_le_div_of_nonneg_right hk1 hM.le)
      linarith [hxj.1, hxk.2]
  have hex : ∃ k ∈ Finset.range (M + 1), ∀ y ∈ Y, y ∉ I k := by
    by_contra hall
    push Not at hall
    choose f hfY hfI using hall
    have hinj : Set.InjOn (fun k => if hk : k ∈ Finset.range (M + 1) then f k hk else 0) (Finset.range (M + 1)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe] at ha hb
      simp only [ha, hb, dif_pos] at hab
      by_contra hne
      have h1 := hfI a ha
      rw [hab] at h1
      exact Set.disjoint_left.mp (hdisj a b hne) h1 (hfI b hb)
    have hcard := Finset.card_le_card_of_injOn
      (fun k => if hk : k ∈ Finset.range (M + 1) then f k hk else 0)
      (fun k hk => by simp only [Finset.mem_coe] at hk ⊢; simp only [hk, dif_pos]; exact hfY k hk)
      hinj
    rw [Finset.card_range] at hcard
    omega
  obtain ⟨k, hk_mem, hk_avoid⟩ := hex
  have hk_lt : k < M + 1 := Finset.mem_range.mp hk_mem
  have hM : (0 : ℝ) < M + 1 := by positivity
  let T : ℝ := (n : ℝ) + ((k : ℝ) + 1 / 2) / (M + 1 : ℝ)
  refine ⟨T, ?_, ?_, fun y hy => ?_⟩
  · have : (0 : ℝ) < ((k : ℝ) + 1 / 2) / (M + 1 : ℝ) := div_pos (by positivity) hM
    linarith
  · have hk1 : (k : ℝ) + 1 / 2 < M + 1 := by
      have : (k : ℝ) + 1 ≤ M + 1 := by exact_mod_cast hk_lt
      linarith
    have : ((k : ℝ) + 1 / 2) / (M + 1 : ℝ) < 1 := (div_lt_one hM).mpr hk1
    linarith
  · have hnot := hk_avoid y hy
    simp only [I, mem_Ioo, not_and_or, not_lt] at hnot
    rcases hnot with hle | hge
    · have hsub : (1 : ℝ) / (2 * (M + 1 : ℝ)) ≤ T - y := by
        dsimp [T]; have : (1 : ℝ) / (2 * (M + 1 : ℝ)) = ((k : ℝ) + 1 / 2) / (M + 1 : ℝ) - (k : ℝ) / (M + 1 : ℝ) := by
          field_simp; ring
        linarith
      exact hsub.trans (le_abs_self _)
    · have hsub : (1 : ℝ) / (2 * (M + 1 : ℝ)) ≤ y - T := by
        dsimp [T]; have : (1 : ℝ) / (2 * (M + 1 : ℝ)) = ((k : ℝ) + 1) / (M + 1 : ℝ) - ((k : ℝ) + 1 / 2) / (M + 1 : ℝ) := by
          field_simp; ring
        linarith
      exact hsub.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)

lemma exists_good_horizontal_lines :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ T : ℝ, (n : ℝ) < T ∧ T < (n : ℝ) + 1 ∧
        (∀ ρ : ℂ, Xi ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T) ∧
        (∀ σ ∈ Icc (-1 : ℝ) 2,
          ‖logDeriv Xi ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C_H * ((n : ℝ) + 2) ^ 2 ∧
          ‖logDeriv Xi ((σ : ℂ) - (T : ℂ) * I)‖ ≤ C_H * ((n : ℝ) + 2) ^ 2) := by
  obtain ⟨C_L, hC_L, hL⟩ := Xi_logDeriv_landau
  refine ⟨C_L + 4 * C_L * (2 * C_L + 1), by positivity, fun n hn => ?_⟩
  obtain ⟨Sp, hSp_mem, hSp_cov, hSp_cnt, hSp_ld⟩ := hL (n : ℝ)
  obtain ⟨Sm, hSm_mem, hSm_cov, hSm_cnt, hSm_ld⟩ := hL (-(n : ℝ))
  let Y : Finset ℝ := Sp.image Complex.im ∪ Sm.image (fun ρ => -ρ.im)
  obtain ⟨T, hTn, hTn1, hTavoid⟩ := exists_avoiding_point Y n
  have hY_card : (Y.card : ℝ) ≤ 2 * C_L * ((n : ℝ) + 2) := by
    have h1 : (Sp.card : ℝ) ≤ ∑ ρ ∈ Sp, (analyticOrderNatAt Xi ρ : ℝ) := by
      rw [show (Sp.card : ℝ) = ∑ _ρ ∈ Sp, (1 : ℝ) by simp]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have h0 : Xi ρ = 0 := (hSp_mem ρ hρ).1
      have hpos : 1 ≤ analyticOrderNatAt Xi ρ := by
        by_contra hlt
        have hzero : analyticOrderNatAt Xi ρ = 0 := by omega
        exact (analyticOrderNatAt_Xi_eq_zero_iff ρ).mp hzero h0
      exact_mod_cast hpos
    have h2 : (Sm.card : ℝ) ≤ ∑ ρ ∈ Sm, (analyticOrderNatAt Xi ρ : ℝ) := by
      rw [show (Sm.card : ℝ) = ∑ _ρ ∈ Sm, (1 : ℝ) by simp]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have h0 : Xi ρ = 0 := (hSm_mem ρ hρ).1
      have hpos : 1 ≤ analyticOrderNatAt Xi ρ := by
        by_contra hlt
        have hzero : analyticOrderNatAt Xi ρ = 0 := by omega
        exact (analyticOrderNatAt_Xi_eq_zero_iff ρ).mp hzero h0
      exact_mod_cast hpos
    have hY_le : Y.card ≤ Sp.card + Sm.card :=
      (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
    have hY_r : (Y.card : ℝ) ≤ (Sp.card : ℝ) + (Sm.card : ℝ) := by exact_mod_cast hY_le
    have habs_n : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
    have habs_neg : |-(n : ℝ)| = n := by rw [abs_neg, habs_n]
    rw [habs_n] at hSp_cnt
    rw [habs_neg] at hSm_cnt
    linarith
  have hdist_pos : ∀ y ∈ Y, (1 : ℝ) / (2 * (2 * C_L + 1) * ((n : ℝ) + 2)) ≤ |T - y| := fun y hy => by
    have h1 := hTavoid y hy
    have hle : (Y.card : ℝ) + 1 ≤ (2 * C_L + 1) * ((n : ℝ) + 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    refine le_trans ?_ h1
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hno_zero : ∀ ρ : ℂ, Xi ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T := fun ρ hρ0 => by
    have hstrip := (Xi_eq_zero_iff ρ).mp hρ0
    constructor
    · intro him
      have hmem : ρ ∈ Metric.closedBall (3 + ((n : ℝ) : ℂ) * I) (26 / 5) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hre : |ρ.re - 3| ≤ 3 := by rw [abs_le]; constructor <;> linarith [hstrip.1, hstrip.2.1]
        have him' : |ρ.im - n| ≤ 1 := by rw [him, abs_le]; constructor <;> linarith
        have htri := Complex.norm_le_abs_re_add_abs_im (ρ - (3 + ((n : ℝ) : ℂ) * I))
        have hre_eq : (ρ - (3 + ((n : ℝ) : ℂ) * I)).re = ρ.re - 3 := by simp
        have him_eq : (ρ - (3 + ((n : ℝ) : ℂ) * I)).im = ρ.im - (n : ℝ) := by simp
        rw [hre_eq, him_eq] at htri
        linarith
      have hρS : ρ ∈ Sp := hSp_cov ρ hρ0 hmem
      have hρY : ρ.im ∈ Y := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hρS)
      have := hdist_pos ρ.im hρY
      rw [him, sub_self, abs_zero] at this
      have hpos : (0 : ℝ) < 1 / (2 * (2 * C_L + 1) * ((n : ℝ) + 2)) := by positivity
      linarith
    · intro him
      have hmem : ρ ∈ Metric.closedBall (3 + ((-(n : ℝ) : ℝ) : ℂ) * I) (26 / 5) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hre : |ρ.re - 3| ≤ 3 := by rw [abs_le]; constructor <;> linarith [hstrip.1, hstrip.2.1]
        have him' : |ρ.im + (n : ℝ)| ≤ 1 := by rw [him, abs_le]; constructor <;> linarith
        have htri := Complex.norm_le_abs_re_add_abs_im (ρ - (3 + ((-(n : ℝ) : ℝ) : ℂ) * I))
        have hre_eq : (ρ - (3 + ((-(n : ℝ) : ℝ) : ℂ) * I)).re = ρ.re - 3 := by simp
        have him_eq : (ρ - (3 + ((-(n : ℝ) : ℝ) : ℂ) * I)).im = ρ.im + (n : ℝ) := by simp
        rw [hre_eq, him_eq] at htri
        linarith
      have hρS : ρ ∈ Sm := hSm_cov ρ hρ0 hmem
      have hρY : -ρ.im ∈ Y := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hρS)
      have := hdist_pos (-ρ.im) hρY
      rw [him, neg_neg, sub_self, abs_zero] at this
      have hpos : (0 : ℝ) < 1 / (2 * (2 * C_L + 1) * ((n : ℝ) + 2)) := by positivity
      linarith
  refine ⟨T, hTn, hTn1, hno_zero, fun σ hσ => ?_⟩
  have hbound_aux : ∀ (s_t : ℝ) (z : ℂ) (S : Finset ℂ),
      (∀ ρ ∈ S, (1 : ℝ) / (2 * (2 * C_L + 1) * ((n : ℝ) + 2)) ≤ |z.im - ρ.im|) →
      (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℝ)) ≤ C_L * ((n : ℝ) + 2) →
      ‖logDeriv Xi z - ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) / (z - ρ)‖ ≤ C_L * ((n : ℝ) + 2) →
      ‖logDeriv Xi z‖ ≤ (C_L + 4 * C_L * (2 * C_L + 1)) * ((n : ℝ) + 2) ^ 2 := fun _ z S hsep hcntS hldS => by
    have hsum_le : ‖∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) / (z - ρ)‖ ≤
        2 * C_L * (2 * C_L + 1) * ((n : ℝ) + 2) ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ ρ ∈ S, ‖(analyticOrderNatAt Xi ρ : ℂ) / (z - ρ)‖ ≤
          2 * (2 * C_L + 1) * ((n : ℝ) + 2) * (analyticOrderNatAt Xi ρ : ℝ) := fun ρ hρ => by
        rw [norm_div, Complex.norm_natCast]
        have hge : (1 : ℝ) / (2 * (2 * C_L + 1) * ((n : ℝ) + 2)) ≤ ‖z - ρ‖ :=
          (hsep ρ hρ).trans (by simpa using Complex.abs_im_le_norm (z - ρ))
        have hpos : (0 : ℝ) < 1 / (2 * (2 * C_L + 1) * ((n : ℝ) + 2)) := by positivity
        calc (analyticOrderNatAt Xi ρ : ℝ) / ‖z - ρ‖
            ≤ (analyticOrderNatAt Xi ρ : ℝ) / (1 / (2 * (2 * C_L + 1) * ((n : ℝ) + 2))) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hge
          _ = 2 * (2 * C_L + 1) * ((n : ℝ) + 2) * (analyticOrderNatAt Xi ρ : ℝ) := by field_simp
      calc ∑ ρ ∈ S, ‖(analyticOrderNatAt Xi ρ : ℂ) / (z - ρ)‖
          ≤ ∑ ρ ∈ S, 2 * (2 * C_L + 1) * ((n : ℝ) + 2) * (analyticOrderNatAt Xi ρ : ℝ) := Finset.sum_le_sum hterm
        _ = 2 * (2 * C_L + 1) * ((n : ℝ) + 2) * ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (2 * C_L + 1) * ((n : ℝ) + 2) * (C_L * ((n : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hcntS (by positivity)
        _ = 2 * C_L * (2 * C_L + 1) * ((n : ℝ) + 2) ^ 2 := by ring
    have htri := norm_le_norm_sub_add (logDeriv Xi z) (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) / (z - ρ))
    have h1 : C_L * ((n : ℝ) + 2) ≤ C_L * ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have habs_n : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
  have habs_neg : |-(n : ℝ)| = n := by rw [abs_neg, habs_n]
  constructor
  · let z : ℂ := (σ : ℂ) + (T : ℂ) * I
    have hz_ball : z ∈ Metric.closedBall (3 + ((n : ℝ) : ℂ) * I) (22 / 5) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖z - (3 + ((n : ℝ) : ℂ) * I)‖ ^ 2 ≤ (22 / 5 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre : (z - (3 + ((n : ℝ) : ℂ) * I)).re = σ - 3 := by simp [z]
        have him : (z - (3 + ((n : ℝ) : ℂ) * I)).im = T - n := by simp [z]
        rw [hre, him]; nlinarith [hσ.1, hσ.2]
      nlinarith [norm_nonneg (z - (3 + ((n : ℝ) : ℂ) * I))]
    have hz_ne : Xi z ≠ 0 := fun h0 => (hno_zero z h0).1 (by simp [z])
    exact hbound_aux n z Sp
      (fun ρ hρ => by
        have := hdist_pos ρ.im (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hρ))
        simpa [z] using this)
      (by rwa [habs_n] at hSp_cnt)
      (by simpa [habs_n] using hSp_ld z hz_ball hz_ne)
  · let z : ℂ := (σ : ℂ) - (T : ℂ) * I
    have hz_ball : z ∈ Metric.closedBall (3 + ((-(n : ℝ) : ℝ) : ℂ) * I) (22 / 5) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖z - (3 + ((-(n : ℝ) : ℝ) : ℂ) * I)‖ ^ 2 ≤ (22 / 5 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre : (z - (3 + ((-(n : ℝ) : ℝ) : ℂ) * I)).re = σ - 3 := by simp [z]
        have him : (z - (3 + ((-(n : ℝ) : ℝ) : ℂ) * I)).im = -(T - n) := by simp [z]; ring
        rw [hre, him]; nlinarith [hσ.1, hσ.2]
      nlinarith [norm_nonneg (z - (3 + ((-(n : ℝ) : ℝ) : ℂ) * I))]
    have hz_ne : Xi z ≠ 0 := fun h0 => (hno_zero z h0).2 (by simp [z])
    exact hbound_aux (-n) z Sm
      (fun ρ hρ => by
        have := hdist_pos (-ρ.im) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hρ))
        rw [show z.im = -T by simp [z], show -T - ρ.im = -(T - (-ρ.im)) by ring, abs_neg]
        exact this)
      (by rwa [habs_neg] at hSm_cnt)
      (by simpa [habs_neg] using hSm_ld z hz_ball hz_ne)

/- Section 4: Rectangle Residue Formula and Contour Integral Identity -/

def rectInt (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  ((∫ x in x₁..x₂, f ((x : ℂ) + (y₁ : ℂ) * I)) - (∫ x in x₁..x₂, f ((x : ℂ) + (y₂ : ℂ) * I))) +
    I * ((∫ y in y₁..y₂, f ((x₂ : ℂ) + (y : ℂ) * I)) - (∫ y in y₁..y₂, f ((x₁ : ℂ) + (y : ℂ) * I)))

lemma rectInt_eq_zero_of_differentiableOn {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : DifferentiableOn ℂ f (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂)) :
    rectInt f x₁ x₂ y₁ y₂ = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((x₁ : ℂ) + (y₁ : ℂ) * I) ((x₂ : ℂ) + (y₂ : ℂ) * I) (by simpa using hf)
  simp only [smul_eq_mul, add_re, ofReal_re, mul_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_zero, add_zero, add_im, zero_add] at h
  unfold rectInt
  linear_combination h

lemma rectInt_add {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : ContinuousOn f (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂))
    (hg : ContinuousOn g (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂)) :
    rectInt (fun s => f s + g s) x₁ x₂ y₁ y₂ = rectInt f x₁ x₂ y₁ y₂ + rectInt g x₁ x₂ y₁ y₂ := by
  have h1 : ∀ y ∈ uIcc y₁ y₂, IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume x₁ x₂ :=
    fun y hy => (hf.comp (by fun_prop) fun x hx => ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have h2 : ∀ y ∈ uIcc y₁ y₂, IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I)) volume x₁ x₂ :=
    fun y hy => (hg.comp (by fun_prop) fun x hx => ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have h3 : ∀ x ∈ uIcc x₁ x₂, IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume y₁ y₂ :=
    fun x hx => (hf.comp (by fun_prop) fun y hy => ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have h4 : ∀ x ∈ uIcc x₁ x₂, IntervalIntegrable (fun y : ℝ => g ((x : ℂ) + (y : ℂ) * I)) volume y₁ y₂ :=
    fun x hx => (hg.comp (by fun_prop) fun y hy => ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  unfold rectInt
  rw [intervalIntegral.integral_add (h1 y₁ left_mem_uIcc) (h2 y₁ left_mem_uIcc),
    intervalIntegral.integral_add (h1 y₂ right_mem_uIcc) (h2 y₂ right_mem_uIcc),
    intervalIntegral.integral_add (h3 x₂ right_mem_uIcc) (h4 x₂ right_mem_uIcc),
    intervalIntegral.integral_add (h3 x₁ left_mem_uIcc) (h4 x₁ left_mem_uIcc)]
  ring

lemma rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) :
    rectInt (fun s => c * f s) x₁ x₂ y₁ y₂ = c * rectInt f x₁ x₂ y₁ y₂ := by
  unfold rectInt
  simp only [intervalIntegral.integral_const_mul]
  ring

lemma rectInt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂)) :
    rectInt (fun z => ∑ i ∈ s, f i z) x₁ x₂ y₁ y₂ = ∑ i ∈ s, rectInt (f i) x₁ x₂ y₁ y₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rectInt]
  | @insert a t ha ih =>
    have heq : (fun z => ∑ i ∈ insert a t, f i z) = fun z => f a z + ∑ i ∈ t, f i z := by
      ext z; exact Finset.sum_insert ha
    have hct : ContinuousOn (fun z => ∑ i ∈ t, f i z) (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂) :=
      continuousOn_finsetSum t fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [heq, rectInt_add (hf a (Finset.mem_insert_self a t)) hct,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

lemma log_sub_log_rot {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Complex.log ((u : ℂ) + (v : ℂ) * I) - Complex.log ((v : ℂ) - (u : ℂ) * I) = (π / 2 : ℂ) * I := by
  let w : ℂ := (v : ℂ) - (u : ℂ) * I
  have hw_eq : (u : ℂ) + (v : ℂ) * I = w * I := by dsimp [w]; ring_nf; simp [Complex.I_sq]
  rw [hw_eq, Complex.log, Complex.log]
  have hnorm : ‖w * I‖ = ‖w‖ := by rw [norm_mul, Complex.norm_I, mul_one]
  have hw_re : 0 < w.re := by simp [w, hv]
  have hw_im : w.im < 0 := by simp [w, hu]
  have harg_lt0 : w.arg < 0 := Complex.arg_neg_iff.mpr hw_im
  have harg_gt : -(π / 2) < w.arg := by
    have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
    exact (abs_lt.mp h).1
  have harg_mul : (w * I).arg = w.arg + π / 2 := by
    have hw_ne : w ≠ 0 := fun h => by rw [h, zero_re] at hw_re; exact lt_irrefl 0 hw_re
    have hcos : w = (‖w‖ : ℂ) * cexp ((w.arg : ℂ) * I) := (Complex.norm_mul_exp_arg_mul_I w).symm
    have hprod : w * I = (‖w * I‖ : ℂ) * cexp (((w.arg + π / 2 : ℝ) : ℂ) * I) := by
      rw [hnorm, show (((w.arg + π / 2 : ℝ) : ℂ) * I) = (w.arg : ℂ) * I + (π / 2 : ℂ) * I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← mul_assoc, ← hcos]
    have hmem : w.arg + π / 2 ∈ Ioc (-π) π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have h2 := Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr (mul_ne_zero hw_ne I_ne_zero)) hmem
    rw [← Complex.exp_mul_I, ← hprod] at h2
    exact h2
  rw [hnorm, harg_mul]
  push_cast; ring

lemma rectInt_inv_sub {a : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ < a.re) (hx₂ : a.re < x₂) (hy₁ : y₁ < a.im) (hy₂ : a.im < y₂) :
    rectInt (fun s => (s - a)⁻¹) x₁ x₂ y₁ y₂ = 2 * π * I := by
  have hA : 0 < a.re - x₁ := by linarith
  have hB : 0 < x₂ - a.re := by linarith
  have hC : 0 < a.im - y₁ := by linarith
  have hD : 0 < y₂ - a.im := by linarith
  have hftc_x : ∀ (c : ℂ) (y : ℝ), (∀ x ∈ uIcc x₁ x₂, 0 < (c * ((x : ℂ) + (y : ℂ) * I - a)).re) →
      ∫ x in x₁..x₂, ((x : ℂ) + (y : ℂ) * I - a)⁻¹ =
        Complex.log (c * ((x₂ : ℂ) + (y : ℂ) * I - a)) - Complex.log (c * ((x₁ : ℂ) + (y : ℂ) * I - a)) := by
    intro c y hpos
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Complex.log (c * ((t : ℂ) + (y : ℂ) * I - a))) (fun x hx => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℝ => c * ((t : ℂ) + (y : ℂ) * I - a)) c x := by
        have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I - a) 1 x := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)).sub_const a
        simpa using h0.const_mul c
      have h2 := ((Complex.hasDerivAt_log (Or.inl (hpos x hx))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h1
      change HasDerivAt (fun t : ℝ => Complex.log (c * ((t : ℂ) + (y : ℂ) * I - a)))
        (c * (c * ((x : ℂ) + (y : ℂ) * I - a))⁻¹) x at h2
      have hc0 : c ≠ 0 := fun h0 => by have := hpos x hx; simp [h0] at this
      have hdiv : c * (c * ((x : ℂ) + (y : ℂ) * I - a))⁻¹ = ((x : ℂ) + (y : ℂ) * I - a)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      rwa [hdiv] at h2
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun x hx h0 => ?_)
      have := hpos x hx; rw [h0, mul_zero, zero_re] at this; exact lt_irrefl 0 this
  have hftc_y : ∀ (c : ℂ) (x : ℝ), (∀ y ∈ uIcc y₁ y₂, 0 < (c * ((x : ℂ) + (y : ℂ) * I - a)).re) →
      I * ∫ y in y₁..y₂, ((x : ℂ) + (y : ℂ) * I - a)⁻¹ =
        Complex.log (c * ((x : ℂ) + (y₂ : ℂ) * I - a)) - Complex.log (c * ((x : ℂ) + (y₁ : ℂ) * I - a)) := by
    intro c x hpos
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Complex.log (c * ((x : ℂ) + (t : ℂ) * I - a))) (fun y hy => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℝ => c * ((x : ℂ) + (t : ℂ) * I - a)) (c * I) y := by
        have h0 : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I - a) I y := by
          simpa using (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)).sub_const a
        simpa using h0.const_mul c
      have h2 := ((Complex.hasDerivAt_log (Or.inl (hpos y hy))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y h1
      change HasDerivAt (fun t : ℝ => Complex.log (c * ((x : ℂ) + (t : ℂ) * I - a)))
        ((c * I) * (c * ((x : ℂ) + (y : ℂ) * I - a))⁻¹) y at h2
      have hc0 : c ≠ 0 := fun h0 => by have := hpos y hy; simp [h0] at this
      have hdiv : c * I * (c * ((x : ℂ) + (y : ℂ) * I - a))⁻¹ = I * ((x : ℂ) + (y : ℂ) * I - a)⁻¹ := by
        rw [mul_inv, mul_comm c I, mul_assoc, ← mul_assoc c, mul_inv_cancel₀ hc0, one_mul]
      rwa [hdiv] at h2
    · refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y hy h0 => ?_))
      have := hpos y hy; rw [h0, mul_zero, zero_re] at this; exact lt_irrefl 0 this
  have hbot := hftc_x I y₁ (fun x _ => by simp; linarith)
  have htop := hftc_x (-I) y₂ (fun x _ => by simp; linarith)
  have hrgt := hftc_y 1 x₂ (fun y _ => by simp; linarith)
  have hlft := hftc_y (-1) x₁ (fun y _ => by simp; linarith)
  unfold rectInt
  rw [mul_sub, hbot, htop, hrgt, hlft]
  have h1 : Complex.log (1 * ((x₂ : ℂ) + (y₂ : ℂ) * I - a)) - Complex.log (-I * ((x₂ : ℂ) + (y₂ : ℂ) * I - a)) = (π / 2 : ℂ) * I := by
    have e1 : 1 * ((x₂ : ℂ) + (y₂ : ℂ) * I - a) = (((x₂ - a.re : ℝ) : ℂ) + ((y₂ - a.im : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    have e2 : -I * ((x₂ : ℂ) + (y₂ : ℂ) * I - a) = (((y₂ - a.im : ℝ) : ℂ) - ((x₂ - a.re : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e1, e2]; exact log_sub_log_rot hB hD
  have h2 : Complex.log (-I * ((x₁ : ℂ) + (y₂ : ℂ) * I - a)) - Complex.log (-1 * ((x₁ : ℂ) + (y₂ : ℂ) * I - a)) = (π / 2 : ℂ) * I := by
    have e1 : -I * ((x₁ : ℂ) + (y₂ : ℂ) * I - a) = (((y₂ - a.im : ℝ) : ℂ) + ((a.re - x₁ : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    have e2 : -1 * ((x₁ : ℂ) + (y₂ : ℂ) * I - a) = (((a.re - x₁ : ℝ) : ℂ) - ((y₂ - a.im : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e1, e2]; exact log_sub_log_rot hD hA
  have h3 : Complex.log (-1 * ((x₁ : ℂ) + (y₁ : ℂ) * I - a)) - Complex.log (I * ((x₁ : ℂ) + (y₁ : ℂ) * I - a)) = (π / 2 : ℂ) * I := by
    have e1 : -1 * ((x₁ : ℂ) + (y₁ : ℂ) * I - a) = (((a.re - x₁ : ℝ) : ℂ) + ((a.im - y₁ : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    have e2 : I * ((x₁ : ℂ) + (y₁ : ℂ) * I - a) = (((a.im - y₁ : ℝ) : ℂ) - ((a.re - x₁ : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e1, e2]; exact log_sub_log_rot hA hC
  have h4 : Complex.log (I * ((x₂ : ℂ) + (y₁ : ℂ) * I - a)) - Complex.log (1 * ((x₂ : ℂ) + (y₁ : ℂ) * I - a)) = (π / 2 : ℂ) * I := by
    have e1 : I * ((x₂ : ℂ) + (y₁ : ℂ) * I - a) = (((a.im - y₁ : ℝ) : ℂ) + ((x₂ - a.re : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    have e2 : 1 * ((x₂ : ℂ) + (y₁ : ℂ) * I - a) = (((x₂ - a.re : ℝ) : ℂ) - ((a.im - y₁ : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e1, e2]; exact log_sub_log_rot hC hB
  linear_combination h1 + h2 + h3 + h4

lemma rectInt_entire_div_sub {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ < a.re) (hx₂ : a.re < x₂) (hy₁ : y₁ < a.im) (hy₂ : a.im < y₂) :
    rectInt (fun s => f s / (s - a)) x₁ x₂ y₁ y₂ = 2 * π * I * f a := by
  have hdslope : Differentiable ℂ (dslope f a) := fun z =>
    ((differentiableOn_dslope univ_mem).mpr hf.differentiableOn).differentiableAt
      (isOpen_univ.mem_nhds (mem_univ z))
  have h0 : rectInt (dslope f a) x₁ x₂ y₁ y₂ = 0 :=
    rectInt_eq_zero_of_differentiableOn hdslope.differentiableOn
  have hedge : ∀ s : ℂ, s ≠ a → f s / (s - a) = f a * (s - a)⁻¹ + dslope f a s := fun s hs => by
    rw [dslope_of_ne f hs, slope_def_field]; field_simp [sub_ne_zero.mpr hs]; ring
  have hcongr : rectInt (fun s => f s / (s - a)) x₁ x₂ y₁ y₂ =
      rectInt (fun s => f a * (s - a)⁻¹ + dslope f a s) x₁ x₂ y₁ y₂ := by
    unfold rectInt
    have hbot : ∫ x in x₁..x₂, f ((x : ℂ) + (y₁ : ℂ) * I) / ((x : ℂ) + (y₁ : ℂ) * I - a) =
        ∫ x in x₁..x₂, (f a * ((x : ℂ) + (y₁ : ℂ) * I - a)⁻¹ + dslope f a ((x : ℂ) + (y₁ : ℂ) * I)) :=
      intervalIntegral.integral_congr fun x _ => hedge _ (fun h => by have := congrArg im h; simp at this; linarith)
    have htop : ∫ x in x₁..x₂, f ((x : ℂ) + (y₂ : ℂ) * I) / ((x : ℂ) + (y₂ : ℂ) * I - a) =
        ∫ x in x₁..x₂, (f a * ((x : ℂ) + (y₂ : ℂ) * I - a)⁻¹ + dslope f a ((x : ℂ) + (y₂ : ℂ) * I)) :=
      intervalIntegral.integral_congr fun x _ => hedge _ (fun h => by have := congrArg im h; simp at this; linarith)
    have hrgt : ∫ y in y₁..y₂, f ((x₂ : ℂ) + (y : ℂ) * I) / ((x₂ : ℂ) + (y : ℂ) * I - a) =
        ∫ y in y₁..y₂, (f a * ((x₂ : ℂ) + (y : ℂ) * I - a)⁻¹ + dslope f a ((x₂ : ℂ) + (y : ℂ) * I)) :=
      intervalIntegral.integral_congr fun y _ => hedge _ (fun h => by have := congrArg re h; simp at this; linarith)
    have hlft : ∫ y in y₁..y₂, f ((x₁ : ℂ) + (y : ℂ) * I) / ((x₁ : ℂ) + (y : ℂ) * I - a) =
        ∫ y in y₁..y₂, (f a * ((x₁ : ℂ) + (y : ℂ) * I - a)⁻¹ + dslope f a ((x₁ : ℂ) + (y : ℂ) * I)) :=
      intervalIntegral.integral_congr fun y _ => hedge _ (fun h => by have := congrArg re h; simp at this; linarith)
    rw [hbot, htop, hrgt, hlft]
  rw [hcongr]
  have hadd : rectInt (fun s => f a * (s - a)⁻¹ + dslope f a s) x₁ x₂ y₁ y₂ =
      rectInt (fun s => f a * (s - a)⁻¹) x₁ x₂ y₁ y₂ + rectInt (dslope f a) x₁ x₂ y₁ y₂ := by
    have h1 : ∀ y : ℝ, y ≠ a.im → IntervalIntegrable (fun x : ℝ => f a * ((x : ℂ) + (y : ℂ) * I - a)⁻¹) volume x₁ x₂ :=
      fun y hy => (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x _ h0 => by
        have := congrArg im h0; simp at this; exact hy (by linarith))).intervalIntegrable
    have h2 : ∀ x : ℝ, x ≠ a.re → IntervalIntegrable (fun y : ℝ => f a * ((x : ℂ) + (y : ℂ) * I - a)⁻¹) volume y₁ y₂ :=
      fun x hx => (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y _ h0 => by
        have := congrArg re h0; simp at this; exact hx (by linarith))).intervalIntegrable
    have h3 : ∀ y : ℝ, IntervalIntegrable (fun x : ℝ => dslope f a ((x : ℂ) + (y : ℂ) * I)) volume x₁ x₂ :=
      fun y => (hdslope.continuous.comp (by fun_prop)).intervalIntegrable _ _
    have h4 : ∀ x : ℝ, IntervalIntegrable (fun y : ℝ => dslope f a ((x : ℂ) + (y : ℂ) * I)) volume y₁ y₂ :=
      fun x => (hdslope.continuous.comp (by fun_prop)).intervalIntegrable _ _
    unfold rectInt
    rw [intervalIntegral.integral_add (h1 y₁ hy₁.ne) (h3 y₁),
      intervalIntegral.integral_add (h1 y₂ hy₂.ne') (h3 y₂),
      intervalIntegral.integral_add (h2 x₂ hx₂.ne') (h4 x₂),
      intervalIntegral.integral_add (h2 x₁ hx₁.ne) (h4 x₁)]
    ring
  rw [hadd, rectInt_const_mul, rectInt_inv_sub hx₁ hx₂ hy₁ hy₂, h0, add_zero, mul_comm]

lemma logDeriv_completedZeta_eq_Xi {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hXi_ne : Xi z ≠ 0) :
    logDeriv completedRiemannZeta z = logDeriv Xi z - 1 / z - 1 / (z - 1) := by
  have hΛ_ne : completedRiemannZeta z ≠ 0 := fun h0 => by
    have := Xi_eq_completedZeta hz0 hz1
    rw [h0, mul_zero] at this; exact hXi_ne this
  have hev : Xi =ᶠ[𝓝 z] fun w => (w * (w - 1)) * completedRiemannZeta w := by
    have hU01 : IsOpen ({(0 : ℂ), 1}ᶜ : Set ℂ) := (isClosed_singleton.union isClosed_singleton).isOpen_compl
    filter_upwards [hU01.mem_nhds (by simp [hz0, hz1])] with w hw
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hw
    exact Xi_eq_completedZeta hw.1 hw.2
  have hld : logDeriv Xi z = logDeriv (fun w => (w * (w - 1)) * completedRiemannZeta w) z := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hp_ne : z * (z - 1) ≠ 0 := mul_ne_zero hz0 (sub_ne_zero.mpr hz1)
  have hdp : HasDerivAt (fun w : ℂ => w * (w - 1)) (2 * z - 1) z := by
    have h1 := (hasDerivAt_id z).fun_mul ((hasDerivAt_id z).sub_const 1)
    simpa only [id, show (1 : ℂ) * (z - 1) + z * 1 = 2 * z - 1 by ring] using h1
  have hld_p : logDeriv (fun w : ℂ => w * (w - 1)) z = 1 / z + 1 / (z - 1) := by
    rw [logDeriv_apply, hdp.deriv]
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    field_simp [hz0, hz1']; ring
  have hmul := logDeriv_mul (f := fun w : ℂ => w * (w - 1)) (g := completedRiemannZeta)
    z hp_ne hΛ_ne hdp.differentiableAt (differentiableAt_completedZeta hz0 hz1)
  rw [hld_p] at hmul
  rw [hld, hmul]; ring

lemma rectInt_completedZeta {f : ℂ → ℂ} (hf : Differentiable ℂ f) {T : ℝ} (hT : 1 < T)
    (hno : ∀ ρ : ℂ, Xi ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T) :
    ∃ S : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ S ↔ Xi ρ = 0 ∧ |ρ.im| < T) ∧
      rectInt (fun s => f s * logDeriv completedRiemannZeta s) (-1) 2 (-T) T =
        2 * π * I * ((∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * f ρ) - f 0 - f 1) := by
  let K : Set ℂ := Icc (-2 : ℝ) 3 ×ℂ Icc (-(T + 1)) (T + 1)
  have hK_cpt : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hfinK : (MeromorphicOn.divisor Xi K).support.Finite :=
    (MeromorphicOn.divisor Xi K).finiteSupport hK_cpt
  let SK : Finset ℂ := hfinK.toFinset
  let D_out : Finset ℝ := (SK.image fun ρ => |ρ.im|).filter (fun d => T < d)
  let F : Finset ℝ := insert (T + 1) D_out
  have hFne : F.Nonempty := Finset.insert_nonempty _ _
  let m : ℝ := F.min' hFne
  have hm_le : m ≤ T + 1 := Finset.min'_le F (T + 1) (Finset.mem_insert_self _ _)
  have hm_gt : T < m := by
    have hmem : m ∈ F := Finset.min'_mem F hFne
    rcases Finset.mem_insert.mp hmem with hT1 | hD
    · rw [hT1]; linarith
    · exact (Finset.mem_filter.mp hD).2
  let T' : ℝ := (T + m) / 2
  have hT_lt : T < T' := by dsimp [T']; linarith
  have hT'_lt : T' < m := by dsimp [T']; linarith
  have hT'_le : T' ≤ T + 1 := by dsimp [T']; linarith
  let U : Set ℂ := Ioo (-2 : ℝ) 3 ×ℂ Ioo (-T') T'
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hU_sub_K : U ⊆ K := fun z hz => ⟨Ioo_subset_Icc_self hz.1,
    ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hfinU : (MeromorphicOn.divisor Xi U).support.Finite :=
    hfinK.subset fun u hu => by
      rw [Function.mem_support, divisor_Xi_ne_zero_iff] at hu ⊢
      exact ⟨hU_sub_K hu.1, hu.2⟩
  let S : Finset ℂ := hfinU.toFinset
  have hS_spec : ∀ ρ : ℂ, ρ ∈ S ↔ Xi ρ = 0 ∧ |ρ.im| < T := fun ρ => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, divisor_Xi_ne_zero_iff]
    constructor
    · rintro ⟨hU, h0⟩
      refine ⟨h0, ?_⟩
      by_contra hge
      push Not at hge
      have hne_T : |ρ.im| ≠ T := fun heq => by
        rcases eq_or_eq_neg_of_abs_eq heq with h1 | h2
        · exact (hno ρ h0).1 h1
        · exact (hno ρ h0).2 h2
      have hgt : T < |ρ.im| := lt_of_le_of_ne hge hne_T.symm
      have hρSK : ρ ∈ SK := hfinK.mem_toFinset.mpr (Function.mem_support.mpr
        (divisor_Xi_ne_zero_iff.mpr ⟨hU_sub_K hU, h0⟩))
      have hle : m ≤ |ρ.im| := Finset.min'_le F _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hρSK, hgt⟩))
      have habs_lt : |ρ.im| < T' := abs_lt.mpr hU.2
      linarith
    · rintro ⟨h0, hlt⟩
      have hstrip := (Xi_eq_zero_iff ρ).mp h0
      exact ⟨⟨⟨by linarith [hstrip.1], by linarith [hstrip.2.1]⟩,
        ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩⟩, h0⟩
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := extract_zeros_Xi_on_open hU_open hfinU
  have hrect_sub : uIcc (-1 : ℝ) 2 ×ℂ uIcc (-T) T ⊆ U := fun z ⟨hre, him⟩ => by
    rw [uIcc_of_le (by norm_num)] at hre
    rw [uIcc_of_le (by linarith)] at him
    exact ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩, ⟨by linarith [him.1], by linarith [him.2]⟩⟩
  have hlogg_diff : DifferentiableOn ℂ (fun s => f s * logDeriv g s) (uIcc (-1 : ℝ) 2 ×ℂ uIcc (-T) T) := fun z hz => by
    have hzU := hrect_sub hz
    have hg1 : DifferentiableAt ℂ g z := (hg_an z hzU).differentiableAt
    have hg2 : DifferentiableAt ℂ (deriv g) z := (hg_an.deriv z hzU).differentiableAt
    exact ((hf z).mul (hg2.div hg1 (hg_ne z hzU))).differentiableWithinAt
  have hlogg_zero : rectInt (fun s => f s * logDeriv g s) (-1) 2 (-T) T = 0 :=
    rectInt_eq_zero_of_differentiableOn hlogg_diff
  have hlogXi_eq : ∀ z ∈ U, Xi z ≠ 0 →
      f z * logDeriv Xi z = (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f z / (z - ρ))) + f z * logDeriv g z := by
    intro z hzU hz_ne
    have hzr_ne : ∀ ρ ∈ S, z - ρ ≠ 0 := fun ρ hρ h0 => by
      have : z = ρ := sub_eq_zero.mp h0
      rw [this] at hz_ne; exact hz_ne ((hS_spec ρ).mp hρ).1
    have hev : Xi =ᶠ[𝓝 z] fun w => (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) * g w := by
      filter_upwards [hU_open.mem_nhds hzU] with w hw
      exact hg_eq w hw
    have hld_eq : logDeriv Xi z = logDeriv (fun w => (∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) * g w) z := by
      rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    have hP_ne : (∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Xi ρ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hzr_ne ρ hρ)
    have hP_diff : DifferentiableAt ℂ (fun w => ∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) z :=
      DifferentiableAt.fun_finsetProd fun ρ _ => ((differentiableAt_id.sub_const ρ).pow _)
    rw [hld_eq, logDeriv_mul z hP_ne (hg_ne z hzU) hP_diff (hg_an z hzU).differentiableAt,
      show logDeriv (fun w => ∏ ρ ∈ S, (w - ρ) ^ analyticOrderNatAt Xi ρ) z =
          ∑ ρ ∈ S, logDeriv (fun w => (w - ρ) ^ analyticOrderNatAt Xi ρ) z from
        logDeriv_finset_prod S (fun ρ _ => (differentiableAt_id.sub_const ρ).pow _)
          (fun ρ hρ => pow_ne_zero _ (hzr_ne ρ hρ)),
      mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hd : HasDerivAt (fun w : ℂ => (w - ρ) ^ analyticOrderNatAt Xi ρ)
        ((analyticOrderNatAt Xi ρ : ℂ) * (z - ρ) ^ (analyticOrderNatAt Xi ρ - 1)) z := by
      simpa using ((hasDerivAt_id z).sub_const ρ).fun_pow (analyticOrderNatAt Xi ρ)
    rw [logDeriv_apply, hd.deriv]
    cases hm : analyticOrderNatAt Xi ρ with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one, pow_succ]
      have hne := hzr_ne ρ hρ
      have hpk : (z - ρ) ^ k ≠ 0 := pow_ne_zero k hne
      field_simp [hne, hpk]
  have hedge_ok : ∀ z : ℂ, z ∈ U → (z.re = -1 ∨ z.re = 2 ∨ z.im = -T ∨ z.im = T) →
      z ≠ 0 ∧ z ≠ 1 ∧ Xi z ≠ 0 := fun z _ hb => by
    refine ⟨?_, ?_, ?_⟩
    · intro h0; rcases hb with h | h | h | h <;> (rw [h0] at h; simp at h; try linarith)
    · intro h1; rcases hb with h | h | h | h <;> (rw [h1] at h; simp at h; try linarith)
    · intro hXi
      have hst := (Xi_eq_zero_iff z).mp hXi
      rcases hb with h | h | h | h
      · linarith [hst.1]
      · linarith [hst.2.1]
      · exact (hno z hXi).2 h
      · exact (hno z hXi).1 h
  have hcongr_edge : ∀ z : ℂ, z ∈ U → (z.re = -1 ∨ z.re = 2 ∨ z.im = -T ∨ z.im = T) →
      f z * logDeriv completedRiemannZeta z =
        (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f z / (z - ρ))) + f z * logDeriv g z
          - f z / (z - 0) - f z / (z - 1) := fun z hzU hb => by
    obtain ⟨h0, h1, hXi⟩ := hedge_ok z hzU hb
    rw [logDeriv_completedZeta_eq_Xi h0 h1 hXi]
    have hmul : f z * (logDeriv Xi z - 1 / z - 1 / (z - 1)) =
        f z * logDeriv Xi z - f z / (z - 0) - f z / (z - 1) := by simp [sub_zero]; ring
    rw [hmul, hlogXi_eq z hzU hXi]
  have hrect_congr : rectInt (fun z => f z * logDeriv completedRiemannZeta z) (-1) 2 (-T) T =
      rectInt (fun z => (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f z / (z - ρ))) +
        f z * logDeriv g z - f z / (z - 0) - f z / (z - 1)) (-1) 2 (-T) T := by
    unfold rectInt
    have hb1 : ∫ x in (-1 : ℝ)..2, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I) * logDeriv completedRiemannZeta ((x : ℂ) + ((-T : ℝ) : ℂ) * I) =
        ∫ x in (-1 : ℝ)..2, ((∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f ((x : ℂ) + ((-T : ℝ) : ℂ) * I) / ((x : ℂ) + ((-T : ℝ) : ℂ) * I - ρ))) +
          f ((x : ℂ) + ((-T : ℝ) : ℂ) * I) * logDeriv g ((x : ℂ) + ((-T : ℝ) : ℂ) * I) -
          f ((x : ℂ) + ((-T : ℝ) : ℂ) * I) / ((x : ℂ) + ((-T : ℝ) : ℂ) * I - 0) -
          f ((x : ℂ) + ((-T : ℝ) : ℂ) * I) / ((x : ℂ) + ((-T : ℝ) : ℂ) * I - 1)) :=
      intervalIntegral.integral_congr fun x hx => hcongr_edge _ (hrect_sub ⟨by simpa using hx, by simp [left_mem_uIcc]⟩) (Or.inr (Or.inr (Or.inl (by simp))))
    have hb2 : ∫ x in (-1 : ℝ)..2, f ((x : ℂ) + (T : ℂ) * I) * logDeriv completedRiemannZeta ((x : ℂ) + (T : ℂ) * I) =
        ∫ x in (-1 : ℝ)..2, ((∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f ((x : ℂ) + (T : ℂ) * I) / ((x : ℂ) + (T : ℂ) * I - ρ))) +
          f ((x : ℂ) + (T : ℂ) * I) * logDeriv g ((x : ℂ) + (T : ℂ) * I) -
          f ((x : ℂ) + (T : ℂ) * I) / ((x : ℂ) + (T : ℂ) * I - 0) -
          f ((x : ℂ) + (T : ℂ) * I) / ((x : ℂ) + (T : ℂ) * I - 1)) :=
      intervalIntegral.integral_congr fun x hx => hcongr_edge _ (hrect_sub ⟨by simpa using hx, by simp [right_mem_uIcc]⟩) (Or.inr (Or.inr (Or.inr (by simp))))
    have hb3 : ∫ y in (-T)..T, f (((2 : ℝ) : ℂ) + (y : ℂ) * I) * logDeriv completedRiemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I) =
        ∫ y in (-T)..T, ((∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f (((2 : ℝ) : ℂ) + (y : ℂ) * I) / (((2 : ℝ) : ℂ) + (y : ℂ) * I - ρ))) +
          f (((2 : ℝ) : ℂ) + (y : ℂ) * I) * logDeriv g (((2 : ℝ) : ℂ) + (y : ℂ) * I) -
          f (((2 : ℝ) : ℂ) + (y : ℂ) * I) / (((2 : ℝ) : ℂ) + (y : ℂ) * I - 0) -
          f (((2 : ℝ) : ℂ) + (y : ℂ) * I) / (((2 : ℝ) : ℂ) + (y : ℂ) * I - 1)) :=
      intervalIntegral.integral_congr fun y hy => hcongr_edge _ (hrect_sub ⟨by simp [right_mem_uIcc], by simpa using hy⟩) (Or.inr (Or.inl (by simp)))
    have hb4 : ∫ y in (-T)..T, f (((-1 : ℝ) : ℂ) + (y : ℂ) * I) * logDeriv completedRiemannZeta (((-1 : ℝ) : ℂ) + (y : ℂ) * I) =
        ∫ y in (-T)..T, ((∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f (((-1 : ℝ) : ℂ) + (y : ℂ) * I) / (((-1 : ℝ) : ℂ) + (y : ℂ) * I - ρ))) +
          f (((-1 : ℝ) : ℂ) + (y : ℂ) * I) * logDeriv g (((-1 : ℝ) : ℂ) + (y : ℂ) * I) -
          f (((-1 : ℝ) : ℂ) + (y : ℂ) * I) / (((-1 : ℝ) : ℂ) + (y : ℂ) * I - 0) -
          f (((-1 : ℝ) : ℂ) + (y : ℂ) * I) / (((-1 : ℝ) : ℂ) + (y : ℂ) * I - 1)) :=
      intervalIntegral.integral_congr fun y hy => hcongr_edge _ (hrect_sub ⟨by simp [left_mem_uIcc], by simpa using hy⟩) (Or.inl (by simp))
    rw [hb1, hb2, hb3, hb4]
  have hint_pole : ∀ a : ℂ, -1 < a.re → a.re < 2 → -T < a.im → a.im < T →
      (IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((-T : ℝ) : ℂ) * I) / ((x : ℂ) + ((-T : ℝ) : ℂ) * I - a)) volume (-1) 2 ∧
       IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (T : ℂ) * I) / ((x : ℂ) + (T : ℂ) * I - a)) volume (-1) 2 ∧
       IntervalIntegrable (fun y : ℝ => f (((2 : ℝ) : ℂ) + (y : ℂ) * I) / (((2 : ℝ) : ℂ) + (y : ℂ) * I - a)) volume (-T) T ∧
       IntervalIntegrable (fun y : ℝ => f (((-1 : ℝ) : ℂ) + (y : ℂ) * I) / (((-1 : ℝ) : ℂ) + (y : ℂ) * I - a)) volume (-T) T) :=
    fun a ha1 ha2 ha3 ha4 =>
      ⟨(hf.continuous.comp (by fun_prop)).continuousOn.div (by fun_prop) (fun x _ h => by have := congrArg im h; simp at this; linarith) |>.intervalIntegrable,
       (hf.continuous.comp (by fun_prop)).continuousOn.div (by fun_prop) (fun x _ h => by have := congrArg im h; simp at this; linarith) |>.intervalIntegrable,
       (hf.continuous.comp (by fun_prop)).continuousOn.div (by fun_prop) (fun y _ h => by have := congrArg re h; simp at this; linarith) |>.intervalIntegrable,
       (hf.continuous.comp (by fun_prop)).continuousOn.div (by fun_prop) (fun y _ h => by have := congrArg re h; simp at this; linarith) |>.intervalIntegrable⟩
  have hS_in : ∀ ρ ∈ S, -1 < ρ.re ∧ ρ.re < 2 ∧ -T < ρ.im ∧ ρ.im < T := fun ρ hρ => by
    obtain ⟨h0, hlt⟩ := (hS_spec ρ).mp hρ
    have hst := (Xi_eq_zero_iff ρ).mp h0
    exact ⟨by linarith [hst.1], by linarith [hst.2.1], (abs_lt.mp hlt).1, (abs_lt.mp hlt).2⟩
  have hg_int_edge :
      IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((-T : ℝ) : ℂ) * I) * logDeriv g ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) volume (-1) 2 ∧
      IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (T : ℂ) * I) * logDeriv g ((x : ℂ) + (T : ℂ) * I)) volume (-1) 2 ∧
      IntervalIntegrable (fun y : ℝ => f (((2 : ℝ) : ℂ) + (y : ℂ) * I) * logDeriv g (((2 : ℝ) : ℂ) + (y : ℂ) * I)) volume (-T) T ∧
      IntervalIntegrable (fun y : ℝ => f (((-1 : ℝ) : ℂ) + (y : ℂ) * I) * logDeriv g (((-1 : ℝ) : ℂ) + (y : ℂ) * I)) volume (-T) T :=
    ⟨(hlogg_diff.continuousOn.comp (by fun_prop) fun x hx => ⟨by simpa using hx, by simp [left_mem_uIcc]⟩).intervalIntegrable,
     (hlogg_diff.continuousOn.comp (by fun_prop) fun x hx => ⟨by simpa using hx, by simp [right_mem_uIcc]⟩).intervalIntegrable,
     (hlogg_diff.continuousOn.comp (by fun_prop) fun y hy => ⟨by simp [right_mem_uIcc], by simpa using hy⟩).intervalIntegrable,
     (hlogg_diff.continuousOn.comp (by fun_prop) fun y hy => ⟨by simp [left_mem_uIcc], by simpa using hy⟩).intervalIntegrable⟩
  have h0_int := hint_pole 0 (by simp) (by simp) (by simp; linarith) (by simp; linarith)
  have h1_int := hint_pole 1 (by simp) (by simp) (by simp; linarith) (by simp; linarith)
  have hsum_int : ∀ {s : Finset ℂ} {h : ℂ → ℝ → ℂ} {a b : ℝ},
      (∀ ρ ∈ s, IntervalIntegrable (h ρ) volume a b) →
      IntervalIntegrable (fun x => ∑ ρ ∈ s, h ρ x) volume a b := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => intro _ _ _ _; simp
    | @insert c t hc ih =>
      intro h a b hh
      have heq : (fun x => ∑ ρ ∈ insert c t, h ρ x) = fun x => h c x + ∑ ρ ∈ t, h ρ x := by
        ext x; exact Finset.sum_insert hc
      rw [heq]
      exact (hh c (Finset.mem_insert_self _ _)).add (ih fun ρ hρ => hh ρ (Finset.mem_insert_of_mem hρ))
  have hS_int1 : IntervalIntegrable (fun x : ℝ => ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f ((x : ℂ) + ((-T : ℝ) : ℂ) * I) / ((x : ℂ) + ((-T : ℝ) : ℂ) * I - ρ))) volume (-1) 2 :=
    hsum_int fun ρ hρ => by obtain ⟨a1, a2, a3, a4⟩ := hS_in ρ hρ; exact (hint_pole ρ a1 a2 a3 a4).1.const_mul _
  have hS_int2 : IntervalIntegrable (fun x : ℝ => ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f ((x : ℂ) + (T : ℂ) * I) / ((x : ℂ) + (T : ℂ) * I - ρ))) volume (-1) 2 :=
    hsum_int fun ρ hρ => by obtain ⟨a1, a2, a3, a4⟩ := hS_in ρ hρ; exact (hint_pole ρ a1 a2 a3 a4).2.1.const_mul _
  have hS_int3 : IntervalIntegrable (fun y : ℝ => ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f (((2 : ℝ) : ℂ) + (y : ℂ) * I) / (((2 : ℝ) : ℂ) + (y : ℂ) * I - ρ))) volume (-T) T :=
    hsum_int fun ρ hρ => by obtain ⟨a1, a2, a3, a4⟩ := hS_in ρ hρ; exact (hint_pole ρ a1 a2 a3 a4).2.2.1.const_mul _
  have hS_int4 : IntervalIntegrable (fun y : ℝ => ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f (((-1 : ℝ) : ℂ) + (y : ℂ) * I) / (((-1 : ℝ) : ℂ) + (y : ℂ) * I - ρ))) volume (-T) T :=
    hsum_int fun ρ hρ => by obtain ⟨a1, a2, a3, a4⟩ := hS_in ρ hρ; exact (hint_pole ρ a1 a2 a3 a4).2.2.2.const_mul _
  have hsum_eval : rectInt (fun z => (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * (f z / (z - ρ))) +
        f z * logDeriv g z - f z / (z - 0) - f z / (z - 1)) (-1) 2 (-T) T =
      (∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * rectInt (fun z => f z / (z - ρ)) (-1) 2 (-T) T) +
        rectInt (fun z => f z * logDeriv g z) (-1) 2 (-T) T -
        rectInt (fun z => f z / (z - 0)) (-1) 2 (-T) T -
        rectInt (fun z => f z / (z - 1)) (-1) 2 (-T) T := by
    unfold rectInt
    rw [intervalIntegral.integral_sub ((hS_int1.add hg_int_edge.1).sub h0_int.1) h1_int.1,
      intervalIntegral.integral_sub (hS_int1.add hg_int_edge.1) h0_int.1,
      intervalIntegral.integral_add hS_int1 hg_int_edge.1,
      intervalIntegral.integral_finsetSum (fun ρ hρ => by obtain ⟨a1, a2, a3, a4⟩ := hS_in ρ hρ; exact (hint_pole ρ a1 a2 a3 a4).1.const_mul _),
      intervalIntegral.integral_sub ((hS_int2.add hg_int_edge.2.1).sub h0_int.2.1) h1_int.2.1,
      intervalIntegral.integral_sub (hS_int2.add hg_int_edge.2.1) h0_int.2.1,
      intervalIntegral.integral_add hS_int2 hg_int_edge.2.1,
      intervalIntegral.integral_finsetSum (fun ρ hρ => by obtain ⟨a1, a2, a3, a4⟩ := hS_in ρ hρ; exact (hint_pole ρ a1 a2 a3 a4).2.1.const_mul _),
      intervalIntegral.integral_sub ((hS_int3.add hg_int_edge.2.2.1).sub h0_int.2.2.1) h1_int.2.2.1,
      intervalIntegral.integral_sub (hS_int3.add hg_int_edge.2.2.1) h0_int.2.2.1,
      intervalIntegral.integral_add hS_int3 hg_int_edge.2.2.1,
      intervalIntegral.integral_finsetSum (fun ρ hρ => by obtain ⟨a1, a2, a3, a4⟩ := hS_in ρ hρ; exact (hint_pole ρ a1 a2 a3 a4).2.2.1.const_mul _),
      intervalIntegral.integral_sub ((hS_int4.add hg_int_edge.2.2.2).sub h0_int.2.2.2) h1_int.2.2.2,
      intervalIntegral.integral_sub (hS_int4.add hg_int_edge.2.2.2) h0_int.2.2.2,
      intervalIntegral.integral_add hS_int4 hg_int_edge.2.2.2,
      intervalIntegral.integral_finsetSum (fun ρ hρ => by obtain ⟨a1, a2, a3, a4⟩ := hS_in ρ hρ; exact (hint_pole ρ a1 a2 a3 a4).2.2.2.const_mul _)]
    simp only [intervalIntegral.integral_const_mul, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [mul_left_comm I]
    ring
  refine ⟨S, hS_spec, ?_⟩
  rw [hrect_congr, hsum_eval, hlogg_zero,
    rectInt_entire_div_sub hf (by simp) (by simp) (by simp; linarith) (by simp; linarith),
    rectInt_entire_div_sub hf (by simp) (by simp) (by simp; linarith) (by simp; linarith)]
  have hS_res : ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * rectInt (fun z => f z / (z - ρ)) (-1) 2 (-T) T =
      2 * π * I * ∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * f ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨a1, a2, a3, a4⟩ := hS_in ρ hρ
    rw [rectInt_entire_div_sub hf a1 a2 a3 a4]; ring
  rw [hS_res]; ring

lemma logDeriv_completedZeta_one_sub {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    logDeriv completedRiemannZeta (1 - s) = -logDeriv completedRiemannZeta s := by
  have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h1s1 : 1 - s ≠ 1 := fun h => hs0 (by linear_combination -h)
  have hd : HasDerivAt (completedRiemannZeta ∘ fun w : ℂ => 1 - w)
      (-deriv completedRiemannZeta (1 - s)) s := by
    have h1 := (differentiableAt_completedZeta h1s0 h1s1).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => 1 - w) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    simpa using h1.comp s h2
  have heq : (completedRiemannZeta ∘ fun w : ℂ => 1 - w) = completedRiemannZeta :=
    funext completedRiemannZeta_one_sub
  rw [heq] at hd
  have hder : deriv completedRiemannZeta (1 - s) = -deriv completedRiemannZeta s := by
    linear_combination hd.deriv
  rw [logDeriv_apply, logDeriv_apply, completedRiemannZeta_one_sub, hder, neg_div]

abbrev ZetaZeros : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0}

lemma summable_zero_sum {k : ℝ → ℂ} (hk : ContDiff ℝ 4 k) (hsupp : HasCompactSupport k) :
    Summable (fun ρ : ZetaZeros => (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ)) := by
  obtain ⟨C_M, hC_M, hdec⟩ := M_strip_decay hk hsupp 0 1
  obtain ⟨C_N, hC_N, hcnt⟩ := Xi_zero_count_ball
  refine Summable.of_norm ?_
  have hband : ∀ m : ℤ, ∃ F : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ F ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 ∧ (m : ℝ) ≤ ρ.im ∧ ρ.im < (m : ℝ) + 1) ∧
      ∑ ρ ∈ F, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ C_N * (|(m : ℝ)| + 2) := by
    intro m
    set B : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 ∧ (m : ℝ) ≤ s.im ∧ s.im < (m : ℝ) + 1}
    have hsub : B ⊆ (MeromorphicOn.divisor Xi (Metric.closedBall (3 + (m : ℂ) * I) (11 / 2))).support := by
      intro ρ ⟨h1, h2, h3, h4, h5⟩
      rw [Function.mem_support, divisor_Xi_ne_zero_iff]
      refine ⟨?_, (Xi_eq_zero_iff ρ).mpr ⟨h1, h2, h3⟩⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have htri := Complex.norm_le_abs_re_add_abs_im (ρ - (3 + (m : ℂ) * I))
      have hre : (ρ - (3 + (m : ℂ) * I)).re = ρ.re - 3 := by simp
      have him : (ρ - (3 + (m : ℂ) * I)).im = ρ.im - m := by simp
      rw [hre, him] at htri
      have h1' : |ρ.re - 3| ≤ 3 := by rw [abs_le]; constructor <;> linarith
      have h2' : |ρ.im - m| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      linarith
    have hSfin := (MeromorphicOn.divisor Xi (Metric.closedBall (3 + (m : ℂ) * I) (11 / 2))).finiteSupport
      (isCompact_closedBall _ _)
    have hBfin : B.Finite := hSfin.subset hsub
    refine ⟨hBfin.toFinset, fun ρ => hBfin.mem_toFinset, ?_⟩
    have hsub_fin : hBfin.toFinset ⊆ hSfin.toFinset := fun ρ hρ =>
      hSfin.mem_toFinset.mpr (hsub (hBfin.mem_toFinset.mp hρ))
    have hsum1 : (∑ ρ ∈ hBfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) =
        ∑ ρ ∈ hBfin.toFinset, (analyticOrderNatAt Xi ρ : ℝ) := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hρB := hBfin.mem_toFinset.mp hρ
      rw [analyticOrderNatAt_Xi_eq hρB.1 hρB.2.1]
    rw [hsum1]
    have hsum2 : (∑ ρ ∈ hBfin.toFinset, (analyticOrderNatAt Xi ρ : ℝ)) ≤
        ∑ ρ ∈ hSfin.toFinset, (analyticOrderNatAt Xi ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun _ _ _ => Nat.cast_nonneg _
    have hsum3 : (∑ ρ ∈ hSfin.toFinset, (analyticOrderNatAt Xi ρ : ℝ)) =
        (∑ᶠ u, MeromorphicOn.divisor Xi (Metric.closedBall (3 + (m : ℂ) * I) (11 / 2)) u : ℝ) := by
      have hsupp_sub : Function.support (fun u => ((MeromorphicOn.divisor Xi (Metric.closedBall (3 + (m : ℂ) * I) (11 / 2)) u : ℤ) : ℝ)) ⊆ hSfin.toFinset := by
        intro u hu
        rw [Function.mem_support, Int.cast_ne_zero] at hu
        exact hSfin.mem_toFinset.mpr (Function.mem_support.mpr hu)
      rw [finsum_eq_sum_of_support_subset _ hsupp_sub]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hρm : ρ ∈ Metric.closedBall (3 + (m : ℂ) * I) (11 / 2) :=
        (divisor_Xi_ne_zero_iff.mp (Function.mem_support.mp (hSfin.mem_toFinset.mp hρ))).1
      rw [divisor_Xi_eq hρm]; norm_cast
    have hcm := hcnt (m : ℝ)
    rw [Complex.ofReal_intCast] at hcm
    linarith
  choose Bm hBm_spec hBm_bd using hband
  have hZ_sum : Summable (fun m : ℤ => C_M * C_N * ((|(m : ℝ)| + 2) / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4)) := by
    have hnat : Summable (fun n : ℕ => ((n : ℝ) + 2) / (1 + max 0 ((n : ℝ) - 1)) ^ 4) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
        have := (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective Nat.succ_injective
        exact this.congr fun n => by simp [Nat.cast_add, Nat.cast_one]
      refine (h2.mul_left 32).of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      have hbase : ((n : ℝ) + 1) / 2 ≤ 1 + max 0 ((n : ℝ) - 1) := by
        rcases le_or_gt (n : ℝ) 1 with hn | hn
        · linarith [le_max_left (0 : ℝ) ((n : ℝ) - 1)]
        · linarith [le_max_right (0 : ℝ) ((n : ℝ) - 1)]
      have hpow4 : (((n : ℝ) + 1) / 2) ^ 4 ≤ (1 + max 0 ((n : ℝ) - 1)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hbase 4
      have hinv : ((n : ℝ) + 1) ^ (-2 : ℝ) = 1 / ((n : ℝ) + 1) ^ 2 := by
        rw [Real.rpow_neg (by positivity), one_div]; simp
      rw [hinv]
      calc ((n : ℝ) + 2) / (1 + max 0 ((n : ℝ) - 1)) ^ 4
          ≤ ((n : ℝ) + 2) / (((n : ℝ) + 1) / 2) ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow4
        _ = 16 * ((n : ℝ) + 2) / ((n : ℝ) + 1) ^ 4 := by field_simp; ring
        _ ≤ 32 * (1 / ((n : ℝ) + 1) ^ 2) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have hlin : 16 * ((n : ℝ) + 2) ≤ 32 * ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
            have hmul := mul_le_mul_of_nonneg_right hlin (sq_nonneg ((n : ℝ) + 1))
            linarith [show 32 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 = 32 * ((n : ℝ) + 1) ^ 4 by ring]
    refine (summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩).mul_left (C_M * C_N)
    · exact hnat.congr fun n => by simp
    · exact hnat.congr fun n => by simp
  refine summable_of_sum_le (fun _ => norm_nonneg _) (c := ∑' m : ℤ, C_M * C_N * ((|(m : ℝ)| + 2) / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4)) fun F => ?_
  let M_set : Finset ℤ := F.image fun ρ : ZetaZeros => ⌊(ρ : ℂ).im⌋
  have hF_split : ∑ ρ ∈ F, ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ)‖ ≤
      ∑ m ∈ M_set, C_M * C_N * ((|(m : ℝ)| + 2) / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ : ZetaZeros => ⌊(ρ : ℂ).im⌋) (t := M_set)
      (fun ρ hρ => Finset.mem_image_of_mem _ hρ)]
    refine Finset.sum_le_sum fun m _ => ?_
    let Fm := F.filter fun ρ : ZetaZeros => ⌊(ρ : ℂ).im⌋ = m
    have hterm : ∀ ρ ∈ Fm, ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ)‖ ≤
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (C_M / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4) := fun ρ hρ => by
      rw [norm_mul, Complex.norm_natCast]
      have hfl : ⌊(ρ : ℂ).im⌋ = m := (Finset.mem_filter.mp hρ).2
      have hlo : (m : ℝ) ≤ (ρ : ℂ).im := by rw [← hfl]; exact Int.floor_le _
      have hhi : (ρ : ℂ).im < (m : ℝ) + 1 := by rw [← hfl]; exact Int.lt_floor_add_one _
      have habs : max 0 (|(m : ℝ)| - 1) ≤ |(ρ : ℂ).im| := by
        refine max_le (abs_nonneg _) ?_
        have := abs_sub_abs_le_abs_sub (m : ℝ) (ρ : ℂ).im
        have hd : |(m : ℝ) - (ρ : ℂ).im| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        linarith
      refine mul_le_mul_of_nonneg_left ((hdec (ρ : ℂ) ρ.2.1.le ρ.2.2.1.le).trans ?_) (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_left hC_M.le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4)
    have hFm_sub : Fm.image Subtype.val ⊆ Bm m := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨ρ, hρ, rfl⟩
      have hfl : ⌊(ρ : ℂ).im⌋ = m := (Finset.mem_filter.mp hρ).2
      exact (hBm_spec m _).mpr ⟨ρ.2.1, ρ.2.2.1, ρ.2.2.2, by rw [← hfl]; exact Int.floor_le _, by rw [← hfl]; exact Int.lt_floor_add_one _⟩
    have hcnt_m : ∑ ρ ∈ Fm, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤ C_N * (|(m : ℝ)| + 2) := by
      have hinj : Set.InjOn (Subtype.val : ZetaZeros → ℂ) Fm := fun _ _ _ _ h => Subtype.ext h
      rw [← Finset.sum_image (f := fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℝ)) (g := Subtype.val) hinj]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hFm_sub fun _ _ _ => Nat.cast_nonneg _).trans (hBm_bd m)
    calc ∑ ρ ∈ Fm, ‖(analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ)‖
        ≤ ∑ ρ ∈ Fm, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (C_M / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4) :=
          Finset.sum_le_sum hterm
      _ = (∑ ρ ∈ Fm, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) * (C_M / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (C_N * (|(m : ℝ)| + 2)) * (C_M / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4) :=
          mul_le_mul_of_nonneg_right hcnt_m (by positivity)
      _ = C_M * C_N * ((|(m : ℝ)| + 2) / (1 + max 0 (|(m : ℝ)| - 1)) ^ 4) := by ring
  exact hF_split.trans (hZ_sum.sum_le_tsum M_set fun m _ => by positivity)

lemma explicit_formula_contour {k : ℝ → ℂ} (hk : ContDiff ℝ 4 k) (hsupp : HasCompactSupport k)
    (hΛ_int : Integrable (fun t : ℝ =>
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I))) :
    (∑' ρ : ZetaZeros, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ)) =
      M k 0 + M k 1 +
        (1 / (2 * π : ℂ)) * ∫ t : ℝ,
          (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
            logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I) := by
  obtain ⟨C_M, hC_M, hdec⟩ := M_strip_decay hk hsupp (-1) 2
  obtain ⟨C_H, hC_H, hlines⟩ := exists_good_horizontal_lines
  have hlines' : ∀ n : ℕ, ∃ T : ℝ, ((n + 2 : ℕ) : ℝ) < T ∧ T < ((n + 2 : ℕ) : ℝ) + 1 ∧
      (∀ ρ : ℂ, Xi ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T) ∧
      (∀ σ ∈ Icc (-1 : ℝ) 2,
        ‖logDeriv Xi ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C_H * (((n + 2 : ℕ) : ℝ) + 2) ^ 2 ∧
        ‖logDeriv Xi ((σ : ℂ) - (T : ℂ) * I)‖ ≤ C_H * (((n + 2 : ℕ) : ℝ) + 2) ^ 2) :=
    fun n => hlines (n + 2) (by omega)
  choose T hT_lo hT_hi hT_no hT_bd using hlines'
  have hT_gt1 : ∀ n : ℕ, 1 < T n := fun n => by have := hT_lo n; push_cast at this; linarith
  have hT_top : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => (hT_lo n).le) (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hrect_n : ∀ n : ℕ, ∃ S : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ S ↔ Xi ρ = 0 ∧ |ρ.im| < T n) ∧
      rectInt (fun s => M k s * logDeriv completedRiemannZeta s) (-1) 2 (-T n) (T n) =
        2 * π * I * ((∑ ρ ∈ S, (analyticOrderNatAt Xi ρ : ℂ) * M k ρ) - M k 0 - M k 1) :=
    fun n => rectInt_completedZeta (differentiable_M hk.continuous hsupp) (hT_gt1 n) (hT_no n)
  choose Sn hSn_spec hSn_eq using hrect_n
  -- 1. Zero sums converge to tsum over ZetaZeros
  have hzero_tend : Tendsto (fun n : ℕ => ∑ ρ ∈ Sn n, (analyticOrderNatAt Xi ρ : ℂ) * M k ρ) atTop
      (𝓝 (∑' ρ : ZetaZeros, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ))) := by
    have hsum := summable_zero_sum hk hsupp
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hsum.hasSum) ε hε
    have hbound_F : ∃ R : ℝ, ∀ ρ ∈ F, |(ρ : ℂ).im| < R := by
      refine ⟨(∑ ρ ∈ F, |(ρ : ℂ).im|) + 1, fun ρ hρ => ?_⟩
      have hle : |(ρ : ℂ).im| ≤ ∑ ρ' ∈ F, |(ρ' : ℂ).im| :=
        Finset.single_le_sum (f := fun ρ' : ZetaZeros => |(ρ' : ℂ).im|) (fun _ _ => abs_nonneg _) hρ
      linarith
    obtain ⟨R, hR⟩ := hbound_F
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hT_top) R)
    refine ⟨N, fun n hn => ?_⟩
    let emb : {x // x ∈ Sn n} ↪ ZetaZeros :=
      ⟨fun x => ⟨x.1, (Xi_eq_zero_iff x.1).mp ((hSn_spec n x.1).mp x.2).1⟩,
       fun a b h => Subtype.ext (congrArg (fun z : ZetaZeros => (z : ℂ)) h)⟩
    let Fn : Finset ZetaZeros := (Sn n).attach.map emb
    have hF_sub : F ⊆ Fn := fun ρ hρ => by
      simp only [Fn, emb, Finset.mem_map, Finset.mem_attach, true_and]
      have hρS : (ρ : ℂ) ∈ Sn n := (hSn_spec n (ρ : ℂ)).mpr
        ⟨(Xi_eq_zero_iff (ρ : ℂ)).mpr ρ.2, lt_of_lt_of_le (hR ρ hρ) (hN n hn)⟩
      exact ⟨⟨ρ, hρS⟩, rfl⟩
    have hsum_eq : ∑ ρ ∈ Sn n, (analyticOrderNatAt Xi ρ : ℂ) * M k ρ =
        ∑ ρ ∈ Fn, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ) := by
      rw [Finset.sum_map, ← Finset.sum_attach (Sn n)]
      refine Finset.sum_congr rfl fun ⟨ρ, hρ⟩ _ => ?_
      have hst := (Xi_eq_zero_iff ρ).mp ((hSn_spec n ρ).mp hρ).1
      rw [analyticOrderNatAt_Xi_eq hst.1 hst.2.1]; rfl
    rw [hsum_eq]
    exact hF Fn hF_sub
  -- 2. Horizontal edges tend to 0
  have hhoriz_tend : Tendsto (fun n : ℕ =>
      (∫ x in (-1 : ℝ)..2, M k ((x : ℂ) + ((-T n : ℝ) : ℂ) * I) * logDeriv completedRiemannZeta ((x : ℂ) + ((-T n : ℝ) : ℂ) * I)) -
      (∫ x in (-1 : ℝ)..2, M k ((x : ℂ) + ((T n : ℝ) : ℂ) * I) * logDeriv completedRiemannZeta ((x : ℂ) + ((T n : ℝ) : ℂ) * I)))
      atTop (𝓝 0) := by
    have hedge_bound : ∀ n : ℕ, ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        ‖∫ x in (-1 : ℝ)..2, M k ((x : ℂ) + ((sgn * T n : ℝ) : ℂ) * I) *
            logDeriv completedRiemannZeta ((x : ℂ) + ((sgn * T n : ℝ) : ℂ) * I)‖ ≤
          12 * C_M * (C_H + 2) / ((n : ℝ) + 2) ^ 2 := fun n sgn hsgn => by
      have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hTn_ge : ((n : ℝ) + 2) < T n := by have := hT_lo n; push_cast at this; linarith
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * C_M * (C_H + 2) / ((n : ℝ) + 2) ^ 2) fun x hx => ?_).trans ?_
      · rw [uIoc_of_le (by norm_num)] at hx
        let z : ℂ := (x : ℂ) + ((sgn * T n : ℝ) : ℂ) * I
        have hz_im : z.im = sgn * T n := by simp [z]
        have hz_re : z.re = x := by simp [z]
        have hz_im_abs : |z.im| = T n := by rw [hz_im, abs_mul, habs_sgn, one_mul, abs_of_pos (by linarith)]
        have hM_bd : ‖M k z‖ ≤ C_M / ((n : ℝ) + 2) ^ 4 := by
          have h1 := hdec z (by rw [hz_re]; exact hx.1.le) (by rw [hz_re]; exact hx.2)
          rw [hz_im_abs] at h1
          exact h1.trans (div_le_div_of_nonneg_left hC_M.le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4))
        have hz0 : z ≠ 0 := fun h => by
          have := congrArg im h; rw [hz_im] at this; rcases hsgn with rfl | rfl <;> (simp at this; linarith)
        have hz1 : z ≠ 1 := fun h => by
          have := congrArg im h; rw [hz_im] at this; rcases hsgn with rfl | rfl <;> (simp at this; linarith)
        have hzXi : Xi z ≠ 0 := fun h => by
          rcases hsgn with rfl | rfl
          · exact (hT_no n z h).1 (by simp [z])
          · exact (hT_no n z h).2 (by simp [z])
        have hld_Λ := logDeriv_completedZeta_eq_Xi hz0 hz1 hzXi
        have hld_Xi_bd : ‖logDeriv Xi z‖ ≤ C_H * ((n : ℝ) + 4) ^ 2 := by
          have hb := hT_bd n x ⟨hx.1.le, hx.2⟩
          rcases hsgn with rfl | rfl
          · simpa [z, Nat.cast_add, Nat.cast_ofNat, show (n : ℝ) + 2 + 2 = (n : ℝ) + 4 by ring] using hb.1
          · have hzeq : z = (x : ℂ) - (T n : ℂ) * I := by simp [z]; ring
            rw [hzeq]
            simpa [Nat.cast_add, Nat.cast_ofNat, show (n : ℝ) + 2 + 2 = (n : ℝ) + 4 by ring] using hb.2
        have hz_ge : (1 : ℝ) ≤ ‖z‖ := by
          have := Complex.abs_im_le_norm z; rw [hz_im_abs] at this; linarith
        have hz1_ge : (1 : ℝ) ≤ ‖z - 1‖ := by
          have := Complex.abs_im_le_norm (z - 1)
          simp [hz_im] at this
          rw [habs_sgn, one_mul, abs_of_pos (by linarith)] at this; linarith
        have hΛ_bd : ‖logDeriv completedRiemannZeta z‖ ≤ 4 * (C_H + 2) * ((n : ℝ) + 2) ^ 2 := by
          rw [hld_Λ]
          have h1 : ‖1 / z‖ ≤ 1 := by rw [norm_div, norm_one]; exact div_le_one_of_le₀ hz_ge (norm_nonneg _)
          have h2 : ‖1 / (z - 1)‖ ≤ 1 := by rw [norm_div, norm_one]; exact div_le_one_of_le₀ hz1_ge (norm_nonneg _)
          have htri : ‖logDeriv Xi z - 1 / z - 1 / (z - 1)‖ ≤ ‖logDeriv Xi z‖ + ‖1 / z‖ + ‖1 / (z - 1)‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          have h4sq : ((n : ℝ) + 4) ^ 2 ≤ 4 * ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have h1sq : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        rw [norm_mul]
        calc ‖M k z‖ * ‖logDeriv completedRiemannZeta z‖
            ≤ (C_M / ((n : ℝ) + 2) ^ 4) * (4 * (C_H + 2) * ((n : ℝ) + 2) ^ 2) :=
              mul_le_mul hM_bd hΛ_bd (norm_nonneg _) (by positivity)
          _ = 4 * C_M * (C_H + 2) / ((n : ℝ) + 2) ^ 2 := by
              have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
              field_simp [hne]
      · rw [show |(2 : ℝ) - (-1 : ℝ)| = 3 by norm_num]; ring_nf; exact le_rfl
    have hinv_tend : Tendsto (fun n : ℕ => 24 * C_M * (C_H + 2) / ((n : ℝ) + 2) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.div_atTop h1
    refine squeeze_zero_norm (fun n => ?_) hinv_tend
    have hb1 := hedge_bound n (-1) (Or.inr rfl)
    have hb2 := hedge_bound n 1 (Or.inl rfl)
    simp only [neg_one_mul, one_mul] at hb1 hb2
    calc ‖(∫ x in (-1 : ℝ)..2, M k ((x : ℂ) + ((-T n : ℝ) : ℂ) * I) * logDeriv completedRiemannZeta ((x : ℂ) + ((-T n : ℝ) : ℂ) * I)) -
            (∫ x in (-1 : ℝ)..2, M k ((x : ℂ) + ((T n : ℝ) : ℂ) * I) * logDeriv completedRiemannZeta ((x : ℂ) + ((T n : ℝ) : ℂ) * I))‖
        ≤ ‖∫ x in (-1 : ℝ)..2, M k ((x : ℂ) + ((-T n : ℝ) : ℂ) * I) * logDeriv completedRiemannZeta ((x : ℂ) + ((-T n : ℝ) : ℂ) * I)‖ +
          ‖∫ x in (-1 : ℝ)..2, M k ((x : ℂ) + ((T n : ℝ) : ℂ) * I) * logDeriv completedRiemannZeta ((x : ℂ) + ((T n : ℝ) : ℂ) * I)‖ :=
          norm_sub_le _ _
      _ ≤ 12 * C_M * (C_H + 2) / ((n : ℝ) + 2) ^ 2 + 12 * C_M * (C_H + 2) / ((n : ℝ) + 2) ^ 2 := by
          linarith
      _ = 24 * C_M * (C_H + 2) / ((n : ℝ) + 2) ^ 2 := by ring
  -- 3. Vertical edges combine via functional equation and converge to the full line integral
  have hΛd : Continuous (fun y : ℝ => logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I)) := by
    have hopen : IsOpen ({(0 : ℂ), 1}ᶜ : Set ℂ) := (isClosed_singleton.union isClosed_singleton).isOpen_compl
    have hΛ_an : AnalyticOnNhd ℂ completedRiemannZeta ({(0 : ℂ), 1}ᶜ : Set ℂ) :=
      DifferentiableOn.analyticOnNhd (fun z hz => by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
        exact (differentiableAt_completedZeta hz.1 hz.2).differentiableWithinAt) hopen
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hmem : (2 : ℂ) + (y : ℂ) * I ∈ ({(0 : ℂ), 1}ᶜ : Set ℂ) := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h => by have := congrArg re h; simp at this, fun h => by have := congrArg re h; simp at this⟩
    have hne : completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I) ≠ 0 := fun h0 => by
      have := Xi_eq_completedZeta (s := (2 : ℂ) + (y : ℂ) * I)
        (fun h => by have := congrArg re h; simp at this) (fun h => by have := congrArg re h; simp at this)
      rw [h0, mul_zero] at this
      exact Xi_ne_zero_of_one_le_re (by simp) this
    have hc_ld : ContinuousAt (logDeriv completedRiemannZeta) ((2 : ℂ) + (y : ℂ) * I) :=
      ((hΛ_an.deriv _ hmem).continuousAt).div (hΛ_an _ hmem).continuousAt hne
    exact hc_ld.comp (f := fun t : ℝ => (2 : ℂ) + (t : ℂ) * I) (by fun_prop)
  have hvert_eq : ∀ n : ℕ,
      (∫ y in (-T n)..(T n), M k ((2 : ℂ) + (y : ℂ) * I) * logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I)) -
      (∫ y in (-T n)..(T n), M k ((-1 : ℂ) + (y : ℂ) * I) * logDeriv completedRiemannZeta ((-1 : ℂ) + (y : ℂ) * I)) =
      ∫ y in (-T n)..(T n), (M k ((2 : ℂ) + (y : ℂ) * I) + M k ((-1 : ℂ) - (y : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I) := fun n => by
    have hleft_refl : (∫ y in (-T n)..(T n), M k ((-1 : ℂ) + (y : ℂ) * I) *
        logDeriv completedRiemannZeta ((-1 : ℂ) + (y : ℂ) * I)) =
        -(∫ y in (-T n)..(T n), M k ((-1 : ℂ) - (y : ℂ) * I) *
          logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I)) := by
      rw [← intervalIntegral.integral_neg]
      have hsub := intervalIntegral.integral_comp_neg (a := -T n) (b := T n)
        (fun y => -(M k ((-1 : ℂ) - (y : ℂ) * I) * logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I)))
      rw [neg_neg] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have h1 : (1 : ℂ) - ((2 : ℂ) - (y : ℂ) * I) = (-1 : ℂ) + (y : ℂ) * I := by ring
      have hs0 : (2 : ℂ) - (y : ℂ) * I ≠ 0 := fun h => by have := congrArg re h; simp at this
      have hs1 : (2 : ℂ) - (y : ℂ) * I ≠ 1 := fun h => by have := congrArg re h; simp at this
      have hld := logDeriv_completedZeta_one_sub hs0 hs1
      rw [h1] at hld
      simp only [ofReal_neg, neg_mul, sub_neg_eq_add]
      rw [hld]; ring
    rw [hleft_refl, sub_neg_eq_add]
    have hcont_r : Continuous (fun y : ℝ => M k ((2 : ℂ) + (y : ℂ) * I) * logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I)) :=
      ((differentiable_M hk.continuous hsupp).continuous.comp (by fun_prop)).mul hΛd
    have hcont_l : Continuous (fun y : ℝ => M k ((-1 : ℂ) - (y : ℂ) * I) * logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I)) :=
      ((differentiable_M hk.continuous hsupp).continuous.comp (by fun_prop)).mul hΛd
    rw [← intervalIntegral.integral_add (hcont_r.intervalIntegrable _ _) (hcont_l.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun y _ => by ring
  have hvert_tend : Tendsto (fun n : ℕ =>
      I * ∫ y in (-T n)..(T n), (M k ((2 : ℂ) + (y : ℂ) * I) + M k ((-1 : ℂ) - (y : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (I * ∫ t : ℝ, (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I))) := by
    have hneg_bot : Tendsto (fun n : ℕ => -T n) atTop atBot := tendsto_neg_atTop_atBot.comp hT_top
    exact (intervalIntegral_tendsto_integral hΛ_int hneg_bot hT_top).const_mul I
  have hlhs_tend : Tendsto (fun n : ℕ =>
      rectInt (fun s => M k s * logDeriv completedRiemannZeta s) (-1) 2 (-T n) (T n))
      atTop (𝓝 (I * ∫ t : ℝ, (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I))) := by
    have hsum := hhoriz_tend.add hvert_tend
    rw [zero_add] at hsum
    refine hsum.congr fun n => ?_
    unfold rectInt
    simp only [ofReal_neg, ofReal_one, ofReal_ofNat]
    rw [hvert_eq n]
  have hrhs_tend : Tendsto (fun n : ℕ =>
      rectInt (fun s => M k s * logDeriv completedRiemannZeta s) (-1) 2 (-T n) (T n))
      atTop (𝓝 (2 * π * I * ((∑' ρ : ZetaZeros, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ)) - M k 0 - M k 1))) := by
    have h1 := ((hzero_tend.sub (tendsto_const_nhds (x := M k 0))).sub
      (tendsto_const_nhds (x := M k 1))).const_mul (2 * π * I)
    exact h1.congr fun n => (hSn_eq n).symm
  have heq := tendsto_nhds_unique hrhs_tend hlhs_tend
  have h2piI : (2 * π * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr pi_ne_zero)) I_ne_zero
  have hdiv := congrArg (· / (2 * π * I)) heq
  rw [mul_div_cancel_left₀ _ h2piI] at hdiv
  have hsimp : (I * ∫ t : ℝ, (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
      logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I)) / (2 * π * I) =
      (1 / (2 * π : ℂ)) * ∫ t : ℝ, (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I) := by
    have h2pi : (2 * π : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr pi_ne_zero)
    field_simp [h2pi, I_ne_zero]
  rw [hsimp] at hdiv
  linear_combination hdiv

/- Section 5: Non-Archimedean Term -/

lemma differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gammaℝ s := by
  have heq : Complex.Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) :=
    funext Complex.Gammaℝ_def
  rw [heq]
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ (-w / 2)) s :=
    (differentiableAt_const _).cpow (by fun_prop) (Or.inl (by simp [pi_pos]))
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (w / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) fun m h => by
      have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).comp s (by fun_prop)
  exact h1.mul h2

lemma inv_pow4_le_two_inv_one_add_sq (t : ℝ) : ((1 + |t|) ^ 4)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
  have h1 : (1 : ℝ) ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
  have hsq : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 4 := by
    nlinarith [sq_nonneg (1 + |t|), show (1 + |t|) ^ 4 = ((1 + |t|) ^ 2) ^ 2 by ring]
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_abs t, abs_nonneg t]

lemma logDeriv_completedZeta_eq_add {s : ℂ} (hs : 1 < s.re) :
    logDeriv completedRiemannZeta s = logDeriv Complex.Gammaℝ s + logDeriv riemannZeta s := by
  have hG_ne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : completedRiemannZeta =ᶠ[𝓝 s] fun w => Complex.Gammaℝ w * riemannZeta w := by
    filter_upwards [hopen.mem_nhds hs] with w hw
    have hw0 : w ≠ 0 := fun h => by rw [h, zero_re] at hw; linarith
    have hGw : Complex.Gammaℝ w ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    rw [riemannZeta_def_of_ne_zero hw0, mul_div_cancel₀ _ hGw]
  have hld : logDeriv completedRiemannZeta s = logDeriv (fun w => Complex.Gammaℝ w * riemannZeta w) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hζ_diff : DifferentiableAt ℂ riemannZeta s :=
    differentiableAt_riemannZeta (fun h => by rw [h, one_re] at hs; linarith)
  rw [hld, logDeriv_mul s hG_ne hζ_ne (differentiableAt_Gammaℝ (by linarith)) hζ_diff]

lemma summable_vonMangoldt_div_sq :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) := by
  have h32 : Summable (fun n : ℕ => (2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 2
  refine h32.of_nonneg_of_le (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hlog_le : Real.log n ≤ 2 * Real.sqrt n := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
    have h2 : Real.log (Real.sqrt n) = Real.log n / 2 := Real.log_sqrt hn_pos.le
    linarith
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ 2 * Real.sqrt n :=
    ArithmeticFunction.vonMangoldt_le_log.trans hlog_le
  have hrpow : (n : ℝ) ^ (-(3 / 2 : ℝ)) = Real.sqrt n / (n : ℝ) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
    congr 1; norm_num
  rw [hrpow, mul_div_assoc']
  exact div_le_div_of_nonneg_right hΛ (sq_nonneg _)

lemma logDeriv_riemannZeta_eq_neg_tsum {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannZeta s = - ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s := by
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have heq : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s := by
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · simp [hn, LSeries.term]
  rw [logDeriv_apply]
  rw [neg_div] at hL
  rw [← heq, hL, neg_neg]

lemma norm_logDeriv_riemannZeta_two_le (t : ℝ) :
    ‖logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := by
  rw [logDeriv_riemannZeta_eq_neg_tsum (by simp), norm_neg]
  have hbd : ∀ n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)‖ =
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp
  refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr hbd)
  exact summable_vonMangoldt_div_sq.congr fun n => (hbd n).symm

lemma integrable_M_logDeriv_zeta {k : ℝ → ℂ} (hk : ContDiff ℝ 4 k) (hsupp : HasCompactSupport k) :
    Integrable (fun t : ℝ =>
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨C_M, hC_M, hdec⟩ := M_strip_decay hk hsupp (-1) 2
  set C_ζ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2
  have hC_ζ : 0 ≤ C_ζ := tsum_nonneg fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  have hcont : Continuous (fun t : ℝ =>
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) := by
    have hM1 : Continuous (fun t : ℝ => M k ((2 : ℂ) + (t : ℂ) * I)) :=
      (differentiable_M hk.continuous hsupp).continuous.comp (by fun_prop)
    have hM2 : Continuous (fun t : ℝ => M k ((-1 : ℂ) - (t : ℂ) * I)) :=
      (differentiable_M hk.continuous hsupp).continuous.comp (by fun_prop)
    have hζd : Continuous (fun t : ℝ => logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) := by
      have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hζ_an : AnalyticOnNhd ℂ riemannZeta {z : ℂ | 1 < z.re} :=
        DifferentiableOn.analyticOnNhd (fun z hz =>
          (differentiableAt_riemannZeta (fun h => by subst h; simp at hz)).differentiableWithinAt) hopen
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hmem : (2 : ℂ) + (t : ℂ) * I ∈ {z : ℂ | 1 < z.re} := by simp
      have hne : riemannZeta ((2 : ℂ) + (t : ℂ) * I) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp)
      exact (((hζ_an.deriv _ hmem).continuousAt).div (hζ_an _ hmem).continuousAt hne).comp
        (f := fun y : ℝ => (2 : ℂ) + (y : ℂ) * I) (by fun_prop)
    exact (hM1.add hM2).mul hζd
  have hdom : Integrable (fun t : ℝ => (4 * C_M * C_ζ) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  have h1 : ‖M k ((2 : ℂ) + (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := by
    simpa using hdec ((2 : ℂ) + (t : ℂ) * I) (by simp; norm_num) (by simp)
  have h2 : ‖M k ((-1 : ℂ) - (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := by
    simpa [abs_neg] using hdec ((-1 : ℂ) - (t : ℂ) * I) (by simp) (by simp; norm_num)
  have h3 : ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖ ≤ 2 * C_M / (1 + |t|) ^ 4 := by
    calc ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖
        ≤ ‖M k ((2 : ℂ) + (t : ℂ) * I)‖ + ‖M k ((-1 : ℂ) - (t : ℂ) * I)‖ := norm_add_le _ _
      _ ≤ C_M / (1 + |t|) ^ 4 + C_M / (1 + |t|) ^ 4 := add_le_add h1 h2
      _ = 2 * C_M / (1 + |t|) ^ 4 := by ring
  have h4 := norm_logDeriv_riemannZeta_two_le t
  calc ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖ *
        ‖logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖
      ≤ (2 * C_M / (1 + |t|) ^ 4) * C_ζ := mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
    _ = 2 * C_M * C_ζ * ((1 + |t|) ^ 4)⁻¹ := by ring
    _ ≤ 2 * C_M * C_ζ * (2 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (inv_pow4_le_two_inv_one_add_sq t) (by positivity)
    _ = 4 * C_M * C_ζ * (1 + t ^ 2)⁻¹ := by ring

lemma nonArchimedean_integral {k : ℝ → ℂ} (hk : ContDiff ℝ 4 k) (hsupp : HasCompactSupport k) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ,
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I) =
      - ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (k (Real.log n) + k (-Real.log n)) := by
  have hk2 : ContDiff ℝ 2 k := hk.of_le (by norm_num)
  let k_refl : ℝ → ℂ := fun u => k (-u)
  have hk2_refl : ContDiff ℝ 2 k_refl := hk2.comp contDiff_neg
  have hsupp_refl : HasCompactSupport k_refl := hsupp.comp_homeomorph (Homeomorph.neg ℝ)
  obtain ⟨C_M, hC_M, hdec⟩ := M_strip_decay hk hsupp (-1) 2
  have hM_int : Integrable (fun t : ℝ => ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖) := by
    have hcont : Continuous (fun t : ℝ => ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖) :=
      (((differentiable_M hk.continuous hsupp).continuous.comp (by fun_prop)).add
        ((differentiable_M hk.continuous hsupp).continuous.comp (by fun_prop))).norm
    refine (integrable_inv_one_add_sq.const_mul (4 * C_M)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have h1 : ‖M k ((2 : ℂ) + (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := by
      simpa using hdec ((2 : ℂ) + (t : ℂ) * I) (by simp; norm_num) (by simp)
    have h2 : ‖M k ((-1 : ℂ) - (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := by
      simpa [abs_neg] using hdec ((-1 : ℂ) - (t : ℂ) * I) (by simp) (by simp; norm_num)
    calc ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖
        ≤ 2 * C_M * ((1 + |t|) ^ 4)⁻¹ := by
          have := (norm_add_le _ _).trans (add_le_add h1 h2)
          linarith [show C_M / (1 + |t|) ^ 4 + C_M / (1 + |t|) ^ 4 = 2 * C_M * ((1 + |t|) ^ 4)⁻¹ by ring]
      _ ≤ 2 * C_M * (2 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (inv_pow4_le_two_inv_one_add_sq t) (by positivity)
      _ = 4 * C_M * (1 + t ^ 2)⁻¹ := by ring
  let F : ℕ → ℝ → ℂ := fun n t =>
    (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
      ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I))
  have hF_norm : ∀ n t, ‖F n t‖ =
      (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) *
        ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖ := fun n t => by
    dsimp only [F]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp [mul_comm]
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n => by
    have hcont : Continuous (F n) := by
      dsimp only [F]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [continuous_const]
      have hM1 : Continuous (fun t : ℝ => M k ((2 : ℂ) + (t : ℂ) * I)) :=
        (differentiable_M hk.continuous hsupp).continuous.comp (by fun_prop)
      have hM2 : Continuous (fun t : ℝ => M k ((-1 : ℂ) - (t : ℂ) * I)) :=
        (differentiable_M hk.continuous hsupp).continuous.comp (by fun_prop)
      have hcp : Continuous (fun t : ℝ => (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) :=
        (continuous_const.cpow (by fun_prop) fun _ => Or.inl (by exact_mod_cast Nat.pos_of_ne_zero hn))
      refine (hM1.add hM2).mul (continuous_const.div hcp fun t => ?_)
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]; exact Complex.exp_ne_zero _
    refine (hM_int.const_mul (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t => (hF_norm n t).le)
  have hF_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    have heq : (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) = fun n =>
        (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) *
          ∫ t : ℝ, ‖M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)‖ := by
      ext n; simp_rw [hF_norm]; exact integral_const_mul _ _
    rw [heq]
    exact summable_vonMangoldt_div_sq.mul_right _
  have hsplit : (fun t : ℝ =>
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) =
      fun t => -(∑' n : ℕ, F n t) := by
    ext t
    rw [logDeriv_riemannZeta_eq_neg_tsum (by simp), mul_neg, ← tsum_mul_left]
  rw [hsplit, integral_neg, mul_neg, ← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [F]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  set L : ℝ := Real.log n
  have hL_eq : Complex.log (n : ℂ) = (L : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
  have hcpow : ∀ t : ℝ, ((n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I))⁻¹ =
      ((Real.sqrt n : ℝ) : ℂ)⁻¹ * cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ))) := fun t => by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.exp_neg, hL_eq,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; simp only [ofReal_mul, ofReal_div, ofReal_one, ofReal_ofNat]; ring
  have hM_refl_eq : ∀ t : ℝ, M k ((-1 : ℂ) - (t : ℂ) * I) = M k_refl ((2 : ℂ) + (t : ℂ) * I) := fun t => by
    have := M_refl k ((2 : ℂ) + (t : ℂ) * I)
    simpa [k_refl, show (1 : ℂ) - ((2 : ℂ) + (t : ℂ) * I) = (-1 : ℂ) - (t : ℂ) * I by ring] using this
  have hnorm_e : ∀ t : ℝ, ‖cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ)))‖ =
      Real.exp (-(3 / 2 : ℝ) * L) := fun t => by
    rw [Complex.norm_exp]; congr 1
    simp only [neg_re, mul_re, sub_re, add_re, ofReal_re, ofReal_im, I_re, I_im, one_div, inv_re,
      re_ofNat, im_ofNat, normSq_ofNat, mul_zero, mul_one, sub_zero, add_zero, sub_im, add_im,
      mul_im, inv_im, neg_zero, zero_div]
    ring
  have hI1 : Integrable (fun t : ℝ => M k ((2 : ℂ) + (t : ℂ) * I) *
      cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ)))) := by
    have hcont : Continuous (fun t : ℝ => M k ((2 : ℂ) + (t : ℂ) * I) *
        cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ)))) :=
      ((differentiable_M hk.continuous hsupp).continuous.comp (by fun_prop)).mul (by fun_prop)
    refine (integrable_inv_one_add_sq.const_mul (2 * C_M * Real.exp (-(3 / 2 : ℝ) * L))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_mul, hnorm_e]
    have h1 : ‖M k ((2 : ℂ) + (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := by
      simpa using hdec ((2 : ℂ) + (t : ℂ) * I) (by simp; norm_num) (by simp)
    calc ‖M k ((2 : ℂ) + (t : ℂ) * I)‖ * Real.exp (-(3 / 2 : ℝ) * L)
        ≤ C_M * ((1 + |t|) ^ 4)⁻¹ * Real.exp (-(3 / 2 : ℝ) * L) := by
          gcongr; simpa [div_eq_mul_inv] using h1
      _ ≤ C_M * (2 * (1 + t ^ 2)⁻¹) * Real.exp (-(3 / 2 : ℝ) * L) := by
          gcongr; exact inv_pow4_le_two_inv_one_add_sq t
      _ = 2 * C_M * Real.exp (-(3 / 2 : ℝ) * L) * (1 + t ^ 2)⁻¹ := by ring
  have hI2 : Integrable (fun t : ℝ => M k_refl ((2 : ℂ) + (t : ℂ) * I) *
      cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ)))) := by
    have hcont : Continuous (fun t : ℝ => M k_refl ((2 : ℂ) + (t : ℂ) * I) *
        cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ)))) :=
      ((differentiable_M hk2_refl.continuous hsupp_refl).continuous.comp (by fun_prop)).mul (by fun_prop)
    refine (integrable_inv_one_add_sq.const_mul (2 * C_M * Real.exp (-(3 / 2 : ℝ) * L))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_mul, hnorm_e, ← hM_refl_eq]
    have h2 : ‖M k ((-1 : ℂ) - (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := by
      simpa [abs_neg] using hdec ((-1 : ℂ) - (t : ℂ) * I) (by simp) (by simp; norm_num)
    calc ‖M k ((-1 : ℂ) - (t : ℂ) * I)‖ * Real.exp (-(3 / 2 : ℝ) * L)
        ≤ C_M * ((1 + |t|) ^ 4)⁻¹ * Real.exp (-(3 / 2 : ℝ) * L) := by
          gcongr; simpa [div_eq_mul_inv] using h2
      _ ≤ C_M * (2 * (1 + t ^ 2)⁻¹) * Real.exp (-(3 / 2 : ℝ) * L) := by
          gcongr; exact inv_pow4_le_two_inv_one_add_sq t
      _ = 2 * C_M * Real.exp (-(3 / 2 : ℝ) * L) * (1 + t ^ 2)⁻¹ := by ring
  have hFn_eq : (fun t : ℝ => F n t) = fun t : ℝ =>
      ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (M k ((2 : ℂ) + (t : ℂ) * I) * cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ))) +
         M k_refl ((2 : ℂ) + (t : ℂ) * I) * cexp (-((((2 : ℂ) + (t : ℂ) * I) - 1 / 2) * (L : ℂ)))) := by
    ext t
    dsimp only [F]
    rw [div_eq_mul_inv, hcpow t, hM_refl_eq t]
    push_cast; ring
  rw [hFn_eq, integral_const_mul, integral_add hI1 hI2]
  have hf1 := fourier_inv_M hk2 hsupp 2 L
  have hf2 := fourier_inv_M hk2_refl hsupp_refl 2 L
  simp only [ofReal_ofNat] at hf1 hf2
  dsimp only [k_refl] at hf2
  linear_combination ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (hf1 + hf2)

lemma vonMangoldt_sum_eq_weilNonArchimedean {G : ℝ → ℝ} (hG : HasCompactSupport G) :
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * (G (Real.log n) + G (-Real.log n)) =
      ∑' p : Nat.Primes, RiemannHypothesis.weilNonArchimedean p G := by
  let a : ℕ → ℝ := fun n =>
    ArithmeticFunction.vonMangoldt n / Real.sqrt n * (G (Real.log n) + G (-Real.log n))
  obtain ⟨R, hR⟩ := hG.isCompact.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp R)
  have hvan : ∀ n, N ≤ n → a n = 0 := fun n hn => by
    have hn' : Real.exp R < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have hpos : (0 : ℝ) < n := (Real.exp_pos R).trans hn'
    have hlog : R < Real.log n := (Real.lt_log_iff_exp_lt hpos).mpr hn'
    have hz : ∀ y : ℝ, R < |y| → G y = 0 := fun y hy => by
      by_contra h
      have := hR (subset_tsupport G h)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      linarith
    simp only [a, hz _ (lt_of_lt_of_le hlog (le_abs_self _)),
      hz _ (by rw [abs_neg]; exact lt_of_lt_of_le hlog (le_abs_self _)), add_zero, mul_zero]
  let i : Nat.Primes × ℕ → ℕ := fun q => (q.1 : ℕ) ^ (q.2 + 1)
  have hinj : Function.Injective i := by
    rintro ⟨p, m⟩ ⟨q, n⟩ h
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj p.2 q.2 h
    exact Prod.ext (Subtype.ext h1) h2
  have hsupp : Function.support a ⊆ Set.range i := fun n hn => by
    have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := fun h0 => hn (by simp [a, h0])
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
    exact ⟨(⟨p, hp⟩, m), by simp [i]⟩
  change ∑' n, a n = _
  rw [← hinj.tsum_eq hsupp]
  have hfin : ∀ q ∉ (Finset.range N).preimage i hinj.injOn, a (i q) = 0 := fun q hq => by
    rw [Finset.mem_preimage, Finset.mem_range, not_lt] at hq
    exact hvan _ hq
  have hsum : Summable fun q => a (i q) := summable_of_ne_finset_zero hfin
  rw [hsum.tsum_prod' fun p => hsum.comp_injective (Prod.mk_right_injective p)]
  refine tsum_congr fun p => ?_
  rw [RiemannHypothesis.weilNonArchimedean, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hp := p.2
  simp only [a, i]
  rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero m),
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hlog : Real.log ((((p : ℕ) ^ (m + 1) : ℕ) : ℝ)) = ((m : ℝ) + 1) * Real.log p := by
    push_cast; rw [Real.log_pow]; push_cast; ring
  have hsqrt : Real.sqrt ((((p : ℕ) ^ (m + 1) : ℕ) : ℝ)) = Real.exp (((m : ℝ) + 1) * Real.log p / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by exact_mod_cast pow_pos hp.pos _), hlog]
    ring_nf
  rw [hlog, hsqrt, div_eq_mul_inv, ← Real.exp_neg]
  ring_nf

/- Section 6: Archimedean Term and Complex Explicit Formula -/

lemma digamma_weierstrass {w : ℂ} (hw : 0 < w.re) :
    Complex.digamma w = -(Real.eulerMascheroniConstant : ℂ) +
      ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let W : ℂ → ℂ := fun z => -(Real.eulerMascheroniConstant : ℂ) +
    ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hGamma_ne : ∀ z ∈ U, Complex.Gamma z ≠ 0 := fun z hz =>
    Complex.Gamma_ne_zero fun m h => by
      have hz' : 0 < z.re := hz
      have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGamma_an : AnalyticOnNhd ℂ Complex.Gamma U :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (Complex.differentiableAt_Gamma z fun m h => by
        have hz' : 0 < z.re := hz
        have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt) hU_open
  have hdig_an : AnalyticOnNhd ℂ Complex.digamma U := by
    have heq : Complex.digamma = fun z => deriv Complex.Gamma z / Complex.Gamma z := rfl
    rw [heq]
    exact hGamma_an.deriv.div hGamma_an hGamma_ne
  have hW_an : AnalyticOnNhd ℂ W U := by
    refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ => ?_) hU_open
    have hz₀' : 0 < z₀.re := hz₀
    have hr : 0 < z₀.re / 2 := by linarith
    let B : Set ℂ := Metric.ball z₀ (z₀.re / 2)
    have hB_open : IsOpen B := Metric.isOpen_ball
    have hB_sub : B ⊆ U := fun z hz => by
      have hre : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [sub_re] using Complex.abs_re_le_norm (z - z₀)
      have hlt : ‖z - z₀‖ < z₀.re / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hz
      have := (abs_lt.mp (hre.trans_lt hlt)).1
      show 0 < z.re; linarith
    have hsum_inv : Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (z₀.re / 2 + n)⁻¹) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
        have := (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective Nat.succ_injective
        exact this.congr fun n => by simp [Nat.cast_add, Nat.cast_one]
      refine (h2.mul_left (max 1 (2 / z₀.re))).of_nonneg_of_le (fun n => by positivity) fun n => ?_
      have h1 : ((n : ℝ) + 1) ^ (-2 : ℝ) = ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹ := by
        rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq, mul_inv]
      rw [h1, ← mul_assoc, mul_comm (max 1 (2 / z₀.re)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have hlow : (n : ℝ) + 1 ≤ max 1 (2 / z₀.re) * (z₀.re / 2 + n) := by
        have h1' : (1 : ℝ) ≤ max 1 (2 / z₀.re) := le_max_left _ _
        have h2' : 2 / z₀.re ≤ max 1 (2 / z₀.re) := le_max_right _ _
        have hm1 : 1 ≤ max 1 (2 / z₀.re) * (z₀.re / 2) := by
          have := mul_le_mul_of_nonneg_right h2' (by positivity : (0 : ℝ) ≤ z₀.re / 2)
          rwa [show 2 / z₀.re * (z₀.re / 2) = 1 by field_simp [hz₀'.ne']] at this
        have hm2 : (n : ℝ) ≤ max 1 (2 / z₀.re) * (n : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      rw [mul_assoc]
      have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hpos1.le)
      rw [inv_mul_cancel₀ hpos1.ne'] at this
      rw [mul_left_comm]; exact this
    have hdiff_tsum : DifferentiableOn ℂ (fun z => ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n))) B := by
      refine differentiableOn_tsum_of_summable_norm
        (hu := hsum_inv.mul_left (‖z₀‖ + z₀.re / 2 + 1)) (fun n => ?_) hB_open (fun n z hz => ?_)
      · refine (differentiableOn_const _).sub ((differentiableOn_const _).div (by fun_prop) fun z hz h0 => ?_)
        have hz' : 0 < z.re := hB_sub hz
        have := congrArg re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
      · have hz_re : z₀.re / 2 < z.re := by
          have hre : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
            simpa [sub_re] using Complex.abs_re_le_norm (z - z₀)
          have hlt : ‖z - z₀‖ < z₀.re / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hz
          linarith [(abs_lt.mp (hre.trans_lt hlt)).1]
        have hzn_ne : z + (n : ℂ) ≠ 0 := fun h0 => by
          have := congrArg re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
        have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have hsub_eq : 1 / ((n : ℂ) + 1) - 1 / (z + n) = (z - 1) / (((n : ℂ) + 1) * (z + n)) := by
          field_simp [hn1_ne, hzn_ne]; ring
        rw [hsub_eq, norm_div, norm_mul]
        have hnum : ‖z - 1‖ ≤ ‖z₀‖ + z₀.re / 2 + 1 := by
          have hz_le : ‖z‖ ≤ ‖z₀‖ + z₀.re / 2 := by
            have hlt : ‖z - z₀‖ < z₀.re / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hz
            have := norm_sub_norm_le z z₀; linarith
          have := norm_sub_le z 1; simp at this; linarith
        have hden1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
          rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hden2 : z₀.re / 2 + n ≤ ‖z + (n : ℂ)‖ := by
          have := Complex.re_le_norm (z + (n : ℂ))
          simp at this; linarith
        rw [hden1, div_eq_mul_inv, mul_inv]
        have hinv2 : ‖z + (n : ℂ)‖⁻¹ ≤ (z₀.re / 2 + n)⁻¹ :=
          inv_anti₀ (by positivity) hden2
        have hprod : ((n : ℝ) + 1)⁻¹ * ‖z + (n : ℂ)‖⁻¹ ≤ ((n : ℝ) + 1)⁻¹ * (z₀.re / 2 + n)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv2 (by positivity)
        calc ‖z - 1‖ * (((n : ℝ) + 1)⁻¹ * ‖z + (n : ℂ)‖⁻¹)
            ≤ (‖z₀‖ + z₀.re / 2 + 1) * (((n : ℝ) + 1)⁻¹ * (z₀.re / 2 + n)⁻¹) :=
              mul_le_mul hnum hprod (by positivity) (by positivity)
          _ = (‖z₀‖ + z₀.re / 2 + 1) * (((n : ℝ) + 1)⁻¹ * (z₀.re / 2 + n)⁻¹) := rfl
    exact ((differentiableAt_const _).add
      (hdiff_tsum.differentiableAt (hB_open.mem_nhds (Metric.mem_ball_self hr)))).differentiableWithinAt
  -- Step A: agree on real x ∈ (0, 1]
  have hreal : ∀ x : ℝ, 0 < x → x ≤ 1 → Complex.digamma (x : ℂ) = W (x : ℂ) := by
    intro x hx0 hx1
    let f : ℝ → ℝ := Real.log ∘ Real.Gamma
    have hf_diff : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ f y := fun y hy =>
      (Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]).log
        (Real.Gamma_pos_of_pos hy).ne'
    have hf_mono : MonotoneOn (deriv f) (Ioi 0) :=
      Real.convexOn_log_Gamma.monotoneOn_deriv fun y hy => hf_diff y hy
    have hf_rec : ∀ y : ℝ, 0 < y → deriv f (y + 1) = deriv f y + 1 / y := fun y hy => by
      have hev : (fun t => f (t + 1)) =ᶠ[𝓝 y] fun t => f t + Real.log t := by
        filter_upwards [eventually_gt_nhds hy] with t ht
        simp only [f, Function.comp_apply, Real.Gamma_add_one ht.ne',
          Real.log_mul ht.ne' (Real.Gamma_pos_of_pos ht).ne', add_comm]
      rw [← deriv_comp_add_const, hev.deriv_eq, deriv_fun_add (hf_diff y hy) (Real.differentiableAt_log hy.ne'),
        Real.deriv_log, one_div]
    have hf_tele : ∀ (y : ℝ) (_ : 0 < y) (N : ℕ),
        deriv f (y + N) = deriv f y + ∑ n ∈ Finset.range N, 1 / (y + n) := by
      intro y hy N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Nat.cast_succ, show y + ((N : ℝ) + 1) = (y + N) + 1 by ring,
          hf_rec (y + N) (by positivity), ih, Finset.sum_range_succ]; ring
    have hf1 : deriv f 1 = -Real.eulerMascheroniConstant := by
      have := Real.eulerMascheroniConstant_eq_neg_deriv
      have hG1 : DifferentiableAt ℝ Real.Gamma 1 :=
        Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hd : deriv f 1 = deriv Real.Gamma 1 / Real.Gamma 1 := by
        have hcomp := (Real.hasDerivAt_log (Real.Gamma_pos_of_pos zero_lt_one).ne').comp 1 hG1.hasDerivAt
        simpa [f, div_eq_mul_inv, mul_comm] using hcomp.deriv
      rw [hd, Real.Gamma_one, div_one]; linarith
    have hpart : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, (1 / (x + n) - 1 / ((n : ℝ) + 1)) =
          (-deriv f x - Real.eulerMascheroniConstant) + (deriv f (x + N) - deriv f (1 + N)) := fun N => by
      have h1 := hf_tele x hx0 N
      have h2 := hf_tele 1 zero_lt_one N
      rw [Finset.sum_sub_distrib]
      have hsum1 : ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)) = ∑ n ∈ Finset.range N, (1 / (1 + (n : ℝ))) :=
        Finset.sum_congr rfl fun n _ => by ring_nf
      rw [hsum1]; linarith
    have herr_tend : Tendsto (fun N : ℕ => deriv f (x + N) - deriv f (1 + N)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun N : ℕ => (N : ℝ)⁻¹) ?_
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hle1 : deriv f (x + N) ≤ deriv f (1 + N) :=
        hf_mono (show 0 < x + N by positivity) (show 0 < 1 + (N : ℝ) by positivity) (by linarith)
      have hle2 : deriv f N ≤ deriv f (x + N) :=
        hf_mono hN_pos (show 0 < x + N by positivity) (by linarith)
      have hgap : deriv f (1 + N) - deriv f N = (N : ℝ)⁻¹ := by
        rw [add_comm (1 : ℝ) N, hf_rec N hN_pos, one_div]; ring
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have hnonneg : ∀ n : ℕ, 0 ≤ 1 / (x + n) - 1 / ((n : ℝ) + 1) := fun n => by
      have : 1 / ((n : ℝ) + 1) ≤ 1 / (x + n) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hhas : HasSum (fun n : ℕ => 1 / (x + n) - 1 / ((n : ℝ) + 1))
        (-deriv f x - Real.eulerMascheroniConstant) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
      have hlim := tendsto_const_nhds (x := -deriv f x - Real.eulerMascheroniConstant) |>.add herr_tend
      rw [add_zero] at hlim
      exact hlim.congr fun N => (hpart N).symm
    have htsum_real : deriv f x = -Real.eulerMascheroniConstant +
        ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (x + n)) := by
      have hneg := hhas.neg.tsum_eq
      have hcongr : (fun n : ℕ => -(1 / (x + n) - 1 / ((n : ℝ) + 1))) =
          fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / (x + n) := by ext n; ring
      rw [hcongr] at hneg
      linarith
    have hdig_real : Complex.digamma (x : ℂ) = ((deriv f x : ℝ) : ℂ) := by
      have hcG : DifferentiableAt ℂ Complex.Gamma (x : ℂ) :=
        Complex.differentiableAt_Gamma (x : ℂ) fun m h => by
          have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hrG : DifferentiableAt ℝ Real.Gamma x :=
        Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hder_eq : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
        have h1 := hcG.hasDerivAt.comp_ofReal
        have h2 := hrG.hasDerivAt.ofReal_comp
        have heq : (fun t : ℝ => Complex.Gamma (t : ℂ)) = fun t : ℝ => (Real.Gamma t : ℂ) :=
          funext Complex.Gamma_ofReal
        rw [heq] at h1
        exact h1.unique h2
      have hdf : deriv f x = deriv Real.Gamma x / Real.Gamma x := by
        have hcomp := (Real.hasDerivAt_log (Real.Gamma_pos_of_pos hx0).ne').comp x hrG.hasDerivAt
        simpa [f, div_eq_mul_inv, mul_comm] using hcomp.deriv
      rw [Complex.digamma_def, logDeriv_apply, hder_eq, Complex.Gamma_ofReal, hdf, Complex.ofReal_div]
    rw [hdig_real, htsum_real]
    simp only [W, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_tsum]
    congr 2; ext n; push_cast; ring
  -- Step C: identity theorem on U
  have heqOn : EqOn Complex.digamma W U := by
    refine hdig_an.eqOn_of_preconnected_of_frequently_eq hW_an hU_conn (z₀ := (1 / 2 : ℂ)) (by simp [U]) ?_
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin] at hS
    obtain ⟨V, hV_open, hV_mem, hV_sub⟩ := hS
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (1 / 2 : ℂ) hV_mem
    let δ : ℝ := min (1 / 4) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    let z : ℂ := (((1 / 2 + δ : ℝ) : ℂ))
    refine ⟨z, hV_sub ⟨hball ?_, ?_⟩, hreal (1 / 2 + δ) (by linarith) (by linarith [min_le_left (1 / 4 : ℝ) (ε / 2)])⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : z - (1 / 2 : ℂ) = (δ : ℂ) := by simp [z]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      linarith [min_le_right (1 / 4 : ℝ) (ε / 2)]
    · intro h0; have := congrArg re h0; simp [z] at this; linarith
  exact heqOn hw

lemma digamma_weierstrass_shift {w : ℂ} (hw : 0 < w.re) :
    Complex.digamma w = -(Real.eulerMascheroniConstant : ℂ) - 1 / w +
      ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1)) := by
  have h1 := Complex.digamma_apply_add_one w fun m h => by
    have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 := digamma_weierstrass (w := w + 1) (by simp; linarith)
  have h3 : (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + 1 + n))) =
      ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1)) :=
    tsum_congr fun n => by ring_nf
  rw [h3] at h2
  rw [one_div]
  linear_combination h2 - h1

lemma norm_digamma_strip_le :
    ∃ C > 0, ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → ‖Complex.digamma w‖ ≤ C * (1 + |w.im|) := by
  have hsum : Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1 / 4)⁻¹) := by
    have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
      have := (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective Nat.succ_injective
      exact this.congr fun n => by simp [Nat.cast_add, Nat.cast_one]
    refine (h2.mul_left 4).of_nonneg_of_le (fun n => by positivity) fun n => ?_
    have h1 : ((n : ℝ) + 1) ^ (-2 : ℝ) = ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹ := by
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq, mul_inv]
    rw [h1, ← mul_assoc, mul_comm 4, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have hle : (n : ℝ) + 1 ≤ 4 * ((n : ℝ) + 1 / 4) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
    rw [inv_mul_cancel₀ hpos.ne'] at this
    linarith
  set S : ℝ := ∑' n : ℕ, ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1 / 4)⁻¹
  have hS_nn : 0 ≤ S := tsum_nonneg fun n => by positivity
  refine ⟨|Real.eulerMascheroniConstant| + 3 * S + 1, by positivity, fun w hlo hhi => ?_⟩
  rw [digamma_weierstrass (by linarith)]
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) - 1 / (w + n)‖ ≤
      (3 + |w.im|) * (((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1 / 4)⁻¹) := fun n => by
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hwn : w + (n : ℂ) ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [show 1 / ((n : ℂ) + 1) - 1 / (w + n) = (w - 1) / (((n : ℂ) + 1) * (w + n)) by field_simp [hn1, hwn]; ring,
      norm_div, norm_mul]
    have hnum : ‖w - 1‖ ≤ 3 + |w.im| := by
      have htri := Complex.norm_le_abs_re_add_abs_im (w - 1)
      have hre : |(w - 1).re| ≤ 3 := by simp [abs_le]; constructor <;> linarith
      have him : |(w - 1).im| = |w.im| := by simp
      linarith
    have hd1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hd2 : (n : ℝ) + 1 / 4 ≤ ‖w + (n : ℂ)‖ := by
      have := Complex.re_le_norm (w + (n : ℂ)); simp at this; linarith
    rw [hd1, div_eq_mul_inv, mul_inv]
    exact mul_le_mul hnum (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hd2) (by positivity))
      (by positivity) (by positivity)
  have hsum_bd : ‖∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n))‖ ≤ (3 + |w.im|) * S := by
    have hsn : Summable fun n : ℕ => ‖1 / ((n : ℂ) + 1) - 1 / (w + n)‖ :=
      (hsum.mul_left (3 + |w.im|)).of_nonneg_of_le (fun _ => norm_nonneg _) hterm
    refine (norm_tsum_le_tsum_norm hsn).trans ?_
    rw [← tsum_mul_left]
    exact hsn.tsum_le_tsum hterm (hsum.mul_left _)
  have h1 := norm_add_le (-(Real.eulerMascheroniConstant : ℂ)) (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n)))
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at h1
  nlinarith [abs_nonneg w.im, abs_nonneg Real.eulerMascheroniConstant]

lemma logDeriv_Gammaℝ_eq {s : ℂ} (hs : 0 < s.re) :
    logDeriv Complex.Gammaℝ s = (1 / 2 : ℂ) * (-(Real.log π : ℂ) + Complex.digamma (s / 2)) := by
  have heq : Complex.Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) :=
    funext Complex.Gammaℝ_def
  have h1_ne : (π : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_ne_zero)]; exact Complex.exp_ne_zero _
  have h2_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero fun m h => by
    have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd1 : HasDerivAt (fun w : ℂ => (π : ℂ) ^ (-w / 2))
      ((π : ℂ) ^ (-s / 2) * (Real.log π : ℂ) * (-1 / 2)) s := by
    have hlin : HasDerivAt (fun w : ℂ => -w / 2) (-1 / 2) s := by
      simpa using (hasDerivAt_id s).neg.div_const 2
    have hcp := hlin.const_cpow (c := (π : ℂ)) (Or.inl (ofReal_ne_zero.mpr pi_ne_zero))
    rwa [← Complex.ofReal_log pi_pos.le] at hcp
  have hd2 : HasDerivAt (fun w : ℂ => Complex.Gamma (w / 2))
      (deriv Complex.Gamma (s / 2) * (1 / 2)) s := by
    have hG := (Complex.differentiableAt_Gamma (s / 2) fun m h => by
      have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const 2
    exact hG.comp s hlin
  rw [heq, logDeriv_mul s h1_ne h2_ne hd1.differentiableAt hd2.differentiableAt,
    logDeriv_apply, logDeriv_apply, hd1.deriv, hd2.deriv, Complex.digamma_def, logDeriv_apply]
  field_simp [h1_ne, h2_ne]

lemma norm_logDeriv_Gammaℝ_strip_le :
    ∃ C > 0, ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → ‖logDeriv Complex.Gammaℝ s‖ ≤ C * (1 + |s.im|) := by
  obtain ⟨C, hC, hbd⟩ := norm_digamma_strip_le
  refine ⟨C + |Real.log π| + 1, by positivity, fun s hlo hhi => ?_⟩
  rw [logDeriv_Gammaℝ_eq (by linarith), norm_mul]
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have hdig : ‖Complex.digamma (s / 2)‖ ≤ C * (1 + |s.im| / 2) := by
    have := hbd (s / 2) (by simp; linarith) (by simp; linarith)
    simpa [abs_div] using this
  have htri : ‖-(Real.log π : ℂ) + Complex.digamma (s / 2)‖ ≤ |Real.log π| + C * (1 + |s.im| / 2) := by
    calc ‖-(Real.log π : ℂ) + Complex.digamma (s / 2)‖
        ≤ ‖-(Real.log π : ℂ)‖ + ‖Complex.digamma (s / 2)‖ := norm_add_le _ _
      _ = |Real.log π| + ‖Complex.digamma (s / 2)‖ := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |Real.log π| + C * (1 + |s.im| / 2) := by linarith
  rw [h12]
  nlinarith [abs_nonneg s.im, abs_nonneg (Real.log π)]

lemma continuousOn_logDeriv_Gammaℝ : ContinuousOn (logDeriv Complex.Gammaℝ) {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG_an : AnalyticOnNhd ℂ Complex.Gammaℝ {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_Gammaℝ hz).differentiableWithinAt) hopen
  have heq : logDeriv Complex.Gammaℝ = fun z => deriv Complex.Gammaℝ z / Complex.Gammaℝ z := rfl
  rw [heq]
  exact hG_an.deriv.continuousOn.div hG_an.continuousOn fun z hz => Complex.Gammaℝ_ne_zero_of_re_pos hz

lemma integrable_M_logDeriv_Gammaℝ {k : ℝ → ℂ} (hk : ContDiff ℝ 4 k) (hsupp : HasCompactSupport k)
    {σ : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 2) :
    Integrable (fun t : ℝ => M k ((σ : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨C_M, hC_M, hdec⟩ := M_strip_decay hk hsupp (1 / 2) 2
  obtain ⟨C_G, hC_G, hGbd⟩ := norm_logDeriv_Gammaℝ_strip_le
  have hcont : Continuous (fun t : ℝ => M k ((σ : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * I)) :=
    ((differentiable_M hk.continuous hsupp).continuous.comp (by fun_prop)).mul
      (continuousOn_logDeriv_Gammaℝ.comp_continuous (by fun_prop) fun t => by simp; linarith)
  refine (integrable_inv_one_add_sq.const_mul (2 * C_M * C_G)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  have h1 : ‖M k ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := by
    simpa using hdec ((σ : ℂ) + (t : ℂ) * I) (by simp; linarith) (by simp; linarith)
  have h2 : ‖logDeriv Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_G * (1 + |t|) := by
    simpa using hGbd ((σ : ℂ) + (t : ℂ) * I) (by simp; linarith) (by simp; linarith)
  have hinv : ((1 + |t|) ^ 3)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
    have h1' : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hsq : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ 3 := by nlinarith [sq_nonneg (1 + |t|)]
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_abs t, abs_nonneg t]
  have hdiv : (C_M / (1 + |t|) ^ 4) * (C_G * (1 + |t|)) = C_M * C_G * ((1 + |t|) ^ 3)⁻¹ := by
    have hne : (1 + |t|) ≠ 0 := by positivity
    field_simp [hne]
  calc ‖M k ((σ : ℂ) + (t : ℂ) * I)‖ * ‖logDeriv Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ (C_M / (1 + |t|) ^ 4) * (C_G * (1 + |t|)) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = C_M * C_G * ((1 + |t|) ^ 3)⁻¹ := hdiv
    _ ≤ C_M * C_G * (2 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 * C_M * C_G * (1 + t ^ 2)⁻¹ := by ring

lemma shift_Gammaℝ_integral {k : ℝ → ℂ} (hk : ContDiff ℝ 4 k) (hsupp : HasCompactSupport k) :
    ∫ t : ℝ, M k ((2 : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((2 : ℂ) + (t : ℂ) * I) =
      ∫ t : ℝ, M k ((1 / 2 : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  obtain ⟨C_M, hC_M, hdec⟩ := M_strip_decay hk hsupp (1 / 2) 2
  obtain ⟨C_G, hC_G, hGbd⟩ := norm_logDeriv_Gammaℝ_strip_le
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG_an : AnalyticOnNhd ℂ Complex.Gammaℝ {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_Gammaℝ hz).differentiableWithinAt) hopen
  have hdiff : DifferentiableOn ℂ (fun s => M k s * logDeriv Complex.Gammaℝ s) {z : ℂ | 0 < z.re} := fun z hz =>
    ((differentiable_M hk.continuous hsupp z).mul
      ((hG_an.deriv z hz).differentiableAt.div (hG_an z hz).differentiableAt
        (Complex.Gammaℝ_ne_zero_of_re_pos hz))).differentiableWithinAt
  have hrect0 : ∀ T : ℝ, 0 < T →
      rectInt (fun s => M k s * logDeriv Complex.Gammaℝ s) (1 / 2) 2 (-T) T = 0 := fun T _ =>
    rectInt_eq_zero_of_differentiableOn (hdiff.mono fun z ⟨hre, _⟩ => by
      rw [uIcc_of_le (by norm_num)] at hre; show 0 < z.re; linarith [hre.1])
  have hhoriz : Tendsto (fun n : ℕ =>
      (∫ x in (1 / 2 : ℝ)..2, M k ((x : ℂ) + ((-((n : ℝ) + 1) : ℝ) : ℂ) * I) *
          logDeriv Complex.Gammaℝ ((x : ℂ) + ((-((n : ℝ) + 1) : ℝ) : ℂ) * I)) -
      (∫ x in (1 / 2 : ℝ)..2, M k ((x : ℂ) + ((((n : ℝ) + 1) : ℝ) : ℂ) * I) *
          logDeriv Complex.Gammaℝ ((x : ℂ) + ((((n : ℝ) + 1) : ℝ) : ℂ) * I)))
      atTop (𝓝 0) := by
    have hbd_e : ∀ (n : ℕ) (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
        ‖∫ x in (1 / 2 : ℝ)..2, M k ((x : ℂ) + ((sgn * ((n : ℝ) + 1) : ℝ) : ℂ) * I) *
            logDeriv Complex.Gammaℝ ((x : ℂ) + ((sgn * ((n : ℝ) + 1) : ℝ) : ℂ) * I)‖ ≤
          2 * C_M * C_G / ((n : ℝ) + 1) ^ 3 := fun n sgn hsgn => by
      have habs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_M * C_G / ((n : ℝ) + 1) ^ 3) fun x hx => ?_).trans ?_
      · rw [uIoc_of_le (by norm_num)] at hx
        let z : ℂ := (x : ℂ) + ((sgn * ((n : ℝ) + 1) : ℝ) : ℂ) * I
        have hz_re : z.re = x := by simp [z]
        have hz_im : |z.im| = (n : ℝ) + 1 := by
          simp [z, abs_mul, habs, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have h1 : ‖M k z‖ ≤ C_M / (1 + ((n : ℝ) + 1)) ^ 4 := by
          have := hdec z (by rw [hz_re]; exact hx.1.le) (by rw [hz_re]; exact hx.2)
          rwa [hz_im] at this
        have h2 : ‖logDeriv Complex.Gammaℝ z‖ ≤ C_G * (1 + ((n : ℝ) + 1)) := by
          have := hGbd z (by rw [hz_re]; exact hx.1.le) (by rw [hz_re]; exact hx.2)
          rwa [hz_im] at this
        rw [norm_mul]
        calc ‖M k z‖ * ‖logDeriv Complex.Gammaℝ z‖
            ≤ (C_M / (1 + ((n : ℝ) + 1)) ^ 4) * (C_G * (1 + ((n : ℝ) + 1))) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = C_M * C_G / (1 + ((n : ℝ) + 1)) ^ 3 := by
              have hne : (1 + ((n : ℝ) + 1)) ≠ 0 := by positivity
              field_simp [hne]
          _ ≤ C_M * C_G / ((n : ℝ) + 1) ^ 3 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_left₀ (by positivity) (by linarith) 3)
      · rw [show |(2 : ℝ) - (1 / 2 : ℝ)| = 3 / 2 by norm_num]
        have hnn : 0 ≤ C_M * C_G / ((n : ℝ) + 1) ^ 3 := by positivity
        rw [show 2 * C_M * C_G / ((n : ℝ) + 1) ^ 3 = 2 * (C_M * C_G / ((n : ℝ) + 1) ^ 3) by ring]
        linarith
    have ht0 : Tendsto (fun n : ℕ => 4 * C_M * C_G / ((n : ℝ) + 1) ^ 3) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.div_atTop h1
    refine squeeze_zero_norm (fun n => ?_) ht0
    have hb1 := hbd_e n (-1) (Or.inr rfl)
    have hb2 := hbd_e n 1 (Or.inl rfl)
    simp only [neg_one_mul, one_mul] at hb1 hb2
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ 2 * C_M * C_G / ((n : ℝ) + 1) ^ 3 + 2 * C_M * C_G / ((n : ℝ) + 1) ^ 3 := add_le_add hb1 hb2
      _ = 4 * C_M * C_G / ((n : ℝ) + 1) ^ 3 := by ring
  have hT_top : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hT_bot : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot := tendsto_neg_atTop_atBot.comp hT_top
  have hI2 := intervalIntegral_tendsto_integral
    (integrable_M_logDeriv_Gammaℝ hk hsupp (σ := 2) (by norm_num) le_rfl) hT_bot hT_top
  have hI1 := intervalIntegral_tendsto_integral
    (integrable_M_logDeriv_Gammaℝ hk hsupp (σ := 1 / 2) le_rfl (by norm_num)) hT_bot hT_top
  have hvert := (hI2.sub hI1).const_mul I
  have hsum := hhoriz.add hvert
  rw [zero_add] at hsum
  have hzero : Tendsto (fun n : ℕ => rectInt (fun s => M k s * logDeriv Complex.Gammaℝ s)
      (1 / 2) 2 (-((n : ℝ) + 1)) ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (hrect0 ((n : ℝ) + 1) (by positivity)).symm
  have hsum' : Tendsto (fun n : ℕ => rectInt (fun s => M k s * logDeriv Complex.Gammaℝ s)
      (1 / 2) 2 (-((n : ℝ) + 1)) ((n : ℝ) + 1)) atTop
      (𝓝 (I * ((∫ t : ℝ, M k ((2 : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((2 : ℂ) + (t : ℂ) * I)) -
        (∫ t : ℝ, M k ((1 / 2 : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I))))) := by
    have hsum_cast := hsum
    simp only [ofReal_ofNat, ofReal_div, ofReal_one] at hsum_cast
    exact hsum_cast.congr fun n => by unfold rectInt; push_cast; rfl
  have heq := tendsto_nhds_unique hsum' hzero
  have hsub0 := (mul_eq_zero.mp heq).resolve_left I_ne_zero
  exact sub_eq_zero.mp hsub0

lemma fourier_exp_neg_abs {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ, cexp ((t : ℂ) * I * (u : ℂ)) * ((2 * a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) =
      (Real.exp (-a * |u|) : ℂ) := by
  let g : ℝ → ℂ := fun x => (Real.exp (-a * |x|) : ℂ)
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp (by fun_prop)
  have hg_int : Integrable g := by
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ioi 0) :=
      exp_neg_integrableOn_Ioi 0 ha
    have h2 : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Ioi 0) :=
      h1.congr_fun (fun x hx => by rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
    have h3 : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Iic 0) := by
      have hneg : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Iio 0) := by
        have h' := h2.comp_neg
        rw [Set.neg_Ioi, neg_zero] at h'
        exact h'.congr_fun (fun x _ => by simp only [abs_neg]) measurableSet_Iio
      rw [← Iio_union_right]
      exact hneg.union (integrableOn_singleton (hx := by simp))
    have hreal : Integrable (fun x : ℝ => Real.exp (-a * |x|)) := by
      have hunion : Iic (0 : ℝ) ∪ Ioi (0 : ℝ) = univ := Iic_union_Ioi
      rw [← integrableOn_univ, ← hunion]
      exact h3.union h2
    exact hreal.ofReal
  have hFg : ∀ ξ : ℝ, 𝓕 g ξ = ((2 * a / (a ^ 2 + (2 * π * ξ) ^ 2) : ℝ) : ℂ) := fun ξ => by
    rw [Real.fourier_eq']
    let w0 : ℝ := 2 * π * ξ
    have h_pos : ∫ x in Ioi (0 : ℝ), cexp (-(((a : ℂ) + (w0 : ℂ) * I) * (x : ℂ))) =
        1 / ((a : ℂ) + (w0 : ℂ) * I) := by
      have h := integral_exp_mul_complex_Ioi (a := -((a : ℂ) + (w0 : ℂ) * I)) (by simp; linarith) 0
      simp only [ofReal_zero, mul_zero, Complex.exp_zero, neg_mul] at h
      rw [h, div_neg, neg_div, neg_neg]
    have h_neg : ∫ x in Iic (0 : ℝ), cexp (-(((a : ℂ) - (w0 : ℂ) * I) * (-(x : ℂ)))) =
        1 / ((a : ℂ) - (w0 : ℂ) * I) := by
      have hsub := integral_comp_neg_Ioi (0 : ℝ)
        (fun x : ℝ => cexp (-(((a : ℂ) - (w0 : ℂ) * I) * (-(x : ℂ)))))
      simp only [neg_zero] at hsub
      rw [← hsub]
      have h := integral_exp_mul_complex_Ioi (a := -((a : ℂ) - (w0 : ℂ) * I)) (by simp; linarith) 0
      simp only [ofReal_neg, neg_neg, ofReal_zero, mul_zero, Complex.exp_zero, neg_mul] at h ⊢
      rw [h, div_neg, neg_div, neg_neg]
    have hsplit : (∫ x : ℝ, cexp (↑(-2 * π * inner ℝ x ξ) * I) • g x) =
        (∫ x in Iic (0 : ℝ), cexp (↑(-2 * π * inner ℝ x ξ) * I) • g x) +
        (∫ x in Ioi (0 : ℝ), cexp (↑(-2 * π * inner ℝ x ξ) * I) • g x) := by
      have hint_all : Integrable (fun x : ℝ => cexp (↑(-2 * π * inner ℝ x ξ) * I) • g x) := by
        refine hg_int.norm.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hunion : Iic (0 : ℝ) ∪ Ioi (0 : ℝ) = univ := Iic_union_Ioi
      rw [← setIntegral_univ, ← hunion,
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn]
    rw [hsplit]
    have hc1 : (∫ x in Iic (0 : ℝ), cexp (↑(-2 * π * inner ℝ x ξ) * I) • g x) =
        ∫ x in Iic (0 : ℝ), cexp (-(((a : ℂ) - (w0 : ℂ) * I) * (-(x : ℂ)))) := by
      refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
      rw [smul_eq_mul, RCLike.inner_apply]; simp only [g, conj_trivial, abs_of_nonpos (mem_Iic.mp hx), Complex.ofReal_exp]
      rw [← Complex.exp_add]; congr 1; simp only [w0]; push_cast; ring
    have hc2 : (∫ x in Ioi (0 : ℝ), cexp (↑(-2 * π * inner ℝ x ξ) * I) • g x) =
        ∫ x in Ioi (0 : ℝ), cexp (-(((a : ℂ) + (w0 : ℂ) * I) * (x : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [smul_eq_mul, RCLike.inner_apply]; simp only [g, conj_trivial, abs_of_pos (mem_Ioi.mp hx), Complex.ofReal_exp]
      rw [← Complex.exp_add]; congr 1; simp only [w0]; push_cast; ring
    rw [hc1, hc2, h_neg, h_pos]
    have h1 : (a : ℂ) - (w0 : ℂ) * I ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
    have h2 : (a : ℂ) + (w0 : ℂ) * I ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
    have hw : (2 * (π : ℂ) * (ξ : ℂ)) = (w0 : ℂ) := by simp [w0]
    have h3 : (a : ℂ) ^ 2 + (w0 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < a ^ 2 + w0 ^ 2).ne'
    push_cast
    rw [hw, div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
    linear_combination (2 * (a : ℂ) * (w0 : ℂ) ^ 2) * Complex.I_sq
  have hFg_int : Integrable (𝓕 g) := by
    have h1 : Integrable (fun t : ℝ => (2 * a / (a ^ 2 + t ^ 2) : ℝ)) := by
      have hsc := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')
      have heq : (fun t : ℝ => (2 * a / (a ^ 2 + t ^ 2) : ℝ)) =
          fun t => (2 / a) * (1 + (a⁻¹ * t) ^ 2)⁻¹ := by
        ext t; field_simp [ha.ne']
      rw [heq]; exact hsc.const_mul _
    have h2 : Integrable (fun ξ : ℝ => ((2 * a / (a ^ 2 + (2 * π * ξ) ^ 2) : ℝ) : ℂ)) :=
      (h1.comp_mul_left' (show (2 * π : ℝ) ≠ 0 by positivity)).ofReal
    exact h2.congr (Eventually.of_forall fun ξ => (hFg ξ).symm)
  have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) u
  rw [Real.fourierInv_eq'] at hinv
  have hsub := Measure.integral_comp_mul_left
    (fun t : ℝ => cexp ((t : ℂ) * I * (u : ℂ)) * ((2 * a / (a ^ 2 + t ^ 2) : ℝ) : ℂ)) (2 * π : ℝ)
  rw [abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hsub
  have heq : (∫ ξ : ℝ, cexp (((2 * π * ξ : ℝ) : ℂ) * I * (u : ℂ)) * ((2 * a / (a ^ 2 + (2 * π * ξ) ^ 2) : ℝ) : ℂ)) =
      g u := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ξ => ?_)) hinv
    rw [hFg ξ, smul_eq_mul, RCLike.inner_apply]; simp only [conj_trivial]
    congr 2; push_cast; ring
  rw [heq] at hsub
  simpa [g, Complex.real_smul, one_div] using hsub.symm

lemma M_poisson_integral {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hsupp : HasCompactSupport k)
    {a : ℝ} (ha : 0 < a) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ, M k ((1 / 2 : ℂ) + (t : ℂ) * I) * ((2 * a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) =
      ∫ u : ℝ, k u * (Real.exp (-a * |u|) : ℂ) := by
  have hp_int : Integrable (fun t : ℝ => (2 * a / (a ^ 2 + t ^ 2) : ℝ)) := by
    have hsc := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')
    have heq : (fun t : ℝ => (2 * a / (a ^ 2 + t ^ 2) : ℝ)) =
        fun t => (2 / a) * (1 + (a⁻¹ * t) ^ 2)⁻¹ := by
      ext t; field_simp [ha.ne']
    rw [heq]; exact hsc.const_mul _
  have hk_int : Integrable (fun u : ℝ => ‖k u‖) :=
    hk.continuous.norm.integrable_of_hasCompactSupport hsupp.norm
  have hprod : Integrable (Function.uncurry fun t u : ℝ =>
      k u * cexp ((t : ℂ) * I * (u : ℂ)) * ((2 * a / (a ^ 2 + t ^ 2) : ℝ) : ℂ)) (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry fun t u : ℝ =>
        k u * cexp ((t : ℂ) * I * (u : ℂ)) * ((2 * a / (a ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
      refine ((hk.continuous.comp continuous_snd).mul (by fun_prop)).mul
        (Complex.continuous_ofReal.comp ((continuous_const.div (by fun_prop) fun p => by positivity)))
    refine (hp_int.mul_prod hk_int).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ⟨t, u⟩ => ?_)
    simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * a / (a ^ 2 + t ^ 2))]
    have hexp : ‖cexp ((t : ℂ) * I * (u : ℂ))‖ = 1 := by
      rw [show (t : ℂ) * I * (u : ℂ) = ((t * u : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one, mul_comm]
  have hM_eq : ∀ t : ℝ, M k ((1 / 2 : ℂ) + (t : ℂ) * I) * ((2 * a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) =
      ∫ u : ℝ, k u * cexp ((t : ℂ) * I * (u : ℂ)) * ((2 * a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) := fun t => by
    unfold M
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    ring_nf
  simp_rw [hM_eq]
  rw [integral_integral_swap hprod, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  have hpull : ∫ t : ℝ, k u * cexp ((t : ℂ) * I * (u : ℂ)) * ((2 * a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) =
      k u * ∫ t : ℝ, cexp ((t : ℂ) * I * (u : ℂ)) * ((2 * a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun t => by ring)
  rw [hpull, mul_left_comm, fourier_exp_neg_abs ha u]

def weilArchC (k : ℝ → ℂ) : ℂ :=
  ((Real.log (4 * π) + Real.eulerMascheroniConstant : ℝ) : ℂ) * k 0 +
    ∫ x in Ioi (0 : ℝ),
      (k x + k (-x) - 2 * (Real.exp (-x / 2) : ℂ) * k 0) * (Real.exp (x / 2) : ℂ) /
        ((Real.exp x - Real.exp (-x) : ℝ) : ℂ)

lemma archimedean_integral_series {k : ℝ → ℂ} (hk : ContDiff ℝ 4 k) (hsupp : HasCompactSupport k) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ,
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv Complex.Gammaℝ ((2 : ℂ) + (t : ℂ) * I) =
      ((-Real.eulerMascheroniConstant - Real.log π : ℝ) : ℂ) * k 0 -
        (∫ u : ℝ, k u * (Real.exp (-(1 / 2) * |u|) : ℂ)) +
        ∑' n : ℕ, (k 0 / ((n : ℂ) + 1) -
          ∫ u : ℝ, k u * (Real.exp (-(2 * (n : ℝ) + 5 / 2) * |u|) : ℂ)) := by
  have hk2 : ContDiff ℝ 2 k := hk.of_le (by norm_num)
  let k_refl : ℝ → ℂ := fun u => k (-u)
  have hk4_refl : ContDiff ℝ 4 k_refl := hk.comp contDiff_neg
  have hsupp_refl : HasCompactSupport k_refl := hsupp.comp_homeomorph (Homeomorph.neg ℝ)
  have hM_refl_eq : ∀ t : ℝ, M k ((-1 : ℂ) - (t : ℂ) * I) = M k_refl ((2 : ℂ) + (t : ℂ) * I) := fun t => by
    have := M_refl k ((2 : ℂ) + (t : ℂ) * I)
    simpa [k_refl, show (1 : ℂ) - ((2 : ℂ) + (t : ℂ) * I) = (-1 : ℂ) - (t : ℂ) * I by ring] using this
  -- Step 1: shift both terms to Re(s) = 1/2
  have hstep1 : ∫ t : ℝ, (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv Complex.Gammaℝ ((2 : ℂ) + (t : ℂ) * I) =
      ∫ t : ℝ, M k ((1 / 2 : ℂ) + (t : ℂ) * I) *
        (logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I) +
          logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) - (t : ℂ) * I)) := by
    have hi1 := integrable_M_logDeriv_Gammaℝ hk hsupp (σ := 2) (by norm_num) le_rfl
    have hi2 := integrable_M_logDeriv_Gammaℝ hk4_refl hsupp_refl (σ := 2) (by norm_num) le_rfl
    have hi3 := integrable_M_logDeriv_Gammaℝ hk hsupp (σ := 1 / 2) le_rfl (by norm_num)
    have hi4 := integrable_M_logDeriv_Gammaℝ hk4_refl hsupp_refl (σ := 1 / 2) le_rfl (by norm_num)
    have hadd_eq : (fun t : ℝ => (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv Complex.Gammaℝ ((2 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => M k ((2 : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((2 : ℂ) + (t : ℂ) * I) +
          M k_refl ((2 : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((2 : ℂ) + (t : ℂ) * I) := by
      ext t; rw [hM_refl_eq]; ring
    rw [hadd_eq, integral_add (by simpa using hi1) (by simpa using hi2),
      shift_Gammaℝ_integral hk hsupp, shift_Gammaℝ_integral hk4_refl hsupp_refl]
    have hcomp_neg : ∫ t : ℝ, M k_refl ((1 / 2 : ℂ) + (t : ℂ) * I) *
          logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I) =
        ∫ t : ℝ, M k ((1 / 2 : ℂ) + (t : ℂ) * I) *
          logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) - (t : ℂ) * I) := by
      rw [← integral_neg_eq_self (fun t : ℝ => M k_refl ((1 / 2 : ℂ) + (t : ℂ) * I) *
        logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I))]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      have hmr := M_refl k_refl ((1 / 2 : ℂ) + (t : ℂ) * I)
      have hkk : (fun u => k_refl (-u)) = k := by ext u; simp [k_refl]
      rw [hkk] at hmr
      have h1 : (1 : ℂ) - ((1 / 2 : ℂ) + (t : ℂ) * I) = (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
      have h2 : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I = (1 / 2 : ℂ) - (t : ℂ) * I := by push_cast; ring
      dsimp only
      rw [← h1, hmr, h1, h2]
    have hi4' : Integrable (fun t : ℝ => M k ((1 / 2 : ℂ) + (t : ℂ) * I) *
        logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) - (t : ℂ) * I)) := by
      have hneg := (by simpa using hi4 : Integrable (fun t : ℝ => M k_refl ((1 / 2 : ℂ) + (t : ℂ) * I) *
        logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I))).comp_neg
      refine hneg.congr (Eventually.of_forall fun t => ?_)
      have hmr := M_refl k_refl ((1 / 2 : ℂ) + (t : ℂ) * I)
      have hkk : (fun u => k_refl (-u)) = k := by ext u; simp [k_refl]
      rw [hkk] at hmr
      have h1 : (1 : ℂ) - ((1 / 2 : ℂ) + (t : ℂ) * I) = (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
      have h2 : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I = (1 / 2 : ℂ) - (t : ℂ) * I := by push_cast; ring
      dsimp only [Function.comp_apply]
      rw [← h1, hmr, h1, h2]
    rw [hcomp_neg, ← integral_add (by simpa using hi3) hi4']
    refine integral_congr_ae (Eventually.of_forall fun t => by ring)
  -- Step 2: expand logDeriv Gammaℝ (1/2 + it) + logDeriv Gammaℝ (1/2 - it) using digamma_weierstrass_shift
  have hsum_term : ∀ t : ℝ,
      logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I) +
      logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) - (t : ℂ) * I) =
      ((-Real.eulerMascheroniConstant - Real.log π : ℝ) : ℂ) -
        ((2 * (1 / 2) / ((1 / 2 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ) +
        ∑' n : ℕ, ((1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 5 / 2) / ((2 * (n : ℝ) + 5 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) := fun t => by
    rw [logDeriv_Gammaℝ_eq (by simp), logDeriv_Gammaℝ_eq (by simp),
      digamma_weierstrass_shift (by simp), digamma_weierstrass_shift (by simp)]
    have hsm : ∀ (s : ℝ), 0 < s →
        1 / ((s : ℂ) + (t : ℂ) * I / 2) + 1 / ((s : ℂ) - (t : ℂ) * I / 2) =
          ((2 * (2 * s) / ((2 * s) ^ 2 + t ^ 2) : ℝ) : ℂ) * 2 := fun s hs => by
      have h1 : (s : ℂ) + (t : ℂ) * I / 2 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
      have h2 : (s : ℂ) - (t : ℂ) * I / 2 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
      have h3 : (2 * (s : ℂ)) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (2 * s) ^ 2 + t ^ 2).ne'
      push_cast
      rw [div_add_div _ _ h1 h2, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h1 h2) h3]
      linear_combination (2 * (s : ℂ) * (t : ℂ) ^ 2) * Complex.I_sq
    have hs1 : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (((1 / 2 : ℂ) + (t : ℂ) * I) / 2 + n + 1)) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
        have := (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective Nat.succ_injective
        exact this.congr fun n => by simp [Nat.cast_add, Nat.cast_one]
      refine Summable.of_norm ((h2.mul_left (|t| / 2 + 2)).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hd : ((1 / 2 : ℂ) + (t : ℂ) * I) / 2 + n + 1 ≠ 0 := fun h => by
        have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsub_eq : 1 / ((n : ℂ) + 1) - 1 / (((1 / 2 : ℂ) + (t : ℂ) * I) / 2 + n + 1) =
          (((1 / 2 : ℂ) + (t : ℂ) * I) / 2) / (((n : ℂ) + 1) * (((1 / 2 : ℂ) + (t : ℂ) * I) / 2 + n + 1)) := by
        rw [div_sub_div _ _ hn1 hd, div_eq_div_iff (mul_ne_zero hn1 hd) (mul_ne_zero hn1 hd)]; ring
      rw [hsub_eq, norm_div, norm_mul]
      have hnum : ‖((1 / 2 : ℂ) + (t : ℂ) * I) / 2‖ ≤ |t| / 2 + 2 := by
        have htri := Complex.norm_le_abs_re_add_abs_im (((1 / 2 : ℂ) + (t : ℂ) * I) / 2)
        have hre : ((((1 / 2 : ℂ) + (t : ℂ) * I) / 2)).re = 1 / 4 := by simp; norm_num
        have him : ((((1 / 2 : ℂ) + (t : ℂ) * I) / 2)).im = t / 2 := by simp
        rw [hre, him, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        linarith
      have hd1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
        rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hd2 : (n : ℝ) + 1 ≤ ‖((1 / 2 : ℂ) + (t : ℂ) * I) / 2 + n + 1‖ := by
        have := Complex.re_le_norm (((1 / 2 : ℂ) + (t : ℂ) * I) / 2 + n + 1)
        simp at this; linarith
      rw [hd1, Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq,
        div_eq_mul_inv, mul_inv, mul_inv]
      exact mul_le_mul hnum (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hd2) (by positivity))
        (by positivity) (by positivity)
    have hs2 : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (((1 / 2 : ℂ) - (t : ℂ) * I) / 2 + n + 1)) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
        have := (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective Nat.succ_injective
        exact this.congr fun n => by simp [Nat.cast_add, Nat.cast_one]
      refine Summable.of_norm ((h2.mul_left (|t| / 2 + 2)).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hd : ((1 / 2 : ℂ) - (t : ℂ) * I) / 2 + n + 1 ≠ 0 := fun h => by
        have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsub_eq : 1 / ((n : ℂ) + 1) - 1 / (((1 / 2 : ℂ) - (t : ℂ) * I) / 2 + n + 1) =
          (((1 / 2 : ℂ) - (t : ℂ) * I) / 2) / (((n : ℂ) + 1) * (((1 / 2 : ℂ) - (t : ℂ) * I) / 2 + n + 1)) := by
        rw [div_sub_div _ _ hn1 hd, div_eq_div_iff (mul_ne_zero hn1 hd) (mul_ne_zero hn1 hd)]; ring
      rw [hsub_eq, norm_div, norm_mul]
      have hnum : ‖((1 / 2 : ℂ) - (t : ℂ) * I) / 2‖ ≤ |t| / 2 + 2 := by
        have htri := Complex.norm_le_abs_re_add_abs_im (((1 / 2 : ℂ) - (t : ℂ) * I) / 2)
        have hre : ((((1 / 2 : ℂ) - (t : ℂ) * I) / 2)).re = 1 / 4 := by simp; norm_num
        have him : ((((1 / 2 : ℂ) - (t : ℂ) * I) / 2)).im = -t / 2 := by simp
        rw [hre, him, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_div, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        linarith
      have hd1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
        rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hd2 : (n : ℝ) + 1 ≤ ‖((1 / 2 : ℂ) - (t : ℂ) * I) / 2 + n + 1‖ := by
        have := Complex.re_le_norm (((1 / 2 : ℂ) - (t : ℂ) * I) / 2 + n + 1)
        simp at this; linarith
      rw [hd1, Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq,
        div_eq_mul_inv, mul_inv, mul_inv]
      exact mul_le_mul hnum (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hd2) (by positivity))
        (by positivity) (by positivity)
    have hadd_tsum : (1 / 2 : ℂ) * ((∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((1 / 2 : ℂ) + (t : ℂ) * I) / 2 + n + 1))) +
        (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((1 / 2 : ℂ) - (t : ℂ) * I) / 2 + n + 1)))) =
        ∑' n : ℕ, ((1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 5 / 2) / ((2 * (n : ℝ) + 5 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) := by
      rw [← hs1.tsum_add hs2, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      have hs := hsm ((n : ℝ) + 5 / 4) (by positivity)
      have e1 : (((1 / 2 : ℂ) + (t : ℂ) * I) / 2 + n + 1) = (((n : ℝ) + 5 / 4 : ℝ) : ℂ) + (t : ℂ) * I / 2 := by
        push_cast; ring
      have e2 : (((1 / 2 : ℂ) - (t : ℂ) * I) / 2 + n + 1) = (((n : ℝ) + 5 / 4 : ℝ) : ℂ) - (t : ℂ) * I / 2 := by
        push_cast; ring
      have e3 : 2 * ((n : ℝ) + 5 / 4) = 2 * (n : ℝ) + 5 / 2 := by ring
      rw [e3] at hs
      rw [e1, e2]
      push_cast at hs ⊢
      linear_combination -(1 / 2 : ℂ) * hs
    have h0 := hsm (1 / 4) (by norm_num)
    have e01 : ((1 / 2 : ℂ) + (t : ℂ) * I) / 2 = ((1 / 4 : ℝ) : ℂ) + (t : ℂ) * I / 2 := by push_cast; ring
    have e02 : ((1 / 2 : ℂ) - (t : ℂ) * I) / 2 = ((1 / 4 : ℝ) : ℂ) - (t : ℂ) * I / 2 := by push_cast; ring
    have h0' : (1 / 2 : ℂ) * (1 / (((1 / 2 : ℂ) + (t : ℂ) * I) / 2) + 1 / (((1 / 2 : ℂ) - (t : ℂ) * I) / 2)) =
        ((2 * (1 / 2) / ((1 / 2 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ) := by
      rw [e01, e02, h0]
      have h12 : 2 * (1 / 4 : ℝ) = 1 / 2 := by norm_num
      rw [h12]; ring
    rw [← hadd_tsum, ← h0']
    push_cast; ring
  -- Step 3: integrate term-by-term to obtain the series of Laplace transforms
  obtain ⟨C_M, hC_M, hdec⟩ := M_strip_decay hk hsupp (1 / 2) (1 / 2)
  have hM_bd : ∀ t : ℝ, ‖M k ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := fun t => by
    simpa using hdec ((1 / 2 : ℂ) + (t : ℂ) * I) (by simp) (by simp)
  have hM_int : Integrable (fun t : ℝ => M k ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    have hcont : Continuous (fun t : ℝ => M k ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
      (differentiable_M hk.continuous hsupp).continuous.comp (by fun_prop)
    refine (integrable_inv_one_add_sq.const_mul (2 * C_M)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    calc ‖M k ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C_M * ((1 + |t|) ^ 4)⁻¹ := by simpa [div_eq_mul_inv] using hM_bd t
      _ ≤ C_M * (2 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (inv_pow4_le_two_inv_one_add_sq t) hC_M.le
      _ = 2 * C_M * (1 + t ^ 2)⁻¹ := by ring
  let Tn : ℕ → ℝ → ℂ := fun n t => M k ((1 / 2 : ℂ) + (t : ℂ) * I) *
    ((1 / ((n : ℝ) + 1) - 2 * (2 * (n : ℝ) + 5 / 2) / ((2 * (n : ℝ) + 5 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ)
  have hTn_bd : ∀ n t, ‖Tn n t‖ ≤
      (2 * C_M * (1 + t ^ 2)⁻¹) * ((n : ℝ) + 1) ^ (-2 : ℝ) := fun n t => by
    dsimp only [Tn]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    set a : ℝ := 2 * (n : ℝ) + 5 / 2
    have ha : 0 < a := by positivity
    have hdiff_eq : 1 / ((n : ℝ) + 1) - 2 * a / (a ^ 2 + t ^ 2) =
        (t ^ 2 + (1 / 2) * a) / (((n : ℝ) + 1) * (a ^ 2 + t ^ 2)) := by
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hd : a ^ 2 + t ^ 2 ≠ 0 := by positivity
      field_simp [hn1, hd]; simp only [a]; ring
    have habs_le : |1 / ((n : ℝ) + 1) - 2 * a / (a ^ 2 + t ^ 2)| ≤ (1 + t ^ 2) / ((n : ℝ) + 1) ^ 2 := by
      rw [hdiff_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) * (a ^ 2 + t ^ 2))]
      have hnum_pos : 0 ≤ t ^ 2 + (1 / 2) * a := by positivity
      rw [abs_of_nonneg hnum_pos, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((n : ℝ) + 1) * (t ^ 2 + (1 / 2) * a) ≤ (1 + t ^ 2) * (a ^ 2 + t ^ 2) := by
        simp only [a]; nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg t, sq_nonneg (n : ℝ)]
      have h2 : (t ^ 2 + (1 / 2) * a) * ((n : ℝ) + 1) ^ 2 =
          ((n : ℝ) + 1) * (((n : ℝ) + 1) * (t ^ 2 + (1 / 2) * a)) := by ring
      have h3 : (1 + t ^ 2) * (((n : ℝ) + 1) * (a ^ 2 + t ^ 2)) =
          ((n : ℝ) + 1) * ((1 + t ^ 2) * (a ^ 2 + t ^ 2)) := by ring
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hM_le : ‖M k ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ 2 * C_M * ((1 + t ^ 2) ^ 2)⁻¹ := by
      have hsq : (1 + t ^ 2) ^ 2 ≤ 2 * (1 + |t|) ^ 4 := by
        have h1 : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        nlinarith [show ((1 + |t|) ^ 2) ^ 2 = (1 + |t|) ^ 4 by ring]
      calc ‖M k ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C_M / (1 + |t|) ^ 4 := hM_bd t
        _ ≤ 2 * C_M / (1 + t ^ 2) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        _ = 2 * C_M * ((1 + t ^ 2) ^ 2)⁻¹ := by ring
    have hrpow : ((n : ℝ) + 1) ^ (-2 : ℝ) = (((n : ℝ) + 1) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrpow]
    calc ‖M k ((1 / 2 : ℂ) + (t : ℂ) * I)‖ * |1 / ((n : ℝ) + 1) - 2 * a / (a ^ 2 + t ^ 2)|
        ≤ (2 * C_M * ((1 + t ^ 2) ^ 2)⁻¹) * ((1 + t ^ 2) / ((n : ℝ) + 1) ^ 2) :=
          mul_le_mul hM_le habs_le (abs_nonneg _) (by positivity)
      _ = 2 * C_M * (1 + t ^ 2)⁻¹ * (((n : ℝ) + 1) ^ 2)⁻¹ := by
          have hne : (1 + t ^ 2) ≠ 0 := by positivity
          field_simp [hne]
  have hTn_cont : ∀ n : ℕ, Continuous (Tn n) := fun n =>
    ((differentiable_M hk.continuous hsupp).continuous.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp (continuous_const.sub
        (continuous_const.div (by fun_prop) fun t => by positivity)))
  have hTn_int : ∀ n : ℕ, Integrable (Tn n) := fun n =>
    ((integrable_inv_one_add_sq.const_mul (2 * C_M)).mul_const (((n : ℝ) + 1) ^ (-2 : ℝ))).mono'
      (hTn_cont n).aestronglyMeasurable (Eventually.of_forall fun t => hTn_bd n t)
  have h2_sum : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
    have := (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective Nat.succ_injective
    exact this.congr fun n => by simp [Nat.cast_add, Nat.cast_one]
  have hTn_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖Tn n t‖) := by
    refine (h2_sum.mul_left (∫ t : ℝ, 2 * C_M * (1 + t ^ 2)⁻¹)).of_nonneg_of_le
      (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
    have hint_dom : Integrable (fun t : ℝ => (2 * C_M * (1 + t ^ 2)⁻¹) * ((n : ℝ) + 1) ^ (-2 : ℝ)) :=
      (integrable_inv_one_add_sq.const_mul (2 * C_M)).mul_const _
    calc ∫ t : ℝ, ‖Tn n t‖ ≤ ∫ t : ℝ, (2 * C_M * (1 + t ^ 2)⁻¹) * ((n : ℝ) + 1) ^ (-2 : ℝ) :=
          integral_mono (hTn_int n).norm hint_dom (hTn_bd n)
      _ = (∫ t : ℝ, 2 * C_M * (1 + t ^ 2)⁻¹) * ((n : ℝ) + 1) ^ (-2 : ℝ) := integral_mul_const _ _
  have htsum_int : Integrable (fun t : ℝ => ∑' n : ℕ, Tn n t) := by
    have hcont : Continuous (fun t : ℝ => ∑' n : ℕ, Tn n t) := by
      refine continuous_tsum hTn_cont (h2_sum.mul_left (2 * C_M)) fun n t => (hTn_bd n t).trans ?_
      have hle : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
      have hnn : 0 ≤ ((n : ℝ) + 1) ^ (-2 : ℝ) := by positivity
      have h1 : 2 * C_M * (1 + t ^ 2)⁻¹ ≤ 2 * C_M := by
        simpa using mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * C_M)
      exact mul_le_mul_of_nonneg_right h1 hnn
    set S₂ : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 : ℝ)
    refine (integrable_inv_one_add_sq.const_mul (2 * C_M * S₂)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have hsn : Summable fun n : ℕ => ‖Tn n t‖ :=
      (h2_sum.mul_left (2 * C_M * (1 + t ^ 2)⁻¹)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hTn_bd n t)
    calc ‖∑' n : ℕ, Tn n t‖ ≤ ∑' n : ℕ, ‖Tn n t‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' n : ℕ, (2 * C_M * (1 + t ^ 2)⁻¹) * ((n : ℝ) + 1) ^ (-2 : ℝ) :=
          hsn.tsum_le_tsum (fun n => hTn_bd n t) (h2_sum.mul_left _)
      _ = 2 * C_M * S₂ * (1 + t ^ 2)⁻¹ := by rw [tsum_mul_left]; ring
  have hI0_int : Integrable (fun t : ℝ => M k ((1 / 2 : ℂ) + (t : ℂ) * I) *
      ((2 * (1 / 2) / ((1 / 2 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
    have hcont : Continuous (fun t : ℝ => M k ((1 / 2 : ℂ) + (t : ℂ) * I) *
        ((2 * (1 / 2) / ((1 / 2 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ)) :=
      ((differentiable_M hk.continuous hsupp).continuous.comp (by fun_prop)).mul
        (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun t => by positivity))
    refine (hM_int.norm.const_mul 4).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hle : 2 * (1 / 2 : ℝ) / ((1 / 2 : ℝ) ^ 2 + t ^ 2) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg t]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hstep3 : (1 / (2 * π : ℂ)) * ∫ t : ℝ, M k ((1 / 2 : ℂ) + (t : ℂ) * I) *
        (logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I) +
         logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) - (t : ℂ) * I)) =
      ((-Real.eulerMascheroniConstant - Real.log π : ℝ) : ℂ) * k 0 -
        (∫ u : ℝ, k u * (Real.exp (-(1 / 2) * |u|) : ℂ)) +
        ∑' n : ℕ, (k 0 / ((n : ℂ) + 1) - ∫ u : ℝ, k u * (Real.exp (-(2 * (n : ℝ) + 5 / 2) * |u|) : ℂ)) := by
    have heq_f : (fun t : ℝ => M k ((1 / 2 : ℂ) + (t : ℂ) * I) *
        (logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I) +
         logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) - (t : ℂ) * I))) =
        fun t : ℝ => (((-Real.eulerMascheroniConstant - Real.log π : ℝ) : ℂ) * M k ((1 / 2 : ℂ) + (t : ℂ) * I) -
          M k ((1 / 2 : ℂ) + (t : ℂ) * I) * ((2 * (1 / 2) / ((1 / 2 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ)) +
          ∑' n : ℕ, Tn n t := by
      ext t
      rw [hsum_term t, mul_add, mul_sub, ← tsum_mul_left,
        mul_comm (M k ((1 / 2 : ℂ) + (t : ℂ) * I)) ((-Real.eulerMascheroniConstant - Real.log π : ℝ) : ℂ)]
    have hdiff_int : Integrable (fun t : ℝ =>
        ((-Real.eulerMascheroniConstant - Real.log π : ℝ) : ℂ) * M k ((1 / 2 : ℂ) + (t : ℂ) * I) -
        M k ((1 / 2 : ℂ) + (t : ℂ) * I) * ((2 * (1 / 2) / ((1 / 2 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ)) :=
      (hM_int.const_mul _).sub hI0_int
    rw [heq_f, integral_add hdiff_int htsum_int,
      integral_sub (hM_int.const_mul _) hI0_int, integral_const_mul,
      ← integral_tsum_of_summable_integral_norm hTn_int hTn_sum]
    have hk0 : (1 / (2 * π : ℂ)) * ∫ t : ℝ, M k ((1 / 2 : ℂ) + (t : ℂ) * I) = k 0 := by
      simpa using fourier_inv_M hk2 hsupp (1 / 2) 0
    have hpois0 := M_poisson_integral hk2 hsupp (a := 1 / 2) (by norm_num)
    have hterm_n : (1 / (2 * π : ℂ)) * ∑' n : ℕ, ∫ t : ℝ, Tn n t =
        ∑' n : ℕ, (k 0 / ((n : ℂ) + 1) - ∫ u : ℝ, k u * (Real.exp (-(2 * (n : ℝ) + 5 / 2) * |u|) : ℂ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      have hTn_split : Tn n = fun t : ℝ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * M k ((1 / 2 : ℂ) + (t : ℂ) * I) -
          M k ((1 / 2 : ℂ) + (t : ℂ) * I) * ((2 * (2 * (n : ℝ) + 5 / 2) / ((2 * (n : ℝ) + 5 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) := by
        ext t; dsimp only [Tn]; push_cast; ring
      have hIp : Integrable (fun t : ℝ => M k ((1 / 2 : ℂ) + (t : ℂ) * I) *
          ((2 * (2 * (n : ℝ) + 5 / 2) / ((2 * (n : ℝ) + 5 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
        have hcont : Continuous (fun t : ℝ => M k ((1 / 2 : ℂ) + (t : ℂ) * I) *
            ((2 * (2 * (n : ℝ) + 5 / 2) / ((2 * (n : ℝ) + 5 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ)) :=
          ((differentiable_M hk.continuous hsupp).continuous.comp (by fun_prop)).mul
            (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun t => by positivity))
        refine (hM_int.norm.const_mul (2 / (2 * (n : ℝ) + 5 / 2))).mono' hcont.aestronglyMeasurable
          (Eventually.of_forall fun t => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hle : 2 * (2 * (n : ℝ) + 5 / 2) / ((2 * (n : ℝ) + 5 / 2) ^ 2 + t ^ 2) ≤ 2 / (2 * (n : ℝ) + 5 / 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg t]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      rw [hTn_split, integral_sub (hM_int.const_mul _) hIp, integral_const_mul, mul_sub,
        mul_left_comm (1 / (2 * π : ℂ)), hk0, M_poisson_integral hk2 hsupp (by positivity)]
      push_cast; ring
    rw [mul_add, mul_sub, mul_left_comm (1 / (2 * π : ℂ)), hk0, hpois0, hterm_n]
  rw [hstep1, hstep3]

lemma archimedean_integral {k : ℝ → ℂ} (hk : ContDiff ℝ 4 k) (hsupp : HasCompactSupport k) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ,
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv Complex.Gammaℝ ((2 : ℂ) + (t : ℂ) * I) = -weilArchC k := by
  rw [archimedean_integral_series hk hsupp]
  let K : ℝ → ℂ := fun x => k x + k (-x)
  let F : ℝ → ℂ := fun x => 2 * k 0 - (Real.exp (-x / 2) : ℂ) * K x
  let g : ℝ → ℝ := fun x => Real.exp (-2 * x) / (1 - Real.exp (-2 * x))
  have hKc : Continuous K := hk.continuous.add (hk.continuous.comp continuous_neg)
  have hKsupp : HasCompactSupport K := hsupp.add (hsupp.comp_homeomorph (Homeomorph.neg ℝ))
  have hFc : Continuous F := by dsimp [F]; fun_prop
  have hKe : ∀ c : ℝ, IntegrableOn (fun x => K x * (Real.exp (-c * x) : ℂ)) (Ioi 0) := fun c =>
    ((hKc.mul (by fun_prop)).integrable_of_hasCompactSupport hKsupp.mul_right).integrableOn
  have hsym : ∀ c : ℝ, ∫ u : ℝ, k u * (Real.exp (-c * |u|) : ℂ) =
      ∫ x in Ioi (0 : ℝ), K x * (Real.exp (-c * x) : ℂ) := fun c => by
    have hint : Integrable (fun u : ℝ => k u * (Real.exp (-c * |u|) : ℂ)) :=
      (hk.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hsupp.mul_right
    have hunion : Iic (0 : ℝ) ∪ Ioi (0 : ℝ) = univ := Iic_union_Ioi
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn]
    have h1 : ∫ u in Iic (0 : ℝ), k u * (Real.exp (-c * |u|) : ℂ) =
        ∫ x in Ioi (0 : ℝ), k (-x) * (Real.exp (-c * x) : ℂ) := by
      have hsub := integral_comp_neg_Ioi (0 : ℝ)
        (fun u : ℝ => k u * (Real.exp (-c * |u|) : ℂ))
      simp only [neg_zero] at hsub
      rw [← hsub]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_neg, abs_of_pos hx]
    have h2 : ∫ u in Ioi (0 : ℝ), k u * (Real.exp (-c * |u|) : ℂ) =
        ∫ x in Ioi (0 : ℝ), k x * (Real.exp (-c * x) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos hx]
    have hi1 : IntegrableOn (fun x => k (-x) * (Real.exp (-c * x) : ℂ)) (Ioi 0) :=
      ((hk.continuous.comp continuous_neg |>.mul (by fun_prop)).integrable_of_hasCompactSupport
        ((hsupp.comp_homeomorph (Homeomorph.neg ℝ)).mul_right)).integrableOn
    have hi2 : IntegrableOn (fun x => k x * (Real.exp (-c * x) : ℂ)) (Ioi 0) :=
      ((hk.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hsupp.mul_right).integrableOn
    rw [h1, h2, ← integral_add hi1 hi2]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by dsimp [K]; ring
  have hexp_int : ∀ a : ℝ, 0 < a → ∫ x in Ioi (0 : ℝ), Real.exp (-a * x) = a⁻¹ := fun a ha => by
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -a⁻¹ * Real.exp (-a * t)) (Real.exp (-a * x)) x :=
      fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a) x := by simpa using (hasDerivAt_id x).const_mul (-a)
        have h2 := h1.exp.const_mul (-a⁻¹)
        rwa [show -a⁻¹ * (Real.exp (-a * x) * -a) = Real.exp (-a * x) by field_simp [ha.ne']] at h2
    have ht : Tendsto (fun t : ℝ => -a⁻¹ * Real.exp (-a * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -a < 0))).const_mul (-a⁻¹)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd (exp_neg_integrableOn_Ioi 0 ha) ht
    simpa using hftc
  have hlog2_int_real : IntegrableOn (fun x : ℝ => Real.exp (-x) / (1 + Real.exp (-x))) (Ioi 0) := by
    have hcont : Continuous (fun x : ℝ => Real.exp (-x) / (1 + Real.exp (-x))) :=
      (Real.continuous_exp.comp continuous_neg).div
        (continuous_const.add (Real.continuous_exp.comp continuous_neg)) fun x => by positivity
    refine (exp_neg_integrableOn_Ioi 0 one_pos).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), neg_one_mul]
    exact div_le_self (Real.exp_pos (-x)).le (by linarith [Real.exp_pos (-x)])
  have hlog2_int : ∫ x in Ioi (0 : ℝ), Real.exp (-x) / (1 + Real.exp (-x)) = Real.log 2 := by
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -Real.log (1 + Real.exp (-t)))
        (Real.exp (-x) / (1 + Real.exp (-x))) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using ((hasDerivAt_id x).neg.exp).const_add 1
      have h2 := (h1.log (by positivity)).neg
      rwa [neg_div, neg_neg] at h2
    have ht : Tendsto (fun t : ℝ => -Real.log (1 + Real.exp (-t))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have h1 : Tendsto (fun t : ℝ => 1 + Real.exp (-t)) atTop (𝓝 1) := by simpa using h0.const_add 1
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).neg
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hlog2_int_real ht
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hftc
  have hgeom : ∀ {x : ℝ}, 0 < x → ∑' n : ℕ, Real.exp (-(2 * ((n : ℝ) + 1)) * x) = g x := fun {x} hx => by
    have hlt : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpow : ∀ n : ℕ, Real.exp (-(2 * ((n : ℝ) + 1)) * x) = Real.exp (-2 * x) * (Real.exp (-2 * x)) ^ n := fun n => by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    simp_rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt]
    dsimp [g]; ring
  have hgeom_le : ∀ {x : ℝ}, 0 < x → g x ≤ 1 / (2 * x * (1 + x)) := fun {x} hx => by
    dsimp [g]
    have h1 : 1 - Real.exp (-2 * x) > 0 := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * x < 0)]
    have hexp_ge : 1 + 2 * x + 2 * x ^ 2 ≤ Real.exp (2 * x) := by
      have := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * x) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have hinv : Real.exp (-2 * x) / (1 - Real.exp (-2 * x)) = 1 / (Real.exp (2 * x) - 1) := by
      rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]; field_simp [(Real.exp_pos (2 * x)).ne']
    rw [hinv]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hF_lip : ∃ L : ℝ, ∀ x : ℝ, 0 ≤ x → ‖F x‖ ≤ L * x := by
    have hF0 : F 0 = 0 := by simp [F, K]; ring
    have hF1 : ContDiff ℝ 1 F := by
      have hk1 : ContDiff ℝ 1 k := hk.of_le (by norm_num)
      have hexp1 : ContDiff ℝ 1 (fun x : ℝ => (Real.exp (-x / 2) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.neg.div_const 2))
      dsimp [F, K]
      exact contDiff_const.sub (hexp1.mul (hk1.add (hk1.comp contDiff_neg)))
    have hF_bd : ∃ L : ℝ, ∀ x : ℝ, ‖deriv F x‖ ≤ L := by
      have hsupp_d : HasCompactSupport (deriv F) := by
        have hF_const : ∀ x, x ∉ tsupport K → F x = 2 * k 0 := fun x hx => by
          have : K x = 0 := image_eq_zero_of_notMem_tsupport hx
          simp [F, this]
        have hopen : IsOpen (tsupport K)ᶜ := (isClosed_tsupport K).isOpen_compl
        refine HasCompactSupport.of_support_subset_isCompact hKsupp.isCompact fun x hx => ?_
        by_contra hnot
        have hev : F =ᶠ[𝓝 x] fun _ => 2 * k 0 := by
          filter_upwards [hopen.mem_nhds hnot] with y hy; exact hF_const y hy
        exact hx (by rw [hev.deriv_eq, deriv_const])
      exact (hF1.continuous_deriv le_rfl).bounded_above_of_compact_support hsupp_d
    obtain ⟨L, hL⟩ := hF_bd
    refine ⟨max L 0, fun x hx => ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (fun t _ => (hF1.differentiable one_ne_zero t).hasDerivAt)
      ((hF1.continuous_deriv le_rfl).intervalIntegrable _ _)
    rw [hF0, sub_zero] at hftc
    rw [← hftc]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := max L 0)
      fun t _ => (hL t).trans (le_max_left _ _)).trans ?_
    rw [sub_zero, abs_of_nonneg hx, mul_comm]
  obtain ⟨L, hL⟩ := hF_lip
  obtain ⟨M0, hM0⟩ := hk.continuous.bounded_above_of_compact_support hsupp
  have hF_bd_all : ∀ x : ℝ, 0 < x → ‖F x‖ ≤ 2 * ‖k 0‖ + 2 * M0 := fun x hx => by
    dsimp only [F, K]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1 : ‖k x + k (-x)‖ ≤ 2 * M0 := (norm_add_le _ _).trans (by linarith [hM0 x, hM0 (-x)])
    simp only [Complex.norm_ofNat]
    nlinarith [norm_nonneg (k x + k (-x)), Real.exp_pos (-x / 2)]
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      fun x hx => by
        have : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hx])
        linarith
  have hFg_int : IntegrableOn (fun x : ℝ => ‖F x‖ * g x) (Ioi 0) := by
    have hcont : ContinuousOn (fun x : ℝ => ‖F x‖ * g x) (Ioi 0) :=
      hFc.norm.continuousOn.mul hg_cont
    have h01 : IntegrableOn (fun x : ℝ => ‖F x‖ * g x) (Ioc 0 1) := by
      refine (integrableOn_const (C := |L| / 2) measure_Ioc_lt_top.ne).mono'
        ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_))
      have hx0 : 0 < x := hx.1
      have hg_nn : 0 ≤ g x := div_nonneg (Real.exp_pos _).le (by linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * x < 0)])
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hg_nn)]
      calc ‖F x‖ * g x ≤ (L * x) * (1 / (2 * x * (1 + x))) :=
            mul_le_mul (hL x hx0.le) (hgeom_le hx0) hg_nn ((norm_nonneg _).trans (hL x hx0.le))
        _ = L / (2 * (1 + x)) := by field_simp [hx0.ne']
        _ ≤ |L| / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [le_abs_self L, abs_nonneg L]
    have h1i : IntegrableOn (fun x : ℝ => ‖F x‖ * g x) (Ioi 1) := by
      have hM_nn : 0 ≤ 2 * ‖k 0‖ + 2 * M0 := by linarith [norm_nonneg (k 0), (norm_nonneg (k 0)).trans (hM0 0)]
      refine ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos).const_mul ((2 * ‖k 0‖ + 2 * M0) / 2)).mono'
        ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
      have hx1 : 1 < x := hx
      have hx0 : 0 < x := by linarith
      have hg_nn : 0 ≤ g x := div_nonneg (Real.exp_pos _).le (by linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * x < 0)])
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hg_nn),
        Real.rpow_neg hx0.le, Real.rpow_two]
      calc ‖F x‖ * g x ≤ (2 * ‖k 0‖ + 2 * M0) * (1 / (2 * x * (1 + x))) :=
            mul_le_mul (hF_bd_all x hx0) (hgeom_le hx0) hg_nn hM_nn
        _ ≤ (2 * ‖k 0‖ + 2 * M0) / 2 * (x ^ 2)⁻¹ := by
            rw [show (2 * ‖k 0‖ + 2 * M0) / 2 * (x ^ 2)⁻¹ = (2 * ‖k 0‖ + 2 * M0) * (1 / (2 * x * x)) by field_simp]
            gcongr; nlinarith
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h01.union h1i
  have hE : ∀ n : ℕ, IntegrableOn (fun x : ℝ => (Real.exp (-(2 * ((n : ℝ) + 1)) * x) : ℂ)) (Ioi 0) :=
    fun n => (exp_neg_integrableOn_Ioi 0 (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))).ofReal
  have hGn : ∀ n : ℕ, IntegrableOn (fun x => (Real.exp (-(2 * ((n : ℝ) + 1)) * x) : ℂ) * F x) (Ioi 0) := fun n =>
    (hE n).mul_bdd (c := 2 * ‖k 0‖ + 2 * M0) hFc.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => hF_bd_all x hx))
  have hterm_g : ∀ n : ℕ, k 0 / ((n : ℂ) + 1) - ∫ u : ℝ, k u * (Real.exp (-(2 * (n : ℝ) + 5 / 2) * |u|) : ℂ) =
      ∫ x in Ioi (0 : ℝ), (Real.exp (-(2 * ((n : ℝ) + 1)) * x) : ℂ) * F x := fun n => by
    rw [hsym]
    have e : ∀ x : ℝ, (Real.exp (-(2 * ((n : ℝ) + 1)) * x) : ℂ) * F x =
        2 * k 0 * (Real.exp (-(2 * ((n : ℝ) + 1)) * x) : ℂ) - K x * (Real.exp (-(2 * (n : ℝ) + 5 / 2) * x) : ℂ) := fun x => by
      dsimp only [F]
      rw [show -(2 * (n : ℝ) + 5 / 2) * x = -(2 * ((n : ℝ) + 1)) * x + (-x / 2) by ring, Real.exp_add]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => e x),
      integral_sub ((hE n).const_mul _) (hKe _), integral_const_mul, integral_complex_ofReal,
      hexp_int _ (by positivity)]
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast; field_simp [hn1]
  have hsum_Gn : Summable fun n : ℕ => ∫ x in Ioi (0 : ℝ), ‖(Real.exp (-(2 * ((n : ℝ) + 1)) * x) : ℂ) * F x‖ := by
    refine summable_of_sum_range_le (c := ∫ x in Ioi (0 : ℝ), ‖F x‖ * g x)
      (fun n => integral_nonneg fun _ => norm_nonneg _) fun N => ?_
    rw [← integral_finsetSum _ fun n _ => (hGn n).norm]
    refine setIntegral_mono_on (integrable_finsetSum _ fun n _ => (hGn n).norm) hFg_int measurableSet_Ioi fun x hx => ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [← Finset.sum_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← hgeom hx]
    have hx' : 0 < x := hx
    have hsg : Summable fun n : ℕ => Real.exp (-(2 * ((n : ℝ) + 1)) * x) := by
      have hpow : (fun n : ℕ => Real.exp (-(2 * ((n : ℝ) + 1)) * x)) = fun n =>
          Real.exp (-2 * x) * (Real.exp (-2 * x)) ^ n := by
        ext n; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [hpow]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    exact hsg.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
  have hS_eq : ∑' n : ℕ, (k 0 / ((n : ℂ) + 1) - ∫ u : ℝ, k u * (Real.exp (-(2 * (n : ℝ) + 5 / 2) * |u|) : ℂ)) =
      ∫ x in Ioi (0 : ℝ), F x * (g x : ℂ) := by
    simp_rw [hterm_g]
    rw [integral_tsum_of_summable_integral_norm hGn hsum_Gn]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [tsum_mul_right, ← Complex.ofReal_tsum, hgeom hx, mul_comm]
  have hP1 : IntegrableOn (fun x : ℝ => ((Real.exp (-x) / (1 + Real.exp (-x)) : ℝ) : ℂ)) (Ioi 0) :=
    hlog2_int_real.ofReal
  have hP2 : IntegrableOn (fun x => F x * (g x : ℂ)) (Ioi 0) := by
    refine hFg_int.mono' ((hFc.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hg_cont)).aestronglyMeasurable
      measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
    have hg_nn : 0 ≤ g x := div_nonneg (Real.exp_pos _).le (by linarith [Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hx] : -2 * x < 0)])
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg_nn]
  have halg : ∀ x : ℝ, 0 < x →
      (K x - 2 * (Real.exp (-x / 2) : ℂ) * k 0) * (Real.exp (x / 2) : ℂ) / ((Real.exp x - Real.exp (-x) : ℝ) : ℂ) =
        -2 * k 0 * ((Real.exp (-x) / (1 + Real.exp (-x)) : ℝ) : ℂ) - F x * (g x : ℂ) +
        K x * (Real.exp (-(1 / 2) * x) : ℂ) := fun x hx => by
    set a := Real.exp (-x / 2)
    have ha0 : 0 < a := Real.exp_pos _
    have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have e0 : Real.exp (-x / 2) = a := rfl
    have e3 : Real.exp (-x) = a ^ 2 := by simp only [a]; rw [sq, ← Real.exp_add]; ring_nf
    have e1 : Real.exp (x / 2) = a⁻¹ := by simp only [a]; rw [← Real.exp_neg]; ring_nf
    have e2 : Real.exp x = (a ^ 2)⁻¹ := by rw [← e3, ← Real.exp_neg, neg_neg]
    have e4 : Real.exp (-2 * x) = a ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← e3, sq, ← Real.exp_add]; ring_nf
    have e5 : Real.exp (-(1 / 2) * x) = a := by simp only [a]; ring_nf
    dsimp only [F, g]
    rw [e0, e1, e2, e3, e4, e5]
    have hca : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    have hc4 : (1 - (a : ℂ) ^ 4) ≠ 0 := by
      exact_mod_cast (show (1 - a ^ 4 : ℝ) ≠ 0 by nlinarith [pow_lt_one₀ ha0.le ha1 (by norm_num : 4 ≠ 0)])
    have hc2 : (1 + (a : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + a ^ 2).ne'
    have hcd : (((a : ℂ) ^ 2)⁻¹ - (a : ℂ) ^ 2) ≠ 0 := by
      have ha2 : a ^ 2 < 1 := pow_lt_one₀ ha0.le ha1 (by norm_num)
      have hinv : 1 < (a ^ 2)⁻¹ := (one_lt_inv₀ (by positivity)).mpr ha2
      exact_mod_cast (show ((a ^ 2)⁻¹ - a ^ 2 : ℝ) ≠ 0 by linarith)
    push_cast; field_simp [hca, hc4, hc2, hcd]; ring
  have hJ : ∫ x in Ioi (0 : ℝ), (K x - 2 * (Real.exp (-x / 2) : ℂ) * k 0) * (Real.exp (x / 2) : ℂ) /
        ((Real.exp x - Real.exp (-x) : ℝ) : ℂ) =
      -2 * k 0 * (Real.log 2 : ℂ) - (∫ x in Ioi (0 : ℝ), F x * (g x : ℂ)) +
        ∫ x in Ioi (0 : ℝ), K x * (Real.exp (-(1 / 2) * x) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => halg x hx)]
    have hQ1 : IntegrableOn (fun x : ℝ => -2 * k 0 * ((Real.exp (-x) / (1 + Real.exp (-x)) : ℝ) : ℂ)) (Ioi 0) :=
      hP1.const_mul _
    have hQ2 : IntegrableOn (fun x : ℝ => -2 * k 0 * ((Real.exp (-x) / (1 + Real.exp (-x)) : ℝ) : ℂ) -
        F x * (g x : ℂ)) (Ioi 0) := hQ1.sub hP2
    rw [integral_add hQ2 (hKe (1 / 2)), integral_sub hQ1 hP2, integral_const_mul,
      integral_complex_ofReal, hlog2_int]
  rw [hS_eq, hsym (1 / 2), weilArchC, hJ]
  have hl : Real.log (4 * π) = 2 * Real.log 2 + Real.log π := by
    rw [Real.log_mul (by norm_num) pi_ne_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hl]; push_cast; ring

theorem weil_explicit_formula_complex {k : ℝ → ℂ} (hk : ContDiff ℝ 4 k) (hsupp : HasCompactSupport k) :
    (∑' ρ : ZetaZeros, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M k (ρ : ℂ)) =
      M k 0 + M k 1 - weilArchC k -
        ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
          (k (Real.log n) + k (-Real.log n)) := by
  let k_refl : ℝ → ℂ := fun u => k (-u)
  have hk4_refl : ContDiff ℝ 4 k_refl := hk.comp contDiff_neg
  have hsupp_refl : HasCompactSupport k_refl := hsupp.comp_homeomorph (Homeomorph.neg ℝ)
  have hM_refl_eq : ∀ t : ℝ, M k ((-1 : ℂ) - (t : ℂ) * I) = M k_refl ((2 : ℂ) + (t : ℂ) * I) := fun t => by
    have := M_refl k ((2 : ℂ) + (t : ℂ) * I)
    simpa [k_refl, show (1 : ℂ) - ((2 : ℂ) + (t : ℂ) * I) = (-1 : ℂ) - (t : ℂ) * I by ring] using this
  have hG_int : Integrable (fun t : ℝ =>
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv Complex.Gammaℝ ((2 : ℂ) + (t : ℂ) * I)) := by
    have h1 : Integrable (fun t : ℝ => M k ((2 : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((2 : ℂ) + (t : ℂ) * I)) := by
      simpa using integrable_M_logDeriv_Gammaℝ hk hsupp (σ := 2) (by norm_num) le_rfl
    have h2 : Integrable (fun t : ℝ => M k_refl ((2 : ℂ) + (t : ℂ) * I) * logDeriv Complex.Gammaℝ ((2 : ℂ) + (t : ℂ) * I)) := by
      simpa using integrable_M_logDeriv_Gammaℝ hk4_refl hsupp_refl (σ := 2) (by norm_num) le_rfl
    refine (h1.add h2).congr (Eventually.of_forall fun t => ?_)
    dsimp only [Pi.add_apply]; rw [hM_refl_eq]; ring
  have hζ_int := integrable_M_logDeriv_zeta hk hsupp
  have hΛ_eq : (fun t : ℝ =>
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I)) =
      fun t : ℝ =>
        (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
          logDeriv Complex.Gammaℝ ((2 : ℂ) + (t : ℂ) * I) +
        (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
          logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I) := by
    ext t; rw [logDeriv_completedZeta_eq_add (by simp)]; ring
  have hΛ_int : Integrable (fun t : ℝ =>
      (M k ((2 : ℂ) + (t : ℂ) * I) + M k ((-1 : ℂ) - (t : ℂ) * I)) *
        logDeriv completedRiemannZeta ((2 : ℂ) + (t : ℂ) * I)) :=
    hΛ_eq.symm ▸ hG_int.add hζ_int
  rw [explicit_formula_contour hk hsupp hΛ_int, hΛ_eq, integral_add hG_int hζ_int, mul_add,
    archimedean_integral hk hsupp, nonArchimedean_integral hk hsupp]
  ring

/- Section 7: Explicit Formula for Real Test Functions and Weil Positivity Criterion -/

open RiemannHypothesis (weilArchimedean weilNonArchimedean IsTestFunction)

def tildeC (g : ℝ → ℂ) : ℝ → ℂ := fun x => conj (g (-x))

def convC (f g : ℝ → ℂ) : ℝ → ℂ := f ⋆[ContinuousLinearMap.mul ℝ ℂ] tildeC g

lemma continuous_tildeC {g : ℝ → ℂ} (hg : Continuous g) : Continuous (tildeC g) :=
  Complex.continuous_conj.comp (hg.comp continuous_neg)

lemma hasCompactSupport_tildeC {g : ℝ → ℂ} (hgs : HasCompactSupport g) :
    HasCompactSupport (tildeC g) :=
  (hgs.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (g := conj) (map_zero _)

lemma contDiff_convC {f g : ℝ → ℂ} (hf : ContDiff ℝ 4 f) (hg : Continuous g)
    (hfs : HasCompactSupport f) : ContDiff ℝ 4 (convC f g) := by
  have := hfs.contDiff_convolution_left (n := 4) (L := ContinuousLinearMap.mul ℝ ℂ)
    (μ := volume) hf (continuous_tildeC hg).locallyIntegrable
  simpa [convC] using this

lemma hasCompactSupport_convC {f g : ℝ → ℂ} (hfs : HasCompactSupport f)
    (hgs : HasCompactSupport g) : HasCompactSupport (convC f g) :=
  hfs.convolution _ (hasCompactSupport_tildeC hgs)

lemma convC_ofReal (a b : ℝ → ℝ) (x : ℝ) :
    convC (fun t => (a t : ℂ)) (fun t => (b t : ℂ)) x =
      ((∫ t : ℝ, a t * b (t - x) : ℝ) : ℂ) := by
  unfold convC tildeC
  rw [convolution_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [ContinuousLinearMap.mul_apply', neg_sub]

lemma convC_ofReal_self (a : ℝ → ℝ) :
    convC (fun t => (a t : ℂ)) (fun t => (a t : ℂ)) =
      fun x => (((a ⋆ fun y => a (-y)) x : ℝ) : ℂ) := by
  ext x
  rw [convC_ofReal, convolution_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [neg_sub]

lemma M_convC {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) (s : ℂ) :
    M (convC f g) s = M f s * conj (M g (1 - conj s)) := by
  have hgt := continuous_tildeC hg
  have hgst := hasCompactSupport_tildeC hgs
  let F : ℝ × ℝ → ℂ := fun p => f p.2 * tildeC g (p.1 - p.2) * cexp ((s - 1 / 2) * (p.1 : ℂ))
  have hFc : Continuous F := by
    change Continuous fun p : ℝ × ℝ => f p.2 * tildeC g (p.1 - p.2) * cexp ((s - 1 / 2) * (p.1 : ℂ))
    fun_prop
  have hFs : HasCompactSupport F := by
    refine HasCompactSupport.intro ((hgst.isCompact.add hfs.isCompact).prod hfs.isCompact) ?_
    rintro ⟨x, t⟩ hxt
    by_cases ht : t ∈ tsupport f
    · have hxt' : x - t ∉ tsupport (tildeC g) := fun h =>
        hxt ⟨by simpa using Set.add_mem_add h ht, ht⟩
      simp [F, image_eq_zero_of_notMem_tsupport hxt']
    · simp [F, image_eq_zero_of_notMem_tsupport ht]
  have hFint : Integrable F (volume.prod volume) := hFc.integrable_of_hasCompactSupport hFs
  have hstep1 : M (convC f g) s = ∫ x : ℝ, ∫ t : ℝ, F (x, t) := by
    unfold M convC
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [convolution_def, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [F, ContinuousLinearMap.mul_apply']
  rw [hstep1, integral_integral_swap hFint]
  have hinner : ∀ t : ℝ, ∫ x : ℝ, F (x, t) =
      f t * cexp ((s - 1 / 2) * (t : ℂ)) * conj (M g (1 - conj s)) := fun t => by
    have hshift : ∫ x : ℝ, F (x, t) =
        ∫ u : ℝ, f t * conj (g u) * cexp ((s - 1 / 2) * ((t - u : ℝ) : ℂ)) := by
      have hsub := integral_sub_left_eq_self
        (fun u : ℝ => f t * conj (g u) * cexp ((s - 1 / 2) * ((t - u : ℝ) : ℂ))) volume t
      rw [← hsub]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [F, tildeC, sub_sub_cancel, neg_sub]
    rw [hshift]
    have hfac : (fun u : ℝ => f t * conj (g u) * cexp ((s - 1 / 2) * ((t - u : ℝ) : ℂ))) =
        fun u => (f t * cexp ((s - 1 / 2) * (t : ℂ))) *
          conj (g u * cexp (((1 - conj s) - 1 / 2) * (u : ℂ))) := by
      ext u
      rw [map_mul, ← Complex.exp_conj]
      have harg : conj (((1 - conj s) - 1 / 2) * (u : ℂ)) = -(s - 1 / 2) * (u : ℂ) := by
        simp only [map_mul, map_sub, map_one, map_div₀, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
        ring
      rw [harg, show f t * cexp ((s - 1 / 2) * (t : ℂ)) * (conj (g u) * cexp (-(s - 1 / 2) * (u : ℂ))) =
        f t * conj (g u) * (cexp ((s - 1 / 2) * (t : ℂ)) * cexp (-(s - 1 / 2) * (u : ℂ))) by ring,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfac, integral_const_mul, integral_conj, M]
  simp_rw [hinner, integral_mul_const, M]

lemma M_ofReal_conj (a : ℝ → ℝ) (s : ℂ) :
    conj (M (fun x => (a x : ℂ)) (1 - conj s)) = M (fun x => (a x : ℂ)) (1 - s) := by
  rw [M, M, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_sub, map_one, map_div₀, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]

lemma M_zero_eq (f : ℝ → ℂ) : M f 0 = ∫ x : ℝ, f x * (Real.exp (-x / 2) : ℂ) := by
  unfold M; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only; rw [Complex.ofReal_exp]; congr 2; push_cast; ring

lemma M_one_eq (f : ℝ → ℂ) : M f 1 = ∫ x : ℝ, f x * (Real.exp (x / 2) : ℂ) := by
  unfold M; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only; rw [Complex.ofReal_exp]; congr 2; push_cast; ring

lemma M_zero_ofReal (g : ℝ → ℝ) :
    M (fun x => (g x : ℂ)) 0 = ((∫ x : ℝ, g x * Real.exp (-x / 2) : ℝ) : ℂ) := by
  rw [M_zero_eq, ← integral_complex_ofReal]; simp

lemma M_one_ofReal (g : ℝ → ℝ) :
    M (fun x => (g x : ℂ)) 1 = ((∫ x : ℝ, g x * Real.exp (x / 2) : ℝ) : ℂ) := by
  rw [M_one_eq, ← integral_complex_ofReal]; simp

lemma weilArchC_ofReal (G : ℝ → ℝ) :
    weilArchC (fun x => (G x : ℂ)) = (weilArchimedean G : ℂ) := by
  unfold weilArchC weilArchimedean
  have hi : (∫ x in Ioi (0 : ℝ), ((G x : ℂ) + (G (-x) : ℂ) - 2 * (Real.exp (-x / 2) : ℂ) * (G 0 : ℂ)) *
      (Real.exp (x / 2) : ℂ) / ((Real.exp x - Real.exp (-x) : ℝ) : ℂ)) =
      ∫ x in Ioi (0 : ℝ), (((G x + G (-x) - 2 * Real.exp (-x / 2) * G 0) * Real.exp (x / 2) /
        (Real.exp x - Real.exp (-x)) : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by push_cast; ring
  dsimp only
  rw [hi, integral_complex_ofReal]
  push_cast; ring

lemma weil_explicit_formula_real {G : ℝ → ℝ} (hG4 : ContDiff ℝ 4 (fun x => (G x : ℂ)))
    (hGsupp : HasCompactSupport (fun x => (G x : ℂ))) :
    (∑' ρ : ZetaZeros, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
        M (fun x => (G x : ℂ)) (ρ : ℂ)) =
      (((∫ x, G x * Real.exp (-x / 2)) + (∫ x, G x * Real.exp (x / 2)) -
        (weilArchimedean G + ∑' p : Nat.Primes, weilNonArchimedean p G) : ℝ) : ℂ) := by
  have hGr : HasCompactSupport G := by
    simpa [Function.comp_def] using hGsupp.comp_left (g := Complex.re) Complex.zero_re
  rw [weil_explicit_formula_complex hG4 hGsupp, M_zero_ofReal, M_one_ofReal, weilArchC_ofReal]
  have hna : (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      ((G (Real.log n) : ℂ) + (G (-Real.log n) : ℂ))) =
      ((∑' p : Nat.Primes, weilNonArchimedean p G : ℝ) : ℂ) := by
    rw [← vonMangoldt_sum_eq_weilNonArchimedean hGr, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_; push_cast; ring
  rw [hna]; push_cast; ring

theorem explicit_formula :
    ∀ (g : C_c(ℝ, ℝ)), ContDiff ℝ ∞ g → IsTestFunction g →
      let F (z : ℂ) := ∫ x : ℝ, (g x : ℂ) * Complex.exp ((z - (1 / 2 : ℝ)) * (x : ℂ))
      weilArchimedean (g ⋆ fun x ↦ g (-x)) +
        ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) =
        -(∑' z : {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0},
          (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ) * (F z * F (1 - (z : ℂ))).re) := by
  intro g hg ht
  dsimp only
  let gc : ℝ → ℂ := fun x => (g x : ℂ)
  have hgc4 : ContDiff ℝ 4 gc := (Complex.ofRealCLM.contDiff.comp hg).of_le (WithTop.coe_le_coe.2 le_top)
  have hgcs : HasCompactSupport gc := g.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
  have hG4 : ContDiff ℝ 4 (fun x => (((g ⋆ fun y => g (-y)) x : ℝ) : ℂ)) := by
    rw [← convC_ofReal_self g]; exact contDiff_convC hgc4 hgc4.continuous hgcs
  have hGsupp : HasCompactSupport (fun x => (((g ⋆ fun y => g (-y)) x : ℝ) : ℂ)) := by
    rw [← convC_ofReal_self g]; exact hasCompactSupport_convC hgcs hgcs
  have hM_conv : ∀ s : ℂ, M (fun x => (((g ⋆ fun y => g (-y)) x : ℝ) : ℂ)) s =
      M gc s * M gc (1 - s) := fun s => by
    rw [← convC_ofReal_self g, M_convC hgc4.continuous hgc4.continuous hgcs hgcs, M_ofReal_conj]
  have hM0 : M gc 0 = 0 := by rw [M_zero_ofReal, ht.2, ofReal_zero]
  have hM1 : M gc 1 = 0 := by rw [M_one_ofReal, ht.1, ofReal_zero]
  have hG0 : (∫ x, (g ⋆ fun y => g (-y)) x * Real.exp (-x / 2)) = 0 := by
    have := hM_conv 0; rw [M_zero_ofReal, hM0, zero_mul, ofReal_eq_zero] at this; exact this
  have hG1 : (∫ x, (g ⋆ fun y => g (-y)) x * Real.exp (x / 2)) = 0 := by
    have := hM_conv 1; rw [M_one_ofReal, hM1, zero_mul, ofReal_eq_zero] at this; exact this
  have hef := weil_explicit_formula_real hG4 hGsupp
  rw [hG0, hG1, add_zero, zero_sub] at hef
  have hsum := summable_zero_sum hG4 hGsupp
  have hre := congrArg Complex.re hef
  rw [Complex.re_tsum hsum, Complex.ofReal_re] at hre
  have hF_eq : ∀ z : ℂ, (∫ x : ℝ, (g x : ℂ) * cexp ((z - ((1 / 2 : ℝ) : ℂ)) * (x : ℂ))) = M gc z := fun z => by
    unfold M gc; push_cast; rfl
  have htsum_eq : (∑' ρ : ZetaZeros,
      ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
        M (fun x => (((g ⋆ fun y => g (-y)) x : ℝ) : ℂ)) (ρ : ℂ)).re) =
      ∑' z : {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0},
        (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ) *
          ((∫ x : ℝ, (g x : ℂ) * cexp ((z - ((1 / 2 : ℝ) : ℂ)) * (x : ℂ))) *
            (∫ x : ℝ, (g x : ℂ) * cexp ((1 - (z : ℂ) - ((1 / 2 : ℝ) : ℂ)) * (x : ℂ)))).re := by
    refine tsum_congr fun ρ => ?_
    rw [hM_conv, hF_eq, hF_eq]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  rw [htsum_eq] at hre
  linarith

theorem weil_mp :
    RiemannHypothesis →
      ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
        weilArchimedean (g ⋆ fun x ↦ g (-x)) +
          ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0 := by
  intro hRH g hg ht
  rw [explicit_formula g hg ht, neg_nonpos]
  refine tsum_nonneg fun z => ?_
  have hntriv : ¬∃ n : ℕ, (z : ℂ) = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, hn⟩
    have := congrArg re hn; norm_num [Complex.mul_re] at this
    linarith [z.2.1, Nat.cast_nonneg (α := ℝ) n]
  have hne1 : (z : ℂ) ≠ 1 := fun h => by
    have := congrArg re h; simp at this; linarith [z.2.2.1]
  have hz := hRH z z.2.2.2 hntriv hne1
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  dsimp only
  have hrefl : (∫ x : ℝ, (g x : ℂ) * cexp ((1 - (z : ℂ) - ((1 / 2 : ℝ) : ℂ)) * (x : ℂ))) =
      conj (∫ x : ℝ, (g x : ℂ) * cexp (((z : ℂ) - ((1 / 2 : ℝ) : ℂ)) * (x : ℂ))) := by
    have hshift : 1 - (z : ℂ) - ((1 / 2 : ℝ) : ℂ) = conj ((z : ℂ) - ((1 / 2 : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp [hz]; norm_num
    rw [hshift, ← integral_conj]
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  rw [hrefl, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/- Symmetry, countability, local finiteness of ZetaZeros -/

lemma hasDerivAt_conj_conj {g : ℂ → ℂ} {d z₀ : ℂ} (h : HasDerivAt g d (conj z₀)) :
    HasDerivAt (fun z => conj (g (conj z))) (conj d) z₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  have hcont : Tendsto (fun z : ℂ => conj z) (𝓝[≠] z₀) (𝓝[≠] (conj z₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz => by
        intro he; exact hz (by simpa using congrArg conj he)⟩
  refine (Complex.continuous_conj.continuousAt.tendsto.comp (h.comp hcont)).congr fun z => ?_
  simp [slope_def_field]

lemma Xi_conj (s : ℂ) : Xi (conj s) = conj (Xi s) := by
  let f : ℂ → ℂ := fun z => conj (Xi (conj z))
  have hf_diff : Differentiable ℂ f := fun z =>
    (hasDerivAt_conj_conj (differentiable_Xi (conj z)).hasDerivAt).differentiableAt
  have hreal : ∀ x : ℝ, 2 < x → f (x : ℂ) = Xi (x : ℂ) := fun x hx => by
    have hζ : riemannZeta (x : ℂ) = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ x : ℝ) : ℂ) := by
      rw [zeta_eq_tsum_one_div_nat_cpow (by simp; linarith), Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      rw [ofReal_div, ofReal_one, ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast]
    have hΓ : Complex.Gammaℝ (x : ℂ) = ((π ^ (-x / 2) * Real.Gamma (x / 2) : ℝ) : ℂ) := by
      rw [Complex.Gammaℝ_def, ofReal_mul,
        show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
        show -(x : ℂ) / 2 = ((-x / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.Gamma_ofReal, ofReal_cpow pi_pos.le]
    have hXi_real : Xi (x : ℂ) = (((x * (x - 1) * (π ^ (-x / 2) * Real.Gamma (x / 2)) *
        ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ x : ℝ) : ℂ)) := by
      rw [Xi_eq_zeta (by simp; linarith) (fun h => by have := congrArg re h; simp at this; linarith),
        hζ, hΓ]
      push_cast; ring
    dsimp only [f]
    rw [Complex.conj_ofReal, hXi_real, Complex.conj_ofReal]
  have hfreq : ∃ᶠ z in 𝓝[≠] (3 : ℂ), f z = Xi z := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨((3 + δ : ℝ) : ℂ), ?_, hreal (3 + δ) (by linarith), ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show ((3 + δ : ℝ) : ℂ) - 3 = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      linarith [min_le_left (ε / 2) (1 / 2)]
    · intro h; have := congrArg re h; simp at this; linarith
  have heq : EqOn f Xi univ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (fun z _ => hf_diff.analyticAt z) (analyticOnNhd_Xi univ) isPreconnected_univ (mem_univ 3) hfreq
  have := congrArg conj (heq (mem_univ s))
  simpa [f] using this

lemma zetaZeros_reflect (ρ : ZetaZeros) :
    0 < (1 - conj (ρ : ℂ)).re ∧ (1 - conj (ρ : ℂ)).re < 1 ∧ riemannZeta (1 - conj (ρ : ℂ)) = 0 := by
  rw [← Xi_eq_zero_iff, Xi_one_sub, Xi_conj, (Xi_eq_zero_iff (ρ : ℂ)).mpr ρ.2, map_zero]

lemma analyticOrderNatAt_Xi_one_sub (s : ℂ) :
    analyticOrderNatAt Xi (1 - s) = analyticOrderNatAt Xi s := by
  have hnt := analyticOrderAt_Xi_ne_top s
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
  obtain ⟨g, hgan, hgne, hfac⟩ := (differentiable_Xi.analyticAt s).analyticOrderAt_eq_natCast.mp hn.symm
  have hsub_an : AnalyticAt ℂ (fun z : ℂ => 1 - z) (1 - s) := analyticAt_const.sub analyticAt_id
  have hgan' : AnalyticAt ℂ g (1 - (1 - s)) := by simpa using hgan
  have hg'_an : AnalyticAt ℂ (fun z : ℂ => (-1 : ℂ) ^ n * g (1 - z)) (1 - s) :=
    analyticAt_const.mul (hgan'.comp hsub_an)
  have hg'_ne : (-1 : ℂ) ^ n * g (1 - (1 - s)) ≠ 0 := by
    rw [sub_sub_cancel]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hgne
  have hfac' : ∀ᶠ z in 𝓝 (1 - s), Xi z = (z - (1 - s)) ^ n * ((-1 : ℂ) ^ n * g (1 - z)) := by
    have hcont : Tendsto (fun z : ℂ => 1 - z) (𝓝 (1 - s)) (𝓝 s) := by
      have h : ContinuousAt (fun z : ℂ => 1 - z) (1 - s) := continuousAt_const.sub continuousAt_id
      simpa using h.tendsto
    filter_upwards [hcont.eventually hfac] with z hz
    rw [← Xi_one_sub z, hz, smul_eq_mul, ← mul_assoc, ← mul_pow]; congr 2; ring
  have hn' := (differentiable_Xi.analyticAt (1 - s)).analyticOrderAt_eq_natCast.mpr ⟨_, hg'_an, hg'_ne, hfac'⟩
  unfold analyticOrderNatAt; rw [hn', ← hn]

lemma analyticOrderNatAt_Xi_conj (s : ℂ) :
    analyticOrderNatAt Xi (conj s) = analyticOrderNatAt Xi s := by
  have hnt := analyticOrderAt_Xi_ne_top s
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
  obtain ⟨g, hgan, hgne, hfac⟩ := (differentiable_Xi.analyticAt s).analyticOrderAt_eq_natCast.mp hn.symm
  obtain ⟨r, hr, hdiff⟩ := Metric.eventually_nhds_iff.mp hgan.eventually_analyticAt
  let g' : ℂ → ℂ := fun z => conj (g (conj z))
  have hg'_an : AnalyticAt ℂ g' (conj s) := by
    refine DifferentiableOn.analyticAt (s := Metric.ball (conj s) r) (fun z hz => ?_) (Metric.ball_mem_nhds _ hr)
    have hcz : dist (conj z) s < r := by
      rw [Metric.mem_ball] at hz; rw [← Complex.dist_conj_conj, Complex.conj_conj]; exact hz
    exact (hasDerivAt_conj_conj (hdiff hcz).differentiableAt.hasDerivAt).differentiableAt.differentiableWithinAt
  have hg'_ne : g' (conj s) ≠ 0 := by simp [g', hgne]
  have hfac' : ∀ᶠ z in 𝓝 (conj s), Xi z = (z - conj s) ^ n * g' z := by
    have hcont : Tendsto (fun z : ℂ => conj z) (𝓝 (conj s)) (𝓝 s) := by
      have h := (Complex.continuous_conj.continuousAt (x := conj s)).tendsto
      simpa [Complex.conj_conj] using h
    filter_upwards [hcont.eventually hfac] with z hz
    have h2 := congrArg conj hz
    rw [← Xi_conj, Complex.conj_conj, smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj] at h2
    exact h2
  have hn' := (differentiable_Xi.analyticAt (conj s)).analyticOrderAt_eq_natCast.mpr ⟨g', hg'_an, hg'_ne, hfac'⟩
  unfold analyticOrderNatAt; rw [hn', ← hn]

lemma analyticOrderNatAt_riemannZeta_reflect (ρ : ZetaZeros) :
    analyticOrderNatAt riemannZeta (1 - conj (ρ : ℂ)) = analyticOrderNatAt riemannZeta (ρ : ℂ) := by
  have hr := zetaZeros_reflect ρ
  rw [← analyticOrderNatAt_Xi_eq hr.1 hr.2.1, ← analyticOrderNatAt_Xi_eq ρ.2.1 ρ.2.2.1,
    analyticOrderNatAt_Xi_one_sub, analyticOrderNatAt_Xi_conj]

lemma analyticOrderNatAt_riemannZeta_pos (ρ : ZetaZeros) :
    0 < analyticOrderNatAt riemannZeta (ρ : ℂ) := by
  rw [← analyticOrderNatAt_Xi_eq ρ.2.1 ρ.2.2.1, Nat.pos_iff_ne_zero,
    ne_eq, analyticOrderNatAt_Xi_eq_zero_iff, not_not]
  exact (Xi_eq_zero_iff (ρ : ℂ)).mpr ρ.2

lemma zetaZeros_strip_finite (a b : ℝ) :
    {ρ : ZetaZeros | a ≤ (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ b}.Finite := by
  let R : ℝ := max |a| |b| + 2
  have hfin := (MeromorphicOn.divisor Xi (Metric.closedBall (0 : ℂ) R)).finiteSupport
    (isCompact_closedBall 0 R)
  refine (hfin.preimage Subtype.val_injective.injOn).subset fun ρ hρ => ?_
  rw [Set.mem_preimage, Function.mem_support, divisor_Xi_ne_zero_iff]
  refine ⟨?_, (Xi_eq_zero_iff (ρ : ℂ)).mpr ρ.2⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre : |(ρ : ℂ).re| ≤ 1 := abs_le.mpr ⟨by linarith [ρ.2.1], ρ.2.2.1.le⟩
  have him : |(ρ : ℂ).im| ≤ max |a| |b| :=
    abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hρ.1],
      by linarith [le_abs_self b, le_max_right |a| |b|, hρ.2]⟩
  calc ‖(ρ : ℂ)‖ ≤ |(ρ : ℂ).re| + |(ρ : ℂ).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ R := by linarith

instance : Countable ZetaZeros := by
  have hcov : (univ : Set ZetaZeros) = ⋃ n : ℤ, {ρ : ZetaZeros | (n : ℝ) ≤ (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ n + 1} := by
    ext ρ; simp only [mem_univ, mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨⌊(ρ : ℂ).im⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hct : (univ : Set ZetaZeros).Countable := by
    rw [hcov]; exact countable_iUnion fun n => (zetaZeros_strip_finite n (n + 1)).countable
  exact countable_univ_iff.mp hct

lemma zetaZeros_loc_finite (s₁ : ℂ) :
    {ρ : ZetaZeros | ‖((ρ : ℂ) - 1 / 2) - s₁‖ < 1}.Finite := by
  refine (zetaZeros_strip_finite (s₁.im - 1) (s₁.im + 1)).subset fun ρ hρ => ?_
  simp only [Set.mem_ofPred_eq] at hρ ⊢
  have h1 : |(((ρ : ℂ) - 1 / 2) - s₁).im| < 1 :=
    (Complex.abs_im_le_norm _).trans_lt hρ
  simp only [sub_im, one_div, inv_im, im_ofNat, normSq_ofNat] at h1
  rw [abs_lt] at h1; constructor <;> linarith

/- Hermitian form W and translation estimates -/

def tr (t : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := fun u => f (u - t)

lemma M_tr (t : ℝ) (f : ℝ → ℂ) (s : ℂ) :
    M (tr t f) s = cexp ((s - 1 / 2) * (t : ℂ)) * M f s := by
  unfold M tr
  rw [← integral_const_mul, ← integral_sub_right_eq_self
    (fun v : ℝ => cexp ((s - 1 / 2) * (t : ℂ)) * (f v * cexp ((s - 1 / 2) * (v : ℂ)))) t]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

lemma M_add_mul {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) (c s : ℂ) :
    M (fun u => f u + c * g u) s = M f s + c * M g s := by
  unfold M
  rw [← integral_const_mul, ← integral_add (integrable_M_integrand hf hfs s)
    ((integrable_M_integrand hg hgs s).const_mul c)]
  refine integral_congr_ae (Eventually.of_forall fun u => by ring)

def Wterm (f g : ℝ → ℂ) (ρ : ZetaZeros) : ℂ :=
  (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M f (ρ : ℂ) * conj (M g (1 - conj (ρ : ℂ)))

def W (f g : ℝ → ℂ) : ℂ := ∑' ρ : ZetaZeros, Wterm f g ρ

lemma summable_Wterm {f g : ℝ → ℂ} (hf : ContDiff ℝ 4 f) (hg : Continuous g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    Summable (Wterm f g) := by
  have h := summable_zero_sum (contDiff_convC hf hg hfs) (hasCompactSupport_convC hfs hgs)
  refine h.congr fun ρ => ?_
  rw [Wterm, M_convC hf.continuous hg hfs hgs, mul_assoc]

lemma W_eq_zero_sum {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    W f g = ∑' ρ : ZetaZeros, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M (convC f g) (ρ : ℂ) := by
  unfold W Wterm
  refine tsum_congr fun ρ => by rw [M_convC hf hg hfs hgs, mul_assoc]

lemma W_conj_symm (f g : ℝ → ℂ) : W g f = conj (W f g) := by
  let σ : ZetaZeros ≃ ZetaZeros :=
    ⟨fun ρ => ⟨1 - conj (ρ : ℂ), zetaZeros_reflect ρ⟩,
     fun ρ => ⟨1 - conj (ρ : ℂ), zetaZeros_reflect ρ⟩,
     fun ρ => Subtype.ext (by simp),
     fun ρ => Subtype.ext (by simp)⟩
  unfold W
  rw [Complex.conj_tsum, ← σ.tsum_eq]
  refine tsum_congr fun ρ => ?_
  simp only [Wterm, σ, Equiv.coe_fn_mk, map_mul, Complex.conj_natCast,
    Complex.conj_conj, map_sub, map_one, sub_sub_cancel, analyticOrderNatAt_riemannZeta_reflect]
  ring

lemma W_add_mul {f g : ℝ → ℂ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) (c : ℂ) :
    W (fun u => f u + c * g u) (fun u => f u + c * g u) =
      W f f + conj c * W f g + c * W g f + c * conj c * W g g := by
  have hpt : ∀ ρ : ZetaZeros,
      Wterm (fun u => f u + c * g u) (fun u => f u + c * g u) ρ =
        Wterm f f ρ + conj c * Wterm f g ρ + c * Wterm g f ρ + c * conj c * Wterm g g ρ := fun ρ => by
    unfold Wterm
    rw [M_add_mul hf.continuous hg.continuous hfs hgs, M_add_mul hf.continuous hg.continuous hfs hgs]
    simp only [map_add, map_mul]; ring
  have s1 := summable_Wterm hf hf.continuous hfs hfs
  have s2 := (summable_Wterm hf hg.continuous hfs hgs).mul_left (conj c)
  have s3 := (summable_Wterm hg hf.continuous hgs hfs).mul_left c
  have s4 := (summable_Wterm hg hg.continuous hgs hgs).mul_left (c * conj c)
  unfold W
  rw [tsum_congr hpt, Summable.tsum_add ((s1.add s2).add s3) s4,
    Summable.tsum_add (s1.add s2) s3, Summable.tsum_add s1 s2,
    tsum_mul_left, tsum_mul_left, tsum_mul_left]

lemma W_tr_self (φ : ℝ → ℂ) (t : ℝ) : W (tr t φ) (tr t φ) = W φ φ := by
  unfold W Wterm
  refine tsum_congr fun ρ => ?_
  rw [M_tr, M_tr, map_mul, ← Complex.exp_conj]
  have he : cexp (((ρ : ℂ) - 1 / 2) * (t : ℂ)) *
      cexp (conj ((1 - conj (ρ : ℂ) - 1 / 2) * (t : ℂ))) = 1 := by
    rw [← Complex.exp_add]
    simp only [map_mul, map_sub, map_one, map_div₀, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
    rw [show ((ρ : ℂ) - 1 / 2) * (t : ℂ) + (1 - (ρ : ℂ) - 1 / 2) * (t : ℂ) = 0 by ring, Complex.exp_zero]
  rw [show (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) *
      (cexp (((ρ : ℂ) - 1 / 2) * (t : ℂ)) * M φ (ρ : ℂ)) *
      (cexp (conj ((1 - conj (ρ : ℂ) - 1 / 2) * (t : ℂ))) * conj (M φ (1 - conj (ρ : ℂ)))) =
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * M φ (ρ : ℂ) * conj (M φ (1 - conj (ρ : ℂ))) *
      (cexp (((ρ : ℂ) - 1 / 2) * (t : ℂ)) * cexp (conj ((1 - conj (ρ : ℂ) - 1 / 2) * (t : ℂ)))) by ring,
    he, mul_one]

lemma W_real_im {a b : ℝ → ℝ} (ha : ContDiff ℝ 4 a) (hb : ContDiff ℝ 4 b)
    (has : HasCompactSupport a) (hbs : HasCompactSupport b) :
    (W (fun x => (a x : ℂ)) (fun x => (b x : ℂ))).im = 0 := by
  have hA : ContDiff ℝ 4 (fun x => (a x : ℂ)) := Complex.ofRealCLM.contDiff.comp ha
  have hB : ContDiff ℝ 4 (fun x => (b x : ℂ)) := Complex.ofRealCLM.contDiff.comp hb
  have hAs : HasCompactSupport (fun x => (a x : ℂ)) := has.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
  have hBs : HasCompactSupport (fun x => (b x : ℂ)) := hbs.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
  have h4 := contDiff_convC hA hB.continuous hAs
  have hcs := hasCompactSupport_convC hAs hBs
  rw [W_eq_zero_sum hA.continuous hB.continuous hAs hBs]
  have he : convC (fun x => (a x : ℂ)) (fun x => (b x : ℂ)) =
      fun x => ((∫ t : ℝ, a t * b (t - x) : ℝ) : ℂ) := funext (convC_ofReal a b)
  rw [he] at h4 hcs ⊢
  rw [weil_explicit_formula_real h4 hcs, Complex.ofReal_im]

lemma hermitian_norm_le {w b : ℂ}
    (h : ∀ c : ℂ, 0 ≤ (w + conj c * b + c * conj b + c * conj c * w).re) : ‖b‖ ≤ w.re := by
  by_cases hb : b = 0
  · simpa [hb] using h 0
  have hn : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  set c : ℂ := -(b / ‖b‖)
  have hc : conj c = -(conj b / ‖b‖) := by simp [c]
  have e1 : conj c * b = -(‖b‖ : ℂ) := by
    rw [hc, neg_mul, div_mul_eq_mul_div, Complex.conj_mul']; field_simp [hn]
  have e2 : c * conj b = -(‖b‖ : ℂ) := by
    simp only [c, neg_mul, div_mul_eq_mul_div, Complex.mul_conj']; field_simp [hn]
  have e3 : c * conj c = 1 := by
    rw [hc]; simp only [c, neg_mul_neg, div_mul_div_comm, Complex.mul_conj']; field_simp [hn]
  have := h c
  rw [e1, e2, e3, one_mul] at this
  simp only [add_re, neg_re, ofReal_re] at this
  linarith

lemma pos_complex_of_real
    (hpos : ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
      weilArchimedean (g ⋆ fun x ↦ g (-x)) +
        ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (h0 : M f 0 = 0) (h1 : M f 1 = 0) : 0 ≤ (W f f).re := by
  let a : ℝ → ℝ := fun x => (f x).re
  let b : ℝ → ℝ := fun x => (f x).im
  have ha : ContDiff ℝ ∞ a := Complex.reCLM.contDiff.comp hf
  have hb : ContDiff ℝ ∞ b := Complex.imCLM.contDiff.comp hf
  have has : HasCompactSupport a := hfc.comp_left (g := Complex.re) Complex.zero_re
  have hbs : HasCompactSupport b := hfc.comp_left (g := Complex.im) Complex.zero_im
  have htest : ∀ (r : ℝ → ℝ), (∀ x, r x = (f x).re) ∨ (∀ x, r x = (f x).im) → IsTestFunction r := by
    have i0 : Integrable (fun x : ℝ => f x * (Real.exp (-x / 2) : ℂ)) :=
      (hf.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hfc.mul_right
    have i1 : Integrable (fun x : ℝ => f x * (Real.exp (x / 2) : ℂ)) :=
      (hf.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hfc.mul_right
    rw [M_zero_eq] at h0; rw [M_one_eq] at h1
    intro r hr
    rcases hr with hre | him
    · refine ⟨?_, ?_⟩
      · have h := integral_re i1; rw [h1] at h
        simp only [RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.zero_re] at h
        simpa only [hre] using h
      · have h := integral_re i0; rw [h0] at h
        simp only [RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.zero_re] at h
        simpa only [hre] using h
    · refine ⟨?_, ?_⟩
      · have h := integral_im i1; rw [h1] at h
        simp only [RCLike.im_to_complex, Complex.im_mul_ofReal, Complex.zero_im] at h
        simpa only [him] using h
      · have h := integral_im i0; rw [h0] at h
        simp only [RCLike.im_to_complex, Complex.im_mul_ofReal, Complex.zero_im] at h
        simpa only [him] using h
  have hreal_pos : ∀ (r : ℝ → ℝ), ContDiff ℝ ∞ r → HasCompactSupport r → IsTestFunction r →
      0 ≤ (W (fun x => (r x : ℂ)) (fun x => (r x : ℂ))).re := fun r hr hrs hrt => by
    let rc : C_c(ℝ, ℝ) := ⟨⟨r, hr.continuous⟩, hrs⟩
    have hEF := explicit_formula rc hr hrt
    have hle := hpos rc hr hrt
    have hre_eq : (W (fun x => (r x : ℂ)) (fun x => (r x : ℂ))).re =
        -(weilArchimedean (rc ⋆ fun x => rc (-x)) +
          ∑' p : Nat.Primes, weilNonArchimedean p (rc ⋆ fun x => rc (-x))) := by
      have hrc4 : ContDiff ℝ 4 (fun x => (r x : ℂ)) :=
        (Complex.ofRealCLM.contDiff.comp hr).of_le (WithTop.coe_le_coe.2 le_top)
      have hrcs : HasCompactSupport (fun x => (r x : ℂ)) := hrs.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
      rw [hEF, neg_neg, W, Complex.re_tsum (summable_Wterm hrc4 hrc4.continuous hrcs hrcs)]
      refine tsum_congr fun ρ => ?_
      rw [Wterm, M_ofReal_conj]
      have hF : ∀ z : ℂ, M (fun x => (r x : ℂ)) z =
          ∫ x : ℝ, (rc x : ℂ) * cexp ((z - ((1 / 2 : ℝ) : ℂ)) * (x : ℂ)) := fun z => by
        unfold M rc; push_cast; rfl
      rw [mul_assoc, hF, hF]
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    rw [hre_eq]; linarith
  have hsplit : f = fun u => (a u : ℂ) + I * (b u : ℂ) := by
    ext u; simp only [a, b]; rw [mul_comm]; exact (Complex.re_add_im (f u)).symm
  have hW : W f f = W (fun x => (a x : ℂ)) (fun x => (a x : ℂ)) +
      W (fun x => (b x : ℂ)) (fun x => (b x : ℂ)) := by
    have ha4 : ContDiff ℝ 4 (fun x => (a x : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp ha).of_le (WithTop.coe_le_coe.2 le_top)
    have hb4 : ContDiff ℝ 4 (fun x => (b x : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp hb).of_le (WithTop.coe_le_coe.2 le_top)
    have hasc : HasCompactSupport (fun x => (a x : ℂ)) := has.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
    have hbsc : HasCompactSupport (fun x => (b x : ℂ)) := hbs.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
    rw [hsplit, W_add_mul ha4 hb4 hasc hbsc I, W_conj_symm (fun x => (a x : ℂ)) (fun x => (b x : ℂ))]
    have him := W_real_im (ha.of_le (WithTop.coe_le_coe.2 le_top))
      (hb.of_le (WithTop.coe_le_coe.2 le_top)) has hbs
    have hw : conj (W (fun x => (a x : ℂ)) (fun x => (b x : ℂ))) =
        W (fun x => (a x : ℂ)) (fun x => (b x : ℂ)) := Complex.conj_eq_iff_im.mpr him
    rw [hw, Complex.conj_I, show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg]]; ring
  rw [hW, Complex.add_re]
  exact add_nonneg (hreal_pos a ha has (htest a (Or.inl fun _ => rfl)))
    (hreal_pos b hb hbs (htest b (Or.inr fun _ => rfl)))

/- Laplace transform uniqueness for bounded exponential sums -/

lemma laplace_differentiableAt {Φ : ℝ → ℂ} {B : ℝ} (hΦ : Continuous Φ)
    (hB : ∀ t : ℝ, 0 ≤ t → ‖Φ t‖ ≤ B) {s₁ : ℂ} (hs₁ : 0 < s₁.re) :
    DifferentiableAt ℂ (fun s => ∫ t in Ioi (0 : ℝ), Φ t * cexp (-s * (t : ℂ))) s₁ := by
  have hB0 : 0 ≤ B := (norm_nonneg (Φ 0)).trans (hB 0 le_rfl)
  set σ := s₁.re
  have hball : ∀ s ∈ Metric.ball s₁ (σ / 2), σ / 2 < s.re := fun s hs => by
    have h1 : |s.re - s₁.re| < σ / 2 := by
      rw [Metric.mem_ball, dist_eq_norm] at hs
      calc |s.re - s₁.re| = |(s - s₁).re| := by simp
        _ ≤ ‖s - s₁‖ := Complex.abs_re_le_norm _
        _ < σ / 2 := hs
    linarith [(abs_lt.1 h1).1]
  have hint : Integrable (fun t : ℝ => Φ t * cexp (-s₁ * (t : ℂ))) (volume.restrict (Ioi 0)) := by
    refine ((exp_neg_integrableOn_Ioi 0 hs₁).const_mul B).mono' (hΦ.mul (by fun_prop)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    rw [norm_mul, Complex.norm_exp]; simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (hB t (le_of_lt ht)) (Real.exp_pos _).le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun s t => Φ t * cexp (-s * (t : ℂ)))
    (F' := fun s t => Φ t * (-(t : ℂ) * cexp (-s * (t : ℂ))))
    (x₀ := s₁) (s := Metric.ball s₁ (σ / 2))
    (bound := fun t : ℝ => B * (4 / σ) * Real.exp (-(σ / 4) * t))
    (Metric.ball_mem_nhds s₁ (by linarith))
    (Eventually.of_forall fun s => (hΦ.mul (by fun_prop)).aestronglyMeasurable)
    hint ((hΦ.mul (by fun_prop)).aestronglyMeasurable) ?_
    ((exp_neg_integrableOn_Ioi 0 (by linarith : (0 : ℝ) < σ / 4)).const_mul (B * (4 / σ))) ?_).2.differentiableAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht s hs => ?_)
    have ht' : (0 : ℝ) < t := ht
    have hre := hball s hs
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht',
      Complex.norm_exp]
    simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    have h1 : Real.exp (-(s.re * t)) ≤ Real.exp (-(σ / 2) * t) := Real.exp_le_exp.2 (by nlinarith)
    have h2 : t ≤ (4 / σ) * Real.exp ((σ / 4) * t) := by
      have := Real.add_one_le_exp ((σ / 4) * t)
      rw [div_mul_eq_mul_div, le_div_iff₀ hs₁]; nlinarith
    have h3 : t * Real.exp (-(σ / 2) * t) ≤ (4 / σ) * Real.exp (-(σ / 4) * t) := by
      have e1 : Real.exp (-(σ / 2) * t) = Real.exp (-(σ / 4) * t) * Real.exp (-(σ / 4) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (σ / 4 * t) * Real.exp (-(σ / 4) * t) = 1 := by
        rw [← Real.exp_add, show σ / 4 * t + -(σ / 4) * t = 0 by ring, Real.exp_zero]
      rw [e1, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc t * Real.exp (-(σ / 4) * t) ≤ (4 / σ * Real.exp (σ / 4 * t)) * Real.exp (-(σ / 4) * t) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = 4 / σ := by rw [mul_assoc, e2, mul_one]
    calc ‖Φ t‖ * (t * Real.exp (-(s.re * t))) ≤ B * (t * Real.exp (-(σ / 2) * t)) :=
          mul_le_mul (hB t ht'.le) (mul_le_mul_of_nonneg_left h1 ht'.le) (by positivity) hB0
      _ ≤ B * ((4 / σ) * Real.exp (-(σ / 4) * t)) := mul_le_mul_of_nonneg_left h3 hB0
      _ = B * (4 / σ) * Real.exp (-(σ / 4 * t)) := by ring_nf
  · refine Eventually.of_forall fun t s _ => ?_
    have h1 : HasDerivAt (fun s : ℂ => -s * (t : ℂ)) (-(t : ℂ)) s := by
      simpa using (hasDerivAt_id s).neg.mul_const (t : ℂ)
    simpa [mul_comm, mul_assoc, mul_left_comm] using h1.cexp.const_mul (Φ t)

lemma pole_sep {ι : Type*} (p : ι → ℂ) (q : ι → Prop) (s₁ : ℂ)
    (hfin : {i | q i ∧ ‖p i - s₁‖ < 1}.Finite) (hne : ∀ i, q i → p i ≠ s₁) :
    ∃ r, 0 < r ∧ ∀ i, q i → ∀ s ∈ Metric.ball s₁ r, r ≤ ‖s - p i‖ := by
  have hT : (p '' {i | q i ∧ ‖p i - s₁‖ < 1}).Finite := hfin.image p
  have hs₁ : s₁ ∉ p '' {i | q i ∧ ‖p i - s₁‖ < 1} := by rintro ⟨i, hi, he⟩; exact hne i hi.1 he
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hT.isClosed.isOpen_compl s₁ hs₁
  refine ⟨min (ε / 2) (1 / 2), by positivity, fun i hi s hs => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have hsub : ‖p i - s₁‖ - ‖s - s₁‖ ≤ ‖s - p i‖ := by
    have h := norm_add_le (p i - s) (s - s₁)
    rw [show p i - s + (s - s₁) = p i - s₁ by ring, norm_sub_rev (p i) s] at h; linarith
  by_cases hlt : ‖p i - s₁‖ < 1
  · have hεle : ε ≤ ‖p i - s₁‖ := by
      by_contra h; exact hball (by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.1 h) ⟨i, ⟨hi, hlt⟩, rfl⟩
    linarith [min_le_left (ε / 2) (1 / 2)]
  · linarith [not_lt.1 hlt, min_le_right (ε / 2) (1 / 2)]

lemma analyticAt_pole_tsum {ι : Type*} (p a : ι → ℂ) (q : ι → Prop) (s₁ : ℂ)
    (ha : Summable fun i => ‖a i‖) (hq : ∀ i, ¬q i → a i = 0)
    (hfin : {i | q i ∧ ‖p i - s₁‖ < 1}.Finite) (hne : ∀ i, q i → p i ≠ s₁) :
    AnalyticAt ℂ (fun s => ∑' i, a i / (s - p i)) s₁ := by
  obtain ⟨r, hr, hiso⟩ := pole_sep p q s₁ hfin hne
  refine DifferentiableOn.analyticAt ?_ (Metric.ball_mem_nhds s₁ hr)
  refine differentiableOn_tsum_of_summable_norm (u := fun i => ‖a i‖ / r) (ha.div_const r)
    (fun i => ?_) Metric.isOpen_ball (fun i w hw => ?_)
  · by_cases hi : q i
    · refine DifferentiableOn.div (differentiableOn_const _) (differentiableOn_id.sub_const _)
        fun w hw h0 => by have := hiso i hi w hw; rw [h0, norm_zero] at this; linarith
    · simp only [hq i hi, zero_div]; exact differentiableOn_const _
  · by_cases hi : q i
    · rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) hr (hiso i hi w hw)
    · rw [hq i hi, zero_div, norm_zero]; positivity

lemma isPreconnected_rhp_diff {P : Set ℂ} (hP : P.Countable) :
    IsPreconnected ({s : ℂ | 0 < s.re} \ P) := by
  let dN : ℂ → ℂ := fun w => ((Real.exp w.re : ℝ) : ℂ) + (w.im : ℂ) * I
  have hdN_re : ∀ w, (dN w).re = Real.exp w.re := fun w => by
    simp only [dN, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring
  have hdN_im : ∀ w, (dN w).im = w.im := fun w => by simp [dN]
  have hdN_inj : Function.Injective dN := fun w v h => Complex.ext
    (Real.exp_injective (by have := congrArg re h; rwa [hdN_re, hdN_re] at this))
    (by have := congrArg im h; rwa [hdN_im, hdN_im] at this)
  have hconn : IsConnected (dN ⁻¹' P)ᶜ :=
    (hP.preimage hdN_inj).isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])
  have himg : dN '' (dN ⁻¹' P)ᶜ = {s : ℂ | 0 < s.re} \ P := by
    ext s; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨by rw [Set.mem_ofPred_eq, hdN_re]; exact Real.exp_pos _, hw⟩
    · rintro ⟨hs, hsP⟩
      have heq : dN ((Real.log s.re : ℂ) + (s.im : ℂ) * I) = s :=
        Complex.ext (by rw [hdN_re]; simp [Real.exp_log hs]) (by rw [hdN_im]; simp)
      exact ⟨_, by show dN _ ∉ P; rw [heq]; exact hsP, heq⟩
  rw [← himg]
  exact hconn.isPreconnected.image _ (by dsimp [dN]; fun_prop : Continuous dN).continuousOn

lemma exp_sum_eq_zero_of_bdd {ι : Type*} [Countable ι] (p a : ι → ℂ) (hp : Function.Injective p)
    (hre : ∀ i, |(p i).re| ≤ 1 / 2) (hfin : ∀ s₁ : ℂ, {i | ‖p i - s₁‖ < 1}.Finite)
    (ha : Summable fun i => ‖a i‖) {B : ℝ}
    (hB : ∀ t : ℝ, 0 ≤ t → ‖∑' i, a i * cexp (p i * (t : ℂ))‖ ≤ B) (i₀ : ι) (hi₀ : 0 < (p i₀).re) :
    a i₀ = 0 := by
  classical
  let Φ : ℝ → ℂ := fun t => ∑' i, a i * cexp (p i * (t : ℂ))
  let L : ℂ → ℂ := fun s => ∫ t in Ioi (0 : ℝ), Φ t * cexp (-s * (t : ℂ))
  let G : ℂ → ℂ := fun s => ∑' i, a i / (s - p i)
  have hterm : ∀ i (t : ℝ), ‖a i * cexp (p i * (t : ℂ))‖ ≤ ‖a i‖ * Real.exp (|t| / 2) := fun i t => by
    rw [norm_mul, Complex.norm_exp]; simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h1 : (p i).re * t ≤ |(p i).re| * |t| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |(p i).re| * |t| ≤ 1 / 2 * |t| := mul_le_mul_of_nonneg_right (hre i) (abs_nonneg _)
    linarith
  have hΦc : Continuous Φ := by
    rw [continuous_iff_continuousAt]; intro t₀
    refine (continuousOn_tsum (u := fun i => ‖a i‖ * Real.exp ((|t₀| + 1) / 2))
      (fun i => by fun_prop) (ha.mul_right _) (fun i t ht => (hterm i t).trans ?_)).continuousAt
      (Metric.ball_mem_nhds t₀ one_pos)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t t₀]
  have hLG : ∀ s : ℂ, 1 / 2 < s.re → L s = G s := fun s hs => by
    have hneg : ∀ i, (p i - s).re < 0 := fun i => by
      simp only [sub_re]; linarith [(abs_le.1 (hre i)).2]
    have hpt : ∀ t : ℝ, Φ t * cexp (-s * (t : ℂ)) = ∑' i, a i * cexp ((p i - s) * (t : ℂ)) := fun t => by
      dsimp only [Φ]; rw [← tsum_mul_right]
      exact tsum_congr fun i => by rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hint : ∀ i, Integrable (fun t : ℝ => a i * cexp ((p i - s) * (t : ℂ))) (volume.restrict (Ioi 0)) :=
      fun i => (integrableOn_exp_mul_complex_Ioi (hneg i) 0).const_mul (a i)
    have hnorm : ∀ i, ∫ t in Ioi (0 : ℝ), ‖a i * cexp ((p i - s) * (t : ℂ))‖ =
        ‖a i‖ / (s.re - (p i).re) := fun i => by
      simp_rw [norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      rw [integral_const_mul, integral_exp_mul_Ioi (hneg i) 0]
      simp only [mul_zero, Real.exp_zero, sub_re]
      rw [show s.re - (p i).re = -((p i).re - s.re) by ring, div_neg, neg_div, mul_neg, mul_one_div]
    have hsum : Summable fun i => ∫ t in Ioi (0 : ℝ), ‖a i * cexp ((p i - s) * (t : ℂ))‖ := by
      simp_rw [hnorm]
      refine Summable.of_nonneg_of_le (fun i => div_nonneg (norm_nonneg _) (by have := hneg i; simp at this; linarith))
        (fun i => div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (by linarith [(abs_le.1 (hre i)).2]))
        (ha.div_const (s.re - 1 / 2))
    dsimp only [L, G]; simp_rw [hpt]
    rw [← integral_tsum_of_summable_integral_norm hint hsum]
    refine tsum_congr fun i => ?_
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (hneg i) 0]
    have hne : p i - s ≠ 0 := fun h => by have := hneg i; rw [h, zero_re] at this; exact lt_irrefl _ this
    have hne' : s - p i ≠ 0 := fun h => hne (by rw [← neg_sub, h, neg_zero])
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]; field_simp [hne, hne']; ring
  let V : Set ℂ := {s : ℂ | 0 < s.re} \ range p
  have hL_an : AnalyticOnNhd ℂ L V := fun s hs =>
    DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re})
      (fun z hz => (laplace_differentiableAt hΦc hB hz).differentiableWithinAt)
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1)
  have hG_an : AnalyticOnNhd ℂ G V := fun s hs =>
    analyticAt_pole_tsum p a (fun _ => True) s ha (fun _ h => absurd trivial h)
      (by simpa using hfin s) (fun i _ h => hs.2 ⟨i, h⟩)
  have h2V : (2 : ℂ) ∈ V := ⟨by simp, fun ⟨i, hi⟩ => by
    have := (abs_le.1 (hre i)).2; rw [hi] at this; norm_num at this⟩
  have hEq : EqOn L G V := hL_an.eqOn_of_preconnected_of_eventuallyEq hG_an
    (isPreconnected_rhp_diff (countable_range p)) h2V
    (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 / 2 : ℝ) < (2 : ℂ).re)) fun s hs => hLG s hs)
  set s₀ := p i₀
  obtain ⟨r, hr, hiso⟩ := pole_sep p (fun i => i ≠ i₀) s₀
    ((hfin s₀).subset fun i hi => hi.2) (fun i hi h => hi (hp h))
  let a' : ι → ℂ := fun i => if i = i₀ then 0 else a i
  have ha' : Summable fun i => ‖a' i‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by by_cases h : i = i₀ <;> simp [a', h]) ha
  let G₀ : ℂ → ℂ := fun s => ∑' i, a' i / (s - p i)
  have hG₀_an : AnalyticAt ℂ G₀ s₀ := analyticAt_pole_tsum p a' (fun i => i ≠ i₀) s₀ ha'
    (fun i hi => by simp only [ne_eq, not_not] at hi; simp [a', hi])
    ((hfin s₀).subset fun i hi => hi.2) (fun i hi h => hi (hp h))
  have hloc : ∀ s ∈ Metric.ball s₀ (min r s₀.re), s ≠ s₀ → (s - s₀) * L s = a i₀ + (s - s₀) * G₀ s := by
    intro s hs hne
    have hsr : s ∈ Metric.ball s₀ r := Metric.ball_subset_ball (min_le_left _ _) hs
    have hsV : s ∈ V := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm] at hs
        have hlt := (abs_lt.1 ((Complex.abs_re_le_norm (s - s₀)).trans_lt (hs.trans_le (min_le_right _ _)))).1
        simp only [sub_re] at hlt
        show 0 < s.re; linarith
      · rintro ⟨i, hi⟩
        by_cases h : i = i₀
        · exact hne (by rw [← hi, h])
        · have := hiso i h s hsr; rw [← hi, sub_self, norm_zero] at this; linarith
    rw [hEq hsV]
    have hsum : Summable (Function.update (fun i => a i / (s - p i)) i₀ 0) := by
      refine Summable.of_norm_bounded (ha.div_const r) fun i => ?_
      by_cases h : i = i₀
      · rw [h, Function.update_self, norm_zero]; positivity
      · rw [Function.update_of_ne h, norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) hr (hiso i h s hsr)
    have hsplit := hsum.tsum_eq_add_tsum_ite' i₀
    have hG : G s = a i₀ / (s - s₀) + G₀ s := by
      dsimp only [G, G₀]; rw [hsplit]; congr 1
      exact tsum_congr fun i => by by_cases h : i = i₀ <;> simp [a', h]
    rw [hG]; field_simp [sub_ne_zero.2 hne]
  have h1 : Tendsto (fun s => (s - s₀) * L s) (𝓝[≠] s₀) (𝓝 0) := by
    have hc : ContinuousAt (fun s => (s - s₀) * L s) s₀ :=
      (continuousAt_id.sub continuousAt_const).mul (laplace_differentiableAt hΦc hB hi₀).continuousAt
    have := hc.tendsto
    simp only [sub_self, zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s => a i₀ + (s - s₀) * G₀ s) (𝓝[≠] s₀) (𝓝 (a i₀)) := by
    have hc : ContinuousAt (fun s => a i₀ + (s - s₀) * G₀ s) s₀ :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hG₀_an.continuousAt)
    have := hc.tendsto
    simp only [sub_self, zero_mul, add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have hev : (fun s => (s - s₀) * L s) =ᶠ[𝓝[≠] s₀] fun s => a i₀ + (s - s₀) * G₀ s :=
    eventually_nhdsWithin_iff.2 (Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ (lt_min hr hi₀)) hloc)
  exact (tendsto_nhds_unique (h1.congr' hev) h2).symm

/- Bump test function and converse of Weil positivity criterion -/

lemma exists_test_ne_zero (z w : ℂ) :
    ∃ φ : ℝ → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ M φ z ≠ 0 ∧ M φ w ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let bump : ℝ → ℂ := fun u => (b u : ℂ)
  have hbc : ContDiff ℝ ∞ bump := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hbs : HasCompactSupport bump := b.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
  have hb0 : M bump (1 / 2) ≠ 0 := by
    have h : M bump (1 / 2) = ((∫ u : ℝ, b u : ℝ) : ℂ) := by
      unfold M bump; simp only [sub_self, zero_mul, Complex.exp_zero, mul_one]; exact integral_complex_ofReal
    rw [h, ofReal_ne_zero]; exact b.integral_pos.ne'
  have hcont : Continuous (M bump) := (differentiable_M hbc.continuous hbs).continuous
  have hlim : ∀ s : ℂ, Tendsto (fun l : ℝ => M bump (1 / 2 + (s - 1 / 2) / (l : ℂ))) atTop (𝓝 (M bump (1 / 2))) := by
    intro s
    have h0 : Tendsto (fun l : ℝ => (1 / 2 : ℂ) + (s - 1 / 2) * ((l : ℂ)⁻¹)) atTop (𝓝 (1 / 2)) := by
      have hi : Tendsto (fun l : ℝ => (l : ℂ)⁻¹) atTop (𝓝 0) := by
        have h := (continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
        rw [ofReal_zero] at h; exact h.congr fun l => by simp
      simpa using tendsto_const_nhds.add (hi.const_mul (s - 1 / 2))
    exact ((hcont.tendsto (1 / 2)).comp h0).congr fun l => by simp [div_eq_mul_inv]
  have hev : ∀ s : ℂ, ∀ᶠ l : ℝ in atTop, M bump (1 / 2 + (s - 1 / 2) / (l : ℂ)) ≠ 0 :=
    fun s => (hlim s).eventually (isOpen_ne.mem_nhds hb0)
  obtain ⟨l, hl, hz, hw⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((hev z).and (hev w))).exists
  let φ : ℝ → ℂ := fun u => bump (l * u)
  have hMφ : ∀ s : ℂ, M φ s = ((l⁻¹ : ℝ) : ℂ) * M bump (1 / 2 + (s - 1 / 2) / (l : ℂ)) := fun s => by
    unfold M φ
    have hsub := Measure.integral_comp_mul_left
      (fun v : ℝ => bump v * cexp (((1 / 2 + (s - 1 / 2) / (l : ℂ)) - 1 / 2) * (v : ℂ))) l
    have he : ∀ u : ℝ, bump (l * u) * cexp ((s - 1 / 2) * (u : ℂ)) =
        bump (l * u) * cexp (((1 / 2 + (s - 1 / 2) / (l : ℂ)) - 1 / 2) * ((l * u : ℝ) : ℂ)) := fun u => by
      congr 2; have hl' : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'; push_cast; field_simp [hl']; ring
    simp_rw [he]; rw [hsub, abs_of_pos (inv_pos.2 hl), Complex.real_smul]
  refine ⟨φ, hbc.comp (contDiff_const.mul contDiff_id), hbs.comp_homeomorph (Homeomorph.mulLeft₀ l hl.ne'),
    by rw [hMφ]; exact mul_ne_zero (ofReal_ne_zero.2 (inv_ne_zero hl.ne')) hz,
    by rw [hMφ]; exact mul_ne_zero (ofReal_ne_zero.2 (inv_ne_zero hl.ne')) hw⟩

lemma riemannZeta_eq_zero_imp_strip {s : ℂ} (hs : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) : 0 < s.re ∧ s.re < 1 := by
  have hlt1 : s.re < 1 := by
    by_contra h; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hs
  refine ⟨?_, hlt1⟩
  by_contra h
  have hle0 : s.re ≤ 0 := not_lt.mp h
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, riemannZeta_zero] at hs; norm_num at hs
  rw [riemannZeta_def_of_ne_zero hs0] at hs
  have hΛ : completedRiemannZeta s ≠ 0 := by
    rw [← completedRiemannZeta_one_sub]
    have h1s : 1 ≤ (1 - s).re := by simp; linarith
    have h1s0 : (1 - s) ≠ 0 := fun h0 => by have := congrArg re h0; simp at this; linarith
    have hζ1 : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1s
    rw [riemannZeta_def_of_ne_zero h1s0] at hζ1
    exact left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hζ1)
  rcases div_eq_zero_iff.mp hs with h1 | hΓ0
  · exact hΛ h1
  · obtain ⟨m, hm⟩ := Complex.Gammaℝ_eq_zero_iff.mp hΓ0
    rcases m with _ | n
    · exact hs0 (by simpa using hm)
    · exact htriv ⟨n, by simpa [Nat.cast_add, Nat.cast_one] using hm⟩

theorem weil_mpr :
    (∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
        weilArchimedean (g ⋆ fun x ↦ g (-x)) +
          ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0) →
      RiemannHypothesis := by
  intro hpos s hs htriv _
  have hstrip := riemannZeta_eq_zero_imp_strip hs htriv
  by_contra hne
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ : ZetaZeros, 1 / 2 < (ρ : ℂ).re := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨⟨1 - conj s, zetaZeros_reflect ⟨s, hstrip.1, hstrip.2, hs⟩⟩, ?_⟩
      simp; linarith
    · exact ⟨⟨s, hstrip.1, hstrip.2, hs⟩, h⟩
  obtain ⟨φ₀, hφ₀, hφ₀s, hM1, hM2⟩ := exists_test_ne_zero (ρ₀ : ℂ) (1 - conj (ρ₀ : ℂ))
  let φ₁ : ℝ → ℂ := fun u => tr (-1) φ₀ u + tr 1 φ₀ u
  let φ : ℝ → ℂ := fun u => φ₁ u + (-2 * Complex.cosh (1 / 2)) * φ₀ u
  have htr_c : ∀ t : ℝ, ContDiff ℝ ∞ (tr t φ₀) := fun t => hφ₀.comp (contDiff_id.sub contDiff_const)
  have htr_s : ∀ t : ℝ, HasCompactSupport (tr t φ₀) := fun t => hφ₀s.comp_homeomorph (Homeomorph.addRight (-t))
  have hφ₁ : ContDiff ℝ ∞ φ₁ := (htr_c (-1)).add (htr_c 1)
  have hφ₁s : HasCompactSupport φ₁ := (htr_s (-1)).add (htr_s 1)
  have hφ : ContDiff ℝ ∞ φ := hφ₁.add (contDiff_const.mul hφ₀)
  have hφs : HasCompactSupport φ := hφ₁s.add hφ₀s.mul_left
  let mult : ℂ → ℂ := fun z => cexp (-(z - 1 / 2)) + cexp (z - 1 / 2) - 2 * Complex.cosh (1 / 2)
  have hMφ : ∀ z : ℂ, M φ z = mult z * M φ₀ z := fun z => by
    have h1 : M φ₁ z = (cexp (-(z - 1 / 2)) + cexp (z - 1 / 2)) * M φ₀ z := by
      have ha := M_add_mul (htr_c (-1)).continuous (htr_c 1).continuous (htr_s (-1)) (htr_s 1) 1 z
      simp only [one_mul] at ha
      dsimp only [φ₁]; rw [ha, M_tr, M_tr]; push_cast; ring
    have h2 := M_add_mul hφ₁.continuous hφ₀.continuous hφ₁s hφ₀s (-2 * Complex.cosh (1 / 2)) z
    dsimp only [φ, mult]; rw [h2, h1]; ring
  have hmult_eq : ∀ z : ℂ, mult z = 2 * (Complex.cos ((z - 1 / 2) * I) - Complex.cos (1 / 2 * I)) := fun z => by
    dsimp only [mult]; rw [Complex.cos_mul_I, Complex.cos_mul_I, Complex.cosh, Complex.cosh]; ring
  have hmult_0 : mult 0 = 0 := by
    rw [hmult_eq, show ((0 : ℂ) - 1 / 2) * I = -(1 / 2 * I) by ring, Complex.cos_neg, sub_self, mul_zero]
  have hmult_1 : mult 1 = 0 := by
    rw [hmult_eq, show ((1 : ℂ) - 1 / 2) * I = 1 / 2 * I by ring, sub_self, mul_zero]
  have hmult_ne : ∀ z : ℂ, 0 < z.re → z.re < 1 → mult z ≠ 0 := fun z hz0 hz1 h => by
    rw [hmult_eq] at h
    have hcos : Complex.cos ((z - 1 / 2) * I) = Complex.cos (1 / 2 * I) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))
    obtain ⟨k, hk | hk⟩ := Complex.cos_eq_cos_iff.mp hcos
    · have := congrArg im hk; simp at this; linarith
    · have := congrArg im hk; simp at this; linarith
  have hφ0 : M φ 0 = 0 := by rw [hMφ, hmult_0, zero_mul]
  have hφ1 : M φ 1 = 0 := by rw [hMφ, hmult_1, zero_mul]
  have hB : ∀ t : ℝ, 0 ≤ t → ‖∑' ρ : ZetaZeros, Wterm φ φ ρ * cexp (((ρ : ℂ) - 1 / 2) * (t : ℂ))‖ ≤ (W φ φ).re := by
    intro t _
    have heq : (∑' ρ : ZetaZeros, Wterm φ φ ρ * cexp (((ρ : ℂ) - 1 / 2) * (t : ℂ))) = W (tr t φ) φ := by
      unfold W Wterm; refine tsum_congr fun ρ => by rw [M_tr]; ring
    rw [heq]
    refine hermitian_norm_le fun c => ?_
    have htr_inf : ContDiff ℝ ∞ (tr t φ) := hφ.comp (contDiff_id.sub contDiff_const)
    have htr4 : ContDiff ℝ 4 (tr t φ) := htr_inf.of_le (WithTop.coe_le_coe.2 le_top)
    have hφ4 : ContDiff ℝ 4 φ := hφ.of_le (WithTop.coe_le_coe.2 le_top)
    have htrc : Continuous (tr t φ) := htr_inf.continuous
    have htrs : HasCompactSupport (tr t φ) := hφs.comp_homeomorph (Homeomorph.addRight (-t))
    have hF : ContDiff ℝ ∞ (fun u => tr t φ u + c * φ u) := htr_inf.add (contDiff_const.mul hφ)
    have hFs : HasCompactSupport (fun u => tr t φ u + c * φ u) := htrs.add hφs.mul_left
    have hF0 : M (fun u => tr t φ u + c * φ u) 0 = 0 := by
      rw [M_add_mul htrc hφ.continuous htrs hφs, M_tr, hφ0]; ring
    have hF1 : M (fun u => tr t φ u + c * φ u) 1 = 0 := by
      rw [M_add_mul htrc hφ.continuous htrs hφs, M_tr, hφ1]; ring
    have hp := pos_complex_of_real hpos hF hFs hF0 hF1
    rw [W_add_mul htr4 hφ4 htrs hφs, W_tr_self, W_conj_symm (tr t φ) φ] at hp
    exact hp
  have hzero := exp_sum_eq_zero_of_bdd (fun ρ : ZetaZeros => (ρ : ℂ) - 1 / 2) (Wterm φ φ)
    (fun ρ ρ' h => Subtype.ext (by simpa using h))
    (fun ρ => by rw [abs_le]; simp; constructor <;> linarith [ρ.2.1, ρ.2.2.1])
    zetaZeros_loc_finite
    (summable_norm_iff.2 (summable_Wterm (hφ.of_le (WithTop.coe_le_coe.2 le_top)) hφ.continuous hφs hφs))
    hB ρ₀ (by simp; linarith)
  have hm : (analyticOrderNatAt riemannZeta (ρ₀ : ℂ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (analyticOrderNatAt_riemannZeta_pos ρ₀).ne'
  have hne_a : Wterm φ φ ρ₀ ≠ 0 := by
    unfold Wterm
    have hr := zetaZeros_reflect ρ₀
    exact mul_ne_zero (mul_ne_zero hm (by rw [hMφ]; exact mul_ne_zero (hmult_ne _ ρ₀.2.1 ρ₀.2.2.1) hM1))
      ((map_ne_zero _).2 (by rw [hMφ]; exact mul_ne_zero (hmult_ne _ hr.1 hr.2.1) hM2))
  exact hne_a hzero

theorem weil_positivity_criterion : type_of% @RiemannHypothesis.weil_positivity_criterion :=
  ⟨weil_mp, weil_mpr⟩

end
end OMA_Weil

theorem OMA.solution : type_of% @RiemannHypothesis.weil_positivity_criterion :=
  OMA_Weil.weil_positivity_criterion

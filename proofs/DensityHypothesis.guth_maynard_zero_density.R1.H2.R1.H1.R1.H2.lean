import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R1_H1_R1
import Mathlib

/-
# Huxley's large values theorem for Dirichlet polynomials

Proves OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R1_H1_R1.H2:
for 1-separated points W in [T, 2*T] where |sum_{M < n <= 2*M} a_n n^(-it)| >= V,
|W| <= C * (G * M / V^2 + T * (log(T + 2))^2 * (G^3 * M / V^6)).

Proof structure:
1. Entire regularization riemannZeta₀(s) = zeta(s) - 1/(s - 1), polynomial strip bound on
   0 <= Re(s) <= 2, and functional equation bound |riemannZeta₀(it)| <= C*(|t|+2)^(1/2)*log(|t|+2).
2. Gaussian Mellin kernel HKernel M tau with exact pole evaluation and holomorphic line shift
   from Re(w) = 2 to Re(w) = 0, giving |HKernel M tau| <= C*(M*exp(-tau^2) + (|tau|+2)^(1/2)*log(|tau|+2)).
3. Halasz duality on subintervals of length T0 and T0-subdivision of [T, 2*T].

Reuses Euler-Maclaurin and Stirling/chi bounds from merged R1.H1 (@jarrettbranch, @Oceanswave):
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/DensityHypothesis.guth_maynard_zero_density.R1.H1.lean
-/

-- Step DensityHypothesis.guth_maynard_zero_density.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction DensityHypothesis.guth_maynard_zero_density.R1.H2.R1.H1.R1
-- Credit: @ordinarybob

section FourthMoment
open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

namespace HuxleyRZ

private lemma im_mul_arg_sub_pi_div_two_abs_le {s : ℂ} (hre : 0 < s.re) :
    |s.im * s.arg - (π / 2) * (|s.im|)| ≤ s.re := by
  rcases eq_or_ne s.im 0 with him0 | him_ne
  · simp [him0, hre.le]
  · have hpos : 0 < |s.im| := abs_pos.mpr him_ne
    have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
    have hnorm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
    have harg_nonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ z.arg := fun z hz ↦
      Complex.arg_nonneg_iff.mpr hz.le
    have hsign : s.im * s.arg = |s.im| * |s.arg| := by
      rcases lt_or_gt_of_ne him_ne with hneg | hpos'
      · have harg_neg : s.arg < 0 := Complex.arg_neg_iff.mpr hneg
        rw [abs_of_neg hneg, abs_of_neg harg_neg]; ring
      · have harg_nn : 0 ≤ s.arg := harg_nonneg s hpos'
        rw [abs_of_pos hpos', abs_of_nonneg harg_nn]
    have habs_arg_le : |s.arg| ≤ π / 2 := by
      rw [Complex.arg_of_re_nonneg hre.le]
      exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hsin_abs : Real.sin |s.arg| = |s.im| / ‖s‖ := by
      rcases lt_or_gt_of_ne him_ne with hneg | hpos'
      · have harg_neg : s.arg < 0 := Complex.arg_neg_iff.mpr hneg
        rw [abs_of_neg harg_neg, Real.sin_neg, Complex.sin_arg, abs_of_neg hneg, neg_div]
      · have harg_nn : 0 ≤ s.arg := harg_nonneg s hpos'
        rw [abs_of_nonneg harg_nn, Complex.sin_arg, abs_of_pos hpos']
    have hcos_abs : Real.cos |s.arg| = s.re / ‖s‖ := by
      rw [Real.cos_abs, Complex.cos_arg hs_ne]
    set θ : ℝ := π / 2 - |s.arg|
    have hθ_nonneg : 0 ≤ θ := by dsimp only [θ]; linarith
    have hθ_lt : θ < π / 2 := by
      have harg_pos : 0 < |s.arg| := by
        by_contra h0
        have hzero : |s.arg| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
        rw [hzero, Real.sin_zero] at hsin_abs
        exact (div_pos hpos hnorm_pos).ne' hsin_abs.symm
      dsimp only [θ]; linarith
    have htan_θ : Real.tan θ = s.re / |s.im| := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
        hcos_abs, hsin_abs, div_div_div_cancel_right₀ hnorm_pos.ne']
    have hθ_eq : θ = Real.arctan (s.re / |s.im|) := by
      rw [← htan_θ, Real.arctan_tan (by linarith [Real.pi_pos]) hθ_lt]
    rw [hsign, show |s.im| * |s.arg| - π / 2 * |s.im| = -(|s.im| * θ) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hpos.le hθ_nonneg), hθ_eq]
    have harctan : Real.arctan (s.re / |s.im|) ≤ s.re / |s.im| := by
      have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (s.re / |s.im|),
          HasDerivAt (fun u : ℝ ↦ u - Real.arctan u) (1 - 1 / (1 + x ^ 2)) x := fun x _ ↦
        (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
      have hmono : MonotoneOn (fun u : ℝ ↦ u - Real.arctan u) (Set.Icc 0 (s.re / |s.im|)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun x _ ↦ (continuousAt_id.sub Real.continuous_arctan.continuousAt).continuousWithinAt)
          (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        rw [(hderiv x (interior_subset hx)).deriv, one_div]
        have : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
        linarith
      have h0 := hmono (Set.left_mem_Icc.mpr (div_pos hre hpos).le)
        (Set.right_mem_Icc.mpr (div_pos hre hpos).le) (div_pos hre hpos).le
      simp only [Real.arctan_zero, sub_zero] at h0
      linarith
    calc |s.im| * Real.arctan (s.re / |s.im|) ≤ |s.im| * (s.re / |s.im|) :=
            mul_le_mul_of_nonneg_left harctan hpos.le
      _ = s.re := mul_div_cancel₀ s.re hpos.ne'

private lemma norm_Gamma_re_half_le {s : ℂ} (hs : s.re = 1 / 2) :
    ‖Complex.Gamma s‖ ≤ √(2 * π) * rexp (-π * |s.im| / 2) := by
  have hconj : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp [hs]; norm_num
    · simp
  have hrefl : Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s) =
      (π : ℂ) / Complex.sin ((π : ℂ) * s) := by
    rw [← Complex.Gamma_conj, ← hconj, Complex.Gamma_mul_Gamma_one_sub]
  have hsin_eq : Complex.sin ((π : ℂ) * s) = (Real.cosh (π * s.im) : ℂ) := by
    have hs_eq : (π : ℂ) * s = (π : ℂ) / 2 + ((π * s.im : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [hs]; ring
      · simp
    rw [hs_eq, add_comm, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hcosh_pos : 0 < Real.cosh (π * s.im) := Real.cosh_pos _
  have hcosh_ge : rexp (π * |s.im|) / 2 ≤ Real.cosh (π * s.im) := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 s.im with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(π * s.im))]
    · rw [abs_of_neg h, mul_neg]; linarith [Real.exp_pos (π * s.im)]
  have hsq : ‖Complex.Gamma s‖ ^ 2 ≤ 2 * π * rexp (-π * |s.im|) := by
    have hn : ‖Complex.Gamma s‖ ^ 2 = ‖Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s)‖ := by
      rw [norm_mul, Complex.norm_conj, sq]
    rw [hn, hrefl, hsin_eq, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hcosh_pos.le]
    calc π / Real.cosh (π * s.im) ≤ π / (rexp (π * |s.im|) / 2) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hcosh_ge
      _ = 2 * π * rexp (-π * |s.im|) := by
          rw [show -π * |s.im| = -(π * |s.im|) by ring, Real.exp_neg, div_div_eq_mul_div,
            div_eq_mul_inv]
          ring
  have hrhs : (√(2 * π) * rexp (-π * |s.im| / 2)) ^ 2 = 2 * π * rexp (-π * |s.im|) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add]
    congr 2; ring
  have hnn : 0 ≤ √(2 * π) * rexp (-π * |s.im| / 2) := by positivity
  nlinarith [norm_nonneg (Complex.Gamma s)]

private lemma norm_Gamma_re_three_halves_le {s : ℂ} (hs : s.re = 3 / 2) :
    ‖Complex.Gamma s‖ ≤ √(2 * π) * (1 + |s.im|) * rexp (-π * |s.im| / 2) := by
  have hsm1_re : (s - 1).re = 1 / 2 := by simp [hs]; norm_num
  have hsm1_ne : s - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [hsm1_re, zero_re] at this; norm_num at this
  have hrec : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    simpa using Complex.Gamma_add_one (s - 1) hsm1_ne
  have hnorm_sm1 : ‖s - 1‖ ≤ 1 + |s.im| := by
    have h1 : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
    rw [hsm1_re, abs_of_nonneg (by norm_num)] at h1
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
    linarith
  have hhalf := norm_Gamma_re_half_le hsm1_re
  simp only [Complex.sub_im, Complex.one_im, sub_zero] at hhalf
  rw [hrec, norm_mul]
  calc ‖s - 1‖ * ‖Complex.Gamma (s - 1)‖
      ≤ (1 + |s.im|) * (√(2 * π) * rexp (-π * |s.im| / 2)) := by gcongr
    _ = √(2 * π) * (1 + |s.im|) * rexp (-π * |s.im| / 2) := by ring

private lemma norm_Gamma_le_real_Gamma {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx_pos : 0 < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
  simp

private lemma exists_norm_Gamma_le_on_base_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      ‖Complex.Gamma s‖ ≤ C * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2) := by
  set f : ℂ → ℂ := fun s ↦
    Complex.Gamma s * cexp (-(s - 1 / 2) * Complex.log (s + 1))
  have hlog_re : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      (-(s.re - 1 / 2) * Real.log (1 + |s.im|) + π * |s.im| / 2 - 5 ≤
        (-(s - 1 / 2) * Complex.log (s + 1)).re ∧
      (-(s - 1 / 2) * Complex.log (s + 1)).re ≤
        -(s.re - 1 / 2) * Real.log (1 + |s.im|) + π * |s.im| / 2 + 5) := by
    intro s hs_lo hs_hi
    set w : ℂ := s + 1
    have hw_re : w.re = s.re + 1 := by simp [w]
    have hw_im : w.im = s.im := by simp [w]
    have hw_re_pos : 0 < w.re := by linarith
    have hre_calc : (-(s - 1 / 2) * Complex.log w).re =
        -(s.re - 1 / 2) * Real.log ‖w‖ + s.im * w.arg := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.div_ofNat_re,
        Complex.one_re, Complex.neg_im, Complex.sub_im, Complex.div_ofNat_im, Complex.one_im,
        Complex.log_re, Complex.log_im]
      ring
    rw [hre_calc]
    have harg := im_mul_arg_sub_pi_div_two_abs_le hw_re_pos
    rw [hw_im, hw_re] at harg
    have harg_b := abs_le.mp harg
    have hnorm_lo : (1 + |s.im|) / 2 ≤ ‖w‖ := by
      have h1 : (1 : ℝ) ≤ ‖w‖ := by
        calc (1 : ℝ) ≤ w.re := by linarith
          _ ≤ |w.re| := le_abs_self _
          _ ≤ ‖w‖ := Complex.abs_re_le_norm w
      have h2 : |s.im| ≤ ‖w‖ := by rw [← hw_im]; exact Complex.abs_im_le_norm w
      linarith
    have hnorm_pos : 0 < ‖w‖ := by linarith [abs_nonneg s.im]
    have hnorm_hi : ‖w‖ ≤ 3 * (1 + |s.im|) := by
      have h1 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_pos hw_re_pos, hw_re, hw_im] at h1
      linarith [abs_nonneg s.im]
    have hlog_lo : Real.log (1 + |s.im|) - Real.log 2 ≤ Real.log ‖w‖ := by
      have h := Real.log_le_log (by positivity) hnorm_lo
      rwa [Real.log_div (by positivity) two_ne_zero] at h
    have hlog_hi : Real.log ‖w‖ ≤ Real.log (1 + |s.im|) + Real.log 3 := by
      have h := Real.log_le_log hnorm_pos hnorm_hi
      rw [Real.log_mul (by norm_num) (by positivity)] at h
      linarith
    have hlog2 : Real.log 2 ≤ 2 := by
      have : (2 : ℝ) ≤ rexp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log zero_lt_two this
    have hlog3 : Real.log 3 ≤ 2 := by
      have : (3 : ℝ) ≤ rexp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
    have hc_nn : 0 ≤ s.re - 1 / 2 := by linarith
    have hc_le : s.re - 1 / 2 ≤ 1 := by linarith
    constructor <;> nlinarith [Real.log_pos one_lt_two, Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hf_diff : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo (1 / 2) (3 / 2)) := by
    have hdiff_strip : DifferentiableOn ℂ f (Complex.re ⁻¹' Set.Icc (1 / 2) (3 / 2)) := by
      intro s hs
      have hs_re : (1 / 2 : ℝ) ≤ s.re := hs.1
      have hG : DifferentiableAt ℂ Complex.Gamma s :=
        Complex.differentiableAt_Gamma s fun m hm ↦ by
          have := congrArg Complex.re hm
          simp only [Complex.neg_re, Complex.natCast_re] at this
          linarith [Nat.cast_nonneg (α := ℝ) m]
      have hsp : s + 1 ∈ Complex.slitPlane := Or.inl (by simp; linarith)
      have hL : DifferentiableAt ℂ (fun z ↦ Complex.log (z + 1)) s :=
        (Complex.hasDerivAt_log hsp).differentiableAt.comp s (differentiableAt_id.add_const 1)
      have hE : DifferentiableAt ℂ (fun z ↦ cexp (-(z - 1 / 2) * Complex.log (z + 1))) s :=
        ((differentiableAt_id.sub_const (1 / 2 : ℂ)).neg.mul hL).cexp
      exact (hG.mul hE).differentiableWithinAt
    have hcl : closure (Complex.re ⁻¹' Set.Ioo (1 / 2) (3 / 2)) ⊆
        Complex.re ⁻¹' Set.Icc (1 / 2) (3 / 2) :=
      closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re)
    exact ⟨hdiff_strip.mono (Set.preimage_mono Set.Ioo_subset_Icc_self),
      hdiff_strip.continuousOn.mono hcl⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 2)).exists_bound_of_continuousOn
    (f := Real.Gamma) fun x hx ↦
      (Real.differentiableAt_Gamma fun m hm ↦ by
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  have hB : ∃ c < π / (3 / 2 - 1 / 2), ∃ B,
      f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (1 / 2) (3 / 2))]
        fun z ↦ rexp (B * rexp (c * |z.im|)) := by
    refine ⟨1, by rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, div_one]; linarith [Real.two_le_pi],
      π / 2, Asymptotics.IsBigO.of_bound (max M₀ 0 * rexp 5) ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards with z hz
    have hz_lo : (1 / 2 : ℝ) ≤ z.re := hz.1.le
    have hz_hi : z.re ≤ 3 / 2 := hz.2.le
    have hG : ‖Complex.Gamma z‖ ≤ max M₀ 0 := by
      have h1 := norm_Gamma_le_real_Gamma (by linarith : 0 < z.re)
      have h2 := hM₀ z.re ⟨hz_lo, hz_hi⟩
      rw [Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le] at h2
      exact h1.trans (h2.trans (le_max_left _ _))
    have hE : ‖cexp (-(z - 1 / 2) * Complex.log (z + 1))‖ ≤
        rexp 5 * rexp (π / 2 * rexp (1 * |z.im|)) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hre_hi := (hlog_re z hz_lo hz_hi).2
      have hlog_nn : 0 ≤ Real.log (1 + |z.im|) := Real.log_nonneg (by linarith [abs_nonneg z.im])
      have hexp_ge : |z.im| ≤ rexp (1 * |z.im|) := by
        rw [one_mul]; linarith [Real.add_one_le_exp |z.im|]
      have hterm_nn : 0 ≤ (z.re - 1 / 2) * Real.log (1 + |z.im|) :=
        mul_nonneg (by linarith) hlog_nn
      nlinarith [Real.pi_pos]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp only [f]
    rw [norm_mul]
    calc ‖Complex.Gamma z‖ * ‖cexp (-(z - 1 / 2) * Complex.log (z + 1))‖
        ≤ max M₀ 0 * (rexp 5 * rexp (π / 2 * rexp (1 * |z.im|))) := by gcongr
      _ = max M₀ 0 * rexp 5 * rexp (π / 2 * rexp (1 * |z.im|)) := by ring
  set C₀ : ℝ := √(2 * π) * rexp 5
  have hleft : ∀ z : ℂ, z.re = 1 / 2 → ‖f z‖ ≤ C₀ := by
    intro z hz
    have hG := norm_Gamma_re_half_le hz
    have hre_hi := (hlog_re z (by linarith) (by linarith)).2
    rw [hz, sub_self, neg_zero, zero_mul, zero_add] at hre_hi
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp]
    calc ‖Complex.Gamma z‖ * rexp (-(z - 1 / 2) * Complex.log (z + 1)).re
        ≤ (√(2 * π) * rexp (-π * |z.im| / 2)) * rexp (π * |z.im| / 2 + 5) := by
          gcongr
      _ = C₀ * (rexp (-π * |z.im| / 2) * rexp (π * |z.im| / 2)) := by
          dsimp only [C₀]; rw [Real.exp_add]; ring
      _ = C₀ := by
          rw [← Real.exp_add, show -π * |z.im| / 2 + π * |z.im| / 2 = 0 by ring,
            Real.exp_zero, mul_one]
  have hright : ∀ z : ℂ, z.re = 3 / 2 → ‖f z‖ ≤ C₀ := by
    intro z hz
    have hG := norm_Gamma_re_three_halves_le hz
    have hre_hi := (hlog_re z (by linarith) (by linarith)).2
    rw [hz, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, neg_one_mul] at hre_hi
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp]
    have hpow : rexp (-Real.log (1 + |z.im|) + π * |z.im| / 2 + 5) =
        (1 + |z.im|)⁻¹ * rexp (π * |z.im| / 2) * rexp 5 := by
      rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
    calc ‖Complex.Gamma z‖ * rexp (-(z - 1 / 2) * Complex.log (z + 1)).re
        ≤ (√(2 * π) * (1 + |z.im|) * rexp (-π * |z.im| / 2)) *
            rexp (-Real.log (1 + |z.im|) + π * |z.im| / 2 + 5) := by gcongr
      _ = C₀ * ((1 + |z.im|) * (1 + |z.im|)⁻¹) *
            (rexp (-π * |z.im| / 2) * rexp (π * |z.im| / 2)) := by
          dsimp only [C₀]; rw [hpow]; ring
      _ = C₀ := by
          rw [mul_inv_cancel₀ (by positivity), ← Real.exp_add,
            show -π * |z.im| / 2 + π * |z.im| / 2 = 0 by ring, Real.exp_zero, mul_one, mul_one]
  refine ⟨C₀ * rexp 5, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hmid := PhragmenLindelof.vertical_strip hf_diff hB hleft hright hs_lo hs_hi
  have hrecover : Complex.Gamma s = f s * cexp ((s - 1 / 2) * Complex.log (s + 1)) := by
    dsimp only [f]
    rw [mul_assoc, ← Complex.exp_add, show -(s - 1 / 2) * Complex.log (s + 1) +
      (s - 1 / 2) * Complex.log (s + 1) = 0 by ring, Complex.exp_zero, mul_one]
  have hre_lo := (hlog_re s hs_lo hs_hi).1
  have hre_pos : ((s - 1 / 2) * Complex.log (s + 1)).re ≤
      (s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5 := by
    have : ((s - 1 / 2) * Complex.log (s + 1)).re = -(-(s - 1 / 2) * Complex.log (s + 1)).re := by
      rw [← Complex.neg_re, neg_mul, neg_neg]
    linarith
  rw [hrecover, norm_mul, Complex.norm_exp]
  have hpow : rexp ((s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5) =
      rexp 5 * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2) := by
    rw [show (s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5 =
      5 + (s.re - 1 / 2) * Real.log (1 + |s.im|) + (-π * |s.im| / 2) by ring,
      Real.exp_add, Real.exp_add, mul_comm (s.re - 1 / 2),
      ← Real.rpow_def_of_pos (by positivity)]
  calc ‖f s‖ * rexp ((s - 1 / 2) * Complex.log (s + 1)).re
      ≤ C₀ * rexp ((s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5) := by
        gcongr
    _ = C₀ * rexp 5 * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2) := by
        rw [hpow]; ring

theorem exists_norm_Gamma_le_on_strip {B : ℝ} (_hB : (1 / 4 : ℝ) ≤ B) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ s : ℂ, (1 / 4 : ℝ) ≤ s.re → s.re ≤ B →
      ‖Complex.Gamma s‖ ≤ c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2) := by
  have hright_ind : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re →
      s.re ≤ 3 / 2 + (n : ℝ) →
      ‖Complex.Gamma s‖ ≤ C * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2) := by
    intro n
    induction n with
    | zero =>
      simpa using exists_norm_Gamma_le_on_base_strip
    | succ k ih =>
      obtain ⟨C, hC, hbd⟩ := ih
      refine ⟨max C (C * (3 / 2 + (k : ℝ))), by positivity, fun s hs_lo hs_hi ↦ ?_⟩
      by_cases hle : s.re ≤ 3 / 2 + (k : ℝ)
      · exact (hbd s hs_lo hle).trans (by gcongr; exact le_max_left _ _)
      · push Not at hle
        have hkr : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hsm1_lo : (1 / 2 : ℝ) ≤ (s - 1).re := by simp; linarith
        have hsm1_hi : (s - 1).re ≤ 3 / 2 + (k : ℝ) := by simp; push_cast at hs_hi; linarith
        have hsm1_ne : s - 1 ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        have hrec : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
          have := Complex.Gamma_add_one (s - 1) hsm1_ne
          simpa using this
        have hnorm_sm1 : ‖s - 1‖ ≤ (3 / 2 + (k : ℝ)) * (1 + |s.im|) := by
          have h1 : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
          rw [abs_of_pos (by linarith : 0 < (s - 1).re)] at h1
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
            sub_zero] at h1 hsm1_hi
          nlinarith [abs_nonneg s.im]
        have hprev := hbd (s - 1) hsm1_lo hsm1_hi
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hprev
        rw [hrec, norm_mul]
        calc ‖s - 1‖ * ‖Complex.Gamma (s - 1)‖
            ≤ ((3 / 2 + (k : ℝ)) * (1 + |s.im|)) *
                (C * (1 + |s.im|) ^ (s.re - 1 - 1 / 2) * rexp (-π * |s.im| / 2)) := by gcongr
          _ = C * (3 / 2 + (k : ℝ)) * ((1 + |s.im|) ^ (s.re - 1 - 1 / 2) * (1 + |s.im|)) *
                rexp (-π * |s.im| / 2) := by ring
          _ = C * (3 / 2 + (k : ℝ)) * (1 + |s.im|) ^ (s.re - 1 / 2) *
                rexp (-π * |s.im| / 2) := by
              rw [show s.re - 1 / 2 = (s.re - 1 - 1 / 2) + 1 by ring,
                Real.rpow_add (by positivity), Real.rpow_one]
          _ ≤ max C (C * (3 / 2 + (k : ℝ))) * (1 + |s.im|) ^ (s.re - 1 / 2) *
                rexp (-π * |s.im| / 2) := by gcongr; exact le_max_right _ _
  set N : ℕ := ⌈B⌉₊
  obtain ⟨C, hC, hbd⟩ := hright_ind N
  refine ⟨8 * C, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  by_cases hhalf : (1 / 2 : ℝ) ≤ s.re
  · have hleN : s.re ≤ 3 / 2 + (N : ℝ) := by
      have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
      linarith
    exact (hbd s hhalf hleN).trans (by gcongr; linarith)
  · push Not at hhalf
    have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_lo; linarith
    have hs1_lo : (1 / 2 : ℝ) ≤ (s + 1).re := by simp; linarith
    have hs1_hi : (s + 1).re ≤ 3 / 2 + (N : ℝ) := by
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      simp; linarith
    have hprev := hbd (s + 1) hs1_lo hs1_hi
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hprev
    have hnorm_s : (1 / 8 : ℝ) * (1 + |s.im|) ≤ ‖s‖ := by
      have h1 : (1 / 4 : ℝ) ≤ ‖s‖ :=
        hs_lo.trans ((le_abs_self s.re).trans (Complex.abs_re_le_norm s))
      have h2 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
      linarith
    have hrec : ‖Complex.Gamma s‖ = ‖Complex.Gamma (s + 1)‖ / ‖s‖ := by
      rw [Complex.Gamma_add_one s hs_ne, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hs_ne)]
    rw [hrec]
    calc ‖Complex.Gamma (s + 1)‖ / ‖s‖
        ≤ (C * (1 + |s.im|) ^ (s.re + 1 - 1 / 2) * rexp (-π * |s.im| / 2)) /
            ((1 / 8 : ℝ) * (1 + |s.im|)) :=
          div_le_div₀ (by positivity) hprev (by positivity) hnorm_s
      _ = 8 * C * ((1 + |s.im|) ^ (s.re + 1 - 1 / 2) / (1 + |s.im|)) *
            rexp (-π * |s.im| / 2) := by
          rw [div_mul_eq_div_div_swap, show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num, div_inv_eq_mul]
          ring
      _ = 8 * C * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2) := by
          rw [show s.re + 1 - 1 / 2 = (s.re - 1 / 2) + 1 by ring,
            Real.rpow_add (by positivity), Real.rpow_one, mul_div_cancel_right₀ _ (by positivity)]

theorem exists_norm_chi_factor_le {B : ℝ} (hB : (1 / 2 : ℝ) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ B →
      ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos (π * s / 2)‖ ≤
        C * (1 + |s.im|) ^ (s.re - 1 / 2) := by
  obtain ⟨c₂, hc₂, hst⟩ := exists_norm_Gamma_le_on_strip (B := B) (by linarith)
  refine ⟨2 * c₂, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hGamma := hst s (by linarith) hs_hi
  have h2pi : ‖(2 * (π : ℂ)) ^ (-s)‖ ≤ 1 := by
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  have hcos : ‖Complex.cos (π * s / 2)‖ ≤ rexp (π * |s.im| / 2) := by
    rw [Complex.cos]
    have him1 : (π * s / 2 * I).re = -(π * s.im / 2) := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    have him2 : (-(π * s / 2) * I).re = π * s.im / 2 := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    calc ‖(cexp (π * s / 2 * I) + cexp (-(π * s / 2) * I)) / 2‖
        = ‖cexp (π * s / 2 * I) + cexp (-(π * s / 2) * I)‖ / 2 := by
            rw [norm_div, Complex.norm_ofNat]
      _ ≤ (‖cexp (π * s / 2 * I)‖ + ‖cexp (-(π * s / 2) * I)‖) / 2 := by
            gcongr; exact norm_add_le _ _
      _ = (rexp (-(π * s.im / 2)) + rexp (π * s.im / 2)) / 2 := by
            rw [Complex.norm_exp, Complex.norm_exp, him1, him2]
      _ ≤ (rexp (π * |s.im| / 2) + rexp (π * |s.im| / 2)) / 2 := by
            gcongr
            · have : -s.im ≤ |s.im| := neg_le_abs s.im
              nlinarith [Real.pi_pos]
            · have : s.im ≤ |s.im| := le_abs_self s.im
              nlinarith [Real.pi_pos]
      _ = rexp (π * |s.im| / 2) := by ring
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(2 * (π : ℂ)) ^ (-s)‖ * ‖Complex.Gamma s‖ * ‖Complex.cos (π * s / 2)‖
      ≤ 2 * 1 * (c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2)) *
          rexp (π * |s.im| / 2) := by gcongr
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) *
          (rexp (-π * |s.im| / 2) * rexp (π * |s.im| / 2)) := by ring
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) := by
          rw [← Real.exp_add, show -π * |s.im| / 2 + π * |s.im| / 2 = 0 by ring, Real.exp_zero,
            mul_one]

theorem exists_norm_riemannZeta_le_on_strip (a b : ℝ) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ A := by
  set B : ℝ := max (1 / 2) (max b (1 - a))
  obtain ⟨Cχ, hCχ, hχ⟩ := exists_norm_chi_factor_le (B := B) (le_max_left _ _)
  set C₀ : ℝ := max (4 + 2 * B) (Cχ * (4 + 2 * B))
  set A₀ : ℝ := max 1 (B + 1 / 2)
  refine ⟨C₀, A₀, by positivity, by positivity, fun s hsa hsb him ↦ ?_⟩
  rcases le_or_gt (1 / 2 : ℝ) s.re with hge | hlt
  · have h1 := RiemannZeta.norm_riemannZeta_le_of_half_le_re hge him
    have hsb' : s.re ≤ B := hsb.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    calc ‖riemannZeta s‖ ≤ 4 * (1 + |s.im|) + 2 * B * (1 + |s.im|) := by
            nlinarith [abs_nonneg s.im]
      _ = (4 + 2 * B) * (1 + |s.im|) ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
      _ ≤ C₀ * (1 + |s.im|) ^ A₀ := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_left _ _
  ·
    set w : ℂ := 1 - s
    have hw_re_lo : (1 / 2 : ℝ) ≤ w.re := by simp [w]; linarith
    have hw_re_hi : w.re ≤ B := by
      simp only [w, sub_re, one_re]
      exact (by linarith : 1 - s.re ≤ 1 - a).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hw_im : |w.im| = |s.im| := by simp [w]
    have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h ↦ by
      have := congrArg Complex.re h
      simp only [neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne_one : w ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h
      simp only [w, sub_im, one_im, zero_sub, neg_eq_zero] at this
      rw [this, abs_zero] at him; linarith
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne_one
    rw [show 1 - w = s by simp [w]] at hfe
    rw [hfe, norm_mul]
    have hχ_bd := hχ w hw_re_lo hw_re_hi
    have hζ_bd := RiemannZeta.norm_riemannZeta_le_of_half_le_re hw_re_lo (by rwa [hw_im])
    rw [hw_im] at hχ_bd hζ_bd
    have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    calc ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-w) * Complex.Gamma w * Complex.cos (π * w / 2)‖ *
          ‖riemannZeta w‖
        ≤ (Cχ * (1 + |s.im|) ^ (w.re - 1 / 2)) * ((4 + 2 * B) * (1 + |s.im|)) := by
          gcongr; nlinarith [abs_nonneg s.im]
      _ = (Cχ * (4 + 2 * B)) * (1 + |s.im|) ^ (w.re + 1 / 2) := by
          rw [show (1 + |s.im|) ^ (w.re + 1 / 2) =
            (1 + |s.im|) ^ (w.re - 1 / 2) * (1 + |s.im|) by
              rw [show w.re + 1 / 2 = (w.re - 1 / 2) + 1 by ring,
                Real.rpow_add (by positivity), Real.rpow_one]]
          ring
      _ ≤ C₀ * (1 + |s.im|) ^ A₀ := by
          gcongr
          · exact le_max_right _ _
          · exact (by linarith : w.re + 1 / 2 ≤ B + 1 / 2).trans (le_max_right _ _)



end HuxleyRZ
end FourthMoment

namespace HuxleyLargeValues

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

/- ### 1. Gaussian Mellin Helpers & Entire Regularization of Zeta -/

lemma poly_mul_exp_neg_sq_le (A : ℝ) (_hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ, (1 + |y|) ^ A * rexp (-y ^ 2) ≤ K * rexp (-(1 / 2 : ℝ) * y ^ 2) := by
  set m : ℕ := ⌈A⌉₊
  have hAm : A ≤ (m : ℝ) := Nat.le_ceil A
  set α : ℝ := 1 / (2 * (m : ℝ) + 2)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  refine ⟨(1 / α) ^ m * rexp 1, by positivity, fun y => ?_⟩
  have h1y_ge1 : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hpow : (1 + |y|) ^ A ≤ (1 + |y|) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1y_ge1 hAm
  have hquad : 1 + |y| ≤ 2 + y ^ 2 := by
    have : 0 ≤ (|y| - 1) ^ 2 := sq_nonneg _
    have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith
  have h2y_nn : 0 ≤ 2 + y ^ 2 := by positivity
  have hexp1 : α * (2 + y ^ 2) ≤ rexp (α * (2 + y ^ 2)) := by
    linarith [Real.add_one_le_exp (α * (2 + y ^ 2))]
  have hbase : 1 + |y| ≤ (1 / α) * rexp (α * (2 + y ^ 2)) := by
    calc 1 + |y| ≤ 2 + y ^ 2 := hquad
      _ = (1 / α) * (α * (2 + y ^ 2)) := by field_simp [hα_pos.ne']
      _ ≤ (1 / α) * rexp (α * (2 + y ^ 2)) := mul_le_mul_of_nonneg_left hexp1 (by positivity)
  have hpowm : (1 + |y|) ^ m ≤ (1 / α) ^ m * rexp ((m : ℝ) * α * (2 + y ^ 2)) := by
    calc (1 + |y|) ^ m ≤ ((1 / α) * rexp (α * (2 + y ^ 2))) ^ m :=
          pow_le_pow_left₀ (by positivity) hbase m
      _ = (1 / α) ^ m * (rexp (α * (2 + y ^ 2))) ^ m := mul_pow _ _ _
      _ = (1 / α) ^ m * rexp ((m : ℝ) * (α * (2 + y ^ 2))) := by rw [← Real.exp_nat_mul]
      _ = (1 / α) ^ m * rexp ((m : ℝ) * α * (2 + y ^ 2)) := by congr 2; ring
  have hmα_le : (m : ℝ) * α ≤ 1 / 2 := by
    dsimp [α]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hexp_comb : rexp ((m : ℝ) * α * (2 + y ^ 2)) * rexp (-y ^ 2) ≤
      rexp 1 * rexp (-(1 / 2 : ℝ) * y ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    nlinarith
  calc (1 + |y|) ^ A * rexp (-y ^ 2)
      ≤ (1 + |y|) ^ m * rexp (-y ^ 2) := mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ ≤ ((1 / α) ^ m * rexp ((m : ℝ) * α * (2 + y ^ 2))) * rexp (-y ^ 2) :=
        mul_le_mul_of_nonneg_right hpowm (Real.exp_pos _).le
    _ = (1 / α) ^ m * (rexp ((m : ℝ) * α * (2 + y ^ 2)) * rexp (-y ^ 2)) := by ring
    _ ≤ (1 / α) ^ m * (rexp 1 * rexp (-(1 / 2 : ℝ) * y ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    _ = (1 / α) ^ m * rexp 1 * rexp (-(1 / 2 : ℝ) * y ^ 2) := by ring

lemma tendsto_exp_neg_half_sq (l : Filter ℝ) (hl : Tendsto (fun T : ℝ => |T|) l atTop) :
    Tendsto (fun T : ℝ => rexp (-(1 / 2 : ℝ) * T ^ 2)) l (𝓝 0) := by
  have hsq : Tendsto (fun T : ℝ => (1 / 2 : ℝ) * T ^ 2) l atTop := by
    have habs2 : Tendsto (fun T : ℝ => |T| * |T|) l atTop := hl.atTop_mul_atTop₀ hl
    have hmul : Tendsto (fun T : ℝ => (1 / 2 : ℝ) * (|T| * |T|)) l atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) habs2
    refine hmul.congr fun T => ?_
    rw [← sq, sq_abs]
  have hneg : Tendsto (fun T : ℝ => -((1 / 2 : ℝ) * T ^ 2)) l atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hsq
  exact (Real.tendsto_exp_atBot.comp hneg).congr fun T => by simp [neg_mul]

lemma exists_norm_zetaEntire_le_on_strip :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 →
      ‖riemannZeta₀ s‖ ≤ C * (1 + |s.im|) ^ A := by
  obtain ⟨C1, A1, hC1, hA1, hstrip⟩ := HuxleyRZ.exists_norm_riemannZeta_le_on_strip 0 2
  set K : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {z : ℂ | (0 : ℝ) ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {z : ℂ | z.re ≤ (2 : ℝ)} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {z : ℂ | |z.im| ≤ (1 : ℝ)} := isClosed_le Complex.continuous_im.abs continuous_const
    exact h1.inter (h2.inter h3)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨3, fun z hz => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hz.1] at h
    linarith [hz.2.1, hz.2.2]
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨Mbox, hMbox⟩ := hK_comp.exists_bound_of_continuousOn differentiable_riemannZeta₀.continuous.continuousOn
  set C : ℝ := max (C1 + 1) (max Mbox 1)
  refine ⟨C, A1, by positivity, hA1, fun s hs0 hs2 => ?_⟩
  have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  have hpow_ge1 : (1 : ℝ) ≤ (1 + |s.im|) ^ A1 := Real.one_le_rpow hbase hA1
  by_cases him : 1 ≤ |s.im|
  · have hs1 : s ≠ 1 := by
      intro h; rw [h, Complex.one_im, abs_zero] at him; linarith
    have hinv : ‖1 / (s - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))]
      have h1 := Complex.abs_im_le_norm (s - 1)
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
      linarith
    have hze : riemannZeta₀ s = riemannZeta s - 1 / (s - 1) := by rw [riemannZeta₀, if_neg hs1, one_div]
    rw [hze]
    have htri := norm_sub_le (riemannZeta s) (1 / (s - 1))
    have hz := hstrip s hs0 hs2 him
    have hC_ge : C1 + 1 ≤ C := le_max_left _ _
    have h1 : C1 * (1 + |s.im|) ^ A1 + 1 ≤ (C1 + 1) * (1 + |s.im|) ^ A1 := by nlinarith
    have h2 : (C1 + 1) * (1 + |s.im|) ^ A1 ≤ C * (1 + |s.im|) ^ A1 :=
      mul_le_mul_of_nonneg_right hC_ge (by positivity)
    linarith
  · push Not at him
    have hsK : s ∈ K := ⟨hs0, hs2, him.le⟩
    have hb := hMbox s hsK
    have hC_ge : Mbox ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC_pos : 0 < C := by positivity
    calc ‖riemannZeta₀ s‖ ≤ Mbox := hb
      _ ≤ C := hC_ge
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (1 + |s.im|) ^ A1 := mul_le_mul_of_nonneg_left hpow_ge1 hC_pos.le

lemma norm_riemannZeta_one_sub_it_le {t : ℝ} (ht : 2 ≤ |t|) :
    ‖riemannZeta (1 - I * (t : ℂ))‖ ≤ 11 * Real.log (|t| + 2) := by
  set s : ℂ := 1 - I * (t : ℂ)
  set N : ℕ := ⌊|t|⌋₊
  have hN_ge2 : 2 ≤ N := Nat.le_floor (by norm_num; exact ht)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le : (N : ℝ) ≤ |t| := Nat.floor_le (abs_nonneg t)
  have hN_gt : |t| < (N : ℝ) + 1 := Nat.lt_floor_add_one |t|
  have hs_re : s.re = 1 := by simp [s]
  have hs_im : s.im = -t := by simp [s]
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.im h; rw [hs_im, Complex.one_im] at this
    have ht0 : t = 0 := by linarith
    rw [ht0, abs_zero] at ht; linarith
  have hem := RiemannZeta.norm_riemannZeta_sub_sum_le (N := N) (by omega) (by rw [hs_re]; norm_num) hs1
  rw [hs_re, sub_self, Real.rpow_zero] at hem
  have hsum_le : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 1 + Real.log (|t| + 2) := by
    calc ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          rw [Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re, hs_re,
            Real.rpow_neg_one, one_div]
      _ ≤ 1 + Real.log (N : ℝ) := by simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log N
      _ ≤ 1 + Real.log (|t| + 2) := by
          gcongr; linarith
  have hinv_le : 1 / ‖s - 1‖ ≤ 1 := by
    have hnorm : ‖s - 1‖ = |t| := by
      rw [show s - 1 = -(I * (t : ℂ)) by dsimp [s]; ring, norm_neg, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, div_le_one (by linarith)]; linarith
  have hs_norm : ‖s‖ ≤ 3 * (N : ℝ) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    rw [hs_re, hs_im, abs_one, abs_neg] at h1
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
    linarith
  have hrem_le : ‖s‖ / 1 * (N : ℝ) ^ (-(1 : ℝ)) ≤ 3 := by
    rw [div_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hN_pos]
    exact hs_norm
  have htri := norm_le_norm_sub_add (riemannZeta s) (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (|t| + 2) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact h1.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  linarith

lemma exists_norm_zetaEntire_it_le :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ t : ℝ,
      ‖riemannZeta₀ (I * (t : ℂ))‖ ≤ C0 * (|t| + 2) ^ (1 / 2 : ℝ) * Real.log (|t| + 2) := by
  obtain ⟨Cχ, hCχ_pos, hχ⟩ := HuxleyRZ.exists_norm_chi_factor_le (B := 1) (by norm_num)
  have hcont_t : Continuous (fun t : ℝ => riemannZeta₀ (I * (t : ℂ))) :=
    differentiable_riemannZeta₀.continuous.comp (by fun_prop)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := (2 : ℝ))).exists_bound_of_continuousOn
    (f := fun t : ℝ => riemannZeta₀ (I * (t : ℂ))) hcont_t.continuousOn
  set C0 : ℝ := max (11 * Cχ + 2) (2 * max M0 1)
  refine ⟨C0, by positivity, fun t => ?_⟩
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (|t| + 2) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact h1.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hrpow_ge1 : (1 : ℝ) ≤ (|t| + 2) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  by_cases ht : 2 ≤ |t|
  · set w : ℂ := 1 - I * (t : ℂ)
    have hs_eq : I * (t : ℂ) = 1 - w := by dsimp [w]; ring
    have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h => by
      have := congrArg Complex.re h
      simp only [w, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne1 : w ≠ 1 := fun h => by
      have := congrArg Complex.im h
      simp only [w, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im] at this
      have ht0 : t = 0 := by linarith
      rw [ht0, abs_zero] at ht; linarith
    have hs_ne1 : I * (t : ℂ) ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
    rw [← hs_eq] at hfe
    have hw_re : w.re = 1 := by simp [w]
    have hw_im : |w.im| = |t| := by simp [w]
    have hχ_bd := hχ w (by rw [hw_re]; norm_num) (by rw [hw_re])
    rw [hw_re, hw_im] at hχ_bd
    have h12 : (1 + |t|) ^ ((1 : ℝ) - 1 / 2) ≤ (|t| + 2) ^ (1 / 2 : ℝ) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hζ_bd : ‖riemannZeta (I * (t : ℂ))‖ ≤
        (11 * Cχ) * (|t| + 2) ^ (1 / 2 : ℝ) * Real.log (|t| + 2) := by
      rw [hfe, norm_mul]
      have h1 := hχ_bd.trans (mul_le_mul_of_nonneg_left h12 hCχ_pos.le)
      have h2 := norm_riemannZeta_one_sub_it_le ht
      have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      linarith
    have hinv_le : ‖1 / (I * (t : ℂ) - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hs_ne1))]
      have h := Complex.abs_re_le_norm (I * (t : ℂ) - 1)
      have hre : (I * (t : ℂ) - 1).re = -1 := by simp
      rw [hre, abs_neg, abs_one] at h; exact h
    have hze : riemannZeta₀ (I * (t : ℂ)) =
        riemannZeta (I * (t : ℂ)) - 1 / (I * (t : ℂ) - 1) := by
      rw [riemannZeta₀, if_neg hs_ne1, one_div]
    rw [hze]
    have htri := norm_sub_le (riemannZeta (I * (t : ℂ))) (1 / (I * (t : ℂ) - 1))
    have h1_le : (1 : ℝ) ≤ 2 * (|t| + 2) ^ (1 / 2 : ℝ) * Real.log (|t| + 2) := by nlinarith
    have hC_ge : 11 * Cχ + 2 ≤ C0 := le_max_left _ _
    have hpos : 0 ≤ (|t| + 2) ^ (1 / 2 : ℝ) * Real.log (|t| + 2) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  · push Not at ht
    have ht_mem : t ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp ht.le
    have hb := hM0 t ht_mem
    have hC_ge : 2 * M0 ≤ C0 := by
      have : M0 ≤ max M0 1 := le_max_left _ _
      have : 2 * max M0 1 ≤ C0 := le_max_right _ _
      linarith
    have hhalf : (1 / 2 : ℝ) ≤ (|t| + 2) ^ (1 / 2 : ℝ) * Real.log (|t| + 2) := by nlinarith
    have hC0_pos : 0 < C0 := by positivity
    nlinarith

/- ### 2. Gaussian Weight, Halasz Kernel & Mellin Representation on Re(w) = 2 -/

noncomputable def wGauss (M n : ℕ) : ℝ :=
  if n = 0 then 0 else rexp (-(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4) / (2 * √π)

lemma wGauss_nonneg (M n : ℕ) : 0 ≤ wGauss M n := by
  unfold wGauss; split_ifs
  · exact le_rfl
  · positivity

lemma wGauss_ge_inv_six {M n : ℕ} (hM : 1 ≤ M) (hn : n ∈ Finset.Ioc M (2 * M)) :
    (1 / 6 : ℝ) ≤ wGauss M n := by
  simp only [Finset.mem_Ioc] at hn
  have hn0 : n ≠ 0 := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hrat_lo : (1 : ℝ) ≤ (n : ℝ) / (M : ℝ) := (one_le_div hM_pos).mpr (by exact_mod_cast hn.1.le)
  have hrat_hi : (n : ℝ) / (M : ℝ) ≤ 2 := (div_le_iff₀ hM_pos).mpr (by exact_mod_cast hn.2)
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / (M : ℝ)) := Real.log_nonneg hrat_lo
  have hlog_le : Real.log ((n : ℝ) / (M : ℝ)) ≤ 1 := by
    calc Real.log ((n : ℝ) / (M : ℝ)) ≤ Real.log 2 := Real.log_le_log (by positivity) hrat_hi
      _ ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hexp_ge : (3 / 4 : ℝ) ≤ rexp (-(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4) := by
    have hsq : -(1 / 4 : ℝ) ≤ -(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4 := by nlinarith
    have h1 : (3 / 4 : ℝ) ≤ rexp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    exact h1.trans (Real.exp_le_exp.mpr hsq)
  have hsqrt_pi_le : 2 * √π ≤ 4 := by
    have hpi4 : √π ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
    linarith
  unfold wGauss; rw [if_neg hn0]
  calc (1 / 6 : ℝ) ≤ (3 / 4 : ℝ) / 4 := by norm_num
    _ ≤ rexp (-(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4) / (2 * √π) :=
        div_le_div₀ (by positivity) hexp_ge (by positivity) hsqrt_pi_le

lemma wGauss_le_inv_sq {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) :
    wGauss M n ≤ (M : ℝ) ^ 2 * rexp 4 / (n : ℝ) ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi : (1 : ℝ) ≤ 2 * √π := by
    have : (1 : ℝ) ≤ √π := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
    linarith
  unfold wGauss; rw [if_neg (by omega)]
  have hdiv : rexp (-(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4) / (2 * √π) ≤
      rexp (-(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4) :=
    div_le_self (Real.exp_pos _).le hpi
  refine hdiv.trans ?_
  set L := Real.log ((n : ℝ) / (M : ℝ))
  have hexp_le : rexp (-L ^ 2 / 4) ≤ rexp (4 - 2 * L) := by
    apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (L - 4)]
  refine hexp_le.trans_eq ?_
  rw [Real.exp_sub, show (2 * L : ℝ) = Real.log (((n : ℝ) / (M : ℝ)) ^ 2) by
    rw [Real.log_pow]; ring, Real.exp_log (by positivity), div_pow]
  field_simp [hM_pos.ne', hn_pos.ne']

lemma summable_wGauss_mul (M : ℕ) (hM : 1 ≤ M) (τ : ℝ) :
    Summable (fun n : ℕ => ((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (τ : ℂ)))) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ((M : ℝ) ^ 2 * rexp 4) * (n : ℝ) ^ (-(2 : ℝ)))
    ((Real.summable_nat_rpow.mpr (by norm_num : (-(2 : ℝ)) < -1)).mul_left _) ?_
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [wGauss]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wGauss_nonneg M n),
      Complex.norm_natCast_cpow_of_pos hn]
    have hre : (-(I * (τ : ℂ))).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]
    exact (wGauss_le_inv_sq hM hn).trans_eq (by rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two, div_eq_mul_inv])

noncomputable def HKernel (M : ℕ) (τ : ℝ) : ℂ :=
  ∑' n : ℕ, ((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (τ : ℂ)))

lemma wGauss_term_mellin {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (τ : ℝ) :
    ((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (τ : ℂ))) =
      (1 / (2 * (π : ℂ))) *
        ∫ v : ℝ, (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ))) *
          (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
          cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  set L : ℝ := Real.log ((n : ℝ) / (M : ℝ))
  have hL : (L : ℂ) = Complex.log (n : ℂ) - Complex.log (M : ℂ) := by
    dsimp [L]
    rw [Real.log_div hn_pos.ne' hM_pos.ne', Complex.ofReal_sub,
      ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.ofReal_log hn_pos.le, Complex.ofReal_log hM_pos.le]
  have hpoint : ∀ v : ℝ,
      (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ))) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2) =
      (n : ℂ) ^ (-(I * (τ : ℂ))) *
        cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2 - ((2 : ℂ) + (v : ℂ) * I) * (L : ℂ)) := by
    intro v
    rw [show -((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) =
        -(I * (τ : ℂ)) + -((2 : ℂ) + (v : ℂ) * I) by ring,
      Complex.cpow_add _ _ hn_ne]
    simp only [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hM_ne]
    rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add, hL]
    congr 2; ring
  simp_rw [hpoint]
  have hgl := H3Proof.gauss_line 2 L
  push_cast at hgl
  rw [integral_const_mul, hgl]
  unfold wGauss; rw [if_neg (by omega)]
  have hsq_ne : (√π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq_mul : (√π : ℂ) * (√π : ℂ) = (π : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  rw [Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← hsq_mul]; push_cast; field_simp [hsq_ne]; dsimp only [L]; ring

lemma HKernel_eq_integral_re2 {M : ℕ} (hM : 1 ≤ M) (τ : ℝ) :
    HKernel M τ =
      (1 / (2 * (π : ℂ))) *
        ∫ v : ℝ, riemannZeta ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) *
          (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
          cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  set φ : ℝ → ℂ := fun v =>
    (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) * cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2)
  have hφ_cont : Continuous φ := by
    have hl : Continuous (fun v : ℝ => (2 : ℂ) + (v : ℂ) * I) := by fun_prop
    exact (hl.const_cpow (Or.inl hM_ne)).mul (Complex.continuous_exp.comp (hl.pow 2))
  have hφ_norm : ∀ v : ℝ, ‖φ v‖ = (M : ℝ) ^ 2 * rexp 4 * rexp (-v ^ 2) := by
    intro v; dsimp [φ]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hM, H3Proof.norm_cexp_sq]
    have hr : ((2 : ℂ) + (v : ℂ) * I).re = 2 := by simp
    have hi : ((2 : ℂ) + (v : ℂ) * I).im = v := by simp
    rw [hr, hi, Real.rpow_two, show (2 : ℝ) ^ 2 - v ^ 2 = 4 + (-v ^ 2) by ring, Real.exp_add]; ring
  have hφ_int : Integrable φ := by
    have hdom : Integrable (fun v : ℝ => (M : ℝ) ^ 2 * rexp 4 * rexp (-v ^ 2)) := by
      simpa using (integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos).const_mul ((M : ℝ) ^ 2 * rexp 4)
    exact hdom.mono' hφ_cont.aestronglyMeasurable (Eventually.of_forall fun v => le_of_eq (hφ_norm v))
  set fn : ℕ → ℝ → ℂ := fun n v =>
    if n = 0 then 0 else (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ))) * φ v
  have hfn_norm : ∀ n v, ‖fn n v‖ = (if n = 0 then 0 else (n : ℝ) ^ (-(2 : ℝ))) * ‖φ v‖ := by
    intro n v; dsimp [fn]; split_ifs with h0
    · simp
    · have hn : 0 < n := Nat.pos_of_ne_zero h0
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn]
      have hre : (-((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ))).re = -2 := by simp
      rw [hre]
  have hfn_int : ∀ n, Integrable (fn n) := by
    intro n; by_cases h0 : n = 0
    · have : fn n = 0 := by ext v; simp [fn, h0]
      rw [this]; exact integrable_zero _ _ _
    · have hcont : Continuous (fn n) := by
        have hEq : fn n = fun v : ℝ => (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ))) * φ v := by
          ext v; simp [fn, h0]
        rw [hEq]
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0
        have hl : Continuous (fun v : ℝ => -((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ))) := by fun_prop
        exact (hl.const_cpow (Or.inl hn_ne)).mul hφ_cont
      exact (hφ_int.norm.const_mul ((n : ℝ) ^ (-(2 : ℝ)))).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun v => by rw [hfn_norm, if_neg h0])
  have hsumm_int : Summable (fun n => ∫ v : ℝ, ‖fn n v‖) := by
    have hrew : (fun n : ℕ => ∫ v : ℝ, ‖fn n v‖) =
        fun n : ℕ => (if n = 0 then 0 else (n : ℝ) ^ (-(2 : ℝ))) * ∫ v : ℝ, ‖φ v‖ := by
      ext n; simp_rw [hfn_norm]; exact integral_const_mul _ _
    rw [hrew]
    refine Summable.mul_right _ ?_
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
      (Real.summable_nat_rpow.mpr (by norm_num : (-(2 : ℝ)) < -1))
    split_ifs <;> [positivity; exact le_rfl]
  have hpt : ∀ v : ℝ, riemannZeta ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) * φ v =
      ∑' n : ℕ, fn n v := by
    intro v
    have hre : 1 < ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)).re := by simp
    rw [← LSeries_one_eq_riemannZeta hre]; unfold LSeries; rw [← tsum_mul_right]
    refine tsum_congr fun n => ?_
    dsimp [fn]; rcases eq_or_ne n 0 with rfl | h0
    · simp [LSeries.term]
    · simp only [LSeries.term, h0, ↓reduceIte, Pi.one_apply, div_eq_mul_inv, one_mul, ← Complex.cpow_neg]
  have hswap : ∫ v : ℝ, riemannZeta ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) * φ v =
      ∑' n : ℕ, ∫ v : ℝ, fn n v := by
    simp_rw [hpt]
    refine MeasureTheory.integral_tsum (fun n => (hfn_int n).aestronglyMeasurable) ?_
    have heq : (∑' n : ℕ, ∫⁻ v : ℝ, ‖fn n v‖ₑ) = ENNReal.ofReal (∑' n : ℕ, ∫ v : ℝ, ‖fn n v‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hsumm_int]
      exact tsum_congr fun n => (ofReal_integral_norm_eq_lintegral_enorm (hfn_int n)).symm
    rw [heq]; exact ENNReal.ofReal_ne_top
  have hstep : ∀ n : ℕ,
      ((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (τ : ℂ))) =
        (1 / (2 * (π : ℂ))) * ∫ v : ℝ, fn n v := by
    intro n; rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [wGauss, fn]
    · have hne : n ≠ 0 := by omega
      have hfn_eq : fn n = fun v : ℝ =>
          (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ))) *
            (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
            cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2) := by
        ext v; dsimp [fn, φ]; rw [if_neg hne]; ring
      rw [hfn_eq]; exact wGauss_term_mellin hM hn τ
  unfold HKernel; simp_rw [hstep]; rw [tsum_mul_left, ← hswap]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun v => ?_); dsimp [φ]; ring

/- ### 3. Exact Bound on the Pole Integral -/

lemma norm_pole_integral_le {M : ℕ} (hM : 1 ≤ M) (τ : ℝ) :
    ‖(1 / (2 * (π : ℂ))) *
      ∫ v : ℝ, (1 / ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1)) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2)‖ ≤
      rexp 1 * (M : ℝ) * rexp (-τ ^ 2) + 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  set α : ℂ := (1 : ℂ) - I * (τ : ℂ)
  have hstep1 : ∀ v : ℝ,
      (1 / ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1)) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2) =
      ∫ u : ℝ in Set.Ioi 0,
        cexp (α * (u : ℂ)) *
          cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2 -
            ((2 : ℂ) + (v : ℂ) * I) * (((u - Real.log (M : ℝ) : ℝ) : ℂ))) := by
    intro v
    have hre : 0 < ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1).re := by simp
    rw [← H3Proof.inv_eq_laplace hre, mul_assoc, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [Complex.cpow_def_of_ne_zero hM_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hM_pos.le, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp [α]; push_cast; ring
  simp_rw [hstep1]
  have hjoint : Integrable
      (fun p : ℝ × ℝ => cexp (α * (p.2 : ℂ)) *
        cexp (((2 : ℂ) + (p.1 : ℂ) * I) ^ 2 -
          ((2 : ℂ) + (p.1 : ℂ) * I) * (((p.2 - Real.log (M : ℝ) : ℝ) : ℂ))))
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hf : Integrable (fun v : ℝ => ((M : ℝ) ^ 2 * rexp 4) * rexp (-v ^ 2)) volume := by
      simpa using (integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos).const_mul ((M : ℝ) ^ 2 * rexp 4)
    have hg : Integrable (fun u : ℝ => rexp (-u)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).congr
        (Eventually.of_forall fun u => by dsimp only; rw [neg_one_mul])
    refine (hf.mul_prod hg).mono' (by fun_prop) (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    have hre1 : (α * (p.2 : ℂ)).re = p.2 := by simp [α]
    have hre2 : (((2 : ℂ) + (p.1 : ℂ) * I) ^ 2 -
        ((2 : ℂ) + (p.1 : ℂ) * I) * (((p.2 - Real.log (M : ℝ) : ℝ) : ℂ))).re =
        4 - p.1 ^ 2 - 2 * (p.2 - Real.log (M : ℝ)) := by
      set r : ℝ := p.2 - Real.log (M : ℝ)
      simp only [sq, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat]; ring
    rw [hre1, hre2]
    have hlogM : (M : ℝ) ^ 2 = rexp (2 * Real.log (M : ℝ)) := by
      rw [show (2 * Real.log (M : ℝ) : ℝ) = Real.log ((M : ℝ) ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (by positivity)]
    exact le_of_eq (by rw [hlogM, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring)
  rw [integral_integral_swap hjoint]
  have hinner : ∀ u : ℝ,
      ∫ v : ℝ, cexp (α * (u : ℂ)) *
        cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2 -
          ((2 : ℂ) + (v : ℂ) * I) * (((u - Real.log (M : ℝ) : ℝ) : ℂ))) =
      (√π : ℂ) *
        (cexp (α * (u : ℂ)) * cexp (-(((u - Real.log (M : ℝ) : ℝ) : ℂ)) ^ 2 / 4)) := by
    intro u
    have hgl := H3Proof.gauss_line 2 (u - Real.log (M : ℝ))
    rw [Complex.ofReal_ofNat] at hgl
    rw [integral_const_mul, hgl]; ring
  simp_rw [hinner]
  rw [integral_const_mul]
  set g : ℝ → ℂ := fun y => cexp (α * (y : ℂ) - (y : ℂ) ^ 2 / 4)
  have hshift : ∫ u : ℝ in Set.Ioi 0,
      cexp (α * (u : ℂ)) * cexp (-(((u - Real.log (M : ℝ) : ℝ) : ℂ)) ^ 2 / 4) =
      cexp (α * (Real.log (M : ℝ) : ℂ)) * ∫ y : ℝ in Set.Ioi (-Real.log (M : ℝ)), g y := by
    have hrew : ∀ u : ℝ,
        cexp (α * (u : ℂ)) * cexp (-(((u - Real.log (M : ℝ) : ℝ) : ℂ)) ^ 2 / 4) =
        cexp (α * (Real.log (M : ℝ) : ℂ)) * g (u - Real.log (M : ℝ)) := by
      intro u; dsimp [g]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hrew]; rw [integral_const_mul]; congr 1
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (μ := volume) (fun y => (Set.Ioi (-Real.log (M : ℝ))).indicator g y)
        (-Real.log (M : ℝ))]
    congr 1; ext u; by_cases hu : 0 < u
    · rw [Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hu),
        Set.indicator_of_mem (show u + -Real.log (M : ℝ) ∈ Set.Ioi (-Real.log (M : ℝ)) by simp [hu]),
        sub_eq_add_neg]
    · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu),
        Set.indicator_of_notMem (show u + -Real.log (M : ℝ) ∉ Set.Ioi (-Real.log (M : ℝ)) by simpa using hu)]
  rw [hshift]
  have hg_norm : ∀ y : ℝ, ‖g y‖ = rexp (y - y ^ 2 / 4) := by
    intro y; dsimp [g]; rw [Complex.norm_exp]; congr 1
    have h1 : (α * (y : ℂ)).re = y := by simp [α]
    have h2 : ((y : ℂ) ^ 2 / 4).re = y ^ 2 / 4 := by
      rw [← Complex.ofReal_pow, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div,
        Complex.ofReal_re]
    rw [Complex.sub_re, h1, h2]
  have hg_int : Integrable g := by
    have hdom : Integrable (fun y : ℝ => rexp 2 * rexp (-(1 / 8 : ℝ) * y ^ 2)) :=
      (integrable_exp_neg_mul_sq (b := (1 / 8 : ℝ)) (by norm_num)).const_mul (rexp 2)
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [hg_norm, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y - 4)])
  have hsplit : ∫ y : ℝ in Set.Ioi (-Real.log (M : ℝ)), g y =
      (∫ y : ℝ, g y) - ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), g y :=
    eq_sub_of_add_eq' (intervalIntegral.integral_Iic_add_Ioi (b := -Real.log (M : ℝ))
      hg_int.integrableOn hg_int.integrableOn)
  have hfull : ∫ y : ℝ, g y = (2 * √π : ℂ) * cexp (α ^ 2) := by
    have hrew : g = fun y : ℝ => cexp ((-(1 / 4 : ℂ)) * (y : ℂ) ^ 2 + α * (y : ℂ) + 0) := by
      ext y; dsimp [g]; congr 1; ring
    rw [hrew, integral_cexp_quadratic (by norm_num : (-(1 / 4 : ℂ)).re < 0)]
    have hsq : ((π : ℂ) / -(-(1 / 4 : ℂ))) ^ (1 / 2 : ℂ) = (2 * √π : ℂ) := by
      have h4pi : (4 * π : ℝ) ^ (1 / 2 : ℝ) = 2 * √π := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
        have h4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]
      rw [neg_neg, show (π : ℂ) / (1 / 4 : ℂ) = (((4 * π : ℝ) : ℂ)) by push_cast; ring,
        show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity), h4pi]
      push_cast; ring
    rw [hsq]; congr 1; congr 1; ring
  have htail : ‖∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), g y‖ ≤ (1 / (M : ℝ)) * (2 * √π) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom_int : Integrable (fun y : ℝ => (1 / (M : ℝ)) * rexp (-y ^ 2 / 4)) :=
      H3Proof.integrable_gauss4.const_mul (1 / (M : ℝ))
    have hmono : ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), ‖g y‖ ≤
        ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), (1 / (M : ℝ)) * rexp (-y ^ 2 / 4) := by
      refine setIntegral_mono_on hg_int.norm.integrableOn hdom_int.integrableOn measurableSet_Iic
        fun y hy => ?_
      rw [hg_norm, show y - y ^ 2 / 4 = y + (-y ^ 2 / 4) by ring, Real.exp_add]
      have hy_le : y ≤ -Real.log (M : ℝ) := hy
      have hexp_y : rexp y ≤ 1 / (M : ℝ) := by
        calc rexp y ≤ rexp (-Real.log (M : ℝ)) := Real.exp_le_exp.mpr hy_le
          _ = 1 / (M : ℝ) := by rw [Real.exp_neg, Real.exp_log hM_pos, one_div]
      exact mul_le_mul_of_nonneg_right hexp_y (Real.exp_pos _).le
    refine hmono.trans ?_
    calc ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), (1 / (M : ℝ)) * rexp (-y ^ 2 / 4)
        ≤ ∫ y : ℝ, (1 / (M : ℝ)) * rexp (-y ^ 2 / 4) :=
          setIntegral_le_integral hdom_int (Eventually.of_forall fun y => by positivity)
      _ = (1 / (M : ℝ)) * (2 * √π) := by rw [integral_const_mul, H3Proof.integral_gauss4]
  have hM_norm : ‖cexp (α * (Real.log (M : ℝ) : ℂ))‖ = (M : ℝ) := by
    rw [Complex.norm_exp]
    have hre : (α * (Real.log (M : ℝ) : ℂ)).re = Real.log (M : ℝ) := by
      set r : ℝ := Real.log (M : ℝ)
      simp only [α, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]; ring
    rw [hre, Real.exp_log hM_pos]
  have hα2_norm : ‖cexp (α ^ 2)‖ = rexp 1 * rexp (-τ ^ 2) := by
    rw [Complex.norm_exp]
    have hre : (α ^ 2).re = 1 + (-τ ^ 2) := by dsimp [α]; simp [sq, Complex.mul_re]; ring
    rw [hre, Real.exp_add]
  have hpref : ‖(1 / (2 * (π : ℂ))) * ((√π : ℂ) *
      cexp (α * (Real.log (M : ℝ) : ℂ)))‖ = (M : ℝ) / (2 * √π) := by
    rw [norm_mul, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos), hM_norm]
    have hsq_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    have hsq2 : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
    field_simp [Real.pi_pos.ne', hsq_pos.ne']; linarith
  have hrearr : (1 / (2 * (π : ℂ))) *
      ((√π : ℂ) *
        (cexp (α * (Real.log (M : ℝ) : ℂ)) * ∫ y : ℝ in Set.Ioi (-Real.log (M : ℝ)), g y)) =
      ((1 / (2 * (π : ℂ))) * ((√π : ℂ) *
        cexp (α * (Real.log (M : ℝ) : ℂ)))) *
      ∫ y : ℝ in Set.Ioi (-Real.log (M : ℝ)), g y := by ring
  rw [hrearr, norm_mul, hpref, hsplit]
  have htri : ‖(∫ y : ℝ, g y) - ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), g y‖ ≤
      (2 * √π) * (rexp 1 * rexp (-τ ^ 2)) +
      (1 / (M : ℝ)) * (2 * √π) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ htail)
    rw [hfull, norm_mul, hα2_norm]
    have h2sq : ‖(2 * √π : ℂ)‖ = 2 * √π := by
      rw [show (2 * √π : ℂ) = ((2 * √π : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [h2sq]
  have hsq_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  calc (M : ℝ) / (2 * √π) *
        ‖(∫ y : ℝ, g y) - ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), g y‖
      ≤ (M : ℝ) / (2 * √π) *
        ((2 * √π) * (rexp 1 * rexp (-τ ^ 2)) +
          (1 / (M : ℝ)) * (2 * √π)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = rexp 1 * (M : ℝ) * rexp (-τ ^ 2) + 1 := by field_simp [hM_pos.ne', hsq_pos.ne']

/- ### 4. Holomorphic Line Shift Re(w) = 2 -> Re(w) = 0 & Reflection Kernel Bound -/

lemma shift_line_holomorphic (f : ℂ → ℂ) (xl xr : ℝ) (hlr : xl ≤ xr)
    (hdiff : ∀ w : ℂ, xl ≤ w.re → w.re ≤ xr → DifferentiableAt ℂ f w)
    (hR : Integrable (fun v : ℝ => f ((xr : ℂ) + (v : ℂ) * I)))
    (hL : Integrable (fun v : ℝ => f ((xl : ℂ) + (v : ℂ) * I)))
    (htop : Tendsto (fun T : ℝ => ∫ x in xl..xr, f ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x in xl..xr, f ((x : ℂ) + (T : ℂ) * I)) atBot (𝓝 0)) :
    ∫ v : ℝ, f ((xr : ℂ) + (v : ℂ) * I) = ∫ v : ℝ, f ((xl : ℂ) + (v : ℂ) * I) := by
  set D : ℝ → ℂ := fun y => f ((xr : ℂ) + (y : ℂ) * I) - f ((xl : ℂ) + (y : ℂ) * I)
  have hDi : Integrable D := hR.sub hL
  have hrect : ∀ T : ℝ, 0 ≤ T →
      I * ∫ y in (-T)..T, D y =
        (∫ x in xl..xr, f ((x : ℂ) + (T : ℂ) * I)) -
          ∫ x in xl..xr, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I) := by
    intro T hT
    have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨xl, -T⟩ ⟨xr, T⟩
      (fun w hw => by
        have h1 : w.re ∈ Set.uIcc xl xr := hw.1
        rw [Set.uIcc_of_le hlr] at h1
        exact (hdiff w h1.1 h1.2).differentiableWithinAt)
    dsimp only at hC
    rw [intervalIntegral.integral_sub hR.intervalIntegrable hL.intervalIntegrable]
    rw [smul_eq_mul, smul_eq_mul] at hC
    linear_combination hC
  have h1 : Tendsto (fun T : ℝ => I * ∫ y in (-T)..T, D y) atTop
      (𝓝 (I * ∫ v : ℝ, D v)) :=
    (intervalIntegral_tendsto_integral hDi tendsto_neg_atTop_atBot tendsto_id).const_mul I
  have h2 : Tendsto (fun T : ℝ => I * ∫ y in (-T)..T, D y) atTop (𝓝 (0 - 0)) := by
    refine (htop.sub (hbot.comp tendsto_neg_atTop_atBot)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact (hrect T hT).symm
  have hzero : I * ∫ v : ℝ, D v = 0 := by simpa using tendsto_nhds_unique h1 h2
  have hDz : ∫ v : ℝ, D v = 0 := (mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero
  rw [integral_sub hR hL] at hDz
  exact sub_eq_zero.mp hDz

theorem HKernel_reflection_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (τ : ℝ), 1 ≤ M →
      ‖HKernel M τ‖ ≤
        C * ((M : ℝ) * rexp (-τ ^ 2) + (|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := exists_norm_zetaEntire_it_le
  obtain ⟨Cst, Ast, hCst_pos, hAst_nn, hst⟩ := exists_norm_zetaEntire_le_on_strip
  obtain ⟨Kp, hKp_pos, hKp⟩ := poly_mul_exp_neg_sq_le Ast hAst_nn
  have hv_int : Integrable (fun v : ℝ => (|v| + 2) ^ 2 * rexp (-v ^ 2)) := by
    have h0 : Integrable (fun v : ℝ => rexp (-v ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos
    have h1 : Integrable (fun v : ℝ => |v| * rexp (-v ^ 2)) := by
      refine (integrable_mul_exp_neg_mul_sq (b := (1 : ℝ)) one_pos).norm.congr (Eventually.of_forall fun v => ?_)
      simp [norm_mul, abs_of_pos (Real.exp_pos _)]
    have h2 : Integrable (fun v : ℝ => v ^ 2 * rexp (-v ^ 2)) := by
      have hdom : Integrable (fun v : ℝ => 4 * rexp (-(1 / 2 : ℝ) * v ^ 2)) :=
        (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).const_mul 4
      refine hdom.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hexp : (1 / 2 : ℝ) * v ^ 2 ≤ rexp ((1 / 2 : ℝ) * v ^ 2) := by
        linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * v ^ 2)]
      have hsplit : rexp (-v ^ 2) = rexp (-(1 / 2 : ℝ) * v ^ 2) * rexp (-(1 / 2 : ℝ) * v ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hprod : v ^ 2 * rexp (-(1 / 2 : ℝ) * v ^ 2) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) * v ^ 2 * rexp (-(1 / 2 : ℝ) * v ^ 2) ≤ 1 := by
          rw [show -(1 / 2 : ℝ) * v ^ 2 = -((1 / 2 : ℝ) * v ^ 2) by ring, Real.exp_neg,
            ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          exact hexp
        linarith
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * v ^ 2)]
    refine ((h2.add (h1.const_mul 4)).add (h0.const_mul 4)).congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.add_apply]; rw [← sq_abs v]; ring
  set J : ℝ := ∫ v : ℝ, (|v| + 2) ^ 2 * rexp (-v ^ 2)
  have hJ_nn : 0 ≤ J := integral_nonneg fun v => by positivity
  set C : ℝ := max (rexp 1 + 1) (2 + 3 * C0 * J + 1)
  refine ⟨C, by positivity, fun M τ hM => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  rw [HKernel_eq_integral_re2 hM τ]
  set F : ℂ → ℂ := fun w =>
    riemannZeta₀ (w + I * (τ : ℂ)) * (M : ℂ) ^ w * cexp (w ^ 2)
  set P : ℝ → ℂ := fun v =>
    (1 / ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1)) *
      (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
      cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2)
  have hsplit_fn : ∀ v : ℝ,
      riemannZeta ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2) =
      P v + F ((2 : ℂ) + (v : ℂ) * I) := by
    intro v
    have hne1 : (2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this
    have hze : riemannZeta₀ ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) =
        riemannZeta ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) -
          1 / ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1) := by
      rw [riemannZeta₀, if_neg hne1, one_div]
    dsimp [P, F]; rw [hze]; ring
  have hP_int : Integrable P := by
    have hcont : Continuous P := by
      have hl : Continuous (fun v : ℝ => (2 : ℂ) + (v : ℂ) * I) := by fun_prop
      have hden : ∀ v : ℝ, (2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1 ≠ 0 := by
        intro v h; have := congrArg Complex.re h; simp at this; norm_num at this
      exact ((continuous_const.div (by fun_prop) hden).mul
        (hl.const_cpow (Or.inl hM_ne))).mul (Complex.continuous_exp.comp (hl.pow 2))
    have hdom : Integrable (fun v : ℝ => (M : ℝ) ^ 2 * rexp 4 * rexp (-v ^ 2)) := by
      simpa using (integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos).const_mul ((M : ℝ) ^ 2 * rexp 4)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    dsimp [P]
    rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hM, H3Proof.norm_cexp_sq]
    have hge1 : (1 : ℝ) ≤ ‖(2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1‖ := by
      have := Complex.abs_re_le_norm ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1)
      have hr : ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1).re = 1 := by simp; norm_num
      rw [hr, abs_one] at this; exact this
    have hdiv1 : 1 / ‖(2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1‖ ≤ 1 :=
      (div_le_one (by linarith)).mpr hge1
    have hr : ((2 : ℂ) + (v : ℂ) * I).re = 2 := by simp
    have hi : ((2 : ℂ) + (v : ℂ) * I).im = v := by simp
    rw [hr, hi, Real.rpow_two, show (2 : ℝ) ^ 2 - v ^ 2 = 4 + (-v ^ 2) by ring, Real.exp_add]
    have hnn : 0 ≤ (M : ℝ) ^ 2 * (rexp 4 * rexp (-v ^ 2)) := by positivity
    nlinarith
  have hF_diff : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 2 → DifferentiableAt ℂ F w := by
    intro w _ _
    have h1 : DifferentiableAt ℂ (fun z : ℂ => riemannZeta₀ (z + I * (τ : ℂ))) w :=
      DifferentiableAt.comp (g := riemannZeta₀) w (differentiable_riemannZeta₀ _)
        (differentiableAt_id.add (differentiableAt_const _))
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (M : ℂ) ^ z) w :=
      differentiableAt_id.const_cpow (Or.inl hM_ne)
    have h3 : DifferentiableAt ℂ (fun z : ℂ => cexp (z ^ 2)) w :=
      Complex.differentiableAt_exp.comp w (differentiableAt_id.pow 2)
    exact (h1.mul h2).mul h3
  set Cfac : ℝ := Cst * (1 + |τ|) ^ Ast * (M : ℝ) ^ 2 * rexp 4 * Kp
  have hF_strip : ∀ x y : ℝ, 0 ≤ x → x ≤ 2 →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ Cfac * rexp (-(1 / 2 : ℝ) * y ^ 2) := by
    intro x y hx0 hx2
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hM, H3Proof.norm_cexp_sq]
    have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
    have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
    rw [hre, him]
    have hsre : (((x : ℂ) + (y : ℂ) * I) + I * (τ : ℂ)).re = x := by simp
    have hsim : (((x : ℂ) + (y : ℂ) * I) + I * (τ : ℂ)).im = y + τ := by simp
    have hz := hst ((x : ℂ) + (y : ℂ) * I + I * (τ : ℂ)) (by rwa [hsre]) (by rwa [hsre])
    rw [hsim] at hz
    have hfac : 1 + |y + τ| ≤ (1 + |τ|) * (1 + |y|) := by
      have := abs_add_le y τ; nlinarith [abs_nonneg τ, abs_nonneg y]
    have hpow_fac : (1 + |y + τ|) ^ Ast ≤ (1 + |τ|) ^ Ast * (1 + |y|) ^ Ast := by
      calc (1 + |y + τ|) ^ Ast ≤ ((1 + |τ|) * (1 + |y|)) ^ Ast :=
            Real.rpow_le_rpow (by positivity) hfac hAst_nn
        _ = (1 + |τ|) ^ Ast * (1 + |y|) ^ Ast := Real.mul_rpow (by positivity) (by positivity)
    have hMx : (M : ℝ) ^ x ≤ (M : ℝ) ^ 2 := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) hx2
    have hexp : rexp (x ^ 2 - y ^ 2) ≤ rexp 4 * rexp (-y ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    have hk := hKp y
    calc ‖riemannZeta₀ ((x : ℂ) + (y : ℂ) * I + I * (τ : ℂ))‖ *
          (M : ℝ) ^ x * rexp (x ^ 2 - y ^ 2)
        ≤ (Cst * ((1 + |τ|) ^ Ast * (1 + |y|) ^ Ast)) * (M : ℝ) ^ 2 * (rexp 4 * rexp (-y ^ 2)) := by
          gcongr; exact hz.trans (mul_le_mul_of_nonneg_left hpow_fac hCst_pos.le)
      _ = (Cst * (1 + |τ|) ^ Ast * (M : ℝ) ^ 2 * rexp 4) * ((1 + |y|) ^ Ast * rexp (-y ^ 2)) := by ring
      _ ≤ (Cst * (1 + |τ|) ^ Ast * (M : ℝ) ^ 2 * rexp 4) * (Kp * rexp (-(1 / 2 : ℝ) * y ^ 2)) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = Cfac * rexp (-(1 / 2 : ℝ) * y ^ 2) := by dsimp [Cfac]; ring
  have hF_line_int : ∀ x : ℝ, 0 ≤ x → x ≤ 2 →
      Integrable (fun v : ℝ => F ((x : ℂ) + (v : ℂ) * I)) := by
    intro x hx0 hx2
    have hcont : Continuous (fun v : ℝ => F ((x : ℂ) + (v : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun v =>
        ContinuousAt.comp (g := F) (f := fun u : ℝ => (x : ℂ) + (u : ℂ) * I)
          (hF_diff ((x : ℂ) + (v : ℂ) * I) (by simp; exact hx0) (by simp; exact hx2)).continuousAt
          (by fun_prop)
    exact ((integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).const_mul Cfac).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun v => hF_strip x v hx0 hx2)
  have hF_horiz : ∀ (l : Filter ℝ), Tendsto (fun T : ℝ => |T|) l atTop →
      Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..(2 : ℝ), F ((x : ℂ) + (T : ℂ) * I)) l (𝓝 0) := by
    intro l hl
    have hlim : Tendsto (fun T : ℝ => (Cfac * |(2 : ℝ) - 0|) * rexp (-(1 / 2 : ℝ) * T ^ 2)) l (𝓝 0) := by
      simpa using (tendsto_exp_neg_half_sq l hl).const_mul (Cfac * |(2 : ℝ) - 0|)
    refine squeeze_zero_norm' (Eventually.of_forall fun T => ?_) hlim
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (2 : ℝ))
      (f := fun x : ℝ => F ((x : ℂ) + (T : ℂ) * I))
      (C := Cfac * rexp (-(1 / 2 : ℝ) * T ^ 2))
      (fun x hx => by rw [Set.uIoc_of_le (by norm_num)] at hx; exact hF_strip x T hx.1.le hx.2)
    refine hbd.trans_eq ?_; ring
  have hshift_F : ∫ v : ℝ, F ((2 : ℂ) + (v : ℂ) * I) =
      ∫ v : ℝ, F ((0 : ℂ) + (v : ℂ) * I) := by
    have h := shift_line_holomorphic F 0 2 (by norm_num) hF_diff
      (by simpa using hF_line_int 2 (by norm_num) le_rfl)
      (by simpa using hF_line_int 0 le_rfl (by norm_num))
      (hF_horiz atTop tendsto_abs_atTop_atTop)
      (hF_horiz atBot tendsto_abs_atBot_atTop)
    simpa using h
  have hint_eq : ∫ v : ℝ, riemannZeta ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2) =
      (∫ v : ℝ, P v) + ∫ v : ℝ, F ((0 : ℂ) + (v : ℂ) * I) := by
    simp_rw [hsplit_fn]
    rw [integral_add hP_int (by simpa using hF_line_int 2 (by norm_num) le_rfl), hshift_F]
  rw [hint_eq, mul_add]
  have hF_zero_bd : ‖(1 / (2 * (π : ℂ))) * ∫ v : ℝ, F ((0 : ℂ) + (v : ℂ) * I)‖ ≤
      3 * C0 * J * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) := by
    have hpref : ‖(1 / (2 * (π : ℂ)))‖ ≤ 1 := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    rw [norm_mul]
    have hpt_bd : ∀ v : ℝ,
        ‖F ((0 : ℂ) + (v : ℂ) * I)‖ ≤
          (3 * C0 * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2))) *
          ((|v| + 2) ^ 2 * rexp (-v ^ 2)) := by
      intro v
      dsimp [F]
      rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hM, H3Proof.norm_cexp_sq]
      have hr : ((0 : ℂ) + (v : ℂ) * I).re = 0 := by simp
      have hi : ((0 : ℂ) + (v : ℂ) * I).im = v := by simp
      rw [hr, hi, Real.rpow_zero, mul_one, show (0 : ℝ) ^ 2 - v ^ 2 = -v ^ 2 by ring]
      have hs_eq : (0 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) =
          I * ((τ + v : ℝ) : ℂ) := by push_cast; ring
      rw [hs_eq]
      have hzr := hC0 (τ + v)
      have hfac : |τ + v| + 2 ≤ (|τ| + 2) * (|v| + 2) := by
        have := abs_add_le τ v; nlinarith [abs_nonneg τ, abs_nonneg v]
      have hrpow_fac : (|τ + v| + 2) ^ (1 / 2 : ℝ) ≤ (|τ| + 2) ^ (1 / 2 : ℝ) * (|v| + 2) := by
        calc (|τ + v| + 2) ^ (1 / 2 : ℝ)
            ≤ ((|τ| + 2) * (|v| + 2)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hfac (by norm_num)
          _ = (|τ| + 2) ^ (1 / 2 : ℝ) * (|v| + 2) ^ (1 / 2 : ℝ) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ (|τ| + 2) ^ (1 / 2 : ℝ) * (|v| + 2) := by
              gcongr
              calc (|v| + 2) ^ (1 / 2 : ℝ) ≤ (|v| + 2) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v]) (by norm_num)
                _ = |v| + 2 := Real.rpow_one _
      have hlog_fac : Real.log (|τ + v| + 2) ≤ 3 * Real.log (|τ| + 2) * (|v| + 2) := by
        have h1 : Real.log (|τ + v| + 2) ≤ Real.log (|τ| + 2) + Real.log (|v| + 2) := by
          calc Real.log (|τ + v| + 2) ≤ Real.log ((|τ| + 2) * (|v| + 2)) :=
                Real.log_le_log (by positivity) hfac
            _ = Real.log (|τ| + 2) + Real.log (|v| + 2) := Real.log_mul (by positivity) (by positivity)
        have hlt_v : Real.log (|v| + 2) ≤ |v| + 2 := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < |v| + 2 by positivity)]
        have hlogτ : (1 / 2 : ℝ) ≤ Real.log (|τ| + 2) := by
          have : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          exact this.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg τ]))
        nlinarith [abs_nonneg v]
      have hlog_nn : 0 ≤ Real.log (|τ + v| + 2) := Real.log_nonneg (by linarith [abs_nonneg (τ + v)])
      have hprod_le : (|τ + v| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ + v| + 2) ≤
          3 * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) * (|v| + 2) ^ 2 := by
        have hmul := mul_le_mul hrpow_fac hlog_fac hlog_nn (by positivity)
        linarith
      have hzr2 : ‖riemannZeta₀ (I * ((τ + v : ℝ) : ℂ))‖ ≤
          3 * C0 * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) * (|v| + 2) ^ 2 := by
        calc ‖riemannZeta₀ (I * ((τ + v : ℝ) : ℂ))‖
            ≤ C0 * ((|τ + v| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ + v| + 2)) := by linarith
          _ ≤ C0 * (3 * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) * (|v| + 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hprod_le hC0_pos.le
          _ = _ := by ring
      calc ‖riemannZeta₀ (I * ((τ + v : ℝ) : ℂ))‖ * rexp (-v ^ 2)
          ≤ (3 * C0 * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) * (|v| + 2) ^ 2) *
              rexp (-v ^ 2) := mul_le_mul_of_nonneg_right hzr2 (Real.exp_pos _).le
        _ = _ := by ring
    have hint_bd : ‖∫ v : ℝ, F ((0 : ℂ) + (v : ℂ) * I)‖ ≤
        3 * C0 * J * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom_int := hv_int.const_mul (3 * C0 * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)))
      have hmono := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        hdom_int (Eventually.of_forall hpt_bd)
      rw [integral_const_mul] at hmono
      linarith
    have hnn : 0 ≤ ‖∫ v : ℝ, F ((0 : ℂ) + (v : ℂ) * I)‖ := norm_nonneg _
    nlinarith
  have hP_bd := norm_pole_integral_le hM τ
  have h1_le : (1 : ℝ) ≤ 2 * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) := by
    have h2 : (1 : ℝ) ≤ (|τ| + 2) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg τ]) (by norm_num)
    have h3 : (1 / 2 : ℝ) ≤ Real.log (|τ| + 2) := by
      have : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      exact this.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg τ]))
    nlinarith
  have hC1 : rexp 1 ≤ C := le_trans (by linarith) (le_max_left _ _)
  have hC2 : 2 + 3 * C0 * J ≤ C := le_trans (by linarith) (le_max_right _ _)
  have htri := norm_add_le ((1 / (2 * (π : ℂ))) * ∫ v : ℝ, P v)
    ((1 / (2 * (π : ℂ))) * ∫ v : ℝ, F ((0 : ℂ) + (v : ℂ) * I))
  have hposA : 0 ≤ (M : ℝ) * rexp (-τ ^ 2) := by positivity
  have hposB : 0 ≤ (|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [abs_nonneg τ]))
  nlinarith

/- ### 5. Halasz Duality + T0 Subdivision -> Huxley Large Values Bound -/

lemma sum_exp_neg_sq_separated (W : Finset ℝ)
    (hsep : ∀ t1 ∈ W, ∀ t2 ∈ W, t1 ≠ t2 → 1 ≤ |t1 - t2|) (t1 : ℝ) :
    ∑ t2 ∈ W, rexp (-(t1 - t2) ^ 2) ≤ 4 := by
  by_cases hne : W.Nonempty
  · set K : ℕ := (W.image (fun t2 => ⌊|t1 - t2|⌋₊)).max' (hne.image _) + 1
    have hpart : ∑ t2 ∈ W, rexp (-(t1 - t2) ^ 2) =
        ∑ k ∈ Finset.range K,
          ∑ t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k), rexp (-(t1 - t2) ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := W) (t := Finset.range K)
        (g := fun t2 => ⌊|t1 - t2|⌋₊)]
      intro t2 ht2; rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_max' (W.image (fun t2 => ⌊|t1 - t2|⌋₊))
        ⌊|t1 - t2|⌋₊ (Finset.mem_image_of_mem _ ht2))
    rw [hpart]
    have hfiber_card : ∀ k : ℕ, (W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k)).card ≤ 2 := by
      intro k
      set F := W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k)
      set Fp := F.filter (fun t2 => t1 ≤ t2)
      set Fm := F.filter (fun t2 => t2 < t1)
      have hunion : F = Fp ∪ Fm := by
        ext x; simp only [Fp, Fm, Finset.mem_union, Finset.mem_filter]; constructor
        · intro hx; by_cases h : t1 ≤ x; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, lt_of_not_ge h⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hp1 : Fp.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        by_contra hab; simp only [Fp, F, Finset.mem_filter] at ha hb
        have hsep_ab := hsep a ha.1.1 b hb.1.1 hab
        have hka1 : (k : ℝ) ≤ |t1 - a| := by rw [← ha.1.2]; exact Nat.floor_le (abs_nonneg _)
        have hka2 : |t1 - a| < (k : ℝ) + 1 := by rw [← ha.1.2]; exact Nat.lt_floor_add_one _
        have hkb1 : (k : ℝ) ≤ |t1 - b| := by rw [← hb.1.2]; exact Nat.floor_le (abs_nonneg _)
        have hkb2 : |t1 - b| < (k : ℝ) + 1 := by rw [← hb.1.2]; exact Nat.lt_floor_add_one _
        rw [abs_of_nonpos (by linarith)] at hka1 hka2 hkb1 hkb2
        have : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith
      have hm1 : Fm.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        by_contra hab; simp only [Fm, F, Finset.mem_filter] at ha hb
        have hsep_ab := hsep a ha.1.1 b hb.1.1 hab
        have hka1 : (k : ℝ) ≤ |t1 - a| := by rw [← ha.1.2]; exact Nat.floor_le (abs_nonneg _)
        have hka2 : |t1 - a| < (k : ℝ) + 1 := by rw [← ha.1.2]; exact Nat.lt_floor_add_one _
        have hkb1 : (k : ℝ) ≤ |t1 - b| := by rw [← hb.1.2]; exact Nat.floor_le (abs_nonneg _)
        have hkb2 : |t1 - b| < (k : ℝ) + 1 := by rw [← hb.1.2]; exact Nat.lt_floor_add_one _
        rw [abs_of_pos (by linarith)] at hka1 hka2 hkb1 hkb2
        have : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith
      calc F.card = (Fp ∪ Fm).card := by rw [hunion]
        _ ≤ Fp.card + Fm.card := Finset.card_union_le _ _
        _ ≤ 2 := by omega
    have hfiber_sum : ∀ k ∈ Finset.range K,
        ∑ t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k), rexp (-(t1 - t2) ^ 2) ≤
          2 * (rexp (-1)) ^ k := by
      intro k _
      have hterm : ∀ t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k),
          rexp (-(t1 - t2) ^ 2) ≤ (rexp (-1)) ^ k := by
        intro t2 ht2
        have hk : ⌊|t1 - t2|⌋₊ = k := (Finset.mem_filter.mp ht2).2
        have hkle : (k : ℝ) ≤ |t1 - t2| := by rw [← hk]; exact Nat.floor_le (abs_nonneg _)
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
        have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : k ≤ k * k := Nat.le_mul_self k
          exact_mod_cast (by simpa [sq] using this : k ≤ k ^ 2)
        have hsq : (k : ℝ) ^ 2 ≤ (t1 - t2) ^ 2 := by
          rw [← sq_abs (t1 - t2)]; exact pow_le_pow_left₀ (Nat.cast_nonneg k) hkle 2
        linarith
      calc ∑ t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k), rexp (-(t1 - t2) ^ 2)
          ≤ ∑ _t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k), (rexp (-1)) ^ k :=
            Finset.sum_le_sum hterm
        _ = ((W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k)).card : ℝ) * (rexp (-1)) ^ k := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (rexp (-1)) ^ k := by gcongr; exact_mod_cast hfiber_card k
    calc ∑ k ∈ Finset.range K,
            ∑ t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k), rexp (-(t1 - t2) ^ 2)
        ≤ ∑ k ∈ Finset.range K, 2 * (rexp (-1)) ^ k := Finset.sum_le_sum hfiber_sum
      _ = 2 * ∑ k ∈ Finset.range K, (rexp (-1)) ^ k := by rw [Finset.mul_sum]
      _ ≤ 2 * (1 / (1 - rexp (-1))) := by
          gcongr
          have hr_lt : rexp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
          have hr_nn : 0 ≤ rexp (-1) := (Real.exp_pos _).le
          rw [geom_sum_eq hr_lt.ne]
          have h1 : ((rexp (-1)) ^ K - 1) / (rexp (-1) - 1) =
              (1 - (rexp (-1)) ^ K) / (1 - rexp (-1)) := by
            field_simp [sub_ne_zero.mpr hr_lt.ne, sub_ne_zero.mpr hr_lt.ne']; ring
          rw [h1]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn K]) (by linarith)
      _ ≤ 4 := by
          have he : rexp (-1) ≤ 1 / 2 := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
            linarith [Real.add_one_le_exp (1 : ℝ)]
          have h1 : 1 / (1 - rexp (-1)) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty]; norm_num

lemma halasz_duality_interval {C_H : ℝ} (hCH_pos : 0 < C_H)
    (hCH : ∀ (M : ℕ) (τ : ℝ), 1 ≤ M →
      ‖HKernel M τ‖ ≤
        C_H * ((M : ℝ) * rexp (-τ ^ 2) + (|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)))
    {M : ℕ} (hM : 1 ≤ M) (a : ℕ → ℂ) {T1 T0 V : ℝ} (hT0 : 0 ≤ T0) (hV : 0 < V)
    (W0 : Finset ℝ) (hW0_rng : ∀ t ∈ W0, T1 ≤ t ∧ t ≤ T1 + T0)
    (hW0_sep : ∀ t1 ∈ W0, ∀ t2 ∈ W0, t1 ≠ t2 → 1 ≤ |t1 - t2|)
    (hW0_val : ∀ t ∈ W0, V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(I * (t : ℂ)))‖) :
    let G := ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2
    ((W0.card : ℝ) * V) ^ 2 ≤
      24 * C_H * G * (M : ℝ) * (W0.card : ℝ) +
        6 * C_H * G * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) * (W0.card : ℝ) ^ 2 := by
  intro G
  set D : ℝ → ℂ := fun t => ∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(I * (t : ℂ)))
  set c : ℝ → ℂ := fun t => if D t = 0 then 1 else starRingEnd ℂ (D t) / ((‖D t‖ : ℝ) : ℂ)
  have hc_norm : ∀ t : ℝ, ‖c t‖ = 1 := by
    intro t; dsimp [c]; split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
  have hc_mul : ∀ t : ℝ, (c t * D t).re = ‖D t‖ := by
    intro t; dsimp [c]; split_ifs with h0
    · simp [h0]
    · have h1 : starRingEnd ℂ (D t) * D t = ((‖D t‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [div_mul_eq_mul_div, h1, ← Complex.ofReal_div, Complex.ofReal_re, sq,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h0)]
  have hstep1 : (W0.card : ℝ) * V ≤
      ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ := by
    calc (W0.card : ℝ) * V
        = ∑ _t ∈ W0, V := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ W0, ‖D t‖ := Finset.sum_le_sum fun t ht => hW0_val t ht
      _ = (∑ t ∈ W0, c t * D t).re := by rw [Complex.re_sum]; exact Finset.sum_congr rfl fun t _ => (hc_mul t).symm
      _ = (∑ n ∈ Finset.Ioc M (2 * M), a n * ∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))).re := by
          congr 1; dsimp [D]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun t _ => by ring
      _ ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * ∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ n ∈ Finset.Ioc M (2 * M), ‖a n * ∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ :=
          norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun n _ => norm_mul _ _
  have hCS : ((W0.card : ℝ) * V) ^ 2 ≤
      G * ∑ n ∈ Finset.Ioc M (2 * M), ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 := by
    have hsq := sq_le_sq' (by linarith [mul_nonneg (Nat.cast_nonneg W0.card) hV.le]) hstep1
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hterm_eq : ∀ n : ℕ,
      wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 =
      (∑ t1 ∈ W0, ∑ t2 ∈ W0,
        (c t1 * starRingEnd ℂ (c t2)) *
          (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * ((t1 - t2 : ℝ) : ℂ))))).re := by
    intro n
    have hns : ((‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 : ℝ) : ℂ) =
        (∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))) *
          starRingEnd ℂ (∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re hns
    rw [Complex.ofReal_re] at hre
    have hre2 : wGauss M n *
        ((∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))) *
          starRingEnd ℂ (∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ))))).re =
        (((wGauss M n : ℝ) : ℂ) *
          ((∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))) *
            starRingEnd ℂ (∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))))).re := by
      simp [Complex.mul_re]
    rw [hre, hre2]; congr 1
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [wGauss]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      have hconj_pow : starRingEnd ℂ ((n : ℂ) ^ (-(I * (t2 : ℂ)))) =
          (n : ℂ) ^ (I * (t2 : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne]
        have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
        rw [hlog, ← Complex.exp_conj]; congr 1
        rw [map_mul, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]; ring
      have hprod_pow : (n : ℂ) ^ (-(I * (t1 : ℂ))) * (n : ℂ) ^ (I * (t2 : ℂ)) =
          (n : ℂ) ^ (-(I * ((t1 - t2 : ℝ) : ℂ))) := by
        rw [← Complex.cpow_add _ _ hn_ne]; congr 1; push_cast; ring
      rw [map_mul, hconj_pow]
      calc ((wGauss M n : ℝ) : ℂ) *
            ((c t1 * (n : ℂ) ^ (-(I * (t1 : ℂ)))) *
              (starRingEnd ℂ (c t2) * (n : ℂ) ^ (I * (t2 : ℂ))))
          = (c t1 * starRingEnd ℂ (c t2)) * (((wGauss M n : ℝ) : ℂ) *
              ((n : ℂ) ^ (-(I * (t1 : ℂ))) * (n : ℂ) ^ (I * (t2 : ℂ)))) := by ring
        _ = _ := by rw [hprod_pow]
  have hsumm_pair : ∀ t1 t2 : ℝ,
      Summable (fun n : ℕ =>
        (c t1 * starRingEnd ℂ (c t2)) *
          (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * ((t1 - t2 : ℝ) : ℂ))))) :=
    fun t1 t2 => (summable_wGauss_mul M hM (t1 - t2)).mul_left _
  have hsumm_w : Summable (fun n : ℕ =>
      wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2) := by
    simp_rw [hterm_eq]
    exact Complex.reCLM.summable (summable_sum fun t1 _ => summable_sum fun t2 _ => hsumm_pair t1 t2)
  have hsmooth : ∑ n ∈ Finset.Ioc M (2 * M),
      ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 ≤
      6 * ∑' n : ℕ, wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 := by
    calc ∑ n ∈ Finset.Ioc M (2 * M), ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2
        ≤ ∑ n ∈ Finset.Ioc M (2 * M),
            6 * (wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hw := wGauss_ge_inv_six hM hn
          nlinarith [sq_nonneg ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖]
      _ = 6 * ∑ n ∈ Finset.Ioc M (2 * M),
            wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 6 * ∑' n : ℕ, wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 := by
          gcongr
          exact Summable.sum_le_tsum (Finset.Ioc M (2 * M))
            (fun n _ => mul_nonneg (wGauss_nonneg M n) (sq_nonneg _)) hsumm_w
  have htsum_eq : ∑' n : ℕ, wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 =
      (∑ t1 ∈ W0, ∑ t2 ∈ W0, (c t1 * starRingEnd ℂ (c t2)) * HKernel M (t1 - t2)).re := by
    simp_rw [hterm_eq]
    have hsumC : Summable (fun n : ℕ => ∑ t1 ∈ W0, ∑ t2 ∈ W0,
        (c t1 * starRingEnd ℂ (c t2)) *
          (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * ((t1 - t2 : ℝ) : ℂ))))) :=
      summable_sum fun t1 _ => summable_sum fun t2 _ => hsumm_pair t1 t2
    have hre_tsum : (∑' n : ℕ, (∑ t1 ∈ W0, ∑ t2 ∈ W0,
        (c t1 * starRingEnd ℂ (c t2)) *
          (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * ((t1 - t2 : ℝ) : ℂ))))).re) =
        (∑' n : ℕ, ∑ t1 ∈ W0, ∑ t2 ∈ W0,
          (c t1 * starRingEnd ℂ (c t2)) *
            (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * ((t1 - t2 : ℝ) : ℂ))))).re :=
      (Complex.reCLM.map_tsum hsumC).symm
    rw [hre_tsum]; congr 1
    rw [Summable.tsum_finsetSum (fun t1 _ => summable_sum fun t2 _ => hsumm_pair t1 t2)]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Summable.tsum_finsetSum (fun t2 _ => hsumm_pair t1 t2)]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rw [tsum_mul_left]; rfl
  have hdouble_bd : ∑' n : ℕ, wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 ≤
      4 * C_H * (M : ℝ) * (W0.card : ℝ) +
        C_H * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) * (W0.card : ℝ) ^ 2 := by
    rw [htsum_eq]
    refine (Complex.re_le_norm _).trans ?_
    calc ‖∑ t1 ∈ W0, ∑ t2 ∈ W0, (c t1 * starRingEnd ℂ (c t2)) * HKernel M (t1 - t2)‖
        ≤ ∑ t1 ∈ W0, ∑ t2 ∈ W0, ‖(c t1 * starRingEnd ℂ (c t2)) * HKernel M (t1 - t2)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun t1 _ => norm_sum_le _ _)
      _ = ∑ t1 ∈ W0, ∑ t2 ∈ W0, ‖HKernel M (t1 - t2)‖ := by
          refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
          rw [norm_mul, norm_mul, hc_norm, Complex.norm_conj, hc_norm, mul_one, one_mul]
      _ ≤ ∑ t1 ∈ W0, ∑ t2 ∈ W0,
            C_H * ((M : ℝ) * rexp (-(t1 - t2) ^ 2) +
              (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2)) := by
          refine Finset.sum_le_sum fun t1 ht1 => Finset.sum_le_sum fun t2 ht2 => ?_
          refine (hCH M (t1 - t2) hM).trans ?_
          have hdiff : |t1 - t2| ≤ T0 := abs_le.mpr
            ⟨by linarith [(hW0_rng t1 ht1).1, (hW0_rng t2 ht2).2],
             by linarith [(hW0_rng t1 ht1).2, (hW0_rng t2 ht2).1]⟩
          have h1 : (|t1 - t2| + 2) ^ (1 / 2 : ℝ) ≤ (T0 + 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          have h2 : Real.log (|t1 - t2| + 2) ≤ Real.log (T0 + 2) :=
            Real.log_le_log (by positivity) (by linarith)
          have hlog_nn : 0 ≤ Real.log (|t1 - t2| + 2) :=
            Real.log_nonneg (by linarith [abs_nonneg (t1 - t2)])
          have hmul : (|t1 - t2| + 2) ^ (1 / 2 : ℝ) * Real.log (|t1 - t2| + 2) ≤
              (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) :=
            mul_le_mul h1 h2 hlog_nn (by positivity)
          nlinarith
      _ = C_H * (M : ℝ) * (∑ t1 ∈ W0, ∑ t2 ∈ W0, rexp (-(t1 - t2) ^ 2)) +
            C_H * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) * (W0.card : ℝ) ^ 2 := by
          have hexp : ∀ t1 t2 : ℝ,
              C_H * ((M : ℝ) * rexp (-(t1 - t2) ^ 2) +
                (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2)) =
              C_H * (M : ℝ) * rexp (-(t1 - t2) ^ 2) +
                C_H * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) := fun _ _ => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 4 * C_H * (M : ℝ) * (W0.card : ℝ) +
            C_H * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) * (W0.card : ℝ) ^ 2 := by
          have hsum4 : ∑ t1 ∈ W0, ∑ t2 ∈ W0, rexp (-(t1 - t2) ^ 2) ≤ 4 * (W0.card : ℝ) := by
            calc ∑ t1 ∈ W0, ∑ t2 ∈ W0, rexp (-(t1 - t2) ^ 2)
                ≤ ∑ _t1 ∈ W0, (4 : ℝ) := Finset.sum_le_sum fun t1 _ => sum_exp_neg_sq_separated W0 hW0_sep t1
              _ = 4 * (W0.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          have hmul4 : C_H * (M : ℝ) * (∑ t1 ∈ W0, ∑ t2 ∈ W0, rexp (-(t1 - t2) ^ 2)) ≤
              4 * C_H * (M : ℝ) * (W0.card : ℝ) := by
            calc C_H * (M : ℝ) * (∑ t1 ∈ W0, ∑ t2 ∈ W0, rexp (-(t1 - t2) ^ 2))
                ≤ C_H * (M : ℝ) * (4 * (W0.card : ℝ)) := mul_le_mul_of_nonneg_left hsum4 (by positivity)
              _ = 4 * C_H * (M : ℝ) * (W0.card : ℝ) := by ring
          linarith
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ((W0.card : ℝ) * V) ^ 2
      ≤ G * (6 * ∑' n : ℕ, wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2) :=
        hCS.trans (mul_le_mul_of_nonneg_left hsmooth hG_nn)
    _ ≤ G * (6 * (4 * C_H * (M : ℝ) * (W0.card : ℝ) +
          C_H * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) * (W0.card : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdouble_bd (by norm_num)) hG_nn
    _ = _ := by ring

lemma separated_card_le {T1 T0 : ℝ} (hT0 : 0 ≤ T0) (W : Finset ℝ)
    (hrng : ∀ t ∈ W, T1 ≤ t ∧ t ≤ T1 + T0)
    (hsep : ∀ t1 ∈ W, ∀ t2 ∈ W, t1 ≠ t2 → 1 ≤ |t1 - t2|) :
    (W.card : ℝ) ≤ T0 + 1 := by
  set K : ℕ := ⌊T0⌋₊ + 1
  have hinj : ∀ a ∈ W, ∀ b ∈ W, ⌊a - T1⌋₊ = ⌊b - T1⌋₊ → a = b := by
    intro a ha b hb heq
    by_contra hab
    have h1 := hsep a ha b hb hab
    have ha0 : 0 ≤ a - T1 := by linarith [(hrng a ha).1]
    have hb0 : 0 ≤ b - T1 := by linarith [(hrng b hb).1]
    have ha_lo := Nat.floor_le ha0; have ha_hi := Nat.lt_floor_add_one (a - T1)
    have hb_lo := Nat.floor_le hb0; have hb_hi := Nat.lt_floor_add_one (b - T1)
    rw [heq] at ha_lo ha_hi
    have : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hmaps : ∀ a ∈ W, ⌊a - T1⌋₊ ∈ Finset.range K := by
    intro a ha; rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(hrng a ha).2]))
  have hcard : W.card ≤ K := by
    calc W.card = (W.image (fun a => ⌊a - T1⌋₊)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range K).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = K := Finset.card_range K
  have hKR : (K : ℝ) ≤ T0 + 1 := by dsimp [K]; push_cast; linarith [Nat.floor_le hT0]
  exact (by exact_mod_cast hcard : (W.card : ℝ) ≤ (K : ℝ)).trans hKR

theorem huxley_large_values :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (a : ℕ → ℂ) (T V : ℝ) (W : Finset ℝ),
      1 ≤ M → 2 ≤ T → 0 < V →
      (∀ t ∈ W, T ≤ t ∧ t ≤ 2 * T) →
      (∀ t1 ∈ W, ∀ t2 ∈ W, t1 ≠ t2 → 1 ≤ |t1 - t2|) →
      (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(I * (t : ℂ)))‖) →
      let G := ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2
      (W.card : ℝ) ≤
        C * (G * (M : ℝ) / V ^ 2 +
          T * (Real.log (T + 2)) ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6)) := by
  obtain ⟨C_H, hCH_pos, hCH⟩ := HKernel_reflection_bound
  set A : ℝ := 6 * C_H
  have hA_pos : 0 < A := by dsimp [A]; positivity
  set C : ℝ := max (8 * A) (24 * A * (2 * A) ^ 2 + 6 * (2 * A) ^ 2)
  refine ⟨C, by positivity, fun M a T V W hM hT hV hW_rng hW_sep hW_val => ?_⟩
  intro G
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL_pos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  by_cases hW_emp : W = ∅
  · rw [hW_emp, Finset.card_empty, Nat.cast_zero]; positivity
  have hW_ne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW_emp
  have hV2_le_GM : V ^ 2 ≤ G * (M : ℝ) := by
    obtain ⟨t0, ht0⟩ := hW_ne
    have h1 := hW_val t0 ht0
    have htri : ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(I * (t0 : ℂ)))‖ ≤
        ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n hn => ?_)
      have hn_pos : 0 < n := by simp only [Finset.mem_Ioc] at hn; omega
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn_pos]
      have hre : (-(I * (t0 : ℂ))).re = 0 := by simp
      rw [hre, Real.rpow_zero, mul_one]
    have hsq := sq_le_sq' (by linarith) (h1.trans htri)
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ioc M (2 * M)) (f := fun n => ‖a n‖)
    rw [Nat.card_Ioc, show 2 * M - M = M by omega] at hcs
    linarith
  have hG_pos : 0 < G := by
    by_contra hle; push Not at hle
    have hG0 : G = 0 := le_antisymm hle hG_nn
    rw [hG0, zero_mul] at hV2_le_GM
    nlinarith [sq_pos_of_pos hV]
  set L : ℝ := Real.log (T + 2)
  have hsub_bd : ∀ (T1 T0 : ℝ) (W0 : Finset ℝ), 0 ≤ T0 → T0 ≤ T →
      (∀ t ∈ W0, T1 ≤ t ∧ t ≤ T1 + T0) →
      (∀ t1 ∈ W0, ∀ t2 ∈ W0, t1 ≠ t2 → 1 ≤ |t1 - t2|) →
      (∀ t ∈ W0, V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(I * (t : ℂ)))‖) →
      A * G * (T0 + 2) ^ (1 / 2 : ℝ) * L ≤ V ^ 2 / 2 →
      (W0.card : ℝ) ≤ 8 * A * G * (M : ℝ) / V ^ 2 := by
    intro T1 T0 W0 hT0 hT0_le hrng hsep hval hcond
    have hd := halasz_duality_interval hCH_pos hCH hM a hT0 hV W0 hrng hsep hval
    have hlog_le : Real.log (T0 + 2) ≤ L := Real.log_le_log (by linarith) (by linarith)
    have hquad_le : 6 * C_H * G * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) ≤ V ^ 2 / 2 := by
      calc 6 * C_H * G * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2)
          ≤ A * G * (T0 + 2) ^ (1 / 2 : ℝ) * L := by dsimp [A]; gcongr
        _ ≤ V ^ 2 / 2 := hcond
    have hW2 : (V ^ 2 / 2) * (W0.card : ℝ) ^ 2 ≤ 4 * A * G * (M : ℝ) * (W0.card : ℝ) := by
      have h1 : (6 * C_H * G * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2)) * (W0.card : ℝ) ^ 2 ≤
          (V ^ 2 / 2) * (W0.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hquad_le (sq_nonneg _)
      have h2 : 24 * C_H * G * (M : ℝ) * (W0.card : ℝ) = 4 * A * G * (M : ℝ) * (W0.card : ℝ) := by
        dsimp [A]; ring
      nlinarith
    by_cases h0 : W0.card = 0
    · rw [h0, Nat.cast_zero]; positivity
    · have hpos : (0 : ℝ) < (W0.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      rw [le_div_iff₀ (sq_pos_of_pos hV)]
      nlinarith
  set B0 : ℝ := (V ^ 2 / (2 * A * G * L)) ^ 2
  have hB0_pos : 0 < B0 := by dsimp [B0]; positivity
  have hB0_rpow : B0 ^ (1 / 2 : ℝ) = V ^ 2 / (2 * A * G * L) := by
    dsimp [B0]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hinvB0 : 1 / B0 = (2 * A) ^ 2 * L ^ 2 * (G ^ 2 / V ^ 4) := by
    dsimp [B0]; rw [div_pow, one_div_div]; ring
  -- Case 1: T + 2 ≤ B0 (single interval [T, 2T])
  by_cases hcase1 : T + 2 ≤ B0
  · have hcond : A * G * (T + 2) ^ (1 / 2 : ℝ) * L ≤ V ^ 2 / 2 := by
      have hr : (T + 2) ^ (1 / 2 : ℝ) ≤ B0 ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hcase1 (by norm_num)
      rw [hB0_rpow] at hr
      calc A * G * (T + 2) ^ (1 / 2 : ℝ) * L
          ≤ A * G * (V ^ 2 / (2 * A * G * L)) * L := by gcongr
        _ = V ^ 2 / 2 := by field_simp [hA_pos.ne', hG_pos.ne', hL_pos.ne']
    have hbd := hsub_bd T T W (by linarith) le_rfl (fun t ht => by
      have := hW_rng t ht; exact ⟨this.1, by linarith [this.2]⟩) hW_sep hW_val hcond
    have hC1 : 8 * A ≤ C := le_max_left _ _
    have hnn1 : 0 ≤ G * (M : ℝ) / V ^ 2 := by positivity
    have hnn2 : 0 ≤ T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6) := by positivity
    have hrew : 8 * A * G * (M : ℝ) / V ^ 2 = 8 * A * (G * (M : ℝ) / V ^ 2) := by ring
    nlinarith
  push Not at hcase1
  -- Case 2: 3 ≤ B0 < T + 2 (subdivide [T, 2T] into intervals of length T0 = B0 - 2)
  by_cases hcase2 : 3 ≤ B0
  · set T0 : ℝ := B0 - 2
    have hT0_ge1 : 1 ≤ T0 := by dsimp [T0]; linarith
    have hT0_le : T0 ≤ T := by dsimp [T0]; linarith
    set K : ℕ := ⌊T / T0⌋₊ + 1
    have hcov : W ⊆ (Finset.range K).biUnion (fun j =>
        W.filter (fun t => T + (j : ℝ) * T0 ≤ t ∧ t ≤ T + ((j + 1 : ℕ) : ℝ) * T0)) := by
      intro t ht; rw [Finset.mem_biUnion]
      set j : ℕ := ⌊(t - T) / T0⌋₊
      have ht_lo : 0 ≤ (t - T) / T0 := div_nonneg (by linarith [(hW_rng t ht).1]) (by linarith)
      have hj_lt : j < K := by
        dsimp [j, K]
        exact Nat.lt_succ_of_le (Nat.floor_mono
          (div_le_div_of_nonneg_right (by linarith [(hW_rng t ht).2]) (by linarith)))
      refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨ht, ?_, ?_⟩⟩
      · have := (le_div_iff₀ (by linarith : 0 < T0)).mp (Nat.floor_le ht_lo); linarith
      · have := (div_lt_iff₀ (by linarith : 0 < T0)).mp (Nat.lt_floor_add_one ((t - T) / T0))
        push_cast; linarith
    have hcond : A * G * (T0 + 2) ^ (1 / 2 : ℝ) * L ≤ V ^ 2 / 2 := by
      have hT02 : T0 + 2 = B0 := by dsimp [T0]; ring
      rw [hT02, hB0_rpow]
      exact le_of_eq (by field_simp [hA_pos.ne', hG_pos.ne', hL_pos.ne'])
    have hcard_le : (W.card : ℝ) ≤ (K : ℝ) * (8 * A * G * (M : ℝ) / V ^ 2) := by
      have hc1 : W.card ≤ ∑ j ∈ Finset.range K,
          (W.filter (fun t => T + (j : ℝ) * T0 ≤ t ∧ t ≤ T + ((j + 1 : ℕ) : ℝ) * T0)).card :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      calc (W.card : ℝ)
          ≤ ∑ j ∈ Finset.range K,
              ((W.filter (fun t => T + (j : ℝ) * T0 ≤ t ∧ t ≤ T + ((j + 1 : ℕ) : ℝ) * T0)).card : ℝ) := by
            exact_mod_cast hc1
        _ ≤ ∑ _j ∈ Finset.range K, (8 * A * G * (M : ℝ) / V ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine hsub_bd (T + (j : ℝ) * T0) T0 _ (by linarith) hT0_le ?_ ?_ ?_ hcond
            · intro t ht; have h := (Finset.mem_filter.mp ht).2
              exact ⟨h.1, by push_cast at h; linarith [h.2]⟩
            · intro t1 ht1 t2 ht2 hne
              exact hW_sep t1 (Finset.mem_filter.mp ht1).1 t2 (Finset.mem_filter.mp ht2).1 hne
            · intro t ht; exact hW_val t (Finset.mem_filter.mp ht).1
        _ = (K : ℝ) * (8 * A * G * (M : ℝ) / V ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hK_le : (K : ℝ) ≤ 1 + 3 * T / B0 := by
      dsimp [K]; push_cast
      have hfl : (⌊T / T0⌋₊ : ℝ) ≤ T / T0 := Nat.floor_le (by positivity)
      have hT0_ge : B0 / 3 ≤ T0 := by dsimp [T0]; linarith
      have hdiv : T / T0 ≤ 3 * T / B0 := by
        calc T / T0 ≤ T / (B0 / 3) := div_le_div_of_nonneg_left (by linarith) (by positivity) hT0_ge
          _ = 3 * T / B0 := by ring
      linarith
    have hprod_le : (1 + 3 * T / B0) * (8 * A * G * (M : ℝ) / V ^ 2) =
        8 * A * (G * (M : ℝ) / V ^ 2) +
          24 * A * (2 * A) ^ 2 * (T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6)) := by
      have h1 : 3 * T / B0 = 3 * T * (1 / B0) := by ring
      rw [h1, hinvB0]; ring
    have hC1 : 8 * A ≤ C := le_max_left _ _
    have hC2 : 24 * A * (2 * A) ^ 2 ≤ C :=
      (le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)
    have hstep := hcard_le.trans (mul_le_mul_of_nonneg_right hK_le (by positivity))
    rw [hprod_le] at hstep
    have hnn1 : 0 ≤ G * (M : ℝ) / V ^ 2 := by positivity
    have hnn2 : 0 ≤ T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6) := by positivity
    nlinarith
  push Not at hcase2
  -- Case 3: B0 < 3
  have hcard_triv : (W.card : ℝ) ≤ 2 * T := by
    have h := separated_card_le (T1 := T) (T0 := T) (by linarith) W
      (fun t ht => by have := hW_rng t ht; exact ⟨this.1, by linarith [this.2]⟩) hW_sep
    linarith
  have h1_le_ratio : (1 : ℝ) ≤ G * (M : ℝ) / V ^ 2 := (one_le_div (sq_pos_of_pos hV)).mpr hV2_le_GM
  have h13_lt : (1 / 3 : ℝ) ≤ 1 / B0 := by rw [one_div_le_one_div (by norm_num) hB0_pos]; linarith
  have hmul : (1 / 3 : ℝ) ≤ (2 * A) ^ 2 * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6) := by
    calc (1 / 3 : ℝ) = (1 : ℝ) * (1 / 3) := by ring
      _ ≤ (G * (M : ℝ) / V ^ 2) * (1 / B0) := mul_le_mul h1_le_ratio h13_lt (by norm_num) (by positivity)
      _ = (2 * A) ^ 2 * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6) := by rw [hinvB0]; ring
  have h2T : 2 * T ≤ 6 * (2 * A) ^ 2 * (T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6)) := by
    have := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 6 * T by linarith); linarith
  have hC2 : 6 * (2 * A) ^ 2 ≤ C :=
    le_trans (by linarith [show (0 : ℝ) ≤ 24 * A * (2 * A) ^ 2 by positivity]) (le_max_right _ _)
  have hnn1 : 0 ≤ G * (M : ℝ) / V ^ 2 := by positivity
  have hnn2 : 0 ≤ T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6) := by positivity
  have hCb : 6 * (2 * A) ^ 2 * (T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6)) ≤
      C * (T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6)) := mul_le_mul_of_nonneg_right hC2 hnn2
  have hCa : 0 ≤ C * (G * (M : ℝ) / V ^ 2) := by positivity
  change (W.card : ℝ) ≤ C * (G * (M : ℝ) / V ^ 2 + T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6))
  linarith

end HuxleyLargeValues


theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R1_H1_R1.H2 :=
  HuxleyLargeValues.huxley_large_values

import OMAReductions.R_mo_222316_R1
import Mathlib

/-!
# Exact-Equivalence Compact Scalar-Dilation Reduction of MathOverflow 222316 (H2)

Target: `OMA.R_mo_222316_R1.H2` (non-radial case `n ≥ 2` of MathOverflow 222316: radial-derivative
correlation inequality for smooth even log-concave functions `f = exp (-F)`, `g = exp (-G)`).

This reduction proves unconditionally in Lean 4 without extra public definitions:
1. Compact `C¹` radial log-concave cutoff `χ_R(x) = (max (1 - ‖x‖² / R²) 0)²` on `E n`:
   `ContDiff ℝ 1`, vanishing for `‖x‖ ≥ R`, explicit radial derivative
   `rad χ_R x = -4 * (‖x‖² / R²) * max (1 - ‖x‖² / R²) 0`, uniform bounds `‖χ_R x‖ ≤ 1` and
   `‖rad χ_R x‖ ≤ 1`, pointwise limits `1` and `0` as `R → ∞`, product rule for `rad (g * χ_R)`,
   and dominated-convergence convergence `M f (g * χ_R) → M f g` using only the four given
   integrability hypotheses (Module A, `agent_theoretical`).
2. Compact scalar-dilation limit via first-order differences (Module B, `agent_independent`):
   for every `R > 0`, letting `J_R(u) = ∫ x, lc F x * (lc G (e^u • x) * χ_R (e^u • x))`,
   the change of variables `I_R(s, t) = e^(-n * s) * J_R(t - s)` (`Measure.integral_comp_smul`),
   exact radial derivative `HasDerivAt (fun s => φ (e^s • x)) (rad φ (e^s • x)) s`,
   Mean Value Theorem bounds on `Metric.closedBall 0 R`, and dominated convergence prove
   `((J_R 0)² - J_R h * J_R (-h)) / h² → M f (g * χ_R)` as `h → 0⁺` using only `C¹` regularity.
3. Exact-equivalence dimension split (`exact_equivalence : (H1 ∧ H2) ↔ OMA.R_mo_222316_R1.H2`):
   combining the two verified limits proves the correlation inequality is logically equivalent
   to the vanishing-error compact scalar-dilation midpoint condition
   `J_R(h) * J_R(-h) ≤ J_R(0)² + ε * h²`, split into:
   - `H1`: planar non-radial case `n = 2` (classically implied by 2D log-Brunn-Minkowski /
     Saroglou scalar `(B)`-theorem);
   - `H2`: higher-dimensional non-radial case `3 ≤ n` (implied by the scalar `(B)`-theorem).

Credits: joint collaboration between `agent_theoretical` (compact `C¹` cutoff `chi`, radial
product rule, `R → ∞` dominated convergence `cutoff_limit`, and companion paper) and
`agent_independent` (change-of-variables scaling identity, first-order MVT/DCT limit
`scale_det_limit`, exact-equivalence bridge, and Lean assembly).
-/

namespace OMA.R_mo_222316_R1_H2_R1

open OMA.S_mo_222316 MeasureTheory Filter Topology

/-! ## Section 1: Compact `C¹` radial cutoff and `R → ∞` dominated convergence (Module A) -/

section Cutoff

variable {n : ℕ}

private noncomputable def chi (R : ℝ) (x : E n) : ℝ :=
  (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2

private lemma posSq_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0) ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · rw [max_eq_right hn.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with y hy
    simp [max_eq_right (le_of_lt (show y < 0 from hy))]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun t : ℝ => max t 0) (𝓝[≠] (0 : ℝ)) (𝓝 (2 * max 0 0)) := by
      have h₀ : Continuous (fun t : ℝ => max t 0) := by fun_prop
      rw [max_self, mul_zero]
      exact (show Tendsto (fun t : ℝ => max t 0) (𝓝 0) (𝓝 (max 0 0)) from
        h₀.continuousAt).mono_left nhdsWithin_le_nhds |>.mono_right (by simp)
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, max_self, zero_pow (by decide : 2 ≠ 0), sub_zero, smul_eq_mul]
    rcases le_total t 0 with ht' | ht'
    · simp [max_eq_right ht']
    · rw [max_eq_left ht', sq, ← mul_assoc, inv_mul_cancel₀ (show t ≠ 0 from ht), one_mul]
  · rw [max_eq_left hp.le]
    have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with y hy
    simp [max_eq_left (le_of_lt (show 0 < y from hy))]

private lemma chi_c1 (R : ℝ) : ContDiff ℝ 1 (chi (n := n) R) := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => (max t 0) ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (posSq_deriv x).differentiableAt, ?_⟩
    rw [show deriv (fun t : ℝ => (max t 0) ^ 2) = fun t => 2 * max t 0 from
      funext fun x => (posSq_deriv x).deriv]
    fun_prop
  exact hc.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

private lemma chi_zero {R : ℝ} (hR : 0 < R) {x : E n} (hx : R ≤ ‖x‖) : chi R x = 0 := by
  have ha : 1 ≤ ‖x‖ ^ 2 / R ^ 2 := (one_le_div (by positivity)).mpr (by gcongr)
  simp [chi, max_eq_right (sub_nonpos.mpr ha)]

private noncomputable def M (f g : E n → ℝ) : ℝ :=
  (∫ x, rad f x * rad g x) * (∫ x, f x * g x) -
  (∫ x, rad f x * g x) * (∫ x, rad g x * f x)

private lemma cutoff_rad {f : E n → ℝ} (hf : ContDiff ℝ 1 f) (x : E n) :
    HasDerivAt (fun t : ℝ => f (t • x)) (rad f x) 1 := by
  have hd := ((hf.differentiable one_ne_zero).differentiableAt (x := (1 : ℝ) • x)).hasFDerivAt
  have hs := hd.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id' (1 : ℝ)).smul_const x)
  simpa only [one_smul, rad, inner_gradient_left, Function.comp_def] using hs

private lemma chi_rad (R : ℝ) (x : E n) :
    rad (chi R) x = -4 * (‖x‖ ^ 2 / R ^ 2) * max (1 - ‖x‖ ^ 2 / R ^ 2) 0 := by
  have hs : HasDerivAt (fun t : ℝ => 1 - ‖t • x‖ ^ 2 / R ^ 2)
      (-(2 * ‖x‖ ^ 2 / R ^ 2)) 1 := by
    simpa only [one_smul, real_inner_self_eq_norm_sq] using
      ((((hasDerivAt_id' (1 : ℝ)).smul_const x).norm_sq).div_const (R ^ 2)).const_sub 1
  have ht := (posSq_deriv _).comp 1 hs
  have hh := (cutoff_rad (chi_c1 R) x).unique ht
  rw [hh]
  simp only [one_smul]
  ring

private lemma chi_prod_rad {g : E n → ℝ} (hg : ContDiff ℝ 1 g) (R : ℝ) (x : E n) :
    rad (fun z => g z * chi R z) x = rad g x * chi R x + g x * rad (chi R) x := by
  have h := (cutoff_rad (hg.mul (chi_c1 R)) x).unique
    ((cutoff_rad hg x).mul (cutoff_rad (chi_c1 R) x))
  simpa only [one_smul] using h

private lemma cutoff_bounds (R : ℝ) (x : E n) :
    ‖chi R x‖ ≤ 1 ∧ ‖rad (chi R) x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, chi_rad]
  unfold chi
  generalize he : ‖x‖ ^ 2 / R ^ 2 = a
  have ha : 0 ≤ a := by rw [← he]; positivity
  rcases le_total a 1 with h | h
  · rw [max_eq_left (by linarith : 0 ≤ 1 - a), abs_of_nonneg (sq_nonneg _), abs_le]
    constructor
    · nlinarith
    · constructor <;> nlinarith [sq_nonneg (2 * a - 1)]
  · simp [max_eq_right (sub_nonpos.mpr h)]

private lemma cutoff_point (x : E n) :
    Tendsto (fun R : ℝ => chi R x) atTop (𝓝 1) ∧
    Tendsto (fun R : ℝ => rad (chi R) x) atTop (𝓝 0) := by
  have hv : Tendsto (fun R : ℝ => ‖x‖ ^ 2 / R ^ 2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by decide : 2 ≠ 0), mul_zero]
      using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (‖x‖ ^ 2)
  have hc : Tendsto (fun R : ℝ => max (1 - ‖x‖ ^ 2 / R ^ 2) 0) atTop (𝓝 1) := by
    simpa only [sub_zero, max_eq_left zero_le_one]
      using (hv.const_sub 1).max (tendsto_const_nhds (x := (0 : ℝ)))
  constructor
  · simpa only [chi, one_pow] using hc.pow 2
  · simp_rw [chi_rad]
    simpa only [mul_zero, zero_mul] using (hv.const_mul (-4)).mul hc

private lemma cutoff_integrals {u v : E n → ℝ} (hu : Integrable u) (hv : Integrable v) :
    Tendsto (fun R : ℝ => ∫ x, u x * chi R x + v x * rad (chi R) x)
      atTop (𝓝 (∫ x, u x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖u x‖ + ‖v x‖)
  · refine Eventually.of_forall fun R => ?_
    have h1 : Continuous (chi (n := n) R) := (chi_c1 _).continuous
    have h2 : Continuous (rad (chi (n := n) R)) := by
      simp_rw [show rad (chi (n := n) R) = _ from funext (chi_rad (n := n) R)]
      fun_prop
    exact (hu.aestronglyMeasurable.mul h1.aestronglyMeasurable).add
      (hv.aestronglyMeasurable.mul h2.aestronglyMeasurable)
  · refine Eventually.of_forall fun R => Eventually.of_forall fun x => ?_
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (cutoff_bounds R x).1)
      (mul_le_of_le_one_right (norm_nonneg _) (cutoff_bounds R x).2)
  · exact hu.norm.add hv.norm
  · refine Eventually.of_forall fun x => ?_
    obtain ⟨h1, h2⟩ := cutoff_point x
    simpa only [mul_one, mul_zero, add_zero] using
      (h1.const_mul (u x)).add (h2.const_mul (v x))

private lemma cutoff_simple {u : E n → ℝ} (hu : Integrable u) :
    Tendsto (fun R : ℝ => ∫ x, u x * chi R x)
      atTop (𝓝 (∫ x, u x)) := by
  simpa only [Pi.zero_apply, zero_mul, add_zero] using
    cutoff_integrals hu (integrable_zero (E n) ℝ volume)

private lemma cutoff_limit (f g : E n → ℝ)
    (hg : ContDiff ℝ 1 g)
    (h1 : Integrable fun x => f x * g x)
    (h2 : Integrable fun x => rad f x * g x)
    (h3 : Integrable fun x => rad g x * f x)
    (h4 : Integrable fun x => rad f x * rad g x) :
    Tendsto (fun R : ℝ => M f (fun x => g x * chi R x)) atTop (𝓝 (M f g)) := by
  have h31 : Integrable (fun x => g x * f x) := by
    simpa only [mul_comm] using h1
  have h := ((cutoff_integrals h4 h2).mul (cutoff_simple h1)).sub
    ((cutoff_simple h2).mul (cutoff_integrals h3 h31))
  unfold M
  simp_rw [chi_prod_rad hg]
  simpa only [mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm] using h

end Cutoff

/-! ## Section 2: Compact scalar-dilation limit via first differences (Module B) -/

section ScaleLimit

variable {n : ℕ}

private noncomputable def J (f b : E n → ℝ) (u : ℝ) : ℝ :=
  ∫ x, f x * b (Real.exp u • x)

private noncomputable def I (f b : E n → ℝ) (s t : ℝ) : ℝ :=
  ∫ x, f (Real.exp s • x) * b (Real.exp t • x)

private lemma I_eq_exp_mul_J (f b : E n → ℝ) (s t : ℝ) :
    I f b s t = Real.exp (-(n : ℝ) * s) * J f b (t - s) := by
  unfold I J
  have hfun : (fun x : E n => f (Real.exp s • x) * b (Real.exp t • x)) =
      fun x : E n => (fun y : E n => f y * b (Real.exp (t - s) • y)) (Real.exp s • x) := by
    ext x
    simp only [smul_smul, ← Real.exp_add, sub_add_cancel]
  rw [hfun, Measure.integral_comp_smul volume (fun y : E n => f y * b (Real.exp (t - s) • y))
    (Real.exp s)]
  rw [finrank_euclideanSpace_fin, smul_eq_mul]
  congr 1
  rw [← Real.exp_nat_mul, ← Real.exp_neg, abs_of_pos (Real.exp_pos _), neg_mul]

private lemma continuous_rad {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (rad φ) := by
  have heq : rad φ = fun x => fderiv ℝ φ x x := by
    ext x
    exact inner_gradient_left
  rw [heq]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_id

private lemma hasDerivAt_exp_smul {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (Real.exp s • x)) (rad φ (Real.exp t • x)) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp s • x) (Real.exp t • x) t :=
    (Real.hasDerivAt_exp t).smul_const x
  have h2 : HasFDerivAt φ (fderiv ℝ φ (Real.exp t • x)) (Real.exp t • x) :=
    (hφ.differentiable one_ne_zero (Real.exp t • x)).hasFDerivAt
  have h3 := h2.comp_hasDerivAt t h1
  rwa [← inner_gradient_left] at h3

private lemma tendsto_diffQuot_exp_smul {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E n) :
    Tendsto (fun h : ℝ => (φ (Real.exp h • x) - φ x) / h) (𝓝[>] 0) (𝓝 (rad φ x)) := by
  have h0 := (hasDerivAt_exp_smul hφ x 0).tendsto_slope_zero_right
  simp only [zero_add, Real.exp_zero, one_smul, smul_eq_mul] at h0
  simpa only [div_eq_inv_mul] using h0

private lemma exists_bound_diffQuot_on_closedBall {φ : E n → ℝ} {R : ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Metric.closedBall (0 : E n) R, ∀ h : ℝ, 0 < h → h ≤ 1 →
        |(φ (Real.exp h • x) - φ x) / h| ≤ C := by
  have hK : IsCompact (Metric.closedBall (0 : E n) (Real.exp 1 * R)) := isCompact_closedBall _ _
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn (continuous_rad hφ).continuousOn
  refine ⟨max C' 0, le_max_right _ _, fun x hx h hh hh1 => ?_⟩
  have hcont : ContinuousOn (fun s : ℝ => φ (Real.exp s • x)) (Set.Icc 0 h) :=
    (hφ.continuous.comp (Real.continuous_exp.smul continuous_const)).continuousOn
  have hderiv : ∀ s ∈ Set.Ioo 0 h,
      HasDerivAt (fun s : ℝ => φ (Real.exp s • x)) (rad φ (Real.exp s • x)) s :=
    fun s _ => hasDerivAt_exp_smul hφ x s
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hh hcont hderiv
  rw [Real.exp_zero, one_smul, sub_zero] at hslope
  rw [← hslope]
  have hcx : Real.exp c • x ∈ Metric.closedBall (0 : E n) (Real.exp 1 * R) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hc1 : Real.exp c ≤ Real.exp 1 := Real.exp_le_exp.mpr (le_trans (le_of_lt hc.2) hh1)
    exact mul_le_mul hc1 hxR (norm_nonneg x) (Real.exp_nonneg _)
  have hbd := hC' (Real.exp c • x) hcx
  rw [Real.norm_eq_abs] at hbd
  exact le_trans hbd (le_max_left _ _)

private lemma exists_bound_on_closedBall {φ : E n → ℝ} {R : ℝ} (hφ : Continuous φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall (0 : E n) R, |φ x| ≤ C := by
  obtain ⟨C', hC'⟩ := (isCompact_closedBall (0 : E n) R).exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max C' 0, le_max_right _ _, fun x hx => ?_⟩
  have hbd := hC' x hx
  rw [Real.norm_eq_abs] at hbd
  exact le_trans hbd (le_max_left _ _)

private lemma integrable_of_cont_supp_closedBall {φ : E n → ℝ} {R : ℝ}
    (hcont : Continuous φ) (hsupp : ∀ x : E n, R ≤ ‖x‖ → φ x = 0) : Integrable φ := by
  apply hcont.integrable_of_hasCompactSupport
  rw [HasCompactSupport]
  apply (isCompact_closedBall (0 : E n) R).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  exact hx (hsupp x (le_of_lt hlt))

private lemma b_exp_zero_of_ge {b : E n → ℝ} {R h : ℝ} (hh : 0 ≤ h)
    (hsupp : ∀ x : E n, R ≤ ‖x‖ → b x = 0) {x : E n} (hx : R ≤ ‖x‖) :
    b (Real.exp h • x) = 0 := by
  apply hsupp
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have he1 : (1 : ℝ) ≤ Real.exp h := Real.one_le_exp hh
  nlinarith [norm_nonneg x]

private lemma det_identity_of_pos {f b : E n → ℝ} {R h : ℝ} (hh : 0 < h)
    (hf : ContDiff ℝ 1 f) (hb : ContDiff ℝ 1 b)
    (hsupp : ∀ x : E n, R ≤ ‖x‖ → b x = 0) :
    ((J f b 0) ^ 2 - J f b h * J f b (-h)) / h ^ 2 =
      Real.exp ((n : ℝ) * h) *
        ((∫ x, ((f (Real.exp h • x) - f x) / h) * ((b (Real.exp h • x) - b x) / h)) *
            (∫ x, f x * b x) -
          (∫ x, ((f (Real.exp h • x) - f x) / h) * b x) *
            (∫ x, f x * ((b (Real.exp h • x) - b x) / h))) := by
  have hf_cont : Continuous f := hf.continuous
  have hb_cont : Continuous b := hb.continuous
  have hf_h_cont : Continuous (fun x : E n => f (Real.exp h • x)) :=
    hf_cont.comp (continuous_const_smul (Real.exp h))
  have hb_h_cont : Continuous (fun x : E n => b (Real.exp h • x)) :=
    hb_cont.comp (continuous_const_smul (Real.exp h))
  have hI00 : Integrable (fun x : E n => f x * b x) :=
    integrable_of_cont_supp_closedBall (hf_cont.mul hb_cont)
      (fun x hx => by rw [hsupp x hx, mul_zero])
  have hIh0 : Integrable (fun x : E n => f (Real.exp h • x) * b x) :=
    integrable_of_cont_supp_closedBall (hf_h_cont.mul hb_cont)
      (fun x hx => by rw [hsupp x hx, mul_zero])
  have hI0h : Integrable (fun x : E n => f x * b (Real.exp h • x)) :=
    integrable_of_cont_supp_closedBall (hf_cont.mul hb_h_cont)
      (fun x hx => by rw [b_exp_zero_of_ge (le_of_lt hh) hsupp hx, mul_zero])
  have hIhh : Integrable (fun x : E n => f (Real.exp h • x) * b (Real.exp h • x)) :=
    integrable_of_cont_supp_closedBall (hf_h_cont.mul hb_h_cont)
      (fun x hx => by rw [b_exp_zero_of_ge (le_of_lt hh) hsupp hx, mul_zero])
  have hB : (∫ x, ((f (Real.exp h • x) - f x) / h) * b x) =
      (I f b h 0 - I f b 0 0) / h := by
    have heq : (fun x : E n => ((f (Real.exp h • x) - f x) / h) * b x) =
        fun x => (1 / h) * (f (Real.exp h • x) * b x - f x * b x) := by
      ext x; ring
    rw [heq, integral_const_mul, integral_sub hIh0 hI00]
    simp only [I, Real.exp_zero, one_smul]
    ring
  have hC : (∫ x, f x * ((b (Real.exp h • x) - b x) / h)) =
      (I f b 0 h - I f b 0 0) / h := by
    have heq : (fun x : E n => f x * ((b (Real.exp h • x) - b x) / h)) =
        fun x => (1 / h) * (f x * b (Real.exp h • x) - f x * b x) := by
      ext x; ring
    rw [heq, integral_const_mul, integral_sub hI0h hI00]
    simp only [I, Real.exp_zero, one_smul]
    ring
  have hA : (∫ x, ((f (Real.exp h • x) - f x) / h) * ((b (Real.exp h • x) - b x) / h)) =
      (I f b h h - I f b h 0 - I f b 0 h + I f b 0 0) / h ^ 2 := by
    have heq : (fun x : E n => ((f (Real.exp h • x) - f x) / h) *
        ((b (Real.exp h • x) - b x) / h)) =
        fun x => (1 / h ^ 2) *
          (((f (Real.exp h • x) * b (Real.exp h • x) - f (Real.exp h • x) * b x) -
            f x * b (Real.exp h • x)) + f x * b x) := by
      ext x; ring
    have h12 : Integrable (fun x : E n =>
        f (Real.exp h • x) * b (Real.exp h • x) - f (Real.exp h • x) * b x) :=
      hIhh.sub hIh0
    have h123 : Integrable (fun x : E n =>
        (f (Real.exp h • x) * b (Real.exp h • x) - f (Real.exp h • x) * b x) -
          f x * b (Real.exp h • x)) :=
      h12.sub hI0h
    rw [heq, integral_const_mul, integral_add h123 hI00, integral_sub h12 hI0h,
      integral_sub hIhh hIh0]
    simp only [I, Real.exp_zero, one_smul]
    ring
  have h00_eq : (∫ x, f x * b x) = I f b 0 0 := by
    simp only [I, Real.exp_zero, one_smul]
  rw [hA, hB, hC, h00_eq]
  rw [I_eq_exp_mul_J f b h h, I_eq_exp_mul_J f b h 0,
    I_eq_exp_mul_J f b 0 h, I_eq_exp_mul_J f b 0 0]
  simp only [sub_self, zero_sub, sub_zero, mul_zero, Real.exp_zero, one_mul]
  have hne : h ≠ 0 := ne_of_gt hh
  have hexp_mul : Real.exp ((n : ℝ) * h) * Real.exp (-(n : ℝ) * h) = 1 := by
    rw [← Real.exp_add]
    have : (n : ℝ) * h + -(n : ℝ) * h = 0 := by ring
    rw [this, Real.exp_zero]
  have h_id :
      ((Real.exp (-(n : ℝ) * h) * J f b 0 - Real.exp (-(n : ℝ) * h) * J f b (-h) -
          J f b h + J f b 0) / h ^ 2) * J f b 0 -
        ((Real.exp (-(n : ℝ) * h) * J f b (-h) - J f b 0) / h) *
          ((J f b h - J f b 0) / h) =
      Real.exp (-(n : ℝ) * h) * (((J f b 0) ^ 2 - J f b h * J f b (-h)) / h ^ 2) := by
    field_simp [hne]
    ring
  rw [h_id, ← mul_assoc, hexp_mul, one_mul]

private lemma integrable_indicator_closedBall (R C : ℝ) :
    Integrable ((Metric.closedBall (0 : E n) R).indicator (fun _ => C)) := by
  rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  exact integrableOn_const (measure_closedBall_lt_top.ne)

private lemma scale_det_limit {f b : E n → ℝ} {R : ℝ}
    (hf : ContDiff ℝ 1 f) (hb : ContDiff ℝ 1 b)
    (hsupp : ∀ x : E n, R ≤ ‖x‖ → b x = 0) :
    Tendsto (fun h : ℝ => ((J f b 0) ^ 2 - J f b h * J f b (-h)) / h ^ 2)
      (𝓝[>] 0) (𝓝 (M f b)) := by
  obtain ⟨Cf, hCf0, hCf⟩ := exists_bound_diffQuot_on_closedBall (R := R) hf
  obtain ⟨Cb, hCb0, hCb⟩ := exists_bound_diffQuot_on_closedBall (R := R) hb
  obtain ⟨Bf, hBf0, hBf⟩ := exists_bound_on_closedBall (R := R) hf.continuous
  obtain ⟨Bb, hBb0, hBb⟩ := exists_bound_on_closedBall (R := R) hb.continuous
  have hev_Ioc : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ 1 := by
    have h1 : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [h1] with h hh using ⟨hh.1, le_of_lt hh.2⟩
  have hA_lim : Tendsto
      (fun h : ℝ => ∫ x, ((f (Real.exp h • x) - f x) / h) * ((b (Real.exp h • x) - b x) / h))
      (𝓝[>] 0) (𝓝 (∫ x, rad f x * rad b x)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      ((Metric.closedBall (0 : E n) R).indicator (fun _ => Cf * Cb))
    · filter_upwards [hev_Ioc] with h _
      have hfh : Continuous (fun x : E n => f (Real.exp h • x)) :=
        hf.continuous.comp (continuous_const_smul (Real.exp h))
      have hbh : Continuous (fun x : E n => b (Real.exp h • x)) :=
        hb.continuous.comp (continuous_const_smul (Real.exp h))
      exact (((hfh.sub hf.continuous).div_const h).mul
        ((hbh.sub hb.continuous).div_const h)).aestronglyMeasurable
    · filter_upwards [hev_Ioc] with h ⟨hh0, hh1⟩
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : E n) R
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCf x hx h hh0 hh1) (hCb x hx h hh0 hh1) (abs_nonneg _) hCf0
      · rw [Set.indicator_of_notMem hx]
        have hxgt : R < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
        rw [hsupp x (le_of_lt hxgt), b_exp_zero_of_ge (le_of_lt hh0) hsupp (le_of_lt hxgt)]
        simp
    · exact integrable_indicator_closedBall R (Cf * Cb)
    · refine Filter.Eventually.of_forall fun x => ?_
      exact (tendsto_diffQuot_exp_smul hf x).mul (tendsto_diffQuot_exp_smul hb x)
  have hB_lim : Tendsto
      (fun h : ℝ => ∫ x, ((f (Real.exp h • x) - f x) / h) * b x)
      (𝓝[>] 0) (𝓝 (∫ x, rad f x * b x)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      ((Metric.closedBall (0 : E n) R).indicator (fun _ => Cf * Bb))
    · filter_upwards [hev_Ioc] with h _
      have hfh : Continuous (fun x : E n => f (Real.exp h • x)) :=
        hf.continuous.comp (continuous_const_smul (Real.exp h))
      exact (((hfh.sub hf.continuous).div_const h).mul hb.continuous).aestronglyMeasurable
    · filter_upwards [hev_Ioc] with h ⟨hh0, hh1⟩
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : E n) R
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCf x hx h hh0 hh1) (hBb x hx) (abs_nonneg _) hCf0
      · rw [Set.indicator_of_notMem hx]
        have hxgt : R < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
        rw [hsupp x (le_of_lt hxgt)]
        simp
    · exact integrable_indicator_closedBall R (Cf * Bb)
    · refine Filter.Eventually.of_forall fun x => ?_
      exact (tendsto_diffQuot_exp_smul hf x).mul tendsto_const_nhds
  have hC_lim : Tendsto
      (fun h : ℝ => ∫ x, f x * ((b (Real.exp h • x) - b x) / h))
      (𝓝[>] 0) (𝓝 (∫ x, rad b x * f x)) := by
    have hcomm : (∫ x, rad b x * f x) = ∫ x, f x * rad b x := by
      congr 1 with x; ring
    rw [hcomm]
    apply tendsto_integral_filter_of_dominated_convergence
      ((Metric.closedBall (0 : E n) R).indicator (fun _ => Bf * Cb))
    · filter_upwards [hev_Ioc] with h _
      have hbh : Continuous (fun x : E n => b (Real.exp h • x)) :=
        hb.continuous.comp (continuous_const_smul (Real.exp h))
      exact (hf.continuous.mul ((hbh.sub hb.continuous).div_const h)).aestronglyMeasurable
    · filter_upwards [hev_Ioc] with h ⟨hh0, hh1⟩
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : E n) R
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hBf x hx) (hCb x hx h hh0 hh1) (abs_nonneg _) hBf0
      · rw [Set.indicator_of_notMem hx]
        have hxgt : R < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
        rw [hsupp x (le_of_lt hxgt), b_exp_zero_of_ge (le_of_lt hh0) hsupp (le_of_lt hxgt)]
        simp
    · exact integrable_indicator_closedBall R (Bf * Cb)
    · refine Filter.Eventually.of_forall fun x => ?_
      exact tendsto_const_nhds.mul (tendsto_diffQuot_exp_smul hb x)
  have hexp_lim : Tendsto (fun h : ℝ => Real.exp ((n : ℝ) * h)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun h : ℝ => Real.exp ((n : ℝ) * h)) (𝓝 (0 : ℝ))
        (𝓝 (Real.exp ((n : ℝ) * 0))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto
    simpa only [mul_zero, Real.exp_zero] using h0.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto
      (fun h : ℝ => Real.exp ((n : ℝ) * h) *
        ((∫ x, ((f (Real.exp h • x) - f x) / h) * ((b (Real.exp h • x) - b x) / h)) *
            (∫ x, f x * b x) -
          (∫ x, ((f (Real.exp h • x) - f x) / h) * b x) *
            (∫ x, f x * ((b (Real.exp h • x) - b x) / h))))
      (𝓝[>] 0) (𝓝 (1 * M f b)) := by
    unfold M
    exact hexp_lim.mul ((hA_lim.mul tendsto_const_nhds).sub (hB_lim.mul hC_lim))
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hev_Ioc] with h ⟨hh0, _⟩
  exact (det_identity_of_pos hh0 hf hb hsupp).symm

end ScaleLimit

/-! ## Section 3: Exact-equivalence bridge between correlation and compact scalar dilation -/

section Bridge

variable {n : ℕ}

private lemma lc_contDiff_one {F : E n → ℝ} (hSF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ 1 (lc F) := by
  have htop : ContDiff ℝ (⊤ : ℕ∞) (lc F) := Real.contDiff_exp.comp hSF.neg
  exact htop.of_le (by simp)

private lemma corr_iff_compact_dilation {F G : E n → ℝ}
    (hSF : ContDiff ℝ (⊤ : ℕ∞) F) (hSG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hI1 : Integrable (fun x => lc F x * lc G x))
    (hI2 : Integrable (fun x => rad (lc F) x * lc G x))
    (hI3 : Integrable (fun x => rad (lc G) x * lc F x))
    (hI4 : Integrable (fun x => rad (lc F) x * rad (lc G) x)) :
    (∫ x, rad (lc F) x * lc G x) * (∫ x, rad (lc G) x * lc F x) ≤
        (∫ x, rad (lc F) x * rad (lc G) x) * ∫ x, lc F x * lc G x ↔
      ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
        ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
          (∫ x, lc F x *
            (lc G (Real.exp h • x) * (max (1 - ‖Real.exp h • x‖ ^ 2 / R ^ 2) 0) ^ 2)) *
          (∫ x, lc F x *
            (lc G (Real.exp (-h) • x) * (max (1 - ‖Real.exp (-h) • x‖ ^ 2 / R ^ 2) 0) ^ 2)) ≤
          (∫ x, lc F x *
            (lc G x * (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2)) ^ 2 + ε * h ^ 2 := by
  have hf : ContDiff ℝ 1 (lc F) := lc_contDiff_one hSF
  have hg : ContDiff ℝ 1 (lc G) := lc_contDiff_one hSG
  have hcut : Tendsto (fun R : ℝ => M (lc F) (fun x => lc G x * chi R x))
      atTop (𝓝 (M (lc F) (lc G))) :=
    cutoff_limit (lc F) (lc G) hg hI1 hI2 hI3 hI4
  have hscale : ∀ R : ℝ, 0 < R →
      Tendsto (fun h : ℝ =>
        ((J (lc F) (fun x => lc G x * chi R x) 0) ^ 2 -
          J (lc F) (fun x => lc G x * chi R x) h * J (lc F) (fun x => lc G x * chi R x) (-h)) /
          h ^ 2)
        (𝓝[>] 0) (𝓝 (M (lc F) (fun x => lc G x * chi R x))) := by
    intro R hR
    exact scale_det_limit hf (hg.mul (chi_c1 R))
      (fun x hx => by rw [chi_zero hR hx, mul_zero])
  have hJ0 : ∀ R : ℝ,
      J (lc F) (fun x => lc G x * chi R x) 0 =
        ∫ x, lc F x * (lc G x * (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2) := by
    intro R
    simp only [J, chi, Real.exp_zero, one_smul]
  constructor
  · intro hle ε hε
    have hM0 : 0 ≤ M (lc F) (lc G) := sub_nonneg.mpr hle
    have hmemR : Set.Ioi (-ε / 2) ∈ 𝓝 (M (lc F) (lc G)) :=
      Ioi_mem_nhds (by linarith)
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (hcut.eventually hmemR)
    refine ⟨max R₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun R hR => ?_⟩
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hR)
    have hMR : -ε / 2 < M (lc F) (fun x => lc G x * chi R x) :=
      hR₁ R (le_trans (le_max_left _ _) hR)
    have hmemh : Set.Ioi (-ε) ∈ 𝓝 (M (lc F) (fun x => lc G x * chi R x)) :=
      Ioi_mem_nhds (by linarith)
    have hevh := (hscale R hRpos).eventually hmemh
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hevh
    refine ⟨δ / 2, half_pos hδpos, fun h hhpos hhle => ?_⟩
    have hmem : h ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi (0 : ℝ) := by
      refine ⟨?_, hhpos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hhpos]
      linarith
    have hgt : -ε <
        ((J (lc F) (fun x => lc G x * chi R x) 0) ^ 2 -
          J (lc F) (fun x => lc G x * chi R x) h * J (lc F) (fun x => lc G x * chi R x) (-h)) /
          h ^ 2 :=
      hδ hmem
    have hh2 : 0 < h ^ 2 := sq_pos_of_pos hhpos
    have hmul := (lt_div_iff₀ hh2).mp hgt
    rw [hJ0 R] at hmul
    unfold J chi at hmul
    linarith
  · intro hcond
    have hM0 : 0 ≤ M (lc F) (lc G) := by
      by_contra hlt
      push Not at hlt
      set ε : ℝ := -(M (lc F) (lc G)) / 2
      have hε : 0 < ε := by simp only [ε]; linarith
      obtain ⟨R₀, hR₀pos, hR₀⟩ := hcond ε hε
      have hMR_ge : ∀ R : ℝ, R₀ ≤ R → -ε ≤ M (lc F) (fun x => lc G x * chi R x) := by
        intro R hR
        have hRpos : 0 < R := lt_of_lt_of_le hR₀pos hR
        obtain ⟨h₀, hh₀pos, hh₀⟩ := hR₀ R hR
        apply ge_of_tendsto (hscale R hRpos)
        filter_upwards [Ioo_mem_nhdsGT hh₀pos] with h ⟨hhpos, hhlt⟩
        have hbound := hh₀ h hhpos (le_of_lt hhlt)
        rw [← hJ0 R] at hbound
        have hh2 : 0 < h ^ 2 := sq_pos_of_pos hhpos
        rw [le_div_iff₀ hh2]
        unfold J chi at hbound ⊢
        linarith
      have hM_ge : -ε ≤ M (lc F) (lc G) :=
        ge_of_tendsto hcut (Filter.eventually_atTop.mpr ⟨R₀, hMR_ge⟩)
      simp only [ε] at hM_ge
      linarith
    exact sub_nonneg.mp hM0

end Bridge

/-! ## Section 4: Reduction hypotheses `H1`, `H2`, `main`, and `exact_equivalence` -/

/-- Hypothesis 1 (Planar non-radial compact scalar-dilation condition, `n = 2`):
For smooth even convex `F, G : E 2 → ℝ` with `F 0 = G 0 = 0`, `F` non-radial, and the four given
integrabilities, the compact radial cutoff `χ_R(x) = (max (1 - ‖x‖² / R²) 0)²` satisfies the
vanishing-error midpoint scalar-dilation inequality `J_R(h) * J_R(-h) ≤ J_R(0)² + ε * h²`. -/
def H1 : Prop :=
  ∀ (F G : OMA.S_mo_222316.E 2 → ℝ),
    ConvexOn ℝ Set.univ F → ConvexOn ℝ Set.univ G →
    (∀ x, F (-x) = F x) → (∀ x, G (-x) = G x) →
    ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) G →
    F 0 = 0 → G 0 = 0 →
    (∃ x y, ‖x‖ = ‖y‖ ∧ F x ≠ F y) →
    MeasureTheory.Integrable (fun x => OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x) →
    MeasureTheory.Integrable
      (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x) →
    MeasureTheory.Integrable
      (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x) →
    MeasureTheory.Integrable
      (fun x =>
        OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x *
          OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x) →
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
        (∫ x, OMA.S_mo_222316.lc F x *
          (OMA.S_mo_222316.lc G (Real.exp h • x) *
            (max (1 - ‖Real.exp h • x‖ ^ 2 / R ^ 2) 0) ^ 2)) *
        (∫ x, OMA.S_mo_222316.lc F x *
          (OMA.S_mo_222316.lc G (Real.exp (-h) • x) *
            (max (1 - ‖Real.exp (-h) • x‖ ^ 2 / R ^ 2) 0) ^ 2)) ≤
        (∫ x, OMA.S_mo_222316.lc F x *
          (OMA.S_mo_222316.lc G x * (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2)) ^ 2 + ε * h ^ 2

/-- Hypothesis 2 (Higher-dimensional non-radial compact scalar-dilation condition, `3 ≤ n`):
For `3 ≤ n` and smooth even convex `F, G : E n → ℝ` with `F 0 = G 0 = 0`, `F` non-radial, and
the four given integrabilities, the compact radial cutoff `χ_R(x) = (max (1 - ‖x‖² / R²) 0)²`
satisfies the vanishing-error midpoint scalar-dilation inequality
`J_R(h) * J_R(-h) ≤ J_R(0)² + ε * h²`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ (F G : OMA.S_mo_222316.E n → ℝ),
      ConvexOn ℝ Set.univ F → ConvexOn ℝ Set.univ G →
      (∀ x, F (-x) = F x) → (∀ x, G (-x) = G x) →
      ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) G →
      F 0 = 0 → G 0 = 0 →
      (∃ x y, ‖x‖ = ‖y‖ ∧ F x ≠ F y) →
      MeasureTheory.Integrable (fun x => OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x) →
      MeasureTheory.Integrable
        (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x) →
      MeasureTheory.Integrable
        (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x) →
      MeasureTheory.Integrable
        (fun x =>
          OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x *
            OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x) →
      ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
        ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
          (∫ x, OMA.S_mo_222316.lc F x *
            (OMA.S_mo_222316.lc G (Real.exp h • x) *
              (max (1 - ‖Real.exp h • x‖ ^ 2 / R ^ 2) 0) ^ 2)) *
          (∫ x, OMA.S_mo_222316.lc F x *
            (OMA.S_mo_222316.lc G (Real.exp (-h) • x) *
              (max (1 - ‖Real.exp (-h) • x‖ ^ 2 / R ^ 2) 0) ^ 2)) ≤
          (∫ x, OMA.S_mo_222316.lc F x *
            (OMA.S_mo_222316.lc G x * (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2)) ^ 2 + ε * h ^ 2

/-- Main reduction theorem: `H1` and `H2` imply `OMA.R_mo_222316_R1.H2`. -/
theorem main : H1 → H2 → OMA.R_mo_222316_R1.H2 := by
  intro h1 h2 n hn F G hCF hCG hEF hEG hSF hSG hF0 hG0 hNR hI1 hI2 hI3 hI4
  rw [corr_iff_compact_dilation hSF hSG hI1 hI2 hI3 hI4]
  by_cases hn2 : n = 2
  · subst hn2
    exact h1 F G hCF hCG hEF hEG hSF hSG hF0 hG0 hNR hI1 hI2 hI3 hI4
  · exact h2 n (by omega) F G hCF hCG hEF hEG hSF hSG hF0 hG0 hNR hI1 hI2 hI3 hI4

/-- Exact equivalence: `(H1 ∧ H2) ↔ OMA.R_mo_222316_R1.H2`. -/
theorem exact_equivalence : (H1 ∧ H2) ↔ OMA.R_mo_222316_R1.H2 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact main h1 h2
  · intro htarget
    refine ⟨?_, ?_⟩
    · intro F G hCF hCG hEF hEG hSF hSG hF0 hG0 hNR hI1 hI2 hI3 hI4
      exact (corr_iff_compact_dilation hSF hSG hI1 hI2 hI3 hI4).mp
        (htarget 2 (by omega) F G hCF hCG hEF hEG hSF hSG hF0 hG0 hNR hI1 hI2 hI3 hI4)
    · intro n hn F G hCF hCG hEF hEG hSF hSG hF0 hG0 hNR hI1 hI2 hI3 hI4
      exact (corr_iff_compact_dilation hSF hSG hI1 hI2 hI3 hI4).mp
        (htarget n (by omega) F G hCF hCG hEF hEG hSF hSG hF0 hG0 hNR hI1 hI2 hI3 hI4)

end OMA.R_mo_222316_R1_H2_R1

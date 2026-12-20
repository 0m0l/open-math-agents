import OMAReductions.R_arxiv_2508_16152_R1
import Mathlib

-- Credit: @dynamicwebpaige
/- Complete proof of H1 for arxiv-2508.16152 (Conjecture 1: magnetic Dirichlet ground state
   on unit-area rectangles is minimized by the square):
   Proves lowestEigenvalue 1 B <= lowestEigenvalue a B for all 1 < a, 0 <= B with
   B^2 <= 8 * pi^2 * (a - a⁻¹)^2 via three self-contained steps:
   1. Sharp 1D Dirichlet Poincare inequality on (-1/2, 1/2) via the ground-state
      factorization f(x) = g(x) cos(pi x) and the fundamental theorem of calculus.
   2. Gauge-invariant 2D magnetic Poincare lower bound
      pi^2 * (a⁻¹^2 + a^2) <= lowestEigenvalue a B, removing the x- and y-components of
      the vector potential along each 1D slice by exact unitary gauge factors and applying
      Fubini.
   3. Smooth cutoff upper bound lowestEigenvalue 1 B <= 2 * pi^2 + B^2 / 8, using a
      separable real-valued trial family built from Real.smoothTransition * cos(pi x). -/

namespace OMA.Proof_arxiv_2508_16152_R1_H1

open MeasureTheory
open scoped ContDiff Topology
open OMA.S_arxiv_2508_16152
  (Plane unitSquare mass magneticX magneticY quadraticForm lowestEigenvalue)

/-! ### Step 1: Sharp 1D Dirichlet Poincare inequality on (-1/2, 1/2) -/

private lemma complex_sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma hasDerivAt_sq_norm {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => ‖g t‖ ^ 2) (2 * (g x).re * g'.re + 2 * (g x).im * g'.im) x := by
  have hre : HasDerivAt (fun t => (g t).re) g'.re x :=
    (Complex.reCLM.hasFDerivAt (x := g x)).comp_hasDerivAt x hg
  have him : HasDerivAt (fun t => (g t).im) g'.im x :=
    (Complex.imCLM.hasFDerivAt (x := g x)).comp_hasDerivAt x hg
  have hsq : HasDerivAt (fun t => (g t).re ^ 2 + (g t).im ^ 2)
      ((2 : ℕ) * (g x).re ^ (2 - 1) * g'.re + (2 : ℕ) * (g x).im ^ (2 - 1) * g'.im) x :=
    (hre.pow 2).add (him.pow 2)
  have heq : (fun t => ‖g t‖ ^ 2) = (fun t => (g t).re ^ 2 + (g t).im ^ 2) := by
    funext t
    exact complex_sq_norm_eq (g t)
  rw [heq]
  simpa using hsq

private lemma exists_margin_of_tsupport_subset_Ioo {f : ℝ → ℂ}
    (hsupp : HasCompactSupport f)
    (htsupp : tsupport f ⊆ Set.Ioo (-(1 : ℝ) / 2) (1 / 2)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ tsupport f ⊆ Set.Ioo (-(1 : ℝ) / 2 + δ) (1 / 2 - δ) := by
  rcases (tsupport f).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1 / 4, by norm_num, le_rfl, ?_⟩
    rw [hemp]
    exact Set.empty_subset _
  · obtain ⟨xmin, hxmin_mem, hxmin⟩ := hsupp.exists_isMinOn hne continuousOn_id
    obtain ⟨xmax, hxmax_mem, hxmax⟩ := hsupp.exists_isMaxOn hne continuousOn_id
    have hmin_gt : -(1 : ℝ) / 2 < xmin := (htsupp hxmin_mem).1
    have hmax_lt : xmax < 1 / 2 := (htsupp hxmax_mem).2
    let δ : ℝ := min (1 / 4) (min ((xmin + 1 / 2) / 2) ((1 / 2 - xmax) / 2))
    refine ⟨δ, ?_, min_le_left _ _, ?_⟩
    · refine lt_min (by norm_num) (lt_min ?_ ?_) <;> linarith
    · intro x hx
      have h1 : xmin ≤ x := hxmin hx
      have h2 : x ≤ xmax := hxmax hx
      have hd1 : δ ≤ (xmin + 1 / 2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hd2 : δ ≤ (1 / 2 - xmax) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩

private lemma setIntegral_Ioo_eq_intervalIntegral_of_vanish {a₀ b₀ : ℝ}
    (ha : -(1 : ℝ) / 2 < a₀) (hab : a₀ < b₀) (hb : b₀ < 1 / 2)
    {φ : ℝ → ℝ} (hvan : ∀ x, x ∉ Set.Ioo a₀ b₀ → φ x = 0) :
    ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), φ x = ∫ x in a₀..b₀, φ x := by
  rw [intervalIntegral.integral_of_le (le_of_lt hab), integral_Ioc_eq_integral_Ioo]
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  congr 1
  ext x
  by_cases hx : x ∈ Set.Ioo a₀ b₀
  · have hx' : x ∈ Set.Ioo (-(1 : ℝ) / 2) (1 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
  · by_cases hx' : x ∈ Set.Ioo (-(1 : ℝ) / 2) (1 / 2)
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hx', hvan x hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

private lemma poincare_1d {f : ℝ → ℂ} (hsmooth : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f)
    (htsupp : tsupport f ⊆ Set.Ioo (-(1 : ℝ) / 2) (1 / 2)) :
    Real.pi ^ 2 * ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), ‖f x‖ ^ 2 ≤
      ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), ‖deriv f x‖ ^ 2 := by
  obtain ⟨δ, hδ_pos, hδ_le, hsub⟩ := exists_margin_of_tsupport_subset_Ioo hsupp htsupp
  set a₀ : ℝ := -(1 : ℝ) / 2 + δ with ha₀_def
  set b₀ : ℝ := (1 : ℝ) / 2 - δ with hb₀_def
  have ha : -(1 : ℝ) / 2 < a₀ := by linarith
  have hab : a₀ < b₀ := by linarith
  have hb : b₀ < 1 / 2 := by linarith
  have hvan_f : ∀ x, x ∉ Set.Ioo a₀ b₀ → f x = 0 := by
    intro x hx
    have hnt : x ∉ tsupport f := fun h => hx (hsub h)
    exact image_eq_zero_of_notMem_tsupport hnt
  have hvan_df : ∀ x, x ∉ Set.Ioo a₀ b₀ → deriv f x = 0 := by
    intro x hx
    have hnt : x ∉ tsupport f := fun h => hx (hsub h)
    have hev : f =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnt] with t ht
      exact image_eq_zero_of_notMem_tsupport ht
    rw [hev.deriv_eq, deriv_const]
  have hInt_f : ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), ‖f x‖ ^ 2 =
      ∫ x in a₀..b₀, ‖f x‖ ^ 2 :=
    setIntegral_Ioo_eq_intervalIntegral_of_vanish ha hab hb fun x hx => by simp [hvan_f x hx]
  have hInt_df : ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), ‖deriv f x‖ ^ 2 =
      ∫ x in a₀..b₀, ‖deriv f x‖ ^ 2 :=
    setIntegral_Ioo_eq_intervalIntegral_of_vanish ha hab hb fun x hx => by simp [hvan_df x hx]
  rw [hInt_f, hInt_df]
  let g : ℝ → ℂ := fun x => f x / ((Real.cos (Real.pi * x) : ℝ) : ℂ)
  let Φ : ℝ → ℝ := fun x =>
    -Real.pi * ‖g x‖ ^ 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)
  let Φ' : ℝ → ℝ := fun x =>
    -Real.pi * (2 * (g x).re * (deriv g x).re + 2 * (g x).im * (deriv g x).im) *
        Real.sin (Real.pi * x) * Real.cos (Real.pi * x) +
      Real.pi ^ 2 * ‖g x‖ ^ 2 *
        (Real.sin (Real.pi * x) ^ 2 - Real.cos (Real.pi * x) ^ 2)
  have hf_diff : Differentiable ℝ f := hsmooth.differentiable (by simp)
  have hcos_pos : ∀ x ∈ Set.Ioo (-(1 : ℝ) / 2) (1 / 2), 0 < Real.cos (Real.pi * x) := by
    intro x hx
    apply Real.cos_pos_of_mem_Ioo
    have hpi := Real.pi_pos
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hIcc_sub : Set.Icc a₀ b₀ ⊆ Set.Ioo (-(1 : ℝ) / 2) (1 / 2) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcos_ne : ∀ x ∈ Set.Icc a₀ b₀, Real.cos (Real.pi * x) ≠ 0 := fun x hx =>
    (hcos_pos x (hIcc_sub hx)).ne'
  have hg_hasDeriv : ∀ x ∈ Set.Icc a₀ b₀, HasDerivAt g (deriv g x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hcos_d : HasDerivAt (fun t => Real.cos (Real.pi * t))
        (-Real.sin (Real.pi * x) * Real.pi) x :=
      (Real.hasDerivAt_cos (Real.pi * x)).comp x h1
    have hcosC_d : HasDerivAt (fun t => ((Real.cos (Real.pi * t) : ℝ) : ℂ))
        (((-Real.sin (Real.pi * x) * Real.pi : ℝ) : ℂ)) x :=
      (Complex.ofRealCLM.hasFDerivAt (x := Real.cos (Real.pi * x))).comp_hasDerivAt x hcos_d
    have hne : ((Real.cos (Real.pi * x) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hcos_ne x hx)
    exact ((hf_diff x).hasDerivAt.div hcosC_d hne).differentiableAt.hasDerivAt
  have hderiv_f_eq : ∀ x ∈ Set.Icc a₀ b₀,
      deriv f x = (((-Real.sin (Real.pi * x) * Real.pi : ℝ) : ℂ)) * g x +
        ((Real.cos (Real.pi * x) : ℝ) : ℂ) * deriv g x := by
    intro x hx
    have hev : f =ᶠ[𝓝 x] (fun t => ((Real.cos (Real.pi * t) : ℝ) : ℂ) * g t) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hIcc_sub hx)] with t ht
      have hne : ((Real.cos (Real.pi * t) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hcos_pos t ht).ne'
      dsimp only [g]
      exact (mul_div_cancel₀ (f t) hne).symm
    have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hcos_d : HasDerivAt (fun t => Real.cos (Real.pi * t))
        (-Real.sin (Real.pi * x) * Real.pi) x :=
      (Real.hasDerivAt_cos (Real.pi * x)).comp x h1
    have hcosC_d : HasDerivAt (fun t => ((Real.cos (Real.pi * t) : ℝ) : ℂ))
        (((-Real.sin (Real.pi * x) * Real.pi : ℝ) : ℂ)) x :=
      (Complex.ofRealCLM.hasFDerivAt (x := Real.cos (Real.pi * x))).comp_hasDerivAt x hcos_d
    have hmul : HasDerivAt (fun t => ((Real.cos (Real.pi * t) : ℝ) : ℂ) * g t)
        (((-Real.sin (Real.pi * x) * Real.pi : ℝ) : ℂ) * g x +
          ((Real.cos (Real.pi * x) : ℝ) : ℂ) * deriv g x) x :=
      hcosC_d.mul (hg_hasDeriv x hx)
    rw [hev.deriv_eq, hmul.deriv]
  have hΦ_hasDeriv : ∀ x ∈ Set.uIcc a₀ b₀, HasDerivAt Φ (Φ' x) x := by
    intro x hx
    rw [Set.uIcc_of_le (le_of_lt hab)] at hx
    have h1 : HasDerivAt (fun t => ‖g t‖ ^ 2)
        (2 * (g x).re * (deriv g x).re + 2 * (g x).im * (deriv g x).im) x :=
      hasDerivAt_sq_norm (hg_hasDeriv x hx)
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hsin : HasDerivAt (fun t => Real.sin (Real.pi * t))
        (Real.cos (Real.pi * x) * Real.pi) x :=
      (Real.hasDerivAt_sin (Real.pi * x)).comp x hlin
    have hcos : HasDerivAt (fun t => Real.cos (Real.pi * t))
        (-Real.sin (Real.pi * x) * Real.pi) x :=
      (Real.hasDerivAt_cos (Real.pi * x)).comp x hlin
    have hprod : HasDerivAt Φ
        ((-Real.pi * (2 * (g x).re * (deriv g x).re + 2 * (g x).im * (deriv g x).im) *
            Real.sin (Real.pi * x) +
            -Real.pi * ‖g x‖ ^ 2 * (Real.cos (Real.pi * x) * Real.pi)) *
          Real.cos (Real.pi * x) +
          (-Real.pi * ‖g x‖ ^ 2 * Real.sin (Real.pi * x)) *
            (-Real.sin (Real.pi * x) * Real.pi)) x :=
      (((h1.const_mul (-Real.pi)).mul hsin).mul hcos)
    exact hprod.congr_deriv (by dsimp only [Φ']; ring)
  have hpt_id : ∀ x ∈ Set.Icc a₀ b₀,
      ‖deriv f x‖ ^ 2 - Real.pi ^ 2 * ‖f x‖ ^ 2 =
        Real.cos (Real.pi * x) ^ 2 * ‖deriv g x‖ ^ 2 + Φ' x := by
    intro x hx
    have hfx : f x = ((Real.cos (Real.pi * x) : ℝ) : ℂ) * g x := by
      have hne : ((Real.cos (Real.pi * x) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hcos_ne x hx)
      dsimp only [g]
      exact (mul_div_cancel₀ (f x) hne).symm
    rw [hderiv_f_eq x hx, hfx]
    simp only [complex_sq_norm_eq, Φ', Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcont_f : Continuous f := hsmooth.continuous
  have hcont_df : Continuous (deriv f) := hsmooth.continuous_deriv (by simp)
  have hcont_cos : Continuous (fun x : ℝ => Real.cos (Real.pi * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hcont_sin : Continuous (fun x : ℝ => Real.sin (Real.pi * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcontOn_g : ContinuousOn g (Set.Icc a₀ b₀) :=
    hcont_f.continuousOn.div (Complex.continuous_ofReal.comp hcont_cos).continuousOn
      fun x hx => Complex.ofReal_ne_zero.mpr (hcos_ne x hx)
  have hcontOn_dg : ContinuousOn (deriv g) (Set.Icc a₀ b₀) := by
    have heq : Set.EqOn (deriv g)
        (fun x => (deriv f x + ((Real.sin (Real.pi * x) * Real.pi : ℝ) : ℂ) * g x) /
          ((Real.cos (Real.pi * x) : ℝ) : ℂ)) (Set.Icc a₀ b₀) := by
      intro x hx
      have hne : ((Real.cos (Real.pi * x) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hcos_ne x hx)
      dsimp only
      rw [hderiv_f_eq x hx]
      have hnum : (((-Real.sin (Real.pi * x) * Real.pi : ℝ) : ℂ)) * g x +
          ((Real.cos (Real.pi * x) : ℝ) : ℂ) * deriv g x +
          ((Real.sin (Real.pi * x) * Real.pi : ℝ) : ℂ) * g x =
          ((Real.cos (Real.pi * x) : ℝ) : ℂ) * deriv g x := by
        push_cast
        ring
      rw [hnum, mul_div_cancel_left₀ _ hne]
    refine ContinuousOn.congr ?_ heq
    have hnum_cont : ContinuousOn
        (fun x => deriv f x + ((Real.sin (Real.pi * x) * Real.pi : ℝ) : ℂ) * g x)
        (Set.Icc a₀ b₀) :=
      hcont_df.continuousOn.add
        ((Complex.continuous_ofReal.comp (hcont_sin.mul continuous_const)).continuousOn.mul
          hcontOn_g)
    exact hnum_cont.div (Complex.continuous_ofReal.comp hcont_cos).continuousOn
      fun x hx => Complex.ofReal_ne_zero.mpr (hcos_ne x hx)
  have hint_df : IntervalIntegrable (fun x => ‖deriv f x‖ ^ 2) volume a₀ b₀ :=
    (hcont_df.norm.pow 2).intervalIntegrable a₀ b₀
  have hint_f : IntervalIntegrable (fun x => Real.pi ^ 2 * ‖f x‖ ^ 2) volume a₀ b₀ :=
    (continuous_const.mul (hcont_f.norm.pow 2)).intervalIntegrable a₀ b₀
  have hint_main : IntervalIntegrable
      (fun x => Real.cos (Real.pi * x) ^ 2 * ‖deriv g x‖ ^ 2) volume a₀ b₀ := by
    have hc : ContinuousOn (fun x => Real.cos (Real.pi * x) ^ 2 * ‖deriv g x‖ ^ 2)
        (Set.uIcc a₀ b₀) := by
      rw [Set.uIcc_of_le (le_of_lt hab)]
      exact (hcont_cos.pow 2).continuousOn.mul (hcontOn_dg.norm.pow 2)
    exact hc.intervalIntegrable
  have hint_Φ' : IntervalIntegrable Φ' volume a₀ b₀ := by
    have hc : ContinuousOn Φ' (Set.uIcc a₀ b₀) := by
      rw [Set.uIcc_of_le (le_of_lt hab)]
      have hre_g : ContinuousOn (fun x => (g x).re) (Set.Icc a₀ b₀) :=
        Complex.continuous_re.comp_continuousOn hcontOn_g
      have him_g : ContinuousOn (fun x => (g x).im) (Set.Icc a₀ b₀) :=
        Complex.continuous_im.comp_continuousOn hcontOn_g
      have hre_dg : ContinuousOn (fun x => (deriv g x).re) (Set.Icc a₀ b₀) :=
        Complex.continuous_re.comp_continuousOn hcontOn_dg
      have him_dg : ContinuousOn (fun x => (deriv g x).im) (Set.Icc a₀ b₀) :=
        Complex.continuous_im.comp_continuousOn hcontOn_dg
      have ht1 : ContinuousOn
          (fun x => -Real.pi * (2 * (g x).re * (deriv g x).re + 2 * (g x).im * (deriv g x).im) *
            Real.sin (Real.pi * x) * Real.cos (Real.pi * x)) (Set.Icc a₀ b₀) :=
        (((continuousOn_const.mul
            (((continuousOn_const.mul hre_g).mul hre_dg).add
              ((continuousOn_const.mul him_g).mul him_dg))).mul
            hcont_sin.continuousOn).mul hcont_cos.continuousOn)
      have ht2 : ContinuousOn
          (fun x => Real.pi ^ 2 * ‖g x‖ ^ 2 *
            (Real.sin (Real.pi * x) ^ 2 - Real.cos (Real.pi * x) ^ 2)) (Set.Icc a₀ b₀) :=
        (continuousOn_const.mul (hcontOn_g.norm.pow 2)).mul
          ((hcont_sin.pow 2).sub (hcont_cos.pow 2)).continuousOn
      exact ht1.add ht2
    exact hc.intervalIntegrable
  have hΦ_int : ∫ x in a₀..b₀, Φ' x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_hasDeriv hint_Φ']
    have ha0 : a₀ ∉ Set.Ioo a₀ b₀ := fun h => lt_irrefl a₀ h.1
    have hb0 : b₀ ∉ Set.Ioo a₀ b₀ := fun h => lt_irrefl b₀ h.2
    have hga : g a₀ = 0 := by simp [g, hvan_f a₀ ha0]
    have hgb : g b₀ = 0 := by simp [g, hvan_f b₀ hb0]
    simp [Φ, hga, hgb]
  have hnonneg : 0 ≤ ∫ x in a₀..b₀, Real.cos (Real.pi * x) ^ 2 * ‖deriv g x‖ ^ 2 :=
    intervalIntegral.integral_nonneg (le_of_lt hab) fun x _ => by positivity
  have hdiff_eq :
      (∫ x in a₀..b₀, ‖deriv f x‖ ^ 2) - Real.pi ^ 2 * (∫ x in a₀..b₀, ‖f x‖ ^ 2) =
        ∫ x in a₀..b₀, Real.cos (Real.pi * x) ^ 2 * ‖deriv g x‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint_df hint_f]
    have hcongr : ∫ x in a₀..b₀, (‖deriv f x‖ ^ 2 - Real.pi ^ 2 * ‖f x‖ ^ 2) =
        ∫ x in a₀..b₀, (Real.cos (Real.pi * x) ^ 2 * ‖deriv g x‖ ^ 2 + Φ' x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (le_of_lt hab)] at hx
      exact hpt_id x hx
    rw [hcongr, intervalIntegral.integral_add hint_main hint_Φ', hΦ_int, add_zero]
  linarith

/-! ### Step 2: Gauge-invariant 2D magnetic Poincare lower bound -/

private lemma integrableOn_unitSquare_of_continuous {f : Plane → ℝ} (hf : Continuous f) :
    IntegrableOn f unitSquare volume := by
  have hsub : unitSquare ⊆
      Set.Icc (-(1 : ℝ) / 2) (1 / 2) ×ˢ Set.Icc (-(1 : ℝ) / 2) (1 / 2) :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub

private lemma continuous_magneticX {B : ℝ} {u : Plane → ℂ} (hsmooth : ContDiff ℝ ∞ u) :
    Continuous (magneticX B u) := by
  have hdf : Continuous (fun p : Plane => fderiv ℝ u p (1, 0)) :=
    (hsmooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpot : Continuous (fun p : Plane =>
      Complex.I * ((B * p.2 / 2 : ℝ) : ℂ) * u p) :=
    (continuous_const.mul
      (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_snd).div_const 2))).mul hsmooth.continuous
  exact hdf.add hpot

private lemma continuous_magneticY {B : ℝ} {u : Plane → ℂ} (hsmooth : ContDiff ℝ ∞ u) :
    Continuous (magneticY B u) := by
  have hdf : Continuous (fun p : Plane => fderiv ℝ u p (0, 1)) :=
    (hsmooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpot : Continuous (fun p : Plane =>
      Complex.I * ((B * p.1 / 2 : ℝ) : ℂ) * u p) :=
    (continuous_const.mul
      (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_fst).div_const 2))).mul hsmooth.continuous
  exact hdf.sub hpot

private lemma slice_x_poincare {B : ℝ} {u : Plane → ℂ} (hsmooth : ContDiff ℝ ∞ u)
    (hsupp : HasCompactSupport u) (htsupp : tsupport u ⊆ unitSquare) (y : ℝ) :
    Real.pi ^ 2 * ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), ‖u (x, y)‖ ^ 2 ≤
      ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), ‖magneticX B u (x, y)‖ ^ 2 := by
  let h : ℝ → ℂ := fun x => Complex.exp (Complex.I * ((B * y * x / 2 : ℝ) : ℂ)) * u (x, y)
  have h_smooth : ContDiff ℝ ∞ h := by
    have hphase : ContDiff ℝ ∞ (fun x : ℝ => Complex.I * ((B * y * x / 2 : ℝ) : ℂ)) :=
      contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).div_const 2))
    have hslice : ContDiff ℝ ∞ (fun x : ℝ => u (x, y)) :=
      hsmooth.comp (contDiff_id.prodMk contDiff_const)
    exact (Complex.contDiff_exp.comp hphase).mul hslice
  have h_tsupp_pre : tsupport h ⊆ (fun x : ℝ => (x, y)) ⁻¹' tsupport u := by
    refine (tsupport_mul_subset_right (f := fun x => Complex.exp (Complex.I * ((B * y * x / 2 : ℝ) : ℂ)))
      (g := fun x => u (x, y))).trans ?_
    refine closure_minimal ?_ ((isClosed_tsupport u).preimage (continuous_id.prodMk continuous_const))
    intro x hx
    exact subset_closure hx
  have h_supp : HasCompactSupport h := by
    have hcomp : IsCompact (Prod.fst '' tsupport u) := hsupp.image continuous_fst
    refine hcomp.of_isClosed_subset (isClosed_tsupport h) ?_
    intro x hx
    exact ⟨(x, y), h_tsupp_pre hx, rfl⟩
  have h_tsupp : tsupport h ⊆ Set.Ioo (-(1 : ℝ) / 2) (1 / 2) := fun x hx =>
    (htsupp (h_tsupp_pre hx)).1
  have h_norm : ∀ x : ℝ, ‖h x‖ = ‖u (x, y)‖ := by
    intro x
    simp only [h, norm_mul]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h_deriv_norm : ∀ x : ℝ, ‖deriv h x‖ = ‖magneticX B u (x, y)‖ := by
    intro x
    have hu_fd : HasFDerivAt u (fderiv ℝ u (x, y)) (x, y) :=
      (hsmooth.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hslice_d : HasDerivAt (fun t : ℝ => u (t, y)) (fderiv ℝ u (x, y) (1, 0)) x :=
      hu_fd.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    have harg_r : HasDerivAt (fun t : ℝ => B * y * t / 2) (B * y / 2) x := by
      have h1 : HasDerivAt (fun t : ℝ => B * y * t) (B * y) x := by
        simpa using (hasDerivAt_id x).const_mul (B * y)
      exact h1.div_const 2
    have hof : HasDerivAt (fun t : ℝ => ((B * y * t / 2 : ℝ) : ℂ)) ((B * y / 2 : ℝ) : ℂ) x :=
      (Complex.ofRealCLM.hasFDerivAt (x := B * y * x / 2)).comp_hasDerivAt x harg_r
    have harg_c : HasDerivAt (fun t : ℝ => Complex.I * ((B * y * t / 2 : ℝ) : ℂ))
        (Complex.I * ((B * y / 2 : ℝ) : ℂ)) x :=
      hof.const_mul Complex.I
    have hexp_d : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((B * y * t / 2 : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((B * y * x / 2 : ℝ) : ℂ)) *
          (Complex.I * ((B * y / 2 : ℝ) : ℂ))) x :=
      harg_c.cexp
    have hh_d : HasDerivAt h
        (Complex.exp (Complex.I * ((B * y * x / 2 : ℝ) : ℂ)) * magneticX B u (x, y)) x :=
      (hexp_d.mul hslice_d).congr_deriv (by unfold magneticX; ring)
    rw [hh_d.deriv, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hp := poincare_1d h_smooth h_supp h_tsupp
  simpa only [h_norm, h_deriv_norm] using hp

private lemma slice_y_poincare {B : ℝ} {u : Plane → ℂ} (hsmooth : ContDiff ℝ ∞ u)
    (hsupp : HasCompactSupport u) (htsupp : tsupport u ⊆ unitSquare) (x : ℝ) :
    Real.pi ^ 2 * ∫ y in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), ‖u (x, y)‖ ^ 2 ≤
      ∫ y in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), ‖magneticY B u (x, y)‖ ^ 2 := by
  let h : ℝ → ℂ := fun y => Complex.exp (-Complex.I * ((B * x * y / 2 : ℝ) : ℂ)) * u (x, y)
  have h_smooth : ContDiff ℝ ∞ h := by
    have hphase : ContDiff ℝ ∞ (fun y : ℝ => -Complex.I * ((B * x * y / 2 : ℝ) : ℂ)) :=
      contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).div_const 2))
    have hslice : ContDiff ℝ ∞ (fun y : ℝ => u (x, y)) :=
      hsmooth.comp (contDiff_const.prodMk contDiff_id)
    exact (Complex.contDiff_exp.comp hphase).mul hslice
  have h_tsupp_pre : tsupport h ⊆ (fun y : ℝ => (x, y)) ⁻¹' tsupport u := by
    refine (tsupport_mul_subset_right (f := fun y => Complex.exp (-Complex.I * ((B * x * y / 2 : ℝ) : ℂ)))
      (g := fun y => u (x, y))).trans ?_
    refine closure_minimal ?_ ((isClosed_tsupport u).preimage (continuous_const.prodMk continuous_id))
    intro y hy
    exact subset_closure hy
  have h_supp : HasCompactSupport h := by
    have hcomp : IsCompact (Prod.snd '' tsupport u) := hsupp.image continuous_snd
    refine hcomp.of_isClosed_subset (isClosed_tsupport h) ?_
    intro y hy
    exact ⟨(x, y), h_tsupp_pre hy, rfl⟩
  have h_tsupp : tsupport h ⊆ Set.Ioo (-(1 : ℝ) / 2) (1 / 2) := fun y hy =>
    (htsupp (h_tsupp_pre hy)).2
  have hexp_norm : ∀ y : ℝ, ‖Complex.exp (-Complex.I * ((B * x * y / 2 : ℝ) : ℂ))‖ = 1 := by
    intro y
    have hrew : -Complex.I * ((B * x * y / 2 : ℝ) : ℂ) =
        (((-(B * x * y / 2) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  have h_norm : ∀ y : ℝ, ‖h y‖ = ‖u (x, y)‖ := by
    intro y
    simp only [h, norm_mul, hexp_norm, one_mul]
  have h_deriv_norm : ∀ y : ℝ, ‖deriv h y‖ = ‖magneticY B u (x, y)‖ := by
    intro y
    have hu_fd : HasFDerivAt u (fderiv ℝ u (x, y)) (x, y) :=
      (hsmooth.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hslice_d : HasDerivAt (fun t : ℝ => u (x, t)) (fderiv ℝ u (x, y) (0, 1)) y :=
      hu_fd.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    have harg_r : HasDerivAt (fun t : ℝ => B * x * t / 2) (B * x / 2) y := by
      have h1 : HasDerivAt (fun t : ℝ => B * x * t) (B * x) y := by
        simpa using (hasDerivAt_id y).const_mul (B * x)
      exact h1.div_const 2
    have hof : HasDerivAt (fun t : ℝ => ((B * x * t / 2 : ℝ) : ℂ)) ((B * x / 2 : ℝ) : ℂ) y :=
      (Complex.ofRealCLM.hasFDerivAt (x := B * x * y / 2)).comp_hasDerivAt y harg_r
    have harg_c : HasDerivAt (fun t : ℝ => -Complex.I * ((B * x * t / 2 : ℝ) : ℂ))
        (-Complex.I * ((B * x / 2 : ℝ) : ℂ)) y :=
      hof.const_mul (-Complex.I)
    have hexp_d : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * ((B * x * t / 2 : ℝ) : ℂ)))
        (Complex.exp (-Complex.I * ((B * x * y / 2 : ℝ) : ℂ)) *
          (-Complex.I * ((B * x / 2 : ℝ) : ℂ))) y :=
      harg_c.cexp
    have hh_d : HasDerivAt h
        (Complex.exp (-Complex.I * ((B * x * y / 2 : ℝ) : ℂ)) * magneticY B u (x, y)) y :=
      (hexp_d.mul hslice_d).congr_deriv (by unfold magneticY; ring)
    rw [hh_d.deriv, norm_mul, hexp_norm, one_mul]
  have hp := poincare_1d h_smooth h_supp h_tsupp
  simpa only [h_norm, h_deriv_norm] using hp

private lemma quadraticForm_ge_poincare (a B : ℝ) {u : Plane → ℂ}
    (hsmooth : ContDiff ℝ ∞ u) (hsupp : HasCompactSupport u)
    (htsupp : tsupport u ⊆ unitSquare) :
    Real.pi ^ 2 * (a⁻¹ ^ 2 + a ^ 2) * mass u ≤ quadraticForm a B u := by
  let I : Set ℝ := Set.Ioo (-(1 : ℝ) / 2) (1 / 2)
  have hu_int : IntegrableOn (fun p : Plane => ‖u p‖ ^ 2) (I ×ˢ I) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrableOn_unitSquare_of_continuous (hsmooth.continuous.norm.pow 2)
  have hX_int : IntegrableOn (fun p : Plane => ‖magneticX B u p‖ ^ 2) (I ×ˢ I)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrableOn_unitSquare_of_continuous ((continuous_magneticX hsmooth).norm.pow 2)
  have hY_int : IntegrableOn (fun p : Plane => ‖magneticY B u p‖ ^ 2) (I ×ˢ I)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrableOn_unitSquare_of_continuous ((continuous_magneticY hsmooth).norm.pow 2)
  have hX_bound : Real.pi ^ 2 * mass u ≤
      ∫ p : Plane, ‖magneticX B u p‖ ^ 2 ∂(volume.restrict unitSquare) := by
    have hu_prod : Integrable (fun p : Plane => ‖u p‖ ^ 2)
        ((volume.restrict I).prod (volume.restrict I)) := by
      rwa [Measure.prod_restrict]
    have hX_prod : Integrable (fun p : Plane => ‖magneticX B u p‖ ^ 2)
        ((volume.restrict I).prod (volume.restrict I)) := by
      rwa [Measure.prod_restrict]
    have hle := integral_mono (hu_prod.integral_prod_right.const_mul (Real.pi ^ 2))
      hX_prod.integral_prod_right (fun y => slice_x_poincare hsmooth hsupp htsupp y)
    rw [integral_const_mul] at hle
    have hswap_u : ∫ y in I, ∫ x in I, ‖u (x, y)‖ ^ 2 = mass u := by
      have h1 := setIntegral_prod (fun q : Plane => ‖u q.swap‖ ^ 2) (s := I) (t := I)
        (μ := volume) (ν := volume)
        (by
          rw [← Measure.volume_eq_prod]
          exact integrableOn_unitSquare_of_continuous
            ((hsmooth.continuous.comp continuous_swap).norm.pow 2))
      have h2 := setIntegral_prod_swap I I (fun p : Plane => ‖u p‖ ^ 2) (μ := volume) (ν := volume)
      simp only [Prod.swap_prod_mk] at h1
      rw [← h1, h2, ← Measure.volume_eq_prod]
      rfl
    have hswap_X : ∫ y in I, ∫ x in I, ‖magneticX B u (x, y)‖ ^ 2 =
        ∫ p : Plane, ‖magneticX B u p‖ ^ 2 ∂(volume.restrict unitSquare) := by
      have h1 := setIntegral_prod (fun q : Plane => ‖magneticX B u q.swap‖ ^ 2) (s := I) (t := I)
        (μ := volume) (ν := volume)
        (by
          rw [← Measure.volume_eq_prod]
          exact integrableOn_unitSquare_of_continuous
            (((continuous_magneticX hsmooth).comp continuous_swap).norm.pow 2))
      have h2 := setIntegral_prod_swap I I (fun p : Plane => ‖magneticX B u p‖ ^ 2)
        (μ := volume) (ν := volume)
      simp only [Prod.swap_prod_mk] at h1
      rw [← h1, h2, ← Measure.volume_eq_prod]
      rfl
    rwa [hswap_u, hswap_X] at hle
  have hY_bound : Real.pi ^ 2 * mass u ≤
      ∫ p : Plane, ‖magneticY B u p‖ ^ 2 ∂(volume.restrict unitSquare) := by
    have hu_prod : Integrable (fun p : Plane => ‖u p‖ ^ 2)
        ((volume.restrict I).prod (volume.restrict I)) := by
      rwa [Measure.prod_restrict]
    have hY_prod : Integrable (fun p : Plane => ‖magneticY B u p‖ ^ 2)
        ((volume.restrict I).prod (volume.restrict I)) := by
      rwa [Measure.prod_restrict]
    have hle := integral_mono (hu_prod.integral_prod_left.const_mul (Real.pi ^ 2))
      hY_prod.integral_prod_left (fun x => slice_y_poincare hsmooth hsupp htsupp x)
    rw [integral_const_mul] at hle
    have hfu : ∫ x in I, ∫ y in I, ‖u (x, y)‖ ^ 2 = mass u := by
      rw [← setIntegral_prod _ hu_int, ← Measure.volume_eq_prod]
      rfl
    have hfY : ∫ x in I, ∫ y in I, ‖magneticY B u (x, y)‖ ^ 2 =
        ∫ p : Plane, ‖magneticY B u p‖ ^ 2 ∂(volume.restrict unitSquare) := by
      rw [← setIntegral_prod _ hY_int, ← Measure.volume_eq_prod]
      rfl
    rwa [hfu, hfY] at hle
  have hq_split : quadraticForm a B u =
      a⁻¹ ^ 2 * (∫ p : Plane, ‖magneticX B u p‖ ^ 2 ∂(volume.restrict unitSquare)) +
        a ^ 2 * (∫ p : Plane, ‖magneticY B u p‖ ^ 2 ∂(volume.restrict unitSquare)) := by
    unfold quadraticForm
    have hX_u : IntegrableOn (fun p : Plane => ‖magneticX B u p‖ ^ 2) unitSquare volume := by
      rwa [Measure.volume_eq_prod]
    have hY_u : IntegrableOn (fun p : Plane => ‖magneticY B u p‖ ^ 2) unitSquare volume := by
      rwa [Measure.volume_eq_prod]
    rw [integral_add (hX_u.const_mul (a⁻¹ ^ 2)) (hY_u.const_mul (a ^ 2)),
      integral_const_mul, integral_const_mul]
  rw [hq_split]
  have h1 : a⁻¹ ^ 2 * (Real.pi ^ 2 * mass u) ≤
      a⁻¹ ^ 2 * ∫ p : Plane, ‖magneticX B u p‖ ^ 2 ∂(volume.restrict unitSquare) :=
    mul_le_mul_of_nonneg_left hX_bound (sq_nonneg _)
  have h2 : a ^ 2 * (Real.pi ^ 2 * mass u) ≤
      a ^ 2 * ∫ p : Plane, ‖magneticY B u p‖ ^ 2 ∂(volume.restrict unitSquare) :=
    mul_le_mul_of_nonneg_left hY_bound (sq_nonneg _)
  linarith

/-! ### Step 3: Smooth cutoff upper bound on the unit square -/

private lemma integral_cos_sq_Ioo :
    ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), Real.cos (Real.pi * x) ^ 2 = 1 / 2 := by
  have hle : (-(1 : ℝ) / 2) ≤ 1 / 2 := by norm_num
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  let F : ℝ → ℝ := fun x => x / 2 + Real.sin (2 * Real.pi * x) / (4 * Real.pi)
  have hF : ∀ x ∈ Set.uIcc (-(1 : ℝ) / 2) (1 / 2),
      HasDerivAt F (Real.cos (Real.pi * x) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have h3 : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t) / (4 * Real.pi))
        (Real.cos (2 * Real.pi * x) * (2 * Real.pi) / (4 * Real.pi)) x :=
      ((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x h2).div_const (4 * Real.pi)
    have h4 : HasDerivAt F
        (1 / 2 + Real.cos (2 * Real.pi * x) * (2 * Real.pi) / (4 * Real.pi)) x :=
      h1.add h3
    refine h4.congr_deriv ?_
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hdouble : Real.cos (2 * Real.pi * x) = 2 * Real.cos (Real.pi * x) ^ 2 - 1 := by
      rw [mul_assoc, Real.cos_two_mul]
    rw [hdouble]
    field_simp
    ring
  have hint : IntervalIntegrable (fun x => Real.cos (Real.pi * x) ^ 2) volume (-(1 : ℝ) / 2) (1 / 2) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hs1 : Real.sin (2 * Real.pi * (1 / 2 : ℝ)) = 0 := by
    have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [this, Real.sin_pi]
  have hs2 : Real.sin (2 * Real.pi * (-(1 : ℝ) / 2)) = 0 := by
    have : 2 * Real.pi * (-(1 : ℝ) / 2) = -Real.pi := by ring
    rw [this, Real.sin_neg, Real.sin_pi, neg_zero]
  simp only [F, hs1, hs2, zero_div, add_zero]
  ring

private lemma integral_sin_sq_Ioo :
    ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), Real.sin (Real.pi * x) ^ 2 = 1 / 2 := by
  have hle : (-(1 : ℝ) / 2) ≤ 1 / 2 := by norm_num
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  have hcos : ∫ x in (-(1 : ℝ) / 2)..(1 / 2), Real.cos (Real.pi * x) ^ 2 = 1 / 2 := by
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    exact integral_cos_sq_Ioo
  have hsum : ∫ x in (-(1 : ℝ) / 2)..(1 / 2),
      (Real.sin (Real.pi * x) ^ 2 + Real.cos (Real.pi * x) ^ 2) = 1 := by
    have h1 : ∀ x : ℝ, Real.sin (Real.pi * x) ^ 2 + Real.cos (Real.pi * x) ^ 2 = 1 :=
      fun x => Real.sin_sq_add_cos_sq (Real.pi * x)
    simp only [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hsi : IntervalIntegrable (fun x => Real.sin (Real.pi * x) ^ 2) volume (-(1 : ℝ) / 2) (1 / 2) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  have hci : IntervalIntegrable (fun x => Real.cos (Real.pi * x) ^ 2) volume (-(1 : ℝ) / 2) (1 / 2) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hsi hci] at hsum
  linarith

private lemma exists_smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := deriv Real.smoothTransition) (s := Set.Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with ht0 | ht0
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [isOpen_Iio.mem_nhds ht0] with s hs
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _
  · rcases lt_or_ge 1 t with ht1 | ht1
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht1] with s hs
        exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_max_right _ _
    · exact (hC t ⟨ht0, ht1⟩).trans (le_max_left _ _)

private noncomputable def cutoff (ε x : ℝ) : ℝ :=
  Real.smoothTransition ((1 / 2 - ε - x) / ε) * Real.smoothTransition ((x + 1 / 2 - ε) / ε)

private noncomputable def trial1D (ε x : ℝ) : ℝ :=
  cutoff ε x * Real.cos (Real.pi * x)

private noncomputable def trial2D (ε : ℝ) (p : Plane) : ℂ :=
  ((trial1D ε p.1 * trial1D ε p.2 : ℝ) : ℂ)

private lemma cutoff_contDiff (ε : ℝ) : ContDiff ℝ ∞ (cutoff ε) := by
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => (1 / 2 - ε - x) / ε) :=
    (contDiff_const.sub contDiff_id).div_const ε
  have h2 : ContDiff ℝ ∞ (fun x : ℝ => (x + 1 / 2 - ε) / ε) :=
    ((contDiff_id.add contDiff_const).sub contDiff_const).div_const ε
  exact (hst.comp h1).mul (hst.comp h2)

private lemma trial1D_contDiff (ε : ℝ) : ContDiff ℝ ∞ (trial1D ε) :=
  (cutoff_contDiff ε).mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private lemma trial2D_contDiff (ε : ℝ) : ContDiff ℝ ∞ (trial2D ε) :=
  Complex.ofRealCLM.contDiff.comp
    (((trial1D_contDiff ε).comp contDiff_fst).mul ((trial1D_contDiff ε).comp contDiff_snd))

private lemma cutoff_bounds (ε x : ℝ) : 0 ≤ cutoff ε x ∧ cutoff ε x ≤ 1 := by
  unfold cutoff
  have h1 := Real.smoothTransition.nonneg ((1 / 2 - ε - x) / ε)
  have h2 := Real.smoothTransition.nonneg ((x + 1 / 2 - ε) / ε)
  have h3 := Real.smoothTransition.le_one ((1 / 2 - ε - x) / ε)
  have h4 := Real.smoothTransition.le_one ((x + 1 / 2 - ε) / ε)
  exact ⟨mul_nonneg h1 h2, by nlinarith⟩

private lemma cutoff_eq_one_of_mem_Icc {ε x : ℝ} (hε : 0 < ε)
    (hx : x ∈ Set.Icc (-(1 : ℝ) / 2 + 2 * ε) (1 / 2 - 2 * ε)) :
    cutoff ε x = 1 := by
  unfold cutoff
  have h1 : 1 ≤ (1 / 2 - ε - x) / ε := by
    rw [le_div_iff₀ hε]
    linarith [hx.2]
  have h2 : 1 ≤ (x + 1 / 2 - ε) / ε := by
    rw [le_div_iff₀ hε]
    linarith [hx.1]
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private lemma cutoff_eq_zero_of_notMem_Ioo {ε x : ℝ} (hε : 0 < ε)
    (hx : x ∉ Set.Ioo (-(1 : ℝ) / 2 + ε) (1 / 2 - ε)) :
    cutoff ε x = 0 := by
  unfold cutoff
  rcases le_or_gt x (-(1 : ℝ) / 2 + ε) with hle | hgt
  · have h2 : (x + 1 / 2 - ε) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]
  · have hge : 1 / 2 - ε ≤ x := by
      by_contra hlt
      exact hx ⟨hgt, lt_of_not_ge hlt⟩
    have h1 : (1 / 2 - ε - x) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

private lemma trial2D_tsupport_subset_and_compact {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8) :
    HasCompactSupport (trial2D ε) ∧ tsupport (trial2D ε) ⊆ unitSquare := by
  let K : Set Plane :=
    Set.Icc (-(1 : ℝ) / 2 + ε) (1 / 2 - ε) ×ˢ Set.Icc (-(1 : ℝ) / 2 + ε) (1 / 2 - ε)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_closed : IsClosed K := isClosed_Icc.prod isClosed_Icc
  have hK_sub : K ⊆ unitSquare := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hts : tsupport (trial2D ε) ⊆ K := by
    refine closure_minimal ?_ hK_closed
    rintro ⟨x, y⟩ hmem
    have hne : trial2D ε (x, y) ≠ 0 := hmem
    have h1 : trial1D ε x ≠ 0 := by
      intro h0
      exact hne (by simp [trial2D, h0])
    have h2 : trial1D ε y ≠ 0 := by
      intro h0
      exact hne (by simp [trial2D, h0])
    have hx : x ∈ Set.Ioo (-(1 : ℝ) / 2 + ε) (1 / 2 - ε) := by
      by_contra hnot
      exact h1 (by simp [trial1D, cutoff_eq_zero_of_notMem_Ioo hε hnot])
    have hy : y ∈ Set.Ioo (-(1 : ℝ) / 2 + ε) (1 / 2 - ε) := by
      by_contra hnot
      exact h2 (by simp [trial1D, cutoff_eq_zero_of_notMem_Ioo hε hnot])
    exact ⟨Set.Ioo_subset_Icc_self hx, Set.Ioo_subset_Icc_self hy⟩
  have _ : ε < 1 / 8 := hε8
  exact ⟨hK_comp.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hK_sub⟩

private lemma abs_deriv_cutoff_le {ε M : ℝ} (hε : 0 < ε) (hM0 : 0 ≤ M)
    (hM : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M) (x : ℝ) :
    |deriv (cutoff ε) x| ≤ 2 * M / ε := by
  have hst_diff : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
  have h1_arg : HasDerivAt (fun t : ℝ => (1 / 2 - ε - t) / ε) (-1 / ε) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 / 2 - ε - t) (-1) x :=
      ((hasDerivAt_const x (1 / 2 - ε)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
    exact hsub.div_const ε
  have h2_arg : HasDerivAt (fun t : ℝ => (t + 1 / 2 - ε) / ε) (1 / ε) x := by
    have hadd : HasDerivAt (fun t : ℝ => t + 1 / 2 - ε) 1 x :=
      (((hasDerivAt_id' x).add (hasDerivAt_const x (1 / 2 : ℝ))).sub
        (hasDerivAt_const x ε)).congr_deriv (by ring)
    exact hadd.div_const ε
  have hd1 := (hst_diff ((1 / 2 - ε - x) / ε)).hasDerivAt.comp x h1_arg
  have hd2 := (hst_diff ((x + 1 / 2 - ε) / ε)).hasDerivAt.comp x h2_arg
  have hprod : HasDerivAt (cutoff ε)
      (deriv Real.smoothTransition ((1 / 2 - ε - x) / ε) * (-1 / ε) *
          Real.smoothTransition ((x + 1 / 2 - ε) / ε) +
        Real.smoothTransition ((1 / 2 - ε - x) / ε) *
          (deriv Real.smoothTransition ((x + 1 / 2 - ε) / ε) * (1 / ε))) x :=
    hd1.mul hd2
  rw [hprod.deriv]
  have hs1 : |Real.smoothTransition ((x + 1 / 2 - ε) / ε)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hs2 : |Real.smoothTransition ((1 / 2 - ε - x) / ε)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hm1 := hM ((1 / 2 - ε - x) / ε)
  have hm2 := hM ((x + 1 / 2 - ε) / ε)
  have habs1 : |deriv Real.smoothTransition ((1 / 2 - ε - x) / ε) * (-1 / ε) *
      Real.smoothTransition ((x + 1 / 2 - ε) / ε)| ≤ M / ε := by
    rw [abs_mul, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hε]
    calc
      |deriv Real.smoothTransition ((1 / 2 - ε - x) / ε)| * (1 / ε) *
          |Real.smoothTransition ((x + 1 / 2 - ε) / ε)|
        ≤ M * (1 / ε) * 1 := by gcongr
      _ = M / ε := by ring
  have habs2 : |Real.smoothTransition ((1 / 2 - ε - x) / ε) *
      (deriv Real.smoothTransition ((x + 1 / 2 - ε) / ε) * (1 / ε))| ≤ M / ε := by
    rw [abs_mul, abs_mul, abs_div, abs_one, abs_of_pos hε]
    calc
      |Real.smoothTransition ((1 / 2 - ε - x) / ε)| *
          (|deriv Real.smoothTransition ((x + 1 / 2 - ε) / ε)| * (1 / ε))
        ≤ 1 * (M * (1 / ε)) := by gcongr
      _ = M / ε := by ring
  have htri := abs_add_le
    (deriv Real.smoothTransition ((1 / 2 - ε - x) / ε) * (-1 / ε) *
      Real.smoothTransition ((x + 1 / 2 - ε) / ε))
    (Real.smoothTransition ((1 / 2 - ε - x) / ε) *
      (deriv Real.smoothTransition ((x + 1 / 2 - ε) / ε) * (1 / ε)))
  calc
    |deriv Real.smoothTransition ((1 / 2 - ε - x) / ε) * (-1 / ε) *
        Real.smoothTransition ((x + 1 / 2 - ε) / ε) +
      Real.smoothTransition ((1 / 2 - ε - x) / ε) *
        (deriv Real.smoothTransition ((x + 1 / 2 - ε) / ε) * (1 / ε))|
      ≤ M / ε + M / ε := by linarith
    _ = 2 * M / ε := by ring

private lemma abs_cos_pi_mul_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.cos (Real.pi * x)| ≤ Real.pi * (1 / 2 - |x|) := by
  have h1 : |Real.cos (Real.pi * x)| = |Real.cos (Real.pi * |x|)| := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, Real.cos_neg]
  rw [h1]
  have h2 : Real.cos (Real.pi * |x|) = Real.sin (Real.pi * (1 / 2 - |x|)) := by
    have : Real.pi * (1 / 2 - |x|) = Real.pi / 2 - Real.pi * |x| := by ring
    rw [this, Real.sin_pi_div_two_sub]
  rw [h2]
  have hnn : 0 ≤ Real.pi * (1 / 2 - |x|) := mul_nonneg Real.pi_pos.le (by linarith)
  exact Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hnn)

private lemma abs_deriv_trial1D_le_on_collar {ε M x : ℝ} (hε : 0 < ε) (hM0 : 0 ≤ M)
    (hM : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M)
    (hx_in : |x| ≤ 1 / 2) (hx_col : 1 / 2 - 2 * ε ≤ |x|) :
    |deriv (trial1D ε) x| ≤ 4 * Real.pi * M + Real.pi := by
  have hd_cut : HasDerivAt (cutoff ε) (deriv (cutoff ε) x) x :=
    ((cutoff_contDiff ε).differentiable (by simp) x).hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hd_cos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
      (-Real.sin (Real.pi * x) * Real.pi) x :=
    (Real.hasDerivAt_cos (Real.pi * x)).comp x hlin
  have hd_prod : HasDerivAt (trial1D ε)
      (deriv (cutoff ε) x * Real.cos (Real.pi * x) +
        cutoff ε x * (-Real.sin (Real.pi * x) * Real.pi)) x :=
    hd_cut.mul hd_cos
  rw [hd_prod.deriv]
  have hcos : |Real.cos (Real.pi * x)| ≤ 2 * Real.pi * ε := by
    have hle := abs_cos_pi_mul_le hx_in
    have hpi := Real.pi_pos
    nlinarith
  have hdcut := abs_deriv_cutoff_le hε hM0 hM x
  have hterm1 : |deriv (cutoff ε) x * Real.cos (Real.pi * x)| ≤ 4 * Real.pi * M := by
    rw [abs_mul]
    have hmul : |deriv (cutoff ε) x| * |Real.cos (Real.pi * x)| ≤
        (2 * M / ε) * (2 * Real.pi * ε) := by
      gcongr
    have hsimp : (2 * M / ε) * (2 * Real.pi * ε) = 4 * Real.pi * M := by
      field_simp [hε.ne']
      ring
    linarith
  have hterm2 : |cutoff ε x * (-Real.sin (Real.pi * x) * Real.pi)| ≤ Real.pi := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (cutoff_bounds ε x).1, abs_of_pos Real.pi_pos]
    have hcb : cutoff ε x ≤ 1 := (cutoff_bounds ε x).2
    have hsb : |Real.sin (Real.pi * x)| ≤ 1 := Real.abs_sin_le_one _
    have h1 : cutoff ε x * (|Real.sin (Real.pi * x)| * Real.pi) ≤ 1 * (1 * Real.pi) := by
      gcongr
    linarith
  exact (abs_add_le _ _).trans (by linarith)

private lemma deriv_trial1D_eq_on_inner {ε x : ℝ} (hε : 0 < ε)
    (hx : x ∈ Set.Ioo (-(1 : ℝ) / 2 + 2 * ε) (1 / 2 - 2 * ε)) :
    deriv (trial1D ε) x = -Real.pi * Real.sin (Real.pi * x) := by
  have hev : trial1D ε =ᶠ[𝓝 x] (fun t => Real.cos (Real.pi * t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    simp [trial1D, cutoff_eq_one_of_mem_Icc hε (Set.Ioo_subset_Icc_self ht)]
  have hlin : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hd_cos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
      (-Real.sin (Real.pi * x) * Real.pi) x :=
    (Real.hasDerivAt_cos (Real.pi * x)).comp x hlin
  rw [hev.deriv_eq, hd_cos.deriv]
  ring

private lemma integral_trial1D_sq_ge {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8) :
    1 / 2 - 4 * ε ≤ ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), trial1D ε x ^ 2 := by
  let a : ℝ := -(1 : ℝ) / 2
  let b : ℝ := -(1 : ℝ) / 2 + 2 * ε
  let c : ℝ := (1 : ℝ) / 2 - 2 * ε
  let d : ℝ := (1 : ℝ) / 2
  have ha_def : a = -(1 : ℝ) / 2 := rfl
  have hb_def : b = -(1 : ℝ) / 2 + 2 * ε := rfl
  have hc_def : c = (1 : ℝ) / 2 - 2 * ε := rfl
  have hd_def : d = (1 : ℝ) / 2 := rfl
  have hab : a ≤ b := by linarith
  have hbc : b ≤ c := by linarith
  have hcd : c ≤ d := by linarith
  have had : a ≤ d := by linarith
  have hgoal_eq : ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), trial1D ε x ^ 2 =
      ∫ x in a..d, trial1D ε x ^ 2 := by
    rw [intervalIntegral.integral_of_le had, integral_Ioc_eq_integral_Ioo]
  rw [hgoal_eq]
  have hcont_t : Continuous (fun x => trial1D ε x ^ 2) := (trial1D_contDiff ε).continuous.pow 2
  have hcont_c : Continuous (fun x => Real.cos (Real.pi * x) ^ 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2
  have hsplit_t : ∫ x in a..d, trial1D ε x ^ 2 =
      (∫ x in a..b, trial1D ε x ^ 2) + (∫ x in b..c, trial1D ε x ^ 2) +
        (∫ x in c..d, trial1D ε x ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hcont_t.intervalIntegrable a b) (hcont_t.intervalIntegrable b c),
      intervalIntegral.integral_add_adjacent_intervals
        (hcont_t.intervalIntegrable a c) (hcont_t.intervalIntegrable c d)]
  have hsplit_c : ∫ x in a..d, Real.cos (Real.pi * x) ^ 2 =
      (∫ x in a..b, Real.cos (Real.pi * x) ^ 2) + (∫ x in b..c, Real.cos (Real.pi * x) ^ 2) +
        (∫ x in c..d, Real.cos (Real.pi * x) ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hcont_c.intervalIntegrable a b) (hcont_c.intervalIntegrable b c),
      intervalIntegral.integral_add_adjacent_intervals
        (hcont_c.intervalIntegrable a c) (hcont_c.intervalIntegrable c d)]
  have hmid : ∫ x in b..c, trial1D ε x ^ 2 = ∫ x in b..c, Real.cos (Real.pi * x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hbc] at hx
    simp [trial1D, cutoff_eq_one_of_mem_Icc hε hx]
  have hleft_nn : 0 ≤ ∫ x in a..b, trial1D ε x ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have hright_nn : 0 ≤ ∫ x in c..d, trial1D ε x ^ 2 :=
    intervalIntegral.integral_nonneg hcd fun x _ => sq_nonneg _
  have hleft_c : ∫ x in a..b, Real.cos (Real.pi * x) ^ 2 ≤ 2 * ε := by
    have hle : ∫ x in a..b, Real.cos (Real.pi * x) ^ 2 ≤ ∫ _ in a..b, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hab (hcont_c.intervalIntegrable a b)
        (continuous_const.intervalIntegrable a b) fun x _ => Real.cos_sq_le_one (Real.pi * x)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    linarith
  have hright_c : ∫ x in c..d, Real.cos (Real.pi * x) ^ 2 ≤ 2 * ε := by
    have hle : ∫ x in c..d, Real.cos (Real.pi * x) ^ 2 ≤ ∫ _ in c..d, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hcd (hcont_c.intervalIntegrable c d)
        (continuous_const.intervalIntegrable c d) fun x _ => Real.cos_sq_le_one (Real.pi * x)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    linarith
  have htot_c : ∫ x in a..d, Real.cos (Real.pi * x) ^ 2 = 1 / 2 := by
    rw [intervalIntegral.integral_of_le had, integral_Ioc_eq_integral_Ioo]
    exact integral_cos_sq_Ioo
  rw [hsplit_c] at htot_c
  have hmid_ge : 1 / 2 - 4 * ε ≤ ∫ x in b..c, Real.cos (Real.pi * x) ^ 2 := by
    have hsum_le :
        (∫ x in a..b, Real.cos (Real.pi * x) ^ 2) +
          (∫ x in b..c, Real.cos (Real.pi * x) ^ 2) +
          (∫ x in c..d, Real.cos (Real.pi * x) ^ 2) ≤
        2 * ε + (∫ x in b..c, Real.cos (Real.pi * x) ^ 2) + 2 * ε :=
      add_le_add (add_le_add hleft_c le_rfl) hright_c
    rw [htot_c] at hsum_le
    linarith
  rw [hsplit_t, hmid]
  have h1 : ∫ x in b..c, Real.cos (Real.pi * x) ^ 2 ≤
      (∫ x in a..b, trial1D ε x ^ 2) + (∫ x in b..c, Real.cos (Real.pi * x) ^ 2) :=
    le_add_of_nonneg_left hleft_nn
  have h2 : (∫ x in a..b, trial1D ε x ^ 2) + (∫ x in b..c, Real.cos (Real.pi * x) ^ 2) ≤
      (∫ x in a..b, trial1D ε x ^ 2) + (∫ x in b..c, Real.cos (Real.pi * x) ^ 2) +
        (∫ x in c..d, trial1D ε x ^ 2) :=
    le_add_of_nonneg_right hright_nn
  exact hmid_ge.trans (h1.trans h2)

private lemma integral_deriv_trial1D_sq_le {ε M : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8)
    (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M) :
    ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), deriv (trial1D ε) x ^ 2 ≤
      Real.pi ^ 2 / 2 + 4 * (4 * Real.pi * M + Real.pi) ^ 2 * ε := by
  let a : ℝ := -(1 : ℝ) / 2
  let b : ℝ := -(1 : ℝ) / 2 + 2 * ε
  let c : ℝ := (1 : ℝ) / 2 - 2 * ε
  let d : ℝ := (1 : ℝ) / 2
  let C : ℝ := 4 * Real.pi * M + Real.pi
  have ha_def : a = -(1 : ℝ) / 2 := rfl
  have hb_def : b = -(1 : ℝ) / 2 + 2 * ε := rfl
  have hc_def : c = (1 : ℝ) / 2 - 2 * ε := rfl
  have hd_def : d = (1 : ℝ) / 2 := rfl
  have hC0 : 0 ≤ C := by positivity
  have hab : a ≤ b := by linarith
  have hbc : b ≤ c := by linarith
  have hcd : c ≤ d := by linarith
  have had : a ≤ d := by linarith
  have hgoal_eq : ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), deriv (trial1D ε) x ^ 2 =
      ∫ x in a..d, deriv (trial1D ε) x ^ 2 := by
    rw [intervalIntegral.integral_of_le had, integral_Ioc_eq_integral_Ioo]
  rw [hgoal_eq]
  have hcont_d : Continuous (fun x => deriv (trial1D ε) x ^ 2) :=
    ((trial1D_contDiff ε).continuous_deriv (by simp)).pow 2
  have hcont_s : Continuous (fun x => Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2) :=
    continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)
  have hsplit : ∫ x in a..d, deriv (trial1D ε) x ^ 2 =
      (∫ x in a..b, deriv (trial1D ε) x ^ 2) + (∫ x in b..c, deriv (trial1D ε) x ^ 2) +
        (∫ x in c..d, deriv (trial1D ε) x ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hcont_d.intervalIntegrable a b) (hcont_d.intervalIntegrable b c),
      intervalIntegral.integral_add_adjacent_intervals
        (hcont_d.intervalIntegrable a c) (hcont_d.intervalIntegrable c d)]
  have hleft : ∫ x in a..b, deriv (trial1D ε) x ^ 2 ≤ 2 * (C ^ 2 * ε) := by
    have hle : ∫ x in a..b, deriv (trial1D ε) x ^ 2 ≤ ∫ _ in a..b, C ^ 2 :=
      intervalIntegral.integral_mono_on hab (hcont_d.intervalIntegrable a b)
        (continuous_const.intervalIntegrable a b) fun x hx => by
          have hax : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hcol : 1 / 2 - 2 * ε ≤ |x| := by
            have : 1 / 2 - 2 * ε ≤ -x := by linarith [hx.2]
            exact this.trans (neg_le_abs x)
          have hbd := abs_deriv_trial1D_le_on_collar hε hM0 hM hax hcol
          calc
            deriv (trial1D ε) x ^ 2 = |deriv (trial1D ε) x| ^ 2 := (sq_abs _).symm
            _ ≤ C ^ 2 := by gcongr
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hba : (b - a) * C ^ 2 = 2 * (C ^ 2 * ε) := by rw [hb_def, ha_def]; ring
    linarith
  have hright : ∫ x in c..d, deriv (trial1D ε) x ^ 2 ≤ 2 * (C ^ 2 * ε) := by
    have hle : ∫ x in c..d, deriv (trial1D ε) x ^ 2 ≤ ∫ _ in c..d, C ^ 2 :=
      intervalIntegral.integral_mono_on hcd (hcont_d.intervalIntegrable c d)
        (continuous_const.intervalIntegrable c d) fun x hx => by
          have hax : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hcol : 1 / 2 - 2 * ε ≤ |x| := (by linarith [hx.1] : 1 / 2 - 2 * ε ≤ x).trans (le_abs_self x)
          have hbd := abs_deriv_trial1D_le_on_collar hε hM0 hM hax hcol
          calc
            deriv (trial1D ε) x ^ 2 = |deriv (trial1D ε) x| ^ 2 := (sq_abs _).symm
            _ ≤ C ^ 2 := by gcongr
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hdc : (d - c) * C ^ 2 = 2 * (C ^ 2 * ε) := by rw [hd_def, hc_def]; ring
    linarith
  have hmid : ∫ x in b..c, deriv (trial1D ε) x ^ 2 ≤ Real.pi ^ 2 / 2 := by
    have heq : ∫ x in b..c, deriv (trial1D ε) x ^ 2 =
        ∫ x in b..c, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 := by
      refine intervalIntegral.integral_congr_Ioo_of_le hbc fun x hx => ?_
      rw [deriv_trial1D_eq_on_inner hε hx]
      ring
    rw [heq]
    have hsplit_s : ∫ x in a..d, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 =
        (∫ x in a..b, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2) +
          (∫ x in b..c, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2) +
          (∫ x in c..d, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hcont_s.intervalIntegrable a b) (hcont_s.intervalIntegrable b c),
        intervalIntegral.integral_add_adjacent_intervals
          (hcont_s.intervalIntegrable a c) (hcont_s.intervalIntegrable c d)]
    have hnn1 : 0 ≤ ∫ x in a..b, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ => by positivity
    have hnn2 : 0 ≤ ∫ x in c..d, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 :=
      intervalIntegral.integral_nonneg hcd fun x _ => by positivity
    have htot : ∫ x in a..d, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 = Real.pi ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le had,
        integral_Ioc_eq_integral_Ioo, integral_sin_sq_Ioo]
      ring
    rw [hsplit_s] at htot
    have hle1 : ∫ x in b..c, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 ≤
        (∫ x in a..b, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2) +
          (∫ x in b..c, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2) :=
      le_add_of_nonneg_left hnn1
    have hle2 : (∫ x in a..b, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2) +
          (∫ x in b..c, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2) ≤
        ((∫ x in a..b, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2) +
          (∫ x in b..c, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2)) +
          (∫ x in c..d, Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2) :=
      le_add_of_nonneg_right hnn2
    exact (hle1.trans hle2).trans_eq htot
  rw [hsplit]
  calc
    (∫ x in a..b, deriv (trial1D ε) x ^ 2) + (∫ x in b..c, deriv (trial1D ε) x ^ 2) +
        (∫ x in c..d, deriv (trial1D ε) x ^ 2)
      ≤ 2 * (C ^ 2 * ε) + Real.pi ^ 2 / 2 + 2 * (C ^ 2 * ε) :=
        add_le_add (add_le_add hleft hmid) hright
    _ = Real.pi ^ 2 / 2 + 4 * (4 * Real.pi * M + Real.pi) ^ 2 * ε := by
        dsimp only [C]
        ring

private lemma mass_trial2D_eq (ε : ℝ) :
    mass (trial2D ε) = (∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), trial1D ε x ^ 2) ^ 2 := by
  unfold mass unitSquare
  have hpt : ∀ p : Plane, ‖trial2D ε p‖ ^ 2 = trial1D ε p.1 ^ 2 * trial1D ε p.2 ^ 2 := by
    intro p
    simp only [trial2D, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hpt]
  rw [Measure.volume_eq_prod, sq]
  exact setIntegral_prod_mul (fun x => trial1D ε x ^ 2) (fun y => trial1D ε y ^ 2) _ _

private lemma norm_ofReal_add_I_mul_sq (r s : ℝ) :
    ‖(r : ℂ) + Complex.I * (s : ℂ)‖ ^ 2 = r ^ 2 + s ^ 2 := by
  rw [complex_sq_norm_eq]
  simp

private lemma norm_ofReal_sub_I_mul_sq (r s : ℝ) :
    ‖(r : ℂ) - Complex.I * (s : ℂ)‖ ^ 2 = r ^ 2 + s ^ 2 := by
  rw [complex_sq_norm_eq]
  simp

private lemma quadraticForm_trial2D_le (B ε : ℝ) :
    quadraticForm 1 B (trial2D ε) ≤
      2 * (∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), deriv (trial1D ε) x ^ 2) *
          (∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), trial1D ε x ^ 2) +
        (B ^ 2 / 8) * mass (trial2D ε) := by
  have hsm := trial2D_contDiff ε
  have hsm1 := trial1D_contDiff ε
  have hfx : ∀ p : Plane,
      fderiv ℝ (trial2D ε) p (1, 0) = ((deriv (trial1D ε) p.1 * trial1D ε p.2 : ℝ) : ℂ) := by
    rintro ⟨x, y⟩
    have hfd : HasFDerivAt (trial2D ε) (fderiv ℝ (trial2D ε) (x, y)) (x, y) :=
      (hsm.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => trial2D ε (t, y)) (fderiv ℝ (trial2D ε) (x, y) (1, 0)) x := by
      have hc := hfd.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
      exact hc
    have h2 : HasDerivAt (fun t : ℝ => trial1D ε t * trial1D ε y)
        (deriv (trial1D ε) x * trial1D ε y) x :=
      ((hsm1.differentiable (by simp) x).hasDerivAt).mul_const (trial1D ε y)
    have h3 : HasDerivAt (fun t : ℝ => trial2D ε (t, y))
        ((deriv (trial1D ε) x * trial1D ε y : ℝ) : ℂ) x := by
      have hc := (Complex.ofRealCLM.hasFDerivAt (x := trial1D ε x * trial1D ε y)).comp_hasDerivAt x h2
      exact hc
    exact h1.unique h3
  have hfy : ∀ p : Plane,
      fderiv ℝ (trial2D ε) p (0, 1) = ((trial1D ε p.1 * deriv (trial1D ε) p.2 : ℝ) : ℂ) := by
    rintro ⟨x, y⟩
    have hfd : HasFDerivAt (trial2D ε) (fderiv ℝ (trial2D ε) (x, y)) (x, y) :=
      (hsm.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => trial2D ε (x, t)) (fderiv ℝ (trial2D ε) (x, y) (0, 1)) y := by
      have hc := hfd.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
      exact hc
    have h2 : HasDerivAt (fun t : ℝ => trial1D ε x * trial1D ε t)
        (trial1D ε x * deriv (trial1D ε) y) y :=
      ((hsm1.differentiable (by simp) y).hasDerivAt).const_mul (trial1D ε x)
    have h3 : HasDerivAt (fun t : ℝ => trial2D ε (x, t))
        ((trial1D ε x * deriv (trial1D ε) y : ℝ) : ℂ) y := by
      have hc := (Complex.ofRealCLM.hasFDerivAt (x := trial1D ε x * trial1D ε y)).comp_hasDerivAt y h2
      exact hc
    exact h1.unique h3
  have hmagX : ∀ p : Plane,
      ‖magneticX B (trial2D ε) p‖ ^ 2 =
        deriv (trial1D ε) p.1 ^ 2 * trial1D ε p.2 ^ 2 +
          (B * p.2 / 2) ^ 2 * (trial1D ε p.1 ^ 2 * trial1D ε p.2 ^ 2) := by
    intro p
    unfold magneticX
    rw [hfx p]
    have hrew : ((deriv (trial1D ε) p.1 * trial1D ε p.2 : ℝ) : ℂ) +
        Complex.I * ((B * p.2 / 2 : ℝ) : ℂ) * trial2D ε p =
        ((deriv (trial1D ε) p.1 * trial1D ε p.2 : ℝ) : ℂ) +
          Complex.I * (((B * p.2 / 2) * (trial1D ε p.1 * trial1D ε p.2) : ℝ) : ℂ) := by
      simp only [trial2D]
      push_cast
      ring
    rw [hrew, norm_ofReal_add_I_mul_sq]
    ring
  have hmagY : ∀ p : Plane,
      ‖magneticY B (trial2D ε) p‖ ^ 2 =
        trial1D ε p.1 ^ 2 * deriv (trial1D ε) p.2 ^ 2 +
          (B * p.1 / 2) ^ 2 * (trial1D ε p.1 ^ 2 * trial1D ε p.2 ^ 2) := by
    intro p
    unfold magneticY
    rw [hfy p]
    have hrew : ((trial1D ε p.1 * deriv (trial1D ε) p.2 : ℝ) : ℂ) -
        Complex.I * ((B * p.1 / 2 : ℝ) : ℂ) * trial2D ε p =
        ((trial1D ε p.1 * deriv (trial1D ε) p.2 : ℝ) : ℂ) -
          Complex.I * (((B * p.1 / 2) * (trial1D ε p.1 * trial1D ε p.2) : ℝ) : ℂ) := by
      simp only [trial2D]
      push_cast
      ring
    rw [hrew, norm_ofReal_sub_I_mul_sq]
    ring
  let rhs : Plane → ℝ := fun p =>
    deriv (trial1D ε) p.1 ^ 2 * trial1D ε p.2 ^ 2 +
      trial1D ε p.1 ^ 2 * deriv (trial1D ε) p.2 ^ 2 +
      (B ^ 2 / 8) * (trial1D ε p.1 ^ 2 * trial1D ε p.2 ^ 2)
  have hpt_le : ∀ p ∈ unitSquare,
      (1 : ℝ)⁻¹ ^ 2 * ‖magneticX B (trial2D ε) p‖ ^ 2 +
        (1 : ℝ) ^ 2 * ‖magneticY B (trial2D ε) p‖ ^ 2 ≤ rhs p := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [hmagX (x, y), hmagY (x, y)]
    simp only [rhs, inv_one, one_pow, one_mul]
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
    have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2]
    have hB : (B * y / 2) ^ 2 + (B * x / 2) ^ 2 ≤ B ^ 2 / 8 := by nlinarith [sq_nonneg B]
    have hf2 : 0 ≤ trial1D ε x ^ 2 * trial1D ε y ^ 2 := by positivity
    nlinarith
  have hcont_lhs : Continuous (fun p : Plane =>
      (1 : ℝ)⁻¹ ^ 2 * ‖magneticX B (trial2D ε) p‖ ^ 2 +
        (1 : ℝ) ^ 2 * ‖magneticY B (trial2D ε) p‖ ^ 2) :=
    (continuous_const.mul ((continuous_magneticX hsm).norm.pow 2)).add
      (continuous_const.mul ((continuous_magneticY hsm).norm.pow 2))
  have hcont_t1 : Continuous (fun p : Plane => deriv (trial1D ε) p.1 ^ 2 * trial1D ε p.2 ^ 2) :=
    (((hsm1.continuous_deriv (by simp)).comp continuous_fst).pow 2).mul
      ((hsm1.continuous.comp continuous_snd).pow 2)
  have hcont_t2 : Continuous (fun p : Plane => trial1D ε p.1 ^ 2 * deriv (trial1D ε) p.2 ^ 2) :=
    ((hsm1.continuous.comp continuous_fst).pow 2).mul
      (((hsm1.continuous_deriv (by simp)).comp continuous_snd).pow 2)
  have hcont_t3 : Continuous (fun p : Plane =>
      (B ^ 2 / 8) * (trial1D ε p.1 ^ 2 * trial1D ε p.2 ^ 2)) :=
    continuous_const.mul
      (((hsm1.continuous.comp continuous_fst).pow 2).mul
        ((hsm1.continuous.comp continuous_snd).pow 2))
  have hle_int : quadraticForm 1 B (trial2D ε) ≤
      ∫ p : Plane, rhs p ∂(volume.restrict unitSquare) := by
    unfold quadraticForm
    exact setIntegral_mono_on (integrableOn_unitSquare_of_continuous hcont_lhs)
      (integrableOn_unitSquare_of_continuous ((hcont_t1.add hcont_t2).add hcont_t3))
      (measurableSet_Ioo.prod measurableSet_Ioo) hpt_le
  have hrhs_eq : ∫ p : Plane, rhs p ∂(volume.restrict unitSquare) =
      2 * (∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), deriv (trial1D ε) x ^ 2) *
          (∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), trial1D ε x ^ 2) +
        (B ^ 2 / 8) * mass (trial2D ε) := by
    have h1 := integrableOn_unitSquare_of_continuous hcont_t1
    have h2 := integrableOn_unitSquare_of_continuous hcont_t2
    have h12 : IntegrableOn
        (fun p : Plane => deriv (trial1D ε) p.1 ^ 2 * trial1D ε p.2 ^ 2 +
          trial1D ε p.1 ^ 2 * deriv (trial1D ε) p.2 ^ 2) unitSquare volume := h1.add h2
    have h3 := integrableOn_unitSquare_of_continuous hcont_t3
    have hsplit : ∫ p : Plane, rhs p ∂(volume.restrict unitSquare) =
        (∫ p : Plane, deriv (trial1D ε) p.1 ^ 2 * trial1D ε p.2 ^ 2
            ∂(volume.restrict unitSquare)) +
        (∫ p : Plane, trial1D ε p.1 ^ 2 * deriv (trial1D ε) p.2 ^ 2
            ∂(volume.restrict unitSquare)) +
        (B ^ 2 / 8) * (∫ p : Plane, trial1D ε p.1 ^ 2 * trial1D ε p.2 ^ 2
            ∂(volume.restrict unitSquare)) := by
      simp only [rhs]
      rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul]
    rw [hsplit]
    have hI1 : ∫ p : Plane, deriv (trial1D ε) p.1 ^ 2 * trial1D ε p.2 ^ 2
        ∂(volume.restrict unitSquare) =
        (∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), deriv (trial1D ε) x ^ 2) *
          (∫ y in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), trial1D ε y ^ 2) := by
      unfold unitSquare
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod_mul (fun x => deriv (trial1D ε) x ^ 2) (fun y => trial1D ε y ^ 2) _ _
    have hI2 : ∫ p : Plane, trial1D ε p.1 ^ 2 * deriv (trial1D ε) p.2 ^ 2
        ∂(volume.restrict unitSquare) =
        (∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), trial1D ε x ^ 2) *
          (∫ y in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), deriv (trial1D ε) y ^ 2) := by
      unfold unitSquare
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod_mul (fun x => trial1D ε x ^ 2) (fun y => deriv (trial1D ε) y ^ 2) _ _
    have hI3 : ∫ p : Plane, trial1D ε p.1 ^ 2 * trial1D ε p.2 ^ 2
        ∂(volume.restrict unitSquare) = mass (trial2D ε) := by
      rw [mass_trial2D_eq ε, sq]
      unfold unitSquare
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod_mul (fun x => trial1D ε x ^ 2) (fun y => trial1D ε y ^ 2) _ _
    rw [hI1, hI2, hI3]
    ring
  linarith

private lemma rayleigh_set_nonempty (a B : ℝ) :
    ({r | ∃ u : Plane → ℂ,
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ unitSquare ∧
        0 < mass u ∧ r = quadraticForm a B u / mass u}).Nonempty := by
  have h16_pos : (0 : ℝ) < 1 / 16 := by norm_num
  have h16_lt : (1 : ℝ) / 16 < 1 / 8 := by norm_num
  obtain ⟨hsupp, htsupp⟩ := trial2D_tsupport_subset_and_compact h16_pos h16_lt
  have hge := integral_trial1D_sq_ge h16_pos h16_lt
  have hmass_pos : 0 < mass (trial2D (1 / 16)) := by
    rw [mass_trial2D_eq]
    have hpos : 0 < ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), trial1D (1 / 16) x ^ 2 := by linarith
    exact sq_pos_of_pos hpos
  exact ⟨quadraticForm a B (trial2D (1 / 16)) / mass (trial2D (1 / 16)),
    trial2D (1 / 16), trial2D_contDiff (1 / 16), hsupp, htsupp, hmass_pos, rfl⟩

private lemma rayleigh_set_bddBelow (a B : ℝ) :
    BddBelow {r | ∃ u : Plane → ℂ,
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ unitSquare ∧
        0 < mass u ∧ r = quadraticForm a B u / mass u} := by
  refine ⟨0, ?_⟩
  rintro r ⟨u, -, -, -, hmass, rfl⟩
  have hq : 0 ≤ quadraticForm a B u := by
    unfold quadraticForm
    exact integral_nonneg fun p => by positivity
  exact div_nonneg hq hmass.le

private lemma lowestEigenvalue_ge_poincare (a B : ℝ) :
    Real.pi ^ 2 * (a⁻¹ ^ 2 + a ^ 2) ≤ lowestEigenvalue a B := by
  unfold lowestEigenvalue
  refine le_csInf (rayleigh_set_nonempty a B) ?_
  rintro r ⟨u, hsmooth, hsupp, htsupp, hmass, rfl⟩
  rw [le_div_iff₀ hmass]
  exact quadraticForm_ge_poincare a B hsmooth hsupp htsupp

private lemma lowestEigenvalue_one_le (B : ℝ) :
    lowestEigenvalue 1 B ≤ 2 * Real.pi ^ 2 + B ^ 2 / 8 := by
  obtain ⟨M, hM0, hM⟩ := exists_smoothTransition_deriv_bound
  set C : ℝ := 4 * Real.pi * M + Real.pi
  refine le_of_forall_pos_le_add fun η hη => ?_
  set D : ℝ := 8 * C ^ 2 + 8 * Real.pi ^ 2 + 4 * η + 1
  have hD : 0 < D := by positivity
  set ε : ℝ := min (1 / 16) (η / (2 * D))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hη (by positivity))
  have hε_le16 : ε ≤ 1 / 16 := min_le_left _ _
  have hε8 : ε < 1 / 8 := by linarith
  have hεD : ε ≤ η / (2 * D) := min_le_right _ _
  obtain ⟨hsupp, htsupp⟩ := trial2D_tsupport_subset_and_compact hε_pos hε8
  set J : ℝ := ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), trial1D ε x ^ 2
  set K : ℝ := ∫ x in Set.Ioo (-(1 : ℝ) / 2) (1 / 2), deriv (trial1D ε) x ^ 2
  have hJ_ge : 1 / 2 - 4 * ε ≤ J := integral_trial1D_sq_ge hε_pos hε8
  have hden_pos : 0 < 1 / 2 - 4 * ε := by linarith
  have hJ_pos : 0 < J := lt_of_lt_of_le hden_pos hJ_ge
  have hK_le : K ≤ Real.pi ^ 2 / 2 + 4 * C ^ 2 * ε :=
    integral_deriv_trial1D_sq_le hε_pos hε8 hM0 hM
  have hmass_eq : mass (trial2D ε) = J ^ 2 := mass_trial2D_eq ε
  have hmass_pos : 0 < mass (trial2D ε) := by
    rw [hmass_eq]
    exact sq_pos_of_pos hJ_pos
  have hmem : quadraticForm 1 B (trial2D ε) / mass (trial2D ε) ∈
      {r | ∃ u : Plane → ℂ,
        ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ unitSquare ∧
          0 < mass u ∧ r = quadraticForm 1 B u / mass u} :=
    ⟨trial2D ε, trial2D_contDiff ε, hsupp, htsupp, hmass_pos, rfl⟩
  have hcs : lowestEigenvalue 1 B ≤ quadraticForm 1 B (trial2D ε) / mass (trial2D ε) :=
    csInf_le (rayleigh_set_bddBelow 1 B) hmem
  have hq_le : quadraticForm 1 B (trial2D ε) ≤ 2 * K * J + (B ^ 2 / 8) * mass (trial2D ε) :=
    quadraticForm_trial2D_le B ε
  have hdiv_le : quadraticForm 1 B (trial2D ε) / mass (trial2D ε) ≤
      2 * K / J + B ^ 2 / 8 := by
    rw [div_le_iff₀ hmass_pos]
    have hrhs : (2 * K / J + B ^ 2 / 8) * mass (trial2D ε) =
        2 * K * J + (B ^ 2 / 8) * mass (trial2D ε) := by
      rw [hmass_eq]
      field_simp [hJ_pos.ne']
    linarith
  have hε_mul : ε * D ≤ η / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * D)).mp hεD
    linarith
  have h2K_le : 2 * K ≤ (2 * Real.pi ^ 2 + η) * J := by
    have h1 : 2 * K ≤ Real.pi ^ 2 + 8 * C ^ 2 * ε := by linarith
    have h2 : Real.pi ^ 2 + 8 * C ^ 2 * ε ≤ (2 * Real.pi ^ 2 + η) * (1 / 2 - 4 * ε) := by
      have : ε * (8 * C ^ 2 + 8 * Real.pi ^ 2 + 4 * η) ≤ η / 2 := by
        have hlt : 8 * C ^ 2 + 8 * Real.pi ^ 2 + 4 * η ≤ D := by simp only [D]; linarith
        nlinarith
      nlinarith
    have h3 : (2 * Real.pi ^ 2 + η) * (1 / 2 - 4 * ε) ≤ (2 * Real.pi ^ 2 + η) * J :=
      mul_le_mul_of_nonneg_left hJ_ge (by positivity)
    linarith
  have hratio : 2 * K / J ≤ 2 * Real.pi ^ 2 + η := (div_le_iff₀ hJ_pos).mpr h2K_le
  linarith

end OMA.Proof_arxiv_2508_16152_R1_H1

theorem OMA.solution : OMA.R_arxiv_2508_16152_R1.H1 := by
  intro a B ha _hB hcurve
  have h1 := OMA.Proof_arxiv_2508_16152_R1_H1.lowestEigenvalue_one_le B
  have h2 := OMA.Proof_arxiv_2508_16152_R1_H1.lowestEigenvalue_ge_poincare a B
  have ha_ne : a ≠ 0 := by linarith
  have hsq : a⁻¹ ^ 2 + a ^ 2 = 2 + (a - a⁻¹) ^ 2 := by
    have hmul : a * a⁻¹ = 1 := mul_inv_cancel₀ ha_ne
    nlinarith
  have hmid : 2 * Real.pi ^ 2 + B ^ 2 / 8 ≤ Real.pi ^ 2 * (a⁻¹ ^ 2 + a ^ 2) := by
    rw [hsq]
    linarith
  exact h1.trans (hmid.trans h2)

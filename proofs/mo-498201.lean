import OMAStatements.S_mo_498201
import Mathlib

open Filter Complex Real MeasureTheory Set Metric
open scoped BigOperators Topology

namespace OMA.Proof498201

open OMA.S_mo_498201

/-! ### Stage 1: Basic properties of `Xi` -/

lemma Xi_differentiable : Differentiable ℂ Xi := by
  intro z
  unfold Xi
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (1 : ℂ) / 2 + Complex.I * w) z := by fun_prop
  have h2 : DifferentiableAt ℂ
      (fun w : ℂ => completedRiemannZeta₀ ((1 : ℂ) / 2 + Complex.I * w)) z :=
    (differentiable_completedZeta₀ _).comp z h1
  exact ((differentiableAt_const _).add
    ((h1.mul (h1.sub (differentiableAt_const _))).mul h2)).div_const _

lemma Xi_analyticOnNhd : AnalyticOnNhd ℂ Xi Set.univ :=
  analyticOnNhd_univ_iff_differentiable.mpr Xi_differentiable

lemma Xi_analyticAt (z : ℂ) : AnalyticAt ℂ Xi z :=
  Xi_analyticOnNhd z (Set.mem_univ z)

lemma Xi_even (z : ℂ) : Xi (-z) = Xi z := by
  unfold Xi
  dsimp only
  have h : (1 : ℂ) / 2 + Complex.I * (-z) = 1 - ((1 : ℂ) / 2 + Complex.I * z) := by ring
  rw [h, completedRiemannZeta₀_one_sub]
  ring

lemma deriv_Xi_odd (z : ℂ) : deriv Xi (-z) = -deriv Xi z := by
  have h := deriv_comp_neg Xi z
  have he : (fun w => Xi (-w)) = Xi := funext Xi_even
  rw [he] at h
  linear_combination h

lemma deriv_Xi_zero : deriv Xi 0 = 0 := by
  have h := deriv_Xi_odd 0
  rw [neg_zero] at h
  linear_combination h / 2

lemma Xi_half_I : Xi (Complex.I / 2) = 1 / 2 := by
  unfold Xi
  have hs : (1 : ℂ) / 2 + Complex.I * (Complex.I / 2) = 0 := by
    ring_nf; simp [Complex.I_sq]
  rw [hs]
  ring

lemma Xi_neg_half_I : Xi (-(Complex.I / 2)) = 1 / 2 := by
  rw [Xi_even, Xi_half_I]

lemma Xi_eq_completedRiemannZeta {z : ℂ} (hz1 : z ≠ Complex.I / 2) (hz2 : z ≠ -(Complex.I / 2)) :
    Xi z = ((1 : ℂ) / 2 + Complex.I * z) * ((1 : ℂ) / 2 + Complex.I * z - 1) *
      completedRiemannZeta ((1 : ℂ) / 2 + Complex.I * z) / 2 := by
  set s : ℂ := (1 : ℂ) / 2 + Complex.I * z
  have hs0 : s ≠ 0 := by
    intro h
    apply hz1
    have : Complex.I * z = -((1 : ℂ) / 2) := by linear_combination h
    calc z = -Complex.I * (Complex.I * z) := by ring_nf; simp [Complex.I_sq]
      _ = -Complex.I * (-((1 : ℂ) / 2)) := by rw [this]
      _ = Complex.I / 2 := by ring
  have hs1 : 1 - s ≠ 0 := by
    intro h
    apply hz2
    have : Complex.I * z = (1 : ℂ) / 2 := by linear_combination -h
    calc z = -Complex.I * (Complex.I * z) := by ring_nf; simp [Complex.I_sq]
      _ = -Complex.I * ((1 : ℂ) / 2) := by rw [this]
      _ = -(Complex.I / 2) := by ring
  unfold Xi
  dsimp only
  change (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2 =
    s * (s - 1) * completedRiemannZeta s / 2
  rw [completedRiemannZeta_eq]
  field_simp [hs0, hs1]
  ring

lemma completedRiemannZeta_real_pos_of_one_lt {x : ℝ} (hx : 1 < x) :
    0 < (completedRiemannZeta (x : ℂ)).re ∧ (completedRiemannZeta (x : ℂ)).im = 0 := by
  have h1 : (1 : ℝ) < (x : ℂ).re := by simpa using hx
  rw [completedZeta_eq_tsum_of_one_lt_re h1]
  have hpi : ((Real.pi : ℂ) ^ (-(x : ℂ) / 2)) = (((Real.pi : ℝ) ^ (-x / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow Real.pi_pos.le]
  have hgam : Complex.Gamma ((x : ℂ) / 2) = ((Real.Gamma (x / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.Gamma_ofReal]
  have hsum : (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (x : ℂ)) =
      (((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1; ext n
    by_cases hn : n = 0
    · subst hn
      have hx0 : x ≠ 0 := by linarith
      have hx0c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
      simp [Complex.zero_cpow hx0c, Real.zero_rpow hx0]
    · rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp
  rw [hpi, hgam, hsum, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  refine ⟨?_, by simp⟩
  simp only [Complex.ofReal_re]
  have hp1 : 0 < Real.pi ^ (-x / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hp2 : 0 < Real.Gamma (x / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hsumm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ x) := by
    simpa [one_div] using Real.summable_nat_rpow_inv.mpr hx
  have hp3 : (1 : ℝ) ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ x := by
    have hle := hsumm.le_tsum 1 (fun n _ => by positivity)
    simpa using hle
  exact mul_pos (mul_pos hp1 hp2) (by linarith)

lemma hasDerivAt_conj_comp {f : ℂ → ℂ} {z a : ℂ} (hf : HasDerivAt f a (starRingEnd ℂ z)) :
    HasDerivAt (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ a) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hconj0 : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using
        (Complex.continuous_conj.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have h := (Complex.continuous_conj.tendsto _).comp (hf.comp hconj0)
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
    Complex.conj_conj]

lemma deriv_eq_conj_of_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hconj : ∀ w : ℂ, f (starRingEnd ℂ w) = starRingEnd ℂ (f w)) (z : ℂ) :
    deriv f (starRingEnd ℂ z) = starRingEnd ℂ (deriv f z) := by
  have hd : HasDerivAt (fun w => starRingEnd ℂ (f (starRingEnd ℂ w)))
      (starRingEnd ℂ (deriv f (starRingEnd ℂ z))) z :=
    hasDerivAt_conj_comp (hf (starRingEnd ℂ z)).hasDerivAt
  have heq : (fun w => starRingEnd ℂ (f (starRingEnd ℂ w))) = f := by
    ext w; rw [hconj w, Complex.conj_conj]
  rw [heq] at hd
  have h1 := hd.deriv
  have h2 := congr_arg (starRingEnd ℂ) h1
  simpa using h2.symm

lemma Xi_conj (z : ℂ) : Xi (starRingEnd ℂ z) = starRingEnd ℂ (Xi z) := by
  let g : ℂ → ℂ := fun w => starRingEnd ℂ (Xi (starRingEnd ℂ w))
  have hg_diff : Differentiable ℂ g := fun w =>
    (hasDerivAt_conj_comp (Xi_differentiable (starRingEnd ℂ w)).hasDerivAt).differentiableAt
  have hg_an : AnalyticOnNhd ℂ g Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr hg_diff
  have heq_ray : ∀ y : ℝ, 1 < y → g (Complex.I * (y : ℂ)) = Xi (Complex.I * (y : ℂ)) := by
    intro y hy
    have hev : Xi (starRingEnd ℂ (Complex.I * (y : ℂ))) = Xi (Complex.I * (y : ℂ)) := by
      have : starRingEnd ℂ (Complex.I * (y : ℂ)) = -(Complex.I * (y : ℂ)) := by
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [this, Xi_even]
    change starRingEnd ℂ (Xi (starRingEnd ℂ (Complex.I * (y : ℂ)))) = Xi (Complex.I * (y : ℂ))
    rw [hev]
    have hval : Xi (Complex.I * (y : ℂ)) = Xi (-(Complex.I * (y : ℂ))) := (Xi_even _).symm
    rw [hval, Xi_eq_completedRiemannZeta (by
      intro h; have := congr_arg Complex.im h; simp at this; linarith)
      (by intro h; have := congr_arg Complex.im h; simp at this; linarith)]
    have hs : (1 : ℂ) / 2 + Complex.I * -(Complex.I * (y : ℂ)) = ((1 / 2 + y : ℝ) : ℂ) := by
      push_cast; ring_nf; simp [Complex.I_sq]
    rw [hs]
    have hcr := (completedRiemannZeta_real_pos_of_one_lt (x := 1 / 2 + y) (by linarith)).2
    have hreal : starRingEnd ℂ (completedRiemannZeta ((1 / 2 + y : ℝ) : ℂ)) =
        completedRiemannZeta ((1 / 2 + y : ℝ) : ℂ) :=
      Complex.conj_eq_iff_im.mpr hcr
    simp only [map_div₀, map_mul, map_sub, map_one, map_ofNat, Complex.conj_ofReal, hreal]
  have hfreq : ∃ᶠ w in 𝓝[≠] (Complex.I * (2 : ℂ)), g w = Xi w := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff] at hU
    obtain ⟨r, hr, hsub⟩ := hU
    set ε := min (r / 2) (1 / 2)
    have hε : 0 < ε := lt_min (by linarith) (by norm_num)
    refine ⟨Complex.I * ((2 + ε : ℝ) : ℂ), ?_, heq_ray (2 + ε) (by linarith)⟩
    apply hsub
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have : Complex.I * ((2 + ε : ℝ) : ℂ) - Complex.I * (2 : ℂ) = Complex.I * (ε : ℂ) := by
        push_cast; ring
      rw [this, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · intro h
      have := congr_arg Complex.im h
      simp at this; linarith
  have heq := hg_an.eqOn_of_preconnected_of_frequently_eq Xi_analyticOnNhd
    isPreconnected_univ (Set.mem_univ _) hfreq
  have h := heq (Set.mem_univ (starRingEnd ℂ z))
  simpa [g] using h.symm

lemma deriv_Xi_conj (z : ℂ) : deriv Xi (starRingEnd ℂ z) = starRingEnd ℂ (deriv Xi z) :=
  deriv_eq_conj_of_conj Xi_differentiable Xi_conj z

lemma deriv2_Xi_conj (z : ℂ) :
    deriv (deriv Xi) (starRingEnd ℂ z) = starRingEnd ℂ (deriv (deriv Xi) z) :=
  deriv_eq_conj_of_conj Xi_differentiable.deriv deriv_Xi_conj z

lemma Xi_real_im (x : ℝ) : (Xi (x : ℂ)).im = 0 := by
  have h := Xi_conj (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

lemma deriv_Xi_real_im (x : ℝ) : (deriv Xi (x : ℂ)).im = 0 := by
  have h := deriv_Xi_conj (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

lemma deriv2_Xi_real_im (x : ℝ) : (deriv (deriv Xi) (x : ℂ)).im = 0 := by
  have h := deriv2_Xi_conj (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

lemma Xi_imag_im (y : ℝ) : (Xi (Complex.I * (y : ℂ))).im = 0 := by
  have h := Xi_conj (Complex.I * (y : ℂ))
  have hc : starRingEnd ℂ (Complex.I * (y : ℂ)) = -(Complex.I * (y : ℂ)) := by
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [hc, Xi_even] at h
  exact Complex.conj_eq_iff_im.mp h.symm

lemma deriv_Xi_imag_re (y : ℝ) : (deriv Xi (Complex.I * (y : ℂ))).re = 0 := by
  have h := deriv_Xi_conj (Complex.I * (y : ℂ))
  have hc : starRingEnd ℂ (Complex.I * (y : ℂ)) = -(Complex.I * (y : ℂ)) := by
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [hc, deriv_Xi_odd] at h
  have hre := congr_arg Complex.re h
  simp at hre
  linarith

/-! ### Stage 1.5: Mellin bound on `completedRiemannZeta₀`, `Xi 0 > 0`, and RH zeros -/

lemma evenKernel_zero_sub_one_bounds {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ HurwitzZeta.evenKernel 0 t - 1 ∧
      HurwitzZeta.evenKernel 0 t - 1 ≤ 4 * Real.exp (-Real.pi * t) := by
  have ht0 : 0 < t := by linarith
  have hsum := HurwitzZeta.hasSum_nat_cosKernel₀ 0 ht0
  simp only [QuotientAddGroup.mk_zero] at hsum
  rw [← HurwitzZeta.evenKernel_eq_cosKernel_of_zero] at hsum
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one] at hsum
  have heq : HurwitzZeta.evenKernel 0 t - 1 =
      ∑' n : ℕ, 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t) := hsum.tsum_eq.symm
  rw [heq]
  constructor
  · exact tsum_nonneg fun n => by positivity
  · have hpi1 : Real.exp (-Real.pi * t) ≤ (1 / 2 : ℝ) := by
      have hlog2 : Real.log 2 < Real.pi * t := by
        have h1 : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        nlinarith [Real.pi_gt_three]
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]]
      exact Real.exp_le_exp.mpr (by linarith)
    have hgeom : HasSum (fun n : ℕ => 2 * Real.exp (-Real.pi * t) * (Real.exp (-Real.pi * t)) ^ n)
        (2 * Real.exp (-Real.pi * t) / (1 - Real.exp (-Real.pi * t))) := by
      have h0 : 0 ≤ Real.exp (-Real.pi * t) := (Real.exp_pos _).le
      have hlt : Real.exp (-Real.pi * t) < 1 := by linarith
      simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one h0 hlt).mul_left
        (2 * Real.exp (-Real.pi * t))
    have hle : ∑' n : ℕ, 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t) ≤
        2 * Real.exp (-Real.pi * t) / (1 - Real.exp (-Real.pi * t)) := by
      rw [← hgeom.tsum_eq]
      refine hsum.summable.tsum_le_tsum (fun n => ?_) hgeom.summable
      rw [← Real.exp_nat_mul, mul_assoc 2, ← Real.exp_add]
      have hsq : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have : -Real.pi * t + (n : ℝ) * (-Real.pi * t) = -Real.pi * ((n : ℝ) + 1) * t := by ring
      rw [this]
      have hpi_t : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le ht0.le
      nlinarith [mul_le_mul_of_nonneg_right hsq hpi_t]
    have h4 : 2 * Real.exp (-Real.pi * t) / (1 - Real.exp (-Real.pi * t)) ≤
        4 * Real.exp (-Real.pi * t) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.exp_pos (-Real.pi * t)]
    exact hle.trans h4

noncomputable def fGt (x : ℝ) : ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ)) x

lemma fGt_mellin_eq (s : ℂ) :
    completedRiemannZeta₀ s = (mellin fGt (s / 2) + mellin fGt ((1 - s) / 2)) / 2 := by
  rw [← HurwitzZeta.completedHurwitzZetaEven₀_zero, HurwitzZeta.completedHurwitzZetaEven₀,
    WeakFEPair.Λ₀]
  set P := HurwitzZeta.hurwitzEvenFEPair 0
  let fLt : ℝ → ℂ := (Set.Ioo (0 : ℝ) 1).indicator (fun x => P.f x - (P.ε * ↑(x ^ (-P.k))) • P.g₀)
  have hmod : P.f_modif = fGt + fLt := by
    ext x
    simp [WeakFEPair.f_modif, P, HurwitzZeta.hurwitzEvenFEPair, fGt, fLt]
  have hconv_gt : ∀ w : ℂ, MellinConvergent fGt w := by
    intro w
    refine mellinConvergent_of_isBigO_rpow ?_ ?_ (show w.re < w.re + 1 by linarith)
      ?_ (show w.re - 1 < w.re by linarith)
    · have hcont : ContinuousOn (fun t : ℝ => ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ)) (Ioi 0) :=
        continuous_ofReal.comp_continuousOn
          ((HurwitzZeta.continuousOn_evenKernel 0).sub continuousOn_const)
      intro x hx
      obtain ⟨u, hu, hui⟩ := (hcont.locallyIntegrableOn (μ := volume) measurableSet_Ioi) x hx
      exact ⟨u, hu, hui.indicator measurableSet_Ioi⟩
    · obtain ⟨p, hp, hO⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub 0
      have h1 : fGt =ᶠ[atTop] fun t : ℝ => ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
        simp [fGt, ht]
      have h2 : (fun t : ℝ => ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ)) =O[atTop]
          (fun t : ℝ => Real.exp (-p * t)) := by
        rw [← Asymptotics.isBigO_norm_left]
        simp only [Complex.norm_real]
        simpa using hO.norm_left
      exact (h1.isBigO.trans h2).trans (isLittleO_exp_neg_mul_rpow_atTop hp _).isBigO
    · have h0 : fGt =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
        simp [fGt, notMem_Ioi.mpr ht.2.le]
      exact h0.isBigO.trans (Asymptotics.isBigO_zero _ _)
  have hfLt_eq : mellin fLt (s / 2) = mellin fGt ((1 - s) / 2) := by
    have step1 := mellin_comp_rpow fGt (-((1 - s) / 2)) (-1)
    simp only [abs_neg, abs_one, one_smul, Complex.ofReal_neg, Complex.ofReal_one,
      div_neg, div_one, neg_neg, Real.rpow_neg_one, ← one_div] at step1
    have step2 := mellin_cpow_smul (fun t : ℝ => fGt (1 / t)) (s / 2) (-(1 / 2 : ℝ))
    have harg : s / 2 + (-(1 / 2 : ℝ) : ℂ) = -((1 - s) / 2) := by push_cast; ring
    rw [harg, step1] at step2
    rw [← step2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    dsimp only
    congr 1
    by_cases ht1 : t < 1
    · have hinv : 1 < 1 / t := one_lt_one_div ht ht1
      simp only [fLt, fGt, Set.indicator_of_mem (mem_Ioo.mpr ⟨ht, ht1⟩),
        Set.indicator_of_mem (mem_Ioi.mpr hinv)]
      simp only [P, HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply, one_mul, smul_eq_mul,
        mul_one]
      rw [HurwitzZeta.evenKernel_functional_equation, HurwitzZeta.evenKernel_eq_cosKernel_of_zero,
        ← Complex.ofReal_neg, ← Complex.ofReal_cpow ht.le, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_one, Real.rpow_neg ht.le, Complex.ofReal_inv, one_div]
      ring
    · have hinv : ¬ (1 < 1 / t) := by
        intro h
        have hlt : t < 1 := by
          have := (one_lt_div ht).mp h
          linarith
        exact ht1 hlt
      simp only [fLt, fGt, Set.indicator_of_notMem (by simp [ht1] : t ∉ Ioo 0 1),
        Set.indicator_of_notMem (notMem_Ioi.mpr (le_of_not_gt hinv)), smul_zero]
  have hconv_lt : MellinConvergent fLt (s / 2) := by
    have hmod_int : LocallyIntegrableOn fLt (Ioi 0) := by
      have hsub : LocallyIntegrableOn
          (fun x : ℝ => P.f x - (P.ε * ↑(x ^ (-P.k))) • P.g₀) (Ioi 0) := by
        refine P.hf_int.sub (ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi)
        refine continuousOn_of_forall_continuousAt fun x (hx : 0 < x) => ?_
        have : x ≠ 0 ∨ 0 ≤ -P.k := Or.inl hx.ne'
        fun_prop
      intro x hx
      obtain ⟨u, hu, hui⟩ := hsub x hx
      exact ⟨u, hu, hui.indicator measurableSet_Ioo⟩
    refine mellinConvergent_of_isBigO_rpow hmod_int ?_
      (show (s / 2).re < (s / 2).re + 1 by linarith) ?_
      (show (s / 2).re - 1 < (s / 2).re by linarith)
    · have h0 : fLt =ᶠ[atTop] 0 := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
        simp [fLt, notMem_Ioo_of_ge ht.le]
      exact h0.isBigO.trans (Asymptotics.isBigO_zero _ _)
    · have hfe_zero := P.hf_zero (-((s / 2).re - 1))
      have h1 : fLt =ᶠ[𝓝[>] (0 : ℝ)] fun x : ℝ => P.f x - (P.ε * ↑(x ^ (-P.k))) • P.g₀ := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
        simp [fLt, ht]
      exact h1.isBigO.trans hfe_zero
  rw [hmod]
  have hadd : mellin (fGt + fLt) (s / 2) = mellin fGt (s / 2) + mellin fLt (s / 2) := by
    unfold mellin
    simp_rw [Pi.add_apply, smul_add]
    exact integral_add (hconv_gt (s / 2)) hconv_lt
  rw [hadd, hfLt_eq]

lemma norm_mellin_fGt_le_gamma {w : ℂ} {k : ℕ} (hk : w.re ≤ (k : ℝ) + 1) :
    ‖mellin fGt w‖ ≤ 4 * (k.factorial : ℝ) := by
  unfold mellin
  have h1 : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (w - 1) • fGt t) =
      ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (w - 1) * ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ) := by
    have h2 : (fun t : ℝ => (t : ℂ) ^ (w - 1) • fGt t) =
        (Ioi 1).indicator (fun t : ℝ => (t : ℂ) ^ (w - 1) *
          ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ)) := by
      ext t
      by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [fGt, ht]
    rw [h2, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
  rw [h1]
  have hgam_int : IntegrableOn (fun t : ℝ => 4 * (t ^ k * Real.exp (-t))) (Ioi 0) := by
    have hg := Real.GammaIntegral_convergent (show (0 : ℝ) < (k : ℝ) + 1 by positivity)
    refine (hg.const_mul 4).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm (Real.exp (-t))]
  have hbound_int : IntegrableOn (fun t : ℝ => 4 * (t ^ k * Real.exp (-t))) (Ioi 1) :=
    hgam_int.mono_set (Ioi_subset_Ioi zero_le_one)
  have hle1 : ‖∫ t : ℝ in Ioi 1, (t : ℂ) ^ (w - 1) * ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ)‖ ≤
      ∫ t : ℝ in Ioi 1, 4 * (t ^ k * Real.exp (-t)) := by
    refine norm_integral_le_of_norm_le hbound_int ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) => ?_
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
    have hker := evenKernel_zero_sub_one_bounds ht.le
    rw [abs_of_nonneg hker.1]
    have hrpow : t ^ (w - 1).re ≤ t ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ht.le (by simp; linarith)
    have hexp : Real.exp (-Real.pi * t) ≤ Real.exp (-t) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_gt_three]
    calc t ^ (w - 1).re * (HurwitzZeta.evenKernel 0 t - 1)
        ≤ t ^ k * (4 * Real.exp (-Real.pi * t)) :=
          mul_le_mul hrpow hker.2 hker.1 (by positivity)
      _ ≤ t ^ k * (4 * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity)
      _ = 4 * (t ^ k * Real.exp (-t)) := by ring
  have hle2 : ∫ t : ℝ in Ioi 1, 4 * (t ^ k * Real.exp (-t)) ≤
      ∫ t : ℝ in Ioi 0, 4 * (t ^ k * Real.exp (-t)) := by
    refine setIntegral_mono_set hgam_int ?_ (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by positivity
  have hgam_val : ∫ t : ℝ in Ioi 0, 4 * (t ^ k * Real.exp (-t)) = 4 * (k.factorial : ℝ) := by
    rw [integral_const_mul]
    congr 1
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    simp [Real.rpow_natCast, mul_comm]
  linarith

lemma norm_mellin_fGt_quarter_lt : ‖mellin fGt (1 / 4 : ℂ)‖ < 2 := by
  unfold mellin
  have h1 : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 / 4 : ℂ) - 1) • fGt t) =
      ∫ t : ℝ in Ioi 1, (t : ℂ) ^ ((1 / 4 : ℂ) - 1) *
        ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ) := by
    have h2 : (fun t : ℝ => (t : ℂ) ^ ((1 / 4 : ℂ) - 1) • fGt t) =
        (Ioi 1).indicator (fun t : ℝ => (t : ℂ) ^ ((1 / 4 : ℂ) - 1) *
          ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ)) := by
      ext t
      by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [fGt, ht]
    rw [h2, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
  rw [h1]
  have hint : IntegrableOn (fun t : ℝ => 4 * Real.exp (-Real.pi * t)) (Ioi 1) := by
    have h0 : IntegrableOn (fun t : ℝ => Real.exp (-(Real.pi) * t)) (Ioi 0) := by
      simpa using integrableOn_exp_mul_Ioi (show -Real.pi < 0 by linarith [Real.pi_pos]) 0
    exact (h0.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul 4
  have hle : ‖∫ t : ℝ in Ioi 1, (t : ℂ) ^ ((1 / 4 : ℂ) - 1) *
      ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ)‖ ≤
      ∫ t : ℝ in Ioi 1, 4 * Real.exp (-Real.pi * t) := by
    refine norm_integral_le_of_norm_le hint ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) => ?_
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
    have hker := evenKernel_zero_sub_one_bounds ht.le
    rw [abs_of_nonneg hker.1]
    have hrpow : t ^ ((1 / 4 : ℂ) - 1).re ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos ht.le ?_
      norm_num
    calc t ^ ((1 / 4 : ℂ) - 1).re * (HurwitzZeta.evenKernel 0 t - 1)
        ≤ 1 * (4 * Real.exp (-Real.pi * t)) :=
          mul_le_mul hrpow hker.2 hker.1 zero_le_one
      _ = 4 * Real.exp (-Real.pi * t) := one_mul _
  have hval : ∫ t : ℝ in Ioi 1, 4 * Real.exp (-Real.pi * t) =
      4 * (Real.exp (-Real.pi * 1) / Real.pi) := by
    rw [integral_const_mul]
    congr 1
    simpa [div_eq_mul_inv, mul_comm] using
      integral_exp_mul_Ioi (show -Real.pi < 0 by linarith [Real.pi_pos]) (1 : ℝ)
  have hlt : 4 * (Real.exp (-Real.pi * 1) / Real.pi) < 2 := by
    have he : Real.exp (-Real.pi * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [show 4 * (Real.exp (-Real.pi * 1) / Real.pi) =
      4 * Real.exp (-Real.pi * 1) / Real.pi by ring]
    rw [div_lt_iff₀ Real.pi_pos]
    linarith
  linarith

lemma Xi_zero_re_pos : 0 < (Xi 0).re := by
  have hnorm : ‖completedRiemannZeta₀ (1 / 2 : ℂ)‖ < 2 := by
    rw [fGt_mellin_eq]
    have h1 : (1 - (1 / 2 : ℂ)) / 2 = 1 / 4 := by ring
    have h2 : (1 / 2 : ℂ) / 2 = 1 / 4 := by ring
    rw [h1, h2]
    have h3 : (mellin fGt (1 / 4 : ℂ) + mellin fGt (1 / 4 : ℂ)) / 2 =
        mellin fGt (1 / 4 : ℂ) := by ring
    rw [h3]
    exact norm_mellin_fGt_quarter_lt
  have hre : (completedRiemannZeta₀ (1 / 2 : ℂ)).re < 2 :=
    lt_of_le_of_lt (Complex.re_le_norm _) hnorm
  have hXi0 : Xi 0 = (1 - (1 / 4 : ℂ) * completedRiemannZeta₀ (1 / 2 : ℂ)) / 2 := by
    unfold Xi; ring
  rw [hXi0]
  simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, sub_zero]
  linarith

lemma Xi_zero_ne_zero : Xi 0 ≠ 0 := by
  intro h
  have := Xi_zero_re_pos
  rw [h, Complex.zero_re] at this
  exact lt_irrefl 0 this

lemma Xi_zero_im_eq_zero (hRH : RiemannHypothesis) {z : ℂ} (hz : Xi z = 0) : z.im = 0 := by
  have hz1 : z ≠ Complex.I / 2 := by
    intro h; rw [h, Xi_half_I] at hz; norm_num at hz
  have hz2 : z ≠ -(Complex.I / 2) := by
    intro h; rw [h, Xi_neg_half_I] at hz; norm_num at hz
  rw [Xi_eq_completedRiemannZeta hz1 hz2] at hz
  set s : ℂ := (1 : ℂ) / 2 + Complex.I * z
  have hs0 : s ≠ 0 := by
    intro h; apply hz1
    have : Complex.I * z = -((1 : ℂ) / 2) := by linear_combination h
    calc z = -Complex.I * (Complex.I * z) := by ring_nf; simp [Complex.I_sq]
      _ = -Complex.I * (-((1 : ℂ) / 2)) := by rw [this]
      _ = Complex.I / 2 := by ring
  have hs1 : s ≠ 1 := by
    intro h; apply hz2
    have : Complex.I * z = (1 : ℂ) / 2 := by linear_combination h
    calc z = -Complex.I * (Complex.I * z) := by ring_nf; simp [Complex.I_sq]
      _ = -Complex.I * ((1 : ℂ) / 2) := by rw [this]
      _ = -(Complex.I / 2) := by ring
  have hcomp0 : completedRiemannZeta s = 0 := by
    have hmul : s * (s - 1) * completedRiemannZeta s = 0 := by
      have := congr_arg (· * 2) hz
      simpa using this
    rcases mul_eq_zero.mp hmul with hss | hc
    · rcases mul_eq_zero.mp hss with h0 | h1
      · exact absurd h0 hs0
      · exact absurd (sub_eq_zero.mp h1) hs1
    · exact hc
  have hzeta0 : riemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0, hcomp0, zero_div]
  have hnottriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, hn⟩
    have hfe := completedRiemannZeta_one_sub s
    rw [hcomp0, hn] at hfe
    have harg : (1 : ℂ) - (-2 * ((n : ℂ) + 1)) = ((2 * (n : ℝ) + 3 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg] at hfe
    have hpos := (completedRiemannZeta_real_pos_of_one_lt (x := 2 * (n : ℝ) + 3)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).1
    rw [hfe, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hre : s.re = 1 / 2 := hRH s hzeta0 hnottriv hs1
  have hsre : s.re = 1 / 2 - z.im := by
    simp [s]; ring
  linarith

/-! ### Stage 2: Growth upper and lower bounds on `Xi` -/

lemma Xi_norm_le_order_one (z : ℂ) :
    ‖Xi z‖ ≤ Real.exp (3 * (‖z‖ + 4) * Real.log (‖z‖ + 4)) := by
  set s : ℂ := (1 : ℂ) / 2 + Complex.I * z
  set k : ℕ := Nat.ceil (‖z‖ / 2) + 1
  have hk1 : (s / 2).re ≤ (k : ℝ) + 1 := by
    have hsr : s.re = 1 / 2 - z.im := by simp [s]; ring
    have hzim : -z.im ≤ ‖z‖ := by
      calc -z.im ≤ |z.im| := neg_le_abs _
        _ ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hceil : ‖z‖ / 2 ≤ (Nat.ceil (‖z‖ / 2) : ℝ) := Nat.le_ceil _
    simp only [Complex.div_ofNat_re, hsr, k, Nat.cast_add, Nat.cast_one]
    linarith
  have hk2 : ((1 - s) / 2).re ≤ (k : ℝ) + 1 := by
    have hsr : (1 - s).re = 1 / 2 + z.im := by simp [s]; ring
    have hzim : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
    have hceil : ‖z‖ / 2 ≤ (Nat.ceil (‖z‖ / 2) : ℝ) := Nat.le_ceil _
    simp only [Complex.div_ofNat_re, hsr, k, Nat.cast_add, Nat.cast_one]
    linarith
  have hcz : ‖completedRiemannZeta₀ s‖ ≤ 4 * (k.factorial : ℝ) := by
    rw [fGt_mellin_eq, norm_div, Complex.norm_ofNat]
    have hb1 := norm_mellin_fGt_le_gamma hk1
    have hb2 := norm_mellin_fGt_le_gamma hk2
    have htri := norm_add_le (mellin fGt (s / 2)) (mellin fGt ((1 - s) / 2))
    linarith
  have hs_norm : ‖s‖ ≤ ‖z‖ + 1 := by
    calc ‖s‖ ≤ ‖(1 : ℂ) / 2‖ + ‖Complex.I * z‖ := norm_add_le _ _
      _ = 1 / 2 + ‖z‖ := by simp
      _ ≤ ‖z‖ + 1 := by linarith
  have hs1_norm : ‖s - 1‖ ≤ ‖z‖ + 1 := by
    have : s - 1 = -(1 : ℂ) / 2 + Complex.I * z := by simp [s]; ring
    rw [this]
    calc ‖-(1 : ℂ) / 2 + Complex.I * z‖ ≤ ‖-(1 : ℂ) / 2‖ + ‖Complex.I * z‖ := norm_add_le _ _
      _ = 1 / 2 + ‖z‖ := by simp
      _ ≤ ‖z‖ + 1 := by linarith
  have hXi_le : ‖Xi z‖ ≤ (‖z‖ + 4) ^ 2 * (4 * (k.factorial : ℝ)) := by
    unfold Xi
    have h1 : ‖(1 + s * (s - 1) * completedRiemannZeta₀ s) / 2‖ ≤
        (1 + ‖s‖ * ‖s - 1‖ * ‖completedRiemannZeta₀ s‖) / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      have := norm_add_le (1 : ℂ) (s * (s - 1) * completedRiemannZeta₀ s)
      simp only [norm_one, norm_mul] at this
      linarith
    have hfac_pos : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hprod : ‖s‖ * ‖s - 1‖ * ‖completedRiemannZeta₀ s‖ ≤
        (‖z‖ + 1) ^ 2 * (4 * (k.factorial : ℝ)) := by
      have hss : ‖s‖ * ‖s - 1‖ ≤ (‖z‖ + 1) ^ 2 := by
        rw [sq]; exact mul_le_mul hs_norm hs1_norm (norm_nonneg _) (by positivity)
      exact mul_le_mul hss hcz (norm_nonneg _) (by positivity)
    have hsq : (‖z‖ + 1) ^ 2 ≤ (‖z‖ + 4) ^ 2 := by nlinarith [norm_nonneg z]
    nlinarith [norm_nonneg z]
  have hfac_le : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
    exact_mod_cast Nat.factorial_le_pow k
  have hk_le : (k : ℝ) ≤ ‖z‖ + 4 := by
    have hlt : (Nat.ceil (‖z‖ / 2) : ℝ) < ‖z‖ / 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith [norm_nonneg z]
  have h4_le : (4 : ℝ) ≤ (‖z‖ + 4) := by linarith [norm_nonneg z]
  have hbase_pos : 0 < ‖z‖ + 4 := by linarith [norm_nonneg z]
  have hbase_ge1 : (1 : ℝ) ≤ ‖z‖ + 4 := by linarith [norm_nonneg z]
  have hpow_le : (‖z‖ + 4) ^ 2 * (4 * (k.factorial : ℝ)) ≤ (‖z‖ + 4) ^ (k + 3) := by
    have hkk : (k : ℝ) ^ k ≤ (‖z‖ + 4) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le k
    calc (‖z‖ + 4) ^ 2 * (4 * (k.factorial : ℝ))
        ≤ (‖z‖ + 4) ^ 2 * ((‖z‖ + 4) * (‖z‖ + 4) ^ k) := by
          gcongr
          exact hfac_le.trans hkk
      _ = (‖z‖ + 4) ^ (k + 3) := by ring
  have hexp_eq : (‖z‖ + 4) ^ (k + 3) = Real.exp (((k + 3 : ℕ) : ℝ) * Real.log (‖z‖ + 4)) := by
    rw [Real.exp_nat_mul, Real.exp_log hbase_pos]
  have hk3_le : ((k + 3 : ℕ) : ℝ) ≤ 3 * (‖z‖ + 4) := by
    push_cast
    linarith [norm_nonneg z]
  have hlog_nn : 0 ≤ Real.log (‖z‖ + 4) := Real.log_nonneg hbase_ge1
  calc ‖Xi z‖ ≤ (‖z‖ + 4) ^ (k + 3) := hXi_le.trans hpow_le
    _ = Real.exp (((k + 3 : ℕ) : ℝ) * Real.log (‖z‖ + 4)) := hexp_eq
    _ ≤ Real.exp (3 * (‖z‖ + 4) * Real.log (‖z‖ + 4)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk3_le hlog_nn)

lemma Xi_imag_superexp (C : ℝ) :
    ∃ y : ℝ, 1 < y ∧ Real.exp (C * y) < ‖Xi (Complex.I * (y : ℂ))‖ := by
  -- Evaluate at y = 2 * n + 3 / 2, where s = 1 / 2 + y = 2 * n + 2, so Gamma(s/2) = n!
  have hfac_tendsto : Tendsto
      (fun n : ℕ => ((n.factorial : ℝ) / Real.exp ((|C| + 3) * (2 * (n : ℝ) + 2))))
      atTop atTop := by
    -- For n ≥ M, n! ≥ (M^(n-M)) * ... simpler: (n / 2)^(n / 2) via induction or direct bound!
    rw [tendsto_atTop_atTop]
    intro B
    set M : ℕ := Nat.ceil (Real.exp (4 * (|C| + 3))) + 2
    have hM_gt : Real.exp (4 * (|C| + 3)) < (M : ℝ) := by
      have h := Nat.le_ceil (Real.exp (4 * (|C| + 3)))
      have hM : (M : ℝ) = (Nat.ceil (Real.exp (4 * (|C| + 3))) : ℝ) + 2 := by push_cast [M]; rfl
      linarith
    set r : ℝ := (M : ℝ) / Real.exp (4 * (|C| + 3))
    have hr : 1 < r := (one_lt_div (Real.exp_pos _)).mpr hM_gt
    have hpow_top : Tendsto (fun m : ℕ => r ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hr
    obtain ⟨N0, hN0⟩ := (tendsto_atTop_atTop.mp hpow_top)
      (max B 1 * Real.exp ((|C| + 3) * (4 * (M : ℝ) + 2)))
    refine ⟨max (2 * M) (2 * N0), fun n hn => ?_⟩
    have hnM : 2 * M ≤ n := le_trans (le_max_left _ _) hn
    have hnN : 2 * N0 ≤ n := le_trans (le_max_right _ _) hn
    have hfac_lb : (M : ℝ) ^ (n - M) ≤ (n.factorial : ℝ) := by
      have hnat : M ^ (n - M) ≤ n.factorial := by
        have hrec : ∀ d : ℕ, M ^ d ≤ (M + d).factorial := by
          intro d
          induction d with
          | zero => simpa using Nat.succ_le_of_lt (Nat.factorial_pos M)
          | succ d ih =>
            rw [pow_succ, ← add_assoc, Nat.factorial_succ]
            have hle : M ≤ M + d + 1 := by omega
            calc M ^ d * M ≤ (M + d).factorial * (M + d + 1) := Nat.mul_le_mul ih hle
              _ = (M + d + 1) * (M + d).factorial := mul_comm _ _
        have heq : M + (n - M) = n := by omega
        simpa [heq] using hrec (n - M)
      exact_mod_cast hnat
    have hnm_ge : N0 ≤ n - M := by omega
    have h2n_le : 2 * (n : ℝ) + 2 ≤ 4 * ((n - M : ℕ) : ℝ) + (4 * (M : ℝ) + 2) := by
      have hcast : ((n - M : ℕ) : ℝ) = (n : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
      rw [hcast]
      have hnM' : 2 * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
      linarith
    have hexp_le : Real.exp ((|C| + 3) * (2 * (n : ℝ) + 2)) ≤
        (Real.exp (4 * (|C| + 3))) ^ (n - M) * Real.exp ((|C| + 3) * (4 * (M : ℝ) + 2)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hpos : 0 < |C| + 3 := by positivity
      have := mul_le_mul_of_nonneg_left h2n_le hpos.le
      linarith
    have hr_pow : max B 1 * Real.exp ((|C| + 3) * (4 * (M : ℝ) + 2)) ≤ r ^ (n - M) :=
      hN0 (n - M) hnm_ge
    rw [le_div_iff₀ (Real.exp_pos _)]
    have hr_eq : r ^ (n - M) * (Real.exp (4 * (|C| + 3))) ^ (n - M) = (M : ℝ) ^ (n - M) := by
      rw [← mul_pow, show r * Real.exp (4 * (|C| + 3)) = (M : ℝ) by
        simp only [r]; exact div_mul_cancel₀ _ (Real.exp_pos _).ne']
    have hB_le : B ≤ max B 1 := le_max_left _ _
    calc B * Real.exp ((|C| + 3) * (2 * (n : ℝ) + 2))
        ≤ max B 1 * ((Real.exp (4 * (|C| + 3))) ^ (n - M) *
            Real.exp ((|C| + 3) * (4 * (M : ℝ) + 2))) := by
          rcases le_or_gt B 0 with hB0 | hBpos
          · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hB0 (Real.exp_pos _).le) (by positivity)
          · exact mul_le_mul hB_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = (max B 1 * Real.exp ((|C| + 3) * (4 * (M : ℝ) + 2))) *
            (Real.exp (4 * (|C| + 3))) ^ (n - M) := by ring
      _ ≤ r ^ (n - M) * (Real.exp (4 * (|C| + 3))) ^ (n - M) :=
          mul_le_mul_of_nonneg_right hr_pow (by positivity)
      _ = (M : ℝ) ^ (n - M) := hr_eq
      _ ≤ (n.factorial : ℝ) := hfac_lb
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hfac_tendsto) (4 : ℝ)
  set n : ℕ := max N 2
  set y : ℝ := 2 * (n : ℝ) + 3 / 2
  have hnN : N ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := le_max_right _ _
  have hy1 : 1 < y := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    dsimp [y]; linarith
  refine ⟨y, hy1, ?_⟩
  have hXi_val : Xi (Complex.I * (y : ℂ)) = Xi (-(Complex.I * (y : ℂ))) := (Xi_even _).symm
  rw [hXi_val, Xi_eq_completedRiemannZeta
    (by intro h; have := congr_arg Complex.im h; simp at this; linarith)
    (by intro h; have := congr_arg Complex.im h; simp at this; linarith)]
  have hs : (1 : ℂ) / 2 + Complex.I * -(Complex.I * (y : ℂ)) = ((2 * (n : ℝ) + 2 : ℝ) : ℂ) := by
    dsimp [y]; push_cast; ring_nf; simp [Complex.I_sq]; norm_num
  rw [hs]
  have hs_gt : (1 : ℝ) < ((2 * (n : ℝ) + 2 : ℝ) : ℂ).re := by
    simp; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [completedZeta_eq_tsum_of_one_lt_re hs_gt]
  set x : ℝ := 2 * (n : ℝ) + 2
  have hgam : Complex.Gamma ((x : ℂ) / 2) = ((n.factorial : ℝ) : ℂ) := by
    have hx2 : (x : ℂ) / 2 = ((n : ℂ) + 1) := by dsimp [x]; push_cast; ring
    rw [hx2, Complex.Gamma_nat_eq_factorial]
    norm_cast
  have hpi : ((Real.pi : ℂ) ^ (-(x : ℂ) / 2)) = (((Real.pi : ℝ) ^ (-x / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow Real.pi_pos.le]
  have hsum : (∑' k : ℕ, (1 : ℂ) / (k : ℂ) ^ (x : ℂ)) =
      (((∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1; ext k
    by_cases hk : k = 0
    · subst hk
      have hx0 : x ≠ 0 := by dsimp [x]; positivity
      have hx0c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
      simp [Complex.zero_cpow hx0c, Real.zero_rpow hx0]
    · rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg k)]
      simp
  rw [hgam, hpi, hsum]
  have hsumm : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ x) := by
    simpa [one_div] using Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < x by dsimp [x]; linarith)
  have hsum_ge1 : (1 : ℝ) ≤ ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ x := by
    simpa using hsumm.le_tsum 1 (fun k _ => by positivity)
  have hreal_eq : ((x : ℂ) * ((x : ℂ) - 1) *
      ((((Real.pi : ℝ) ^ (-x / 2) : ℝ) : ℂ) * ((n.factorial : ℝ) : ℂ) *
        (((∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ x) : ℝ) : ℂ)) / 2) =
      (((x * (x - 1) * (Real.pi ^ (-x / 2) * (n.factorial : ℝ) *
        (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ x)) / 2 : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hreal_eq, Complex.norm_real, Real.norm_of_nonneg (by
    have : (1 : ℝ) < x := by dsimp [x]; linarith
    have : 0 < Real.pi ^ (-x / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    positivity)]
  have hpi_lb : Real.exp (-2 * x) ≤ Real.pi ^ (-x / 2) := by
    rw [Real.rpow_def_of_pos Real.pi_pos]
    apply Real.exp_le_exp.mpr
    have hlogpi : Real.log Real.pi ≤ 4 := by
      have : Real.pi < Real.exp 4 := by
        have h1 : (5 : ℝ) < Real.exp 4 := by
          have := Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)
          linarith
        linarith [Real.pi_lt_four]
      exact (Real.log_lt_iff_lt_exp Real.pi_pos).mpr this |>.le
    have hxpos : 0 < x := by dsimp [x]; positivity
    nlinarith
  have hCy : C * y ≤ (|C| + 1) * x := by
    have hyx : y ≤ x := by dsimp [y, x]; linarith
    have hypos : 0 < y := by linarith
    have hCx : C * y ≤ |C| * y := mul_le_mul_of_nonneg_right (le_abs_self C) hypos.le
    nlinarith [abs_nonneg C]
  have hfac_n : 4 * Real.exp ((|C| + 3) * x) ≤ (n.factorial : ℝ) := by
    have := hN n hnN
    exact (le_div_iff₀ (Real.exp_pos _)).mp this
  have hxx1 : (2 : ℝ) ≤ x * (x - 1) := by
    have hx4 : (4 : ℝ) ≤ x := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      dsimp [x]; linarith
    nlinarith
  calc Real.exp (C * y) ≤ Real.exp ((|C| + 1) * x) := Real.exp_le_exp.mpr hCy
    _ < 4 * Real.exp ((|C| + 1) * x) := by linarith [Real.exp_pos ((|C| + 1) * x)]
    _ = Real.exp (-2 * x) * (4 * Real.exp ((|C| + 3) * x)) := by
        rw [← mul_assoc, mul_comm (Real.exp (-2 * x)) 4, mul_assoc, ← Real.exp_add]
        congr 2; ring
    _ ≤ Real.pi ^ (-x / 2) * (n.factorial : ℝ) :=
        mul_le_mul hpi_lb hfac_n (by positivity) (Real.rpow_pos_of_pos Real.pi_pos _).le
    _ ≤ Real.pi ^ (-x / 2) * (n.factorial : ℝ) * (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ x) :=
        le_mul_of_one_le_right (by positivity) hsum_ge1
    _ ≤ x * (x - 1) * (Real.pi ^ (-x / 2) * (n.factorial : ℝ) *
          (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ x)) / 2 := by
        have hpos : 0 ≤ Real.pi ^ (-x / 2) * (n.factorial : ℝ) *
            (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ x) := by positivity
        nlinarith

/-! ### Stage 3: Hadamard factorization of `Xi` and logarithmic derivative -/

lemma Xi_analyticOrderAt_ne_top (z : ℂ) : analyticOrderAt Xi z ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  have hfreq : ∃ᶠ w in 𝓝[≠] z, Xi w = 0 :=
    (htop.filter_mono nhdsWithin_le_nhds).frequently
  have hzero := Xi_analyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ z) hfreq
  exact Xi_zero_ne_zero (hzero (Set.mem_univ 0))

lemma Xi_meromorphicOrderAt_ne_top (z : ℂ) : meromorphicOrderAt Xi z ≠ ⊤ := by
  rw [(Xi_analyticAt z).meromorphicOrderAt_eq]
  intro h
  exact Xi_analyticOrderAt_ne_top z (WithTop.map_eq_top_iff.mp h)

noncomputable def xiMult (x : ℝ) : ℕ := analyticOrderNatAt Xi (x : ℂ)

lemma xiMult_pos_iff (x : ℝ) : 0 < xiMult x ↔ Xi (x : ℂ) = 0 := by
  unfold xiMult
  have hne : analyticOrderAt Xi (x : ℂ) ≠ ⊤ := Xi_analyticOrderAt_ne_top (x : ℂ)
  constructor
  · intro hpos
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
  · intro hz
    by_contra h0
    have hnat0 : analyticOrderNatAt Xi (x : ℂ) = 0 := Nat.eq_zero_of_not_pos h0
    have hord0 : analyticOrderAt Xi (x : ℂ) = 0 := by
      have hcast := ENat.natCast_toNat hne
      change (analyticOrderNatAt Xi (x : ℂ) : ℕ∞) = analyticOrderAt Xi (x : ℂ) at hcast
      rw [hnat0] at hcast
      simpa using hcast.symm
    have := (analyticOrderAt_eq_zero.mp hord0).resolve_left (not_not.mpr (Xi_analyticAt (x : ℂ)))
    exact this hz

lemma analyticOrderNatAt_Xi_neg (z : ℂ) :
    analyticOrderNatAt Xi (-z) = analyticOrderNatAt Xi z := by
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := (Xi_analyticAt z).analyticOrderAt_ne_top.mp
    (Xi_analyticOrderAt_ne_top z)
  rw [(Xi_analyticAt (-z)).analyticOrderNatAt_eq_iff (Xi_analyticOrderAt_ne_top (-z))]
  refine ⟨fun w => (-1 : ℂ) ^ analyticOrderNatAt Xi z * g (-w), ?_, ?_, ?_⟩
  · have hg_neg : AnalyticAt ℂ g (-(-z)) := by simpa using hg_an
    exact analyticAt_const.mul (hg_neg.comp (by fun_prop : AnalyticAt ℂ (fun w : ℂ => -w) (-z)))
  · simp [hg_ne]
  · have hcont : ContinuousAt (fun w : ℂ => -w) (-z) := continuous_neg.continuousAt
    have hmem : ∀ᶠ w in 𝓝 (-z), Xi (-w) = (-w - z) ^ analyticOrderNatAt Xi z • g (-w) := by
      have : Tendsto (fun w : ℂ => -w) (𝓝 (-z)) (𝓝 z) := by
        simpa using hcont.tendsto
      exact this.eventually hfg
    filter_upwards [hmem] with w hw
    rw [← Xi_even w, hw]
    simp only [smul_eq_mul]
    have : (-w - z) = (-1 : ℂ) * (w - -z) := by ring
    rw [this, mul_pow]
    ring

lemma Xi_divisor_eq {r : ℝ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) :
    MeromorphicOn.divisor Xi (closedBall 0 r) z = (analyticOrderNatAt Xi z : ℤ) := by
  rw [MeromorphicOn.divisor_apply (Xi_analyticOnNhd.mono (subset_univ _)).meromorphicOn hz,
    (Xi_analyticAt z).meromorphicOrderAt_eq]
  have hne : analyticOrderAt Xi z ≠ ⊤ := Xi_analyticOrderAt_ne_top z
  have hcast : analyticOrderAt Xi z = (analyticOrderNatAt Xi z : ℕ∞) :=
    (ENat.natCast_toNat hne).symm
  rw [hcast]
  rfl

lemma Xi_sum_divisor_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ r : ℝ, 1 ≤ r →
      (∑ᶠ u : ℂ, (MeromorphicOn.divisor Xi (closedBall 0 r) u : ℝ)) ≤
        C₀ * (r + 1) * Real.log (r + 4) := by
  set L0 : ℝ := max (-Real.log ‖Xi 0‖) 0
  set C₀ : ℝ := (24 + L0) / Real.log 2 + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀, fun r hr => ?_⟩
  set R : ℝ := 2 * r
  set M : ℝ := Real.exp (3 * (R + 4) * Real.log (R + 4))
  have hM1 : 1 ≤ M := by
    dsimp [M]
    exact Real.one_le_exp (by
      have hR : 1 ≤ R + 4 := by dsimp [R]; linarith
      have hlog : 0 ≤ Real.log (R + 4) := Real.log_nonneg hR
      positivity)
  have hbound : ∀ z ∈ sphere (0 : ℂ) |R|, ‖Xi z‖ ≤ M := by
    intro z hz
    have hzn : ‖z‖ = R := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos (by dsimp [R]; linarith)] at hz
      exact hz
    have := Xi_norm_le_order_one z
    rwa [hzn] at this
  have hsum := AnalyticOnNhd.sum_divisor_le (c := (0 : ℂ)) (r := r) (R := R) (M := M)
    (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_of_pos (by linarith), abs_of_pos (by dsimp [R]; linarith)]; dsimp [R]; linarith)
    hM1 (Xi_analyticOnNhd.mono (subset_univ _)) Xi_zero_ne_zero hbound
  rw [abs_of_pos (by linarith)] at hsum
  have hcast : (∑ᶠ u : ℂ, (MeromorphicOn.divisor Xi (closedBall 0 r) u : ℝ)) =
      ((∑ᶠ u : ℂ, MeromorphicOn.divisor Xi (closedBall 0 r) u : ℤ) : ℝ) := by
    have hfin : (MeromorphicOn.divisor Xi (closedBall 0 r)).support.Finite :=
      MeromorphicOn.divisor_support_finite_of_subset
        (Xi_analyticOnNhd.mono (subset_univ _)).meromorphicOn (isCompact_closedBall 0 r) Subset.rfl
    have hfin' : (Function.support (fun u : ℂ =>
        (MeromorphicOn.divisor Xi (closedBall 0 r) u : ℝ))).Finite := by
      refine hfin.subset fun u hu => ?_
      simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hu ⊢
      exact hu
    rw [finsum_eq_sum _ hfin, finsum_eq_sum _ hfin']
    push_cast
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp
  rw [hcast]
  have hRr : R / r = 2 := by dsimp [R]; field_simp [show r ≠ 0 by linarith]
  rw [hRr] at hsum
  have hlogM : Real.log (M / ‖Xi 0‖) = 3 * (R + 4) * Real.log (R + 4) - Real.log ‖Xi 0‖ := by
    rw [Real.log_div (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr Xi_zero_ne_zero), Real.log_exp]
  rw [hlogM] at hsum
  have hR4 : R + 4 ≤ (r + 4) ^ 2 := by dsimp [R]; nlinarith
  have hlog_R4 : Real.log (R + 4) ≤ 2 * Real.log (r + 4) := by
    have h1 := Real.log_le_log (by dsimp [R]; linarith) hR4
    rw [Real.log_pow] at h1
    simpa using h1
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (r + 4) := by
    have h1 : Real.exp 1 ≤ r + 4 := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by linarith)).mpr h1
  have hnum : 3 * (R + 4) * Real.log (R + 4) - Real.log ‖Xi 0‖ ≤
      (24 + L0) * (r + 1) * Real.log (r + 4) := by
    have hL : -Real.log ‖Xi 0‖ ≤ L0 := le_max_left _ _
    have hL2 : L0 ≤ L0 * (r + 1) * Real.log (r + 4) := by
      have h1 : (1 : ℝ) ≤ (r + 1) * Real.log (r + 4) := by nlinarith
      nlinarith [le_max_right (-Real.log ‖Xi 0‖) (0 : ℝ)]
    have h3R : 3 * (R + 4) ≤ 12 * (r + 1) := by dsimp [R]; linarith
    have hterm : 3 * (R + 4) * Real.log (R + 4) ≤ 24 * (r + 1) * Real.log (r + 4) := by
      calc 3 * (R + 4) * Real.log (R + 4)
          ≤ (12 * (r + 1)) * (2 * Real.log (r + 4)) :=
            mul_le_mul h3R hlog_R4 (Real.log_nonneg (by dsimp [R]; linarith)) (by linarith)
        _ = 24 * (r + 1) * Real.log (r + 4) := by ring
    linarith
  have hdiv : (3 * (R + 4) * Real.log (R + 4) - Real.log ‖Xi 0‖) / Real.log 2 ≤
      C₀ * (r + 1) * Real.log (r + 4) := by
    calc (3 * (R + 4) * Real.log (R + 4) - Real.log ‖Xi 0‖) / Real.log 2
        ≤ ((24 + L0) * (r + 1) * Real.log (r + 4)) / Real.log 2 :=
          div_le_div_of_nonneg_right hnum hlog2.le
      _ = ((24 + L0) / Real.log 2) * (r + 1) * Real.log (r + 4) := by ring
      _ ≤ C₀ * (r + 1) * Real.log (r + 4) := by
          dsimp [C₀]
          have : 0 ≤ (r + 1) * Real.log (r + 4) := by nlinarith
          nlinarith
  exact hsum.trans hdiv

def PosZeros : Set ℝ := {x : ℝ | 0 < x ∧ Xi (x : ℂ) = 0}

lemma posZeros_le_finite (R : ℝ) : {x : ℝ | x ∈ PosZeros ∧ x ≤ R}.Finite := by
  set R' := max R 1
  have hfin : (MeromorphicOn.divisor Xi (closedBall (0 : ℂ) R')).support.Finite :=
    MeromorphicOn.divisor_support_finite_of_subset
      (Xi_analyticOnNhd.mono (subset_univ _)).meromorphicOn (isCompact_closedBall 0 R') Subset.rfl
  refine (hfin.preimage Complex.ofReal_injective.injOn).subset fun x ⟨hxP, hxR⟩ => ?_
  simp only [Set.mem_preimage, Function.mem_support, ne_eq]
  have hmem : (x : ℂ) ∈ closedBall (0 : ℂ) R' := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hxP.1.le]
    exact le_trans hxR (le_max_left R 1)
  rw [Xi_divisor_eq hmem]
  have hpos : 0 < xiMult x := (xiMult_pos_iff x).mpr hxP.2
  exact_mod_cast (Nat.pos_iff_ne_zero.mp hpos)

lemma posZeros_sum_mult_le {C₀ : ℝ}
    (hC₀ : ∀ r : ℝ, 1 ≤ r →
      (∑ᶠ u : ℂ, (MeromorphicOn.divisor Xi (closedBall 0 r) u : ℝ)) ≤
        C₀ * (r + 1) * Real.log (r + 4))
    {R : ℝ} (hR : 1 ≤ R) (S : Finset PosZeros) (hS : ∀ u ∈ S, (u.1 : ℝ) ≤ R) :
    ∑ u ∈ S, (xiMult u.1 : ℝ) ≤ C₀ * (R + 1) * Real.log (R + 4) := by
  have hfin : (MeromorphicOn.divisor Xi (closedBall (0 : ℂ) R)).support.Finite :=
    MeromorphicOn.divisor_support_finite_of_subset
      (Xi_analyticOnNhd.mono (subset_univ _)).meromorphicOn (isCompact_closedBall 0 R) Subset.rfl
  have hfinR : (Function.support (fun u : ℂ =>
      (MeromorphicOn.divisor Xi (closedBall 0 R) u : ℝ))).Finite := by
    refine hfin.subset fun u hu => ?_
    simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hu ⊢
    exact hu
  let emb : PosZeros ↪ ℂ := ⟨fun u => (u.1 : ℂ), fun a b h =>
    Subtype.ext (Complex.ofReal_injective h)⟩
  have hle : ∑ u ∈ S, (xiMult u.1 : ℝ) ≤
      ∑ z ∈ hfinR.toFinset, (MeromorphicOn.divisor Xi (closedBall 0 R) z : ℝ) := by
    have h1 : ∑ u ∈ S, (xiMult u.1 : ℝ) =
        ∑ z ∈ S.map emb, (MeromorphicOn.divisor Xi (closedBall 0 R) z : ℝ) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hmem : (u.1 : ℂ) ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg u.2.1.le]
        exact hS u hu
      change (xiMult u.1 : ℝ) = (MeromorphicOn.divisor Xi (closedBall 0 R) (u.1 : ℂ) : ℝ)
      rw [Xi_divisor_eq hmem]
      norm_cast
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => ?_
    · intro z hz
      rcases Finset.mem_map.mp hz with ⟨u, hu, rfl⟩
      rw [Set.Finite.mem_toFinset, Function.mem_support]
      have hmem : (u.1 : ℂ) ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg u.2.1.le]
        exact hS u hu
      change (MeromorphicOn.divisor Xi (closedBall 0 R) (u.1 : ℂ) : ℝ) ≠ 0
      rw [Xi_divisor_eq hmem]
      have hpos : 0 < xiMult u.1 := (xiMult_pos_iff u.1).mpr u.2.2
      exact_mod_cast (Nat.pos_iff_ne_zero.mp hpos)
    · by_cases hzR : z ∈ closedBall (0 : ℂ) R
      · rw [Xi_divisor_eq hzR]; positivity
      · rw [MeromorphicOn.divisor_def]; simp [hzR]
  have hsum_eq : ∑ z ∈ hfinR.toFinset, (MeromorphicOn.divisor Xi (closedBall 0 R) z : ℝ) =
      ∑ᶠ z : ℂ, (MeromorphicOn.divisor Xi (closedBall 0 R) z : ℝ) :=
    (finsum_eq_sum _ hfinR).symm
  rw [hsum_eq] at hle
  exact hle.trans (hC₀ R hR)

lemma summable_nat_linear_div_two_pow :
    Summable (fun k : ℕ => ((k : ℝ) + 4) / (2 : ℝ) ^ k) := by
  have hgeom : Summable (fun k : ℕ => (8 : ℝ) * (3 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 8
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
  have hpow : ((k : ℝ) + 4) ≤ 8 * (3 / 2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
  rw [div_le_iff₀ (by positivity)]
  have hmul : 8 * (3 / 4 : ℝ) ^ k * (2 : ℝ) ^ k = 8 * (3 / 2 : ℝ) ^ k := by
    rw [mul_assoc, ← mul_pow]
    norm_num
  linarith

lemma summable_posZeros_mult_div_sq :
    Summable (fun u : PosZeros => (xiMult u.1 : ℝ) / (u.1 : ℝ) ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Xi_sum_divisor_le
  have hfin0 : {u : PosZeros | (u.1 : ℝ) < 1}.Finite := by
    refine ((posZeros_le_finite 1).preimage Subtype.val_injective.injOn).subset fun u hu => ?_
    exact ⟨u.2, le_of_lt hu⟩
  set B0 : ℝ := ∑ u ∈ hfin0.toFinset, (xiMult u.1 : ℝ) / (u.1 : ℝ) ^ 2
  set B1 : ℝ := ∑' k : ℕ, (4 * C₀) * (((k : ℝ) + 4) / (2 : ℝ) ^ k)
  have hsumm1 : Summable (fun k : ℕ => (4 * C₀) * (((k : ℝ) + 4) / (2 : ℝ) ^ k)) :=
    summable_nat_linear_div_two_pow.mul_left (4 * C₀)
  refine summable_of_sum_le (fun u => by positivity) (c := B0 + B1) fun S => ?_
  have hsplit : S = S.filter (fun u => (u.1 : ℝ) < 1) ∪ S.filter (fun u => ¬ (u.1 : ℝ) < 1) := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (S.filter (fun u => (u.1 : ℝ) < 1))
      (S.filter (fun u => ¬ (u.1 : ℝ) < 1)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  rw [hsplit, Finset.sum_union hdisj]
  have hpart0 : ∑ u ∈ S.filter (fun u => (u.1 : ℝ) < 1), (xiMult u.1 : ℝ) / (u.1 : ℝ) ^ 2 ≤ B0 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro u hu
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp hu).2
  set Sge := S.filter (fun u => ¬ (u.1 : ℝ) < 1)
  -- Pick K so that every u ∈ Sge has u.1 < 2^K
  have hK_ex : ∃ K : ℕ, ∀ u ∈ Sge, (u.1 : ℝ) < (2 : ℝ) ^ K := by
    by_cases hne : Sge.Nonempty
    · obtain ⟨u0, _, hmax⟩ := Sge.exists_max_image (fun u : PosZeros => u.1) hne
      obtain ⟨K, hK⟩ := exists_nat_gt u0.1
      refine ⟨K, fun u hu => ?_⟩
      have hle : u.1 ≤ u0.1 := hmax u hu
      have hpow : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun u hu => by simp [hne] at hu⟩
  obtain ⟨K, hK⟩ := hK_ex
  have hpart1 : ∑ u ∈ Sge, (xiMult u.1 : ℝ) / (u.1 : ℝ) ^ 2 ≤ B1 := by
    let shell (k : ℕ) : Finset PosZeros :=
      Sge.filter fun u => (2 : ℝ) ^ k ≤ u.1 ∧ u.1 < (2 : ℝ) ^ (k + 1)
    have hcov : Sge = (Finset.range K).biUnion shell := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_range, shell, Finset.mem_filter]
      constructor
      · intro hu
        have h1 : (1 : ℝ) ≤ u.1 := not_lt.mp (Finset.mem_filter.mp hu).2
        have hlt : u.1 < (2 : ℝ) ^ K := hK u hu
        have hex : ∀ m : ℕ, u.1 < (2 : ℝ) ^ m * 1 →
            ∃ k < m, (2 : ℝ) ^ k ≤ u.1 ∧ u.1 < (2 : ℝ) ^ (k + 1) := by
          intro m hm_lt
          induction m with
          | zero => simp at hm_lt; linarith
          | succ m ih =>
            by_cases hm : u.1 < (2 : ℝ) ^ m
            · obtain ⟨k, hk, h2⟩ := ih (by linarith)
              exact ⟨k, Nat.lt_succ_of_lt hk, h2⟩
            · exact ⟨m, Nat.lt_succ_self m, not_lt.mp hm, by linarith⟩
        obtain ⟨k, hk, h2⟩ := hex K (by linarith)
        exact ⟨k, hk, hu, h2⟩
      · rintro ⟨_, _, hu, _⟩; exact hu
    have hpw : (Finset.range K : Set ℕ).PairwiseDisjoint shell := by
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun u hui huj => ?_
      have hi := (Finset.mem_filter.mp hui).2
      have hj := (Finset.mem_filter.mp huj).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
        linarith
      · have : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
        linarith
    rw [hcov, Finset.sum_biUnion hpw]
    have hshell_le : ∀ k : ℕ,
        ∑ u ∈ shell k, (xiMult u.1 : ℝ) / (u.1 : ℝ) ^ 2 ≤
          (4 * C₀) * (((k : ℝ) + 4) / (2 : ℝ) ^ k) := by
      intro k
      have h1 : ∑ u ∈ shell k, (xiMult u.1 : ℝ) / (u.1 : ℝ) ^ 2 ≤
          (∑ u ∈ shell k, (xiMult u.1 : ℝ)) / ((2 : ℝ) ^ k) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun u hu => ?_
        have hlo : (2 : ℝ) ^ k ≤ u.1 := (Finset.mem_filter.mp hu).2.1
        have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ (u.1 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlo 2
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hsq
      have h2 : ∑ u ∈ shell k, (xiMult u.1 : ℝ) ≤
          C₀ * ((2 : ℝ) ^ (k + 1) + 1) * Real.log ((2 : ℝ) ^ (k + 1) + 4) := by
        refine posZeros_sum_mult_le hC₀ (one_le_pow₀ (by norm_num)) (shell k) fun u hu => ?_
        exact le_of_lt (Finset.mem_filter.mp hu).2.2
      have hlog : Real.log ((2 : ℝ) ^ (k + 1) + 4) ≤ (k : ℝ) + 4 := by
        have hle_exp : (2 : ℝ) ^ (k + 1) + 4 ≤ Real.exp ((k : ℝ) + 4) := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_two
          have hpow : (2 : ℝ) ^ (k + 1) ≤ Real.exp ((k : ℝ) + 1) := by
            have := pow_le_pow_left₀ (by norm_num) h2e (k + 1)
            rw [← Real.exp_nat_mul] at this
            simpa [Nat.cast_add, Nat.cast_one] using this
          have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
            have := pow_le_pow_left₀ (by norm_num) h2e 3
            rw [← Real.exp_nat_mul] at this
            norm_num at this
            linarith
          have hexp_mul : Real.exp ((k : ℝ) + 4) = Real.exp ((k : ℝ) + 1) * Real.exp 3 := by
            rw [← Real.exp_add]; congr 1; ring
          have h1 : (1 : ℝ) ≤ Real.exp ((k : ℝ) + 1) := Real.one_le_exp (by positivity)
          nlinarith
        exact (Real.log_le_iff_le_exp (by positivity)).mpr hle_exp
      have h2k1 : (2 : ℝ) ^ (k + 1) + 1 ≤ 4 * (2 : ℝ) ^ k := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        rw [pow_succ]; linarith
      have h3 : C₀ * ((2 : ℝ) ^ (k + 1) + 1) * Real.log ((2 : ℝ) ^ (k + 1) + 4) ≤
          (4 * C₀) * (2 : ℝ) ^ k * ((k : ℝ) + 4) := by
        have hlog_nn : 0 ≤ Real.log ((2 : ℝ) ^ (k + 1) + 4) := by
          refine Real.log_nonneg ?_
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
          linarith
        calc C₀ * ((2 : ℝ) ^ (k + 1) + 1) * Real.log ((2 : ℝ) ^ (k + 1) + 4)
            ≤ (C₀ * (4 * (2 : ℝ) ^ k)) * ((k : ℝ) + 4) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2k1 hC₀_pos.le) hlog hlog_nn (by positivity)
          _ = (4 * C₀) * (2 : ℝ) ^ k * ((k : ℝ) + 4) := by ring
      calc ∑ u ∈ shell k, (xiMult u.1 : ℝ) / (u.1 : ℝ) ^ 2
          ≤ ((4 * C₀) * (2 : ℝ) ^ k * ((k : ℝ) + 4)) / ((2 : ℝ) ^ k) ^ 2 :=
            h1.trans (div_le_div_of_nonneg_right (h2.trans h3) (by positivity))
        _ = (4 * C₀) * (((k : ℝ) + 4) / (2 : ℝ) ^ k) := by
            have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [hne]
    calc ∑ k ∈ Finset.range K, ∑ u ∈ shell k, (xiMult u.1 : ℝ) / (u.1 : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.range K, (4 * C₀) * (((k : ℝ) + 4) / (2 : ℝ) ^ k) :=
          Finset.sum_le_sum fun k _ => hshell_le k
      _ ≤ B1 := hsumm1.sum_le_tsum (Finset.range K) (fun k _ => by positivity)
  linarith

lemma posZeros_log_bound :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ R : ℝ, 1 ≤ R →
      Summable (fun u : PosZeros => (xiMult u.1 : ℝ) * Real.log (1 + R ^ 2 / (u.1 : ℝ) ^ 2)) ∧
      ∑' u : PosZeros, (xiMult u.1 : ℝ) * Real.log (1 + R ^ 2 / (u.1 : ℝ) ^ 2) ≤
        C₂ * (R + 2) * (Real.log (R + 4)) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Xi_sum_divisor_le
  -- Lower bound δ₀ > 0 on PosZeros
  have hfin1 : {u : PosZeros | (u.1 : ℝ) ≤ 1}.Finite :=
    ((posZeros_le_finite 1).preimage Subtype.val_injective.injOn).subset fun u hu => ⟨u.2, hu⟩
  have hδ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u : PosZeros, δ ≤ u.1 := by
    by_cases hne : hfin1.toFinset.Nonempty
    · obtain ⟨u0, hu0, hmin⟩ := hfin1.toFinset.exists_min_image (fun u : PosZeros => u.1) hne
      refine ⟨min u0.1 1, lt_min u0.2.1 one_pos, min_le_right _ _, fun u => ?_⟩
      by_cases hu : u.1 ≤ 1
      · exact le_trans (min_le_left _ _) (hmin u (hfin1.mem_toFinset.mpr hu))
      · exact le_trans (min_le_right _ _) (le_of_not_ge hu)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, le_rfl, fun u => ?_⟩
      by_contra hlt
      have hmem : u ∈ hfin1.toFinset := hfin1.mem_toFinset.mpr (le_of_lt (not_le.mp hlt))
      simp [hne] at hmem
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_lb⟩ := hδ
  set Lδ : ℝ := max (Real.log (2 / δ)) 1
  set S_geom : ℝ := ∑' k : ℕ, ((k : ℝ) + 4) / (2 : ℝ) ^ k
  have hS_geom_nn : 0 ≤ S_geom := tsum_nonneg fun k => by positivity
  set C₂ : ℝ := 8 * C₀ * Lδ + 8 * C₀ * S_geom + 1
  refine ⟨C₂, by positivity, fun R hR => ?_⟩
  have hsumm : Summable (fun u : PosZeros =>
      (xiMult u.1 : ℝ) * Real.log (1 + R ^ 2 / (u.1 : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun u => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by
        have hnn : 0 ≤ R ^ 2 / u.1 ^ 2 := by positivity
        linarith)))
      (fun u => ?_) (summable_posZeros_mult_div_sq.mul_left (R ^ 2))
    have hle : Real.log (1 + R ^ 2 / u.1 ^ 2) ≤ R ^ 2 / u.1 ^ 2 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + R ^ 2 / u.1 ^ 2 by positivity)
      linarith
    calc (xiMult u.1 : ℝ) * Real.log (1 + R ^ 2 / u.1 ^ 2)
        ≤ (xiMult u.1 : ℝ) * (R ^ 2 / u.1 ^ 2) :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ = R ^ 2 * ((xiMult u.1 : ℝ) / u.1 ^ 2) := by ring
  refine ⟨hsumm, ?_⟩
  refine hsumm.tsum_le_of_sum_le fun S => ?_
  have hsplit : S = S.filter (fun u => u.1 ≤ R) ∪ S.filter (fun u => ¬ u.1 ≤ R) := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (S.filter (fun u => u.1 ≤ R)) (S.filter (fun u => ¬ u.1 ≤ R)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  rw [hsplit, Finset.sum_union hdisj]
  -- Part 1: u ≤ R
  have hpart1 : ∑ u ∈ S.filter (fun u => u.1 ≤ R),
      (xiMult u.1 : ℝ) * Real.log (1 + R ^ 2 / u.1 ^ 2) ≤
      (8 * C₀ * Lδ) * (R + 2) * (Real.log (R + 4)) ^ 2 := by
    have hlog_u : ∀ u : PosZeros, Real.log (1 + R ^ 2 / u.1 ^ 2) ≤
        4 * Lδ * Real.log (R + 4) := by
      intro u
      have hu_lb : δ ≤ u.1 := hδ_lb u
      have h1 : 1 + R ^ 2 / u.1 ^ 2 ≤ (2 * R / δ) ^ 2 := by
        have hle1 : R ^ 2 / u.1 ^ 2 ≤ R ^ 2 / δ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hδ_pos.le hu_lb 2)
        have hle2 : (1 : ℝ) ≤ R ^ 2 / δ ^ 2 := by
          rw [one_le_div (by positivity)]
          nlinarith
        have hsq : (2 * R / δ) ^ 2 = 4 * (R ^ 2 / δ ^ 2) := by ring
        linarith
      have h2 : Real.log (1 + R ^ 2 / u.1 ^ 2) ≤ 2 * Real.log (2 * R / δ) := by
        have := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at this
        simpa using this
      have h3 : Real.log (2 * R / δ) = Real.log (2 / δ) + Real.log R := by
        rw [show 2 * R / δ = (2 / δ) * R by ring,
          Real.log_mul (by positivity) (by linarith)]
      have hlogR : Real.log R ≤ Real.log (R + 4) := Real.log_le_log (by linarith) (by linarith)
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (R + 4) := by
        exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
      have hL1 : Real.log (2 / δ) ≤ Lδ := le_max_left _ _
      have hL2 : (1 : ℝ) ≤ Lδ := le_max_right _ _
      nlinarith
    calc ∑ u ∈ S.filter (fun u => u.1 ≤ R),
          (xiMult u.1 : ℝ) * Real.log (1 + R ^ 2 / u.1 ^ 2)
        ≤ ∑ u ∈ S.filter (fun u => u.1 ≤ R),
          (xiMult u.1 : ℝ) * (4 * Lδ * Real.log (R + 4)) :=
            Finset.sum_le_sum fun u _ =>
              mul_le_mul_of_nonneg_left (hlog_u u) (Nat.cast_nonneg _)
      _ = (∑ u ∈ S.filter (fun u => u.1 ≤ R), (xiMult u.1 : ℝ)) *
            (4 * Lδ * Real.log (R + 4)) := by rw [Finset.sum_mul]
      _ ≤ (C₀ * (R + 1) * Real.log (R + 4)) * (4 * Lδ * Real.log (R + 4)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by
              have : 0 ≤ Real.log (R + 4) := Real.log_nonneg (by linarith)
              have : 0 ≤ Lδ := le_trans zero_le_one (le_max_right _ _)
              positivity)
            exact posZeros_sum_mult_le hC₀ hR _ fun u hu => (Finset.mem_filter.mp hu).2
      _ = (4 * C₀ * Lδ) * (R + 1) * (Real.log (R + 4)) ^ 2 := by ring
      _ ≤ (8 * C₀ * Lδ) * (R + 2) * (Real.log (R + 4)) ^ 2 := by
            have hL0 : 0 ≤ Lδ := le_trans zero_le_one (le_max_right _ _)
            have hcl : 0 ≤ C₀ * Lδ := mul_nonneg hC₀_pos.le hL0
            have h1 : (4 * C₀ * Lδ) * (R + 1) ≤ (8 * C₀ * Lδ) * (R + 2) := by nlinarith
            exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  -- Part 2: u > R, dyadic shells [2^k * R, 2^(k+1) * R)
  set Sgt := S.filter (fun u => ¬ u.1 ≤ R)
  have hK_ex : ∃ K : ℕ, ∀ u ∈ Sgt, u.1 < (2 : ℝ) ^ K * R := by
    by_cases hne : Sgt.Nonempty
    · obtain ⟨u0, _, hmax⟩ := Sgt.exists_max_image (fun u : PosZeros => u.1) hne
      obtain ⟨K, hK⟩ := exists_nat_gt u0.1
      refine ⟨K, fun u hu => ?_⟩
      have hpow : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
      have h1 : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ K * R := le_mul_of_one_le_right (by positivity) hR
      linarith [hmax u hu]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun u hu => by simp [hne] at hu⟩
  obtain ⟨K, hK⟩ := hK_ex
  let shell (k : ℕ) : Finset PosZeros :=
    Sgt.filter fun u => (2 : ℝ) ^ k * R ≤ u.1 ∧ u.1 < (2 : ℝ) ^ (k + 1) * R
  have hcov : Sgt = (Finset.range K).biUnion shell := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range, shell, Finset.mem_filter]
    constructor
    · intro hu
      have hlo : R ≤ u.1 := le_of_lt (not_le.mp (Finset.mem_filter.mp hu).2)
      have hlt : u.1 < (2 : ℝ) ^ K * R := hK u hu
      have hex : ∀ m : ℕ, u.1 < (2 : ℝ) ^ m * R →
          ∃ k < m, (2 : ℝ) ^ k * R ≤ u.1 ∧ u.1 < (2 : ℝ) ^ (k + 1) * R := by
        intro m hm_lt
        induction m with
        | zero => simp at hm_lt; linarith
        | succ m ih =>
          by_cases hm : u.1 < (2 : ℝ) ^ m * R
          · obtain ⟨k, hk, h2⟩ := ih hm
            exact ⟨k, Nat.lt_succ_of_lt hk, h2⟩
          · exact ⟨m, Nat.lt_succ_self m, not_lt.mp hm, hm_lt⟩
      obtain ⟨k, hk, h2⟩ := hex K hlt
      exact ⟨k, hk, hu, h2⟩
    · rintro ⟨_, _, hu, _⟩; exact hu
  have hpw : (Finset.range K : Set ℕ).PairwiseDisjoint shell := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun u hui huj => ?_
    have hi := (Finset.mem_filter.mp hui).2
    have hj := (Finset.mem_filter.mp huj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (2 : ℝ) ^ (i + 1) * R ≤ (2 : ℝ) ^ j * R :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt))
          (by linarith)
      linarith
    · have : (2 : ℝ) ^ (j + 1) * R ≤ (2 : ℝ) ^ i * R :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt))
          (by linarith)
      linarith
  have hpart2 : ∑ u ∈ Sgt, (xiMult u.1 : ℝ) * Real.log (1 + R ^ 2 / u.1 ^ 2) ≤
      (8 * C₀ * S_geom) * (R + 2) * (Real.log (R + 4)) ^ 2 := by
    rw [hcov, Finset.sum_biUnion hpw]
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (R + 4) :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
    have hsh : ∀ k : ℕ,
        ∑ u ∈ shell k, (xiMult u.1 : ℝ) * Real.log (1 + R ^ 2 / u.1 ^ 2) ≤
          (8 * C₀ * (R + 2) * (Real.log (R + 4)) ^ 2) * (((k : ℝ) + 4) / (2 : ℝ) ^ k) := by
      intro k
      have h1 : ∑ u ∈ shell k, (xiMult u.1 : ℝ) * Real.log (1 + R ^ 2 / u.1 ^ 2) ≤
          (∑ u ∈ shell k, (xiMult u.1 : ℝ)) / ((2 : ℝ) ^ k) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun u hu => ?_
        have hlo : (2 : ℝ) ^ k * R ≤ u.1 := (Finset.mem_filter.mp hu).2.1
        have hle_log : Real.log (1 + R ^ 2 / u.1 ^ 2) ≤ R ^ 2 / u.1 ^ 2 := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + R ^ 2 / u.1 ^ 2 by positivity)]
        have hle_sq : R ^ 2 / u.1 ^ 2 ≤ 1 / ((2 : ℝ) ^ k) ^ 2 := by
          have hu_pos : 0 < u.1 := u.2.1
          rw [div_le_div_iff₀ (sq_pos_of_pos hu_pos) (by positivity), one_mul]
          have : ((2 : ℝ) ^ k * R) ^ 2 ≤ u.1 ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
          nlinarith
        calc (xiMult u.1 : ℝ) * Real.log (1 + R ^ 2 / u.1 ^ 2)
            ≤ (xiMult u.1 : ℝ) * (1 / ((2 : ℝ) ^ k) ^ 2) :=
              mul_le_mul_of_nonneg_left (hle_log.trans hle_sq) (Nat.cast_nonneg _)
          _ = (xiMult u.1 : ℝ) / ((2 : ℝ) ^ k) ^ 2 := by ring
      have hRk : 1 ≤ (2 : ℝ) ^ (k + 1) * R :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR
      have h2 : ∑ u ∈ shell k, (xiMult u.1 : ℝ) ≤
          C₀ * ((2 : ℝ) ^ (k + 1) * R + 1) * Real.log ((2 : ℝ) ^ (k + 1) * R + 4) :=
        posZeros_sum_mult_le hC₀ hRk (shell k) fun u hu => le_of_lt (Finset.mem_filter.mp hu).2.2
      have hlog : Real.log ((2 : ℝ) ^ (k + 1) * R + 4) ≤
          ((k : ℝ) + 4) * Real.log (R + 4) := by
        have hprod : (2 : ℝ) ^ (k + 1) * R + 4 ≤ ((2 : ℝ) ^ (k + 1) + 4) * (R + 4) := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by positivity
          nlinarith
        have hle1 : Real.log ((2 : ℝ) ^ (k + 1) * R + 4) ≤
            Real.log ((2 : ℝ) ^ (k + 1) + 4) + Real.log (R + 4) := by
          calc Real.log ((2 : ℝ) ^ (k + 1) * R + 4)
              ≤ Real.log (((2 : ℝ) ^ (k + 1) + 4) * (R + 4)) :=
                Real.log_le_log (by positivity) hprod
            _ = Real.log ((2 : ℝ) ^ (k + 1) + 4) + Real.log (R + 4) :=
                Real.log_mul (by positivity) (by linarith)
        have hle2 : Real.log ((2 : ℝ) ^ (k + 1) + 4) ≤ (k : ℝ) + 3 := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_two
          have hpow : (2 : ℝ) ^ (k + 1) ≤ Real.exp ((k : ℝ) + 1) := by
            have := pow_le_pow_left₀ (by norm_num) h2e (k + 1)
            rw [← Real.exp_nat_mul] at this
            simpa [Nat.cast_add, Nat.cast_one] using this
          have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
            have := pow_le_pow_left₀ (by norm_num) h2e 2
            rw [← Real.exp_nat_mul] at this
            norm_num at this
            linarith
          have hexp_mul : Real.exp ((k : ℝ) + 3) = Real.exp ((k : ℝ) + 1) * Real.exp 2 := by
            rw [← Real.exp_add]; congr 1; ring
          have h2ek : (2 : ℝ) ≤ Real.exp ((k : ℝ) + 1) := by
            have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
              rw [pow_succ]
              have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              nlinarith
            linarith
          exact (Real.log_le_iff_le_exp (by positivity)).mpr (by nlinarith)
        nlinarith
      have hlin : (2 : ℝ) ^ (k + 1) * R + 1 ≤ 4 * (2 : ℝ) ^ k * (R + 2) := by
        have h1p : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        rw [pow_succ]; nlinarith
      have hlog_sq : Real.log (R + 4) ≤ (Real.log (R + 4)) ^ 2 := by nlinarith
      calc ∑ u ∈ shell k, (xiMult u.1 : ℝ) * Real.log (1 + R ^ 2 / u.1 ^ 2)
          ≤ (C₀ * (4 * (2 : ℝ) ^ k * (R + 2)) * (((k : ℝ) + 4) * Real.log (R + 4))) /
              ((2 : ℝ) ^ k) ^ 2 := by
            refine h1.trans (div_le_div_of_nonneg_right (h2.trans ?_) (by positivity))
            have hlnn : 0 ≤ Real.log ((2 : ℝ) ^ (k + 1) * R + 4) := by
              refine Real.log_nonneg ?_
              have : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * R := by positivity
              linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlin hC₀_pos.le) hlog hlnn (by positivity)
        _ ≤ (8 * C₀ * (R + 2) * (Real.log (R + 4)) ^ 2) * (((k : ℝ) + 4) / (2 : ℝ) ^ k) := by
            have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
            have heq : (C₀ * (4 * (2 : ℝ) ^ k * (R + 2)) * (((k : ℝ) + 4) * Real.log (R + 4))) /
                ((2 : ℝ) ^ k) ^ 2 =
                (4 * C₀ * (R + 2) * Real.log (R + 4)) * (((k : ℝ) + 4) / (2 : ℝ) ^ k) := by
              field_simp [hne]
            rw [heq]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h4 : 4 * C₀ * (R + 2) ≤ 8 * C₀ * (R + 2) := by nlinarith
            exact mul_le_mul h4 hlog_sq (by linarith) (by positivity)
    calc ∑ k ∈ Finset.range K, ∑ u ∈ shell k, (xiMult u.1 : ℝ) * Real.log (1 + R ^ 2 / u.1 ^ 2)
        ≤ ∑ k ∈ Finset.range K,
            (8 * C₀ * (R + 2) * (Real.log (R + 4)) ^ 2) * (((k : ℝ) + 4) / (2 : ℝ) ^ k) :=
          Finset.sum_le_sum fun k _ => hsh k
      _ = (8 * C₀ * (R + 2) * (Real.log (R + 4)) ^ 2) *
            ∑ k ∈ Finset.range K, ((k : ℝ) + 4) / (2 : ℝ) ^ k := by rw [← Finset.mul_sum]
      _ ≤ (8 * C₀ * (R + 2) * (Real.log (R + 4)) ^ 2) * S_geom := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact summable_nat_linear_div_two_pow.sum_le_tsum (Finset.range K)
            (fun k _ => by positivity)
      _ = (8 * C₀ * S_geom) * (R + 2) * (Real.log (R + 4)) ^ 2 := by ring
  dsimp [C₂]
  have hnn : 0 ≤ (R + 2) * (Real.log (R + 4)) ^ 2 := by positivity
  linarith

noncomputable def canonProdTail (R : ℝ) (z : ℂ) : ℂ :=
  ∑' u : {u : PosZeros // R < u.1},
    (xiMult u.1.1 : ℂ) * Complex.log (1 - z ^ 2 / (u.1.1 : ℂ) ^ 2)

noncomputable def canonProdAt (R : ℝ) (z : ℂ) : ℂ :=
  (∏ u ∈ (posZeros_le_finite R).toFinset, (1 - z ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) *
    Complex.exp (canonProdTail R z)

lemma summable_canonProdTail_norm {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) :
    Summable (fun u : {u : PosZeros // R < u.1} =>
      ‖(xiMult u.1.1 : ℂ) * Complex.log (1 - z ^ 2 / (u.1.1 : ℂ) ^ 2)‖) := by
  have hRpos : 0 < R := lt_of_le_of_lt (norm_nonneg z) hz
  -- For ‖z‖ < R < u, ‖-z^2/u^2‖ ≤ (‖z‖/R)^2 < 1!
  set q : ℝ := (‖z‖ / R) ^ 2
  have hq_lt1 : q < 1 := by
    have h0 : 0 ≤ ‖z‖ / R := by positivity
    have h1 : ‖z‖ / R < 1 := (div_lt_one hRpos).mpr hz
    dsimp [q]; nlinarith
  have hsub_summ : Summable (fun u : {u : PosZeros // R < u.1} =>
      (xiMult u.1.1 : ℝ) / (u.1.1 : ℝ) ^ 2) :=
    summable_posZeros_mult_div_sq.comp_injective Subtype.val_injective
  set M := ‖z‖ ^ 2 * ((1 - q)⁻¹ / 2 + 1)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_) (hsub_summ.mul_left M)
  have hu_pos : 0 < u.1.1 := u.1.2.1
  have hw_norm : ‖-(z ^ 2 / (u.1.1 : ℂ) ^ 2)‖ = ‖z‖ ^ 2 / u.1.1 ^ 2 := by
    rw [norm_neg, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
  have hw_le_q : ‖-(z ^ 2 / (u.1.1 : ℂ) ^ 2)‖ ≤ q := by
    rw [hw_norm]
    dsimp [q]
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hRpos.le u.2.le 2)
  have hw_lt1 : ‖-(z ^ 2 / (u.1.1 : ℂ) ^ 2)‖ < 1 := lt_of_le_of_lt hw_le_q hq_lt1
  have hlog_le := Complex.norm_log_one_add_le hw_lt1
  have h1sub : (1 - ‖-(z ^ 2 / (u.1.1 : ℂ) ^ 2)‖)⁻¹ ≤ (1 - q)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith)
  have hlog2 : ‖Complex.log (1 - z ^ 2 / (u.1.1 : ℂ) ^ 2)‖ ≤
      ((1 - q)⁻¹ / 2 + 1) * (‖z‖ ^ 2 / u.1.1 ^ 2) := by
    rw [show (1 : ℂ) - z ^ 2 / (u.1.1 : ℂ) ^ 2 = 1 + -(z ^ 2 / (u.1.1 : ℂ) ^ 2) by ring]
    have hsq : ‖-(z ^ 2 / (u.1.1 : ℂ) ^ 2)‖ ^ 2 ≤ ‖-(z ^ 2 / (u.1.1 : ℂ) ^ 2)‖ := by
      nlinarith [norm_nonneg (-(z ^ 2 / (u.1.1 : ℂ) ^ 2))]
    have hstep1 : ‖-(z ^ 2 / (u.1.1 : ℂ) ^ 2)‖ ^ 2 * (1 - ‖-(z ^ 2 / (u.1.1 : ℂ) ^ 2)‖)⁻¹ / 2 ≤
        ‖-(z ^ 2 / (u.1.1 : ℂ) ^ 2)‖ * (1 - q)⁻¹ / 2 := by
      have := mul_le_mul hsq h1sub (inv_nonneg.mpr (by linarith)) (norm_nonneg _)
      linarith
    rw [hw_norm] at hstep1 hlog_le
    linarith
  rw [norm_mul, Complex.norm_natCast]
  calc (xiMult u.1.1 : ℝ) * ‖Complex.log (1 - z ^ 2 / (u.1.1 : ℂ) ^ 2)‖
      ≤ (xiMult u.1.1 : ℝ) * (((1 - q)⁻¹ / 2 + 1) * (‖z‖ ^ 2 / u.1.1 ^ 2)) :=
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    _ = M * ((xiMult u.1.1 : ℝ) / u.1.1 ^ 2) := by dsimp [M]; ring

lemma canonProdAt_eq_of_le {R₁ R₂ : ℝ} {z : ℂ} (h1 : ‖z‖ < R₁) (h12 : R₁ ≤ R₂) :
    canonProdAt R₁ z = canonProdAt R₂ z := by
  have h2 : ‖z‖ < R₂ := lt_of_lt_of_le h1 h12
  let f : PosZeros → ℂ := fun u => (xiMult u.1 : ℂ) * Complex.log (1 - z ^ 2 / (u.1 : ℂ) ^ 2)
  have hsumm1 : Summable (fun u : {u : PosZeros // R₁ < u.1} => f u.1) :=
    (summable_canonProdTail_norm h1).of_norm
  have hsumm2 : Summable (fun u : {u : PosZeros // R₂ < u.1} => f u.1) :=
    (summable_canonProdTail_norm h2).of_norm
  -- Split {u | R₁ < u} into finite mid = {u | R₁ < u ≤ R₂} and tail = {u | R₂ < u}
  have hmid_fin : {u : PosZeros | R₁ < u.1 ∧ u.1 ≤ R₂}.Finite :=
    ((posZeros_le_finite R₂).preimage Subtype.val_injective.injOn).subset fun u hu => ⟨u.2, hu.2⟩
  -- Rewrite canonProdTail R₁ z as sum over mid + canonProdTail R₂ z
  let g1 : PosZeros → ℂ := Set.indicator {u : PosZeros | R₁ < u.1} f
  let g2 : PosZeros → ℂ := Set.indicator {u : PosZeros | R₂ < u.1} f
  let gm : PosZeros → ℂ := Set.indicator {u : PosZeros | R₁ < u.1 ∧ u.1 ≤ R₂} f
  have hg1_summ : Summable g1 := summable_subtype_iff_indicator.mp hsumm1
  have hg2_summ : Summable g2 := summable_subtype_iff_indicator.mp hsumm2
  have hgm_summ : Summable gm := by
    refine summable_of_ne_finset_zero (s := hmid_fin.toFinset) fun u hu => ?_
    have hnot : ¬ (R₁ < u.1 ∧ u.1 ≤ R₂) := by simpa [Set.Finite.mem_toFinset] using hu
    simp [gm, Set.indicator_of_notMem, hnot]
  have hsplit_fun : g1 = fun u => gm u + g2 u := by
    ext u
    by_cases hR1 : R₁ < u.1 <;> by_cases hR2 : R₂ < u.1
    · simp [g1, g2, gm, hR1, hR2, not_le.mpr hR2]
    · simp [g1, g2, gm, hR1, hR2, le_of_not_gt hR2]
    · exact absurd (lt_of_le_of_lt h12 hR2) hR1
    · simp [g1, g2, gm, hR1, hR2]
  have htail_eq : canonProdTail R₁ z = (∑ u ∈ hmid_fin.toFinset, f u) + canonProdTail R₂ z := by
    have ht1 : canonProdTail R₁ z = ∑' u : PosZeros, g1 u := by
      unfold canonProdTail
      exact tsum_subtype {u : PosZeros | R₁ < u.1} f
    have ht2 : canonProdTail R₂ z = ∑' u : PosZeros, g2 u := by
      unfold canonProdTail
      exact tsum_subtype {u : PosZeros | R₂ < u.1} f
    have htm : ∑' u : PosZeros, gm u = ∑ u ∈ hmid_fin.toFinset, f u := by
      rw [tsum_eq_sum (s := hmid_fin.toFinset)]
      · refine Finset.sum_congr rfl fun u hu => ?_
        have hmem : u ∈ {u : PosZeros | R₁ < u.1 ∧ u.1 ≤ R₂} := hmid_fin.mem_toFinset.mp hu
        exact Set.indicator_of_mem hmem f
      · intro u hu
        have hnot : u ∉ {u : PosZeros | R₁ < u.1 ∧ u.1 ≤ R₂} := by
          simpa [Set.Finite.mem_toFinset] using hu
        exact Set.indicator_of_notMem hnot f
    rw [ht1, ht2, hsplit_fun, hgm_summ.tsum_add hg2_summ, htm]
  unfold canonProdAt
  rw [htail_eq, Complex.exp_add, Complex.exp_sum, ← mul_assoc]
  congr 1
  -- Show (∏_{u ≤ R₁} ...) * (∏_{R₁ < u ≤ R₂} exp(f u)) = ∏_{u ≤ R₂} ...
  have hexp_mid : ∏ u ∈ hmid_fin.toFinset, Complex.exp (f u) =
      ∏ u ∈ hmid_fin.toFinset, (1 - z ^ 2 / (u.1 : ℂ) ^ 2) ^ xiMult u.1 := by
    refine Finset.prod_congr rfl fun u hu => ?_
    have hu1 : R₁ < u.1 := (hmid_fin.mem_toFinset.mp hu).1
    have hne0 : 1 - z ^ 2 / (u.1 : ℂ) ^ 2 ≠ 0 := by
      intro h0
      have hsq : z ^ 2 / (u.1 : ℂ) ^ 2 = 1 := by linear_combination -h0
      have hn : ‖z ^ 2 / (u.1 : ℂ) ^ 2‖ = 1 := by rw [hsq, norm_one]
      rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg u.2.1.le] at hn
      have hlt : ‖z‖ ^ 2 < u.1 ^ 2 :=
        pow_lt_pow_left₀ (lt_trans h1 hu1) (norm_nonneg z) two_ne_zero
      have hdiv_lt : ‖z‖ ^ 2 / u.1 ^ 2 < 1 := (div_lt_one (sq_pos_of_pos u.2.1)).mpr hlt
      linarith
    dsimp [f]
    rw [Complex.exp_nat_mul, Complex.exp_log hne0]
  rw [hexp_mid]
  -- Match the Finset products over ℝ
  let S1 := (posZeros_le_finite R₁).toFinset
  let S2 := (posZeros_le_finite R₂).toFinset
  have hsub : S1 ⊆ S2 := by
    intro x hx
    simp only [S1, S2, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hx.1, hx.2.trans h12⟩
  have hmid_img : hmid_fin.toFinset.image Subtype.val = S2 \ S1 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_sdiff, S1, S2, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨h1u, h2u⟩, rfl⟩
      exact ⟨⟨u.2, h2u⟩, fun h => not_lt.mpr h.2 h1u⟩
    · rintro ⟨⟨hxP, hx2⟩, hnot⟩
      refine ⟨⟨x, hxP⟩, ⟨?_, hx2⟩, rfl⟩
      by_contra hle
      exact hnot ⟨hxP, le_of_not_gt hle⟩
  rw [← Finset.prod_image (f := fun x : ℝ => (1 - z ^ 2 / (x : ℂ) ^ 2) ^ xiMult x)
    (fun _ _ _ _ h => Subtype.ext h), hmid_img, mul_comm, Finset.prod_sdiff hsub]

noncomputable def canonProd (z : ℂ) : ℂ := canonProdAt (2 * ‖z‖ + 2) z

lemma canonProd_eq_canonProdAt {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) :
    canonProd z = canonProdAt R z := by
  unfold canonProd
  rcases le_total R (2 * ‖z‖ + 2) with hle | hle
  · exact (canonProdAt_eq_of_le hz hle).symm
  · exact canonProdAt_eq_of_le (by linarith [norm_nonneg z]) hle

lemma canonProd_zero : canonProd 0 = 1 := by
  have h0 : canonProd 0 = canonProdAt 1 0 := canonProd_eq_canonProdAt (by simp)
  rw [h0]
  unfold canonProdAt canonProdTail
  simp

lemma canonProd_even (z : ℂ) : canonProd (-z) = canonProd z := by
  have h1 : canonProd (-z) = canonProdAt (2 * ‖z‖ + 2) (-z) :=
    canonProd_eq_canonProdAt (by rw [norm_neg]; linarith [norm_nonneg z])
  rw [h1]
  unfold canonProd canonProdAt canonProdTail
  simp

lemma canonProdTail_differentiableOn {R : ℝ} (_hR : 0 < R) :
    DifferentiableOn ℂ (canonProdTail R) (ball 0 (R / 2)) := by
  have hsub_summ : Summable (fun u : {u : PosZeros // R < u.1} =>
      (3 / 2 : ℝ) * (R / 2) ^ 2 * ((xiMult u.1.1 : ℝ) / (u.1.1 : ℝ) ^ 2)) :=
    (summable_posZeros_mult_div_sq.comp_injective Subtype.val_injective).mul_left _
  refine differentiableOn_tsum_of_summable_norm hsub_summ
    (fun u => ?_) isOpen_ball (fun u w hw => ?_)
  · intro w hw
    have hw_lt : ‖w‖ < R / 2 := by simpa [mem_ball_zero_iff] using hw
    have hw_sq : ‖w ^ 2 / (u.1.1 : ℂ) ^ 2‖ ≤ 1 / 4 := by
      rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg u.1.2.1.le]
      have h1 : ‖w‖ < u.1.1 / 2 := by linarith [u.2]
      have h2 : ‖w‖ ^ 2 ≤ (u.1.1 / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg w) h1.le 2
      rw [div_le_iff₀ (sq_pos_of_pos u.1.2.1)]
      nlinarith
    have hslit : 1 - w ^ 2 / (u.1.1 : ℂ) ^ 2 ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      have hre : (w ^ 2 / (u.1.1 : ℂ) ^ 2).re ≤ 1 / 4 :=
        (Complex.re_le_norm _).trans hw_sq
      simp; linarith
    have hd1 : DifferentiableAt ℂ (fun z : ℂ => 1 - z ^ 2 / (u.1.1 : ℂ) ^ 2) w := by fun_prop
    exact ((hd1.clog hslit).const_mul _).differentiableWithinAt
  · have hw_lt : ‖w‖ < R / 2 := by simpa [mem_ball_zero_iff] using hw
    have hw_le : ‖-(w ^ 2 / (u.1.1 : ℂ) ^ 2)‖ ≤ 1 / 2 := by
      rw [norm_neg, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg u.1.2.1.le]
      have h1 : ‖w‖ ≤ u.1.1 / 2 := by linarith [u.2]
      have h2 : ‖w‖ ^ 2 ≤ (u.1.1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) h1 2
      rw [div_le_iff₀ (sq_pos_of_pos u.1.2.1)]
      nlinarith
    have hlog := Complex.norm_log_one_add_half_le_self hw_le
    rw [norm_mul, Complex.norm_natCast,
      show (1 : ℂ) - w ^ 2 / (u.1.1 : ℂ) ^ 2 = 1 + -(w ^ 2 / (u.1.1 : ℂ) ^ 2) by ring]
    have hwn : ‖-(w ^ 2 / (u.1.1 : ℂ) ^ 2)‖ ≤ (R / 2) ^ 2 / u.1.1 ^ 2 := by
      rw [norm_neg, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg u.1.2.1.le]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw_lt.le 2) (by positivity)
    calc (xiMult u.1.1 : ℝ) * ‖Complex.log (1 + -(w ^ 2 / (u.1.1 : ℂ) ^ 2))‖
        ≤ (xiMult u.1.1 : ℝ) * ((3 / 2 : ℝ) * ((R / 2) ^ 2 / u.1.1 ^ 2)) :=
          mul_le_mul_of_nonneg_left (hlog.trans (mul_le_mul_of_nonneg_left hwn (by norm_num)))
            (Nat.cast_nonneg _)
      _ = (3 / 2 : ℝ) * (R / 2) ^ 2 * ((xiMult u.1.1 : ℝ) / u.1.1 ^ 2) := by ring

lemma canonProd_differentiable : Differentiable ℂ canonProd := by
  intro z
  set R : ℝ := 2 * ‖z‖ + 2
  have hR : 0 < R := by positivity
  have hz : z ∈ ball (0 : ℂ) (R / 2) := by
    rw [mem_ball_zero_iff]; dsimp [R]; linarith
  have heq : canonProd =ᶠ[𝓝 z] canonProdAt R := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact canonProd_eq_canonProdAt (lt_trans (mem_ball_zero_iff.mp hw) (by linarith))
  have hd_tail : DifferentiableAt ℂ (canonProdTail R) z :=
    (canonProdTail_differentiableOn hR).differentiableAt (isOpen_ball.mem_nhds hz)
  have hd_fin : DifferentiableAt ℂ
      (fun w : ℂ => ∏ u ∈ (posZeros_le_finite R).toFinset,
        (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) z := by
    fun_prop
  exact (hd_fin.mul hd_tail.cexp).congr_of_eventuallyEq heq

lemma canonProd_analyticOnNhd : AnalyticOnNhd ℂ canonProd Set.univ :=
  analyticOnNhd_univ_iff_differentiable.mpr canonProd_differentiable

lemma canonProd_analyticAt (z : ℂ) : AnalyticAt ℂ canonProd z :=
  canonProd_analyticOnNhd z (Set.mem_univ z)

lemma canonProd_analyticOrderAt_eq (hRH : RiemannHypothesis) (z : ℂ) :
    analyticOrderAt canonProd z = analyticOrderAt Xi z := by
  set R : ℝ := 2 * ‖z‖ + 2
  have hR : 0 < R := by positivity
  have hz : z ∈ ball (0 : ℂ) (R / 2) := by rw [mem_ball_zero_iff]; dsimp [R]; linarith
  have heq : canonProd =ᶠ[𝓝 z] canonProdAt R := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact canonProd_eq_canonProdAt (lt_trans (mem_ball_zero_iff.mp hw) (by linarith))
  rw [analyticOrderAt_congr heq]
  -- Compute analyticOrderAt of canonProdAt R at z
  let S := (posZeros_le_finite R).toFinset
  have htail_an : AnalyticAt ℂ (fun w => Complex.exp (canonProdTail R w)) z :=
    ((canonProdTail_differentiableOn hR).cexp.analyticOnNhd isOpen_ball) z hz
  have hfin_an : AnalyticAt ℂ (fun w => ∏ u ∈ S, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) z := by
    have : Differentiable ℂ (fun w : ℂ => ∏ u ∈ S, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) := by
      fun_prop
    exact (analyticOnNhd_univ_iff_differentiable.mpr this) z (Set.mem_univ z)
  have hord_mul : analyticOrderAt (canonProdAt R) z =
      analyticOrderAt (fun w => ∏ u ∈ S, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) z := by
    unfold canonProdAt
    change analyticOrderAt ((fun w => ∏ u ∈ S, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) •
      (fun w => Complex.exp (canonProdTail R w))) z = _
    rw [analyticOrderAt_smul hfin_an htail_an]
    have h0 : analyticOrderAt (fun w => Complex.exp (canonProdTail R w)) z = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr (Complex.exp_ne_zero _))
    rw [h0, add_zero]
  rw [hord_mul]
  -- Compute order of each factor (1 - w^2/u^2)^(xiMult u) at z via explicit local factorization
  have hord_prod : ∀ T : Finset ℝ, (∀ u ∈ T, 0 < u) →
      analyticOrderAt (fun w : ℂ => ∏ u ∈ T, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) z =
        ∑ u ∈ T, if z = (u : ℂ) ∨ z = -(u : ℂ) then (xiMult u : ℕ∞) else 0 := by
    intro T hT
    induction T using Finset.induction with
    | empty =>
      simp [analyticOrderAt_eq_zero]
    | @insert a T ha ih =>
      have ha_pos : 0 < a := hT a (Finset.mem_insert_self a T)
      have hT_pos : ∀ u ∈ T, 0 < u := fun u hu => hT u (Finset.mem_insert_of_mem hu)
      have hfac_eq : (fun w : ℂ => ∏ u ∈ insert a T, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) =
          (fun w : ℂ => (1 - w ^ 2 / (a : ℂ) ^ 2) ^ xiMult a) •
          (fun w : ℂ => ∏ u ∈ T, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) := by
        ext w; simp [Finset.prod_insert ha]
      rw [hfac_eq, analyticOrderAt_smul
        ((analyticOnNhd_univ_iff_differentiable.mpr (by fun_prop)) z (Set.mem_univ z))
        ((analyticOnNhd_univ_iff_differentiable.mpr (by fun_prop)) z (Set.mem_univ z)),
        ih hT_pos, Finset.sum_insert ha]
      congr 1
      have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
      by_cases hza : z = (a : ℂ)
      · subst hza
        simp only [true_or, ↓reduceIte]
        rw [(analyticOnNhd_univ_iff_differentiable.mpr (by fun_prop) (a : ℂ)
          (Set.mem_univ _)).analyticOrderAt_eq_natCast]
        refine ⟨fun w => (-(w + (a : ℂ)) / (a : ℂ) ^ 2) ^ xiMult a,
          (analyticOnNhd_univ_iff_differentiable.mpr (by fun_prop))
            (a : ℂ) (Set.mem_univ _), ?_, ?_⟩
        · have h2a : (a : ℂ) + (a : ℂ) ≠ 0 := by
            have : (a : ℂ) + (a : ℂ) = (2 : ℂ) * (a : ℂ) := by ring
            rw [this]; exact mul_ne_zero two_ne_zero ha_ne
          exact pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr h2a) (pow_ne_zero 2 ha_ne))
        · refine Eventually.of_forall fun w => ?_
          simp only [smul_eq_mul, ← mul_pow]
          congr 1; field_simp [ha_ne]; ring
      · by_cases hzna : z = -(a : ℂ)
        · subst hzna
          simp only [or_true, ↓reduceIte]
          rw [(analyticOnNhd_univ_iff_differentiable.mpr (by fun_prop) (-(a : ℂ))
            (Set.mem_univ _)).analyticOrderAt_eq_natCast]
          refine ⟨fun w => (-((w - (a : ℂ)) / (a : ℂ) ^ 2)) ^ xiMult a,
            (analyticOnNhd_univ_iff_differentiable.mpr (by fun_prop)) (-(a : ℂ)) (Set.mem_univ _),
            ?_, ?_⟩
          · have h2a : -(a : ℂ) - (a : ℂ) ≠ 0 := by
              have : -(a : ℂ) - (a : ℂ) = -(2 : ℂ) * (a : ℂ) := by ring
              rw [this]; exact mul_ne_zero (neg_ne_zero.mpr two_ne_zero) ha_ne
            exact pow_ne_zero _ (neg_ne_zero.mpr (div_ne_zero h2a (pow_ne_zero 2 ha_ne)))
          · refine Eventually.of_forall fun w => ?_
            simp only [smul_eq_mul, ← mul_pow]
            congr 1; field_simp [ha_ne]; ring
        · simp only [hza, hzna, or_self, ↓reduceIte]
          rw [analyticOrderAt_eq_zero]
          refine Or.inr (pow_ne_zero _ ?_)
          intro h0
          have hsq : z ^ 2 = (a : ℂ) ^ 2 := by
            have : z ^ 2 / (a : ℂ) ^ 2 = 1 := by linear_combination -h0
            rw [div_eq_one_iff_eq (pow_ne_zero 2 ha_ne)] at this
            exact this
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
          · exact hza h
          · exact hzna h
  rw [hord_prod S (fun u hu => (Set.Finite.mem_toFinset _ |>.mp hu).1.1)]
  by_cases hXiz : Xi z = 0
  · have hzim : z.im = 0 := Xi_zero_im_eq_zero hRH hXiz
    have hzx : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
    have hzre_ne : z.re ≠ 0 := by
      intro h0
      rw [hzx, h0, Complex.ofReal_zero] at hXiz
      exact Xi_zero_ne_zero hXiz
    have hmem_abs : |z.re| ∈ S := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨⟨abs_pos.mpr hzre_ne, ?_⟩, ?_⟩
      · rcases le_or_gt 0 z.re with hge | hlt
        · rw [abs_of_nonneg hge, ← hzx]; exact hXiz
        · rw [abs_of_neg hlt, Complex.ofReal_neg, Xi_even, ← hzx]; exact hXiz
      · have hnorm : ‖z‖ = |z.re| := by
          conv_lhs => rw [hzx]
          rw [Complex.norm_real, Real.norm_eq_abs]
        dsimp [R]; linarith [abs_nonneg z.re]
    rw [Finset.sum_eq_single |z.re|]
    · have hcond : z = ((|z.re| : ℝ) : ℂ) ∨ z = -((|z.re| : ℝ) : ℂ) := by
        rcases le_or_gt 0 z.re with hge | hlt
        · left; rw [abs_of_nonneg hge, ← hzx]
        · right; rw [abs_of_neg hlt, Complex.ofReal_neg, neg_neg, ← hzx]
      simp only [hcond, ↓reduceIte]
      have hmult_eq : xiMult |z.re| = analyticOrderNatAt Xi z := by
        unfold xiMult
        rcases le_or_gt 0 z.re with hge | hlt
        · rw [abs_of_nonneg hge, ← hzx]
        · rw [abs_of_neg hlt, Complex.ofReal_neg, analyticOrderNatAt_Xi_neg, ← hzx]
      rw [hmult_eq]
      exact ENat.natCast_toNat (Xi_analyticOrderAt_ne_top z)
    · intro u hu hne
      have : ¬ (z = (u : ℂ) ∨ z = -(u : ℂ)) := by
        have hu_pos : 0 < u := (Set.Finite.mem_toFinset _ |>.mp hu).1.1
        rintro (h | h)
        · apply hne; rw [h, Complex.ofReal_re, abs_of_pos hu_pos]
        · apply hne; rw [h, Complex.neg_re, Complex.ofReal_re, abs_neg, abs_of_pos hu_pos]
      simp [this]
    · intro hnot; exact absurd hmem_abs hnot
  · have hord0 : analyticOrderAt Xi z = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hXiz)
    rw [hord0]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hu_zero : Xi (u : ℂ) = 0 := (Set.Finite.mem_toFinset _ |>.mp hu).1.2
    have hnot : ¬ (z = (u : ℂ) ∨ z = -(u : ℂ)) := by
      rintro (rfl | rfl)
      · exact hXiz hu_zero
      · rw [Xi_even] at hXiz; exact hXiz hu_zero
    simp [hnot]

lemma canonProd_eq_zero_iff (hRH : RiemannHypothesis) (z : ℂ) :
    canonProd z = 0 ↔ Xi z = 0 := by
  have hord := canonProd_analyticOrderAt_eq hRH z
  constructor
  · intro h0
    have hne0 : analyticOrderAt canonProd z ≠ 0 :=
      analyticOrderAt_ne_zero.mpr ⟨canonProd_analyticAt z, h0⟩
    rw [hord] at hne0
    exact apply_eq_zero_of_analyticOrderAt_ne_zero hne0
  · intro h0
    have hne0 : analyticOrderAt Xi z ≠ 0 :=
      analyticOrderAt_ne_zero.mpr ⟨Xi_analyticAt z, h0⟩
    rw [← hord] at hne0
    exact apply_eq_zero_of_analyticOrderAt_ne_zero hne0

lemma canonProd_log_norm_le :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ z : ℂ,
      Real.log ‖canonProd z‖ ≤ C₂ * (‖z‖ + 2) * (Real.log (‖z‖ + 4)) ^ 2 := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := posZeros_log_bound
  refine ⟨8 * C₂, by positivity, fun z => ?_⟩
  set R : ℝ := 2 * ‖z‖ + 2
  by_cases hcz : canonProd z = 0
  · rw [hcz, norm_zero, Real.log_zero]
    positivity
  · have hlog_eq : Real.log ‖canonProd z‖ ≤
        ∑' u : PosZeros, (xiMult u.1 : ℝ) * Real.log (1 + (max ‖z‖ 1) ^ 2 / (u.1 : ℝ) ^ 2) := by
      have hcp : canonProd z = canonProdAt R z := rfl
      rw [hcp]
      unfold canonProdAt
      have hfin_ne : ∏ u ∈ (posZeros_le_finite R).toFinset,
          (1 - z ^ 2 / (u : ℂ) ^ 2) ^ xiMult u ≠ 0 := by
        intro h0
        apply hcz
        rw [hcp]; unfold canonProdAt; rw [h0, zero_mul]
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hfin_ne)
        (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)), Complex.norm_exp, Real.log_exp]
      have h1 : Real.log ‖∏ u ∈ (posZeros_le_finite R).toFinset,
          (1 - z ^ 2 / (u : ℂ) ^ 2) ^ xiMult u‖ ≤
          ∑ u ∈ (posZeros_le_finite R).toFinset,
            (xiMult u : ℝ) * Real.log (1 + (max ‖z‖ 1) ^ 2 / u ^ 2) := by
        rw [norm_prod, Real.log_prod (fun u hu => ?_)]
        · refine Finset.sum_le_sum fun u hu => ?_
          rw [norm_pow, Real.log_pow]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hne_u : 1 - z ^ 2 / (u : ℂ) ^ 2 ≠ 0 := by
            intro h0
            apply hfin_ne
            refine Finset.prod_eq_zero hu ?_
            have hpos_m : 0 < xiMult u :=
              (xiMult_pos_iff u).mpr (Set.Finite.mem_toFinset _ |>.mp hu).1.2
            rw [h0, zero_pow (Nat.pos_iff_ne_zero.mp hpos_m)]
          refine Real.log_le_log (norm_pos_iff.mpr hne_u) ?_
          have hu_pos : 0 < u := (Set.Finite.mem_toFinset _ |>.mp hu).1.1
          calc ‖1 - z ^ 2 / (u : ℂ) ^ 2‖
              ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (u : ℂ) ^ 2‖ := norm_sub_le _ _
            _ = 1 + ‖z‖ ^ 2 / u ^ 2 := by
                rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real,
                  Real.norm_of_nonneg hu_pos.le]
            _ ≤ 1 + (max ‖z‖ 1) ^ 2 / u ^ 2 := by gcongr; exact le_max_left _ _
        · intro h0
          apply hfin_ne
          exact Finset.prod_eq_zero hu (norm_eq_zero.mp h0)
      have hsumm_tail := (summable_canonProdTail_norm (R := R) (z := z)
        (by dsimp [R]; linarith [norm_nonneg z])).of_norm
      have h2 : (canonProdTail R z).re ≤
          ∑' u : {u : PosZeros // R < u.1},
            (xiMult u.1.1 : ℝ) * Real.log (1 + (max ‖z‖ 1) ^ 2 / u.1.1 ^ 2) := by
        unfold canonProdTail
        rw [Complex.re_tsum hsumm_tail]
        have hsumm_re : Summable (fun u : {u : PosZeros // R < u.1} =>
            ((xiMult u.1.1 : ℂ) * Complex.log (1 - z ^ 2 / (u.1.1 : ℂ) ^ 2)).re) :=
          Complex.reCLM.summable hsumm_tail
        have hsumm_rhs : Summable (fun u : {u : PosZeros // R < u.1} =>
            (xiMult u.1.1 : ℝ) * Real.log (1 + (max ‖z‖ 1) ^ 2 / u.1.1 ^ 2)) :=
          (hC₂ (max ‖z‖ 1) (le_max_right _ _)).1.comp_injective Subtype.val_injective
        refine hsumm_re.tsum_le_tsum (fun u => ?_) hsumm_rhs
        rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
          Complex.log_re]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hne_u : 1 - z ^ 2 / (u.1.1 : ℂ) ^ 2 ≠ 0 := by
          intro h0
          have hsq : z ^ 2 / (u.1.1 : ℂ) ^ 2 = 1 := by linear_combination -h0
          have hn : ‖z ^ 2 / (u.1.1 : ℂ) ^ 2‖ = 1 := by rw [hsq, norm_one]
          rw [norm_div, norm_pow, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg u.1.2.1.le] at hn
          have hlt : ‖z‖ < u.1.1 := lt_trans (by dsimp [R]; linarith [norm_nonneg z]) u.2
          have hlt2 : ‖z‖ ^ 2 < u.1.1 ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg z) two_ne_zero
          have := (div_lt_one (sq_pos_of_pos u.1.2.1)).mpr hlt2
          linarith
        refine Real.log_le_log (norm_pos_iff.mpr hne_u) ?_
        calc ‖1 - z ^ 2 / (u.1.1 : ℂ) ^ 2‖
            ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (u.1.1 : ℂ) ^ 2‖ := norm_sub_le _ _
          _ = 1 + ‖z‖ ^ 2 / u.1.1 ^ 2 := by
              rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg u.1.2.1.le]
          _ ≤ 1 + (max ‖z‖ 1) ^ 2 / u.1.1 ^ 2 := by gcongr; exact le_max_left _ _
      let F : PosZeros → ℝ := fun u =>
        (xiMult u.1 : ℝ) * Real.log (1 + (max ‖z‖ 1) ^ 2 / u.1 ^ 2)
      have hF_summ : Summable F := (hC₂ (max ‖z‖ 1) (le_max_right _ _)).1
      have hfin_le_sub : {u : PosZeros | u.1 ≤ R}.Finite :=
        ((posZeros_le_finite R).preimage Subtype.val_injective.injOn).subset fun u hu => ⟨u.2, hu⟩
      have h1_eq : ∑ u ∈ (posZeros_le_finite R).toFinset,
          (xiMult u : ℝ) * Real.log (1 + (max ‖z‖ 1) ^ 2 / u ^ 2) =
          ∑ u ∈ hfin_le_sub.toFinset, F u := by
        symm
        rw [← Finset.sum_image (f := fun x : ℝ =>
            (xiMult x : ℝ) * Real.log (1 + (max ‖z‖ 1) ^ 2 / x ^ 2))
          (fun _ _ _ _ h => Subtype.ext h)]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x
        simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun ⟨u, hu, hux⟩ => hux ▸ ⟨u.2, hu⟩, fun ⟨hxP, hxR⟩ => ⟨⟨x, hxP⟩, hxR, rfl⟩⟩
      have hcomb : (∑ u ∈ hfin_le_sub.toFinset, F u) +
          ∑' u : {u : PosZeros // R < u.1}, F u.1 = ∑' u : PosZeros, F u := by
        let G1 : PosZeros → ℝ := Set.indicator {u : PosZeros | u.1 ≤ R} F
        let G2 : PosZeros → ℝ := Set.indicator {u : PosZeros | R < u.1} F
        have hG1 : Summable G1 :=
          summable_of_ne_finset_zero (s := hfin_le_sub.toFinset) fun u hu => by
            have hnot : u ∉ {u : PosZeros | u.1 ≤ R} := by simpa [Set.Finite.mem_toFinset] using hu
            exact Set.indicator_of_notMem hnot F
        have hG2 : Summable G2 :=
          summable_subtype_iff_indicator.mp (hF_summ.comp_injective Subtype.val_injective)
        have hFG : F = fun u => G1 u + G2 u := by
          ext u
          by_cases h : u.1 ≤ R
          · simp [G1, G2, h, not_lt.mpr h]
          · simp [G1, G2, h, lt_of_not_ge h]
        have hts1 : ∑' u : PosZeros, G1 u = ∑ u ∈ hfin_le_sub.toFinset, F u := by
          rw [tsum_eq_sum (s := hfin_le_sub.toFinset)]
          · exact Finset.sum_congr rfl fun u hu =>
              Set.indicator_of_mem (hfin_le_sub.mem_toFinset.mp hu) F
          · intro u hu
            have hnot : u ∉ {u : PosZeros | u.1 ≤ R} := by simpa [Set.Finite.mem_toFinset] using hu
            exact Set.indicator_of_notMem hnot F
        have hts2 : ∑' u : PosZeros, G2 u = ∑' u : {u : PosZeros // R < u.1}, F u.1 := by
          exact (tsum_subtype {u : PosZeros | R < u.1} F).symm
        conv_rhs => rw [hFG]
        rw [hG1.tsum_add hG2, hts1, hts2]
      linarith
    have hb := (hC₂ (max ‖z‖ 1) (le_max_right _ _)).2
    have hlin : max ‖z‖ 1 + 2 ≤ 2 * (‖z‖ + 2) := by
      have : max ‖z‖ 1 ≤ ‖z‖ + 1 := max_le (by linarith) (by linarith [norm_nonneg z])
      linarith [norm_nonneg z]
    have hlog_sq : (Real.log (max ‖z‖ 1 + 4)) ^ 2 ≤ 4 * (Real.log (‖z‖ + 4)) ^ 2 := by
      have hle_sq : max ‖z‖ 1 + 4 ≤ (‖z‖ + 4) ^ 2 := by
        have : max ‖z‖ 1 ≤ ‖z‖ + 1 := max_le (by linarith) (by linarith [norm_nonneg z])
        nlinarith [norm_nonneg z]
      have hlog1 : Real.log (max ‖z‖ 1 + 4) ≤ 2 * Real.log (‖z‖ + 4) := by
        have := Real.log_le_log (by positivity) hle_sq
        rw [Real.log_pow] at this
        simpa using this
      have hnn : 0 ≤ Real.log (max ‖z‖ 1 + 4) :=
        Real.log_nonneg (by linarith [le_max_right ‖z‖ 1])
      nlinarith
    calc Real.log ‖canonProd z‖
        ≤ C₂ * (max ‖z‖ 1 + 2) * (Real.log (max ‖z‖ 1 + 4)) ^ 2 := hlog_eq.trans hb
      _ ≤ C₂ * (2 * (‖z‖ + 2)) * (4 * (Real.log (‖z‖ + 4)) ^ 2) := by
          have hnn1 : 0 ≤ (Real.log (max ‖z‖ 1 + 4)) ^ 2 := sq_nonneg _
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlin hC₂_pos.le) hlog_sq hnn1 (by positivity)
      _ = (8 * C₂) * (‖z‖ + 2) * (Real.log (‖z‖ + 4)) ^ 2 := by ring

lemma canonProd_logDeriv {z : ℂ} (hz : canonProd z ≠ 0) :
    HasSum (fun u : PosZeros => (xiMult u.1 : ℂ) * (2 * z / (z ^ 2 - (u.1 : ℂ) ^ 2)))
      (deriv canonProd z / canonProd z) := by
  set R : ℝ := 2 * ‖z‖ + 2
  have hR : 0 < R := by positivity
  have hz_ball : z ∈ ball (0 : ℂ) (R / 2) := by rw [mem_ball_zero_iff]; dsimp [R]; linarith
  have heq : canonProd =ᶠ[𝓝 z] canonProdAt R := by
    filter_upwards [isOpen_ball.mem_nhds hz_ball] with w hw
    exact canonProd_eq_canonProdAt (lt_trans (mem_ball_zero_iff.mp hw) (by linarith))
  have hderiv_eq : deriv canonProd z = deriv (canonProdAt R) z := heq.deriv_eq
  have hval_eq : canonProd z = canonProdAt R z := canonProd_eq_canonProdAt (by dsimp [R]; linarith)
  rw [hderiv_eq, hval_eq]
  -- Derivative of canonProdTail R at z via hasSum_deriv_of_summable_norm
  have hsub_summ : Summable (fun u : {u : PosZeros // R < u.1} =>
      (3 / 2 : ℝ) * (R / 2) ^ 2 * ((xiMult u.1.1 : ℝ) / (u.1.1 : ℝ) ^ 2)) :=
    (summable_posZeros_mult_div_sq.comp_injective Subtype.val_injective).mul_left _
  have htail_deriv_sum : HasSum (fun u : {u : PosZeros // R < u.1} =>
      deriv (fun w : ℂ => (xiMult u.1.1 : ℂ) * Complex.log (1 - w ^ 2 / (u.1.1 : ℂ) ^ 2)) z)
      (deriv (canonProdTail R) z) := by
    refine hasSum_deriv_of_summable_norm hsub_summ (fun u => ?_) isOpen_ball (fun u w hw => ?_)
      hz_ball
    · intro w hw
      have hw_lt : ‖w‖ < R / 2 := by simpa [mem_ball_zero_iff] using hw
      have hw_sq : ‖w ^ 2 / (u.1.1 : ℂ) ^ 2‖ ≤ 1 / 4 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg u.1.2.1.le]
        have h1 : ‖w‖ < u.1.1 / 2 := by linarith [u.2]
        have h2 : ‖w‖ ^ 2 ≤ (u.1.1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) h1.le 2
        rw [div_le_iff₀ (sq_pos_of_pos u.1.2.1)]; nlinarith
      have hslit : 1 - w ^ 2 / (u.1.1 : ℂ) ^ 2 ∈ Complex.slitPlane := by
        refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
        have hre : (w ^ 2 / (u.1.1 : ℂ) ^ 2).re ≤ 1 / 4 := (Complex.re_le_norm _).trans hw_sq
        simp; linarith
      have hd1 : DifferentiableAt ℂ (fun y : ℂ => 1 - y ^ 2 / (u.1.1 : ℂ) ^ 2) w := by fun_prop
      exact ((hd1.clog hslit).const_mul _).differentiableWithinAt
    · have hw_lt : ‖w‖ < R / 2 := by simpa [mem_ball_zero_iff] using hw
      have hw_le : ‖-(w ^ 2 / (u.1.1 : ℂ) ^ 2)‖ ≤ 1 / 2 := by
        rw [norm_neg, norm_div, norm_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg u.1.2.1.le]
        have h1 : ‖w‖ ≤ u.1.1 / 2 := by linarith [u.2]
        have h2 : ‖w‖ ^ 2 ≤ (u.1.1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) h1 2
        rw [div_le_iff₀ (sq_pos_of_pos u.1.2.1)]; nlinarith
      have hlog := Complex.norm_log_one_add_half_le_self hw_le
      rw [norm_mul, Complex.norm_natCast,
        show (1 : ℂ) - w ^ 2 / (u.1.1 : ℂ) ^ 2 = 1 + -(w ^ 2 / (u.1.1 : ℂ) ^ 2) by ring]
      have hwn : ‖-(w ^ 2 / (u.1.1 : ℂ) ^ 2)‖ ≤ (R / 2) ^ 2 / u.1.1 ^ 2 := by
        rw [norm_neg, norm_div, norm_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg u.1.2.1.le]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw_lt.le 2)
          (by positivity)
      calc (xiMult u.1.1 : ℝ) * ‖Complex.log (1 + -(w ^ 2 / (u.1.1 : ℂ) ^ 2))‖
          ≤ (xiMult u.1.1 : ℝ) * ((3 / 2 : ℝ) * ((R / 2) ^ 2 / u.1.1 ^ 2)) :=
            mul_le_mul_of_nonneg_left (hlog.trans (mul_le_mul_of_nonneg_left hwn (by norm_num)))
              (Nat.cast_nonneg _)
        _ = (3 / 2 : ℝ) * (R / 2) ^ 2 * ((xiMult u.1.1 : ℝ) / u.1.1 ^ 2) := by ring
  -- Evaluate each term derivative in htail_deriv_sum
  have htail_sum : HasSum (fun u : {u : PosZeros // R < u.1} =>
      (xiMult u.1.1 : ℂ) * (2 * z / (z ^ 2 - (u.1.1 : ℂ) ^ 2)))
      (deriv (canonProdTail R) z) := by
    refine htail_deriv_sum.congr_fun fun u => ?_
    have hz_sq : ‖z ^ 2 / (u.1.1 : ℂ) ^ 2‖ ≤ 1 / 4 := by
      rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg u.1.2.1.le]
      have h1 : ‖z‖ < u.1.1 / 2 := by
        have : ‖z‖ < R / 2 := mem_ball_zero_iff.mp hz_ball
        linarith [u.2]
      have h2 : ‖z‖ ^ 2 ≤ (u.1.1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) h1.le 2
      rw [div_le_iff₀ (sq_pos_of_pos u.1.2.1)]; nlinarith
    have hslit : 1 - z ^ 2 / (u.1.1 : ℂ) ^ 2 ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      have hre : (z ^ 2 / (u.1.1 : ℂ) ^ 2).re ≤ 1 / 4 := (Complex.re_le_norm _).trans hz_sq
      simp; linarith
    have hu_ne : (u.1.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr u.1.2.1.ne'
    have hden_ne : z ^ 2 - (u.1.1 : ℂ) ^ 2 ≠ 0 := by
      intro h0
      have hsq : z ^ 2 / (u.1.1 : ℂ) ^ 2 = 1 := by
        rw [div_eq_one_iff_eq (pow_ne_zero 2 hu_ne)]; linear_combination h0
      have := hz_sq
      rw [hsq, norm_one] at this; norm_num at this
    have hd_inner : HasDerivAt (fun w : ℂ => 1 - w ^ 2 / (u.1.1 : ℂ) ^ 2)
        (-(2 * z / (u.1.1 : ℂ) ^ 2)) z := by
      have h1 : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z ^ (2 - 1)) z := hasDerivAt_pow 2 z
      have h2 := (hasDerivAt_const z (1 : ℂ)).sub (h1.div_const ((u.1.1 : ℂ) ^ 2))
      have hval : (0 : ℂ) - 2 * z ^ (2 - 1) / (u.1.1 : ℂ) ^ 2 =
          -(2 * z / (u.1.1 : ℂ) ^ 2) := by simp
      rwa [hval] at h2
    have hd_log := (hd_inner.clog hslit).const_mul (xiMult u.1.1 : ℂ)
    rw [hd_log.deriv]
    have hsub_eq : 1 - z ^ 2 / (u.1.1 : ℂ) ^ 2 =
        -(z ^ 2 - (u.1.1 : ℂ) ^ 2) / (u.1.1 : ℂ) ^ 2 := by
      field_simp [hu_ne]; ring
    rw [hsub_eq]
    field_simp [hu_ne, hden_ne]
  -- Product rule on canonProdAt R
  let S := (posZeros_le_finite R).toFinset
  let finP : ℂ → ℂ := fun w => ∏ u ∈ S, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u
  have hfinP_ne : finP z ≠ 0 := by
    intro h0
    apply hz
    rw [hval_eq]; unfold canonProdAt; change finP z * _ = 0; rw [h0, zero_mul]
  have hfinP_diff : DifferentiableAt ℂ finP z := by dsimp [finP]; fun_prop
  have htail_diff : DifferentiableAt ℂ (canonProdTail R) z :=
    (canonProdTail_differentiableOn hR).differentiableAt (isOpen_ball.mem_nhds hz_ball)
  have hprod_deriv : deriv (canonProdAt R) z / canonProdAt R z =
      deriv finP z / finP z + deriv (canonProdTail R) z := by
    have hd : HasDerivAt (canonProdAt R)
        (deriv finP z * Complex.exp (canonProdTail R z) +
          finP z * (Complex.exp (canonProdTail R z) * deriv (canonProdTail R) z)) z :=
      hfinP_diff.hasDerivAt.mul htail_diff.hasDerivAt.cexp
    rw [hd.deriv]
    unfold canonProdAt
    change (deriv finP z * Complex.exp (canonProdTail R z) +
      finP z * (Complex.exp (canonProdTail R z) * deriv (canonProdTail R) z)) /
      (finP z * Complex.exp (canonProdTail R z)) = _
    have hexp_ne := Complex.exp_ne_zero (canonProdTail R z)
    field_simp [hfinP_ne, hexp_ne]
  rw [hprod_deriv]
  -- Logarithmic derivative of finite product finP
  have hfinP_log : deriv finP z / finP z =
      ∑ u ∈ S, (xiMult u : ℂ) * (2 * z / (z ^ 2 - (u : ℂ) ^ 2)) := by
    have hgen : ∀ T : Finset ℝ, (∀ u ∈ T, 0 < u) →
        (∏ u ∈ T, (1 - z ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) ≠ 0 →
        deriv (fun w : ℂ => ∏ u ∈ T, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) z /
          (∏ u ∈ T, (1 - z ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) =
        ∑ u ∈ T, (xiMult u : ℂ) * (2 * z / (z ^ 2 - (u : ℂ) ^ 2)) := by
      intro T hT hTne
      induction T using Finset.induction with
      | empty => simp
      | @insert a T ha ih =>
        have ha_pos : 0 < a := hT a (Finset.mem_insert_self a T)
        have hT_pos : ∀ u ∈ T, 0 < u := fun u hu => hT u (Finset.mem_insert_of_mem hu)
        rw [Finset.prod_insert ha] at hTne
        have hane : (1 - z ^ 2 / (a : ℂ) ^ 2) ^ xiMult a ≠ 0 := left_ne_zero_of_mul hTne
        have hTne' : ∏ u ∈ T, (1 - z ^ 2 / (u : ℂ) ^ 2) ^ xiMult u ≠ 0 := right_ne_zero_of_mul hTne
        have h1 : (fun w : ℂ => ∏ u ∈ insert a T, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) =
            fun w => (1 - w ^ 2 / (a : ℂ) ^ 2) ^ xiMult a *
              ∏ u ∈ T, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u := by
          ext w; exact Finset.prod_insert ha
        rw [h1]
        have hdA : DifferentiableAt ℂ (fun w : ℂ => (1 - w ^ 2 / (a : ℂ) ^ 2) ^ xiMult a) z := by
          fun_prop
        have hdB : DifferentiableAt ℂ
            (fun w : ℂ => ∏ u ∈ T, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) z := by fun_prop
        have hmul_deriv : deriv (fun w : ℂ => (1 - w ^ 2 / (a : ℂ) ^ 2) ^ xiMult a *
              ∏ u ∈ T, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) z =
            deriv (fun w : ℂ => (1 - w ^ 2 / (a : ℂ) ^ 2) ^ xiMult a) z *
              (∏ u ∈ T, (1 - z ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) +
            (1 - z ^ 2 / (a : ℂ) ^ 2) ^ xiMult a *
              deriv (fun w : ℂ => ∏ u ∈ T, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) z :=
          (hdA.hasDerivAt.mul hdB.hasDerivAt).deriv
        rw [hmul_deriv, Finset.prod_insert ha, Finset.sum_insert ha]
        have hsplit : (deriv (fun w : ℂ => (1 - w ^ 2 / (a : ℂ) ^ 2) ^ xiMult a) z *
              (∏ u ∈ T, (1 - z ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) +
            (1 - z ^ 2 / (a : ℂ) ^ 2) ^ xiMult a *
              deriv (fun w : ℂ => ∏ u ∈ T, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) z) /
            ((1 - z ^ 2 / (a : ℂ) ^ 2) ^ xiMult a *
              ∏ u ∈ T, (1 - z ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) =
            deriv (fun w : ℂ => (1 - w ^ 2 / (a : ℂ) ^ 2) ^ xiMult a) z /
              (1 - z ^ 2 / (a : ℂ) ^ 2) ^ xiMult a +
            deriv (fun w : ℂ => ∏ u ∈ T, (1 - w ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) z /
              (∏ u ∈ T, (1 - z ^ 2 / (u : ℂ) ^ 2) ^ xiMult u) := by
          field_simp [hane, hTne']
        rw [hsplit, ih hT_pos hTne']
        congr 1
        have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
        by_cases hm0 : xiMult a = 0
        · simp [hm0]
        · have hbase_ne : 1 - z ^ 2 / (a : ℂ) ^ 2 ≠ 0 := by
            intro h0; apply hane; rw [h0, zero_pow hm0]
          have hden_ne : z ^ 2 - (a : ℂ) ^ 2 ≠ 0 := by
            intro h0; apply hbase_ne
            rw [show z ^ 2 = (a : ℂ) ^ 2 by linear_combination h0,
              div_self (pow_ne_zero 2 ha_ne), sub_self]
          have hd_in : HasDerivAt (fun w : ℂ => 1 - w ^ 2 / (a : ℂ) ^ 2)
              (-(2 * z / (a : ℂ) ^ 2)) z := by
            have h2 := hasDerivAt_pow 2 z
            have h3 := (hasDerivAt_const z (1 : ℂ)).sub (h2.div_const ((a : ℂ) ^ 2))
            have hval : (0 : ℂ) - ((2 : ℕ) : ℂ) * z ^ (2 - 1) / (a : ℂ) ^ 2 =
                -(2 * z / (a : ℂ) ^ 2) := by simp
            rwa [hval] at h3
          have hd_pow : HasDerivAt (fun w : ℂ => (1 - w ^ 2 / (a : ℂ) ^ 2) ^ xiMult a)
              ((xiMult a : ℂ) * (1 - z ^ 2 / (a : ℂ) ^ 2) ^ (xiMult a - 1) *
                (-(2 * z / (a : ℂ) ^ 2))) z := hd_in.pow (xiMult a)
          rw [hd_pow.deriv]
          have hpow_eq : (1 - z ^ 2 / (a : ℂ) ^ 2) ^ xiMult a =
              (1 - z ^ 2 / (a : ℂ) ^ 2) ^ (xiMult a - 1) * (1 - z ^ 2 / (a : ℂ) ^ 2) := by
            rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
          have hpow_ne : (1 - z ^ 2 / (a : ℂ) ^ 2) ^ (xiMult a - 1) ≠ 0 :=
            pow_ne_zero _ hbase_ne
          have hsub_eq : 1 - z ^ 2 / (a : ℂ) ^ 2 =
              -(z ^ 2 - (a : ℂ) ^ 2) / (a : ℂ) ^ 2 := by
            field_simp [ha_ne]; ring
          have hcancel : (xiMult a : ℂ) * (1 - z ^ 2 / (a : ℂ) ^ 2) ^ (xiMult a - 1) *
              -(2 * z / (a : ℂ) ^ 2) /
              ((1 - z ^ 2 / (a : ℂ) ^ 2) ^ (xiMult a - 1) * (1 - z ^ 2 / (a : ℂ) ^ 2)) =
              (xiMult a : ℂ) * (-(2 * z / (a : ℂ) ^ 2) / (1 - z ^ 2 / (a : ℂ) ^ 2)) := by
            generalize (1 - z ^ 2 / (a : ℂ) ^ 2) ^ (xiMult a - 1) = P at hpow_ne ⊢
            field_simp [hpow_ne, hbase_ne]
          rw [hpow_eq, hcancel, hsub_eq]
          field_simp [ha_ne, hden_ne]
    exact hgen S (fun u hu => (Set.Finite.mem_toFinset _ |>.mp hu).1.1) hfinP_ne
  rw [hfinP_log]
  -- Combine finite sum over S with HasSum over {u > R}
  let F : PosZeros → ℂ := fun u => (xiMult u.1 : ℂ) * (2 * z / (z ^ 2 - (u.1 : ℂ) ^ 2))
  have hfin_le_sub : {u : PosZeros | u.1 ≤ R}.Finite :=
    ((posZeros_le_finite R).preimage Subtype.val_injective.injOn).subset fun u hu => ⟨u.2, hu⟩
  have hS_eq : ∑ u ∈ S, (xiMult u : ℂ) * (2 * z / (z ^ 2 - (u : ℂ) ^ 2)) =
      ∑ u ∈ hfin_le_sub.toFinset, F u := by
    symm
    rw [← Finset.sum_image (f := fun x : ℝ => (xiMult x : ℂ) * (2 * z / (z ^ 2 - (x : ℂ) ^ 2)))
      (fun _ _ _ _ h => Subtype.ext h)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [S, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨u, hu, hux⟩ => hux ▸ ⟨u.2, hu⟩, fun ⟨hxP, hxR⟩ => ⟨⟨x, hxP⟩, hxR, rfl⟩⟩
  rw [hS_eq]
  let G1 : PosZeros → ℂ := fun u => if u.1 ≤ R then F u else 0
  let G2 : PosZeros → ℂ := fun u => if R < u.1 then F u else 0
  have hG1 : HasSum G1 (∑ u ∈ hfin_le_sub.toFinset, F u) := by
    have h1 : HasSum G1 (∑ u ∈ hfin_le_sub.toFinset, G1 u) :=
      hasSum_sum_of_ne_finset_zero fun u hu => by
        simp [G1, show ¬ u.1 ≤ R by simpa [Set.Finite.mem_toFinset] using hu]
    have hsum_eq : ∑ u ∈ hfin_le_sub.toFinset, G1 u = ∑ u ∈ hfin_le_sub.toFinset, F u :=
      Finset.sum_congr rfl fun u hu => by
        have hle : u.1 ≤ R := hfin_le_sub.mem_toFinset.mp hu
        simp [G1, hle]
    rwa [hsum_eq] at h1
  have hG2 : HasSum G2 (deriv (canonProdTail R) z) := by
    rw [show G2 = Set.indicator {u : PosZeros | R < u.1} F by
      ext u; by_cases h : R < u.1 <;> simp [G2, h]]
    exact (hasSum_subtype_iff_indicator (s := {u : PosZeros | R < u.1}) (f := F)).mp htail_sum
  have hsum_add : HasSum (fun u : PosZeros => G1 u + G2 u)
      ((∑ u ∈ hfin_le_sub.toFinset, F u) + deriv (canonProdTail R) z) := hG1.add hG2
  refine hsum_add.congr_fun fun u => ?_
  by_cases h : u.1 ≤ R
  · simp [F, G1, G2, h, not_lt.mpr h]
  · simp [F, G1, G2, h, lt_of_not_ge h]

/-- Hadamard factorization for `Xi` under RH: `Xi z = Xi 0 * canonProd z`. -/
lemma Xi_eq_mul_canonProd (hRH : RiemannHypothesis) (z : ℂ) :
    Xi z = Xi 0 * canonProd z := by
  -- Step 1: Build the entire zero-free even quotient `h` with `Xi w = h w * canonProd w`.
  let h : ℂ → ℂ := fun w =>
    if canonProd w = 0 then limUnder (𝓝[≠] w) (fun t => Xi t / canonProd t) else Xi w / canonProd w
  have hh_local : ∀ w₀ : ℂ,
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g w₀ ∧ g w₀ ≠ 0 ∧ ∀ᶠ t in 𝓝 w₀, h t = g t := by
    intro w₀
    have hord_ne : analyticOrderAt Xi w₀ ≠ ⊤ := Xi_analyticOrderAt_ne_top w₀
    have hord_eq : analyticOrderAt canonProd w₀ = analyticOrderAt Xi w₀ :=
      canonProd_analyticOrderAt_eq hRH w₀
    obtain ⟨g1, hg1_an, hg1_ne, hXi_eq⟩ := (Xi_analyticAt w₀).analyticOrderAt_ne_top.mp hord_ne
    obtain ⟨g2, hg2_an, hg2_ne, hP_eq⟩ := (canonProd_analyticAt w₀).analyticOrderAt_ne_top.mp
      (hord_eq.symm ▸ hord_ne)
    have hnat_eq : analyticOrderNatAt canonProd w₀ = analyticOrderNatAt Xi w₀ := by
      unfold analyticOrderNatAt
      rw [hord_eq]
    rw [hnat_eq] at hP_eq
    refine ⟨fun t => g1 t / g2 t, hg1_an.div hg2_an hg2_ne, div_ne_zero hg1_ne hg2_ne, ?_⟩
    have hg2_ev_ne : ∀ᶠ t in 𝓝 w₀, g2 t ≠ 0 := hg2_an.continuousAt.eventually_ne hg2_ne
    have hq_ev : ∀ᶠ t in 𝓝[≠] w₀, Xi t / canonProd t = g1 t / g2 t := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hXi_eq,
        eventually_nhdsWithin_of_eventually_nhds hP_eq,
        eventually_nhdsWithin_of_eventually_nhds hg2_ev_ne,
        self_mem_nhdsWithin] with t ht1 ht2 hgt2 hne
      rw [ht1, ht2]
      simp only [smul_eq_mul]
      have hpow_ne : (t - w₀) ^ analyticOrderNatAt Xi w₀ ≠ 0 :=
        pow_ne_zero _ (sub_ne_zero.mpr hne)
      field_simp [hpow_ne, hgt2]
    have hlim : Tendsto (fun t => Xi t / canonProd t) (𝓝[≠] w₀) (𝓝 (g1 w₀ / g2 w₀)) :=
      ((hg1_an.div hg2_an hg2_ne).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hq_ev.mono fun _ ht => ht.symm)
    have hlim_eq : limUnder (𝓝[≠] w₀) (fun t => Xi t / canonProd t) = g1 w₀ / g2 w₀ :=
      hlim.limUnder_eq
    have hne_ev : ∀ᶠ t in 𝓝[≠] w₀, canonProd t ≠ 0 := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hP_eq,
        eventually_nhdsWithin_of_eventually_nhds hg2_ev_ne,
        self_mem_nhdsWithin] with t ht2 hgt2 hne
      rw [ht2]
      simp only [smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hne)) hgt2
    have hall : ∀ᶠ t in 𝓝 w₀, t ∈ ({w₀} : Set ℂ)ᶜ →
        canonProd t ≠ 0 ∧ Xi t / canonProd t = g1 t / g2 t :=
      eventually_nhdsWithin_iff.mp (hne_ev.and hq_ev)
    filter_upwards [hall] with t ht
    by_cases htw : t = w₀
    · subst htw
      by_cases h0 : canonProd t = 0
      · simp [h, h0, hlim_eq]
      · have hord0 : analyticOrderNatAt Xi t = 0 := by
          have : analyticOrderAt canonProd t = 0 := analyticOrderAt_eq_zero.mpr (Or.inr h0)
          rw [hord_eq] at this
          unfold analyticOrderNatAt; rw [this]; rfl
        have ht1 := hXi_eq.self_of_nhds
        have ht2 := hP_eq.self_of_nhds
        dsimp only at ht1 ht2
        rw [hord0, pow_zero, one_smul] at ht1 ht2
        dsimp only [h]
        rw [if_neg h0, ht1, ht2]
    · obtain ⟨hPne, hdiv⟩ := ht (Set.mem_compl_singleton_iff.mpr htw)
      simp [h, hPne, hdiv]
  have hh_diff : Differentiable ℂ h := by
    intro w₀
    obtain ⟨g, hg_an, _, hfg⟩ := hh_local w₀
    exact hg_an.differentiableAt.congr_of_eventuallyEq hfg
  have hh_ne : ∀ w : ℂ, h w ≠ 0 := by
    intro w
    obtain ⟨g, _, hg_ne, hfg⟩ := hh_local w
    rw [hfg.self_of_nhds]; exact hg_ne
  have hh_mul : ∀ w : ℂ, Xi w = h w * canonProd w := by
    intro w
    by_cases h0 : canonProd w = 0
    · rw [h0, mul_zero, (canonProd_eq_zero_iff hRH w).mp h0]
    · simp [h, h0, div_mul_cancel₀ _ h0]
  have hh_zero : h 0 = Xi 0 := by
    have := hh_mul 0
    rw [canonProd_zero, mul_one] at this
    exact this.symm
  have hh_even : ∀ w : ℂ, h (-w) = h w := by
    have hdiff_ev : Differentiable ℂ (fun w => h (-w)) := hh_diff.comp differentiable_neg
    have heq_nz : ∀ w : ℂ, canonProd w ≠ 0 → h (-w) = h w := by
      intro w hw
      have h1 := hh_mul (-w)
      have h2 := hh_mul w
      rw [Xi_even, canonProd_even] at h1
      exact mul_right_cancel₀ hw (h1.symm.trans h2)
    intro w
    obtain ⟨g, hg_an, _, hfg⟩ := hh_local w
    have hP_ne : ∀ᶠ t in 𝓝[≠] w, canonProd t ≠ 0 := by
      have hord_ne : analyticOrderAt canonProd w ≠ ⊤ :=
        (canonProd_analyticOrderAt_eq hRH w).symm ▸ Xi_analyticOrderAt_ne_top w
      obtain ⟨q, hq_an, hq_ne, hP⟩ := (canonProd_analyticAt w).analyticOrderAt_ne_top.mp hord_ne
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hP,
        eventually_nhdsWithin_of_eventually_nhds (hq_an.continuousAt.eventually_ne hq_ne),
        self_mem_nhdsWithin] with t ht1 ht2 hne
      rw [ht1]; simp only [smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hne)) ht2
    have hl1 : Tendsto (fun t => h (-t)) (𝓝[≠] w) (𝓝 (h (-w))) :=
      (hdiff_ev.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hl2 : Tendsto h (𝓝[≠] w) (𝓝 (h w)) :=
      (hh_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    exact tendsto_nhds_unique (hl1.congr' (hP_ne.mono fun t ht => heq_nz t ht)) hl2
  -- Step 2: Write `h w / Xi 0 = exp (g w)` with entire even `g` and `g 0 = 0`.
  let h1 : ℂ → ℂ := fun w => h w / Xi 0
  have hh1_diff : Differentiable ℂ h1 := hh_diff.div_const (Xi 0)
  have hh1_ne : ∀ w : ℂ, h1 w ≠ 0 := fun w => div_ne_zero (hh_ne w) Xi_zero_ne_zero
  have hh1_zero : h1 0 = 1 := by simp [h1, hh_zero, Xi_zero_ne_zero]
  have hh1_even : ∀ w : ℂ, h1 (-w) = h1 w := fun w => by simp [h1, hh_even w]
  have hsc_univ : IsSimplyConnected (Set.univ : Set ℂ) := by
    have : ContractibleSpace (Set.univ : Set ℂ) := convex_univ.contractibleSpace Set.univ_nonempty
    change SimplyConnectedSpace (Set.univ : Set ℂ)
    infer_instance
  obtain ⟨g_raw, hg_raw_cont, hg_raw_exp⟩ :=
    exists_continuousOn_eqOn_exp_comp (U := Set.univ) hsc_univ isOpen_univ
      hh1_diff.continuous.continuousOn (by rintro ⟨w, _, hw⟩; exact hh1_ne w hw)
  let g : ℂ → ℂ := fun w => g_raw w - g_raw 0
  have hg_cont : Continuous g :=
    (continuousOn_univ.mp hg_raw_cont).sub continuous_const
  have hg_zero : g 0 = 0 := sub_self _
  have hg_exp : ∀ w : ℂ, Complex.exp (g w) = h1 w := by
    intro w
    dsimp [g]
    rw [Complex.exp_sub]
    have hw : Complex.exp (g_raw w) = h1 w := hg_raw_exp (Set.mem_univ w)
    have h0 : Complex.exp (g_raw 0) = 1 := by
      have := hg_raw_exp (Set.mem_univ 0)
      simpa [hh1_zero] using this
    rw [hw, h0, div_one]
  have hg_diff : Differentiable ℂ g := by
    intro w₀
    let c : ℂ := (h1 w₀)⁻¹
    have hc_ne : c ≠ 0 := inv_ne_zero (hh1_ne w₀)
    have hslit0 : c * h1 w₀ ∈ Complex.slitPlane := by
      rw [inv_mul_cancel₀ (hh1_ne w₀)]; exact Complex.one_mem_slitPlane
    have hcont_ch : Continuous (fun w => c * h1 w) := continuous_const.mul hh1_diff.continuous
    have hopen : IsOpen {w : ℂ | c * h1 w ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage hcont_ch
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen w₀ hslit0
    let φ : ℂ → ℂ := fun w => g w - Complex.log (c * h1 w)
    have hφ_cont : ContinuousOn φ (ball w₀ r) := by
      refine hg_cont.continuousOn.sub ?_
      intro w hw
      have hclog : ContinuousAt Complex.log (c * h1 w) :=
        (Complex.differentiableAt_log (hball hw)).continuousAt
      exact (hclog.comp (f := fun t => c * h1 t) hcont_ch.continuousAt).continuousWithinAt
    have hφ_exp : ∀ w ∈ ball w₀ r, Complex.exp (φ w) = h1 w₀ := by
      intro w hw
      dsimp [φ]
      rw [Complex.exp_sub, hg_exp w, Complex.exp_log (Complex.slitPlane_ne_zero (hball hw))]
      dsimp [c]
      field_simp [hh1_ne w, hh1_ne w₀]
    -- Hence `φ w - φ w₀` is continuous on connected `ball w₀ r` with values in `2πIℤ`, so constant!
    have hφ_const : ∀ w ∈ ball w₀ r, φ w = φ w₀ := by
      let ψ : ℂ → ℂ := fun w => (φ w - φ w₀) / (2 * Real.pi * Complex.I)
      have hψ_cont : ContinuousOn ψ (ball w₀ r) :=
        (hφ_cont.sub continuousOn_const).div_const _
      have hψ_int : ∀ w ∈ ball w₀ r, ∃ n : ℤ, ψ w = (n : ℂ) := by
        intro w hw
        have hexp1 : Complex.exp (φ w - φ w₀) = 1 := by
          rw [Complex.exp_sub, hφ_exp w hw, hφ_exp w₀ (mem_ball_self hr), div_self (hh1_ne w₀)]
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
        refine ⟨n, ?_⟩
        dsimp [ψ]
        rw [hn]
        have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        field_simp [h2pi]
      have hψ_pre : IsPreconnected (ball w₀ r) := (convex_ball w₀ r).isPreconnected
      have hψ_zero : ψ w₀ = 0 := by simp [ψ]
      have hψ_eq0 : ∀ w ∈ ball w₀ r, ψ w = 0 := by
        intro w hw
        have hre_cont : ContinuousOn (fun t => (ψ t).re) (ball w₀ r) :=
          Complex.continuous_re.comp_continuousOn hψ_cont
        have hre_int : ∀ t ∈ ball w₀ r, ∃ n : ℤ, (ψ t).re = (n : ℝ) := by
          intro t ht
          obtain ⟨n, hn⟩ := hψ_int t ht
          exact ⟨n, by rw [hn]; simp⟩
        -- The image of ball w₀ r under `re ∘ ψ` is connected and contained in `ℤ`, hence `{0}`!
        have himg_conn : IsPreconnected ((fun t => (ψ t).re) '' ball w₀ r) :=
          hψ_pre.image _ hre_cont
        have h0_mem : (0 : ℝ) ∈ (fun t => (ψ t).re) '' ball w₀ r :=
          ⟨w₀, mem_ball_self hr, by dsimp only; rw [hψ_zero]; simp⟩
        have hw_mem : (ψ w).re ∈ (fun t => (ψ t).re) '' ball w₀ r := ⟨w, hw, rfl⟩
        obtain ⟨n, hn⟩ := hψ_int w hw
        have hn0 : n = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt_r : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            have hmid : (-1 / 2 : ℝ) ∈ Icc (n : ℝ) 0 := ⟨by linarith, by norm_num⟩
            have hmem_mid : (-1 / 2 : ℝ) ∈ (fun t => (ψ t).re) '' ball w₀ r :=
              himg_conn.Icc_subset (by simpa [hn] using hw_mem) h0_mem hmid
            rcases hmem_mid with ⟨t, ht, hteq⟩
            obtain ⟨m, hm⟩ := hre_int t ht
            dsimp only at hteq
            rw [hm] at hteq
            have h2m : (2 * m : ℤ) = -1 := by
              have : (2 * (m : ℝ)) = -1 := by linarith
              exact_mod_cast this
            omega
          · have hgt_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
            have hmid : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (n : ℝ) := ⟨by norm_num, by linarith⟩
            have hmem_mid : (1 / 2 : ℝ) ∈ (fun t => (ψ t).re) '' ball w₀ r :=
              himg_conn.Icc_subset h0_mem (by simpa [hn] using hw_mem) hmid
            rcases hmem_mid with ⟨t, ht, hteq⟩
            obtain ⟨m, hm⟩ := hre_int t ht
            dsimp only at hteq
            rw [hm] at hteq
            have h2m : (2 * m : ℤ) = 1 := by
              have : (2 * (m : ℝ)) = 1 := by linarith
              exact_mod_cast this
            omega
        rw [hn, hn0, Int.cast_zero]
      intro w hw
      have h0 := hψ_eq0 w hw
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have := (div_eq_zero_iff.mp h0).resolve_right h2pi
      exact sub_eq_zero.mp this
    have hg_eq : g =ᶠ[𝓝 w₀] fun w => Complex.log (c * h1 w) + φ w₀ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
      have := hφ_const w hw
      dsimp [φ] at this
      linear_combination this
    have hd_log : DifferentiableAt ℂ (fun w => Complex.log (c * h1 w) + φ w₀) w₀ :=
      (((hh1_diff w₀).const_mul c).clog hslit0).add (differentiableAt_const _)
    exact hd_log.congr_of_eventuallyEq hg_eq
  have hg_even : ∀ w : ℂ, g (-w) = g w := by
    let ψ : ℂ → ℂ := fun w => (g (-w) - g w) / (2 * Real.pi * Complex.I)
    have hψ_cont : Continuous ψ :=
      ((hg_cont.comp continuous_neg).sub hg_cont).div_const _
    have hψ_int : ∀ w : ℂ, ∃ n : ℤ, ψ w = (n : ℂ) := by
      intro w
      have hexp1 : Complex.exp (g (-w) - g w) = 1 := by
        rw [Complex.exp_sub, hg_exp (-w), hg_exp w, hh1_even w, div_self (hh1_ne w)]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
      refine ⟨n, ?_⟩
      dsimp [ψ]; rw [hn]
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      field_simp [h2pi]
    have hψ_zero : ψ 0 = 0 := by simp [ψ]
    intro w
    have hre_cont : Continuous (fun t => (ψ t).re) := Complex.continuous_re.comp hψ_cont
    have himg_conn : IsPreconnected ((fun t => (ψ t).re) '' Set.univ) :=
      isPreconnected_univ.image _ hre_cont.continuousOn
    have h0_mem : (0 : ℝ) ∈ (fun t => (ψ t).re) '' Set.univ :=
      ⟨0, Set.mem_univ _, by simp [hψ_zero]⟩
    have hw_mem : (ψ w).re ∈ (fun t => (ψ t).re) '' Set.univ := ⟨w, Set.mem_univ _, rfl⟩
    obtain ⟨n, hn⟩ := hψ_int w
    have hn0 : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt_r : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        obtain ⟨t, _, hteq⟩ := himg_conn.Icc_subset (by simpa [hn] using hw_mem) h0_mem
          (⟨by linarith, by norm_num⟩ : (-1 / 2 : ℝ) ∈ Icc (n : ℝ) 0)
        obtain ⟨m, hm⟩ := hψ_int t
        have hmr : (m : ℝ) = -1 / 2 := by simpa [hm] using hteq
        have : (2 * m : ℤ) = -1 := by exact_mod_cast (show 2 * (m : ℝ) = -1 by linarith)
        omega
      · have hgt_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
        obtain ⟨t, _, hteq⟩ := himg_conn.Icc_subset h0_mem (by simpa [hn] using hw_mem)
          (⟨by norm_num, by linarith⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (n : ℝ))
        obtain ⟨m, hm⟩ := hψ_int t
        have hmr : (m : ℝ) = 1 / 2 := by simpa [hm] using hteq
        have : (2 * m : ℤ) = 1 := by exact_mod_cast (show 2 * (m : ℝ) = 1 by linarith)
        omega
    have h0 : ψ w = 0 := by rw [hn, hn0, Int.cast_zero]
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right h2pi)
  -- Step 3: Prove `iteratedDeriv k g 0 = 0` for all `k : ℕ` via harmonic Fourier coefficient bound!
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := canonProd_log_norm_le
  have hg_re_avg_zero : ∀ R : ℝ, 0 < R → circleAverage (fun w => (g w).re) 0 R = 0 := by
    intro R hR
    have havg : circleAverage g 0 R = g 0 := by
      have h := circleAverage_sub_sub_inv_smul_of_differentiable_on_off_countable
        (s := (∅ : Set ℂ)) Set.countable_empty
        hg_diff.continuous.continuousOn (fun w _ => hg_diff w)
        (mem_ball_self (by rw [abs_of_pos hR]; exact hR) : (0 : ℂ) ∈ ball 0 |R|)
      have hcongr : circleAverage (fun w => ((w - 0) / (w - 0)) • g w) 0 R =
          circleAverage g 0 R := by
        refine circleAverage_congr_sphere fun w hw => ?_
        have hwne : w ≠ 0 := by
          rw [mem_sphere_zero_iff_norm, abs_of_pos hR] at hw
          exact norm_ne_zero_iff.mp (by linarith)
        simp [hwne]
      rw [← hcongr, h]
    have hci : CircleIntegrable g 0 R :=
      (hg_diff.continuous.continuousOn.mono (subset_univ _)).circleIntegrable hR.le
    have hre := Complex.reCLM.circleAverage_comp_comm hci
    change circleAverage (Complex.reCLM ∘ g) 0 R = 0
    rw [hre, havg, hg_zero, map_zero]
  have hg_coeff_bound : ∀ k : ℕ, 1 ≤ k → ∀ R : ℝ, 1 ≤ R →
      ‖(k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0‖ ≤
        4 * R ^ (-(k : ℤ)) * circleAverage (fun w => max (g w).re 0) 0 R := by
    intro k hk R hR
    have hR0 : 0 < R := by linarith
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0.ne'
    -- Formula (1): (k!)⁻¹ * iteratedDeriv k g 0 = R^(-k) * circleAverage ((w/R)^(-k) * g w) 0 R
    have hF1 : (k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0 =
        ((R : ℂ) ^ (-(k : ℤ))) * circleAverage (fun w => (w / (R : ℂ)) ^ (-(k : ℤ)) * g w) 0 R := by
      have hc := (hg_diff.differentiableOn
        (s := closedBall (0 : ℂ) R)).circleIntegral_one_div_sub_center_pow_smul hR0 k
      rw [circleAverage_eq_circleIntegral hR0.ne']
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hc2 : (k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0 =
          (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ w in C(0, R), (1 / (w - 0) ^ (k + 1)) * g w := by
        simp only [smul_eq_mul] at hc
        rw [hc]
        field_simp [h2pi, hkfac]
      rw [hc2, smul_eq_mul]
      rw [show ((R : ℂ) ^ (-(k : ℤ))) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ w in C(0, R), (w - 0)⁻¹ • ((w / (R : ℂ)) ^ (-(k : ℤ)) * g w)) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (((R : ℂ) ^ (-(k : ℤ))) *
            ∮ w in C(0, R), (w - 0)⁻¹ • ((w / (R : ℂ)) ^ (-(k : ℤ)) * g w)) by ring]
      congr 1
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hR0.le fun w hw => ?_
      have hwne : w ≠ 0 := by
        rw [mem_sphere_zero_iff_norm] at hw
        exact norm_ne_zero_iff.mp (by linarith)
      simp only [sub_zero, smul_eq_mul, zpow_neg, zpow_natCast, div_pow, inv_div]
      field_simp [hwne, hRne]
      ring
    -- Formula (2): circleAverage ((w/R)^k * g w) 0 R = 0
    have hF2 : circleAverage (fun w => (w / (R : ℂ)) ^ k * g w) 0 R = 0 := by
      let q : ℂ → ℂ := fun w => (w / (R : ℂ)) ^ k * g w
      have hq_diff : Differentiable ℂ q := by
        dsimp [q]; exact ((differentiable_id.div_const _).pow k).mul hg_diff
      have h := circleAverage_sub_sub_inv_smul_of_differentiable_on_off_countable
        (s := (∅ : Set ℂ)) Set.countable_empty
        hq_diff.continuous.continuousOn (fun w _ => hq_diff w)
        (mem_ball_self (by rw [abs_of_pos hR0]; exact hR0) : (0 : ℂ) ∈ ball 0 |R|)
      have hcongr : circleAverage (fun w => ((w - 0) / (w - 0)) • q w) 0 R =
          circleAverage q 0 R := by
        refine circleAverage_congr_sphere fun w hw => ?_
        have hwne : w ≠ 0 := by
          rw [mem_sphere_zero_iff_norm, abs_of_pos hR0] at hw
          exact norm_ne_zero_iff.mp (by linarith)
        simp [hwne]
      rw [← hcongr, h]
      simp [q, zero_pow (Nat.pos_iff_ne_zero.mp hk)]
    -- Formula (3): conjugate hF2 to get circleAverage ((w/R)^(-k) * conj(g w)) 0 R = 0
    have hF3 : circleAverage
        (fun w => (w / (R : ℂ)) ^ (-(k : ℤ)) * starRingEnd ℂ (g w)) 0 R = 0 := by
      have hci : CircleIntegrable (fun w => (w / (R : ℂ)) ^ k * g w) 0 R := by
        refine ContinuousOn.circleIntegrable hR0.le ?_
        exact (((continuous_id.div_const _).pow k).mul hg_diff.continuous).continuousOn
      have hconj_avg := Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm hci
      have hzero : circleAverage (fun w => starRingEnd ℂ ((w / (R : ℂ)) ^ k * g w)) 0 R = 0 := by
        change circleAverage (Complex.conjCLE.toContinuousLinearMap ∘
          fun w => (w / (R : ℂ)) ^ k * g w) 0 R = 0
        rw [hconj_avg, hF2, map_zero]
      conv_rhs => rw [← hzero]
      refine circleAverage_congr_sphere fun w hw => ?_
      rw [mem_sphere_zero_iff_norm, abs_of_pos hR0] at hw
      have hunit : ‖w / (R : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le, hw, div_self hR0.ne']
      have hconj_inv : starRingEnd ℂ (w / (R : ℂ)) = (w / (R : ℂ))⁻¹ := by
        have hmul : (w / (R : ℂ)) * starRingEnd ℂ (w / (R : ℂ)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]
          norm_num
        exact eq_inv_of_mul_eq_one_right hmul
      simp only [map_mul, map_pow, hconj_inv, zpow_neg, zpow_natCast, inv_pow]
    -- Combine hF1 and hF3
    have hci1 : CircleIntegrable (fun w => (w / (R : ℂ)) ^ (-(k : ℤ)) * g w) 0 R := by
      refine ContinuousOn.circleIntegrable hR0.le ?_
      refine ContinuousOn.mul ?_ hg_diff.continuous.continuousOn
      intro w hw
      have hwne : w / (R : ℂ) ≠ 0 := by
        rw [mem_sphere_zero_iff_norm] at hw
        exact div_ne_zero (norm_ne_zero_iff.mp (by linarith)) hRne
      exact ((continuousAt_id.div_const _).zpow₀ _ (Or.inl hwne)).continuousWithinAt
    have hci3 : CircleIntegrable
        (fun w => (w / (R : ℂ)) ^ (-(k : ℤ)) * starRingEnd ℂ (g w)) 0 R := by
      refine ContinuousOn.circleIntegrable hR0.le ?_
      refine ContinuousOn.mul ?_ (Complex.continuous_conj.comp hg_diff.continuous).continuousOn
      intro w hw
      have hwne : w / (R : ℂ) ≠ 0 := by
        rw [mem_sphere_zero_iff_norm] at hw
        exact div_ne_zero (norm_ne_zero_iff.mp (by linarith)) hRne
      exact ((continuousAt_id.div_const _).zpow₀ _ (Or.inl hwne)).continuousWithinAt
    have hadd : circleAverage (fun w => (w / (R : ℂ)) ^ (-(k : ℤ)) * g w) 0 R =
        circleAverage (fun w => (w / (R : ℂ)) ^ (-(k : ℤ)) * (2 * ((g w).re : ℂ))) 0 R := by
      have hsum := circleAverage_fun_add hci1 hci3
      rw [hF3, add_zero] at hsum
      rw [← hsum]
      refine circleAverage_congr_sphere fun w _ => ?_
      have hre : g w + starRingEnd ℂ (g w) = 2 * ((g w).re : ℂ) := by
        rw [Complex.add_conj]; push_cast; ring
      linear_combination (w / (R : ℂ)) ^ (-(k : ℤ)) * hre
    rw [hF1, hadd, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    -- Bound ‖circleAverage ...‖ ≤ 2 * circleAverage |re g| = 4 * circleAverage (max (re g) 0)
    have hnorm_avg :
        ‖circleAverage (fun w => (w / (R : ℂ)) ^ (-(k : ℤ)) * (2 * ((g w).re : ℂ))) 0 R‖ ≤
        2 * circleAverage (fun w => |(g w).re|) 0 R := by
      rw [circleAverage_def, circleAverage_def, norm_smul, smul_eq_mul,
        Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹), ← mul_assoc,
        mul_comm 2 (2 * Real.pi)⁻¹, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.norm_integral_le_integral_norm
          (by positivity : (0 : ℝ) ≤ 2 * Real.pi)).trans
        (intervalIntegral.integral_mono_on (by positivity) ?_ ?_ fun θ _ => ?_)
      · refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
        refine Continuous.norm (Continuous.mul ?_ ?_)
        · have hne : ∀ θ : ℝ, circleMap 0 R θ / (R : ℂ) ≠ 0 := fun θ =>
            div_ne_zero (norm_ne_zero_iff.mp
              (by rw [norm_circleMap_zero, abs_of_pos hR0]; exact hR0.ne')) hRne
          exact continuous_iff_continuousAt.mpr fun θ =>
            ((continuous_circleMap 0 R).continuousAt.div_const _).zpow₀ _ (Or.inl (hne θ))
        · exact continuous_const.mul
            (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
              (hg_diff.continuous.comp (continuous_circleMap 0 R))))
      · refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
        exact continuous_const.mul
          (continuous_abs.comp (Complex.continuous_re.comp
            (hg_diff.continuous.comp (continuous_circleMap 0 R))))
      · have hunit : ‖circleMap 0 R θ / (R : ℂ)‖ = 1 := by
          rw [norm_div, norm_circleMap_zero, Complex.norm_real, Real.norm_of_nonneg hR0.le,
            abs_of_pos hR0, div_self hR0.ne']
        rw [norm_mul, norm_zpow, hunit, one_zpow, one_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs]
    have habs_avg : circleAverage (fun w => |(g w).re|) 0 R =
        2 * circleAverage (fun w => max (g w).re 0) 0 R := by
      have hci_re : CircleIntegrable (fun w => (g w).re) 0 R :=
        (Complex.continuous_re.comp hg_diff.continuous).continuousOn.circleIntegrable hR0.le
      have hci_max : CircleIntegrable (fun w => max (g w).re 0) 0 R :=
        ((Complex.continuous_re.comp hg_diff.continuous).max
          continuous_const).continuousOn.circleIntegrable hR0.le
      have hci_max2 : CircleIntegrable (fun w => (2 : ℝ) • max (g w).re 0) 0 R :=
        ContinuousOn.circleIntegrable hR0.le
          (continuous_const.mul ((Complex.continuous_re.comp hg_diff.continuous).max
            continuous_const)).continuousOn
      have heq_fn : (fun w => |(g w).re|) = fun w => (2 : ℝ) • max (g w).re 0 - (g w).re := by
        ext w
        simp only [smul_eq_mul]
        rcases le_or_gt 0 (g w).re with h | h
        · rw [abs_of_nonneg h, max_eq_left h]; ring
        · rw [abs_of_neg h, max_eq_right h.le]; ring
      rw [heq_fn, circleAverage_fun_sub hci_max2 hci_re,
        circleAverage_fun_smul, hg_re_avg_zero R hR0, sub_zero, smul_eq_mul]
    calc R ^ (-(k : ℤ)) *
          ‖circleAverage (fun w => (w / (R : ℂ)) ^ (-(k : ℤ)) * (2 * ((g w).re : ℂ))) 0 R‖
        ≤ R ^ (-(k : ℤ)) * (2 * circleAverage (fun w => |(g w).re|) 0 R) :=
          mul_le_mul_of_nonneg_left hnorm_avg (by positivity)
      _ = 4 * R ^ (-(k : ℤ)) * circleAverage (fun w => max (g w).re 0) 0 R := by
          rw [habs_avg]; ring
  -- Bound circleAverage (max (re g) 0) 0 R ≤ C₃ * (R + 4) * (log(R + 4))^2
  have hg_max_bound : ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ R : ℝ, 1 ≤ R →
      circleAverage (fun w => max (g w).re 0) 0 R ≤ C₃ * (R + 4) * (Real.log (R + 4)) ^ 2 := by
    set L0 : ℝ := max (-Real.log ‖Xi 0‖) 0
    refine ⟨3 + L0 + C₂ + 1, by positivity, fun R hR => ?_⟩
    have hR0 : 0 < R := by linarith
    -- Use `circleAverage_log_norm` for `canonProd`!
    have hJensen : 0 ≤ circleAverage (fun w => Real.log ‖canonProd w‖) 0 R := by
      have hJ := (canonProd_analyticOnNhd.mono
          (subset_univ (closedBall (0 : ℂ) |R|))).circleAverage_log_norm
        hR0.ne' (by rw [canonProd_zero]; exact one_ne_zero)
      rw [canonProd_zero, norm_one, Real.log_one, add_zero] at hJ
      rw [hJ]
      refine finsum_nonneg fun u => ?_
      by_cases hu : u ∈ closedBall (0 : ℂ) |R|
      · have hd_nn : (0 : ℝ) ≤ (MeromorphicOn.divisor canonProd (closedBall 0 |R|) u : ℝ) := by
          rw [MeromorphicOn.divisor_apply
              (canonProd_analyticOnNhd.mono (subset_univ _)).meromorphicOn hu,
            (canonProd_analyticAt u).meromorphicOrderAt_eq]
          have hne_t : analyticOrderAt canonProd u ≠ ⊤ :=
            (canonProd_analyticOrderAt_eq hRH u).symm ▸ Xi_analyticOrderAt_ne_top u
          have hcast : analyticOrderAt canonProd u = (analyticOrderNatAt canonProd u : ℕ∞) :=
            (ENat.natCast_toNat hne_t).symm
          rw [hcast]
          change (0 : ℝ) ≤ ((analyticOrderNatAt canonProd u : ℤ) : ℝ)
          positivity
        by_cases hu0 : u = 0
        · subst hu0
          have h0 : MeromorphicOn.divisor canonProd (closedBall 0 |R|) 0 = 0 := by
            rw [MeromorphicOn.divisor_apply
                (canonProd_analyticOnNhd.mono (subset_univ _)).meromorphicOn hu,
              (canonProd_analyticAt 0).meromorphicOrderAt_eq,
              analyticOrderAt_eq_zero.mpr (Or.inr (by rw [canonProd_zero]; exact one_ne_zero))]
            rfl
          simp [h0]
        · have hunorm : 0 < ‖(0 : ℂ) - u‖ := by simpa using norm_pos_iff.mpr hu0
          have hule : ‖(0 : ℂ) - u‖ ≤ R := by
            rw [zero_sub, norm_neg]
            rw [mem_closedBall_zero_iff, abs_of_pos hR0] at hu
            exact hu
          have hge1 : 1 ≤ R * ‖(0 : ℂ) - u‖⁻¹ := by
            rw [← div_eq_mul_inv, one_le_div hunorm]; exact hule
          exact mul_nonneg hd_nn (Real.log_nonneg hge1)
      · have h0 : MeromorphicOn.divisor canonProd (closedBall 0 |R|) u = 0 := by
          rw [MeromorphicOn.divisor_def]; simp [hu]
        simp [h0]
    -- Pointwise bound off finite set on sphere 0 R:
    -- max (g w).re 0 ≤ (3 + L0 + C₂) * (R + 4) * (log(R + 4))^2 - log ‖canonProd w‖
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (R + 4) :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
    set B : ℝ := (3 + L0 + C₂) * (R + 4) * (Real.log (R + 4)) ^ 2
    have hpt : ∀ w ∈ sphere (0 : ℂ) |R|, canonProd w ≠ 0 →
        max (g w).re 0 ≤ B - Real.log ‖canonProd w‖ := by
      intro w hw hPw
      have hwn : ‖w‖ = R := by
        rw [mem_sphere_zero_iff_norm, abs_of_pos hR0] at hw; exact hw
      have hXiw : Xi w ≠ 0 := by
        intro h0; exact hPw ((canonProd_eq_zero_iff hRH w).mpr h0)
      have hgre : (g w).re = Real.log ‖Xi w‖ - Real.log ‖Xi 0‖ - Real.log ‖canonProd w‖ := by
        have hexp_norm : Real.exp (g w).re = ‖Xi w‖ / (‖Xi 0‖ * ‖canonProd w‖) := by
          rw [← Complex.norm_exp, hg_exp w]
          dsimp [h1]
          have hm := hh_mul w
          rw [norm_div, show ‖h w‖ = ‖Xi w‖ / ‖canonProd w‖ by
            rw [hm, norm_mul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hPw)]]
          ring
        have := congr_arg Real.log hexp_norm
        rw [Real.log_exp, Real.log_div (norm_ne_zero_iff.mpr hXiw)
          (mul_ne_zero (norm_ne_zero_iff.mpr Xi_zero_ne_zero) (norm_ne_zero_iff.mpr hPw)),
          Real.log_mul (norm_ne_zero_iff.mpr Xi_zero_ne_zero) (norm_ne_zero_iff.mpr hPw)] at this
        linarith
      have hlogXi : Real.log ‖Xi w‖ ≤ 3 * (R + 4) * Real.log (R + 4) := by
        have := Xi_norm_le_order_one w
        rw [hwn] at this
        exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hXiw)).mpr this
      have hlogP : Real.log ‖canonProd w‖ ≤ C₂ * (R + 2) * (Real.log (R + 4)) ^ 2 := by
        have := hC₂ w; rwa [hwn] at this
      have hL0 : -Real.log ‖Xi 0‖ ≤ L0 := le_max_left _ _
      have hL0_nn : 0 ≤ L0 := le_max_right _ _
      have hB1 : 3 * (R + 4) * Real.log (R + 4) + L0 ≤
          (3 + L0) * (R + 4) * (Real.log (R + 4)) ^ 2 := by
        have h1 : Real.log (R + 4) ≤ (Real.log (R + 4)) ^ 2 := by nlinarith
        have h2 : (1 : ℝ) ≤ (R + 4) * (Real.log (R + 4)) ^ 2 := by nlinarith
        nlinarith
      have hB2 : C₂ * (R + 2) * (Real.log (R + 4)) ^ 2 ≤
          C₂ * (R + 4) * (Real.log (R + 4)) ^ 2 := by
        have : 0 ≤ (Real.log (R + 4)) ^ 2 := sq_nonneg _
        nlinarith
      rw [max_le_iff]
      constructor
      · rw [hgre]
        dsimp [B]
        have hnn : 0 ≤ C₂ * (R + 4) * (Real.log (R + 4)) ^ 2 := by positivity
        linarith
      · dsimp [B]
        have hnn : 0 ≤ (3 + L0) * (R + 4) * (Real.log (R + 4)) ^ 2 := by positivity
        linarith
    have hci_logP : CircleIntegrable (fun w => Real.log ‖canonProd w‖) 0 R :=
      (canonProd_analyticOnNhd.mono
        (subset_univ (sphere 0 |R|))).meromorphicOn.circleIntegrable_log_norm
    have hci_maxg : CircleIntegrable (fun w => max (g w).re 0) 0 R :=
      ((Complex.continuous_re.comp hg_diff.continuous).max
        continuous_const).continuousOn.circleIntegrable hR0.le
    have hci_rhs : CircleIntegrable (fun w => B - Real.log ‖canonProd w‖) 0 R :=
      (circleIntegrable_const B 0 R).sub hci_logP
    have havg_le : circleAverage (fun w => max (g w).re 0) 0 R ≤
        circleAverage (fun w => B - Real.log ‖canonProd w‖) 0 R := by
      rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle_2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hbad_null : volume ({0, Real.pi, 2 * Real.pi} : Set ℝ) = 0 :=
        (Set.toFinite _).measure_zero volume
      have hae : (fun θ => max (g (circleMap 0 R θ)).re 0) ≤ᵐ[
          volume.restrict (Set.Icc 0 (2 * Real.pi))]
          fun θ => B - Real.log ‖canonProd (circleMap 0 R θ)‖ := by
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        have hcompl : ∀ᵐ θ ∂volume, θ ∉ ({0, Real.pi, 2 * Real.pi} : Set ℝ) :=
          compl_mem_ae_iff.mpr hbad_null
        filter_upwards [hcompl] with θ hθ ⟨hθ0, hθ2pi⟩
        have hθ_ne_0 : θ ≠ 0 := fun h => hθ (by simp [h])
        have hθ_ne_pi : θ ≠ Real.pi := fun h => hθ (by simp [h])
        have hθ_ne_2pi : θ ≠ 2 * Real.pi := fun h => hθ (by simp [h])
        have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 hθ_ne_0.symm
        have hsin_ne : Real.sin θ ≠ 0 := by
          rcases lt_or_gt_of_ne hθ_ne_pi with hlt | hgt
          · exact (Real.sin_pos_of_pos_of_lt_pi hθ_pos hlt).ne'
          · have hsub : Real.sin θ = -Real.sin (θ - Real.pi) := by
              rw [Real.sin_sub_pi]; ring
            rw [hsub]
            exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith)
              (by linarith [lt_of_le_of_ne hθ2pi hθ_ne_2pi])).ne'
        have him_ne : (circleMap 0 R θ).im ≠ 0 := by
          simp only [circleMap, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, zero_mul, add_zero]
          exact mul_ne_zero hR0.ne' hsin_ne
        have hPne : canonProd (circleMap 0 R θ) ≠ 0 := by
          intro h0
          exact him_ne (Xi_zero_im_eq_zero hRH ((canonProd_eq_zero_iff hRH _).mp h0))
        have hmem_sp : circleMap 0 R θ ∈ sphere (0 : ℂ) |R| := by
          rw [mem_sphere_zero_iff_norm, norm_circleMap_zero]
        exact hpt _ hmem_sp hPne
      exact intervalIntegral.integral_mono_ae_restrict hle_2pi hci_maxg hci_rhs hae
    rw [circleAverage_fun_sub (circleIntegrable_const B 0 R) hci_logP,
      circleAverage_const] at havg_le
    have hB_le : B ≤ (3 + L0 + C₂ + 1) * (R + 4) * (Real.log (R + 4)) ^ 2 := by
      dsimp [B]
      have hnn : 0 ≤ (R + 4) * (Real.log (R + 4)) ^ 2 := by positivity
      nlinarith
    linarith
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := hg_max_bound
  -- For k ≥ 2, iteratedDeriv k g 0 = 0
  have hg_iter_zero : ∀ k : ℕ, iteratedDeriv k g 0 = 0 := by
    intro k
    rcases k with _ | _ | k'
    · simpa using hg_zero
    · -- k = 1: g is even, so deriv g 0 = 0
      rw [iteratedDeriv_one]
      have h := deriv_comp_neg g 0
      have he : (fun w => g (-w)) = g := funext hg_even
      rw [he, neg_zero] at h
      linear_combination h / 2
    · -- k = k' + 2 ≥ 2: bound by 4 * C₃ * (R + 4) * (log(R + 4))^2 / R^(k' + 2) → 0!
      have hnorm0 : ‖((k' + 2).factorial : ℂ)⁻¹ * iteratedDeriv (k' + 2) g 0‖ = 0 := by
        refine le_antisymm ?_ (norm_nonneg _)
        refine le_of_forall_pos_le_add fun ε hε => ?_
        rw [zero_add]
        -- Pick R ≥ 1 large enough that 4 * C₃ * (R + 4) * (log(R + 4))^2 / R^2 ≤ ε
        -- For R ≥ 4: (R + 4) ≤ 2 * R and Real.log x ≤ 4 * x^(1/4),
        -- so (R + 4) * (log (R + 4))^2 / R^2 ≤ 64 / sqrt R.
        set R : ℝ := max 4 ((1024 * C₃ / ε + 1) ^ 2)
        have hR4 : 4 ≤ R := le_max_left _ _
        have hR1 : 1 ≤ R := by linarith
        have hRpos : 0 < R := by linarith
        have hb1 := hg_coeff_bound (k' + 2) (by omega) R hR1
        have hb2 := hC₃ R hR1
        have hpow_le : R ^ (-((k' + 2 : ℕ) : ℤ)) ≤ R ^ (-(2 : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast]
          exact inv_anti₀ (by positivity) (by norm_cast; exact pow_le_pow_right₀ hR1 (by omega))
        have hlog_root : Real.log (R + 4) ≤ 4 * (R + 4) ^ (1 / 4 : ℝ) := by
          have hx : 0 < (R + 4) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
          have h1 : Real.log ((R + 4) ^ (1 / 4 : ℝ)) ≤ (R + 4) ^ (1 / 4 : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos hx]
          rw [Real.log_rpow (by linarith)] at h1
          linarith
        have hlog_sq : (Real.log (R + 4)) ^ 2 ≤ 16 * Real.sqrt (R + 4) := by
          have hnn : 0 ≤ Real.log (R + 4) := Real.log_nonneg (by linarith)
          have hsq : (Real.log (R + 4)) ^ 2 ≤ (4 * (R + 4) ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hnn hlog_root 2
          have hrp : ((R + 4) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (R + 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]
            norm_num
          nlinarith [hrp]
        have hR4_le : R + 4 ≤ 2 * R := by linarith
        have hsqrt_le : Real.sqrt (R + 4) ≤ 2 * Real.sqrt R := by
          calc Real.sqrt (R + 4) ≤ Real.sqrt (2 * R) := Real.sqrt_le_sqrt hR4_le
            _ = Real.sqrt 2 * Real.sqrt R := Real.sqrt_mul (by norm_num) R
            _ ≤ 2 * Real.sqrt R := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg R)
                have h24 : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
                have h42 : Real.sqrt 4 = 2 := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                linarith
        have hnum_le : 4 * C₃ * (R + 4) * (Real.log (R + 4)) ^ 2 ≤ 256 * C₃ * R * Real.sqrt R := by
          have h1 : (R + 4) * (Real.log (R + 4)) ^ 2 ≤ (2 * R) * (16 * (2 * Real.sqrt R)) :=
            mul_le_mul hR4_le (hlog_sq.trans (by linarith)) (sq_nonneg _) (by linarith)
          nlinarith
        have hsqrt_gt : 1024 * C₃ / ε ≤ Real.sqrt R := by
          have hle : (1024 * C₃ / ε + 1) ^ 2 ≤ R := le_max_right _ _
          have := Real.sqrt_le_sqrt hle
          rw [Real.sqrt_sq (by positivity)] at this
          linarith
        have hfinal : 256 * C₃ * R * Real.sqrt R / R ^ 2 ≤ ε := by
          have hsq : R ^ 2 = R * (Real.sqrt R * Real.sqrt R) := by
            rw [Real.mul_self_sqrt hRpos.le]; ring
          have hsr_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRpos
          have heq : 256 * C₃ * R * Real.sqrt R / R ^ 2 = 256 * C₃ / Real.sqrt R := by
            rw [hsq]; field_simp [hRpos.ne', hsr_pos.ne']
          rw [heq, div_le_iff₀ hsr_pos]
          have := (div_le_iff₀ hε).mp hsqrt_gt
          nlinarith
        calc ‖((k' + 2).factorial : ℂ)⁻¹ * iteratedDeriv (k' + 2) g 0‖
            ≤ 4 * R ^ (-((k' + 2 : ℕ) : ℤ)) * (C₃ * (R + 4) * (Real.log (R + 4)) ^ 2) :=
              hb1.trans (mul_le_mul_of_nonneg_left hb2 (by positivity))
          _ ≤ 4 * R ^ (-(2 : ℤ)) * (C₃ * (R + 4) * (Real.log (R + 4)) ^ 2) := by
              have hnn : 0 ≤ C₃ * (R + 4) * (Real.log (R + 4)) ^ 2 := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hnn
          _ = (4 * C₃ * (R + 4) * (Real.log (R + 4)) ^ 2) / R ^ 2 := by
              rw [zpow_neg]; norm_cast; ring
          _ ≤ (256 * C₃ * R * Real.sqrt R) / R ^ 2 :=
              div_le_div_of_nonneg_right hnum_le (by positivity)
          _ ≤ ε := hfinal
      have hmul0 := norm_eq_zero.mp hnorm0
      have hkfac : ((k' + 2).factorial : ℂ)⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      exact (mul_eq_zero.mp hmul0).resolve_left hkfac
  -- Step 4: By Taylor series of entire `g`, `g z = 0`, so `Xi z = Xi 0 * canonProd z`.
  have hg_all_zero : g z = 0 := by
    rw [← taylorSeries_eq_of_entire' hg_diff (c := 0) (z := z)]
    simp [hg_iter_zero]
  have hh_z : h z = Xi 0 := by
    have := hg_exp z
    rw [hg_all_zero, Complex.exp_zero] at this
    dsimp [h1] at this
    exact (div_eq_one_iff_eq Xi_zero_ne_zero).mp this.symm
  rw [hh_mul z, hh_z]

lemma posZeros_infinite (hRH : RiemannHypothesis) : PosZeros.Infinite := by
  intro hfin
  -- If PosZeros is finite, pick R > max PosZeros so canonProd is a polynomial.
  have hR_ex : ∃ R : ℝ, 1 ≤ R ∧ ∀ u : PosZeros, u.1 ≤ R := by
    by_cases hne : hfin.toFinset.Nonempty
    · obtain ⟨u0, _, hmax⟩ := hfin.toFinset.exists_max_image id hne
      refine ⟨max u0 1, le_max_right _ _, fun u => ?_⟩
      exact le_trans (hmax u.1 (hfin.mem_toFinset.mpr u.2)) (le_max_left _ _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, le_rfl, fun u => ?_⟩
      have := hfin.mem_toFinset.mpr u.2
      simp [hne] at this
  obtain ⟨R, hR1, hR_all⟩ := hR_ex
  -- Bound ‖Xi (I * y)‖ ≤ C * (y + 1)^D for all y > R
  let S := (posZeros_le_finite R).toFinset
  have hXi_poly : ∀ z : ℂ, R < ‖z‖ →
      Xi z = Xi 0 * ∏ u ∈ S, (1 - z ^ 2 / (u : ℂ) ^ 2) ^ xiMult u := by
    intro z hz
    rw [Xi_eq_mul_canonProd hRH z, canonProd_eq_canonProdAt (R := 2 * ‖z‖ + 2) (by linarith)]
    unfold canonProdAt canonProdTail
    have hempty : IsEmpty {u : PosZeros // 2 * ‖z‖ + 2 < u.1} := by
      refine ⟨fun ⟨u, hu⟩ => ?_⟩
      have := hR_all u
      linarith
    have hts0 : (∑' u : {u : PosZeros // 2 * ‖z‖ + 2 < u.1},
        (xiMult u.1.1 : ℂ) * Complex.log (1 - z ^ 2 / (u.1.1 : ℂ) ^ 2)) = 0 := tsum_empty
    rw [hts0, Complex.exp_zero, mul_one]
    congr 1
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxP, _⟩; exact ⟨hxP, hR_all ⟨x, hxP⟩⟩
    · rintro ⟨hxP, hxR⟩; exact ⟨hxP, by linarith⟩
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ S, δ ≤ u := by
    by_cases hne : S.Nonempty
    · obtain ⟨u0, hu0, hmin⟩ := S.exists_min_image id hne
      exact ⟨u0, (Set.Finite.mem_toFinset _ |>.mp hu0).1.1, fun u hu => hmin u hu⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun u hu => by simp [hne] at hu⟩
  obtain ⟨δ, hδ_pos, hδ_lb⟩ := hδ
  set D : ℕ := ∑ u ∈ S, xiMult u
  set C : ℝ := |Real.log ‖Xi 0‖| + (D : ℝ) * (2 / δ + 2) + R + 2
  obtain ⟨y, hy1, hy_gt⟩ := Xi_imag_superexp C
  have hXi_poly_all : ∀ z : ℂ,
      Xi z = Xi 0 * ∏ u ∈ S, (1 - z ^ 2 / (u : ℂ) ^ 2) ^ xiMult u := by
    intro z
    rw [Xi_eq_mul_canonProd hRH z]
    have hR' : ‖z‖ < max R (‖z‖ + 1) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [canonProd_eq_canonProdAt hR']
    unfold canonProdAt canonProdTail
    have hempty : IsEmpty {u : PosZeros // max R (‖z‖ + 1) < u.1} := by
      refine ⟨fun ⟨u, hu⟩ => ?_⟩
      have := hR_all u
      have := le_max_left R (‖z‖ + 1)
      linarith
    have hts0 : (∑' u : {u : PosZeros // max R (‖z‖ + 1) < u.1},
        (xiMult u.1.1 : ℂ) * Complex.log (1 - z ^ 2 / (u.1.1 : ℂ) ^ 2)) = 0 := tsum_empty
    rw [hts0, Complex.exp_zero, mul_one]
    congr 1
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxP, _⟩; exact ⟨hxP, hR_all ⟨x, hxP⟩⟩
    · rintro ⟨hxP, hxR⟩; exact ⟨hxP, le_trans hxR (le_max_left _ _)⟩
  have hbound : ‖Xi (Complex.I * (y : ℂ))‖ ≤ Real.exp (C * y) := by
    rw [hXi_poly_all, norm_mul, norm_prod]
    have hXi0_le : ‖Xi 0‖ ≤ Real.exp (|Real.log ‖Xi 0‖| * y) := by
      have h1 : ‖Xi 0‖ = Real.exp (Real.log ‖Xi 0‖) :=
        (Real.exp_log (norm_pos_iff.mpr Xi_zero_ne_zero)).symm
      conv_lhs => rw [h1]
      apply Real.exp_le_exp.mpr
      have h2 : Real.log ‖Xi 0‖ ≤ |Real.log ‖Xi 0‖| := le_abs_self _
      nlinarith [abs_nonneg (Real.log ‖Xi 0‖)]
    have hprod_le : ∏ u ∈ S, ‖(1 - (Complex.I * (y : ℂ)) ^ 2 / (u : ℂ) ^ 2) ^ xiMult u‖ ≤
        Real.exp (((D : ℝ) * (2 / δ + 2)) * y) := by
      have hterm : ∀ u ∈ S,
          ‖(1 - (Complex.I * (y : ℂ)) ^ 2 / (u : ℂ) ^ 2) ^ xiMult u‖ ≤
            Real.exp (((xiMult u : ℝ) * (2 / δ + 2)) * y) := by
        intro u hu
        have hu_pos : 0 < u := (Set.Finite.mem_toFinset _ |>.mp hu).1.1
        have hu_lb : δ ≤ u := hδ_lb u hu
        rw [norm_pow]
        have hbase : ‖1 - (Complex.I * (y : ℂ)) ^ 2 / (u : ℂ) ^ 2‖ ≤
            Real.exp ((2 / δ + 2) * y) := by
          have h1 : ‖1 - (Complex.I * (y : ℂ)) ^ 2 / (u : ℂ) ^ 2‖ ≤ 1 + y ^ 2 / δ ^ 2 := by
            calc ‖1 - (Complex.I * (y : ℂ)) ^ 2 / (u : ℂ) ^ 2‖
                ≤ ‖(1 : ℂ)‖ + ‖(Complex.I * (y : ℂ)) ^ 2 / (u : ℂ) ^ 2‖ := norm_sub_le _ _
              _ = 1 + y ^ 2 / u ^ 2 := by
                  rw [norm_one, norm_div, norm_pow, norm_pow, norm_mul, Complex.norm_I, one_mul,
                    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
                    Real.norm_of_nonneg hu_pos.le]
              _ ≤ 1 + y ^ 2 / δ ^ 2 := by gcongr
          have h2 : 1 + y ^ 2 / δ ^ 2 ≤ (1 + y / δ) ^ 2 := by
            have hsq : (1 + y / δ) ^ 2 = 1 + 2 * (y / δ) + y ^ 2 / δ ^ 2 := by ring
            have hnn : 0 ≤ y / δ := by positivity
            linarith
          have h3 : 1 + y / δ ≤ Real.exp (y / δ) := by
            linarith [Real.add_one_le_exp (y / δ)]
          have h4 : (1 + y / δ) ^ 2 ≤ (Real.exp (y / δ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h3 2
          rw [← Real.exp_nat_mul] at h4
          have h5 : Real.exp ((2 : ℕ) * (y / δ)) ≤ Real.exp ((2 / δ + 2) * y) := by
            apply Real.exp_le_exp.mpr
            have : ((2 : ℕ) : ℝ) * (y / δ) = (2 / δ) * y := by push_cast; ring
            rw [this]; linarith
          exact (h1.trans h2).trans (h4.trans h5)
        calc ‖1 - (Complex.I * (y : ℂ)) ^ 2 / (u : ℂ) ^ 2‖ ^ xiMult u
            ≤ (Real.exp ((2 / δ + 2) * y)) ^ xiMult u :=
              pow_le_pow_left₀ (norm_nonneg _) hbase _
          _ = Real.exp (((xiMult u : ℝ) * (2 / δ + 2)) * y) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      calc ∏ u ∈ S, ‖(1 - (Complex.I * (y : ℂ)) ^ 2 / (u : ℂ) ^ 2) ^ xiMult u‖
          ≤ ∏ u ∈ S, Real.exp (((xiMult u : ℝ) * (2 / δ + 2)) * y) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) hterm
        _ = Real.exp (∑ u ∈ S, ((xiMult u : ℝ) * (2 / δ + 2)) * y) := by rw [Real.exp_sum]
        _ = Real.exp (((D : ℝ) * (2 / δ + 2)) * y) := by
            congr 1
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            dsimp [D]; push_cast; rfl
    calc ‖Xi 0‖ * ∏ u ∈ S, ‖(1 - (Complex.I * (y : ℂ)) ^ 2 / (u : ℂ) ^ 2) ^ xiMult u‖
        ≤ Real.exp (|Real.log ‖Xi 0‖| * y) * Real.exp (((D : ℝ) * (2 / δ + 2)) * y) :=
          mul_le_mul hXi0_le hprod_le (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((|Real.log ‖Xi 0‖| + (D : ℝ) * (2 / δ + 2)) * y) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (C * y) := by
          apply Real.exp_le_exp.mpr
          dsimp [C]; nlinarith
  linarith

lemma Xi_logDeriv_hasSum (hRH : RiemannHypothesis) {z : ℂ} (hz : Xi z ≠ 0) :
    HasSum (fun u : PosZeros => (xiMult u.1 : ℂ) * (2 * z / (z ^ 2 - (u.1 : ℂ) ^ 2)))
      (deriv Xi z / Xi z) := by
  have hPne : canonProd z ≠ 0 := by
    intro h0; exact hz ((canonProd_eq_zero_iff hRH z).mp h0)
  have hfun : Xi = fun w => Xi 0 * canonProd w := funext (Xi_eq_mul_canonProd hRH)
  have hder : deriv Xi z = Xi 0 * deriv canonProd z := by
    conv_lhs => rw [hfun]
    exact deriv_const_mul (Xi 0) (canonProd_differentiable z)
  have hquot : deriv Xi z / Xi z = deriv canonProd z / canonProd z := by
    rw [hder, Xi_eq_mul_canonProd hRH z, mul_div_mul_left _ _ Xi_zero_ne_zero]
  rw [hquot]
  exact canonProd_logDeriv hPne

/-! ### Stage 4: Enumeration of zeros, Herglotz property, interlacing poles, positive residues -/

lemma exists_min_posZero_gt (hRH : RiemannHypothesis) (x : ℝ) :
    ∃ y ∈ PosZeros, x < y ∧ ∀ z ∈ PosZeros, x < z → y ≤ z := by
  have hdiff : (PosZeros \ {z : ℝ | z ∈ PosZeros ∧ z ≤ x}).Nonempty :=
    ((posZeros_infinite hRH).sdiff (posZeros_le_finite x)).nonempty
  obtain ⟨z₀, hz₀P, hz₀not⟩ := hdiff
  have hz₀_gt : x < z₀ := by
    by_contra hle
    exact hz₀not ⟨hz₀P, not_lt.mp hle⟩
  let S : Finset ℝ := (posZeros_le_finite z₀).toFinset.filter (fun z => x < z)
  have hSne : S.Nonempty := ⟨z₀, Finset.mem_filter.mpr
    ⟨(posZeros_le_finite z₀).mem_toFinset.mpr ⟨hz₀P, le_rfl⟩, hz₀_gt⟩⟩
  refine ⟨S.min' hSne, ?_, ?_, ?_⟩
  · have hm := Finset.mem_filter.mp (S.min'_mem hSne)
    exact ((posZeros_le_finite z₀).mem_toFinset.mp hm.1).1
  · exact (Finset.mem_filter.mp (S.min'_mem hSne)).2
  · intro z hzP hxz
    by_cases hzz₀ : z ≤ z₀
    · exact S.min'_le z (Finset.mem_filter.mpr
        ⟨(posZeros_le_finite z₀).mem_toFinset.mpr ⟨hzP, hzz₀⟩, hxz⟩)
    · have hm := Finset.mem_filter.mp (S.min'_mem hSne)
      have hyz₀ : S.min' hSne ≤ z₀ := ((posZeros_le_finite z₀).mem_toFinset.mp hm.1).2
      linarith

noncomputable def nextPosZero (hRH : RiemannHypothesis) (x : ℝ) : ℝ :=
  Classical.choose (exists_min_posZero_gt hRH x)

lemma nextPosZero_spec (hRH : RiemannHypothesis) (x : ℝ) :
    nextPosZero hRH x ∈ PosZeros ∧ x < nextPosZero hRH x ∧
      ∀ z ∈ PosZeros, x < z → nextPosZero hRH x ≤ z :=
  Classical.choose_spec (exists_min_posZero_gt hRH x)

noncomputable def posZeroSeq (hRH : RiemannHypothesis) : ℕ → ℝ
  | 0 => nextPosZero hRH 0
  | n + 1 => nextPosZero hRH (posZeroSeq hRH n)

lemma posZeroSeq_mem (hRH : RiemannHypothesis) (n : ℕ) : posZeroSeq hRH n ∈ PosZeros := by
  cases n with
  | zero => exact (nextPosZero_spec hRH 0).1
  | succ n => exact (nextPosZero_spec hRH _).1

lemma posZeroSeq_pos (hRH : RiemannHypothesis) (n : ℕ) : 0 < posZeroSeq hRH n :=
  (posZeroSeq_mem hRH n).1

lemma posZeroSeq_Xi_zero (hRH : RiemannHypothesis) (n : ℕ) :
    Xi (posZeroSeq hRH n : ℂ) = 0 :=
  (posZeroSeq_mem hRH n).2

lemma posZeroSeq_strictMono (hRH : RiemannHypothesis) : StrictMono (posZeroSeq hRH) :=
  strictMono_nat_of_lt_succ fun n => (nextPosZero_spec hRH (posZeroSeq hRH n)).2.1

lemma posZeroSeq_zero_le (hRH : RiemannHypothesis) {x : ℝ} (hx : x ∈ PosZeros) :
    posZeroSeq hRH 0 ≤ x :=
  (nextPosZero_spec hRH 0).2.2 x hx hx.1

lemma posZeroSeq_succ_le (hRH : RiemannHypothesis) (n : ℕ) {x : ℝ} (hx : x ∈ PosZeros)
    (hgt : posZeroSeq hRH n < x) : posZeroSeq hRH (n + 1) ≤ x :=
  (nextPosZero_spec hRH (posZeroSeq hRH n)).2.2 x hx hgt

lemma posZeroSeq_tendsto_atTop (hRH : RiemannHypothesis) :
    Tendsto (posZeroSeq hRH) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro R
  have hfin : {n : ℕ | posZeroSeq hRH n ≤ R}.Finite := by
    refine ((posZeros_le_finite R).preimage (posZeroSeq_strictMono hRH).injective.injOn).subset ?_
    intro n hn
    exact ⟨posZeroSeq_mem hRH n, hn⟩
  by_cases hne : hfin.toFinset.Nonempty
  · refine ⟨hfin.toFinset.max' hne + 1, fun n hn => ?_⟩
    by_contra hlt
    have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr (le_of_lt (not_le.mp hlt))
    have hle := hfin.toFinset.le_max' n hmem
    omega
  · refine ⟨0, fun n _ => ?_⟩
    by_contra hlt
    have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr (le_of_lt (not_le.mp hlt))
    exact hne ⟨n, hmem⟩

lemma posZeroSeq_surj (hRH : RiemannHypothesis) {x : ℝ} (hx : x ∈ PosZeros) :
    ∃ n : ℕ, posZeroSeq hRH n = x := by
  have hex : ∃ n : ℕ, x ≤ posZeroSeq hRH n := by
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (posZeroSeq_tendsto_atTop hRH)) x
    exact ⟨N, hN N le_rfl⟩
  classical
  let m := Nat.find hex
  have hm : x ≤ posZeroSeq hRH m := Nat.find_spec hex
  refine ⟨m, ?_⟩
  cases hmeq : m with
  | zero =>
    rw [hmeq] at hm
    exact le_antisymm (posZeroSeq_zero_le hRH hx) hm
  | succ k =>
    rw [hmeq] at hm
    have hlt : posZeroSeq hRH k < x :=
      not_le.mp (Nat.find_min hex (by omega : k < m))
    exact le_antisymm (posZeroSeq_succ_le hRH k hx hlt) hm

lemma Xi_eq_zero_iff_posZeroSeq (hRH : RiemannHypothesis) (z : ℂ) :
    Xi z = 0 ↔ ∃ n : ℕ, z = (posZeroSeq hRH n : ℂ) ∨ z = -(posZeroSeq hRH n : ℂ) := by
  constructor
  · intro hz
    have him : z.im = 0 := Xi_zero_im_eq_zero hRH hz
    have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have hne : z.re ≠ 0 := by
      intro h0
      rw [hzr, h0, Complex.ofReal_zero] at hz
      exact Xi_zero_ne_zero hz
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hmem : -z.re ∈ PosZeros := by
        refine ⟨neg_pos.mpr hneg, ?_⟩
        rw [Complex.ofReal_neg, Xi_even, ← hzr]
        exact hz
      obtain ⟨n, hn⟩ := posZeroSeq_surj hRH hmem
      refine ⟨n, Or.inr ?_⟩
      rw [hzr, hn, Complex.ofReal_neg, neg_neg]
    · have hmem : z.re ∈ PosZeros := ⟨hpos, hzr ▸ hz⟩
      obtain ⟨n, hn⟩ := posZeroSeq_surj hRH hmem
      exact ⟨n, Or.inl (by rw [hzr, hn])⟩
  · rintro ⟨n, rfl | rfl⟩
    · exact posZeroSeq_Xi_zero hRH n
    · rw [Xi_even]; exact posZeroSeq_Xi_zero hRH n

noncomputable def xiLogDeriv (z : ℂ) : ℂ := deriv Xi z / Xi z

noncomputable def xiRatio (z : ℂ) : ℂ := Xi z / deriv Xi z

lemma xiRatio_odd (z : ℂ) : xiRatio (-z) = -xiRatio z := by
  unfold xiRatio
  rw [Xi_even, deriv_Xi_odd, div_neg]

lemma xiRatio_conj (z : ℂ) : xiRatio (starRingEnd ℂ z) = starRingEnd ℂ (xiRatio z) := by
  unfold xiRatio
  rw [Xi_conj, deriv_Xi_conj, map_div₀]

lemma xiRatio_real_im (x : ℝ) : (xiRatio (x : ℂ)).im = 0 := by
  have h := xiRatio_conj (x : ℂ)
  rw [Complex.conj_ofReal] at h
  have him : (xiRatio (x : ℂ)).im = -(xiRatio (x : ℂ)).im := by
    have := congrArg Complex.im h
    simpa using this
  linarith

lemma xiLogDeriv_real_im (x : ℝ) : (xiLogDeriv (x : ℂ)).im = 0 := by
  unfold xiLogDeriv
  have h : starRingEnd ℂ (deriv Xi (x : ℂ) / Xi (x : ℂ)) = deriv Xi (x : ℂ) / Xi (x : ℂ) := by
    rw [map_div₀, ← deriv_Xi_conj, ← Xi_conj, Complex.conj_ofReal]
  have := congrArg Complex.im h
  simp only [Complex.conj_im] at this
  linarith

lemma xiRatio_imag_re (y : ℝ) : (xiRatio (Complex.I * (y : ℂ))).re = 0 := by
  have hodd := xiRatio_odd (Complex.I * (y : ℂ))
  have hconj := xiRatio_conj (Complex.I * (y : ℂ))
  have hstar : starRingEnd ℂ (Complex.I * (y : ℂ)) = -(Complex.I * (y : ℂ)) := by
    simp [map_mul]
  rw [hstar, hodd] at hconj
  have := congrArg Complex.re hconj
  simp only [Complex.neg_re, Complex.conj_re] at this
  linarith

lemma two_z_div_sq_sub_eq (z : ℂ) {u : ℝ} (h1 : z - (u : ℂ) ≠ 0) (h2 : z + (u : ℂ) ≠ 0) :
    2 * z / (z ^ 2 - (u : ℂ) ^ 2) = (z - (u : ℂ))⁻¹ + (z + (u : ℂ))⁻¹ := by
  have hsq : z ^ 2 - (u : ℂ) ^ 2 = (z - (u : ℂ)) * (z + (u : ℂ)) := by ring
  rw [hsq]
  field_simp [h1, h2]
  ring

lemma two_z_div_sq_sub_im (z : ℂ) {u : ℝ} (hz : z.im ≠ 0) :
    (2 * z / (z ^ 2 - (u : ℂ) ^ 2)).im =
      -z.im * ((Complex.normSq (z - (u : ℂ)))⁻¹ + (Complex.normSq (z + (u : ℂ)))⁻¹) := by
  have h1 : z - (u : ℂ) ≠ 0 := by
    intro h0; apply hz
    have := congrArg Complex.im h0; simp at this; exact this
  have h2 : z + (u : ℂ) ≠ 0 := by
    intro h0; apply hz
    have := congrArg Complex.im h0; simp at this; exact this
  rw [two_z_div_sq_sub_eq z h1 h2, Complex.add_im, Complex.inv_im, Complex.inv_im]
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, sub_zero, add_zero]
  ring

lemma xiLogDeriv_im_neg_of_im_pos (hRH : RiemannHypothesis) {z : ℂ} (hz : 0 < z.im) :
    (xiLogDeriv z).im < 0 := by
  have hXi_ne : Xi z ≠ 0 := fun h0 => hz.ne' (Xi_zero_im_eq_zero hRH h0)
  have hsum := Complex.imCLM.hasSum (Xi_logDeriv_hasSum hRH hXi_ne)
  have hneg : HasSum (fun u : PosZeros =>
      -((xiMult u.1 : ℂ) * (2 * z / (z ^ 2 - (u.1 : ℂ) ^ 2))).im) (-(xiLogDeriv z).im) :=
    hsum.neg
  have hterm_eq : ∀ u : PosZeros,
      -((xiMult u.1 : ℂ) * (2 * z / (z ^ 2 - (u.1 : ℂ) ^ 2))).im =
        (xiMult u.1 : ℝ) * z.im *
          ((Complex.normSq (z - (u.1 : ℂ)))⁻¹ + (Complex.normSq (z + (u.1 : ℂ)))⁻¹) := by
    intro u
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
      two_z_div_sq_sub_im z hz.ne']
    ring
  have hnn : ∀ u : PosZeros,
      0 ≤ -((xiMult u.1 : ℂ) * (2 * z / (z ^ 2 - (u.1 : ℂ) ^ 2))).im := by
    intro u
    rw [hterm_eq u]
    have h1 : 0 ≤ Complex.normSq (z - (u.1 : ℂ)) := Complex.normSq_nonneg _
    have h2 : 0 ≤ Complex.normSq (z + (u.1 : ℂ)) := Complex.normSq_nonneg _
    positivity
  let u₀ : PosZeros := ⟨posZeroSeq hRH 0, posZeroSeq_mem hRH 0⟩
  have hpos₀ : 0 < -((xiMult u₀.1 : ℂ) * (2 * z / (z ^ 2 - (u₀.1 : ℂ) ^ 2))).im := by
    rw [hterm_eq u₀]
    have hm : (0 : ℝ) < (xiMult u₀.1 : ℝ) :=
      Nat.cast_pos.mpr ((xiMult_pos_iff u₀.1).mpr u₀.2.2)
    have h1ne : z - (u₀.1 : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have hns1 : 0 < Complex.normSq (z - (u₀.1 : ℂ)) := Complex.normSq_pos.mpr h1ne
    have hns2 : 0 ≤ Complex.normSq (z + (u₀.1 : ℂ)) := Complex.normSq_nonneg _
    have hinv_pos : 0 < (Complex.normSq (z - (u₀.1 : ℂ)))⁻¹ +
        (Complex.normSq (z + (u₀.1 : ℂ)))⁻¹ :=
      add_pos_of_pos_of_nonneg (inv_pos.mpr hns1) (inv_nonneg.mpr hns2)
    exact mul_pos (mul_pos hm hz) hinv_pos
  have hle : -((xiMult u₀.1 : ℂ) * (2 * z / (z ^ 2 - (u₀.1 : ℂ) ^ 2))).im ≤ -(xiLogDeriv z).im :=
    le_hasSum hneg u₀ (fun u _ => hnn u)
  linarith

lemma deriv_Xi_ne_zero_of_im_ne_zero (hRH : RiemannHypothesis) {z : ℂ} (hz : z.im ≠ 0) :
    deriv Xi z ≠ 0 := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · intro h0
    have hpos' : 0 < (starRingEnd ℂ z).im := by simp; linarith
    have h0' : deriv Xi (starRingEnd ℂ z) = 0 := by rw [deriv_Xi_conj, h0, map_zero]
    have hlt := xiLogDeriv_im_neg_of_im_pos hRH hpos'
    simp [xiLogDeriv, h0'] at hlt
  · intro h0
    have hlt := xiLogDeriv_im_neg_of_im_pos hRH hpos
    simp [xiLogDeriv, h0] at hlt

lemma xiRatio_im_pos_of_im_pos (hRH : RiemannHypothesis) {z : ℂ} (hz : 0 < z.im) :
    0 < (xiRatio z).im := by
  have hXi_ne : Xi z ≠ 0 := fun h0 => hz.ne' (Xi_zero_im_eq_zero hRH h0)
  have hd_ne : deriv Xi z ≠ 0 := deriv_Xi_ne_zero_of_im_ne_zero hRH hz.ne'
  have hG_ne : xiLogDeriv z ≠ 0 := div_ne_zero hd_ne hXi_ne
  have hinv : xiRatio z = (xiLogDeriv z)⁻¹ := by unfold xiRatio xiLogDeriv; rw [inv_div]
  rw [hinv, Complex.inv_im]
  have hlt := xiLogDeriv_im_neg_of_im_pos hRH hz
  have hns : 0 < Complex.normSq (xiLogDeriv z) := Complex.normSq_pos.mpr hG_ne
  exact div_pos (neg_pos.mpr hlt) hns

lemma xiRatio_im_neg_of_im_neg (hRH : RiemannHypothesis) {z : ℂ} (hz : z.im < 0) :
    (xiRatio z).im < 0 := by
  have hpos : 0 < (starRingEnd ℂ z).im := by simp; linarith
  have h := xiRatio_im_pos_of_im_pos hRH hpos
  rw [xiRatio_conj, Complex.conj_im] at h
  linarith

lemma xiRatio_im_mul_sin_nonneg (hRH : RiemannHypothesis) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    0 ≤ (xiRatio (circleMap 0 R θ)).im * Real.sin θ := by
  have him : (circleMap 0 R θ).im = R * Real.sin θ := by
    simp [circleMap, Complex.exp_ofReal_mul_I_im]
  rcases lt_trichotomy (Real.sin θ) 0 with hneg | hzero | hpos
  · have h1 : (circleMap 0 R θ).im < 0 := by rw [him]; nlinarith
    have h2 : (xiRatio (circleMap 0 R θ)).im < 0 := xiRatio_im_neg_of_im_neg hRH h1
    nlinarith
  · rw [hzero, mul_zero]
  · have h1 : 0 < (circleMap 0 R θ).im := by rw [him]; nlinarith
    have h2 : 0 < (xiRatio (circleMap 0 R θ)).im := xiRatio_im_pos_of_im_pos hRH h1
    nlinarith

lemma xiLogDeriv_hasSum_deriv (hRH : RiemannHypothesis) {x : ℝ} (hx : Xi (x : ℂ) ≠ 0) :
    HasSum (fun u : PosZeros =>
      -(xiMult u.1 : ℂ) * (((x : ℂ) - (u.1 : ℂ))⁻¹ ^ 2 + ((x : ℂ) + (u.1 : ℂ))⁻¹ ^ 2))
      (deriv xiLogDeriv (x : ℂ)) := by
  have hopen : IsOpen {w : ℂ | Xi w ≠ 0} :=
    isOpen_ne.preimage Xi_differentiable.continuous
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.mp hopen (x : ℂ) hx
  let δ : ℝ := min (δ₁ / 2) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  have hδ_le : δ ≤ δ₁ / 2 := min_le_left _ _
  have hdist_sub : ∀ (u : PosZeros) (w : ℂ), w ∈ ball (x : ℂ) δ → δ ≤ ‖w - (u.1 : ℂ)‖ := by
    intro u w hw
    have hu_not : (u.1 : ℂ) ∉ ball (x : ℂ) δ₁ := fun h => hδ₁ h u.2.2
    rw [mem_ball, dist_eq_norm] at hu_not hw
    have hge : δ₁ ≤ ‖(u.1 : ℂ) - (x : ℂ)‖ := not_lt.mp hu_not
    have htri : ‖(u.1 : ℂ) - (x : ℂ)‖ ≤ ‖(u.1 : ℂ) - w‖ + ‖w - (x : ℂ)‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le ((u.1 : ℂ) - w) (w - (x : ℂ))
    rw [norm_sub_rev (u.1 : ℂ) w] at htri
    linarith
  have hdist_add : ∀ (u : PosZeros) (w : ℂ), w ∈ ball (x : ℂ) δ → δ ≤ ‖w + (u.1 : ℂ)‖ := by
    intro u w hw
    have hu_not : -(u.1 : ℂ) ∉ ball (x : ℂ) δ₁ := fun h =>
      hδ₁ h (by rw [Xi_even]; exact u.2.2)
    rw [mem_ball, dist_eq_norm] at hu_not hw
    have hge : δ₁ ≤ ‖-(u.1 : ℂ) - (x : ℂ)‖ := not_lt.mp hu_not
    have htri : ‖-(u.1 : ℂ) - (x : ℂ)‖ ≤ ‖-(u.1 : ℂ) - w‖ + ‖w - (x : ℂ)‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (-(u.1 : ℂ) - w) (w - (x : ℂ))
    have hrev : ‖-(u.1 : ℂ) - w‖ = ‖w + (u.1 : ℂ)‖ := by
      rw [show -(u.1 : ℂ) - w = -(w + (u.1 : ℂ)) by ring, norm_neg]
    rw [hrev] at htri
    linarith
  let A : ℝ := 2 * (|x| + δ + 1)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let M : ℝ := max ((2 / δ) * A ^ 2) ((8 / 3 : ℝ) * (|x| + δ))
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hsumm_M : Summable (fun u : PosZeros => M * ((xiMult u.1 : ℝ) / u.1 ^ 2)) :=
    summable_posZeros_mult_div_sq.mul_left M
  let fn : PosZeros → ℂ → ℂ := fun u w =>
    (xiMult u.1 : ℂ) * (2 * w / (w ^ 2 - (u.1 : ℂ) ^ 2))
  have hsum_eq : ∀ w ∈ ball (x : ℂ) δ, (∑' u : PosZeros, fn u w) = xiLogDeriv w := by
    intro w hw
    have hw_ball : w ∈ ball (x : ℂ) δ₁ :=
      Metric.ball_subset_ball (by linarith) hw
    exact (Xi_logDeriv_hasSum hRH (hδ₁ hw_ball)).tsum_eq
  have hderiv_eq : deriv (fun w => ∑' u : PosZeros, fn u w) (x : ℂ) = deriv xiLogDeriv (x : ℂ) := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with w hw
    exact hsum_eq w hw
  rw [← hderiv_eq]
  have hhas : HasSum (fun u : PosZeros => deriv (fn u) (x : ℂ))
      (deriv (fun w => ∑' u : PosZeros, fn u w) (x : ℂ)) := by
    refine hasSum_deriv_of_summable_norm hsumm_M (fun u => ?_) isOpen_ball (fun u w hw => ?_)
      (mem_ball_self hδ_pos)
    · intro w hw
      have h1 : w - (u.1 : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by linarith [hdist_sub u w hw])
      have h2 : w + (u.1 : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by linarith [hdist_add u w hw])
      have hden : w ^ 2 - (u.1 : ℂ) ^ 2 ≠ 0 := by
        rw [show w ^ 2 - (u.1 : ℂ) ^ 2 = (w - (u.1 : ℂ)) * (w + (u.1 : ℂ)) by ring]
        exact mul_ne_zero h1 h2
      have hd : DifferentiableAt ℂ (fn u) w := by
        dsimp [fn]
        exact (differentiableAt_const _).mul
          (((differentiableAt_const _).mul differentiableAt_id).div
            ((differentiableAt_id.pow 2).sub (differentiableAt_const _)) hden)
      exact hd.differentiableWithinAt
    · dsimp [fn]
      rw [norm_mul, Complex.norm_natCast]
      have h1 : w - (u.1 : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by linarith [hdist_sub u w hw])
      have h2 : w + (u.1 : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by linarith [hdist_add u w hw])
      have hw_norm : ‖w‖ ≤ |x| + δ := by
        have hlt : ‖w - (x : ℂ)‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw
        have htri : ‖w‖ ≤ ‖w - (x : ℂ)‖ + ‖(x : ℂ)‖ := by
          simpa [sub_add_cancel] using norm_add_le (w - (x : ℂ)) (x : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at htri
        linarith
      have hbound : ‖2 * w / (w ^ 2 - (u.1 : ℂ) ^ 2)‖ ≤ M / u.1 ^ 2 := by
        by_cases huA : u.1 < A
        · rw [two_z_div_sq_sub_eq w h1 h2]
          have hinv1 : ‖(w - (u.1 : ℂ))⁻¹‖ ≤ 1 / δ := by
            rw [norm_inv, one_div]
            exact inv_anti₀ hδ_pos (hdist_sub u w hw)
          have hinv2 : ‖(w + (u.1 : ℂ))⁻¹‖ ≤ 1 / δ := by
            rw [norm_inv, one_div]
            exact inv_anti₀ hδ_pos (hdist_add u w hw)
          have hle1 : ‖(w - (u.1 : ℂ))⁻¹ + (w + (u.1 : ℂ))⁻¹‖ ≤ 2 / δ := by
            calc ‖(w - (u.1 : ℂ))⁻¹ + (w + (u.1 : ℂ))⁻¹‖
                ≤ ‖(w - (u.1 : ℂ))⁻¹‖ + ‖(w + (u.1 : ℂ))⁻¹‖ := norm_add_le _ _
              _ ≤ 1 / δ + 1 / δ := add_le_add hinv1 hinv2
              _ = 2 / δ := by ring
          have hle2 : (2 / δ) ≤ ((2 / δ) * A ^ 2) / u.1 ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos u.2.1)]
            have hsq : u.1 ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ u.2.1.le huA.le 2
            nlinarith [div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hδ_pos.le]
          exact hle1.trans (hle2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
        · have hu_ge : A ≤ u.1 := not_lt.mp huA
          have hwn : ‖w‖ ≤ u.1 / 2 := by dsimp [A] at hu_ge; linarith
          have hden_lb : (3 / 4 : ℝ) * u.1 ^ 2 ≤ ‖w ^ 2 - (u.1 : ℂ) ^ 2‖ := by
            have h1' : ‖(u.1 : ℂ) ^ 2‖ - ‖w ^ 2‖ ≤ ‖(u.1 : ℂ) ^ 2 - w ^ 2‖ :=
              norm_sub_norm_le _ _
            rw [norm_sub_rev, norm_pow, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg u.2.1.le] at h1'
            have hsq : ‖w‖ ^ 2 ≤ (u.1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hwn 2
            linarith
          rw [norm_div, norm_mul, Complex.norm_ofNat]
          have hle1 : 2 * ‖w‖ / ‖w ^ 2 - (u.1 : ℂ) ^ 2‖ ≤
              (2 * (|x| + δ)) / ((3 / 4 : ℝ) * u.1 ^ 2) :=
            div_le_div₀ (by positivity) (by linarith)
              (mul_pos (by norm_num) (sq_pos_of_pos u.2.1)) hden_lb
          have heq : (2 * (|x| + δ)) / ((3 / 4 : ℝ) * u.1 ^ 2) =
              ((8 / 3 : ℝ) * (|x| + δ)) / u.1 ^ 2 := by ring
          rw [heq] at hle1
          exact hle1.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      calc (xiMult u.1 : ℝ) * ‖2 * w / (w ^ 2 - (u.1 : ℂ) ^ 2)‖
          ≤ (xiMult u.1 : ℝ) * (M / u.1 ^ 2) :=
            mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
        _ = M * ((xiMult u.1 : ℝ) / u.1 ^ 2) := by ring
  refine hhas.congr_fun fun u => ?_
  have h1 : (x : ℂ) - (u.1 : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith [hdist_sub u (x : ℂ) (mem_ball_self hδ_pos)])
  have h2 : (x : ℂ) + (u.1 : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith [hdist_add u (x : ℂ) (mem_ball_self hδ_pos)])
  have hfeq : fn u =ᶠ[𝓝 (x : ℂ)] fun w =>
      (xiMult u.1 : ℂ) * ((w - (u.1 : ℂ))⁻¹ + (w + (u.1 : ℂ))⁻¹) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with w hw
    have hw1 : w - (u.1 : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by linarith [hdist_sub u w hw])
    have hw2 : w + (u.1 : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by linarith [hdist_add u w hw])
    dsimp [fn]
    rw [two_z_div_sq_sub_eq w hw1 hw2]
  rw [hfeq.deriv_eq]
  have hd1 : HasDerivAt (fun w : ℂ => (w - (u.1 : ℂ))⁻¹)
      (-(((x : ℂ) - (u.1 : ℂ))⁻¹ ^ 2)) (x : ℂ) := by
    have h0 := ((hasDerivAt_id (x : ℂ)).sub_const (u.1 : ℂ)).inv h1
    change HasDerivAt (fun w : ℂ => (w - (u.1 : ℂ))⁻¹) _ (x : ℂ) at h0
    convert h0 using 1
    dsimp only [id_eq]
    rw [inv_pow, neg_div, one_div]
  have hd2 : HasDerivAt (fun w : ℂ => (w + (u.1 : ℂ))⁻¹)
      (-(((x : ℂ) + (u.1 : ℂ))⁻¹ ^ 2)) (x : ℂ) := by
    have h0 := ((hasDerivAt_id (x : ℂ)).add_const (u.1 : ℂ)).inv h2
    change HasDerivAt (fun w : ℂ => (w + (u.1 : ℂ))⁻¹) _ (x : ℂ) at h0
    convert h0 using 1
    dsimp only [id_eq]
    rw [inv_pow, neg_div, one_div]
  have hd := (hd1.add hd2).const_mul (xiMult u.1 : ℂ)
  change HasDerivAt (fun w : ℂ => (xiMult u.1 : ℂ) * ((w - (u.1 : ℂ))⁻¹ + (w + (u.1 : ℂ))⁻¹))
    _ (x : ℂ) at hd
  rw [hd.deriv]
  ring

lemma deriv_xiLogDeriv_real_neg (hRH : RiemannHypothesis) {x : ℝ} (hx : Xi (x : ℂ) ≠ 0) :
    (deriv xiLogDeriv (x : ℂ)).re < 0 ∧ (deriv xiLogDeriv (x : ℂ)).im = 0 := by
  have hsum := xiLogDeriv_hasSum_deriv hRH hx
  have hre := (Complex.reCLM.hasSum hsum).neg
  simp only [Complex.reCLM_apply] at hre
  have him := Complex.imCLM.hasSum hsum
  simp only [Complex.imCLM_apply] at him
  have hterm : ∀ u : PosZeros,
      -(xiMult u.1 : ℂ) * (((x : ℂ) - (u.1 : ℂ))⁻¹ ^ 2 + ((x : ℂ) + (u.1 : ℂ))⁻¹ ^ 2) =
        ((-(xiMult u.1 : ℝ) * (((x - u.1)⁻¹) ^ 2 + ((x + u.1)⁻¹) ^ 2) : ℝ) : ℂ) := by
    intro u
    push_cast
    rfl
  constructor
  · have hnn : ∀ u : PosZeros,
        0 ≤ -(-(xiMult u.1 : ℂ) *
          (((x : ℂ) - (u.1 : ℂ))⁻¹ ^ 2 + ((x : ℂ) + (u.1 : ℂ))⁻¹ ^ 2)).re := by
      intro u
      rw [hterm u, Complex.ofReal_re]
      have : 0 ≤ (xiMult u.1 : ℝ) * ((x - u.1)⁻¹ ^ 2 + (x + u.1)⁻¹ ^ 2) := by positivity
      linarith
    let u₀ : PosZeros := ⟨posZeroSeq hRH 0, posZeroSeq_mem hRH 0⟩
    have hne_sub : x - u₀.1 ≠ 0 := by
      intro h0; apply hx
      have hxu : x = u₀.1 := sub_eq_zero.mp h0
      rw [hxu]; exact u₀.2.2
    have hpos₀ : 0 < -(-(xiMult u₀.1 : ℂ) *
        (((x : ℂ) - (u₀.1 : ℂ))⁻¹ ^ 2 + ((x : ℂ) + (u₀.1 : ℂ))⁻¹ ^ 2)).re := by
      rw [hterm u₀, Complex.ofReal_re]
      have hm : (0 : ℝ) < (xiMult u₀.1 : ℝ) :=
        Nat.cast_pos.mpr ((xiMult_pos_iff u₀.1).mpr u₀.2.2)
      have hsq : 0 < (x - u₀.1)⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hne_sub)
      have hsq2 : 0 ≤ (x + u₀.1)⁻¹ ^ 2 := sq_nonneg _
      nlinarith
    have hle := le_hasSum hre u₀ (fun u _ => hnn u)
    linarith
  · have hzero : (fun u : PosZeros =>
        (-(xiMult u.1 : ℂ) *
          (((x : ℂ) - (u.1 : ℂ))⁻¹ ^ 2 + ((x : ℂ) + (u.1 : ℂ))⁻¹ ^ 2)).im) = fun _ => 0 := by
      ext u; rw [hterm u, Complex.ofReal_im]
    rw [hzero] at him
    exact him.unique hasSum_zero

lemma xiLogDeriv_real_hasDerivAt {x : ℝ} (hx : Xi (x : ℂ) ≠ 0) :
    HasDerivAt (fun t : ℝ => (xiLogDeriv (t : ℂ)).re) (deriv xiLogDeriv (x : ℂ)).re x := by
  have hd_Xi : DifferentiableAt ℂ Xi (x : ℂ) := Xi_differentiable (x : ℂ)
  have hd_dXi : DifferentiableAt ℂ (deriv Xi) (x : ℂ) :=
    (Xi_analyticOnNhd.deriv (x : ℂ) (Set.mem_univ _)).differentiableAt
  have hd_G : DifferentiableAt ℂ xiLogDeriv (x : ℂ) := hd_dXi.div hd_Xi hx
  have h1 : HasDerivAt (fun t : ℝ => xiLogDeriv (t : ℂ)) (deriv xiLogDeriv (x : ℂ)) x := by
    simpa using hd_G.hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => (xiLogDeriv (t : ℂ)).re)
      (deriv xiLogDeriv (x : ℂ)).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
  exact h2

lemma xiLogDeriv_real_strictAntiOn (hRH : RiemannHypothesis) {a b : ℝ}
    (hzero : ∀ x ∈ Set.Ioo a b, Xi (x : ℂ) ≠ 0) :
    StrictAntiOn (fun t : ℝ => (xiLogDeriv (t : ℂ)).re) (Set.Ioo a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo a b) ?_ ?_
  · intro x hx
    exact (xiLogDeriv_real_hasDerivAt (hzero x hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(xiLogDeriv_real_hasDerivAt (hzero x hx)).deriv]
    exact (deriv_xiLogDeriv_real_neg hRH (hzero x hx)).1

lemma deriv_Xi_ne_zero_on_Ioo_zero_first (hRH : RiemannHypothesis) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < posZeroSeq hRH 0) : deriv Xi (x : ℂ) ≠ 0 := by
  have hXi_ne : Xi (x : ℂ) ≠ 0 := fun h0 =>
    not_le.mpr hx1 (posZeroSeq_zero_le hRH ⟨hx0, h0⟩)
  have hsum := (Complex.reCLM.hasSum (Xi_logDeriv_hasSum hRH hXi_ne)).neg
  simp only [Complex.reCLM_apply] at hsum
  have hterm : ∀ u : PosZeros,
      -((xiMult u.1 : ℂ) * (2 * (x : ℂ) / ((x : ℂ) ^ 2 - (u.1 : ℂ) ^ 2))).re =
        (xiMult u.1 : ℝ) * (2 * x / (u.1 ^ 2 - x ^ 2)) := by
    intro u
    have heq : (xiMult u.1 : ℂ) * (2 * (x : ℂ) / ((x : ℂ) ^ 2 - (u.1 : ℂ) ^ 2)) =
        (((xiMult u.1 : ℝ) * (2 * x / (x ^ 2 - u.1 ^ 2)) : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.ofReal_re]
    have hneg_div : -(2 * x / (x ^ 2 - u.1 ^ 2)) = 2 * x / (u.1 ^ 2 - x ^ 2) := by
      rw [← div_neg]; congr 1; ring
    rw [show -((xiMult u.1 : ℝ) * (2 * x / (x ^ 2 - u.1 ^ 2))) =
      (xiMult u.1 : ℝ) * -(2 * x / (x ^ 2 - u.1 ^ 2)) by ring, hneg_div]
  have hnn : ∀ u : PosZeros,
      0 ≤ -((xiMult u.1 : ℂ) * (2 * (x : ℂ) / ((x : ℂ) ^ 2 - (u.1 : ℂ) ^ 2))).re := by
    intro u
    rw [hterm u]
    have hlt : x < u.1 := lt_of_lt_of_le hx1 (posZeroSeq_zero_le hRH u.2)
    have hden : 0 < u.1 ^ 2 - x ^ 2 := by nlinarith
    positivity
  let u₀ : PosZeros := ⟨posZeroSeq hRH 0, posZeroSeq_mem hRH 0⟩
  have hpos₀ : 0 < -((xiMult u₀.1 : ℂ) * (2 * (x : ℂ) / ((x : ℂ) ^ 2 - (u₀.1 : ℂ) ^ 2))).re := by
    rw [hterm u₀]
    have hm : (0 : ℝ) < (xiMult u₀.1 : ℝ) :=
      Nat.cast_pos.mpr ((xiMult_pos_iff u₀.1).mpr u₀.2.2)
    have hden : 0 < u₀.1 ^ 2 - x ^ 2 := by nlinarith
    positivity
  have hle := le_hasSum hsum u₀ (fun u _ => hnn u)
  intro hd
  have : (deriv Xi (x : ℂ) / Xi (x : ℂ)).re = 0 := by simp [hd]
  linarith

lemma exists_unique_pole_in_Ioo (hRH : RiemannHypothesis) (j : ℕ) :
    ∃! a : ℝ, a ∈ Set.Ioo (posZeroSeq hRH j) (posZeroSeq hRH (j + 1)) ∧
      deriv Xi (a : ℂ) = 0 := by
  let L := posZeroSeq hRH j
  let U := posZeroSeq hRH (j + 1)
  have hL_pos : 0 < L := posZeroSeq_pos hRH j
  have hLU : L < U := posZeroSeq_strictMono hRH (Nat.lt_succ_self j)
  have hU_pos : 0 < U := lt_trans hL_pos hLU
  have hXi_ne_Ioo : ∀ x ∈ Set.Ioo L U, Xi (x : ℂ) ≠ 0 := by
    intro x hx h0
    have hmem : x ∈ PosZeros := ⟨lt_trans hL_pos hx.1, h0⟩
    exact not_le.mpr hx.2 (posZeroSeq_succ_le hRH j hmem hx.1)
  have hanti := xiLogDeriv_real_strictAntiOn hRH hXi_ne_Ioo
  let S0 : ℝ := ∑' u : PosZeros, (xiMult u.1 : ℝ) / u.1 ^ 2
  have hS0_nn : 0 ≤ S0 := tsum_nonneg fun u => by positivity
  -- Helper: real-axis HasSum for `(xiLogDeriv (x : ℂ)).re`
  have hG_re_sum : ∀ x ∈ Set.Ioo L U,
      HasSum (fun u : PosZeros => (xiMult u.1 : ℝ) * (2 * x / (x ^ 2 - u.1 ^ 2)))
        (xiLogDeriv (x : ℂ)).re := by
    intro x hx
    have h := Complex.reCLM.hasSum (Xi_logDeriv_hasSum hRH (hXi_ne_Ioo x hx))
    simp only [Complex.reCLM_apply] at h
    refine h.congr_fun fun u => ?_
    have heq : (xiMult u.1 : ℂ) * (2 * (x : ℂ) / ((x : ℂ) ^ 2 - (u.1 : ℂ) ^ 2)) =
        (((xiMult u.1 : ℝ) * (2 * x / (x ^ 2 - u.1 ^ 2)) : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.ofReal_re]
  -- Point x₁ near L⁺ with (xiLogDeriv x₁).re > 0
  let B1 : ℝ := (4 * U ^ 2 / (U - L)) * S0
  have hB1_nn : 0 ≤ B1 := mul_nonneg (div_nonneg (by positivity) (by linarith)) hS0_nn
  let δ1 : ℝ := min ((U - L) / 2) (1 / (B1 + 2))
  have hδ1_pos : 0 < δ1 := lt_min (by linarith) (by positivity)
  let x₁ : ℝ := L + δ1
  have hx1_mem : x₁ ∈ Set.Ioo L U := ⟨by linarith, by
    have : δ1 ≤ (U - L) / 2 := min_le_left _ _
    linarith⟩
  have hx1_le_mid : x₁ ≤ (L + U) / 2 := by
    have : δ1 ≤ (U - L) / 2 := min_le_left _ _
    linarith
  have hx1_pos : 0 < (xiLogDeriv (x₁ : ℂ)).re := by
    let uL : PosZeros := ⟨L, posZeroSeq_mem hRH j⟩
    have hsum1 := hG_re_sum x₁ hx1_mem
    have hsum_maj : Summable (fun u : PosZeros =>
        (4 * U ^ 2 / (U - L)) * ((xiMult u.1 : ℝ) / u.1 ^ 2)) :=
      summable_posZeros_mult_div_sq.mul_left _
    let f1 : PosZeros → ℝ := fun u => (xiMult u.1 : ℝ) * (2 * x₁ / (x₁ ^ 2 - u.1 ^ 2))
    let g1 : PosZeros → ℝ := fun u =>
      if u = uL then f1 uL else -((4 * U ^ 2 / (U - L)) * ((xiMult u.1 : ℝ) / u.1 ^ 2))
    have hg1_le : ∀ u : PosZeros, g1 u ≤ f1 u := by
      intro u
      by_cases hu : u = uL
      · simp [g1, hu]
      · simp only [g1, hu, ↓reduceIte, f1]
        by_cases hlt : u.1 < L
        · have hpos_f : 0 ≤ (xiMult u.1 : ℝ) * (2 * x₁ / (x₁ ^ 2 - u.1 ^ 2)) := by
            have hx1_gt : u.1 < x₁ := lt_trans hlt hx1_mem.1
            have hden : 0 < x₁ ^ 2 - u.1 ^ 2 := by nlinarith [u.2.1]
            have hx1_p : 0 < x₁ := lt_trans hL_pos hx1_mem.1
            positivity
          have hneg_g : -((4 * U ^ 2 / (U - L)) * ((xiMult u.1 : ℝ) / u.1 ^ 2)) ≤ 0 :=
            neg_nonpos.mpr (mul_nonneg (div_nonneg (by positivity) (by linarith)) (by positivity))
          exact hneg_g.trans hpos_f
        · have hu_gt : L < u.1 := lt_of_le_of_ne (not_lt.mp hlt) fun h => hu (Subtype.ext h.symm)
          have hu_ge_U : U ≤ u.1 := posZeroSeq_succ_le hRH j u.2 hu_gt
          have hden_lb : ((U - L) / (2 * U)) * u.1 ^ 2 ≤ u.1 ^ 2 - x₁ ^ 2 := by
            have hsub : ((U - L) / (2 * U)) * u.1 ≤ u.1 - x₁ := by
              have h1 : (L + U) / 2 = (1 - (U - L) / (2 * U)) * U := by
                field_simp [hU_pos.ne']; ring
              have hcoef : 0 ≤ 1 - (U - L) / (2 * U) := by
                rw [sub_nonneg, div_le_one (by positivity)]; linarith
              have h2 : x₁ ≤ (1 - (U - L) / (2 * U)) * u.1 :=
                hx1_le_mid.trans (h1 ▸ mul_le_mul_of_nonneg_left hu_ge_U hcoef)
              linarith
            have hadd : u.1 ≤ u.1 + x₁ := by linarith [lt_trans hL_pos hx1_mem.1]
            have hprod : ((U - L) / (2 * U)) * u.1 * u.1 ≤ (u.1 - x₁) * (u.1 + x₁) :=
              mul_le_mul hsub hadd u.2.1.le (by linarith [lt_of_lt_of_le hx1_mem.2 hu_ge_U])
            nlinarith
          have hden_pos : 0 < u.1 ^ 2 - x₁ ^ 2 :=
            lt_of_lt_of_le (mul_pos (div_pos (by linarith) (by positivity)) (sq_pos_of_pos u.2.1))
              hden_lb
          have habs : 2 * x₁ / (u.1 ^ 2 - x₁ ^ 2) ≤ (4 * U ^ 2 / (U - L)) / u.1 ^ 2 := by
            calc 2 * x₁ / (u.1 ^ 2 - x₁ ^ 2)
                ≤ 2 * U / (((U - L) / (2 * U)) * u.1 ^ 2) :=
                  div_le_div₀ (by positivity) (by linarith [hx1_mem.2])
                    (mul_pos (div_pos (by linarith) (by positivity)) (sq_pos_of_pos u.2.1)) hden_lb
              _ = (4 * U ^ 2 / (U - L)) / u.1 ^ 2 := by
                  field_simp [hU_pos.ne', (show U - L ≠ 0 by linarith), u.2.1.ne']; ring
          have heq_neg : 2 * x₁ / (x₁ ^ 2 - u.1 ^ 2) = -(2 * x₁ / (u.1 ^ 2 - x₁ ^ 2)) := by
            rw [← div_neg]; congr 1; ring
          rw [heq_neg]
          have hmul := mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg (α := ℝ) (xiMult u.1))
          have hrhs : (xiMult u.1 : ℝ) * ((4 * U ^ 2 / (U - L)) / u.1 ^ 2) =
              (4 * U ^ 2 / (U - L)) * ((xiMult u.1 : ℝ) / u.1 ^ 2) := by ring
          linarith
    have hg1_summ : Summable g1 := by
      have hbase : Summable (fun u : PosZeros =>
          -((4 * U ^ 2 / (U - L)) * ((xiMult u.1 : ℝ) / u.1 ^ 2))) := hsum_maj.neg
      have hdiff : Summable (fun u : PosZeros =>
          g1 u - (-((4 * U ^ 2 / (U - L)) * ((xiMult u.1 : ℝ) / u.1 ^ 2)))) := by
        refine summable_of_ne_finset_zero (s := {uL}) fun u hu => ?_
        have hne : u ≠ uL := by simpa using hu
        simp [g1, hne]
      simpa using hdiff.add hbase
    have hts_le : ∑' u : PosZeros, g1 u ≤ (xiLogDeriv (x₁ : ℂ)).re := by
      rw [← hsum1.tsum_eq]
      exact hg1_summ.tsum_le_tsum hg1_le hsum1.summable
    have hg1_ge : f1 uL - B1 ≤ ∑' u : PosZeros, g1 u := by
      have hbase : Summable (fun u : PosZeros =>
          -((4 * U ^ 2 / (U - L)) * ((xiMult u.1 : ℝ) / u.1 ^ 2))) := hsum_maj.neg
      have hts_base : ∑' u : PosZeros,
          (-((4 * U ^ 2 / (U - L)) * ((xiMult u.1 : ℝ) / u.1 ^ 2))) = -B1 := by
        rw [tsum_neg, tsum_mul_left]
      have hcmp : ∀ u : PosZeros,
          (if u = uL then f1 uL else 0) +
            (-((4 * U ^ 2 / (U - L)) * ((xiMult u.1 : ℝ) / u.1 ^ 2))) ≤ g1 u := by
        intro u
        by_cases hu : u = uL
        · subst hu
          simp only [g1, ↓reduceIte]
          have hnn : 0 ≤ (4 * U ^ 2 / (U - L)) * ((xiMult uL.1 : ℝ) / uL.1 ^ 2) :=
            mul_nonneg (div_nonneg (by positivity) (by linarith)) (by positivity)
          linarith
        · simp [g1, hu]
      have hsing : Summable (fun u : PosZeros => if u = uL then f1 uL else 0) :=
        summable_of_ne_finset_zero (s := {uL}) fun u hu => by
          have hne : u ≠ uL := by simpa using hu
          simp [hne]
      have hsum_add := (hsing.add hbase).tsum_le_tsum hcmp hg1_summ
      rw [hsing.tsum_add hbase, tsum_ite_eq, hts_base] at hsum_add
      linarith
    have hf1_lb : B1 + 2 ≤ f1 uL := by
      dsimp [f1, uL]
      have hm1 : (1 : ℝ) ≤ (xiMult L : ℝ) :=
        Nat.one_le_cast.mpr ((xiMult_pos_iff L).mpr (posZeroSeq_Xi_zero hRH j))
      have hfrac : 1 / δ1 ≤ 2 * x₁ / (x₁ ^ 2 - L ^ 2) := by
        have hsq : x₁ ^ 2 - L ^ 2 = δ1 * (x₁ + L) := by dsimp [x₁]; ring
        rw [hsq, div_le_div_iff₀ hδ1_pos (mul_pos hδ1_pos (by linarith))]
        nlinarith [hx1_mem.1]
      have hinv : B1 + 2 ≤ 1 / δ1 := by
        have hle : δ1 ≤ 1 / (B1 + 2) := min_le_right _ _
        rw [le_div_iff₀ hδ1_pos]
        have := (le_div_iff₀ (show 0 < B1 + 2 by linarith)).mp hle
        linarith
      have h1 : 1 / δ1 ≤ (xiMult L : ℝ) * (2 * x₁ / (x₁ ^ 2 - L ^ 2)) := by
        calc 1 / δ1 ≤ 1 * (2 * x₁ / (x₁ ^ 2 - L ^ 2)) := by linarith
          _ ≤ (xiMult L : ℝ) * (2 * x₁ / (x₁ ^ 2 - L ^ 2)) :=
            mul_le_mul_of_nonneg_right hm1 (by linarith [hinv])
      linarith
    linarith
  -- Point x₂ near U⁻ with (xiLogDeriv x₂).re < 0
  have hmid_sq : 0 < ((L + U) / 2) ^ 2 - L ^ 2 := by nlinarith
  let C2 : ℝ := 2 * U * L ^ 2 / (((L + U) / 2) ^ 2 - L ^ 2)
  have hC2_pos : 0 < C2 := div_pos (by positivity) hmid_sq
  let B2 : ℝ := C2 * S0
  have hB2_nn : 0 ≤ B2 := mul_nonneg hC2_pos.le hS0_nn
  let δ2 : ℝ := min ((U - L) / 2) ((L / U) / (B2 + 2))
  have hδ2_pos : 0 < δ2 := lt_min (by linarith) (div_pos (div_pos hL_pos hU_pos) (by linarith))
  let x₂ : ℝ := U - δ2
  have hx2_mem : x₂ ∈ Set.Ioo L U := ⟨by
    have : δ2 ≤ (U - L) / 2 := min_le_left _ _
    linarith, by linarith⟩
  have hx2_ge_mid : (L + U) / 2 ≤ x₂ := by
    have : δ2 ≤ (U - L) / 2 := min_le_left _ _
    linarith
  have hx2_neg : (xiLogDeriv (x₂ : ℂ)).re < 0 := by
    let uU : PosZeros := ⟨U, posZeroSeq_mem hRH (j + 1)⟩
    have hsum2 := hG_re_sum x₂ hx2_mem
    have hsum_maj : Summable (fun u : PosZeros => C2 * ((xiMult u.1 : ℝ) / u.1 ^ 2)) :=
      summable_posZeros_mult_div_sq.mul_left C2
    let f2 : PosZeros → ℝ := fun u => (xiMult u.1 : ℝ) * (2 * x₂ / (x₂ ^ 2 - u.1 ^ 2))
    let g2 : PosZeros → ℝ := fun u =>
      if u = uU then f2 uU else C2 * ((xiMult u.1 : ℝ) / u.1 ^ 2)
    have hf2_le : ∀ u : PosZeros, f2 u ≤ g2 u := by
      intro u
      by_cases hu : u = uU
      · simp [g2, hu]
      · simp only [g2, hu, ↓reduceIte, f2]
        by_cases hgt : U < u.1
        · have hneg_f : (xiMult u.1 : ℝ) * (2 * x₂ / (x₂ ^ 2 - u.1 ^ 2)) ≤ 0 := by
            have hx2_lt : x₂ < u.1 := lt_trans hx2_mem.2 hgt
            have hden : x₂ ^ 2 - u.1 ^ 2 < 0 := by nlinarith [lt_trans hL_pos hx2_mem.1]
            have hdiv : 2 * x₂ / (x₂ ^ 2 - u.1 ^ 2) ≤ 0 :=
              div_nonpos_of_nonneg_of_nonpos (by linarith [lt_trans hL_pos hx2_mem.1]) hden.le
            exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hdiv
          exact hneg_f.trans (mul_nonneg hC2_pos.le (by positivity))
        · have hu_lt : u.1 < U := lt_of_le_of_ne (not_lt.mp hgt) fun h => hu (Subtype.ext h)
          have hu_le_L : u.1 ≤ L := by
            by_contra hnot
            exact not_le.mpr hu_lt (posZeroSeq_succ_le hRH j u.2 (not_le.mp hnot))
          have hden_lb : ((L + U) / 2) ^ 2 - L ^ 2 ≤ x₂ ^ 2 - u.1 ^ 2 := by
            have h1 : ((L + U) / 2) ^ 2 ≤ x₂ ^ 2 :=
              pow_le_pow_left₀ (by linarith) hx2_ge_mid 2
            have h2 : u.1 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ u.2.1.le hu_le_L 2
            linarith
          have hfrac : 2 * x₂ / (x₂ ^ 2 - u.1 ^ 2) ≤ C2 / u.1 ^ 2 := by
            have h1 : 2 * x₂ / (x₂ ^ 2 - u.1 ^ 2) ≤ 2 * U / (((L + U) / 2) ^ 2 - L ^ 2) :=
              div_le_div₀ (by positivity) (by linarith [hx2_mem.2]) hmid_sq hden_lb
            have h2 : 2 * U / (((L + U) / 2) ^ 2 - L ^ 2) ≤ C2 / u.1 ^ 2 := by
              rw [le_div_iff₀ (sq_pos_of_pos u.2.1)]
              have hsq : u.1 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ u.2.1.le hu_le_L 2
              dsimp [C2]
              have := mul_le_mul_of_nonneg_left hsq
                (div_nonneg (show 0 ≤ 2 * U by positivity) hmid_sq.le)
              linarith [show 2 * U * L ^ 2 / (((L + U) / 2) ^ 2 - L ^ 2) =
                2 * U / (((L + U) / 2) ^ 2 - L ^ 2) * L ^ 2 by ring]
            exact h1.trans h2
          calc (xiMult u.1 : ℝ) * (2 * x₂ / (x₂ ^ 2 - u.1 ^ 2))
              ≤ (xiMult u.1 : ℝ) * (C2 / u.1 ^ 2) :=
                mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
            _ = C2 * ((xiMult u.1 : ℝ) / u.1 ^ 2) := by ring
    have hg2_summ : Summable g2 := by
      have hdiff : Summable (fun u : PosZeros =>
          g2 u - C2 * ((xiMult u.1 : ℝ) / u.1 ^ 2)) := by
        refine summable_of_ne_finset_zero (s := {uU}) fun u hu => ?_
        have hne : u ≠ uU := by simpa using hu
        simp [g2, hne]
      simpa using hdiff.add hsum_maj
    have hts_le : (xiLogDeriv (x₂ : ℂ)).re ≤ ∑' u : PosZeros, g2 u := by
      rw [← hsum2.tsum_eq]
      exact hsum2.summable.tsum_le_tsum hf2_le hg2_summ
    have hg2_le : ∑' u : PosZeros, g2 u ≤ f2 uU + B2 := by
      have hts_base : ∑' u : PosZeros, C2 * ((xiMult u.1 : ℝ) / u.1 ^ 2) = B2 := by
        rw [tsum_mul_left]
      have hcmp : ∀ u : PosZeros,
          g2 u ≤ (if u = uU then f2 uU else 0) + C2 * ((xiMult u.1 : ℝ) / u.1 ^ 2) := by
        intro u
        by_cases hu : u = uU
        · subst hu
          simp only [g2, ↓reduceIte]
          have hnn : 0 ≤ C2 * ((xiMult uU.1 : ℝ) / uU.1 ^ 2) :=
            mul_nonneg hC2_pos.le (by positivity)
          linarith
        · simp [g2, hu]
      have hsing : Summable (fun u : PosZeros => if u = uU then f2 uU else 0) :=
        summable_of_ne_finset_zero (s := {uU}) fun u hu => by
          have hne : u ≠ uU := by simpa using hu
          simp [hne]
      have hsum_add := hg2_summ.tsum_le_tsum hcmp (hsing.add hsum_maj)
      rw [hsing.tsum_add hsum_maj, tsum_ite_eq, hts_base] at hsum_add
      exact hsum_add
    have hf2_ub : f2 uU ≤ -(B2 + 2) := by
      dsimp [f2, uU]
      have hm1 : (1 : ℝ) ≤ (xiMult U : ℝ) :=
        Nat.one_le_cast.mpr ((xiMult_pos_iff U).mpr (posZeroSeq_Xi_zero hRH (j + 1)))
      have hsq : U ^ 2 - x₂ ^ 2 = δ2 * (U + x₂) := by dsimp [x₂]; ring
      have hfrac : (L / U) / δ2 ≤ 2 * x₂ / (U ^ 2 - x₂ ^ 2) := by
        rw [hsq, div_le_div_iff₀ hδ2_pos (mul_pos hδ2_pos (by linarith [hx2_mem.1]))]
        have h1 : (L / U) * (U + x₂) ≤ 2 * x₂ := by
          have hU_mul : L * (U + x₂) ≤ 2 * x₂ * U := by nlinarith [hx2_mem.1, hx2_mem.2]
          rw [div_mul_eq_mul_div, div_le_iff₀ hU_pos]
          linarith
        nlinarith
      have hinv : B2 + 2 ≤ (L / U) / δ2 := by
        have hle : δ2 ≤ (L / U) / (B2 + 2) := min_le_right _ _
        rw [le_div_iff₀ hδ2_pos]
        have := (le_div_iff₀ (show 0 < B2 + 2 by linarith)).mp hle
        linarith
      have heq_neg : 2 * x₂ / (x₂ ^ 2 - U ^ 2) = -(2 * x₂ / (U ^ 2 - x₂ ^ 2)) := by
        rw [← div_neg]; congr 1; ring
      rw [heq_neg]
      have hpos_fr : 0 ≤ 2 * x₂ / (U ^ 2 - x₂ ^ 2) := by linarith
      have h1 : B2 + 2 ≤ (xiMult U : ℝ) * (2 * x₂ / (U ^ 2 - x₂ ^ 2)) := by
        calc B2 + 2 ≤ 1 * (2 * x₂ / (U ^ 2 - x₂ ^ 2)) := by linarith
          _ ≤ (xiMult U : ℝ) * (2 * x₂ / (U ^ 2 - x₂ ^ 2)) :=
            mul_le_mul_of_nonneg_right hm1 hpos_fr
      linarith [show (xiMult U : ℝ) * -(2 * x₂ / (U ^ 2 - x₂ ^ 2)) =
        -((xiMult U : ℝ) * (2 * x₂ / (U ^ 2 - x₂ ^ 2))) by ring]
    linarith
  -- Apply intermediate value theorem on [x₁, x₂] ⊆ (L, U)
  have hx12 : x₁ ≤ x₂ := le_trans hx1_le_mid hx2_ge_mid
  have hcont : ContinuousOn (fun t : ℝ => (xiLogDeriv (t : ℂ)).re) (Set.Icc x₁ x₂) := by
    intro t ht
    have ht_mem : t ∈ Set.Ioo L U :=
      ⟨lt_of_lt_of_le hx1_mem.1 ht.1, lt_of_le_of_lt ht.2 hx2_mem.2⟩
    exact (xiLogDeriv_real_hasDerivAt (hXi_ne_Ioo t ht_mem)).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc ((xiLogDeriv (x₂ : ℂ)).re) ((xiLogDeriv (x₁ : ℂ)).re) :=
    ⟨le_of_lt hx2_neg, le_of_lt hx1_pos⟩
  obtain ⟨a, ha_icc, ha_eq⟩ := intermediate_value_Icc' hx12 hcont h0_mem
  have ha_mem : a ∈ Set.Ioo L U :=
    ⟨lt_of_lt_of_le hx1_mem.1 ha_icc.1, lt_of_le_of_lt ha_icc.2 hx2_mem.2⟩
  have ha_G0 : xiLogDeriv (a : ℂ) = 0 :=
    Complex.ext (by simpa using ha_eq) (by simpa using xiLogDeriv_real_im a)
  have ha_d0 : deriv Xi (a : ℂ) = 0 :=
    (div_eq_zero_iff.mp ha_G0).resolve_right (hXi_ne_Ioo a ha_mem)
  refine ⟨a, ⟨ha_mem, ha_d0⟩, ?_⟩
  rintro y ⟨hy_mem, hy_d0⟩
  have hy_re : (xiLogDeriv (y : ℂ)).re = 0 := by simp [xiLogDeriv, hy_d0]
  have ha_re : (xiLogDeriv (a : ℂ)).re = 0 := by simp [xiLogDeriv, ha_d0]
  exact hanti.injOn hy_mem ha_mem (hy_re.trans ha_re.symm)

noncomputable def poleSeq (hRH : RiemannHypothesis) (j : ℕ) : ℝ :=
  Classical.choose (exists_unique_pole_in_Ioo hRH j)

lemma poleSeq_spec (hRH : RiemannHypothesis) (j : ℕ) :
    (poleSeq hRH j ∈ Set.Ioo (posZeroSeq hRH j) (posZeroSeq hRH (j + 1)) ∧
      deriv Xi (poleSeq hRH j : ℂ) = 0) ∧
    ∀ y, y ∈ Set.Ioo (posZeroSeq hRH j) (posZeroSeq hRH (j + 1)) ∧ deriv Xi (y : ℂ) = 0 →
      y = poleSeq hRH j :=
  Classical.choose_spec (exists_unique_pole_in_Ioo hRH j)

lemma poleSeq_gt_posZero (hRH : RiemannHypothesis) (j : ℕ) :
    posZeroSeq hRH j < poleSeq hRH j :=
  (poleSeq_spec hRH j).1.1.1

lemma poleSeq_lt_posZero_succ (hRH : RiemannHypothesis) (j : ℕ) :
    poleSeq hRH j < posZeroSeq hRH (j + 1) :=
  (poleSeq_spec hRH j).1.1.2

lemma poleSeq_deriv_zero (hRH : RiemannHypothesis) (j : ℕ) :
    deriv Xi (poleSeq hRH j : ℂ) = 0 :=
  (poleSeq_spec hRH j).1.2

lemma poleSeq_pos (hRH : RiemannHypothesis) (j : ℕ) : 0 < poleSeq hRH j :=
  lt_trans (posZeroSeq_pos hRH j) (poleSeq_gt_posZero hRH j)

lemma poleSeq_Xi_ne_zero (hRH : RiemannHypothesis) (j : ℕ) :
    Xi (poleSeq hRH j : ℂ) ≠ 0 := by
  intro h0
  have hmem : poleSeq hRH j ∈ PosZeros := ⟨poleSeq_pos hRH j, h0⟩
  exact not_le.mpr (poleSeq_lt_posZero_succ hRH j)
    (posZeroSeq_succ_le hRH j hmem (poleSeq_gt_posZero hRH j))

lemma poleSeq_strictMono (hRH : RiemannHypothesis) : StrictMono (poleSeq hRH) :=
  strictMono_nat_of_lt_succ fun j =>
    lt_trans (poleSeq_lt_posZero_succ hRH j) (poleSeq_gt_posZero hRH (j + 1))

lemma poleSeq_tendsto_atTop (hRH : RiemannHypothesis) : Tendsto (poleSeq hRH) atTop atTop :=
  tendsto_atTop_mono (fun j => le_of_lt (poleSeq_gt_posZero hRH j)) (posZeroSeq_tendsto_atTop hRH)

lemma isPole_iff_poleSeq (hRH : RiemannHypothesis) (z : ℂ) :
    IsPole z ↔ z = 0 ∨ ∃ j : ℕ, z = (poleSeq hRH j : ℂ) ∨ z = -(poleSeq hRH j : ℂ) := by
  constructor
  · rintro ⟨hd, hXi⟩
    have him : z.im = 0 := by
      by_contra hne
      exact deriv_Xi_ne_zero_of_im_ne_zero hRH hne hd
    have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    by_cases hx0 : z.re = 0
    · exact Or.inl (by rw [hzr, hx0, Complex.ofReal_zero])
    · right
      let t : ℝ := |z.re|
      have ht_pos : 0 < t := abs_pos.mpr hx0
      have ht_d0 : deriv Xi (t : ℂ) = 0 := by
        rcases lt_or_gt_of_ne hx0 with hneg | hpos
        · have : (t : ℂ) = -z := by
            rw [hzr]; dsimp [t]; rw [abs_of_neg hneg, Complex.ofReal_neg]
          rw [this, deriv_Xi_odd, hd, neg_zero]
        · have : (t : ℂ) = z := by rw [hzr]; dsimp [t]; rw [abs_of_pos hpos]
          rw [this]; exact hd
      have ht_Xi : Xi (t : ℂ) ≠ 0 := by
        rcases lt_or_gt_of_ne hx0 with hneg | hpos
        · have : (t : ℂ) = -z := by
            rw [hzr]; dsimp [t]; rw [abs_of_neg hneg, Complex.ofReal_neg]
          rw [this, Xi_even]; exact hXi
        · have : (t : ℂ) = z := by rw [hzr]; dsimp [t]; rw [abs_of_pos hpos]
          rw [this]; exact hXi
      have ht_gt0 : posZeroSeq hRH 0 < t := by
        by_contra hle
        have hle' : t ≤ posZeroSeq hRH 0 := not_lt.mp hle
        rcases eq_or_lt_of_le hle' with heq | hlt
        · exact ht_Xi (heq ▸ posZeroSeq_Xi_zero hRH 0)
        · exact deriv_Xi_ne_zero_on_Ioo_zero_first hRH ht_pos hlt ht_d0
      have hex : ∃ m : ℕ, t < posZeroSeq hRH m := by
        obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (posZeroSeq_tendsto_atTop hRH)) (t + 1)
        exact ⟨N, by linarith [hN N le_rfl]⟩
      classical
      let m := Nat.find hex
      have hm_lt : t < posZeroSeq hRH m := Nat.find_spec hex
      have hm_ne0 : m ≠ 0 := by
        intro h0; rw [h0] at hm_lt; linarith
      obtain ⟨j, hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
      rw [hj_eq] at hm_lt
      have hj_le : posZeroSeq hRH j ≤ t := not_lt.mp (Nat.find_min hex (by omega : j < m))
      have hj_lt : posZeroSeq hRH j < t := lt_of_le_of_ne hj_le fun h =>
        ht_Xi (h ▸ posZeroSeq_Xi_zero hRH j)
      have ht_eq : t = poleSeq hRH j :=
        (poleSeq_spec hRH j).2 t ⟨⟨hj_lt, hm_lt⟩, ht_d0⟩
      refine ⟨j, ?_⟩
      rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · right
        have : z.re = -t := by dsimp [t]; rw [abs_of_neg hneg, neg_neg]
        rw [hzr, this, ht_eq, Complex.ofReal_neg]
      · left
        have : z.re = t := by dsimp [t]; rw [abs_of_pos hpos]
        rw [hzr, this, ht_eq]
  · rintro (rfl | ⟨j, rfl | rfl⟩)
    · exact ⟨deriv_Xi_zero, Xi_zero_ne_zero⟩
    · exact ⟨poleSeq_deriv_zero hRH j, poleSeq_Xi_ne_zero hRH j⟩
    · exact ⟨by rw [deriv_Xi_odd, poleSeq_deriv_zero hRH j, neg_zero],
        by rw [Xi_even]; exact poleSeq_Xi_ne_zero hRH j⟩

lemma Xi_div_deriv2_at_pole (hRH : RiemannHypothesis) {x : ℝ} (hXi : Xi (x : ℂ) ≠ 0)
    (hd : deriv Xi (x : ℂ) = 0) :
    (Xi (x : ℂ) / deriv (deriv Xi) (x : ℂ)).im = 0 ∧
      (Xi (x : ℂ) / deriv (deriv Xi) (x : ℂ)).re < 0 ∧
      deriv (deriv Xi) (x : ℂ) ≠ 0 := by
  have hd_Xi : HasDerivAt Xi (deriv Xi (x : ℂ)) (x : ℂ) := (Xi_differentiable (x : ℂ)).hasDerivAt
  have hd_dXi : HasDerivAt (deriv Xi) (deriv (deriv Xi) (x : ℂ)) (x : ℂ) :=
    (Xi_analyticOnNhd.deriv (x : ℂ) (Set.mem_univ _)).differentiableAt.hasDerivAt
  have hd_G := hd_dXi.div hd_Xi hXi
  have hG_eq : deriv xiLogDeriv (x : ℂ) = deriv (deriv Xi) (x : ℂ) / Xi (x : ℂ) := by
    change deriv (deriv Xi / Xi) (x : ℂ) = _
    rw [hd_G.deriv, hd, mul_zero, sub_zero, sq, mul_div_mul_right _ _ hXi]
  have ⟨hneg, him0⟩ := deriv_xiLogDeriv_real_neg hRH hXi
  rw [hG_eq] at hneg him0
  have hq_ne : deriv (deriv Xi) (x : ℂ) / Xi (x : ℂ) ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hneg; linarith
  have hd2_ne : deriv (deriv Xi) (x : ℂ) ≠ 0 := fun h0 => hq_ne (by simp [h0])
  have hinv : Xi (x : ℂ) / deriv (deriv Xi) (x : ℂ) =
      (deriv (deriv Xi) (x : ℂ) / Xi (x : ℂ))⁻¹ := by rw [inv_div]
  refine ⟨?_, ?_, hd2_ne⟩
  · rw [hinv, Complex.inv_im, him0, neg_zero, zero_div]
  · rw [hinv, Complex.inv_re]
    exact div_neg_of_neg_of_pos hneg (Complex.normSq_pos.mpr hq_ne)

noncomputable def resZero : ℝ := -(Xi 0 / deriv (deriv Xi) 0).re

noncomputable def resSeq (hRH : RiemannHypothesis) (j : ℕ) : ℝ :=
  -(Xi (poleSeq hRH j : ℂ) / deriv (deriv Xi) (poleSeq hRH j : ℂ)).re

lemma resZero_pos (hRH : RiemannHypothesis) : 0 < resZero := by
  have h := Xi_div_deriv2_at_pole hRH (x := 0) (by simpa using Xi_zero_ne_zero)
    (by simpa using deriv_Xi_zero)
  unfold resZero
  simp only [Complex.ofReal_zero] at h
  linarith

lemma Xi_div_deriv2_zero (hRH : RiemannHypothesis) :
    Xi 0 / deriv (deriv Xi) 0 = -(resZero : ℂ) := by
  have h := Xi_div_deriv2_at_pole hRH (x := 0) (by simpa using Xi_zero_ne_zero)
    (by simpa using deriv_Xi_zero)
  simp only [Complex.ofReal_zero] at h
  exact Complex.ext (by simp [resZero]) (by simp [h.1])

lemma resSeq_pos (hRH : RiemannHypothesis) (j : ℕ) : 0 < resSeq hRH j := by
  have h := Xi_div_deriv2_at_pole hRH (poleSeq_Xi_ne_zero hRH j) (poleSeq_deriv_zero hRH j)
  unfold resSeq
  linarith

lemma Xi_div_deriv2_poleSeq (hRH : RiemannHypothesis) (j : ℕ) :
    Xi (poleSeq hRH j : ℂ) / deriv (deriv Xi) (poleSeq hRH j : ℂ) = -(resSeq hRH j : ℂ) := by
  have h := Xi_div_deriv2_at_pole hRH (poleSeq_Xi_ne_zero hRH j) (poleSeq_deriv_zero hRH j)
  exact Complex.ext (by simp [resSeq]) (by simp [h.1])

/-! ### Stage 5: Analytic extensions, two contour integrals, `c = 0`, and identity theorem -/

lemma deriv2_Xi_even (z : ℂ) : deriv (deriv Xi) (-z) = deriv (deriv Xi) z := by
  have hfun : (fun w => deriv Xi (-w)) = fun w => -deriv Xi w := funext deriv_Xi_odd
  have h1 : HasDerivAt (fun w => deriv Xi (-w)) (-deriv (deriv Xi) (-z)) z := by
    have hd := (Xi_analyticOnNhd.deriv (-z) (Set.mem_univ _)).differentiableAt.hasDerivAt
    have hc := hd.comp z (hasDerivAt_neg z)
    change HasDerivAt (fun w => deriv Xi (-w)) _ z at hc
    simpa using hc
  have h2 : HasDerivAt (fun w => -deriv Xi w) (-deriv (deriv Xi) z) z :=
    ((Xi_analyticOnNhd.deriv z (Set.mem_univ _)).differentiableAt.hasDerivAt).neg
  rw [hfun] at h1
  have := h1.unique h2
  linear_combination -this

lemma Xi_div_deriv2_neg_poleSeq (hRH : RiemannHypothesis) (j : ℕ) :
    Xi (-(poleSeq hRH j : ℂ)) / deriv (deriv Xi) (-(poleSeq hRH j : ℂ)) = -(resSeq hRH j : ℂ) := by
  rw [Xi_even, deriv2_Xi_even]
  exact Xi_div_deriv2_poleSeq hRH j

lemma xiRatio_analyticAt_of_not_isPole {z₀ : ℂ} (hz₀ : ¬ IsPole z₀) :
    AnalyticAt ℂ xiRatio z₀ := by
  by_cases hd : deriv Xi z₀ ≠ 0
  · exact (Xi_analyticAt z₀).div (Xi_analyticOnNhd.deriv z₀ (Set.mem_univ _)) hd
  · push Not at hd
    have hXi0 : Xi z₀ = 0 := by
      by_contra hne
      exact hz₀ ⟨hd, hne⟩
    obtain ⟨g, hg_an, hg_ne, hXi_eq⟩ :=
      (Xi_analyticAt z₀).analyticOrderAt_ne_top.mp (Xi_analyticOrderAt_ne_top z₀)
    set m := analyticOrderNatAt Xi z₀
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      have hval := hXi_eq.self_of_nhds
      dsimp only at hval
      rw [hm0, pow_zero, one_smul] at hval
      exact hg_ne (hval.symm.trans hXi0)
    have hg_an_ev : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ g z := hg_an.eventually_analyticAt
    have hdg_an : AnalyticAt ℂ (deriv g) z₀ := by
      obtain ⟨U, hU_an, hU_open, hz₀U⟩ := _root_.eventually_nhds_iff.mp hg_an_ev
      exact (AnalyticOnNhd.deriv (fun z hz => hU_an z hz)) z₀ hz₀U
    let q : ℂ → ℂ := fun z => (m : ℂ) * g z + (z - z₀) * deriv g z
    have hq_an : AnalyticAt ℂ q z₀ :=
      (analyticAt_const.mul hg_an).add ((analyticAt_id.sub analyticAt_const).mul hdg_an)
    have hq_ne : q z₀ ≠ 0 := by
      dsimp [q]
      rw [sub_self, zero_mul, add_zero]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne') hg_ne
    have hrat_an : AnalyticAt ℂ (fun z => (z - z₀) * g z / q z) z₀ :=
      ((analyticAt_id.sub analyticAt_const).mul hg_an).div hq_an hq_ne
    refine hrat_an.congr ?_
    obtain ⟨U, hU_eq, hU_open, hz₀U⟩ := _root_.eventually_nhds_iff.mp (hXi_eq.and hg_an_ev)
    filter_upwards [hU_open.mem_nhds hz₀U] with z hzU
    have hderiv_z : deriv Xi z = (z - z₀) ^ (m - 1) * q z := by
      have hfeq : Xi =ᶠ[𝓝 z] fun w => (w - z₀) ^ m * g w := by
        filter_upwards [hU_open.mem_nhds hzU] with w hw
        simpa [smul_eq_mul] using (hU_eq w hw).1
      rw [hfeq.deriv_eq]
      have hd_pow : HasDerivAt (fun w : ℂ => (w - z₀) ^ m)
          ((m : ℂ) * (z - z₀) ^ (m - 1)) z := by
        have h := ((hasDerivAt_id z).sub_const z₀).pow m
        change HasDerivAt (fun w : ℂ => (w - z₀) ^ m) _ z at h
        simpa using h
      have hd_g : HasDerivAt g (deriv g z) z := (hU_eq z hzU).2.differentiableAt.hasDerivAt
      have hd_mul := hd_pow.mul hd_g
      change HasDerivAt (fun w => (w - z₀) ^ m * g w) _ z at hd_mul
      rw [hd_mul.deriv]
      have hpow : (z - z₀) ^ m = (z - z₀) ^ (m - 1) * (z - z₀) := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      dsimp [q]
      rw [hpow]
      ring
    by_cases hzz : z = z₀
    · subst hzz
      simp [xiRatio, hXi0]
    · have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hzz
      have hpow_ne : (z - z₀) ^ (m - 1) ≠ 0 := pow_ne_zero _ hsub_ne
      have hXi_z : Xi z = (z - z₀) ^ (m - 1) * ((z - z₀) * g z) := by
        have h1 : Xi z = (z - z₀) ^ m * g z := by simpa [smul_eq_mul] using (hU_eq z hzU).1
        have hpow : (z - z₀) ^ m = (z - z₀) ^ (m - 1) * (z - z₀) := by
          rw [← pow_succ, Nat.sub_add_cancel hm_pos]
        rw [h1, hpow, mul_assoc]
      unfold xiRatio
      rw [hXi_z, hderiv_z, mul_div_mul_left _ _ hpow_ne]

lemma xiRatio_differentiableAt_of_not_isPole {z₀ : ℂ} (hz₀ : ¬ IsPole z₀) :
    DifferentiableAt ℂ xiRatio z₀ :=
  (xiRatio_analyticAt_of_not_isPole hz₀).differentiableAt

lemma exists_analytic_cancel_simple_pole (hRH : RiemannHypothesis) {x₀ : ℝ}
    (hXi : Xi (x₀ : ℂ) ≠ 0) (hd : deriv Xi (x₀ : ℂ) = 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f (x₀ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (x₀ : ℂ),
        xiRatio z - (Xi (x₀ : ℂ) / deriv (deriv Xi) (x₀ : ℂ)) / (z - (x₀ : ℂ)) = f z := by
  have hd2_ne : deriv (deriv Xi) (x₀ : ℂ) ≠ 0 := (Xi_div_deriv2_at_pole hRH hXi hd).2.2
  have hdXi_an : AnalyticAt ℂ (deriv Xi) (x₀ : ℂ) :=
    Xi_analyticOnNhd.deriv (x₀ : ℂ) (Set.mem_univ _)
  have hord_ne : analyticOrderAt (deriv Xi) (x₀ : ℂ) ≠ ⊤ := by
    intro htop
    have hzero : deriv Xi =ᶠ[𝓝 (x₀ : ℂ)] 0 := analyticOrderAt_eq_top.mp htop
    have hd2_zero : deriv (deriv Xi) (x₀ : ℂ) = 0 := by
      rw [hzero.deriv_eq]; simp
    exact hd2_ne hd2_zero
  obtain ⟨q, hq_an, hq_ne, hdXi_eq⟩ := hdXi_an.analyticOrderAt_ne_top.mp hord_ne
  set k := analyticOrderNatAt (deriv Xi) (x₀ : ℂ)
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    have hval := hdXi_eq.self_of_nhds
    dsimp only at hval
    rw [hk0, pow_zero, one_smul] at hval
    exact hq_ne (hval.symm.trans hd)
  have hk_eq1 : k = 1 := by
    by_contra hne1
    have hk2 : 2 ≤ k := by omega
    have hfeq : deriv Xi =ᶠ[𝓝 (x₀ : ℂ)] fun z => (z - (x₀ : ℂ)) ^ k * q z := by
      filter_upwards [hdXi_eq] with z hz
      simpa [smul_eq_mul] using hz
    have hd_pow : HasDerivAt (fun z : ℂ => (z - (x₀ : ℂ)) ^ k)
        ((k : ℂ) * ((x₀ : ℂ) - (x₀ : ℂ)) ^ (k - 1)) (x₀ : ℂ) := by
      have h0 := ((hasDerivAt_id (x₀ : ℂ)).sub_const (x₀ : ℂ)).pow k
      change HasDerivAt (fun z : ℂ => (z - (x₀ : ℂ)) ^ k) _ (x₀ : ℂ) at h0
      simpa using h0
    have hd_prod := hd_pow.mul hq_an.differentiableAt.hasDerivAt
    change HasDerivAt (fun z : ℂ => (z - (x₀ : ℂ)) ^ k * q z) _ (x₀ : ℂ) at hd_prod
    have hd2_eq : deriv (deriv Xi) (x₀ : ℂ) = 0 := by
      rw [hfeq.deriv_eq, hd_prod.deriv, sub_self, zero_pow (by omega), zero_pow (by omega)]
      ring
    exact hd2_ne hd2_eq
  have hfeq : deriv Xi =ᶠ[𝓝 (x₀ : ℂ)] fun z => (z - (x₀ : ℂ)) * q z := by
    filter_upwards [hdXi_eq] with z hz
    simpa [hk_eq1, smul_eq_mul] using hz
  have hq0_eq : q (x₀ : ℂ) = deriv (deriv Xi) (x₀ : ℂ) := by
    have hd1 : HasDerivAt (fun z : ℂ => z - (x₀ : ℂ)) 1 (x₀ : ℂ) :=
      (hasDerivAt_id (x₀ : ℂ)).sub_const (x₀ : ℂ)
    have hdp := hd1.mul hq_an.differentiableAt.hasDerivAt
    change HasDerivAt (fun z : ℂ => (z - (x₀ : ℂ)) * q z) _ (x₀ : ℂ) at hdp
    have := hfeq.deriv_eq
    rw [hdp.deriv, sub_self, one_mul, zero_mul, add_zero] at this
    exact this.symm
  let num : ℂ → ℂ := fun z => Xi z * q (x₀ : ℂ) - Xi (x₀ : ℂ) * q z
  have hnum_an : AnalyticAt ℂ num (x₀ : ℂ) :=
    ((Xi_analyticAt (x₀ : ℂ)).mul analyticAt_const).sub (analyticAt_const.mul hq_an)
  have hnum0 : num (x₀ : ℂ) = 0 := by dsimp [num]; ring
  by_cases hntop : analyticOrderAt num (x₀ : ℂ) = ⊤
  · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    have hnum_ev := analyticOrderAt_eq_top.mp hntop
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hfeq,
      eventually_nhdsWithin_of_eventually_nhds hnum_ev,
      eventually_nhdsWithin_of_eventually_nhds (hq_an.continuousAt.eventually_ne hq_ne),
      self_mem_nhdsWithin] with z hdz hnz hqz hne
    have hsub_ne : z - (x₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    have hnum_z : Xi z * q (x₀ : ℂ) - Xi (x₀ : ℂ) * q z = 0 := hnz
    unfold xiRatio
    rw [hdz, ← hq0_eq]
    field_simp [hsub_ne, hqz, hq_ne]
    linear_combination hnum_z
  · obtain ⟨s, hs_an, hs_ne, hnum_eq⟩ := hnum_an.analyticOrderAt_ne_top.mp hntop
    set n := analyticOrderNatAt num (x₀ : ℂ)
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
      have hval := hnum_eq.self_of_nhds
      dsimp only at hval
      rw [hn0, pow_zero, one_smul] at hval
      exact hs_ne (hval.symm.trans hnum0)
    let f : ℂ → ℂ := fun z => ((z - (x₀ : ℂ)) ^ (n - 1) * s z) / (q z * q (x₀ : ℂ))
    have hf_an : AnalyticAt ℂ f (x₀ : ℂ) :=
      (((analyticAt_id.sub analyticAt_const).pow (n - 1)).mul hs_an).div
        (hq_an.mul analyticAt_const) (mul_ne_zero hq_ne hq_ne)
    refine ⟨f, hf_an, ?_⟩
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hfeq,
      eventually_nhdsWithin_of_eventually_nhds hnum_eq,
      eventually_nhdsWithin_of_eventually_nhds (hq_an.continuousAt.eventually_ne hq_ne),
      self_mem_nhdsWithin] with z hdz hnz hqz hne
    have hsub_ne : z - (x₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    have hnum_z : Xi z * q (x₀ : ℂ) - Xi (x₀ : ℂ) * q z =
        (z - (x₀ : ℂ)) * ((z - (x₀ : ℂ)) ^ (n - 1) * s z) := by
      have h1 : num z = (z - (x₀ : ℂ)) ^ n * s z := by simpa [smul_eq_mul] using hnz
      have hpow : (z - (x₀ : ℂ)) ^ n = (z - (x₀ : ℂ)) * (z - (x₀ : ℂ)) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn_pos]
      dsimp [num] at h1
      rw [h1, hpow, mul_assoc]
    unfold xiRatio
    dsimp [f]
    rw [hdz, ← hq0_eq]
    field_simp [hsub_ne, hqz, hq_ne]
    linear_combination hnum_z

noncomputable def partialFrac (hRH : RiemannHypothesis) (M : ℕ) (z : ℂ) : ℂ :=
  -(resZero : ℂ) / z - ∑ j ∈ Finset.range M, pairedTerm (poleSeq hRH j) (resSeq hRH j) z

lemma pairedTerm_odd (a b : ℝ) (z : ℂ) : pairedTerm a b (-z) = -pairedTerm a b z := by
  unfold pairedTerm
  have h1 : -z - (a : ℂ) = -(z + (a : ℂ)) := by ring
  have h2 : -z + (a : ℂ) = -(z - (a : ℂ)) := by ring
  rw [h1, h2, div_neg, div_neg]
  ring

lemma partialFrac_odd (hRH : RiemannHypothesis) (M : ℕ) (z : ℂ) :
    partialFrac hRH M (-z) = -partialFrac hRH M z := by
  unfold partialFrac
  have hsum : (∑ j ∈ Finset.range M, pairedTerm (poleSeq hRH j) (resSeq hRH j) (-z)) =
      -(∑ j ∈ Finset.range M, pairedTerm (poleSeq hRH j) (resSeq hRH j) z) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => pairedTerm_odd _ _ z
  rw [hsum, div_neg]
  ring

lemma isOpen_not_isPole (hRH : RiemannHypothesis) : IsOpen {z : ℂ | ¬ IsPole z} := by
  rw [isOpen_iff_mem_nhds]
  intro z₀ hz₀
  obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp (poleSeq_tendsto_atTop hRH)) (‖z₀‖ + 1)
  have hlt : ‖z₀‖ < poleSeq hRH M := by linarith [hM M le_rfl]
  let P : Set ℂ := {0} ∪
    ⋃ j ∈ Finset.range M, {(poleSeq hRH j : ℂ), -(poleSeq hRH j : ℂ)}
  have hP_fin : P.Finite := by
    refine (Set.finite_singleton 0).union ?_
    exact (Finset.finite_toSet (Finset.range M)).biUnion fun j _ =>
      (Set.finite_singleton _).union (Set.finite_singleton _)
  have hP_closed : IsClosed P := hP_fin.isClosed
  have hU_open : IsOpen (ball (0 : ℂ) (poleSeq hRH M) \ P) := isOpen_ball.sdiff hP_closed
  have hz₀_mem : z₀ ∈ ball (0 : ℂ) (poleSeq hRH M) \ P := by
    refine ⟨mem_ball_zero_iff.mpr hlt, fun hmem => hz₀ ?_⟩
    rw [isPole_iff_poleSeq hRH]
    rcases hmem with rfl | hmem
    · exact Or.inl rfl
    · simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨j, _, hj⟩
      exact Or.inr ⟨j, hj⟩
  refine Filter.mem_of_superset (hU_open.mem_nhds hz₀_mem) ?_
  intro z ⟨hz_ball, hz_notP⟩ hpol
  apply hz_notP
  rw [isPole_iff_poleSeq hRH] at hpol
  rcases hpol with rfl | ⟨j, rfl | rfl⟩
  · exact Or.inl rfl
  · have hlt_j : poleSeq hRH j < poleSeq hRH M := by
      have := mem_ball_zero_iff.mp hz_ball
      rwa [Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j).le] at this
    have hjM : j < M := (poleSeq_strictMono hRH).lt_iff_lt.mp hlt_j
    exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hjM) (Or.inl rfl))
  · have hlt_j : poleSeq hRH j < poleSeq hRH M := by
      have := mem_ball_zero_iff.mp hz_ball
      rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j).le] at this
    have hjM : j < M := (poleSeq_strictMono hRH).lt_iff_lt.mp hlt_j
    exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hjM) (Or.inr rfl))

lemma pairedTerm_analyticAt {a b : ℝ} {z₀ : ℂ} (h1 : z₀ ≠ (a : ℂ)) (h2 : z₀ ≠ -(a : ℂ)) :
    AnalyticAt ℂ (pairedTerm a b) z₀ := by
  unfold pairedTerm
  have hs1 : z₀ - (a : ℂ) ≠ 0 := sub_ne_zero.mpr h1
  have hs2 : z₀ + (a : ℂ) ≠ 0 := by
    intro h0; apply h2; linear_combination h0
  exact (analyticAt_const.div (analyticAt_id.sub analyticAt_const) hs1).add
    (analyticAt_const.div (analyticAt_id.add analyticAt_const) hs2)

noncomputable def remExt (hRH : RiemannHypothesis) (M : ℕ) (z : ℂ) : ℂ := by
  classical
  exact if IsPole z then (𝓝[≠] z).limUnder (fun w => xiRatio w - partialFrac hRH M w)
  else xiRatio z - partialFrac hRH M z

lemma remExt_eq_of_not_isPole (hRH : RiemannHypothesis) (M : ℕ) {z : ℂ} (hz : ¬ IsPole z) :
    remExt hRH M z = xiRatio z - partialFrac hRH M z := by
  unfold remExt
  split_ifs
  rfl

lemma remExt_analyticAt (hRH : RiemannHypothesis) (M : ℕ) {z₀ : ℂ}
    (hz₀ : ‖z₀‖ < poleSeq hRH M) : AnalyticAt ℂ (remExt hRH M) z₀ := by
  by_cases hpol : IsPole z₀
  · -- z₀ is one of 0 or ±poleSeq j with j < M
    have hlocal : ∃ f : ℂ → ℂ, AnalyticAt ℂ f z₀ ∧
        ∀ᶠ w in 𝓝[≠] z₀, xiRatio w - partialFrac hRH M w = f w := by
      rw [isPole_iff_poleSeq hRH] at hpol
      rcases hpol with rfl | ⟨j₀, rfl | rfl⟩
      · obtain ⟨f₀, hf₀_an, hf₀_eq⟩ := exists_analytic_cancel_simple_pole hRH (x₀ := 0)
          (by simpa using Xi_zero_ne_zero) (by simpa using deriv_Xi_zero)
        simp only [Complex.ofReal_zero, sub_zero, Xi_div_deriv2_zero hRH] at hf₀_eq
        let g : ℂ → ℂ := fun w =>
          f₀ w + ∑ j ∈ Finset.range M, pairedTerm (poleSeq hRH j) (resSeq hRH j) w
        have hg_an : AnalyticAt ℂ g 0 := by
          refine hf₀_an.add (Finset.analyticAt_fun_sum (Finset.range M) fun j _ => ?_)
          have hp : (poleSeq hRH j : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (poleSeq_pos hRH j).ne'
          exact pairedTerm_analyticAt hp.symm (neg_ne_zero.mpr hp).symm
        refine ⟨g, hg_an, ?_⟩
        filter_upwards [hf₀_eq] with w hw
        unfold partialFrac
        dsimp [g]
        linear_combination hw
      · have hlt_j : poleSeq hRH j₀ < poleSeq hRH M := by
          rwa [Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j₀).le] at hz₀
        have hj₀M : j₀ ∈ Finset.range M :=
          Finset.mem_range.mpr ((poleSeq_strictMono hRH).lt_iff_lt.mp hlt_j)
        obtain ⟨f₀, hf₀_an, hf₀_eq⟩ := exists_analytic_cancel_simple_pole hRH
          (poleSeq_Xi_ne_zero hRH j₀) (poleSeq_deriv_zero hRH j₀)
        rw [Xi_div_deriv2_poleSeq hRH j₀] at hf₀_eq
        let rest : ℂ → ℂ := fun w =>
          (resZero : ℂ) / w + (resSeq hRH j₀ : ℂ) / (w + (poleSeq hRH j₀ : ℂ)) +
            ∑ j ∈ (Finset.range M).erase j₀, pairedTerm (poleSeq hRH j) (resSeq hRH j) w
        have hrest_an : AnalyticAt ℂ rest (poleSeq hRH j₀ : ℂ) := by
          have ha_pos := poleSeq_pos hRH j₀
          have ha_ne0 : (poleSeq hRH j₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
          have h2a_ne0 : (poleSeq hRH j₀ : ℂ) + (poleSeq hRH j₀ : ℂ) ≠ 0 := by
            have : (poleSeq hRH j₀ : ℂ) + (poleSeq hRH j₀ : ℂ) =
                ((2 * poleSeq hRH j₀ : ℝ) : ℂ) := by push_cast; ring
            rw [this]; exact Complex.ofReal_ne_zero.mpr (by linarith)
          refine ((analyticAt_const.div analyticAt_id ha_ne0).add
            (analyticAt_const.div (analyticAt_id.add analyticAt_const) h2a_ne0)).add ?_
          refine Finset.analyticAt_fun_sum _ fun j hj => ?_
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          have h1 : (poleSeq hRH j₀ : ℂ) ≠ (poleSeq hRH j : ℂ) := fun h =>
            hne ((poleSeq_strictMono hRH).injective (Complex.ofReal_injective h).symm)
          have h2 : (poleSeq hRH j₀ : ℂ) ≠ -(poleSeq hRH j : ℂ) := by
            intro h
            have hr : poleSeq hRH j₀ = -poleSeq hRH j :=
              Complex.ofReal_injective (by simpa using h)
            linarith [poleSeq_pos hRH j]
          exact pairedTerm_analyticAt h1 h2
        refine ⟨fun w => f₀ w + rest w, hf₀_an.add hrest_an, ?_⟩
        filter_upwards [hf₀_eq] with w hw
        unfold partialFrac
        rw [← Finset.add_sum_erase _ _ hj₀M]
        dsimp [pairedTerm, rest]
        linear_combination hw
      · have hlt_j : poleSeq hRH j₀ < poleSeq hRH M := by
          rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j₀).le] at hz₀
        have hj₀M : j₀ ∈ Finset.range M :=
          Finset.mem_range.mpr ((poleSeq_strictMono hRH).lt_iff_lt.mp hlt_j)
        have hXi_neg : Xi (-(poleSeq hRH j₀) : ℝ) ≠ 0 := by
          rw [Complex.ofReal_neg, Xi_even]; exact poleSeq_Xi_ne_zero hRH j₀
        have hd_neg : deriv Xi (-(poleSeq hRH j₀) : ℝ) = 0 := by
          rw [Complex.ofReal_neg, deriv_Xi_odd, poleSeq_deriv_zero hRH j₀, neg_zero]
        obtain ⟨f₀, hf₀_an, hf₀_eq⟩ := exists_analytic_cancel_simple_pole hRH hXi_neg hd_neg
        simp only [Complex.ofReal_neg, sub_neg_eq_add,
          Xi_div_deriv2_neg_poleSeq hRH j₀] at hf₀_an hf₀_eq
        let rest : ℂ → ℂ := fun w =>
          (resZero : ℂ) / w + (resSeq hRH j₀ : ℂ) / (w - (poleSeq hRH j₀ : ℂ)) +
            ∑ j ∈ (Finset.range M).erase j₀, pairedTerm (poleSeq hRH j) (resSeq hRH j) w
        have hrest_an : AnalyticAt ℂ rest (-(poleSeq hRH j₀ : ℂ)) := by
          have ha_pos := poleSeq_pos hRH j₀
          have ha_ne0 : -(poleSeq hRH j₀ : ℂ) ≠ 0 :=
            neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha_pos.ne')
          have h2a_ne0 : -(poleSeq hRH j₀ : ℂ) - (poleSeq hRH j₀ : ℂ) ≠ 0 := by
            have : -(poleSeq hRH j₀ : ℂ) - (poleSeq hRH j₀ : ℂ) =
                ((-2 * poleSeq hRH j₀ : ℝ) : ℂ) := by push_cast; ring
            rw [this]; exact Complex.ofReal_ne_zero.mpr (by linarith)
          refine ((analyticAt_const.div analyticAt_id ha_ne0).add
            (analyticAt_const.div (analyticAt_id.sub analyticAt_const) h2a_ne0)).add ?_
          refine Finset.analyticAt_fun_sum _ fun j hj => ?_
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          have h1 : -(poleSeq hRH j₀ : ℂ) ≠ (poleSeq hRH j : ℂ) := by
            intro h
            have hr : -poleSeq hRH j₀ = poleSeq hRH j :=
              Complex.ofReal_injective (by simpa using h)
            linarith [poleSeq_pos hRH j]
          have h2 : -(poleSeq hRH j₀ : ℂ) ≠ -(poleSeq hRH j : ℂ) := fun h =>
            hne ((poleSeq_strictMono hRH).injective (Complex.ofReal_injective (neg_inj.mp h)).symm)
          exact pairedTerm_analyticAt h1 h2
        refine ⟨fun w => f₀ w + rest w, hf₀_an.add hrest_an, ?_⟩
        filter_upwards [hf₀_eq] with w hw
        unfold partialFrac
        rw [← Finset.add_sum_erase _ _ hj₀M]
        dsimp [pairedTerm, rest]
        linear_combination hw
    obtain ⟨f, hf_an, hf_eq⟩ := hlocal
    -- Show `remExt hRH M =ᶠ[𝓝 z₀] f`
    have hnot_pole_ev : ∀ᶠ w in 𝓝[≠] z₀, ¬ IsPole w := by
      let P : Set ℂ := ({0} ∪
        ⋃ j ∈ Finset.range M, {(poleSeq hRH j : ℂ), -(poleSeq hRH j : ℂ)}) \ {z₀}
      have hP_closed : IsClosed P := by
        refine (((Set.finite_singleton 0).union
          ((Finset.finite_toSet (Finset.range M)).biUnion fun j _ =>
            (Set.finite_singleton _).union (Set.finite_singleton _))).sdiff).isClosed
      have hU_open : IsOpen (ball (0 : ℂ) (poleSeq hRH M) \ P) := isOpen_ball.sdiff hP_closed
      have hz₀_mem : z₀ ∈ ball (0 : ℂ) (poleSeq hRH M) \ P :=
        ⟨mem_ball_zero_iff.mpr hz₀, fun h => h.2 rfl⟩
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU_open.mem_nhds hz₀_mem),
        self_mem_nhdsWithin] with w ⟨hw_ball, hw_notP⟩ hw_ne hpol_w
      apply hw_notP
      refine ⟨?_, hw_ne⟩
      rw [isPole_iff_poleSeq hRH] at hpol_w
      rcases hpol_w with rfl | ⟨j, rfl | rfl⟩
      · exact Or.inl rfl
      · have hlt_j : poleSeq hRH j < poleSeq hRH M := by
          have := mem_ball_zero_iff.mp hw_ball
          rwa [Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j).le] at this
        exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr
          ((poleSeq_strictMono hRH).lt_iff_lt.mp hlt_j)) (Or.inl rfl))
      · have hlt_j : poleSeq hRH j < poleSeq hRH M := by
          have := mem_ball_zero_iff.mp hw_ball
          rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j).le] at this
        exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr
          ((poleSeq_strictMono hRH).lt_iff_lt.mp hlt_j)) (Or.inr rfl))
    have hlim : Tendsto (fun w => xiRatio w - partialFrac hRH M w) (𝓝[≠] z₀) (𝓝 (f z₀)) :=
      (hf_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hf_eq.mono fun _ h => h.symm)
    have hlim_eq : (𝓝[≠] z₀).limUnder (fun w => xiRatio w - partialFrac hRH M w) = f z₀ :=
      hlim.limUnder_eq
    refine hf_an.congr ?_
    have hall := eventually_nhdsWithin_iff.mp (hnot_pole_ev.and hf_eq)
    filter_upwards [hall] with w hw
    by_cases hwz : w = z₀
    · subst hwz
      unfold remExt
      split_ifs
      exact hlim_eq.symm
    · obtain ⟨hnp, hfeq⟩ := hw (Set.mem_compl_singleton_iff.mpr hwz)
      rw [remExt_eq_of_not_isPole hRH M hnp, hfeq]
  · -- ¬ IsPole z₀: partialFrac hRH M and xiRatio are both analytic at z₀
    have hz₀_ne0 : z₀ ≠ 0 := fun h0 => hpol (h0 ▸ ⟨deriv_Xi_zero, Xi_zero_ne_zero⟩)
    have hP_an : AnalyticAt ℂ (partialFrac hRH M) z₀ := by
      unfold partialFrac
      refine (analyticAt_const.div analyticAt_id hz₀_ne0).sub
        (Finset.analyticAt_fun_sum _ fun j _ => ?_)
      have h1 : z₀ ≠ (poleSeq hRH j : ℂ) := fun h =>
        hpol (h ▸ ⟨poleSeq_deriv_zero hRH j, poleSeq_Xi_ne_zero hRH j⟩)
      have h2 : z₀ ≠ -(poleSeq hRH j : ℂ) := fun h =>
        hpol (h ▸ ⟨by rw [deriv_Xi_odd, poleSeq_deriv_zero hRH j, neg_zero],
          by rw [Xi_even]; exact poleSeq_Xi_ne_zero hRH j⟩)
      exact pairedTerm_analyticAt h1 h2
    refine ((xiRatio_analyticAt_of_not_isPole hpol).sub hP_an).congr ?_
    filter_upwards [(isOpen_not_isPole hRH).mem_nhds hpol] with w hw
    exact (remExt_eq_of_not_isPole hRH M hw).symm

lemma remExt_differentiableOn_closedBall (hRH : RiemannHypothesis) (M : ℕ) :
    DifferentiableOn ℂ (remExt hRH M) (closedBall (0 : ℂ) (posZeroSeq hRH M)) := by
  intro z hz
  have hlt : ‖z‖ < poleSeq hRH M :=
    lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (poleSeq_gt_posZero hRH M)
  exact (remExt_analyticAt hRH M hlt).differentiableAt.differentiableWithinAt

lemma remExt_odd_of_lt (hRH : RiemannHypothesis) (M : ℕ) {z : ℂ} (hz : ‖z‖ < poleSeq hRH M) :
    remExt hRH M (-z) = -remExt hRH M z := by
  by_cases hpol : IsPole z
  · have hcont1 : ContinuousAt (fun w => remExt hRH M (-w)) z :=
      ((remExt_analyticAt hRH M (by simpa using hz)).continuousAt).comp continuous_neg.continuousAt
    have hcont2 : ContinuousAt (fun w => -remExt hRH M w) z :=
      (remExt_analyticAt hRH M hz).continuousAt.neg
    -- `remExt hRH M` is analytic at `z` and `-z`; on `𝓝[≠] z`, no poles lie near `z`
    have hnp : ∀ᶠ w in 𝓝[≠] z, ¬ IsPole w ∧ ¬ IsPole (-w) := by
      have hne_pol : ∀ᶠ w in 𝓝[≠] z, w.im ≠ 0 ∨ (¬ IsPole w ∧ ¬ IsPole (-w)) := by
        -- Use discreteness: only finitely many poles in `ball 0 (poleSeq hRH M)`
        let P : Set ℂ := ({0} ∪
          ⋃ j ∈ Finset.range M, {(poleSeq hRH j : ℂ), -(poleSeq hRH j : ℂ)}) \ {z, -z}
        have hP_closed : IsClosed P :=
          (((Set.finite_singleton 0).union
            ((Finset.finite_toSet (Finset.range M)).biUnion fun j _ =>
              (Set.finite_singleton _).union (Set.finite_singleton _))).sdiff).isClosed
        have hU_open : IsOpen ((ball (0 : ℂ) (poleSeq hRH M) \ P) \ {-z}) :=
          (isOpen_ball.sdiff hP_closed).sdiff isClosed_singleton
        by_cases hz0 : z = 0
        · subst hz0
          have hP0_closed : IsClosed (({0} ∪
              ⋃ j ∈ Finset.range M, {(poleSeq hRH j : ℂ), -(poleSeq hRH j : ℂ)}) \ {0}) :=
            (((Set.finite_singleton 0).union
              ((Finset.finite_toSet (Finset.range M)).biUnion fun j _ =>
                (Set.finite_singleton _).union (Set.finite_singleton _))).sdiff).isClosed
          have hO : IsOpen (ball (0 : ℂ) (poleSeq hRH M) \ (({0} ∪
              ⋃ j ∈ Finset.range M, {(poleSeq hRH j : ℂ), -(poleSeq hRH j : ℂ)}) \ {0})) :=
            isOpen_ball.sdiff hP0_closed
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds
            (hO.mem_nhds ⟨mem_ball_zero_iff.mpr hz, fun h => h.2 rfl⟩),
            self_mem_nhdsWithin] with w ⟨hw_ball, hw_not⟩ hw_ne
          right
          have h1 : ¬ IsPole w := by
            intro hp; apply hw_not; refine ⟨?_, hw_ne⟩
            rw [isPole_iff_poleSeq hRH] at hp
            rcases hp with rfl | ⟨j, rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr
                ((poleSeq_strictMono hRH).lt_iff_lt.mp (by
                  have := mem_ball_zero_iff.mp hw_ball
                  rwa [Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j).le] at this)))
                (Or.inl rfl))
            · exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr
                ((poleSeq_strictMono hRH).lt_iff_lt.mp (by
                  have := mem_ball_zero_iff.mp hw_ball
                  rwa [norm_neg, Complex.norm_real,
                    Real.norm_of_nonneg (poleSeq_pos hRH j).le] at this)))
                (Or.inr rfl))
          refine ⟨h1, fun hp => h1 ?_⟩
          exact ⟨by have := hp.1; rw [deriv_Xi_odd] at this; exact neg_eq_zero.mp this,
            by have := hp.2; rwa [Xi_even] at this⟩
        · have hz_neg : z ≠ -z := by
            intro h; apply hz0
            have : (2 : ℂ) * z = 0 := by linear_combination h
            exact (mul_eq_zero.mp this).resolve_left (by norm_num)
          have hmem : z ∈ (ball (0 : ℂ) (poleSeq hRH M) \ P) \ {-z} :=
            ⟨⟨mem_ball_zero_iff.mpr hz, fun h => h.2 (Or.inl rfl)⟩, hz_neg⟩
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU_open.mem_nhds hmem),
            self_mem_nhdsWithin] with w ⟨⟨hw_ball, hw_notP⟩, hw_nneg⟩ hw_ne
          right
          have h1 : ¬ IsPole w := by
            intro hp; apply hw_notP; refine ⟨?_, fun h => ?_⟩
            · rw [isPole_iff_poleSeq hRH] at hp
              rcases hp with rfl | ⟨j, rfl | rfl⟩
              · exact Or.inl rfl
              · exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr
                  ((poleSeq_strictMono hRH).lt_iff_lt.mp (by
                    have := mem_ball_zero_iff.mp hw_ball
                    rwa [Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j).le] at this)))
                  (Or.inl rfl))
              · exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr
                  ((poleSeq_strictMono hRH).lt_iff_lt.mp (by
                    have := mem_ball_zero_iff.mp hw_ball
                    rwa [norm_neg, Complex.norm_real,
                      Real.norm_of_nonneg (poleSeq_pos hRH j).le] at this)))
                  (Or.inr rfl))
            · rcases h with h1 | h2
              · exact hw_ne h1
              · exact hw_nneg h2
          refine ⟨h1, fun hp => h1 ?_⟩
          exact ⟨by have := hp.1; rw [deriv_Xi_odd] at this; exact neg_eq_zero.mp this,
            by have := hp.2; rwa [Xi_even] at this⟩
      filter_upwards [hne_pol] with w hw
      rcases hw with him | hok
      · refine ⟨fun hp => deriv_Xi_ne_zero_of_im_ne_zero hRH him hp.1,
          fun hp => deriv_Xi_ne_zero_of_im_ne_zero hRH (by simp [him]) hp.1⟩
      · exact hok
    have h1 : Tendsto (fun w => remExt hRH M (-w)) (𝓝[≠] z) (𝓝 (remExt hRH M (-z))) :=
      hcont1.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun w => -remExt hRH M w) (𝓝[≠] z) (𝓝 (-remExt hRH M z)) :=
      hcont2.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h1.congr' (hnp.mono fun w ⟨hw1, hw2⟩ => ?_)) h2
    rw [remExt_eq_of_not_isPole hRH M hw2, remExt_eq_of_not_isPole hRH M hw1,
      xiRatio_odd, partialFrac_odd]
    ring
  · have hpol_neg : ¬ IsPole (-z) := fun hp => hpol
      ⟨by have := hp.1; rw [deriv_Xi_odd] at this; exact neg_eq_zero.mp this,
        by have := hp.2; rwa [Xi_even] at this⟩
    rw [remExt_eq_of_not_isPole hRH M hpol_neg, remExt_eq_of_not_isPole hRH M hpol,
      xiRatio_odd, partialFrac_odd]
    ring

lemma deriv_pairedTerm_zero {a b : ℝ} (ha : 0 < a) :
    deriv (pairedTerm a b) 0 = -((2 * b / a ^ 2 : ℝ) : ℂ) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h1 : HasDerivAt (fun w : ℂ => (b : ℂ) / (w - (a : ℂ)))
      (-(b : ℂ) / (0 - (a : ℂ)) ^ 2) 0 := by
    have h0 := (hasDerivAt_const (0 : ℂ) (b : ℂ)).div
      ((hasDerivAt_id (0 : ℂ)).sub_const (a : ℂ)) (by simpa using neg_ne_zero.mpr ha_ne)
    change HasDerivAt (fun w : ℂ => (b : ℂ) / (w - (a : ℂ))) _ 0 at h0
    simpa using h0
  have h2 : HasDerivAt (fun w : ℂ => (b : ℂ) / (w + (a : ℂ)))
      (-(b : ℂ) / (0 + (a : ℂ)) ^ 2) 0 := by
    have h0 := (hasDerivAt_const (0 : ℂ) (b : ℂ)).div
      ((hasDerivAt_id (0 : ℂ)).add_const (a : ℂ)) (by simpa using ha_ne)
    change HasDerivAt (fun w : ℂ => (b : ℂ) / (w + (a : ℂ))) _ 0 at h0
    simpa using h0
  have hd : HasDerivAt (pairedTerm a b)
      (-(b : ℂ) / (0 - (a : ℂ)) ^ 2 + -(b : ℂ) / (0 + (a : ℂ)) ^ 2) 0 := h1.add h2
  rw [hd.deriv]
  push_cast
  field_simp [ha_ne]
  ring

lemma remExt_deriv_zero (hRH : RiemannHypothesis) (M : ℕ) :
    deriv (remExt hRH M) 0 =
      deriv (remExt hRH 0) 0 -
        ∑ j ∈ Finset.range M, ((2 * resSeq hRH j / (poleSeq hRH j) ^ 2 : ℝ) : ℂ) := by
  have h0_lt : ‖(0 : ℂ)‖ < poleSeq hRH 0 := by simp [poleSeq_pos hRH 0]
  have hM_lt : ‖(0 : ℂ)‖ < poleSeq hRH M := by simp [poleSeq_pos hRH M]
  let g : ℂ → ℂ := fun w =>
    remExt hRH 0 w + ∑ j ∈ Finset.range M, pairedTerm (poleSeq hRH j) (resSeq hRH j) w
  have heq : remExt hRH M =ᶠ[𝓝 0] g := by
    have hcont1 := (remExt_analyticAt hRH M hM_lt).continuousAt
    have hg_an : AnalyticAt ℂ g 0 := by
      refine (remExt_analyticAt hRH 0 h0_lt).add (Finset.analyticAt_fun_sum _ fun j _ => ?_)
      have hp : (poleSeq hRH j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (poleSeq_pos hRH j).ne'
      exact pairedTerm_analyticAt hp.symm (neg_ne_zero.mpr hp).symm
    have hball_eq : ∀ w ∈ ball (0 : ℂ) (poleSeq hRH 0), w ≠ 0 → remExt hRH M w = g w := by
      intro w hw hne0
      have hnp : ¬ IsPole w := by
        intro hp
        rw [isPole_iff_poleSeq hRH] at hp
        rcases hp with rfl | ⟨j, rfl | rfl⟩
        · exact hne0 rfl
        · have h1 := mem_ball_zero_iff.mp hw
          rw [Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j).le] at h1
          have h2 : poleSeq hRH 0 ≤ poleSeq hRH j :=
            (poleSeq_strictMono hRH).monotone (Nat.zero_le j)
          linarith
        · have h1 := mem_ball_zero_iff.mp hw
          rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j).le] at h1
          have h2 : poleSeq hRH 0 ≤ poleSeq hRH j :=
            (poleSeq_strictMono hRH).monotone (Nat.zero_le j)
          linarith
      rw [remExt_eq_of_not_isPole hRH M hnp]
      dsimp [g]
      rw [remExt_eq_of_not_isPole hRH 0 hnp]
      unfold partialFrac
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
      ring
    have h0_eq : remExt hRH M 0 = g 0 := by
      have hl1 : Tendsto (remExt hRH M) (𝓝[≠] 0) (𝓝 (remExt hRH M 0)) :=
        hcont1.tendsto.mono_left nhdsWithin_le_nhds
      have hl2 : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
        hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique (hl1.congr' ?_) hl2
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (isOpen_ball.mem_nhds (mem_ball_self (poleSeq_pos hRH 0))),
        self_mem_nhdsWithin] with w hw hne
      exact hball_eq w hw hne
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (poleSeq_pos hRH 0))] with w hw
    by_cases hw0 : w = 0
    · exact hw0 ▸ h0_eq
    · exact hball_eq w hw hw0
  rw [heq.deriv_eq]
  have hd0 : HasDerivAt (remExt hRH 0) (deriv (remExt hRH 0) 0) 0 :=
    (remExt_analyticAt hRH 0 h0_lt).differentiableAt.hasDerivAt
  have hdsum : HasDerivAt
      (fun w => ∑ j ∈ Finset.range M, pairedTerm (poleSeq hRH j) (resSeq hRH j) w)
      (∑ j ∈ Finset.range M, -((2 * resSeq hRH j / (poleSeq hRH j) ^ 2 : ℝ) : ℂ)) 0 := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hp : (poleSeq hRH j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (poleSeq_pos hRH j).ne'
    have hd_j := (pairedTerm_analyticAt (b := resSeq hRH j) hp.symm
      (neg_ne_zero.mpr hp).symm).differentiableAt.hasDerivAt
    rw [deriv_pairedTerm_zero (poleSeq_pos hRH j)] at hd_j
    exact hd_j
  have hdg := hd0.add hdsum
  change HasDerivAt g _ 0 at hdg
  rw [hdg.deriv, Finset.sum_neg_distrib, ← sub_eq_add_neg]

lemma remExt_zero_deriv_im (hRH : RiemannHypothesis) : (deriv (remExt hRH 0) 0).im = 0 := by
  have h0_lt : ‖(0 : ℂ)‖ < poleSeq hRH 0 := by simp [poleSeq_pos hRH 0]
  have hd : HasDerivAt (fun t : ℝ => remExt hRH 0 (t : ℂ)) (deriv (remExt hRH 0) 0) 0 := by
    simpa using (remExt_analyticAt hRH 0 h0_lt).differentiableAt.hasDerivAt.comp_ofReal
  have him_hd : HasDerivAt (fun t : ℝ => (remExt hRH 0 (t : ℂ)).im)
      (deriv (remExt hRH 0) 0).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have hzero_ev : (fun t : ℝ => (remExt hRH 0 (t : ℂ)).im) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    have hball : Metric.ball (0 : ℝ) (poleSeq hRH 0) ∈ 𝓝 (0 : ℝ) :=
      isOpen_ball.mem_nhds (mem_ball_self (poleSeq_pos hRH 0))
    filter_upwards [hball] with t ht
    by_cases ht0 : t = 0
    · subst ht0
      have hodd := remExt_odd_of_lt hRH 0 h0_lt
      rw [neg_zero] at hodd
      have h0 : remExt hRH 0 0 = 0 := by
        have : (2 : ℂ) * remExt hRH 0 0 = 0 := by linear_combination hodd
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      simp [h0]
    · have hnp : ¬ IsPole (t : ℂ) := by
        intro hp
        rw [isPole_iff_poleSeq hRH] at hp
        rcases hp with h0 | ⟨j, hj | hj⟩
        · exact ht0 (Complex.ofReal_eq_zero.mp h0)
        · have ht_eq : t = poleSeq hRH j := Complex.ofReal_injective hj
          have h1 : |t| < poleSeq hRH 0 := by simpa [Real.dist_eq] using mem_ball_zero_iff.mp ht
          have h2 : poleSeq hRH 0 ≤ poleSeq hRH j :=
            (poleSeq_strictMono hRH).monotone (Nat.zero_le j)
          rw [ht_eq, abs_of_pos (poleSeq_pos hRH j)] at h1; linarith
        · have ht_eq : t = -poleSeq hRH j :=
            Complex.ofReal_injective (by simpa using hj)
          have h1 : |t| < poleSeq hRH 0 := by simpa [Real.dist_eq] using mem_ball_zero_iff.mp ht
          have h2 : poleSeq hRH 0 ≤ poleSeq hRH j :=
            (poleSeq_strictMono hRH).monotone (Nat.zero_le j)
          rw [ht_eq, abs_neg, abs_of_pos (poleSeq_pos hRH j)] at h1; linarith
      rw [remExt_eq_of_not_isPole hRH 0 hnp]
      unfold partialFrac
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Complex.sub_im, xiRatio_real_im]
      have : (-(resZero : ℂ) / (t : ℂ)) = (((-resZero / t : ℝ) : ℂ)) := by push_cast; rfl
      rw [this, Complex.ofReal_im, sub_zero]
  have := him_hd.deriv
  rw [hzero_ev.deriv_eq] at this
  simp at this
  exact this.symm

/-! #### Elementary Circle Integrals of Rational Functions -/

lemma circleIntegrable_const_mul {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (a : ℂ)
    (hf : CircleIntegrable f c R) : CircleIntegrable (fun z => a * f z) c R :=
  hf.const_mul a

lemma circleIntegrable_add {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hg : CircleIntegrable g c R) :
    CircleIntegrable (fun z => f z + g z) c R :=
  hf.add hg

lemma circleIntegrable_sub {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hg : CircleIntegrable g c R) :
    CircleIntegrable (fun z => f z - g z) c R :=
  hf.sub hg

lemma circleIntegrable_inv_sub_of_lt {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : ‖a‖ < R) :
    CircleIntegrable (fun z => (z - a)⁻¹) 0 R := by
  refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
  have hne : z - a ≠ 0 := by
    intro h0
    have hza : z = a := sub_eq_zero.mp h0
    rw [mem_sphere_zero_iff_norm] at hz
    rw [hza] at hz; linarith
  exact ((continuousAt_id.sub continuousAt_const).inv₀ hne).continuousWithinAt

lemma circleIntegral_kernel1_inv_self {R : ℝ} (hR : 0 < R) :
    (∮ z in C(0, R), z⁻¹ * (1 / z ^ 2 - 1 / (R : ℂ) ^ 2)) =
      -(2 * Real.pi * Complex.I / (R : ℂ) ^ 2) := by
  have hcongr : (∮ z in C(0, R), z⁻¹ * (1 / z ^ 2 - 1 / (R : ℂ) ^ 2)) =
      ∮ z in C(0, R), (z ^ (-3 : ℤ) - (1 / (R : ℂ) ^ 2) * z⁻¹) := by
    refine circleIntegral.integral_congr hR.le fun z hz => ?_
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm] at hz; linarith)
    rw [show z ^ (-3 : ℤ) = (z ^ 3)⁻¹ by rw [zpow_neg, zpow_ofNat]]
    field_simp [hz_ne]
  rw [hcongr]
  have hci1 : CircleIntegrable (fun z : ℂ => z ^ (-3 : ℤ)) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm] at hz; linarith)
    exact (continuousAt_id.zpow₀ (-3) (Or.inl hz_ne)).continuousWithinAt
  have hci2 : CircleIntegrable (fun z : ℂ => (1 / (R : ℂ) ^ 2) * z⁻¹) 0 R := by
    have h0 : CircleIntegrable (fun z : ℂ => z⁻¹) 0 R := by
      simpa using circleIntegrable_inv_sub_of_lt hR (a := 0) (by simpa using hR)
    exact circleIntegrable_const_mul (1 / (R : ℂ) ^ 2) h0
  rw [circleIntegral.integral_sub hci1 hci2,
    show (∮ z in C(0, R), z ^ (-3 : ℤ)) = 0 by
      simpa using circleIntegral.integral_sub_zpow_of_ne (by decide : (-3 : ℤ) ≠ -1) 0 0 R,
    circleIntegral.integral_const_mul,
    show (∮ z in C(0, R), z⁻¹) = 2 * Real.pi * Complex.I by
      simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) hR.ne']
  ring

lemma circleIntegral_kernel1_inv_sub {R : ℝ} (hR : 0 < R) {a : ℂ} (ha0 : a ≠ 0) (haR : ‖a‖ < R) :
    (∮ z in C(0, R), (z - a)⁻¹ * (1 / z ^ 2 - 1 / (R : ℂ) ^ 2)) =
      -(2 * Real.pi * Complex.I / (R : ℂ) ^ 2) := by
  have hcongr : (∮ z in C(0, R), (z - a)⁻¹ * (1 / z ^ 2 - 1 / (R : ℂ) ^ 2)) =
      ∮ z in C(0, R), (((1 / a ^ 2 - 1 / (R : ℂ) ^ 2) * (z - a)⁻¹ - (1 / a ^ 2) * z⁻¹) -
        (1 / a) * z ^ (-2 : ℤ)) := by
    refine circleIntegral.integral_congr hR.le fun z hz => ?_
    have hz_norm : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hza : z - a ≠ 0 := fun h0 => by
      have : z = a := sub_eq_zero.mp h0
      rw [this] at hz_norm; linarith
    rw [show z ^ (-2 : ℤ) = (z ^ 2)⁻¹ by rw [zpow_neg, zpow_ofNat]]
    field_simp [ha0, hz_ne, hza]
    ring
  rw [hcongr]
  have hci_a : CircleIntegrable (fun z : ℂ => (z - a)⁻¹) 0 R :=
    circleIntegrable_inv_sub_of_lt hR haR
  have hci_0 : CircleIntegrable (fun z : ℂ => z⁻¹) 0 R := by
    simpa using circleIntegrable_inv_sub_of_lt hR (a := 0) (by simpa using hR)
  have hci_2 : CircleIntegrable (fun z : ℂ => z ^ (-2 : ℤ)) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm] at hz; linarith)
    exact (continuousAt_id.zpow₀ (-2) (Or.inl hz_ne)).continuousWithinAt
  have hci_a' := circleIntegrable_const_mul (1 / a ^ 2 - 1 / (R : ℂ) ^ 2) hci_a
  have hci_0' := circleIntegrable_const_mul (1 / a ^ 2) hci_0
  have hci_2' := circleIntegrable_const_mul (1 / a) hci_2
  rw [circleIntegral.integral_sub (circleIntegrable_sub hci_a' hci_0') hci_2',
    circleIntegral.integral_sub hci_a' hci_0',
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr haR),
    show (∮ z in C(0, R), z⁻¹) = 2 * Real.pi * Complex.I by
      simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) hR.ne',
    show (∮ z in C(0, R), z ^ (-2 : ℤ)) = 0 by
      simpa using circleIntegral.integral_sub_zpow_of_ne (by decide : (-2 : ℤ) ≠ -1) 0 0 R]
  ring

lemma circleIntegral_kernel2_inv_sub_partA {R y : ℝ} (hR : 0 < R) (hy : 0 < y) (hyR : y < R)
    {a : ℂ} (ha : ‖a‖ < R) (haim : a.im = 0) :
    (∮ z in C(0, R), (z - a)⁻¹ * (2 * Complex.I * (y : ℂ) / (z ^ 2 + (y : ℂ) ^ 2))) = 0 := by
  have hIy_ne_a : Complex.I * (y : ℂ) - a ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp [haim] at this; linarith
  have hnegIy_ne_a : -(Complex.I * (y : ℂ)) - a ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp [haim] at this; linarith
  have ha2y2 : a ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
    have : a ^ 2 + (y : ℂ) ^ 2 = (a - Complex.I * (y : ℂ)) * (a + Complex.I * (y : ℂ)) := by
      ring_nf; simp
    rw [this]
    exact mul_ne_zero (fun h => hIy_ne_a (by linear_combination -h))
      (fun h => hnegIy_ne_a (by linear_combination -h))
  have hIy_ball : Complex.I * (y : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hy.le]
    exact hyR
  have hnegIy_ball : -(Complex.I * (y : ℂ)) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_neg]
    exact mem_ball_zero_iff.mp hIy_ball
  let c1 : ℂ := 2 * Complex.I * (y : ℂ) / (a ^ 2 + (y : ℂ) ^ 2)
  let c2 : ℂ := (Complex.I * (y : ℂ) - a)⁻¹
  let c3 : ℂ := -(-(Complex.I * (y : ℂ)) - a)⁻¹
  have hcongr : (∮ z in C(0, R), (z - a)⁻¹ * (2 * Complex.I * (y : ℂ) / (z ^ 2 + (y : ℂ) ^ 2))) =
      ∮ z in C(0, R), ((c1 * (z - a)⁻¹ + c2 * (z - Complex.I * (y : ℂ))⁻¹) +
        c3 * (z - -(Complex.I * (y : ℂ)))⁻¹) := by
    refine circleIntegral.integral_congr hR.le fun z hz => ?_
    have hz_norm : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    have hza : z - a ≠ 0 := fun h => by rw [sub_eq_zero.mp h] at hz_norm; linarith
    have hz1 : z - Complex.I * (y : ℂ) ≠ 0 := fun h => by
      have : ‖z‖ = y := by
        rw [sub_eq_zero.mp h, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hy.le]
      linarith
    have hz2 : z - -(Complex.I * (y : ℂ)) ≠ 0 := fun h => by
      have : ‖z‖ = y := by
        rw [sub_eq_zero.mp h, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hy.le]
      linarith
    have hz2y2 : z ^ 2 + (y : ℂ) ^ 2 =
        (z - Complex.I * (y : ℂ)) * (z - -(Complex.I * (y : ℂ))) := by
      ring_nf; simp
    rw [hz2y2]
    dsimp [c1, c2, c3]
    field_simp [hza, hz1, hz2, ha2y2, hIy_ne_a, hnegIy_ne_a]
    ring_nf; simp; ring
  rw [hcongr]
  have hci1 := circleIntegrable_const_mul c1 (circleIntegrable_inv_sub_of_lt hR ha)
  have hci2 := circleIntegrable_const_mul c2
    (circleIntegrable_inv_sub_of_lt hR (mem_ball_zero_iff.mp hIy_ball))
  have hci3 := circleIntegrable_const_mul c3
    (circleIntegrable_inv_sub_of_lt hR (mem_ball_zero_iff.mp hnegIy_ball))
  rw [circleIntegral.integral_add (circleIntegrable_add hci1 hci2) hci3,
    circleIntegral.integral_add hci1 hci2,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr ha),
    circleIntegral.integral_sub_inv_of_mem_ball hIy_ball,
    circleIntegral.integral_sub_inv_of_mem_ball hnegIy_ball]
  have hsum_c : c1 + c2 + c3 = 0 := by
    dsimp [c1, c2, c3]
    field_simp [ha2y2, hIy_ne_a, hnegIy_ne_a]
    ring_nf; simp
  linear_combination (2 * Real.pi * Complex.I) * hsum_c

lemma circleIntegral_kernel2_inv_sub_partB {R y : ℝ} (hR : 0 < R) (hy : 0 < y) (hyR : y < R)
    {a : ℂ} (ha : ‖a‖ < R) :
    (∮ z in C(0, R), (z - a)⁻¹ *
      (2 * Complex.I * (y : ℂ) * (R : ℂ) ^ 2 / ((R : ℂ) ^ 4 + (y : ℂ) ^ 2 * z ^ 2))) =
    2 * Real.pi * Complex.I *
      (2 * Complex.I * (y : ℂ) * (R : ℂ) ^ 2 / ((R : ℂ) ^ 4 + (y : ℂ) ^ 2 * a ^ 2)) := by
  let f : ℂ → ℂ := fun z =>
    2 * Complex.I * (y : ℂ) * (R : ℂ) ^ 2 / ((R : ℂ) ^ 4 + (y : ℂ) ^ 2 * z ^ 2)
  have hf_diff : ∀ z ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ f z := by
    intro z hz
    have hzn : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    have hden_ne : (R : ℂ) ^ 4 + (y : ℂ) ^ 2 * z ^ 2 ≠ 0 := by
      intro h0
      have h1 : ‖(y : ℂ) ^ 2 * z ^ 2‖ = ‖(R : ℂ) ^ 4‖ := by
        rw [show (y : ℂ) ^ 2 * z ^ 2 = -((R : ℂ) ^ 4) by linear_combination h0, norm_neg]
      rw [norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hy.le, Real.norm_of_nonneg hR.le] at h1
      have h2 : y ^ 2 * ‖z‖ ^ 2 ≤ y ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzn 2) (sq_nonneg y)
      have h3 : y ^ 2 * R ^ 2 < R ^ 4 := by
        have hy2 : y ^ 2 < R ^ 2 := pow_lt_pow_left₀ hyR hy.le (by norm_num)
        nlinarith [sq_pos_of_pos hR]
      linarith
    dsimp [f]
    exact (differentiableAt_const _).div
      ((differentiableAt_const _).add ((differentiableAt_const _).mul (differentiableAt_id.pow 2)))
      hden_ne
  have hci := circleIntegral_div_sub_of_differentiable_on_off_countable
    (s := (∅ : Set ℂ)) Set.countable_empty (mem_ball_zero_iff.mpr ha)
    (fun z hz => (hf_diff z hz).continuousAt.continuousWithinAt)
    (fun z hz => hf_diff z (ball_subset_closedBall hz.1))
  have hcongr : (∮ z in C(0, R), (z - a)⁻¹ * f z) = ∮ z in C(0, R), f z / (z - a) :=
    circleIntegral.integral_congr hR.le fun z _ => by ring
  rw [hcongr, hci]

/-! #### Contour Integral #1: Summability of `resSeq j / (poleSeq j)^2` and limit of `C_M` -/

noncomputable def contourC (hRH : RiemannHypothesis) (M : ℕ) : ℝ :=
  (Real.pi * posZeroSeq hRH M)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (xiRatio (circleMap 0 (posZeroSeq hRH M) θ)).im * Real.sin θ

lemma contourC_nonneg (hRH : RiemannHypothesis) (M : ℕ) : 0 ≤ contourC hRH M := by
  unfold contourC
  refine mul_nonneg (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (posZeroSeq_pos hRH M).le)) ?_
  exact intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
    xiRatio_im_mul_sin_nonneg hRH (posZeroSeq_pos hRH M) θ

lemma not_isPole_on_posZero_sphere (hRH : RiemannHypothesis) (M : ℕ) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) (posZeroSeq hRH M)) : ¬ IsPole z := by
  intro hp
  have hzn : ‖z‖ = posZeroSeq hRH M := mem_sphere_zero_iff_norm.mp hz
  rw [isPole_iff_poleSeq hRH] at hp
  rcases hp with rfl | ⟨j, rfl | rfl⟩
  · simp at hzn; linarith [posZeroSeq_pos hRH M]
  · rw [Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j).le] at hzn
    rcases lt_or_ge j M with hlt | hge
    · have h1 : poleSeq hRH j < posZeroSeq hRH (j + 1) := poleSeq_lt_posZero_succ hRH j
      have h2 : posZeroSeq hRH (j + 1) ≤ posZeroSeq hRH M :=
        (posZeroSeq_strictMono hRH).monotone (Nat.succ_le_of_lt hlt)
      linarith
    · have h1 : posZeroSeq hRH M ≤ posZeroSeq hRH j := (posZeroSeq_strictMono hRH).monotone hge
      have h2 : posZeroSeq hRH j < poleSeq hRH j := poleSeq_gt_posZero hRH j
      linarith
  · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j).le] at hzn
    rcases lt_or_ge j M with hlt | hge
    · have h1 : poleSeq hRH j < posZeroSeq hRH (j + 1) := poleSeq_lt_posZero_succ hRH j
      have h2 : posZeroSeq hRH (j + 1) ≤ posZeroSeq hRH M :=
        (posZeroSeq_strictMono hRH).monotone (Nat.succ_le_of_lt hlt)
      linarith
    · have h1 : posZeroSeq hRH M ≤ posZeroSeq hRH j := (posZeroSeq_strictMono hRH).monotone hge
      have h2 : posZeroSeq hRH j < poleSeq hRH j := poleSeq_gt_posZero hRH j
      linarith

lemma deriv_circleMap_mul_kernel1 {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    deriv (circleMap 0 R) θ * (1 / (circleMap 0 R θ) ^ 2 - 1 / (R : ℂ) ^ 2) =
      (((2 / R) * Real.sin θ : ℝ) : ℂ) := by
  rw [deriv_circleMap]
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hcm : circleMap 0 R θ = (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp [circleMap]
  rw [hcm]
  have hneg_exp : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      Complex.exp (-((θ : ℂ) * Complex.I)) := (Complex.exp_neg _).symm
  have halg : (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
      (1 / ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 - 1 / (R : ℂ) ^ 2) =
      (Complex.I / (R : ℂ)) *
        ((Complex.exp ((θ : ℂ) * Complex.I))⁻¹ - Complex.exp ((θ : ℂ) * Complex.I)) := by
    field_simp [hRne, hexp_ne]
  rw [halg, hneg_exp]
  have hneg_arg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hsin : (Complex.exp (-((θ : ℂ) * Complex.I)) - Complex.exp ((θ : ℂ) * Complex.I)) =
      -2 * Complex.I * (Real.sin θ : ℂ) := by
    rw [hneg_arg]
    apply Complex.ext
    · rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      simp
    · rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      simp [Complex.sin_ofReal_re]; ring
  rw [hsin]
  push_cast
  field_simp [hRne]
  ring_nf; simp

lemma contourC_eq (hRH : RiemannHypothesis) (M : ℕ) :
    contourC hRH M =
      (deriv (remExt hRH 0) 0).re + resZero / (posZeroSeq hRH M) ^ 2 -
        ∑ j ∈ Finset.range M,
          2 * resSeq hRH j * (1 / (poleSeq hRH j) ^ 2 - 1 / (posZeroSeq hRH M) ^ 2) := by
  set R := posZeroSeq hRH M
  have hR : 0 < R := posZeroSeq_pos hRH M
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let K1 : ℂ → ℂ := fun z => 1 / z ^ 2 - 1 / (R : ℂ) ^ 2
  have hK1_cont : ContinuousOn K1 (sphere (0 : ℂ) R) := by
    intro z hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm] at hz; linarith)
    exact ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hz_ne)).sub
      continuousAt_const).continuousWithinAt
  have hF_cont : ContinuousOn xiRatio (sphere (0 : ℂ) R) := fun z hz =>
    (xiRatio_differentiableAt_of_not_isPole
      (not_isPole_on_posZero_sphere hRH M hz)).continuousAt.continuousWithinAt
  -- Step 1: Im (∮ xiRatio * K1) = 2 * π * contourC hRH M
  have hIm_I1 : (∮ z in C(0, R), xiRatio z * K1 z).im = 2 * Real.pi * contourC hRH M := by
    unfold circleIntegral
    simp only [smul_eq_mul]
    have hci : IntervalIntegrable
        (fun θ : ℝ => deriv (circleMap 0 R) θ * (xiRatio (circleMap 0 R θ) * K1 (circleMap 0 R θ)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((hF_cont.mul hK1_cont).circleIntegrable hR.le).out
    have hswap := Complex.imCLM.intervalIntegral_comp_comm hci
    simp only [Complex.imCLM_apply] at hswap
    rw [← hswap]
    have hrew : (fun θ : ℝ =>
        (deriv (circleMap 0 R) θ * (xiRatio (circleMap 0 R θ) * K1 (circleMap 0 R θ))).im) =
        fun θ : ℝ => (2 / R) * ((xiRatio (circleMap 0 R θ)).im * Real.sin θ) := by
      ext θ
      have hmul : deriv (circleMap 0 R) θ * (xiRatio (circleMap 0 R θ) * K1 (circleMap 0 R θ)) =
          xiRatio (circleMap 0 R θ) * (deriv (circleMap 0 R) θ * K1 (circleMap 0 R θ)) := by ring
      rw [hmul, deriv_circleMap_mul_kernel1 hR θ, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add]
      ring
    rw [hrew, intervalIntegral.integral_const_mul]
    unfold contourC
    change 2 / R * ∫ θ in (0 : ℝ)..2 * Real.pi, (xiRatio (circleMap 0 R θ)).im * Real.sin θ =
      2 * Real.pi * ((Real.pi * R)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, (xiRatio (circleMap 0 R θ)).im * Real.sin θ)
    field_simp [Real.pi_ne_zero, hR.ne']
  -- Step 2: Evaluate `∮ xiRatio * K1` by splitting `xiRatio = remExt M + partialFrac M`
  have hsplit : (∮ z in C(0, R), xiRatio z * K1 z) =
      (∮ z in C(0, R), remExt hRH M z * K1 z) + (∮ z in C(0, R), partialFrac hRH M z * K1 z) := by
    have hcongr : (∮ z in C(0, R), xiRatio z * K1 z) =
        ∮ z in C(0, R), (remExt hRH M z * K1 z + partialFrac hRH M z * K1 z) := by
      refine circleIntegral.integral_congr hR.le fun z hz => ?_
      have hnp := not_isPole_on_posZero_sphere hRH M hz
      rw [remExt_eq_of_not_isPole hRH M hnp]
      ring
    have hrem_cont : ContinuousOn (remExt hRH M) (sphere (0 : ℂ) R) :=
      (remExt_differentiableOn_closedBall hRH M).continuousOn.mono sphere_subset_closedBall
    have hP_cont : ContinuousOn (partialFrac hRH M) (sphere (0 : ℂ) R) := by
      intro z hz
      have hnp := not_isPole_on_posZero_sphere hRH M hz
      have h1 := (remExt_analyticAt hRH M
        (lt_of_eq_of_lt (mem_sphere_zero_iff_norm.mp hz) (poleSeq_gt_posZero hRH M))).continuousAt
      have h2 := (xiRatio_differentiableAt_of_not_isPole hnp).continuousAt
      have heq : partialFrac hRH M =ᶠ[𝓝 z] fun w => xiRatio w - remExt hRH M w := by
        filter_upwards [(isOpen_not_isPole hRH).mem_nhds hnp] with w hw
        rw [remExt_eq_of_not_isPole hRH M hw]; ring
      exact ((h2.sub h1).congr heq.symm).continuousWithinAt
    have hci_remK1 : CircleIntegrable (fun z => remExt hRH M z * K1 z) 0 R :=
      ContinuousOn.circleIntegrable hR.le fun z hz => (hrem_cont z hz).mul (hK1_cont z hz)
    have hci_PK1 : CircleIntegrable (fun z => partialFrac hRH M z * K1 z) 0 R :=
      ContinuousOn.circleIntegrable hR.le fun z hz => (hP_cont z hz).mul (hK1_cont z hz)
    rw [hcongr, circleIntegral.integral_add hci_remK1 hci_PK1]
  -- Part A: `∮ remExt M * K1 = 2 * π * I * deriv (remExt M) 0`
  have hpartA : (∮ z in C(0, R), remExt hRH M z * K1 z) =
      2 * Real.pi * Complex.I * deriv (remExt hRH M) 0 := by
    have hrem_diff := remExt_differentiableOn_closedBall hRH M
    have hci1 : CircleIntegrable (fun z => (1 / (z - 0) ^ 2) * remExt hRH M z) 0 R := by
      refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm] at hz; linarith)
      exact ((continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow 2)
        (pow_ne_zero 2 (by simpa using hz_ne))).continuousWithinAt).mul
        ((hrem_diff.continuousOn.mono sphere_subset_closedBall) z hz)
    have hci2 : CircleIntegrable (fun z => (1 / (R : ℂ) ^ 2) * remExt hRH M z) 0 R :=
      circleIntegrable_const_mul _
        ((hrem_diff.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR.le)
    have hrew : (∮ z in C(0, R), remExt hRH M z * K1 z) =
        ∮ z in C(0, R), ((1 / (z - 0) ^ 2) * remExt hRH M z - (1 / (R : ℂ) ^ 2) * remExt hRH M z) :=
      circleIntegral.integral_congr hR.le fun z _ => by dsimp [K1]; ring
    rw [hrew, circleIntegral.integral_sub hci1 hci2]
    have h1 : (∮ z in C(0, R), (1 / (z - 0) ^ 2) * remExt hRH M z) =
        2 * Real.pi * Complex.I * deriv (remExt hRH M) 0 := by
      simpa [smul_eq_mul] using hrem_diff.deriv_eq_smul_circleIntegral hR
    have h2 : (∮ z in C(0, R), (1 / (R : ℂ) ^ 2) * remExt hRH M z) = 0 := by
      rw [circleIntegral.integral_const_mul]
      have hz0 := circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
        (s := (∅ : Set ℂ)) Set.countable_empty hrem_diff.continuousOn
        (fun z hz => ((hrem_diff.mono ball_subset_closedBall) z hz.1).differentiableAt
          (isOpen_ball.mem_nhds hz.1))
      rw [hz0, mul_zero]
    rw [h1, h2, sub_zero]
  -- Part B: `∮ partialFrac M * K1`
  have hpartB : (∮ z in C(0, R), partialFrac hRH M z * K1 z) =
      2 * Real.pi * Complex.I * ((resZero : ℂ) / (R : ℂ) ^ 2 +
        ∑ j ∈ Finset.range M, 2 * (resSeq hRH j : ℂ) / (R : ℂ) ^ 2) := by
    have hrew : (∮ z in C(0, R), partialFrac hRH M z * K1 z) =
        ∮ z in C(0, R), (-(resZero : ℂ) * (z⁻¹ * K1 z) -
          ∑ j ∈ Finset.range M, (pairedTerm (poleSeq hRH j) (resSeq hRH j) z * K1 z)) := by
      refine circleIntegral.integral_congr hR.le fun z _ => ?_
      unfold partialFrac
      rw [sub_mul, Finset.sum_mul]
      ring
    have hci0 : CircleIntegrable (fun z => -(resZero : ℂ) * (z⁻¹ * K1 z)) 0 R := by
      refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm] at hz; linarith)
      exact continuousWithinAt_const.mul
        (((continuousAt_id.inv₀ hz_ne).continuousWithinAt).mul (hK1_cont z hz))
    have hci_j : ∀ j ∈ Finset.range M,
        CircleIntegrable (fun z => pairedTerm (poleSeq hRH j) (resSeq hRH j) z * K1 z) 0 R := by
      intro j hj
      have hjM : j < M := Finset.mem_range.mp hj
      have haR : poleSeq hRH j < R :=
        lt_of_lt_of_le (poleSeq_lt_posZero_succ hRH j)
          ((posZeroSeq_strictMono hRH).monotone (Nat.succ_le_of_lt hjM))
      refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
      have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
      have h1 : z ≠ (poleSeq hRH j : ℂ) := fun h => by
        rw [h, Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j).le] at hzn; linarith
      have h2 : z ≠ -(poleSeq hRH j : ℂ) := fun h => by
        rw [h, norm_neg, Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j).le] at hzn
        linarith
      exact ((pairedTerm_analyticAt h1 h2).continuousAt.continuousWithinAt).mul (hK1_cont z hz)
    rw [hrew, circleIntegral.integral_sub hci0 (CircleIntegrable.fun_sum _ hci_j),
      circleIntegral.integral_const_mul, circleIntegral_kernel1_inv_self hR,
      circleIntegral.integral_fun_sum hci_j]
    have hterm_j : ∀ j ∈ Finset.range M,
        (∮ z in C(0, R), pairedTerm (poleSeq hRH j) (resSeq hRH j) z * K1 z) =
          -(2 * Real.pi * Complex.I * (2 * (resSeq hRH j : ℂ) / (R : ℂ) ^ 2)) := by
      intro j hj
      have hjM : j < M := Finset.mem_range.mp hj
      have ha_pos := poleSeq_pos hRH j
      have ha_ne : (poleSeq hRH j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
      have haR : poleSeq hRH j < R :=
        lt_of_lt_of_le (poleSeq_lt_posZero_succ hRH j)
          ((posZeroSeq_strictMono hRH).monotone (Nat.succ_le_of_lt hjM))
      have ha_norm : ‖(poleSeq hRH j : ℂ)‖ < R := by
        rwa [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      have hna_norm : ‖-(poleSeq hRH j : ℂ)‖ < R := by rwa [norm_neg]
      have hci_a1 : CircleIntegrable (fun z =>
          (resSeq hRH j : ℂ) * ((z - (poleSeq hRH j : ℂ))⁻¹ * K1 z)) 0 R := by
        refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
        have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
        have h1 : z - (poleSeq hRH j : ℂ) ≠ 0 := fun h => by
          rw [sub_eq_zero.mp h] at hzn; linarith
        exact continuousWithinAt_const.mul
          ((((continuousAt_id.sub continuousAt_const).inv₀ h1).continuousWithinAt).mul
            (hK1_cont z hz))
      have hci_a2 : CircleIntegrable (fun z =>
          (resSeq hRH j : ℂ) * ((z - -(poleSeq hRH j : ℂ))⁻¹ * K1 z)) 0 R := by
        refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
        have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
        have h1 : z - -(poleSeq hRH j : ℂ) ≠ 0 := fun h => by
          rw [sub_eq_zero.mp h] at hzn; linarith
        exact continuousWithinAt_const.mul
          ((((continuousAt_id.sub continuousAt_const).inv₀ h1).continuousWithinAt).mul
            (hK1_cont z hz))
      have hcongr_j : (∮ z in C(0, R), pairedTerm (poleSeq hRH j) (resSeq hRH j) z * K1 z) =
          ∮ z in C(0, R), ((resSeq hRH j : ℂ) * ((z - (poleSeq hRH j : ℂ))⁻¹ * K1 z) +
            (resSeq hRH j : ℂ) * ((z - -(poleSeq hRH j : ℂ))⁻¹ * K1 z)) := by
        refine circleIntegral.integral_congr hR.le fun z _ => ?_
        unfold pairedTerm
        rw [sub_neg_eq_add]
        ring
      rw [hcongr_j, circleIntegral.integral_add hci_a1 hci_a2,
        circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
        circleIntegral_kernel1_inv_sub hR ha_ne ha_norm,
        circleIntegral_kernel1_inv_sub hR (neg_ne_zero.mpr ha_ne) hna_norm]
      ring
    rw [Finset.sum_congr rfl hterm_j, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  -- Step 3: Combine and take `.im`!
  have hI1 : (∮ z in C(0, R), xiRatio z * K1 z) =
      2 * Real.pi * Complex.I *
        (((deriv (remExt hRH 0) 0).re + resZero / R ^ 2 -
          ∑ j ∈ Finset.range M,
            2 * resSeq hRH j * (1 / (poleSeq hRH j) ^ 2 - 1 / R ^ 2) : ℝ) : ℂ) := by
    rw [hsplit, hpartA, hpartB, remExt_deriv_zero hRH M]
    have hd0_real : deriv (remExt hRH 0) 0 = ((deriv (remExt hRH 0) 0).re : ℂ) :=
      Complex.ext rfl (by simp [remExt_zero_deriv_im hRH])
    push_cast
    rw [hd0_real]
    have hsum_eq : (∑ j ∈ Finset.range M,
          2 * (resSeq hRH j : ℂ) * (1 / (poleSeq hRH j : ℂ) ^ 2 - 1 / (R : ℂ) ^ 2)) =
        (∑ j ∈ Finset.range M, 2 * (resSeq hRH j : ℂ) / (poleSeq hRH j : ℂ) ^ 2) -
        (∑ j ∈ Finset.range M, 2 * (resSeq hRH j : ℂ) / (R : ℂ) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_eq]
    simp only [Complex.ofReal_re]
    ring
  have hIm_eq := congrArg Complex.im hI1
  rw [hIm_I1] at hIm_eq
  have hrhs_im : (2 * Real.pi * Complex.I *
      (((deriv (remExt hRH 0) 0).re + resZero / R ^ 2 -
        ∑ j ∈ Finset.range M,
          2 * resSeq hRH j * (1 / (poleSeq hRH j) ^ 2 - 1 / R ^ 2) : ℝ) : ℂ)).im =
      2 * Real.pi * ((deriv (remExt hRH 0) 0).re + resZero / R ^ 2 -
        ∑ j ∈ Finset.range M, 2 * resSeq hRH j * (1 / (poleSeq hRH j) ^ 2 - 1 / R ^ 2)) := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    simp [mul_assoc]
  rw [hrhs_im] at hIm_eq
  exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hIm_eq

lemma summable_resSeq_div_sq (hRH : RiemannHypothesis) :
    Summable (fun j : ℕ => resSeq hRH j / (poleSeq hRH j) ^ 2) := by
  refine summable_of_sum_range_le (fun j => div_nonneg (resSeq_pos hRH j).le (sq_nonneg _))
    (c := (deriv (remExt hRH 0) 0).re / 2) fun N => ?_
  have h_ev : ∀ᶠ M in atTop,
      ∑ j ∈ Finset.range N, 2 * resSeq hRH j *
        (1 / (poleSeq hRH j) ^ 2 - 1 / (posZeroSeq hRH M) ^ 2) ≤
      (deriv (remExt hRH 0) 0).re + resZero / (posZeroSeq hRH M) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop N] with M hMN
    have hC0 := contourC_nonneg hRH M
    rw [contourC_eq hRH M] at hC0
    have hsub : ∑ j ∈ Finset.range N, 2 * resSeq hRH j *
        (1 / (poleSeq hRH j) ^ 2 - 1 / (posZeroSeq hRH M) ^ 2) ≤
        ∑ j ∈ Finset.range M, 2 * resSeq hRH j *
          (1 / (poleSeq hRH j) ^ 2 - 1 / (posZeroSeq hRH M) ^ 2) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun j hj _ => ?_
      have hjM : j < M := Finset.mem_range.mp hj
      have haR : poleSeq hRH j < posZeroSeq hRH M :=
        lt_of_lt_of_le (poleSeq_lt_posZero_succ hRH j)
          ((posZeroSeq_strictMono hRH).monotone (Nat.succ_le_of_lt hjM))
      have hsq : (poleSeq hRH j) ^ 2 ≤ (posZeroSeq hRH M) ^ 2 :=
        pow_le_pow_left₀ (poleSeq_pos hRH j).le haR.le 2
      have hdiff : 0 ≤ 1 / (poleSeq hRH j) ^ 2 - 1 / (posZeroSeq hRH M) ^ 2 := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (sq_pos_of_pos (poleSeq_pos hRH j)) hsq
      exact mul_nonneg (by linarith [resSeq_pos hRH j]) hdiff
    linarith
  have hinv_sq : Tendsto (fun M => 1 / (posZeroSeq hRH M) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun M => (posZeroSeq hRH M) ^ 2) atTop atTop :=
      (posZeroSeq_tendsto_atTop hRH).atTop_mul_atTop₀ (posZeroSeq_tendsto_atTop hRH) |>.congr
        fun M => (sq _).symm
    exact (tendsto_inv_atTop_zero.comp hsq).congr fun M => (one_div _).symm
  have hL : Tendsto (fun M => ∑ j ∈ Finset.range N, 2 * resSeq hRH j *
      (1 / (poleSeq hRH j) ^ 2 - 1 / (posZeroSeq hRH M) ^ 2)) atTop
      (𝓝 (∑ j ∈ Finset.range N, 2 * resSeq hRH j * (1 / (poleSeq hRH j) ^ 2 - 0))) :=
    tendsto_finsetSum _ fun j _ =>
      (tendsto_const_nhds.sub hinv_sq).const_mul _
  have hR_lim : Tendsto (fun M => (deriv (remExt hRH 0) 0).re + resZero / (posZeroSeq hRH M) ^ 2)
      atTop (𝓝 ((deriv (remExt hRH 0) 0).re + resZero * 0)) := by
    have : (fun M => (deriv (remExt hRH 0) 0).re + resZero / (posZeroSeq hRH M) ^ 2) =
        fun M => (deriv (remExt hRH 0) 0).re + resZero * (1 / (posZeroSeq hRH M) ^ 2) := by
      ext M; ring
    rw [this]
    exact tendsto_const_nhds.add (hinv_sq.const_mul resZero)
  have hle := le_of_tendsto_of_tendsto hL hR_lim h_ev
  have h2 : 2 * ∑ j ∈ Finset.range N, resSeq hRH j / (poleSeq hRH j) ^ 2 =
      ∑ j ∈ Finset.range N, 2 * resSeq hRH j * (1 / (poleSeq hRH j) ^ 2 - 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  linarith

lemma tendsto_sum_resSeq_div_posZero_sq (hRH : RiemannHypothesis) :
    Tendsto (fun M => ∑ j ∈ Finset.range M, 2 * resSeq hRH j / (posZeroSeq hRH M) ^ 2)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsumm2 : Summable (fun j : ℕ => 2 * resSeq hRH j / (poleSeq hRH j) ^ 2) := by
    simpa [mul_div_assoc] using (summable_resSeq_div_sq hRH).mul_left 2
  have hhas := hsumm2.hasSum
  have htail := (hasSum_iff_tendsto_nat_of_nonneg (fun j => by
    exact div_nonneg (by linarith [resSeq_pos hRH j]) (sq_nonneg _)) _).mp hhas
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) (by linarith)
  let B : ℝ := ∑ j ∈ Finset.range K, 2 * resSeq hRH j
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ => by linarith [resSeq_pos hRH j]
  have hinv_sq : Tendsto (fun M => B / (posZeroSeq hRH M) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun M => (posZeroSeq hRH M) ^ 2) atTop atTop :=
      ((posZeroSeq_tendsto_atTop hRH).atTop_mul_atTop₀ (posZeroSeq_tendsto_atTop hRH)).congr
        fun M => (sq _).symm
    have h1 := (tendsto_inv_atTop_zero.comp hsq).const_mul B
    simpa [div_eq_mul_inv] using h1
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hinv_sq) (ε / 2) (by linarith)
  refine ⟨max K M₁, fun M hM => ?_⟩
  have hKM : K ≤ M := le_trans (le_max_left _ _) hM
  have hM₁M : M₁ ≤ M := le_trans (le_max_right _ _) hM
  have hnn : 0 ≤ ∑ j ∈ Finset.range M, 2 * resSeq hRH j / (posZeroSeq hRH M) ^ 2 :=
    Finset.sum_nonneg fun j _ => div_nonneg (by linarith [resSeq_pos hRH j]) (sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hsplit : ∑ j ∈ Finset.range M, 2 * resSeq hRH j / (posZeroSeq hRH M) ^ 2 =
      B / (posZeroSeq hRH M) ^ 2 +
        ∑ j ∈ Finset.Ico K M, 2 * resSeq hRH j / (posZeroSeq hRH M) ^ 2 := by
    rw [← Finset.sum_range_add_sum_Ico _ hKM, Finset.sum_div]
  have hpart1 : B / (posZeroSeq hRH M) ^ 2 < ε / 2 := by
    have := hM₁ M hM₁M
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hB_nn (sq_nonneg _))] at this
    exact this
  have hpart2 : ∑ j ∈ Finset.Ico K M, 2 * resSeq hRH j / (posZeroSeq hRH M) ^ 2 < ε / 2 := by
    have hle1 : ∑ j ∈ Finset.Ico K M, 2 * resSeq hRH j / (posZeroSeq hRH M) ^ 2 ≤
        ∑ j ∈ Finset.Ico K M, 2 * resSeq hRH j / (poleSeq hRH j) ^ 2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjM : j < M := (Finset.mem_Ico.mp hj).2
      have haR : poleSeq hRH j < posZeroSeq hRH M :=
        lt_of_lt_of_le (poleSeq_lt_posZero_succ hRH j)
          ((posZeroSeq_strictMono hRH).monotone (Nat.succ_le_of_lt hjM))
      exact div_le_div_of_nonneg_left (by linarith [resSeq_pos hRH j])
        (sq_pos_of_pos (poleSeq_pos hRH j))
        (pow_le_pow_left₀ (poleSeq_pos hRH j).le haR.le 2)
    have hle2 : ∑ j ∈ Finset.Ico K M, 2 * resSeq hRH j / (poleSeq hRH j) ^ 2 ≤
        (∑' j : ℕ, 2 * resSeq hRH j / (poleSeq hRH j) ^ 2) -
          ∑ j ∈ Finset.range K, 2 * resSeq hRH j / (poleSeq hRH j) ^ 2 := by
      have hM_le : ∑ j ∈ Finset.range M, 2 * resSeq hRH j / (poleSeq hRH j) ^ 2 ≤
          ∑' j : ℕ, 2 * resSeq hRH j / (poleSeq hRH j) ^ 2 :=
        hsumm2.sum_le_tsum (Finset.range M) fun j _ =>
          div_nonneg (by linarith [resSeq_pos hRH j]) (sq_nonneg _)
      rw [← Finset.sum_range_add_sum_Ico _ hKM] at hM_le
      linarith
    have hK_lt : (∑' j : ℕ, 2 * resSeq hRH j / (poleSeq hRH j) ^ 2) -
        ∑ j ∈ Finset.range K, 2 * resSeq hRH j / (poleSeq hRH j) ^ 2 < ε / 2 := by
      have h1 := hK K le_rfl
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg] at h1
      · exact h1
      · have := hsumm2.sum_le_tsum (Finset.range K) fun j _ =>
          div_nonneg (by linarith [resSeq_pos hRH j]) (sq_nonneg _)
        linarith
    linarith
  linarith

noncomputable def cLin (hRH : RiemannHypothesis) : ℝ :=
  (deriv (remExt hRH 0) 0).re - ∑' j : ℕ, 2 * resSeq hRH j / (poleSeq hRH j) ^ 2

lemma tendsto_contourC (hRH : RiemannHypothesis) :
    Tendsto (contourC hRH) atTop (𝓝 (cLin hRH)) := by
  have hsumm2 : Summable (fun j : ℕ => 2 * resSeq hRH j / (poleSeq hRH j) ^ 2) := by
    simpa [mul_div_assoc] using (summable_resSeq_div_sq hRH).mul_left 2
  have h1 : Tendsto (fun M => resZero / (posZeroSeq hRH M) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun M => (posZeroSeq hRH M) ^ 2) atTop atTop :=
      ((posZeroSeq_tendsto_atTop hRH).atTop_mul_atTop₀ (posZeroSeq_tendsto_atTop hRH)).congr
        fun M => (sq _).symm
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul resZero
  have h2 : Tendsto (fun M => ∑ j ∈ Finset.range M, 2 * resSeq hRH j / (poleSeq hRH j) ^ 2)
      atTop (𝓝 (∑' j : ℕ, 2 * resSeq hRH j / (poleSeq hRH j) ^ 2)) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun j =>
      div_nonneg (by linarith [resSeq_pos hRH j]) (sq_nonneg _)) _).mp hsumm2.hasSum
  have h3 := tendsto_sum_resSeq_div_posZero_sq hRH
  have hcomb : Tendsto (fun M =>
      ((deriv (remExt hRH 0) 0).re + resZero / (posZeroSeq hRH M) ^ 2) -
        (∑ j ∈ Finset.range M, 2 * resSeq hRH j / (poleSeq hRH j) ^ 2) +
        (∑ j ∈ Finset.range M, 2 * resSeq hRH j / (posZeroSeq hRH M) ^ 2))
      atTop (𝓝 (((deriv (remExt hRH 0) 0).re + 0) -
        (∑' j : ℕ, 2 * resSeq hRH j / (poleSeq hRH j) ^ 2) + 0)) :=
    ((tendsto_const_nhds.add h1).sub h2).add h3
  have heq_lim : ((deriv (remExt hRH 0) 0).re + 0) -
      (∑' j : ℕ, 2 * resSeq hRH j / (poleSeq hRH j) ^ 2) + 0 = cLin hRH := by
    unfold cLin; ring
  rw [heq_lim] at hcomb
  refine hcomb.congr fun M => ?_
  rw [contourC_eq hRH M]
  have hsum_sub : ∑ j ∈ Finset.range M,
      2 * resSeq hRH j * (1 / (poleSeq hRH j) ^ 2 - 1 / (posZeroSeq hRH M) ^ 2) =
      (∑ j ∈ Finset.range M, 2 * resSeq hRH j / (poleSeq hRH j) ^ 2) -
      (∑ j ∈ Finset.range M, 2 * resSeq hRH j / (posZeroSeq hRH M) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

lemma cLin_nonneg (hRH : RiemannHypothesis) : 0 ≤ cLin hRH :=
  ge_of_tendsto' (tendsto_contourC hRH) (contourC_nonneg hRH)

/-! #### Contour Integral #2: Exact imaginary-axis representation and `cLin = 0` -/

lemma deriv_circleMap_mul_kernel2 {R y : ℝ} (hR : 0 < R) (hy : 0 < y) (hyR : y < R) (θ : ℝ) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      (deriv (circleMap 0 R) θ *
        (2 * Complex.I * (y : ℂ) / ((circleMap 0 R θ) ^ 2 + (y : ℂ) ^ 2) -
          2 * Complex.I * (y : ℂ) * (R : ℂ) ^ 2 /
            ((R : ℂ) ^ 4 + (y : ℂ) ^ 2 * (circleMap 0 R θ) ^ 2))) =
      (((2 * y * R * (R ^ 2 - y ^ 2) / Real.pi) *
        (Real.sin θ / ((R ^ 2 + y ^ 2) ^ 2 * Real.cos θ ^ 2 +
          (R ^ 2 - y ^ 2) ^ 2 * Real.sin θ ^ 2)) : ℝ) : ℂ) := by
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  set c : ℝ := Real.cos θ
  set s : ℝ := Real.sin θ
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcs_c : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  let e : ℂ := (c : ℂ) + Complex.I * (s : ℂ)
  let eb : ℂ := (c : ℂ) - Complex.I * (s : ℂ)
  have he_mul : e * eb = 1 := by dsimp [e, eb]; ring_nf; simp; exact hcs_c
  have he_ne : e ≠ 0 := left_ne_zero_of_mul_eq_one he_mul
  have hcm : circleMap 0 R θ = (R : ℂ) * e := by
    simp only [circleMap, zero_add, Complex.exp_mul_I]
    dsimp [e]
    rw [show Complex.cos (θ : ℂ) = (c : ℂ) from (Complex.ofReal_cos θ).symm,
      show Complex.sin (θ : ℂ) = (s : ℂ) from (Complex.ofReal_sin θ).symm]
    ring
  let W : ℂ := (R : ℂ) ^ 2 * e + (y : ℂ) ^ 2 * eb
  let Wb : ℂ := (R : ℂ) ^ 2 * eb + (y : ℂ) ^ 2 * e
  have hWWb : W * Wb = (((R ^ 2 + y ^ 2) ^ 2 * c ^ 2 + (R ^ 2 - y ^ 2) ^ 2 * s ^ 2 : ℝ) : ℂ) := by
    dsimp [W, Wb, e, eb]; push_cast; ring_nf; simp; ring
  have hden_r_pos : 0 < (R ^ 2 + y ^ 2) ^ 2 * c ^ 2 + (R ^ 2 - y ^ 2) ^ 2 * s ^ 2 := by
    have h1 : 0 < (R ^ 2 - y ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
    have h2 : (R ^ 2 - y ^ 2) ^ 2 ≤ (R ^ 2 + y ^ 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg c, sq_nonneg s]
  have hWWb_ne : W * Wb ≠ 0 := by rw [hWWb]; exact Complex.ofReal_ne_zero.mpr hden_r_pos.ne'
  have hW_ne : W ≠ 0 := left_ne_zero_of_mul hWWb_ne
  have hWb_ne : Wb ≠ 0 := right_ne_zero_of_mul hWWb_ne
  have hD1_eq : ((R : ℂ) * e) ^ 2 + (y : ℂ) ^ 2 = W * e := by
    dsimp [W]; linear_combination -(y : ℂ) ^ 2 * he_mul
  have hD2_eq : (R : ℂ) ^ 4 + (y : ℂ) ^ 2 * ((R : ℂ) * e) ^ 2 = (R : ℂ) ^ 2 * (Wb * e) := by
    dsimp [Wb]; linear_combination -(R : ℂ) ^ 4 * he_mul
  have hWb_sub_W : Wb - W = -2 * Complex.I * ((R : ℂ) ^ 2 - (y : ℂ) ^ 2) * (s : ℂ) := by
    dsimp [W, Wb, e, eb]; ring
  rw [deriv_circleMap, hcm, hD1_eq, hD2_eq]
  have hfrac1 : e * (2 * Complex.I * (y : ℂ) / (W * e) -
      2 * Complex.I * (y : ℂ) * (R : ℂ) ^ 2 / ((R : ℂ) ^ 2 * (Wb * e))) =
      2 * Complex.I * (y : ℂ) * ((Wb - W) / (W * Wb)) := by
    field_simp [he_ne, hRne, hW_ne, hWb_ne]
  have hstep : (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ((R : ℂ) * e * Complex.I *
        (2 * Complex.I * (y : ℂ) / (W * e) -
          2 * Complex.I * (y : ℂ) * (R : ℂ) ^ 2 / ((R : ℂ) ^ 2 * (Wb * e)))) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ((R : ℂ) * Complex.I) *
        (e * (2 * Complex.I * (y : ℂ) / (W * e) -
          2 * Complex.I * (y : ℂ) * (R : ℂ) ^ 2 / ((R : ℂ) ^ 2 * (Wb * e)))) := by ring
  rw [hstep, hfrac1, hWb_sub_W, hWWb]
  push_cast
  have hden_c_ne : ((R : ℂ) ^ 2 + (y : ℂ) ^ 2) ^ 2 * (c : ℂ) ^ 2 +
      ((R : ℂ) ^ 2 - (y : ℂ) ^ 2) ^ 2 * (s : ℂ) ^ 2 ≠ 0 := by
    simpa [hWWb] using hWWb_ne
  field_simp [h2piI, hpi_ne, hden_c_ne]
  ring_nf; simp; ring

lemma xiRatio_imag_im_eq (hRH : RiemannHypothesis) {y : ℝ} (hy : 0 < y) :
    (xiRatio (Complex.I * (y : ℂ))).im =
      cLin hRH * y + resZero / y +
        ∑' j : ℕ, 2 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2) := by
  let K2 : ℝ → ℂ → ℂ := fun R z =>
    2 * Complex.I * (y : ℂ) / (z ^ 2 + (y : ℂ) ^ 2) -
      2 * Complex.I * (y : ℂ) * (R : ℂ) ^ 2 / ((R : ℂ) ^ 4 + (y : ℂ) ^ 2 * z ^ 2)
  let J : ℕ → ℂ := fun M =>
    (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z in C(0, posZeroSeq hRH M), xiRatio z * K2 (posZeroSeq hRH M) z
  have hEv : ∀ᶠ M in atTop, y < posZeroSeq hRH M :=
    (tendsto_atTop.mp (posZeroSeq_tendsto_atTop hRH)) (y + 1) |>.mono fun M hM => by linarith
  -- Part 1: Squeeze `(J M).im` between two sequences converging to `2 * y * cLin hRH`
  have hJ_squeeze : ∀ᶠ M in atTop,
      2 * y * ((posZeroSeq hRH M) ^ 2 * ((posZeroSeq hRH M) ^ 2 - y ^ 2) /
          ((posZeroSeq hRH M) ^ 2 + y ^ 2) ^ 2) * contourC hRH M ≤ (J M).im ∧
      (J M).im ≤ 2 * y * ((posZeroSeq hRH M) ^ 2 / ((posZeroSeq hRH M) ^ 2 - y ^ 2)) *
        contourC hRH M := by
    filter_upwards [hEv] with M hyR
    set R := posZeroSeq hRH M
    have hR : 0 < R := posZeroSeq_pos hRH M
    have hR2y2 : 0 < R ^ 2 - y ^ 2 := by nlinarith
    have hF_cont : ContinuousOn xiRatio (sphere (0 : ℂ) R) := fun z hz =>
      (xiRatio_differentiableAt_of_not_isPole
        (not_isPole_on_posZero_sphere hRH M hz)).continuousAt.continuousWithinAt
    have hK2_cont : ContinuousOn (K2 R) (sphere (0 : ℂ) R) := by
      intro z hz
      have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
      have hD1 : z ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
        intro h0
        have : ‖z ^ 2‖ = ‖(y : ℂ) ^ 2‖ := by
          rw [show z ^ 2 = -((y : ℂ) ^ 2) by linear_combination h0, norm_neg]
        rw [norm_pow, norm_pow, hzn, Complex.norm_real, Real.norm_of_nonneg hy.le] at this
        nlinarith
      have hD2 : (R : ℂ) ^ 4 + (y : ℂ) ^ 2 * z ^ 2 ≠ 0 := by
        intro h0
        have : ‖(y : ℂ) ^ 2 * z ^ 2‖ = ‖(R : ℂ) ^ 4‖ := by
          rw [show (y : ℂ) ^ 2 * z ^ 2 = -((R : ℂ) ^ 4) by linear_combination h0, norm_neg]
        rw [norm_mul, norm_pow, norm_pow, norm_pow, hzn, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hy.le, Real.norm_of_nonneg hR.le] at this
        nlinarith [sq_pos_of_pos hR]
      dsimp [K2]
      exact ((continuousAt_const.div ((continuousAt_id.pow 2).add continuousAt_const) hD1).sub
        (continuousAt_const.div (continuousAt_const.add
          (continuousAt_const.mul (continuousAt_id.pow 2))) hD2)).continuousWithinAt
    have hJim_eq : (J M).im = (2 * y * R * (R ^ 2 - y ^ 2) / Real.pi) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (xiRatio (circleMap 0 R θ)).im * Real.sin θ /
            ((R ^ 2 + y ^ 2) ^ 2 * Real.cos θ ^ 2 + (R ^ 2 - y ^ 2) ^ 2 * Real.sin θ ^ 2) := by
      dsimp [J]
      unfold circleIntegral
      simp only [smul_eq_mul]
      rw [← intervalIntegral.integral_const_mul]
      have hci : IntervalIntegrable
          (fun θ : ℝ => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
            (deriv (circleMap 0 R) θ * (xiRatio (circleMap 0 R θ) * K2 R (circleMap 0 R θ))))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (((hF_cont.mul hK2_cont).circleIntegrable hR.le).out).const_mul _
      have hswap := Complex.imCLM.intervalIntegral_comp_comm hci
      simp only [Complex.imCLM_apply] at hswap
      rw [← hswap]
      have hrew : (fun θ : ℝ =>
          ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
            (deriv (circleMap 0 R) θ * (xiRatio (circleMap 0 R θ) * K2 R (circleMap 0 R θ)))).im) =
          fun θ : ℝ => (2 * y * R * (R ^ 2 - y ^ 2) / Real.pi) *
            ((xiRatio (circleMap 0 R θ)).im * Real.sin θ /
              ((R ^ 2 + y ^ 2) ^ 2 * Real.cos θ ^ 2 + (R ^ 2 - y ^ 2) ^ 2 * Real.sin θ ^ 2)) := by
        ext θ
        have hmul : (2 * Real.pi * Complex.I : ℂ)⁻¹ *
            (deriv (circleMap 0 R) θ * (xiRatio (circleMap 0 R θ) * K2 R (circleMap 0 R θ))) =
            xiRatio (circleMap 0 R θ) * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
              (deriv (circleMap 0 R) θ * K2 R (circleMap 0 R θ))) := by ring
        rw [hmul, deriv_circleMap_mul_kernel2 hR hy hyR θ, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
        ring
      rw [hrew, intervalIntegral.integral_const_mul]
    rw [hJim_eq]
    have hcont_num : Continuous (fun θ : ℝ => (xiRatio (circleMap 0 R θ)).im * Real.sin θ) := by
      refine Continuous.mul ?_ Real.continuous_sin
      refine Complex.continuous_im.comp ?_
      rw [continuous_iff_continuousAt]
      intro θ
      have hmem : circleMap 0 R θ ∈ sphere (0 : ℂ) R := circleMap_mem_sphere 0 hR.le θ
      exact (xiRatio_differentiableAt_of_not_isPole
        (not_isPole_on_posZero_sphere hRH M hmem)).continuousAt.comp
        (continuous_circleMap 0 R).continuousAt
    have hcont_den : Continuous (fun θ : ℝ =>
        (R ^ 2 + y ^ 2) ^ 2 * Real.cos θ ^ 2 + (R ^ 2 - y ^ 2) ^ 2 * Real.sin θ ^ 2) := by
      fun_prop
    have hden_bounds : ∀ θ : ℝ,
        (R ^ 2 - y ^ 2) ^ 2 ≤
          (R ^ 2 + y ^ 2) ^ 2 * Real.cos θ ^ 2 + (R ^ 2 - y ^ 2) ^ 2 * Real.sin θ ^ 2 ∧
        (R ^ 2 + y ^ 2) ^ 2 * Real.cos θ ^ 2 + (R ^ 2 - y ^ 2) ^ 2 * Real.sin θ ^ 2 ≤
          (R ^ 2 + y ^ 2) ^ 2 := by
      intro θ
      have hcs := Real.cos_sq_add_sin_sq θ
      have hle : (R ^ 2 - y ^ 2) ^ 2 ≤ (R ^ 2 + y ^ 2) ^ 2 := by nlinarith
      constructor <;> nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
    have hden_ne : ∀ θ : ℝ,
        (R ^ 2 + y ^ 2) ^ 2 * Real.cos θ ^ 2 + (R ^ 2 - y ^ 2) ^ 2 * Real.sin θ ^ 2 ≠ 0 :=
      fun θ => ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hR2y2) (hden_bounds θ).1)
    have hint_mid : IntervalIntegrable (fun θ : ℝ =>
        (xiRatio (circleMap 0 R θ)).im * Real.sin θ /
          ((R ^ 2 + y ^ 2) ^ 2 * Real.cos θ ^ 2 + (R ^ 2 - y ^ 2) ^ 2 * Real.sin θ ^ 2))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hcont_num.div hcont_den hden_ne).intervalIntegrable 0 (2 * Real.pi)
    have hint_lo : IntervalIntegrable (fun θ : ℝ =>
        (xiRatio (circleMap 0 R θ)).im * Real.sin θ / (R ^ 2 + y ^ 2) ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hcont_num.div_const _).intervalIntegrable 0 (2 * Real.pi)
    have hint_hi : IntervalIntegrable (fun θ : ℝ =>
        (xiRatio (circleMap 0 R θ)).im * Real.sin θ / (R ^ 2 - y ^ 2) ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hcont_num.div_const _).intervalIntegrable 0 (2 * Real.pi)
    have hlo_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (xiRatio (circleMap 0 R θ)).im * Real.sin θ) / (R ^ 2 + y ^ 2) ^ 2 ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (xiRatio (circleMap 0 R θ)).im * Real.sin θ /
            ((R ^ 2 + y ^ 2) ^ 2 * Real.cos θ ^ 2 + (R ^ 2 - y ^ 2) ^ 2 * Real.sin θ ^ 2) := by
      rw [← intervalIntegral.integral_div]
      exact intervalIntegral.integral_mono_on (by positivity) hint_lo hint_mid fun θ _ =>
        div_le_div_of_nonneg_left (xiRatio_im_mul_sin_nonneg hRH hR θ)
          (lt_of_lt_of_le (sq_pos_of_pos hR2y2) (hden_bounds θ).1) (hden_bounds θ).2
    have hhi_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (xiRatio (circleMap 0 R θ)).im * Real.sin θ /
            ((R ^ 2 + y ^ 2) ^ 2 * Real.cos θ ^ 2 + (R ^ 2 - y ^ 2) ^ 2 * Real.sin θ ^ 2)) ≤
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (xiRatio (circleMap 0 R θ)).im * Real.sin θ) / (R ^ 2 - y ^ 2) ^ 2 := by
      rw [← intervalIntegral.integral_div]
      exact intervalIntegral.integral_mono_on (by positivity) hint_mid hint_hi fun θ _ =>
        div_le_div_of_nonneg_left (xiRatio_im_mul_sin_nonneg hRH hR θ)
          (sq_pos_of_pos hR2y2) (hden_bounds θ).1
    have hcoef_nn : 0 ≤ 2 * y * R * (R ^ 2 - y ^ 2) / Real.pi := by positivity
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hlo_int hcoef_nn
      refine le_trans ?_ h1
      unfold contourC
      change 2 * y * (R ^ 2 * (R ^ 2 - y ^ 2) / (R ^ 2 + y ^ 2) ^ 2) *
          ((Real.pi * R)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (xiRatio (circleMap 0 R θ)).im * Real.sin θ) ≤ _
      have heq : 2 * y * (R ^ 2 * (R ^ 2 - y ^ 2) / (R ^ 2 + y ^ 2) ^ 2) *
          ((Real.pi * R)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (xiRatio (circleMap 0 R θ)).im * Real.sin θ) =
          2 * y * R * (R ^ 2 - y ^ 2) / Real.pi *
            ((∫ θ in (0 : ℝ)..(2 * Real.pi),
              (xiRatio (circleMap 0 R θ)).im * Real.sin θ) / (R ^ 2 + y ^ 2) ^ 2) := by
        field_simp [Real.pi_ne_zero, hR.ne']
      exact le_of_eq heq
    · have h1 := mul_le_mul_of_nonneg_left hhi_int hcoef_nn
      refine le_trans h1 ?_
      unfold contourC
      change _ ≤ 2 * y * (R ^ 2 / (R ^ 2 - y ^ 2)) *
          ((Real.pi * R)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (xiRatio (circleMap 0 R θ)).im * Real.sin θ)
      have heq : 2 * y * R * (R ^ 2 - y ^ 2) / Real.pi *
            ((∫ θ in (0 : ℝ)..(2 * Real.pi),
              (xiRatio (circleMap 0 R θ)).im * Real.sin θ) / (R ^ 2 - y ^ 2) ^ 2) =
          2 * y * (R ^ 2 / (R ^ 2 - y ^ 2)) *
            ((Real.pi * R)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (xiRatio (circleMap 0 R θ)).im * Real.sin θ) := by
        field_simp [Real.pi_ne_zero, hR.ne', hR2y2.ne']
      exact le_of_eq heq
  have hJ_lim1 : Tendsto (fun M => (J M).im) atTop (𝓝 (2 * y * cLin hRH)) := by
    have hinv_sq : Tendsto (fun M => 1 / (posZeroSeq hRH M) ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun M => (posZeroSeq hRH M) ^ 2) atTop atTop :=
        ((posZeroSeq_tendsto_atTop hRH).atTop_mul_atTop₀ (posZeroSeq_tendsto_atTop hRH)).congr
          fun M => (sq _).symm
      exact (tendsto_inv_atTop_zero.comp hsq).congr fun M => (one_div _).symm
    have hrat_lo : Tendsto (fun M =>
        (posZeroSeq hRH M) ^ 2 * ((posZeroSeq hRH M) ^ 2 - y ^ 2) /
          ((posZeroSeq hRH M) ^ 2 + y ^ 2) ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun M => (1 - y ^ 2 * (1 / (posZeroSeq hRH M) ^ 2)) /
          (1 + y ^ 2 * (1 / (posZeroSeq hRH M) ^ 2)) ^ 2) atTop
          (𝓝 ((1 - y ^ 2 * 0) / (1 + y ^ 2 * 0) ^ 2)) :=
        (tendsto_const_nhds.sub (hinv_sq.const_mul (y ^ 2))).div
          ((tendsto_const_nhds.add (hinv_sq.const_mul (y ^ 2))).pow 2) (by norm_num)
      simp only [mul_zero, sub_zero, add_zero, one_pow, div_one] at h1
      refine h1.congr' (hEv.mono fun M hyR => ?_)
      have hRne : posZeroSeq hRH M ≠ 0 := (posZeroSeq_pos hRH M).ne'
      field_simp [hRne]
    have hrat_hi : Tendsto (fun M =>
        (posZeroSeq hRH M) ^ 2 / ((posZeroSeq hRH M) ^ 2 - y ^ 2)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun M => 1 / (1 - y ^ 2 * (1 / (posZeroSeq hRH M) ^ 2))) atTop
          (𝓝 (1 / (1 - y ^ 2 * 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.sub (hinv_sq.const_mul (y ^ 2))) (by norm_num)
      simp only [mul_zero, sub_zero, div_one] at h1
      refine h1.congr' (hEv.mono fun M hyR => ?_)
      have hRne : posZeroSeq hRH M ≠ 0 := (posZeroSeq_pos hRH M).ne'
      field_simp [hRne]
    have hlo_lim : Tendsto (fun M => 2 * y *
        ((posZeroSeq hRH M) ^ 2 * ((posZeroSeq hRH M) ^ 2 - y ^ 2) /
          ((posZeroSeq hRH M) ^ 2 + y ^ 2) ^ 2) * contourC hRH M)
        atTop (𝓝 (2 * y * cLin hRH)) := by
      simpa using ((hrat_lo.const_mul (2 * y)).mul (tendsto_contourC hRH))
    have hhi_lim : Tendsto (fun M => 2 * y *
        ((posZeroSeq hRH M) ^ 2 / ((posZeroSeq hRH M) ^ 2 - y ^ 2)) * contourC hRH M)
        atTop (𝓝 (2 * y * cLin hRH)) := by
      simpa using ((hrat_hi.const_mul (2 * y)).mul (tendsto_contourC hRH))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (hJ_squeeze.mono fun _ h => h.1) (hJ_squeeze.mono fun _ h => h.2)
  -- Part 2: Evaluate `J M` via residues for all `M` with `y < posZeroSeq hRH M`
  have hJ_res : ∀ᶠ M in atTop,
      (J M).im = 2 * (xiRatio (Complex.I * (y : ℂ))).im - 2 * resZero / y -
        (∑ j ∈ Finset.range M, 4 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2)) +
        2 * y * resZero / (posZeroSeq hRH M) ^ 2 +
        ∑ j ∈ Finset.range M, 4 * y * resSeq hRH j * (posZeroSeq hRH M) ^ 2 /
          ((posZeroSeq hRH M) ^ 4 + y ^ 2 * (poleSeq hRH j) ^ 2) := by
    filter_upwards [hEv] with M hyR
    set R := posZeroSeq hRH M
    have hR : 0 < R := posZeroSeq_pos hRH M
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hIy_ball : Complex.I * (y : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hy.le]
      exact hyR
    have hnegIy_ball : -(Complex.I * (y : ℂ)) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_neg]
      exact mem_ball_zero_iff.mp hIy_ball
    have hK2_cont : ContinuousOn (K2 R) (sphere (0 : ℂ) R) := by
      intro z hz
      have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
      have hD1 : z ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
        intro h0
        have : ‖z ^ 2‖ = ‖(y : ℂ) ^ 2‖ := by
          rw [show z ^ 2 = -((y : ℂ) ^ 2) by linear_combination h0, norm_neg]
        rw [norm_pow, norm_pow, hzn, Complex.norm_real, Real.norm_of_nonneg hy.le] at this
        nlinarith
      have hD2 : (R : ℂ) ^ 4 + (y : ℂ) ^ 2 * z ^ 2 ≠ 0 := by
        intro h0
        have : ‖(y : ℂ) ^ 2 * z ^ 2‖ = ‖(R : ℂ) ^ 4‖ := by
          rw [show (y : ℂ) ^ 2 * z ^ 2 = -((R : ℂ) ^ 4) by linear_combination h0, norm_neg]
        rw [norm_mul, norm_pow, norm_pow, norm_pow, hzn, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hy.le, Real.norm_of_nonneg hR.le] at this
        have hy2 : y ^ 2 < R ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos hR]
      dsimp [K2]
      exact ((continuousAt_const.div ((continuousAt_id.pow 2).add continuousAt_const) hD1).sub
        (continuousAt_const.div (continuousAt_const.add
          (continuousAt_const.mul (continuousAt_id.pow 2))) hD2)).continuousWithinAt
    have hrem_diff := remExt_differentiableOn_closedBall hRH M
    have hrem_cont : ContinuousOn (remExt hRH M) (sphere (0 : ℂ) R) :=
      hrem_diff.continuousOn.mono sphere_subset_closedBall
    have hP_cont : ContinuousOn (partialFrac hRH M) (sphere (0 : ℂ) R) := by
      intro z hz
      have hnp := not_isPole_on_posZero_sphere hRH M hz
      have h1 := (remExt_analyticAt hRH M
        (lt_of_eq_of_lt (mem_sphere_zero_iff_norm.mp hz) (poleSeq_gt_posZero hRH M))).continuousAt
      have h2 := (xiRatio_differentiableAt_of_not_isPole hnp).continuousAt
      have heq : partialFrac hRH M =ᶠ[𝓝 z] fun w => xiRatio w - remExt hRH M w := by
        filter_upwards [(isOpen_not_isPole hRH).mem_nhds hnp] with w hw
        rw [remExt_eq_of_not_isPole hRH M hw]; ring
      exact ((h2.sub h1).congr heq.symm).continuousWithinAt
    have hsplit : (∮ z in C(0, R), xiRatio z * K2 R z) =
        (∮ z in C(0, R), remExt hRH M z * K2 R z) +
          (∮ z in C(0, R), partialFrac hRH M z * K2 R z) := by
      have hcongr : (∮ z in C(0, R), xiRatio z * K2 R z) =
          ∮ z in C(0, R), (remExt hRH M z * K2 R z + partialFrac hRH M z * K2 R z) := by
        refine circleIntegral.integral_congr hR.le fun z hz => ?_
        rw [remExt_eq_of_not_isPole hRH M (not_isPole_on_posZero_sphere hRH M hz)]; ring
      have hci_r : CircleIntegrable (fun z => remExt hRH M z * K2 R z) 0 R :=
        ContinuousOn.circleIntegrable hR.le fun z hz => (hrem_cont z hz).mul (hK2_cont z hz)
      have hci_p : CircleIntegrable (fun z => partialFrac hRH M z * K2 R z) 0 R :=
        ContinuousOn.circleIntegrable hR.le fun z hz => (hP_cont z hz).mul (hK2_cont z hz)
      rw [hcongr, circleIntegral.integral_add hci_r hci_p]
    -- Part A: `∮ remExt M * K2 R = 2 * π * I * (2 * remExt M (I * y))`
    have hpartA : (∮ z in C(0, R), remExt hRH M z * K2 R z) =
        2 * Real.pi * Complex.I * (2 * remExt hRH M (Complex.I * (y : ℂ))) := by
      let gB : ℂ → ℂ := fun z =>
        remExt hRH M z * (2 * Complex.I * (y : ℂ) * (R : ℂ) ^ 2 /
          ((R : ℂ) ^ 4 + (y : ℂ) ^ 2 * z ^ 2))
      have hgB_diff : DifferentiableOn ℂ gB (closedBall (0 : ℂ) R) := by
        intro z hz
        have hzn : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
        have hD2 : (R : ℂ) ^ 4 + (y : ℂ) ^ 2 * z ^ 2 ≠ 0 := by
          intro h0
          have : ‖(y : ℂ) ^ 2 * z ^ 2‖ = ‖(R : ℂ) ^ 4‖ := by
            rw [show (y : ℂ) ^ 2 * z ^ 2 = -((R : ℂ) ^ 4) by linear_combination h0, norm_neg]
          rw [norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hy.le, Real.norm_of_nonneg hR.le] at this
          have h2 : y ^ 2 * ‖z‖ ^ 2 ≤ y ^ 2 * R ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzn 2) (sq_nonneg y)
          have hy2 : y ^ 2 < R ^ 2 := by nlinarith
          nlinarith [sq_pos_of_pos hR]
        have hf_d : DifferentiableAt ℂ (fun w : ℂ =>
            2 * Complex.I * (y : ℂ) * (R : ℂ) ^ 2 / ((R : ℂ) ^ 4 + (y : ℂ) ^ 2 * w ^ 2)) z :=
          (differentiableAt_const _).div
            ((differentiableAt_const _).add ((differentiableAt_const _).mul
              (differentiableAt_id.pow 2))) hD2
        exact (hrem_diff z hz).mul hf_d.differentiableWithinAt
      have hcongr : (∮ z in C(0, R), remExt hRH M z * K2 R z) =
          ∮ z in C(0, R), ((remExt hRH M z / (z - Complex.I * (y : ℂ)) -
            remExt hRH M z / (z - -(Complex.I * (y : ℂ)))) - gB z) := by
        refine circleIntegral.integral_congr hR.le fun z hz => ?_
        have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
        have hz1 : z - Complex.I * (y : ℂ) ≠ 0 := fun h => by
          have : ‖z‖ = y := by
            rw [sub_eq_zero.mp h, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg hy.le]
          linarith
        have hz2 : z - -(Complex.I * (y : ℂ)) ≠ 0 := fun h => by
          have : ‖z‖ = y := by
            rw [sub_eq_zero.mp h, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg hy.le]
          linarith
        have hz2y2 : z ^ 2 + (y : ℂ) ^ 2 =
            (z - Complex.I * (y : ℂ)) * (z - -(Complex.I * (y : ℂ))) := by
          ring_nf; simp
        dsimp [K2, gB]
        rw [hz2y2]
        field_simp [hz1, hz2]
        ring
      have hci1 : CircleIntegrable (fun z => remExt hRH M z / (z - Complex.I * (y : ℂ))) 0 R := by
        refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
        refine (hrem_cont z hz).div (continuousWithinAt_id.sub continuousWithinAt_const) ?_
        intro h0
        have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
        have : ‖z‖ = y := by
          rw [sub_eq_zero.mp h0, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg hy.le]
        linarith
      have hci2 : CircleIntegrable
          (fun z => remExt hRH M z / (z - -(Complex.I * (y : ℂ)))) 0 R := by
        refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
        refine (hrem_cont z hz).div (continuousWithinAt_id.sub continuousWithinAt_const) ?_
        intro h0
        have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
        have : ‖z‖ = y := by
          rw [sub_eq_zero.mp h0, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg hy.le]
        linarith
      have hciB : CircleIntegrable gB 0 R :=
        (hgB_diff.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR.le
      rw [hcongr, circleIntegral.integral_sub (circleIntegrable_sub hci1 hci2) hciB,
        circleIntegral.integral_sub hci1 hci2,
        circleIntegral_div_sub_of_differentiable_on_off_countable (s := (∅ : Set ℂ))
          Set.countable_empty hIy_ball hrem_diff.continuousOn
          (fun z hz => ((hrem_diff.mono ball_subset_closedBall) z hz.1).differentiableAt
            (isOpen_ball.mem_nhds hz.1)),
        circleIntegral_div_sub_of_differentiable_on_off_countable (s := (∅ : Set ℂ))
          Set.countable_empty hnegIy_ball hrem_diff.continuousOn
          (fun z hz => ((hrem_diff.mono ball_subset_closedBall) z hz.1).differentiableAt
            (isOpen_ball.mem_nhds hz.1)),
        circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le (s := (∅ : Set ℂ))
          Set.countable_empty hgB_diff.continuousOn
          (fun z hz => ((hgB_diff.mono ball_subset_closedBall) z hz.1).differentiableAt
            (isOpen_ball.mem_nhds hz.1)),
        sub_zero]
      have hlt_Iy : ‖Complex.I * (y : ℂ)‖ < poleSeq hRH M :=
        lt_trans (mem_ball_zero_iff.mp hIy_ball) (poleSeq_gt_posZero hRH M)
      rw [remExt_odd_of_lt hRH M hlt_Iy]
      ring
    -- Helper: `∮ (z - a)⁻¹ * K2 R z` for real `a` with `|a| < R`
    have hK2_pole : ∀ a : ℂ, ‖a‖ < R → a.im = 0 →
        (∮ z in C(0, R), (z - a)⁻¹ * K2 R z) =
          -(2 * Real.pi * Complex.I *
            (2 * Complex.I * (y : ℂ) * (R : ℂ) ^ 2 / ((R : ℂ) ^ 4 + (y : ℂ) ^ 2 * a ^ 2))) := by
      intro a ha haim
      have hciA : CircleIntegrable (fun z =>
          (z - a)⁻¹ * (2 * Complex.I * (y : ℂ) / (z ^ 2 + (y : ℂ) ^ 2))) 0 R := by
        refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
        have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
        have h1 : z - a ≠ 0 := fun h => by rw [sub_eq_zero.mp h] at hzn; linarith
        have hD1 : z ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
          intro h0
          have : ‖z ^ 2‖ = ‖(y : ℂ) ^ 2‖ := by
            rw [show z ^ 2 = -((y : ℂ) ^ 2) by linear_combination h0, norm_neg]
          rw [norm_pow, norm_pow, hzn, Complex.norm_real, Real.norm_of_nonneg hy.le] at this
          nlinarith
        exact (((continuousAt_id.sub continuousAt_const).inv₀ h1).mul
          (continuousAt_const.div ((continuousAt_id.pow 2).add continuousAt_const)
            hD1)).continuousWithinAt
      have hciB : CircleIntegrable (fun z =>
          (z - a)⁻¹ * (2 * Complex.I * (y : ℂ) * (R : ℂ) ^ 2 /
            ((R : ℂ) ^ 4 + (y : ℂ) ^ 2 * z ^ 2))) 0 R := by
        refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
        have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
        have h1 : z - a ≠ 0 := fun h => by rw [sub_eq_zero.mp h] at hzn; linarith
        have hD2 : (R : ℂ) ^ 4 + (y : ℂ) ^ 2 * z ^ 2 ≠ 0 := by
          intro h0
          have : ‖(y : ℂ) ^ 2 * z ^ 2‖ = ‖(R : ℂ) ^ 4‖ := by
            rw [show (y : ℂ) ^ 2 * z ^ 2 = -((R : ℂ) ^ 4) by linear_combination h0, norm_neg]
          rw [norm_mul, norm_pow, norm_pow, norm_pow, hzn, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hy.le, Real.norm_of_nonneg hR.le] at this
          have hy2 : y ^ 2 < R ^ 2 := by nlinarith
          nlinarith [sq_pos_of_pos hR]
        exact (((continuousAt_id.sub continuousAt_const).inv₀ h1).mul
          (continuousAt_const.div (continuousAt_const.add
            (continuousAt_const.mul (continuousAt_id.pow 2))) hD2)).continuousWithinAt
      have hrew : (∮ z in C(0, R), (z - a)⁻¹ * K2 R z) =
          ∮ z in C(0, R), ((z - a)⁻¹ * (2 * Complex.I * (y : ℂ) / (z ^ 2 + (y : ℂ) ^ 2)) -
            (z - a)⁻¹ * (2 * Complex.I * (y : ℂ) * (R : ℂ) ^ 2 /
              ((R : ℂ) ^ 4 + (y : ℂ) ^ 2 * z ^ 2))) :=
        circleIntegral.integral_congr hR.le fun z _ => by dsimp [K2]; ring
      rw [hrew, circleIntegral.integral_sub hciA hciB,
        circleIntegral_kernel2_inv_sub_partA hR hy hyR ha haim,
        circleIntegral_kernel2_inv_sub_partB hR hy hyR ha, zero_sub]
    -- Part B: `∮ partialFrac M * K2 R`
    have hpartB : (∮ z in C(0, R), partialFrac hRH M z * K2 R z) =
        2 * Real.pi * Complex.I *
          (2 * Complex.I * (y : ℂ) * ((resZero : ℂ) / (R : ℂ) ^ 2) +
            ∑ j ∈ Finset.range M,
              4 * Complex.I * (y : ℂ) * (resSeq hRH j : ℂ) * (R : ℂ) ^ 2 /
                ((R : ℂ) ^ 4 + (y : ℂ) ^ 2 * (poleSeq hRH j : ℂ) ^ 2)) := by
      have hrew : (∮ z in C(0, R), partialFrac hRH M z * K2 R z) =
          ∮ z in C(0, R), (-(resZero : ℂ) * ((z - 0)⁻¹ * K2 R z) -
            ∑ j ∈ Finset.range M, (pairedTerm (poleSeq hRH j) (resSeq hRH j) z * K2 R z)) := by
        refine circleIntegral.integral_congr hR.le fun z _ => ?_
        unfold partialFrac
        rw [sub_mul, Finset.sum_mul, sub_zero]
        ring
      have hci0 : CircleIntegrable (fun z => -(resZero : ℂ) * ((z - 0)⁻¹ * K2 R z)) 0 R := by
        refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
        have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
        have h1 : z - 0 ≠ 0 := fun h => by rw [sub_zero] at h; rw [h, norm_zero] at hzn; linarith
        exact continuousWithinAt_const.mul
          ((((continuousAt_id.sub continuousAt_const).inv₀ h1).continuousWithinAt).mul
            (hK2_cont z hz))
      have hci_j : ∀ j ∈ Finset.range M,
          CircleIntegrable (fun z => pairedTerm (poleSeq hRH j) (resSeq hRH j) z * K2 R z) 0 R := by
        intro j hj
        have haR : poleSeq hRH j < R :=
          lt_of_lt_of_le (poleSeq_lt_posZero_succ hRH j)
            ((posZeroSeq_strictMono hRH).monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
        refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
        have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
        have h1 : z ≠ (poleSeq hRH j : ℂ) := fun h => by
          rw [h, Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j).le] at hzn; linarith
        have h2 : z ≠ -(poleSeq hRH j : ℂ) := fun h => by
          rw [h, norm_neg, Complex.norm_real, Real.norm_of_nonneg (poleSeq_pos hRH j).le] at hzn
          linarith
        exact ((pairedTerm_analyticAt h1 h2).continuousAt.continuousWithinAt).mul (hK2_cont z hz)
      rw [hrew, circleIntegral.integral_sub hci0 (CircleIntegrable.fun_sum _ hci_j),
        circleIntegral.integral_const_mul,
        hK2_pole 0 (by simpa using hR) (by simp),
        circleIntegral.integral_fun_sum hci_j]
      have hterm_j : ∀ j ∈ Finset.range M,
          (∮ z in C(0, R), pairedTerm (poleSeq hRH j) (resSeq hRH j) z * K2 R z) =
            -(2 * Real.pi * Complex.I *
              (4 * Complex.I * (y : ℂ) * (resSeq hRH j : ℂ) * (R : ℂ) ^ 2 /
                ((R : ℂ) ^ 4 + (y : ℂ) ^ 2 * (poleSeq hRH j : ℂ) ^ 2))) := by
        intro j hj
        have ha_pos := poleSeq_pos hRH j
        have haR : poleSeq hRH j < R :=
          lt_of_lt_of_le (poleSeq_lt_posZero_succ hRH j)
            ((posZeroSeq_strictMono hRH).monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
        have ha_norm : ‖(poleSeq hRH j : ℂ)‖ < R := by
          rwa [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
        have hna_norm : ‖-(poleSeq hRH j : ℂ)‖ < R := by rwa [norm_neg]
        have hci_a1 : CircleIntegrable (fun z =>
            (resSeq hRH j : ℂ) * ((z - (poleSeq hRH j : ℂ))⁻¹ * K2 R z)) 0 R := by
          refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
          have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
          have h1 : z - (poleSeq hRH j : ℂ) ≠ 0 := fun h => by
            rw [sub_eq_zero.mp h] at hzn; linarith
          exact continuousWithinAt_const.mul
            ((((continuousAt_id.sub continuousAt_const).inv₀ h1).continuousWithinAt).mul
              (hK2_cont z hz))
        have hci_a2 : CircleIntegrable (fun z =>
            (resSeq hRH j : ℂ) * ((z - -(poleSeq hRH j : ℂ))⁻¹ * K2 R z)) 0 R := by
          refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
          have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
          have h1 : z - -(poleSeq hRH j : ℂ) ≠ 0 := fun h => by
            rw [sub_eq_zero.mp h] at hzn; linarith
          exact continuousWithinAt_const.mul
            ((((continuousAt_id.sub continuousAt_const).inv₀ h1).continuousWithinAt).mul
              (hK2_cont z hz))
        have hcongr_j : (∮ z in C(0, R), pairedTerm (poleSeq hRH j) (resSeq hRH j) z * K2 R z) =
            ∮ z in C(0, R), ((resSeq hRH j : ℂ) * ((z - (poleSeq hRH j : ℂ))⁻¹ * K2 R z) +
              (resSeq hRH j : ℂ) * ((z - -(poleSeq hRH j : ℂ))⁻¹ * K2 R z)) := by
          refine circleIntegral.integral_congr hR.le fun z _ => ?_
          unfold pairedTerm; rw [sub_neg_eq_add]; ring
        rw [hcongr_j, circleIntegral.integral_add hci_a1 hci_a2,
          circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
          hK2_pole (poleSeq hRH j : ℂ) ha_norm (by simp),
          hK2_pole (-(poleSeq hRH j : ℂ)) hna_norm (by simp), neg_sq]
        ring
      rw [Finset.sum_congr rfl hterm_j, Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
      field_simp [hRne]
      ring
    -- Combine hpartA and hpartB into `J M` and take `.im`!
    have hJ_val : J M = 2 * remExt hRH M (Complex.I * (y : ℂ)) +
        2 * Complex.I * (y : ℂ) * ((resZero : ℂ) / (R : ℂ) ^ 2) +
        ∑ j ∈ Finset.range M,
          4 * Complex.I * (y : ℂ) * (resSeq hRH j : ℂ) * (R : ℂ) ^ 2 /
            ((R : ℂ) ^ 4 + (y : ℂ) ^ 2 * (poleSeq hRH j : ℂ) ^ 2) := by
      dsimp [J]
      rw [hsplit, hpartA, hpartB, ← mul_add, inv_mul_cancel_left₀ h2piI, add_assoc]
    have hIy_np : ¬ IsPole (Complex.I * (y : ℂ)) := fun hp =>
      deriv_Xi_ne_zero_of_im_ne_zero hRH (by simp [hy.ne']) hp.1
    rw [remExt_eq_of_not_isPole hRH M hIy_np] at hJ_val
    have hP_Iy_im : (partialFrac hRH M (Complex.I * (y : ℂ))).im =
        resZero / y +
          ∑ j ∈ Finset.range M, 2 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2) := by
      unfold partialFrac
      rw [Complex.sub_im, Complex.im_sum]
      have h1 : (-(resZero : ℂ) / (Complex.I * (y : ℂ))).im = resZero / y := by
        have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
        have : -(resZero : ℂ) / (Complex.I * (y : ℂ)) = Complex.I * ((resZero / y : ℝ) : ℂ) := by
          push_cast; field_simp [Complex.I_ne_zero, hy_ne]; ring_nf; simp
        rw [this]; simp
      have h2 : ∀ j ∈ Finset.range M,
          (pairedTerm (poleSeq hRH j) (resSeq hRH j) (Complex.I * (y : ℂ))).im =
            -(2 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2)) := by
        intro j _
        unfold pairedTerm
        set a := poleSeq hRH j
        set b := resSeq hRH j
        have ha_pos := poleSeq_pos hRH j
        have h1ne : Complex.I * (y : ℂ) - (a : ℂ) ≠ 0 := by
          intro h0; have := congrArg Complex.im h0; simp at this; linarith
        have h2ne : Complex.I * (y : ℂ) + (a : ℂ) ≠ 0 := by
          intro h0; have := congrArg Complex.im h0; simp at this; linarith
        have hden : (a : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
          exact_mod_cast (show a ^ 2 + y ^ 2 ≠ 0 by positivity)
        have heq : (b : ℂ) / (Complex.I * (y : ℂ) - (a : ℂ)) +
            (b : ℂ) / (Complex.I * (y : ℂ) + (a : ℂ)) =
            Complex.I * ((-(2 * y * b / (a ^ 2 + y ^ 2)) : ℝ) : ℂ) := by
          have hmul : (Complex.I * (y : ℂ) - (a : ℂ)) * (Complex.I * (y : ℂ) + (a : ℂ)) =
              -((a : ℂ) ^ 2 + (y : ℂ) ^ 2) := by ring_nf; simp
          push_cast
          have hsum : (b : ℂ) / (Complex.I * (y : ℂ) - (a : ℂ)) +
              (b : ℂ) / (Complex.I * (y : ℂ) + (a : ℂ)) =
              (b : ℂ) * (2 * Complex.I * (y : ℂ)) /
                ((Complex.I * (y : ℂ) - (a : ℂ)) * (Complex.I * (y : ℂ) + (a : ℂ))) := by
            field_simp [h1ne, h2ne]; ring
          rw [hsum, hmul]
          field_simp [hden]
        rw [heq, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [h1, Finset.sum_congr rfl h2, Finset.sum_neg_distrib, sub_neg_eq_add]
    have hres_im : (2 * Complex.I * (y : ℂ) * ((resZero : ℂ) / (R : ℂ) ^ 2)).im =
        2 * y * resZero / R ^ 2 := by
      have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have : 2 * Complex.I * (y : ℂ) * ((resZero : ℂ) / (R : ℂ) ^ 2) =
          Complex.I * ((2 * y * resZero / R ^ 2 : ℝ) : ℂ) := by
        push_cast; field_simp [hRne]
      rw [this, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hsum_im : (∑ j ∈ Finset.range M,
          4 * Complex.I * (y : ℂ) * (resSeq hRH j : ℂ) * (R : ℂ) ^ 2 /
            ((R : ℂ) ^ 4 + (y : ℂ) ^ 2 * (poleSeq hRH j : ℂ) ^ 2)).im =
        ∑ j ∈ Finset.range M, 4 * y * resSeq hRH j * R ^ 2 /
          (R ^ 4 + y ^ 2 * (poleSeq hRH j) ^ 2) := by
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hden : (R : ℂ) ^ 4 + (y : ℂ) ^ 2 * (poleSeq hRH j : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (show R ^ 4 + y ^ 2 * (poleSeq hRH j) ^ 2 ≠ 0 by positivity)
      have : 4 * Complex.I * (y : ℂ) * (resSeq hRH j : ℂ) * (R : ℂ) ^ 2 /
          ((R : ℂ) ^ 4 + (y : ℂ) ^ 2 * (poleSeq hRH j : ℂ) ^ 2) =
          Complex.I * ((4 * y * resSeq hRH j * R ^ 2 /
            (R ^ 4 + y ^ 2 * (poleSeq hRH j) ^ 2) : ℝ) : ℂ) := by
        push_cast; field_simp [hden]
      rw [this, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hJ_val, Complex.add_im, Complex.add_im, hres_im, hsum_im]
    have h2_im :
        (2 * (xiRatio (Complex.I * (y : ℂ)) - partialFrac hRH M (Complex.I * (y : ℂ)))).im =
        2 * ((xiRatio (Complex.I * (y : ℂ))).im -
          (partialFrac hRH M (Complex.I * (y : ℂ))).im) := by
      simp [Complex.sub_im]
    rw [h2_im, hP_Iy_im]
    have h2sum : 2 * ∑ j ∈ Finset.range M, 2 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2) =
        ∑ j ∈ Finset.range M, 4 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    linarith [show 2 * (resZero / y) = 2 * resZero / y by ring]
  -- Part 3: Take limit as `M → ∞` on the residue side and equate with `2 * y * cLin hRH`!
  have hsumm_y : Summable (fun j : ℕ => 2 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun j => div_nonneg (by have := resSeq_pos hRH j; positivity)
      (by positivity))
      (fun j => ?_) ((summable_resSeq_div_sq hRH).mul_left (2 * y))
    have : 2 * y * (resSeq hRH j / (poleSeq hRH j) ^ 2) =
        2 * y * resSeq hRH j / (poleSeq hRH j) ^ 2 := by ring
    rw [this]
    exact div_le_div_of_nonneg_left (by have := resSeq_pos hRH j; positivity)
      (sq_pos_of_pos (poleSeq_pos hRH j)) (by linarith [sq_nonneg y])
  have hsumm_4y : Summable (fun j : ℕ => 4 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2)) := by
    have : (fun j : ℕ => 4 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2)) =
        fun j => 2 * (2 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2)) := by ext j; ring
    rw [this]; exact hsumm_y.mul_left 2
  have hlim_sum1 : Tendsto (fun M => ∑ j ∈ Finset.range M,
      4 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2)) atTop
      (𝓝 (∑' j : ℕ, 4 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2))) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun j =>
      div_nonneg (by have := resSeq_pos hRH j; positivity) (by positivity)) _).mp hsumm_4y.hasSum
  have hlim_r0 : Tendsto (fun M => 2 * y * resZero / (posZeroSeq hRH M) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun M => (posZeroSeq hRH M) ^ 2) atTop atTop :=
      ((posZeroSeq_tendsto_atTop hRH).atTop_mul_atTop₀ (posZeroSeq_tendsto_atTop hRH)).congr
        fun M => (sq _).symm
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul (2 * y * resZero)
  have hlim_r2 : Tendsto (fun M => ∑ j ∈ Finset.range M,
      4 * y * resSeq hRH j * (posZeroSeq hRH M) ^ 2 /
        ((posZeroSeq hRH M) ^ 4 + y ^ 2 * (poleSeq hRH j) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero (fun M => Finset.sum_nonneg fun j _ =>
      div_nonneg (by have := resSeq_pos hRH j; positivity) (by positivity)) (fun M => ?_)
      (by simpa using (tendsto_sum_resSeq_div_posZero_sq hRH).const_mul (2 * y))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hR : 0 < posZeroSeq hRH M := posZeroSeq_pos hRH M
    have h1 : 4 * y * resSeq hRH j * (posZeroSeq hRH M) ^ 2 /
        ((posZeroSeq hRH M) ^ 4 + y ^ 2 * (poleSeq hRH j) ^ 2) ≤
        4 * y * resSeq hRH j * (posZeroSeq hRH M) ^ 2 / (posZeroSeq hRH M) ^ 4 :=
      div_le_div_of_nonneg_left (by have := resSeq_pos hRH j; positivity)
        (pow_pos hR 4) (by linarith [mul_nonneg (sq_nonneg y) (sq_nonneg (poleSeq hRH j))])
    refine h1.trans (le_of_eq ?_)
    field_simp [hR.ne']; ring
  have hJ_lim2 : Tendsto (fun M => (J M).im) atTop
      (𝓝 (2 * (xiRatio (Complex.I * (y : ℂ))).im - 2 * resZero / y -
        (∑' j : ℕ, 4 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2)) + 0 + 0)) := by
    refine (((tendsto_const_nhds.sub hlim_sum1).add hlim_r0).add hlim_r2).congr' ?_
    exact hJ_res.mono fun M h => h.symm
  have heq := tendsto_nhds_unique hJ_lim1 hJ_lim2
  have hts2 : (∑' j : ℕ, 4 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2)) =
      2 * ∑' j : ℕ, 2 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2) := by
    rw [← tsum_mul_left]
    congr 1; ext j; ring
  linarith [show 2 * (resZero / y) = 2 * resZero / y by ring]

lemma cLin_eq_zero (hRH : RiemannHypothesis) : cLin hRH = 0 := by
  by_contra hne
  have hpos : 0 < cLin hRH := lt_of_le_of_ne (cLin_nonneg hRH) (Ne.symm hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / cLin hRH)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [one_div_pos.mpr hpos]
  let y : ℝ := posZeroSeq hRH N
  have hy : 0 < y := posZeroSeq_pos hRH N
  -- Lower bound: `cLin * y ≤ (xiRatio (I * y)).im`
  have hlo : cLin hRH * y ≤ (xiRatio (Complex.I * (y : ℂ))).im := by
    rw [xiRatio_imag_im_eq hRH hy]
    have h1 : 0 ≤ resZero / y := div_nonneg (resZero_pos hRH).le hy.le
    have h2 : 0 ≤ ∑' j : ℕ, 2 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2) :=
      tsum_nonneg fun j => div_nonneg (by have := resSeq_pos hRH j; positivity) (by positivity)
    linarith
  -- Upper bound: `-(xiLogDeriv (I * y)).im ≥ N / y`, hence `(xiRatio (I * y)).im ≤ y / N`
  have hXi_ne : Xi (Complex.I * (y : ℂ)) ≠ 0 := fun h0 => by
    have := Xi_zero_im_eq_zero hRH h0; simp at this; linarith
  have hsum_im := (Complex.imCLM.hasSum (Xi_logDeriv_hasSum hRH hXi_ne)).neg
  simp only [Complex.imCLM_apply] at hsum_im
  have hterm_eq : ∀ u : PosZeros,
      -((xiMult u.1 : ℂ) * (2 * (Complex.I * (y : ℂ)) /
          ((Complex.I * (y : ℂ)) ^ 2 - (u.1 : ℂ) ^ 2))).im =
        (xiMult u.1 : ℝ) * (2 * y / (y ^ 2 + u.1 ^ 2)) := by
    intro u
    have hden : (y : ℂ) ^ 2 + (u.1 : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (show y ^ 2 + u.1 ^ 2 ≠ 0 by positivity)
    have hsq : (Complex.I * (y : ℂ)) ^ 2 - (u.1 : ℂ) ^ 2 = -((y : ℂ) ^ 2 + (u.1 : ℂ) ^ 2) := by
      ring_nf; simp
    rw [hsq]
    have heq : (xiMult u.1 : ℂ) * (2 * (Complex.I * (y : ℂ)) / -((y : ℂ) ^ 2 + (u.1 : ℂ) ^ 2)) =
        Complex.I * ((-((xiMult u.1 : ℝ) * (2 * y / (y ^ 2 + u.1 ^ 2))) : ℝ) : ℂ) := by
      push_cast; field_simp [hden]
    rw [heq, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  let S : Finset PosZeros := (Finset.range N).image fun k =>
    ⟨posZeroSeq hRH k, posZeroSeq_mem hRH k⟩
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective _ (fun a b h =>
      (posZeroSeq_strictMono hRH).injective (congrArg Subtype.val h)), Finset.card_range]
  have hG_lb : (N : ℝ) / y ≤ -(xiLogDeriv (Complex.I * (y : ℂ))).im := by
    have h1 : ∑ u ∈ S,
        -((xiMult u.1 : ℂ) * (2 * (Complex.I * (y : ℂ)) /
          ((Complex.I * (y : ℂ)) ^ 2 - (u.1 : ℂ) ^ 2))).im ≤
        -(xiLogDeriv (Complex.I * (y : ℂ))).im :=
      sum_le_hasSum S (fun u _ => by rw [hterm_eq u]; positivity) hsum_im
    have h2 : (N : ℝ) / y ≤ ∑ u ∈ S,
        -((xiMult u.1 : ℂ) * (2 * (Complex.I * (y : ℂ)) /
          ((Complex.I * (y : ℂ)) ^ 2 - (u.1 : ℂ) ^ 2))).im := by
      have hterm_lb : ∀ u ∈ S, 1 / y ≤
          -((xiMult u.1 : ℂ) * (2 * (Complex.I * (y : ℂ)) /
            ((Complex.I * (y : ℂ)) ^ 2 - (u.1 : ℂ) ^ 2))).im := by
        intro u hu
        rw [hterm_eq u]
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
        have hkN : k < N := Finset.mem_range.mp hk
        have huk : posZeroSeq hRH k < y := posZeroSeq_strictMono hRH hkN
        have hm1 : (1 : ℝ) ≤ (xiMult (posZeroSeq hRH k) : ℝ) :=
          Nat.one_le_cast.mpr ((xiMult_pos_iff _).mpr (posZeroSeq_Xi_zero hRH k))
        have hfrac : 1 / y ≤ 2 * y / (y ^ 2 + (posZeroSeq hRH k) ^ 2) := by
          rw [div_le_div_iff₀ hy (by positivity)]
          have hsq : (posZeroSeq hRH k) ^ 2 ≤ y ^ 2 :=
            pow_le_pow_left₀ (posZeroSeq_pos hRH k).le huk.le 2
          nlinarith
        calc 1 / y ≤ 1 * (2 * y / (y ^ 2 + (posZeroSeq hRH k) ^ 2)) := by linarith
          _ ≤ (xiMult (posZeroSeq hRH k) : ℝ) * (2 * y / (y ^ 2 + (posZeroSeq hRH k) ^ 2)) :=
            mul_le_mul_of_nonneg_right hm1 (by positivity)
      calc (N : ℝ) / y = ∑ _u ∈ S, (1 / y) := by
            rw [Finset.sum_const, hS_card, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum hterm_lb
    exact h2.trans h1
  have hG_re0 : (xiLogDeriv (Complex.I * (y : ℂ))).re = 0 := by
    have h1 : (Xi (Complex.I * (y : ℂ))).im = 0 := Xi_imag_im y
    have h2 : (deriv Xi (Complex.I * (y : ℂ))).re = 0 := deriv_Xi_imag_re y
    unfold xiLogDeriv
    rw [Complex.div_re, h1, h2]
    ring
  have hF_ub : (xiRatio (Complex.I * (y : ℂ))).im ≤ y / (N : ℝ) := by
    have hinv : xiRatio (Complex.I * (y : ℂ)) = (xiLogDeriv (Complex.I * (y : ℂ)))⁻¹ := by
      unfold xiRatio xiLogDeriv; rw [inv_div]
    rw [hinv, Complex.inv_im, Complex.normSq_apply, hG_re0]
    have hGim_pos : 0 < -(xiLogDeriv (Complex.I * (y : ℂ))).im :=
      lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hN_pos) hy) hG_lb
    have hGim_ne : (xiLogDeriv (Complex.I * (y : ℂ))).im ≠ 0 := by linarith
    have hsimp : -(xiLogDeriv (Complex.I * (y : ℂ))).im /
        (0 * 0 + (xiLogDeriv (Complex.I * (y : ℂ))).im * (xiLogDeriv (Complex.I * (y : ℂ))).im) =
        (-(xiLogDeriv (Complex.I * (y : ℂ))).im)⁻¹ := by
      field_simp [hGim_ne]
      ring
    rw [hsimp]
    calc (-(xiLogDeriv (Complex.I * (y : ℂ))).im)⁻¹
        ≤ ((N : ℝ) / y)⁻¹ := inv_anti₀ (div_pos (Nat.cast_pos.mpr hN_pos) hy) hG_lb
      _ = y / (N : ℝ) := inv_div _ _
  have hcomb : cLin hRH * y ≤ y / (N : ℝ) := hlo.trans hF_ub
  have hle_c : cLin hRH ≤ 1 / (N : ℝ) := by
    have h1 : cLin hRH * y ≤ (1 / (N : ℝ)) * y := by
      linarith [show (1 / (N : ℝ)) * y = y / (N : ℝ) by ring]
    exact le_of_mul_le_mul_right h1 hy
  have hlt_c : 1 / (N : ℝ) < cLin hRH := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have := (div_lt_iff₀ hpos).mp hN
    linarith
  linarith

/-! #### Normal Summability, Uniform Convergence on Compacts, and Identity Theorem -/

lemma exists_bound_pairedTerm_on_compact (hRH : RiemannHypothesis) {K : Set ℂ} (hK : IsCompact K) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ j ≥ N, ∀ z ∈ K,
        ‖pairedTerm (poleSeq hRH j) (resSeq hRH j) z‖ ≤
          C * (resSeq hRH j / (poleSeq hRH j) ^ 2) := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (poleSeq_tendsto_atTop hRH)) (2 * R)
  refine ⟨N, (8 / 3 : ℝ) * R, by positivity, fun j hj z hz => ?_⟩
  have hzn : ‖z‖ ≤ R := (mem_closedBall_zero_iff.mp (hR₀ hz)).trans (le_max_left _ _)
  have ha_ge : 2 * R ≤ poleSeq hRH j := hN j hj
  have ha_pos := poleSeq_pos hRH j
  have h1 : z - (poleSeq hRH j : ℂ) ≠ 0 := by
    intro h0
    have : ‖z‖ = poleSeq hRH j := by
      rw [sub_eq_zero.mp h0, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    linarith
  have h2 : z + (poleSeq hRH j : ℂ) ≠ 0 := by
    intro h0
    have : ‖z‖ = poleSeq hRH j := by
      rw [show z = -(poleSeq hRH j : ℂ) by linear_combination h0, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    linarith
  have heq : pairedTerm (poleSeq hRH j) (resSeq hRH j) z =
      (resSeq hRH j : ℂ) * (2 * z / (z ^ 2 - (poleSeq hRH j : ℂ) ^ 2)) := by
    unfold pairedTerm
    rw [two_z_div_sq_sub_eq z h1 h2]
    ring
  rw [heq, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (resSeq_pos hRH j).le]
  have hden_lb : (3 / 4 : ℝ) * (poleSeq hRH j) ^ 2 ≤ ‖z ^ 2 - (poleSeq hRH j : ℂ) ^ 2‖ := by
    have hsub := norm_sub_norm_le ((poleSeq hRH j : ℂ) ^ 2) (z ^ 2)
    rw [norm_sub_rev, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ha_pos.le] at hsub
    have hz_half : ‖z‖ ≤ poleSeq hRH j / 2 := by linarith
    have hsq : ‖z‖ ^ 2 ≤ (poleSeq hRH j / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_half 2
    linarith
  have hfrac : 2 * ‖z‖ / ‖z ^ 2 - (poleSeq hRH j : ℂ) ^ 2‖ ≤
      (8 / 3 : ℝ) * R / (poleSeq hRH j) ^ 2 := by
    calc 2 * ‖z‖ / ‖z ^ 2 - (poleSeq hRH j : ℂ) ^ 2‖
        ≤ 2 * R / ((3 / 4 : ℝ) * (poleSeq hRH j) ^ 2) :=
          div_le_div₀ (by positivity) (by linarith)
            (mul_pos (by norm_num) (sq_pos_of_pos ha_pos)) hden_lb
      _ = (8 / 3 : ℝ) * R / (poleSeq hRH j) ^ 2 := by ring
  calc resSeq hRH j * (2 * ‖z‖ / ‖z ^ 2 - (poleSeq hRH j : ℂ) ^ 2‖)
      ≤ resSeq hRH j * ((8 / 3 : ℝ) * R / (poleSeq hRH j) ^ 2) :=
        mul_le_mul_of_nonneg_left hfrac (resSeq_pos hRH j).le
    _ = (8 / 3 : ℝ) * R * (resSeq hRH j / (poleSeq hRH j) ^ 2) := by ring

lemma summable_norm_pairedTerm (hRH : RiemannHypothesis) {z : ℂ} :
    Summable (fun j : ℕ => ‖pairedTerm (poleSeq hRH j) (resSeq hRH j) z‖) := by
  obtain ⟨N, C, _, hC⟩ := exists_bound_pairedTerm_on_compact hRH (isCompact_singleton (x := z))
  have hmaj : Summable (fun j : ℕ => C * (resSeq hRH j / (poleSeq hRH j) ^ 2)) :=
    (summable_resSeq_div_sq hRH).mul_left C
  rw [← summable_nat_add_iff N] at hmaj ⊢
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hmaj
  exact hC (k + N) (Nat.le_add_left N k) z (Set.mem_singleton z)

noncomputable def fullSeries (hRH : RiemannHypothesis) (z : ℂ) : ℂ :=
  -(resZero : ℂ) / z - ∑' j : ℕ, pairedTerm (poleSeq hRH j) (resSeq hRH j) z

lemma tendstoUniformlyOn_partialFrac (hRH : RiemannHypothesis) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (partialFrac hRH) (fullSeries hRH) atTop K := by
  obtain ⟨N, C, hC_nn, hC⟩ := exists_bound_pairedTerm_on_compact hRH hK
  have hmaj : Summable (fun j : ℕ => C * (resSeq hRH j / (poleSeq hRH j) ^ 2)) :=
    (summable_resSeq_div_sq hRH).mul_left C
  have htail_lim : Tendsto (fun n : ℕ =>
      (∑' j : ℕ, C * (resSeq hRH j / (poleSeq hRH j) ^ 2)) -
        ∑ j ∈ Finset.range n, C * (resSeq hRH j / (poleSeq hRH j) ^ 2)) atTop (𝓝 0) := by
    have h1 := (hasSum_iff_tendsto_nat_of_nonneg (fun j =>
      mul_nonneg hC_nn (div_nonneg (resSeq_pos hRH j).le (sq_nonneg _))) _).mp hmaj.hasSum
    have h2 := (tendsto_const_nhds
      (x := ∑' j : ℕ, C * (resSeq hRH j / (poleSeq hRH j) ^ 2))).sub h1
    rwa [sub_self] at h2
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp htail_lim) ε hε
  filter_upwards [Filter.eventually_ge_atTop (max N M₁)] with n hn z hz
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M₁ ≤ n := le_trans (le_max_right _ _) hn
  rw [dist_eq_norm]
  have hdiff : fullSeries hRH z - partialFrac hRH n z =
      -(∑' k : ℕ, pairedTerm (poleSeq hRH (k + n)) (resSeq hRH (k + n)) z) := by
    unfold fullSeries partialFrac
    have hsumm := (summable_norm_pairedTerm hRH (z := z)).of_norm
    have hsplit := hsumm.sum_add_tsum_nat_add n
    linear_combination hsplit
  rw [hdiff, norm_neg]
  have hnorm_le : ‖∑' k : ℕ, pairedTerm (poleSeq hRH (k + n)) (resSeq hRH (k + n)) z‖ ≤
      ∑' k : ℕ, C * (resSeq hRH (k + n) / (poleSeq hRH (k + n)) ^ 2) := by
    have hsumm_n : Summable
        (fun k : ℕ => ‖pairedTerm (poleSeq hRH (k + n)) (resSeq hRH (k + n)) z‖) :=
      (summable_nat_add_iff n).mpr (summable_norm_pairedTerm hRH)
    have hmaj_n : Summable (fun k : ℕ => C * (resSeq hRH (k + n) / (poleSeq hRH (k + n)) ^ 2)) :=
      (summable_nat_add_iff n).mpr hmaj
    exact (norm_tsum_le_tsum_norm hsumm_n).trans (hsumm_n.tsum_le_tsum
      (fun k => hC (k + n) (le_trans hnN (Nat.le_add_left n k)) z hz) hmaj_n)
  have htail_eq : ∑' k : ℕ, C * (resSeq hRH (k + n) / (poleSeq hRH (k + n)) ^ 2) =
      (∑' j : ℕ, C * (resSeq hRH j / (poleSeq hRH j) ^ 2)) -
        ∑ j ∈ Finset.range n, C * (resSeq hRH j / (poleSeq hRH j) ^ 2) := by
    linarith [hmaj.sum_add_tsum_nat_add n]
  have hlt_eps : (∑' j : ℕ, C * (resSeq hRH j / (poleSeq hRH j) ^ 2)) -
      ∑ j ∈ Finset.range n, C * (resSeq hRH j / (poleSeq hRH j) ^ 2) < ε := by
    have h1 := hM₁ n hnM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h1
    · exact h1
    · have := hmaj.sum_le_tsum (Finset.range n) fun j _ =>
        mul_nonneg hC_nn (div_nonneg (resSeq_pos hRH j).le (sq_nonneg _))
      linarith
  linarith

lemma fullSeries_analyticOnNhd (hRH : RiemannHypothesis) :
    AnalyticOnNhd ℂ (fullSeries hRH) {z : ℂ | ¬ IsPole z} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_not_isPole hRH)
  intro z₀ hz₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_not_isPole hRH) z₀ hz₀
  have hcb_sub : closedBall z₀ (r / 2) ⊆ {z : ℂ | ¬ IsPole z} :=
    (closedBall_subset_ball (by linarith)).trans hr_sub
  obtain ⟨N, C, hC_nn, hC⟩ :=
    exists_bound_pairedTerm_on_compact hRH (isCompact_closedBall z₀ (r / 2))
  have hmaj : Summable (fun k : ℕ => C * (resSeq hRH (k + N) / (poleSeq hRH (k + N)) ^ 2)) :=
    (summable_nat_add_iff N).mpr ((summable_resSeq_div_sq hRH).mul_left C)
  have htail_diff : DifferentiableOn ℂ
      (fun w => ∑' k : ℕ, pairedTerm (poleSeq hRH (k + N)) (resSeq hRH (k + N)) w)
      (ball z₀ (r / 2)) := by
    refine differentiableOn_tsum_of_summable_norm hmaj (fun k w hw => ?_) isOpen_ball
      (fun k w hw => hC (k + N) (Nat.le_add_left N k) w (ball_subset_closedBall hw))
    have hnp : ¬ IsPole w := hcb_sub (ball_subset_closedBall hw)
    have h1 : w ≠ (poleSeq hRH (k + N) : ℂ) := fun h =>
      hnp (h ▸ ⟨poleSeq_deriv_zero hRH _, poleSeq_Xi_ne_zero hRH _⟩)
    have h2 : w ≠ -(poleSeq hRH (k + N) : ℂ) := fun h =>
      hnp (h ▸ ⟨by rw [deriv_Xi_odd, poleSeq_deriv_zero hRH _, neg_zero],
        by rw [Xi_even]; exact poleSeq_Xi_ne_zero hRH _⟩)
    exact (pairedTerm_analyticAt h1 h2).differentiableAt.differentiableWithinAt
  have hP_diff : DifferentiableAt ℂ (partialFrac hRH N) z₀ := by
    unfold partialFrac
    have hz0_ne : z₀ ≠ 0 := fun h0 => hz₀ (h0 ▸ ⟨deriv_Xi_zero, Xi_zero_ne_zero⟩)
    refine ((differentiableAt_const _).div differentiableAt_id hz0_ne).sub ?_
    refine DifferentiableAt.fun_sum fun j _ => ?_
    have h1 : z₀ ≠ (poleSeq hRH j : ℂ) := fun h =>
      hz₀ (h ▸ ⟨poleSeq_deriv_zero hRH j, poleSeq_Xi_ne_zero hRH j⟩)
    have h2 : z₀ ≠ -(poleSeq hRH j : ℂ) := fun h =>
      hz₀ (h ▸ ⟨by rw [deriv_Xi_odd, poleSeq_deriv_zero hRH j, neg_zero],
        by rw [Xi_even]; exact poleSeq_Xi_ne_zero hRH j⟩)
    exact (pairedTerm_analyticAt h1 h2).differentiableAt
  have heq : fullSeries hRH =ᶠ[𝓝 z₀] fun w =>
      partialFrac hRH N w - ∑' k : ℕ, pairedTerm (poleSeq hRH (k + N)) (resSeq hRH (k + N)) w := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < r / 2))] with w _
    unfold fullSeries partialFrac
    have hsumm := (summable_norm_pairedTerm hRH (z := w)).of_norm
    linear_combination hsumm.sum_add_tsum_nat_add N
  have hdiff_at : DifferentiableAt ℂ (fullSeries hRH) z₀ :=
    (hP_diff.sub (htail_diff.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < r / 2))))).congr_of_eventuallyEq heq
  exact hdiff_at.differentiableWithinAt

lemma isPreconnected_not_isPole (hRH : RiemannHypothesis) :
    IsPreconnected {z : ℂ | ¬ IsPole z} := by
  let U : Set ℂ := {z : ℂ | ¬ IsPole z}
  let Hp : Set ℂ := {z : ℂ | 0 < z.im}
  let Hm : Set ℂ := {z : ℂ | z.im < 0}
  have hHp_sub : Hp ⊆ U := fun z hz hp => deriv_Xi_ne_zero_of_im_ne_zero hRH hz.ne' hp.1
  have hHm_sub : Hm ⊆ U := fun z hz hp => deriv_Xi_ne_zero_of_im_ne_zero hRH hz.ne hp.1
  have hHp_pre : IsPreconnected Hp := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    change 0 < x.im at hx
    change 0 < y.im at hy
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith [mul_nonneg hb hy.le]
  have hHm_pre : IsPreconnected Hm := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    change x.im < 0 at hx
    change y.im < 0 at hy
    change (a • x + b • y).im < 0
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hb hy.le]
  -- Connect `Hp` and `Hm` via a small ball around `posZeroSeq hRH 0 ∈ U`
  have hg0_mem : (posZeroSeq hRH 0 : ℂ) ∈ U := fun hp => hp.2 (posZeroSeq_Xi_zero hRH 0)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (isOpen_not_isPole hRH) _ hg0_mem
  let B := ball (posZeroSeq hRH 0 : ℂ) δ
  have hB_pre : IsPreconnected B := (convex_ball _ _).isPreconnected
  have hHpB_pre : IsPreconnected (Hp ∪ B) := by
    refine hHp_pre.union ((posZeroSeq hRH 0 : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ)) ?_ ?_ hB_pre
    · change 0 < ((posZeroSeq hRH 0 : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ)).im
      simp [hδ_pos]
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have hHpBHm_pre : IsPreconnected ((Hp ∪ B) ∪ Hm) := by
    refine hHpB_pre.union ((posZeroSeq hRH 0 : ℂ) - Complex.I * ((δ / 2 : ℝ) : ℂ)) ?_ ?_ hHm_pre
    · right
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · change ((posZeroSeq hRH 0 : ℂ) - Complex.I * ((δ / 2 : ℝ) : ℂ)).im < 0
      simp [hδ_pos]
  refine isPreconnected_of_forall Complex.I fun z hz => ?_
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · refine ⟨(Hp ∪ B) ∪ Hm, ?_, Or.inl (Or.inl (by simp [Hp])), Or.inr hneg, hHpBHm_pre⟩
    exact Set.union_subset (Set.union_subset hHp_sub hδ_sub) hHm_sub
  · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_not_isPole hRH) z hz
    have hpre : IsPreconnected (Hp ∪ ball z r) := by
      refine hHp_pre.union (z + Complex.I * ((r / 2 : ℝ) : ℂ)) ?_ ?_
        (convex_ball z r).isPreconnected
      · change 0 < (z + Complex.I * ((r / 2 : ℝ) : ℂ)).im
        simp [hzero, hr_pos]
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
    exact ⟨Hp ∪ ball z r, Set.union_subset hHp_sub hr_sub, Or.inl (by simp [Hp]),
      Or.inr (mem_ball_self hr_pos), hpre⟩
  · exact ⟨Hp, hHp_sub, by simp [Hp], hpos, hHp_pre⟩

lemma fullSeries_eq_xiRatio (hRH : RiemannHypothesis) {z : ℂ} (hz : ¬ IsPole z) :
    fullSeries hRH z = xiRatio z := by
  have hIy_eq : ∀ y : ℝ, 0 < y →
      fullSeries hRH (Complex.I * (y : ℂ)) = xiRatio (Complex.I * (y : ℂ)) := by
    intro y hy
    have hsumm := (summable_norm_pairedTerm hRH (z := Complex.I * (y : ℂ))).of_norm
    have hre_sum := Complex.reCLM.hasSum hsumm.hasSum
    have him_sum := Complex.imCLM.hasSum hsumm.hasSum
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre_sum him_sum
    have hterm_eq : ∀ j : ℕ,
        pairedTerm (poleSeq hRH j) (resSeq hRH j) (Complex.I * (y : ℂ)) =
          Complex.I * ((-(2 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2)) : ℝ) : ℂ) := by
      intro j
      unfold pairedTerm
      set a := poleSeq hRH j
      set b := resSeq hRH j
      have ha_pos := poleSeq_pos hRH j
      have h1ne : Complex.I * (y : ℂ) - (a : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
      have h2ne : Complex.I * (y : ℂ) + (a : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
      have hden : (a : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (show a ^ 2 + y ^ 2 ≠ 0 by positivity)
      have hmul : (Complex.I * (y : ℂ) - (a : ℂ)) * (Complex.I * (y : ℂ) + (a : ℂ)) =
          -((a : ℂ) ^ 2 + (y : ℂ) ^ 2) := by ring_nf; simp
      have hsum : (b : ℂ) / (Complex.I * (y : ℂ) - (a : ℂ)) +
          (b : ℂ) / (Complex.I * (y : ℂ) + (a : ℂ)) =
          (b : ℂ) * (2 * Complex.I * (y : ℂ)) /
            ((Complex.I * (y : ℂ) - (a : ℂ)) * (Complex.I * (y : ℂ) + (a : ℂ))) := by
        field_simp [h1ne, h2ne]; ring
      push_cast
      rw [hsum, hmul]
      field_simp [hden]
    have h0_eq : -(resZero : ℂ) / (Complex.I * (y : ℂ)) =
        Complex.I * ((resZero / y : ℝ) : ℂ) := by
      have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      push_cast; field_simp [Complex.I_ne_zero, hy_ne]; ring_nf; simp
    apply Complex.ext
    · rw [xiRatio_imag_re y]
      unfold fullSeries
      rw [Complex.sub_re, h0_eq]
      have hts_re :
          (∑' j : ℕ, pairedTerm (poleSeq hRH j) (resSeq hRH j) (Complex.I * (y : ℂ))).re = 0 := by
        have hzero : (fun j : ℕ =>
            (pairedTerm (poleSeq hRH j) (resSeq hRH j) (Complex.I * (y : ℂ))).re) = fun _ => 0 := by
          ext j
          rw [hterm_eq j, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im]
          ring
        rw [hzero] at hre_sum
        exact hre_sum.unique hasSum_zero
      rw [hts_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · rw [xiRatio_imag_im_eq hRH hy, cLin_eq_zero hRH, zero_mul, zero_add]
      unfold fullSeries
      rw [Complex.sub_im, h0_eq]
      have hts_im : (∑' j : ℕ, pairedTerm (poleSeq hRH j) (resSeq hRH j) (Complex.I * (y : ℂ))).im =
          -(∑' j : ℕ, 2 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2)) := by
        have heq_f : (fun j : ℕ =>
            (pairedTerm (poleSeq hRH j) (resSeq hRH j) (Complex.I * (y : ℂ))).im) =
            fun j => -(2 * y * resSeq hRH j / ((poleSeq hRH j) ^ 2 + y ^ 2)) := by
          ext j
          rw [hterm_eq j, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im]
          ring
        rw [heq_f] at him_sum
        rw [← him_sum.tsum_eq, tsum_neg]
      rw [hts_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  have hF_an : AnalyticOnNhd ℂ xiRatio {w : ℂ | ¬ IsPole w} :=
    fun w hw => xiRatio_analyticAt_of_not_isPole hw
  have hI_mem : Complex.I ∈ {w : ℂ | ¬ IsPole w} := fun hp =>
    deriv_Xi_ne_zero_of_im_ne_zero hRH (by simp) hp.1
  have hfreq : ∃ᶠ w in 𝓝[≠] Complex.I, fullSeries hRH w = xiRatio w := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    refine ⟨Complex.I * ((1 + r / 2 : ℝ) : ℂ), hsub ⟨?_, ?_⟩, hIy_eq (1 + r / 2) (by linarith)⟩
    · rw [mem_ball, dist_eq_norm]
      have hsub' : Complex.I * ((1 + r / 2 : ℝ) : ℂ) - Complex.I =
          Complex.I * ((r / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub', norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    · intro h0
      have := congrArg Complex.im h0; simp at this; linarith
  exact (fullSeries_analyticOnNhd hRH).eqOn_of_preconnected_of_frequently_eq hF_an
    (isPreconnected_not_isPole hRH) hI_mem hfreq hz

end OMA.Proof498201

open Filter OMA.S_mo_498201 OMA.Proof498201
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_498201.main := by
  intro hRH
  refine ⟨poleSeq hRH, resSeq hRH, resZero,
    poleSeq_strictMono hRH, poleSeq_pos hRH, poleSeq_tendsto_atTop hRH,
    resZero_pos hRH, Xi_div_deriv2_zero hRH,
    fun j => ⟨resSeq_pos hRH j, Xi_div_deriv2_poleSeq hRH j⟩,
    isPole_iff_poleSeq hRH,
    fun z _ => summable_norm_pairedTerm hRH,
    fun K hK hK_np => ?_⟩
  have h1 := tendstoUniformlyOn_partialFrac hRH hK
  refine h1.congr_right fun z hz => ?_
  exact fullSeries_eq_xiRatio hRH (hK_np z hz)

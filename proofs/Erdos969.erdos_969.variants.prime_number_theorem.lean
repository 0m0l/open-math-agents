import FormalConjectures.ErdosProblems.«969»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/207e1eb6174a4c7633d7edc0d12cc6368f8322f0/proofs/Erdos969.erdos_969.variants.prime_number_theorem.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/70459e3ad481f061590ff338c1d2e8a40ebc2066/proofs/Erdos200.erdos_200.variants.upper.lean

/-!
Erdős 969, the prime number theorem bound for the squarefree counting error.

The incumbent proof applied Wiener–Ikehara from PrimeNumberTheoremAnd
(Alex Kontorovich, Terence Tao and contributors) to 1 + μ. Here we remove
that port and work directly with μ. Its normalized summatory function has
continuous Laplace boundary because the reciprocal zeta function does.
We adapt the compact-frequency Fourier smoothing in Erdős 200 (whose
progression argument is credited to @marcusbuffett) and pass to the
unsmoothed sum using the bound |μ| ≤ 1. The regularization of ζ at 1
and the elementary squarefree estimates follow the incumbent proof.
-/
open Filter Finset Asymptotics ArithmeticFunction
open scoped Moebius Topology
namespace SquarefreeError
noncomputable def mu (n : ℕ) : ℝ := μ n
lemma abs_mu (n : ℕ) : |mu n| ≤ 1 := by
  change |(μ n : ℝ)| ≤ 1
  exact_mod_cast (abs_moebius_le_one (n := n))

noncomputable def Z := Function.update (fun s : ℂ => (s-1)*riemannZeta s) 1 1
lemma Zdiff : Differentiable ℂ Z := by
  have away {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ Z s := by
    apply ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hs] with t ht using Function.update_of_ne ht ..
  intro s
  rcases eq_or_ne s 1 with rfl | hs
  · apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ _).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht using away ht
    · exact continuousAt_update_same.mpr riemannZeta_residue_one
  · exact away hs
lemma Znonzero {s : ℂ} (hs : 1 ≤ s.re) : Z s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hn
  · simp [Z]
  · rw [Z,Function.update_of_ne hn]; exact mul_ne_zero (sub_ne_zero.mpr hn) (riemannZeta_ne_zero_of_one_le_re hs)
lemma Lmu {s : ℂ} (hs : 1 < s.re) : LSeries (fun n => (mu n : ℂ)) s = (riemannZeta s)⁻¹ := by
  have hh := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hh
  rw [mul_comm] at hh
  simpa [mu] using (eq_inv_of_mul_eq_one_left hh)

section Fourier
open MeasureTheory Set
open Complex hiding exp log
open scoped BigOperators FourierTransform Convolution ComplexConjugate SchwartzMap ContDiff

private noncomputable def decay (s : ℂ) (x : ℝ) := Complex.exp (-s * x)

private theorem decay_cont (s : ℂ) : Continuous (decay s) := by
  unfold decay
  fun_prop

private theorem norm_decay (s : ℂ) (x : ℝ) : ‖decay s x‖ = Real.exp (-s.re * x) := by
  simp [decay, Complex.norm_exp, Complex.mul_re]

private theorem decay_add (s t : ℂ) (x : ℝ) :
    decay (s + t) x = decay s x * decay t x := by
  rw [decay, neg_add, add_mul, Complex.exp_add]
  rfl

private noncomputable def partialMu (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 n, mu i

private lemma partial_bound (n : ℕ) : |partialMu n| ≤ n := by
  apply (abs_sum_le_sum_abs ..).trans
  simpa using sum_le_sum (s := Finset.Icc 1 n) (fun i _ => abs_mu i)

private noncomputable def normalized (x : ℝ) : ℝ :=
  (Ioi (0:ℝ)).indicator (fun t => partialMu ⌊Real.exp t⌋₊ / Real.exp t) x

private lemma normalized_of_nonpos {x : ℝ} (hx : x ≤ 0) : normalized x = 0 :=
  indicator_of_notMem (show x ∉ Ioi (0:ℝ) from not_lt.mpr hx) _

private lemma normalized_measurable : Measurable normalized := by
  have hm : Measurable partialMu := measurable_of_countable _
  unfold normalized
  exact Measurable.indicator (by fun_prop) measurableSet_Ioi

private lemma normalized_bound (x : ℝ) : ‖normalized x‖ ≤ 1 := by
  by_cases hx : x ∈ Ioi (0:ℝ)
  · rw [normalized,indicator_of_mem hx,Real.norm_eq_abs,abs_div,abs_of_pos (Real.exp_pos x),
      div_le_one (Real.exp_pos x)]
    exact (partial_bound _).trans (Nat.floor_le (Real.exp_pos x).le)
  · rw [normalized,indicator_of_notMem hx,norm_zero]
    exact zero_le_one

private theorem mul_decay_integrable {f : ℝ → ℂ} {C : ℝ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ C) (hz : ∀ x ≤ 0, f x = 0) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x ↦ f x * decay s x) := by
  have hbInt : Integrable ((Set.Ioi 0).indicator (fun x ↦ C * Real.exp (-s.re * x))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul C)
  refine hbInt.mono' (hf.mul (decay_cont s).measurable).aestronglyMeasurable ?_
  filter_upwards [] with x
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hx, norm_mul, norm_decay]
    gcongr
    exact hb x
  · rw [indicator_of_notMem hx, hz x (le_of_not_gt fun h => hx h), zero_mul, norm_zero]

private noncomputable def laplaceBoundary (s : ℂ) := s / Z (1+s) / (1+s)

private theorem laplaceBoundary_cont : ContinuousOn laplaceBoundary {s | 0 ≤ s.re} := by
  intro s hs
  have hr : 1 ≤ (1+s).re := by simp [add_re,show 0 ≤ s.re from hs]
  have h : ContinuousAt (fun z : ℂ => 1+z) s := continuousAt_const.add continuousAt_id
  exact ((continuousAt_id.div ((Zdiff _).continuousAt.comp h) (Znonzero hr)).div
    h (Complex.ne_zero_of_re_pos (zero_lt_one.trans_le hr))).continuousWithinAt

private theorem mu_bigO :
    (fun n : ℕ => ∑ i ∈ Finset.Icc 1 n, ‖(mu i:ℂ)‖) =O[atTop]
      fun n : ℕ => (n:ℝ)^(1:ℝ) := by
  apply IsBigO.of_bound 1
  filter_upwards [] with n
  rw [Real.rpow_one,one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  simpa using sum_le_sum (s := Finset.Icc 1 n) (fun i _ => abs_mu i)

private theorem mu_laplace {s : ℂ} (hs : 0 < s.re) :
    (∫ x, (normalized x : ℂ) * decay s x) = laplaceBoundary s := by
  have hσ : 1 < (1+s).re := by simpa [add_re] using hs
  have hne := Complex.ne_zero_of_re_pos (zero_lt_one.trans hσ)
  have hsne := Complex.ne_zero_of_re_pos hs
  have h1 : 1+s ≠ 1 := by simpa
  have hL : LSeries (fun n => (mu n : ℂ)) (1+s) =
      (1+s) * ∫ y in Ioi (1:ℝ), (partialMu ⌊y⌋₊ : ℂ) * (y:ℂ)^(-(1+s+1)) := by
    simpa only [partialMu,Complex.ofReal_sum] using
      LSeries_eq_mul_integral' _ (r := 1) zero_le_one hσ mu_bigO
  have htransform :
      (∫ x in Ioi (0 : ℝ), ((partialMu ⌊Real.exp x⌋₊ / Real.exp x : ℝ) : ℂ) * decay s x) =
        ∫ y in Ioi (1 : ℝ), (partialMu ⌊y⌋₊ : ℂ) * (y : ℂ) ^ (-(1 + s + 1)) := by
    rw [← Real.exp_zero, ← integral_comp_exp_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero x)),
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_exp, decay]
    rw [show (x : ℂ) * -(1 + s + 1) = -s * x + -(x : ℂ) + -(x : ℂ) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]

  calc
    _ = ∫ x in Ioi (0:ℝ), ((partialMu ⌊Real.exp x⌋₊ / Real.exp x:ℝ):ℂ) * decay s x := by
      rw [← integral_indicator measurableSet_Ioi]
      congr with x
      by_cases hx : x ∈ Ioi (0:ℝ) <;> simp [normalized,hx]
    _ = LSeries (fun n => (mu n:ℂ)) (1+s) / (1+s) := by
      rw [htransform,hL,mul_div_cancel_left₀ _ hne]
    _ = _ := by
      rw [laplaceBoundary,Lmu hσ,Z,Function.update_of_ne h1]
      simp only [add_sub_cancel_left]
      field_simp

private noncomputable def freq (r : ℝ) : ℂ := (↑(2 * Real.pi * r) : ℂ) * I

private theorem freq_add (a b : ℝ) : freq (a + b) = freq a + freq b := by
  unfold freq
  push_cast
  ring

private theorem freq_re (r : ℝ) : (freq r).re = 0 := by
  simp [freq, Complex.mul_re]

private theorem fourier_real (f : ℝ → ℂ) (r : ℝ) :
    𝓕 f r = ∫ x, decay (freq r) x * f x := by
  rw [Real.fourier_eq']
  simp only [Real.inner_apply, smul_eq_mul, decay, freq]
  congr with x
  congr 2
  push_cast
  ring

private theorem freq_cont : Continuous freq := by
  unfold freq
  fun_prop

private theorem phase_bound (r x : ℝ) : ‖decay (freq r) x‖ = 1 := by
  simp [norm_decay, freq_re]

private theorem fourier_modulate (g : ℝ → ℂ) (x t : ℝ) :
    𝓕 (fun r ↦ decay (freq (-x)) r * g r) t = 𝓕 g (t - x) := by
  rw [fourier_real, fourier_real]
  congr with r
  rw [sub_eq_add_neg t x, freq_add, decay_add, mul_assoc]

private theorem damp_fourier (σ r : ℝ) (hσ : 0 < σ) :
    𝓕 (fun x ↦ (normalized x : ℂ) * decay σ x) r = laplaceBoundary ((σ : ℂ) + freq r) := by
  rw [fourier_real, ← mu_laplace (s := (σ : ℂ) + freq r) (by simpa [add_re, freq_re] using hσ)]
  simp_rw [decay_add]
  congr with x
  ring

-- On compact frequency bands the Fourier transform of the damped error
-- converges to the boundary value of its Laplace transform.
private theorem smoothed_decay (g : ℝ → ℂ) (hg : Integrable g)
    (hgc : HasCompactSupport g) (hfg : Integrable (𝓕 g)) :
    Tendsto (fun x ↦ ∫ y, (normalized y : ℂ) * 𝓕 g (y - x)) atTop (𝓝 0) := by
  let boundary : ℝ → ℂ := fun r ↦ laplaceBoundary (freq r) * g r
  have eq (x : ℝ) : (∫ y, (normalized y : ℂ) * 𝓕 g (y - x)) = 𝓕 boundary (-x) := by
    let modg : ℝ → ℂ := fun r ↦ decay (freq (-x)) r * g r
    have hmodg : Integrable modg := hg.bdd_mul (by unfold decay; fun_prop)
      (Eventually.of_forall fun r ↦ (phase_bound (-x) r).le)
    have hpos : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
    have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    have hfreq (r : ℝ) (σ : ℝ) : (((σ : ℂ) + freq r)).re = σ := by
      simp [add_re, freq_re]
    have hcont : Continuous (fun p : ℝ × ℝ ↦ ((p.1 : ℝ) : ℂ) + freq p.2) :=
      (Complex.continuous_ofReal.comp continuous_fst).add (freq_cont.comp continuous_snd)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod hgc.isCompact :
        IsCompact (Icc (0 : ℝ) 1 ×ˢ tsupport g)).exists_bound_of_continuousOn
      (laplaceBoundary_cont.comp hcont.continuousOn fun p hp ↦ by simpa [hfreq] using hp.1.1)
    have time :
        Tendsto (fun σ : ℝ ↦ ∫ y, ((normalized y : ℂ) * decay σ y) * 𝓕 g (y - x))
          (𝓝[>] 0) (𝓝 (∫ y, (normalized y : ℂ) * 𝓕 g (y - x))) := by
      have htrans : Integrable (fun y ↦ 𝓕 g (y - x)) := by
        simpa only [sub_eq_add_neg] using hfg.comp_add_right (-x)
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y ↦ (1:ℝ) * ‖𝓕 g (y - x)‖) (Eventually.of_forall fun σ ↦ ?_)
        (hpos.mono fun σ hσ ↦ Eventually.of_forall fun y ↦ ?_)
        (htrans.norm.const_mul (1:ℝ)) (Eventually.of_forall fun y ↦ ?_)
      · exact (normalized_measurable.complex_ofReal.mul (decay_cont σ).measurable
          |>.aestronglyMeasurable).mul htrans.aestronglyMeasurable
      · by_cases hy : 0 < y
        · rw [norm_mul, norm_mul, norm_decay, Complex.norm_real, ofReal_re]
          have hb : Real.exp (-σ * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          gcongr
          exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans (normalized_bound y)
        · rw [normalized_of_nonpos (le_of_not_gt hy), Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
          exact mul_nonneg (zero_le_one : (0:ℝ) ≤ 1) (norm_nonneg _)
      · have hc : Continuous (fun σ : ℝ ↦ ((normalized y : ℂ) * decay σ y) * 𝓕 g (y - x)) := by
          unfold decay
          fun_prop
        simpa [decay] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have spectral :
        Tendsto (fun σ : ℝ ↦ ∫ r, laplaceBoundary ((σ : ℂ) + freq r) * modg r)
          (𝓝[>] 0) (𝓝 (𝓕 boundary (-x))) := by
      rw [fourier_real]
      simp_rw [show ∀ r, decay (freq (-x)) r * boundary r =
        laplaceBoundary (freq r) * modg r by intro r; simp only [boundary, modg]; ring]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun r ↦ C * ‖modg r‖) (hpos.mono fun σ hσ ↦ ?_)
        ((hpos.and hsmall).mono fun σ hσ ↦ Eventually.of_forall fun r ↦ ?_)
        (hmodg.norm.const_mul C) (Eventually.of_forall fun r ↦ ?_)
      · have hc : Continuous (fun r : ℝ ↦ laplaceBoundary ((σ : ℂ) + freq r)) := by
          apply laplaceBoundary_cont.comp_continuous (continuous_const.add freq_cont)
          intro r
          change 0 ≤ ((σ : ℂ) + freq r).re
          rw [hfreq]
          exact hσ.le
        exact hc.aestronglyMeasurable.mul hmodg.aestronglyMeasurable
      · by_cases hr : g r = 0
        · simp [modg, hr]
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (hC (σ, r) ⟨⟨hσ.1.le, hσ.2.le⟩, subset_closure hr⟩) (norm_nonneg _)
      · have hr : Tendsto (fun σ : ℝ ↦ (σ : ℂ) + freq r) (𝓝[>] 0)
            (𝓝[{s : ℂ | 0 ≤ s.re}] (freq r)) := by
          apply tendsto_nhdsWithin_iff.mpr
          refine ⟨?_, hpos.mono (by intro σ hσ; change 0 ≤ ((σ : ℂ) + freq r).re; simpa [hfreq] using hσ.le)⟩
          have hc : Continuous (fun σ : ℝ ↦ (σ : ℂ) + freq r) := Complex.continuous_ofReal.add continuous_const
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have hc := laplaceBoundary_cont (freq r) (by simp [freq_re])
        exact (hc.tendsto.comp hr).mul_const _
    refine tendsto_nhds_unique (time.congr' ?_) spectral
    filter_upwards [hpos] with σ hσ
    have hd : Integrable (fun y ↦ (normalized y : ℂ) * decay σ y) :=
      mul_decay_integrable normalized_measurable.complex_ofReal
        (by simpa using normalized_bound)
        (fun y hy ↦ by simp [normalized_of_nonpos hy]) (by simpa)
    have flip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hd hmodg
    rw [flip_innerₗ] at flip
    change (∫ r, 𝓕 (fun y ↦ (normalized y : ℂ) * decay σ y) r * modg r) =
      ∫ y, ((normalized y : ℂ) * decay σ y) * 𝓕 modg y at flip
    simp_rw [damp_fourier _ _ hσ, show ∀ y, 𝓕 modg y = 𝓕 g (y - x) from fourier_modulate g x] at flip
    exact flip.symm
  simp_rw [eq]
  exact (Real.zero_at_infty_fourier boundary).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

private theorem fourier_reflect_conj (g : ℝ → ℂ) (r : ℝ) :
    𝓕 (fun x ↦ conj (g (-x))) r = conj (𝓕 g r) := by
  rw [fourier_real, fourier_real, ← integral_conj,
    ← integral_neg_eq_self (fun x ↦ decay (freq r) x * conj (g (-x)))]
  congr with x
  rw [neg_neg, map_mul]
  congr 1
  simp [decay, freq, ← Complex.exp_conj, map_ofNat]

-- A compactly supported autocorrelation gives a nonnegative Fourier kernel.
private theorem positive_kernel :
    ∃ (g : ℝ → ℂ) (K : ℝ → ℝ), Integrable g ∧ HasCompactSupport g ∧
      Integrable K ∧ (∀ y, 0 ≤ K y) ∧ 0 < (∫ y, K y) ∧ ∀ y, 𝓕 g y = (K y : ℂ) := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let b : ℝ → ℂ := fun x ↦ (bump x : ℝ)
  let b' : ℝ → ℂ := fun x ↦ conj (b (-x))
  have hbc : HasCompactSupport b := bump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hbc' : HasCompactSupport b' :=
    (hbc.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _)
  have hbd : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp bump.contDiff
  have hb : Integrable b := hbd.continuous.integrable_of_hasCompactSupport hbc
  have hb' : Integrable b' :=
    (Complex.continuous_conj.comp (hbd.continuous.comp continuous_neg)).integrable_of_hasCompactSupport hbc'
  let G : 𝓢(ℝ, ℂ) := 𝓕 (hbc.toSchwartzMap hbd)
  have hG : (G : ℝ → ℂ) = 𝓕 b := SchwartzMap.fourier_coe _
  let K : ℝ → ℝ := fun y ↦ ‖G y‖ ^ 2
  have hKn (y : ℝ) : 0 ≤ K y := sq_nonneg _
  have hKi : Integrable K := by
    refine (G.integrable.norm.const_mul (SchwartzMap.seminorm ℂ 0 0 G)).mono'
      (G.continuous.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hKn y), show K y = ‖G y‖ * ‖G y‖ by simp [K, pow_two]]
    exact mul_le_mul_of_nonneg_right (G.norm_le_seminorm ℂ y) (norm_nonneg _)
  have hK0 : K 0 ≠ 0 := by
    have hb0 : (bump (0 : ℝ) : ℝ) = 1 := bump.one_of_mem_closedBall (by simp [bump])
    have hi : 0 < ∫ y : ℝ, (bump y : ℝ) :=
      bump.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero bump.hasCompactSupport
        (fun _ ↦ bump.nonneg) (by rw [hb0]; norm_num)
    have he : G 0 = Complex.ofReal (∫ y : ℝ, (bump y : ℝ)) := by
      rw [hG, fourier_real]
      simp [freq, decay, b, integral_complex_ofReal]
    change ‖G 0‖ ^ 2 ≠ 0
    rw [he, Complex.norm_real, Real.norm_of_nonneg hi.le]
    exact pow_ne_zero _ hi.ne'
  let g := b ⋆[ContinuousLinearMap.mul ℂ ℂ] b'
  refine ⟨g, K, hb.integrable_convolution _ hb', hbc.convolution _ hbc', hKi, hKn,
    integral_pos_of_integrable_nonneg_nonzero (G.continuous.norm.pow 2) hKi hKn hK0, fun y ↦ ?_⟩
  rw [Real.fourier_mul_convolution_eq hb hb', fourier_reflect_conj, Complex.mul_conj, ← Complex.sq_norm]
  exact congrArg (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) (congrFun hG y).symm

private theorem fourier_scale (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    𝓕 (fun r ↦ g (r / a)) t = (a : ℂ) * 𝓕 g (a * t) := by
  rw [fourier_real, fourier_real]
  calc
    _ = ∫ r, decay (freq (a * t)) (r / a) * g (r / a) := by
      congr with r
      congr 1
      unfold decay freq
      congr 1
      push_cast
      field_simp [ha.ne']
    _ = _ := by
      rw [Measure.integral_comp_div (fun r ↦ decay (freq (a * t)) r * g r),
        abs_of_pos ha, Complex.real_smul]

private theorem scaled_average {g : ℝ → ℂ} {K : ℝ → ℝ}
    (hg : Integrable g) (hgc : HasCompactSupport g) (hKi : Integrable K)
    (hK : ∀ y, 𝓕 g y = (K y : ℂ)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x ↦ ∫ y, normalized (x + y / a) * K y) atTop (𝓝 0) := by
  let g' : ℝ → ℂ := fun r ↦ g (r / a)
  have hg' : Integrable g' := hg.comp_div ha.ne'
  have hgc' : HasCompactSupport g' := by
    let e : ℝ ≃ₜ ℝ := Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')
    rw [show g' = g ∘ e by
      funext r
      change g (r / a) = g (a⁻¹ * r)
      rw [div_eq_inv_mul]]
    exact hgc.comp_homeomorph e
  have he (y : ℝ) : 𝓕 g' y = (a : ℂ) * (K (a * y) : ℂ) := by
    rw [fourier_scale g ha, hK]
  have hfg' : Integrable (𝓕 g') := by
    rw [funext he]
    exact ((hKi.comp_mul_left' ha.ne').ofReal (𝕜 := ℂ)).const_mul _
  have ht := smoothed_decay g' hg' hgc' hfg'
  have heq (x : ℝ) : (∫ y, (normalized y : ℂ) * 𝓕 g' (y - x)) =
      Complex.ofReal (∫ y, normalized (x + y / a) * K y) := by
    simp_rw [he, ← Complex.ofReal_mul, integral_complex_ofReal]
    congr 1
    let F : ℝ → ℝ := fun y ↦ normalized (x + y / a) * K y
    calc
      (∫ y, normalized y * (a * K (a * (y - x)))) =
          ∫ y, a * F (a * (y - x)) := by
        congr with y
        have hh : x + a * (y - x) / a = y := by field_simp; ring
        simp only [F, hh]
        ring
      _ = ∫ y, a * F (a * y) := integral_sub_right_eq_self (fun y ↦ a * F (a * y)) x
      _ = ∫ y, F y := by
        rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
          abs_of_pos (inv_pos.mpr ha), ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  simp_rw [heq] at ht
  exact tendsto_ofReal_iff.mp (by simpa only [Complex.ofReal_zero] using ht)

private theorem kernel_tail {K : ℝ → ℝ} (hK : Integrable K) :
    Tendsto (fun R : ℝ ↦ ∫ y in (Icc (-R) R)ᶜ, K y) atTop (𝓝 0) := by
  have hunion : (⋃ R : ℝ, Icc (-R) R) = univ := by
    ext y
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨|y|, neg_abs_le _, le_abs_self _⟩
  have hm : Monotone (fun R : ℝ ↦ Icc (-R) R) :=
    fun _ _ h ↦ Icc_subset_Icc (neg_le_neg h) h
  have ht := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Icc) hm hK.integrableOn
  rw [hunion, setIntegral_univ] at ht
  have he (R : ℝ) : (∫ y in (Icc (-R) R)ᶜ, K y) = (∫ y, K y) - ∫ y in Icc (-R) R, K y :=
    eq_sub_of_add_eq' (integral_add_compl measurableSet_Icc hK)
  simp_rw [he]
  simpa using ht.const_sub (∫ y, K y)

private lemma weighted_monotone (b : ℝ) (hb : |b| ≤ 1) :
    Monotone (fun n : ℕ => b * partialMu n + n) := by
  have he (n : ℕ) : b * partialMu n + n =
      ∑ i ∈ Finset.Icc 1 n, (b * mu i + 1) := by
    simp [partialMu,sum_add_distrib,← mul_sum]
  intro n m h
  dsimp only
  rw [he,he]
  apply sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
  intro i _ _
  have h := mul_le_mul hb (abs_mu i) (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at h
  linarith [(abs_le.mp h).1]

-- An excursion at log n persists to the right. The same argument works
-- for either sign because both 1 + μ and 1 - μ are nonnegative.
private lemma persists (b : ℝ) (hb : |b| ≤ 1) {n : ℕ} (hn : 1 < n)
    {ε d z : ℝ} (hε : 0 < ε) (hz : Real.log n ≤ z) (hd : z - Real.log n ≤ d)
    (hde : Real.exp d = (1+ε)/(1+ε/2))
    (hbad : ε < b * partialMu n / (n+1)) :
    ε/2 ≤ b * normalized z := by
  have hn' : 1 < (n:ℝ) := Nat.one_lt_cast.mpr hn
  have he : (n:ℝ) ≤ Real.exp z := by
    exact (Real.log_le_iff_le_exp (by linarith)).mp hz
  have hm := weighted_monotone b hb (Nat.le_floor he)
  have hcmp : (1+ε)*n ≤ b * partialMu ⌊Real.exp z⌋₊ + Real.exp z := by
    rw [lt_div_iff₀ (by positivity)] at hbad
    linarith [Nat.floor_le (Real.exp_pos z).le]
  have h := Real.exp_le_exp.mpr hd
  rw [Real.exp_sub,Real.exp_log (by linarith),hde,div_le_div_iff₀
    (by linarith : (0:ℝ) < n) (by positivity)] at h
  have hz' : z ∈ Ioi (0:ℝ) := (Real.log_pos hn').trans_le hz
  rw [normalized,indicator_of_mem hz',← mul_div_assoc,le_div_iff₀ (Real.exp_pos z)]
  linarith

private theorem one_sided (b : ℝ) (hb : |b| ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, b * partialMu n / (n+1) ≤ ε := by
  obtain ⟨g, K, hg, hgc, hKi, hKn, hM, hK⟩ := positive_kernel
  let M := ∫ y, K y
  let τ := (ε * M / 4) / (1 + ε / 2)
  have hτ : 0 < τ := by
    have hM' : 0 < M := hM
    unfold τ
    positivity
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((kernel_tail hKi).eventually_lt_const hτ)
  let R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  have htail := hR R' (le_max_left _ _)
  let d := Real.log ((1+ε)/(1+ε/2))
  have hd : 0 < d := Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
  have hde : Real.exp d = (1+ε)/(1+ε/2) := Real.exp_log (by positivity)
  let a := 2 * (R' + 1) / d
  have ha : 0 < a := by unfold a; positivity
  have had : d / 2 * a = R' + 1 := by unfold a; field_simp [hd.ne']

  have ht := (scaled_average hg hgc hKi hK ha).comp
    (tendsto_atTop_add_const_right atTop (d / 2)
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hav : ∀ᶠ n : ℕ in atTop,
      (∫ y, b * normalized (Real.log n + d / 2 + y / a) * K y) < ε * M / 4 := by
    have hM' : 0 < M := hM
    have hm : b * 0 < ε * M / 4 := by rw [mul_zero]; positivity
    simpa only [Function.comp_apply,← integral_const_mul,mul_assoc]
      using (ht.const_mul b).eventually_lt_const hm
  filter_upwards [eventually_gt_atTop 1,hav] with n hn hmean
  by_contra! hbad
  let t := Real.log n
  have hbound (z : ℝ) : ‖b * normalized z‖ ≤ 1 := by
    rw [norm_mul,Real.norm_eq_abs b]
    exact (mul_le_mul hb (normalized_bound z) (norm_nonneg _) zero_le_one).trans (by simp)
  have hright (y : ℝ) (hy : y ∈ Icc (-R') R') :
      ε / 2 ≤ b * normalized (t + d / 2 + y / a) := by
    have hl : -(d / 2) ≤ y / a := (le_div_iff₀ ha).mpr (by rw [neg_mul, had]; linarith [hy.1])
    have hu : y / a ≤ d / 2 := (div_le_iff₀ ha).mpr (by rw [had]; linarith [hy.2])
    apply persists b hb hn hε _ _ hde hbad <;> unfold t <;> linarith
  let S := Icc (-R') R'
  have htailInt : Integrable (Sᶜ.indicator K) := hKi.indicator measurableSet_Icc.compl
  have hshift : Measurable (fun y ↦ b * normalized (t + d / 2 + y / a)) :=
    measurable_const.mul (normalized_measurable.comp (by fun_prop))
  have hcmp := integral_mono
    ((hKi.const_mul (ε / 2)).sub (htailInt.const_mul (1 + ε / 2)))
    (hKi.bdd_mul hshift.aestronglyMeasurable (Eventually.of_forall fun _ ↦ hbound _))
    (fun y ↦ show ε / 2 * K y - (1 + ε / 2) * (Sᶜ.indicator K) y ≤
      b * normalized (t + d / 2 + y / a) * K y from by
        by_cases hy : y ∈ S
        · rw [indicator_of_notMem (show y ∉ Sᶜ from by simpa using hy), mul_zero, sub_zero]
          exact mul_le_mul_of_nonneg_right (hright y hy) (hKn _)
        · rw [indicator_of_mem (show y ∈ Sᶜ from hy), ← sub_mul,
            show ε / 2 - (1 + ε / 2) = -(1:ℝ) by ring]
          exact mul_le_mul_of_nonneg_right ((neg_le_neg (hbound _)).trans
            (by rw [Real.norm_eq_abs]; exact neg_abs_le _)) (hKn _))
  rw [integral_sub' (hKi.const_mul _) (htailInt.const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator measurableSet_Icc.compl] at hcmp
  have hsmall : (∫ y in Sᶜ, K y) * (1 + ε / 2) < ε * M / 4 :=
    (lt_div_iff₀ (show 0 < 1 + ε / 2 by positivity)).mp htail
  change ε / 2 * M - _ ≤ _ at hcmp
  nlinarith only [hcmp, hmean, hsmall]

end Fourier

lemma mertens : Tendsto (fun n : ℕ => (∑ i ∈ range n,mu i) / n) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1,Metric.tendsto_nhds]
  intro ε he
  have h : 0 < ε/2 := by positivity
  filter_upwards [one_sided 1 (by norm_num) _ h,one_sided (-1) (by norm_num) _ h] with n hp hn
  have heq : ∑ i ∈ range (n+1),mu i = partialMu n := by
    rw [partialMu,← Finset.Ico_add_one_right_eq_Icc,← sum_range_add_sum_Ico mu (by omega : 1 ≤ n+1)]
    simp [mu]
  rw [Real.dist_eq,sub_zero,heq,Nat.cast_add,Nat.cast_one,abs_lt]
  simp only [one_mul,neg_one_mul,neg_div] at hp hn
  constructor <;> linarith

lemma coefficient : HasSum (fun j : ℕ => mu j / (j:ℝ)^2) (6/Real.pi^2) := by
  have hs : (1:ℝ) < (2:ℂ).re := by norm_num
  have h := (LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  change HasSum (LSeries.term (fun j => (μ j:ℂ)) 2) _ at h
  have hx := Lmu hs
  simp only [mu,Complex.ofReal_intCast] at hx
  rw [hx,riemannZeta_two] at h
  have hh := (Complex.hasSum_re h)
  convert hh using 1
  · ext j
    by_cases hj : j=0
    · simp [hj,LSeries.term,mu]
    · simp [LSeries.term,hj,mu,Complex.cpow_ofNat,← Complex.ofReal_natCast,← Complex.ofReal_intCast,
        ← Complex.ofReal_pow,← Complex.ofReal_div]
  · simp [inv_div,← Complex.ofReal_ofNat,← Complex.ofReal_pow,← Complex.ofReal_div]

lemma indicator {n M : ℕ} (hn : 0 < n) (hM : n ≤ M) :
    (if Squarefree n then (1:ℝ) else 0) =
    ∑ j ∈ range (M+1), if j^2 ∣ n then mu j else 0 := by
  obtain ⟨a,b,ha,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hb0 := hb.ne'
  have hab : b ∣ n := he ▸ (dvd_pow_self b (by decide : 2 ≠ 0)).mul_right a
  have diviff (j : ℕ) : j^2 ∣ n ↔ j ∣ b := by
    by_cases hj : j=0
    · simp [hj,hn.ne',hb0]
    rw [← he,← Nat.factorization_le_iff_dvd (pow_ne_zero _ hj) (Nat.mul_ne_zero (pow_ne_zero _ hb0) ha.ne'),
      Nat.factorization_mul (pow_ne_zero _ hb0) ha.ne',Nat.factorization_pow,Nat.factorization_pow,
      ← Nat.factorization_le_iff_dvd hj hb0]
    constructor
    · intro hh p
      have hh' := hh p
      simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hh'
      have h := hs.natFactorization_le_one p
      omega
    · intro hh p
      simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
      have := hh p; omega
  have hdiv : ((range (M+1)).filter (fun j => j^2 ∣ n)) = b.divisors := by
    ext j; simp only [mem_filter,mem_range,Nat.mem_divisors,diviff,and_iff_left hb0]
    exact ⟨And.right,fun hh => ⟨by have := (Nat.le_of_dvd hb hh).trans (Nat.le_of_dvd hn hab); omega,hh⟩⟩
  have his : Squarefree n ↔ b=1 := by
    refine ⟨fun hh => Nat.isUnit_iff.mp (hh b (by simpa [sq] using (diviff b).mpr dvd_rfl)),?_⟩
    rintro rfl; simpa using he ▸ (show Squarefree (1^2*a) by simpa using hs)
  rw [← sum_filter,hdiv]
  simp only [his]
  have h := congrArg (fun F : ArithmeticFunction ℤ => F b) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at h
  simp only [mu,← Int.cast_sum]
  exact_mod_cast h.symm

lemma count_eq (n M : ℕ) (h : n ≤ M) : (Erdos969.squarefreeCounting n : ℝ) =
    ∑ j ∈ range (M+1), mu j*(n / j^2 : ℕ) := by
  classical
  calc
    _ = ∑ m ∈ Icc 1 n, if Squarefree m then (1:ℝ) else 0 := by
      simp [Erdos969.squarefreeCounting]
    _ = ∑ m ∈ range n, if Squarefree (m+1) then (1:ℝ) else 0 := by
      rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range]; simp [Nat.add_comm]
    _ = ∑ m ∈ range n, ∑ j ∈ range (M+1), if j^2 ∣ m+1 then mu j else 0 := by
      apply sum_congr rfl; intro m hm
      exact indicator (by omega) ((mem_range.mp hm).trans_le h)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro j _
      rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul,mul_comm]

lemma weighted_le (a w : ℕ → ℝ) (hw : Antitone w) (hp : ∀ i, 0 ≤ w i)
    (A : ℝ) (hc : ∀ t, ∑ i ∈ range t, a i ≤ A) (t : ℕ) :
    ∑ i ∈ range t, a i*w i ≤ A*w 0 := by
  have aux (k : ℕ) : ∑ i ∈ range k, a i*w i ≤ A*w 0 + ((∑ i ∈ range k,a i)-A)*w (k-1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ,Nat.add_sub_cancel]
      have hh := mul_le_mul_of_nonpos_left (hw (Nat.sub_le k 1)) (sub_nonpos.mpr (hc k))
      linarith
  have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc t)) (hp (t-1))
  linarith [aux t]

lemma weight_sum (n h : ℕ) (hh : 0 < h) (w : ℕ → ℝ)
    (hw : ∀ i : ℕ, w i ≤ n/((h:ℝ)+1+i)^2) (t : ℕ) : ∑ i ∈ range t,w i ≤ n/(h:ℝ) := by
  have aux (t : ℕ) : ∑ i ∈ range t,w i ≤ n/(h:ℝ)-n/((h:ℝ)+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]; push_cast
      have h1 : 0 < (h:ℝ)+t := by positivity
      have h2 : 0 < (h:ℝ)+1+t := by positivity
      have h3 : (n:ℝ)/((h:ℝ)+1+t)^2 ≤ n/((h:ℝ)+t)-n/((h:ℝ)+1+t) := by
        field_simp
        nlinarith only [show (0:ℝ) ≤ n by positivity,show (0:ℝ) ≤ n*((h:ℝ)+1+t) by positivity]
      rw [show (h:ℝ)+((t:ℝ)+1)=(h:ℝ)+1+t by ring]
      linarith [hw t]
  linarith [aux t,show (0:ℝ) ≤ n/((h:ℝ)+t) by positivity]

lemma tail (n h t : ℕ) (hh : 0 < h) (c : ℝ) (hc : 0 ≤ c)
    (small : ∀ k ≥ h, |∑ i ∈ range k,mu i| ≤ c*k)
    (w : ℕ → ℝ) (anti : Antitone w) (pos : ∀ i, 0 ≤ w i)
    (cap : ∀ i : ℕ, w i ≤ n/((h:ℝ)+1+i)^2) :
    |∑ i ∈ range t,mu (h+1+i)*w i| ≤ 3*c*(n/(h:ℝ)) := by
  let H := h+1
  have hH : 0 < (H:ℝ) := by exact_mod_cast Nat.succ_pos _
  have sums (t : ℕ) : |∑ i ∈ range t,mu (H+i)| ≤ c*((t:ℝ)+2*H) := by
    have eq := sum_range_add mu H t
    have h1 := small (H+t) (by dsimp [H]; omega)
    have h2 := small H (by dsimp [H]; omega)
    rw [eq] at h1
    push_cast at h1
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hbase : (H:ℝ)*w 0 ≤ n/(h:ℝ) := by
    have hb := mul_le_mul_of_nonneg_left (cap 0) hH.le
    simp only [Nat.cast_zero,add_zero] at hb
    change (h+1:ℕ) * w 0 ≤ _ at hb
    have he : (H:ℝ)*((n:ℝ)/((h:ℝ)+1)^2) = n/(H:ℝ) := by
      dsimp [H]; push_cast; field_simp
    have hn : n/(H:ℝ) ≤ n/(h:ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast (Nat.le_succ h)
    exact hb.trans (he.le.trans hn)
  have bound (a : ℕ → ℝ) (ha : ∀ t, ∑ i ∈ range t,a i ≤ c*((t:ℝ)+2*H)) :
      ∑ i ∈ range t,a i*w i ≤ 3*c*(n/(h:ℝ)) := by
    have hc' (t : ℕ) : ∑ i ∈ range t,(a i-c) ≤ 2*c*H := by
      simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
      linarith [ha t]
    have hb := weighted_le (fun i => a i-c) w anti pos _ hc' t
    simp_rw [sub_mul] at hb
    rw [sum_sub_distrib,← mul_sum] at hb
    have hsum := mul_le_mul_of_nonneg_left (weight_sum n h hh w cap t) hc
    nlinarith only [hb,hsum,mul_le_mul_of_nonneg_left hbase hc]
  apply abs_le.mpr
  constructor
  · have hb := bound (fun i => -mu (H+i)) (fun t => by
      rw [sum_neg_distrib]; linarith [(abs_le.mp (sums t)).1])
    simpa only [neg_mul,sum_neg_distrib,neg_le] using hb
  · exact bound _ (fun t => (abs_le.mp (sums t)).2)

lemma error_bound (n h : ℕ) (hh : 0 < h) {c : ℝ} (hc : 0 ≤ c)
    (small : ∀ k ≥ h, |∑ i ∈ range k,mu i| ≤ c*k) :
    |Erdos969.squarefreeCountingError n| ≤ ((h:ℝ)+1) + 6*c*((n:ℝ)/h) := by
  let H := h+1
  let f := fun j : ℕ => (n:ℝ)/(j:ℝ)^2
  let g := fun j : ℕ => ((n/j^2:ℕ):ℝ)
  have eqfloor (j) : ⌊f j⌋₊ = n / j^2 := by
    dsimp [f]; rw [← Nat.cast_pow,Nat.floor_div_natCast,Nat.floor_natCast]
  have lefg (j) : g j ≤ f j := by
    dsimp [f,g]; norm_cast
    exact Nat.cast_div_le
  have hnear : |∑ j ∈ range H, (mu j*g j-mu j*f j)| ≤ H := by
    calc
      _ ≤ ∑ j ∈ range H,|mu j*g j-mu j*f j| := abs_sum_le_sum_abs ..
      _ ≤ ∑ j ∈ range H,(1:ℝ) := by
        apply sum_le_sum
        intro j _
        rw [← mul_sub,abs_mul]
        apply mul_le_one₀ (abs_mu j) (abs_nonneg _) _
        rw [abs_of_nonpos (sub_nonpos.mpr (lefg j))]
        have hv := Nat.lt_floor_add_one (f j)
        rw [eqfloor] at hv
        dsimp [g]; linarith
      _ = _ := by simp
  have anti : Antitone (fun i => f (h+1+i)) := by
    intro i j hij
    dsimp [f]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
  have cap (i : ℕ) : f (h+1+i)=n/((h:ℝ)+1+i)^2 := by simp [f]
  have anti' : Antitone (fun i => g (h+1+i)) := by
    intro i j hij
    dsimp [g]; exact_mod_cast (by simpa [eqfloor] using Nat.floor_mono (anti hij) :
      n/(h+1+j)^2 ≤ n/(h+1+i)^2)
  have hf (t : ℕ) := tail n h t hh c hc small _ anti (fun i => by dsimp [f]; positivity) (fun i => (cap i).le)
  have hg (t : ℕ) := tail n h t hh c hc small _ anti' (fun i => by dsimp [g]; positivity)
    (fun i => (lefg _).trans (cap i).le)
  have hs : Tendsto (fun t : ℕ => H+(t+1)) atTop atTop :=
    tendsto_atTop.mpr (fun a => (eventually_ge_atTop a).mono (fun t ht => by omega))
  have ht := coefficient.tendsto_sum_nat.comp hs
  have ht' := (tendsto_const_nhds (x := (Erdos969.squarefreeCounting n:ℝ))).sub (ht.const_mul (n:ℝ))
  unfold Erdos969.squarefreeCountingError
  rw [mul_comm (6/Real.pi^2)]
  apply le_of_tendsto ht'.abs
  filter_upwards [eventually_ge_atTop n] with t ht
  change |(Erdos969.squarefreeCounting n:ℝ) - n*∑ j ∈ range (H+(t+1)), mu j/(j:ℝ)^2| ≤ _
  have hcount := count_eq n (H+t) (by omega)
  rw [Nat.add_assoc] at hcount
  change (Erdos969.squarefreeCounting n:ℝ) = ∑ j ∈ range (H+(t+1)),mu j*g j at hcount
  rw [hcount]
  have hf' : (n:ℝ)*∑ j ∈ range (H+(t+1)), mu j/(j:ℝ)^2 =
      ∑ j ∈ range (H+(t+1)),mu j*f j := by
    rw [mul_sum]; apply sum_congr rfl; intro j _; dsimp [f]; ring
  rw [hf',← sum_sub_distrib,sum_range_add]
  have htail : |∑ i ∈ range (t+1),(mu (H+i)*g (H+i)-mu (H+i)*f (H+i))| ≤ 6*c*((n:ℝ)/h) := by
    rw [sum_sub_distrib]
    exact (abs_sub ..).trans (by linarith only [hg (t+1), hf (t+1)])
  exact (abs_add_le ..).trans (add_le_add (by simpa [H] using hnear) htail)
end SquarefreeError

theorem OMA.solution : type_of% @Erdos969.erdos_969.variants.prime_number_theorem := by
  rw [isLittleO_iff]
  intro ε he
  let d := ε/8
  let c := ε*d/48
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨K,hK⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp SquarefreeError.mertens c hc)
  have hx := (Filter.Tendsto.const_mul_atTop hd
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually_ge_atTop ((K:ℝ)+2)
  filter_upwards [hx] with n hn
  let x := Real.sqrt n
  change (K:ℝ)+2 ≤ d*x at hn
  let h := ⌊d*x⌋₊
  have h1 : (h:ℝ) ≤ d*x := Nat.floor_le (by dsimp [x]; positivity)
  have h2 : d*x < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : K ≤ h := by exact_mod_cast (show (K:ℝ) ≤ h by linarith)
  have hpos : 0 < h := by exact_mod_cast (show (0:ℝ) < h by linarith [Nat.cast_nonneg (α := ℝ) K])
  have hb := SquarefreeError.error_bound n h hpos hc.le (fun k hhk => by
    have hh := hK k (hk.trans hhk)
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at hh
    exact ((div_lt_iff₀ (by exact_mod_cast (hpos.trans_le hhk) : (0:ℝ)<k)).mp hh).le)
  have hxs : x^2=(n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hxp : 0 ≤ x := Real.sqrt_nonneg _
  have hh : (n:ℝ)/h ≤ 2*x/d := by
    apply (div_le_iff₀ (by exact_mod_cast hpos : (0:ℝ)<h)).mpr
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    have hl : d*x ≤ 2*(h:ℝ) := by linarith [show (1:ℝ) ≤ h by exact_mod_cast hpos]
    nlinarith only [mul_le_mul_of_nonneg_right hl hxp,congrArg (fun y => y*d) hxs]
  simp only [Real.norm_eq_abs,abs_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h3 := mul_le_mul_of_nonneg_left hh (show 0 ≤ 6*c by positivity)
  have heq : 6*c*(2*x/d) = ε*x/4 := by dsimp [c]; field_simp; ring
  change |Erdos969.squarefreeCountingError n| ≤ ε*x
  dsimp [d] at h1 hn
  linarith [show (0:ℝ) ≤ K by positivity]

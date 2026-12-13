/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Evan Smith (@evnsnclr), statement commit cfb928392c4f7ca15e326a8eefec70ea0e7f990a, based on the MathOverflow question by Arrow (https://mathoverflow.net/questions/355463).
Proof adapted from Evan Smith (@evnsnclr), lefttosolve2/open-math-agents PR #228977.
Source: https://github.com/evnsnclr/open-math-agents/blob/51f0eace534bac533d9559f75351c52b00156bdd/proofs/mo-355463.lean
Source commit: 51f0eace534bac533d9559f75351c52b00156bdd
Changes: added attribution, normalized line endings, and addressed Lean style warnings.
-/

import OMAStatements.S_mo_355463

/-
Crux. Put u(z) = log ‖z‖, φ(x) = -2 / x, and
S(x) = exp(x) (cos(φ(x)) + i sin(φ(x))). Define R(z) = 0 for ‖z‖ ≤ 1,
and R(z) = exp(-1/u(z) + u(z)^3/12) (1 + sin(arg(z) - φ(u(z)))/2)
for ‖z‖ > 1. Set F(z) = R(z)/(1 + R(z)) and V(z) = -∇(F²)(z)
for the Euclidean inner product on ℂ.

For every γ : ℝ → ℂ, if γ(0) = S(1), γ is continuous at 0 within [0, ∞),
and for every s > 0, γ is differentiable at s with γ′(s) = V(γ(s)),
then for every s ≥ 0, ‖γ(s)‖ > 1 and γ(s) = S(u(γ(s))).
-/

open Filter Set Metric Polynomial Bundle
open scoped Topology ContDiff Manifold

noncomputable section

namespace SpiralExample

-- ODE uniqueness up to and including the initial time.
private theorem local_unique_right {V : ℂ → ℂ} (hV : ContDiff ℝ 1 V)
    {γ η : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousWithinAt γ (Ici 0) 0)
    (hd : ∀ s > 0, HasDerivAt γ (V (γ s)) s)
    (hη : ∀ᶠ s in 𝓝 t, HasDerivAt η (V (η s)) s)
    (he : γ t = η t) : γ =ᶠ[𝓝[Ici 0] t] η := by
  have hcont : ContinuousOn γ (Ici 0) := by
    intro s hs
    have hs' : (0 : ℝ) ≤ s := hs
    rcases eq_or_lt_of_le hs' with h | h
    · subst s
      exact hc
    · exact (hd s h).continuousAt.continuousWithinAt
  have hright : ∀ s ≥ 0, HasDerivWithinAt γ (V (γ s)) (Ici s) s := by
    intro s hs
    rcases eq_or_lt_of_le hs with h | h
    · subst s
      apply hasDerivWithinAt_Ici_of_tendsto_deriv
        (fun q (hq : q ∈ Ioi (0 : ℝ)) ↦ (hd q hq).differentiableAt.differentiableWithinAt)
        (hc.mono Ioi_subset_Ici_self) self_mem_nhdsWithin
      refine ((hV.continuous.continuousAt (x := γ 0)).tendsto.comp
        (hc.mono Ioi_subset_Ici_self).tendsto).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (hd q hq).deriv.symm
    · exact (hd s h).hasDerivWithinAt
  obtain ⟨K, U, hU, hLip⟩ := hV.contDiffAt (x := γ t) |>.exists_lipschitzOnWith
  have hηc : ContinuousAt η t := (hη.self_of_nhds).continuousAt
  have hn : ∀ᶠ s in 𝓝[Ici 0] t,
      γ s ∈ U ∧ η s ∈ U ∧ HasDerivAt η (V (η s)) s := by
    have hηU : U ∈ 𝓝 (η t) := he ▸ hU
    have hγU : ∀ᶠ s in 𝓝[Ici 0] t, γ s ∈ U := (hcont t ht).tendsto hU
    have hηU' : ∀ᶠ s in 𝓝[Ici 0] t, η s ∈ U := (hηc.tendsto.mono_left nhdsWithin_le_nhds) hηU
    exact hγU.and (hηU'.and (hη.filter_mono nhdsWithin_le_nhds))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.mp hn
  have htn : t ∈ ball t ε ∩ Ici (0 : ℝ) := ⟨mem_ball_self hε, ht⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hε))
    self_mem_nhdsWithin] with s hs
  have hull : OrdConnected (ball t ε ∩ Ici (0 : ℝ)) := by
    rw [Real.ball_eq_Ioo]
    infer_instance
  rcases le_total t s with hts | hst
  · have hsub : Icc t s ⊆ ball t ε ∩ Ici (0 : ℝ) := hull.out htn hs
    have h1 : ContinuousOn γ (Icc t s) := hcont.mono fun _ hq ↦ (hsub hq).2
    have h2 : ContinuousOn η (Icc t s) := fun q hq ↦ (hb (hsub hq)).2.2.continuousAt.continuousWithinAt
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ V) (K := K) (s := fun _ ↦ U)
      (fun _ _ ↦ hLip) h1
      (fun q hq ↦ hright q (hsub (Ico_subset_Icc_self hq)).2)
      (fun _ hq ↦ (hb (hsub (Ico_subset_Icc_self hq))).1) h2
      (fun _ hq ↦ (hb (hsub (Ico_subset_Icc_self hq))).2.2.hasDerivWithinAt)
      (fun _ hq ↦ (hb (hsub (Ico_subset_Icc_self hq))).2.1) he (right_mem_Icc.mpr hts)
  · have hsub : Icc s t ⊆ ball t ε ∩ Ici (0 : ℝ) := hull.out hs htn
    have h1 : ContinuousOn γ (Icc s t) := hcont.mono fun _ hq ↦ (hsub hq).2
    have h2 : ContinuousOn η (Icc s t) := fun q hq ↦ (hb (hsub hq)).2.2.continuousAt.continuousWithinAt
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ ↦ V) (K := K) (s := fun _ ↦ U)
      (fun _ _ ↦ hLip) h1
      (fun q hq ↦ (hd q (lt_of_le_of_lt hs.2 hq.1)).hasDerivWithinAt)
      (fun _ hq ↦ (hb (hsub (Ioc_subset_Icc_self hq))).1) h2
      (fun _ hq ↦ (hb (hsub (Ioc_subset_Icc_self hq))).2.2.hasDerivWithinAt)
      (fun _ hq ↦ (hb (hsub (Ioc_subset_Icc_self hq))).2.1) he (left_mem_Icc.mpr hst)

private def radial (z : ℂ) : ℝ := Real.log ‖z‖
private def phase (x : ℝ) : ℝ := -2 / x
private def polar (x θ : ℝ) : ℂ := circleMap 0 (Real.exp x) θ
private def spiral (x : ℝ) : ℂ := polar x (phase x)

private theorem polar_norm (x θ : ℝ) : ‖polar x θ‖ = Real.exp x := by
  simp [polar, abs_of_pos (Real.exp_pos x)]

private theorem polar_radial (x θ : ℝ) : radial (polar x θ) = x := by
  simp [radial, polar_norm]

private theorem radial_pos {z : ℂ} (hz : 1 < ‖z‖) : 0 < radial z := Real.log_pos hz

private theorem radial_cont {z : ℂ} (hz : 1 < ‖z‖) : ContinuousAt radial z :=
  continuous_norm.continuousAt.log (by linarith)

private theorem spiral_cont {x : ℝ} (hx : 0 < x) : ContinuousAt spiral x := by
  unfold spiral polar phase circleMap
  fun_prop (disch := exact hx.ne')

private theorem spiral_invariant {V : ℂ → ℂ} (hV : ContDiff ℝ 1 V)
    (hzero : ∀ z, ‖z‖ ≤ 1 → V z = 0)
    {W : ℝ → ℝ} (hW : ∀ x > 0, ContDiffAt ℝ 1 W x)
    (htan : ∀ x > 0, HasDerivAt spiral (deriv spiral x) x ∧ W x • deriv spiral x = V (spiral x))
    {γ : ℝ → ℂ} (hstart : γ 0 = spiral 1) (hc : ContinuousWithinAt γ (Ici 0) 0)
    (hd : ∀ s > 0, HasDerivAt γ (V (γ s)) s) :
    ∀ s ≥ 0, 1 < ‖γ s‖ ∧ γ s = spiral (radial (γ s)) := by
  let P : Set (Ici (0 : ℝ)) := {s | 1 < ‖γ s‖ ∧ γ s = spiral (radial (γ s))}
  have hcont : ContinuousOn γ (Ici 0) := by
    intro s hs
    have hs' : (0 : ℝ) ≤ s := hs
    rcases eq_or_lt_of_le hs' with h | h
    · subst s
      exact hc
    · exact (hd s h).continuousAt.continuousWithinAt
  have hγc : Continuous (fun s : Ici (0 : ℝ) ↦ γ s) :=
    continuousOn_iff_continuous_domRestrict.mp hcont
  have h0 : (⟨0, self_mem_Ici⟩ : Ici (0 : ℝ)) ∈ P := by
    change 1 < ‖γ 0‖ ∧ γ 0 = spiral (radial (γ 0))
    rw [hstart, spiral, polar_norm, polar_radial, Real.one_lt_exp_iff]
    exact ⟨zero_lt_one, rfl⟩
  have hloc : ∀ t : Ici (0 : ℝ), (∀ᶠ s in 𝓝 t, s ∈ P ↔ t ∈ P) := by
    intro t
    have liftEq {η : ℝ → ℂ} (h : γ =ᶠ[𝓝[Ici 0] (t : ℝ)] η) :
        ∀ᶠ s : Ici (0 : ℝ) in 𝓝 t, γ s = η s := by
      rw [← map_nhds_subtype_val t] at h
      exact h
    by_cases hext : 1 < ‖γ t‖
    · by_cases hm : γ t = spiral (radial (γ t))
      · have hr := radial_pos hext
        obtain ⟨α, ha, ε, hε, ha'⟩ := (hW _ hr).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (t : ℝ)
        have htε : (t : ℝ) ∈ Ioo ((t : ℝ) - ε) ((t : ℝ) + ε) := ⟨by linarith, by linarith⟩
        have hp : ∀ᶠ s in 𝓝 (t : ℝ), 0 < α s := by
          apply (ha' _ htε).continuousAt.tendsto
          rw [ha]
          exact Ioi_mem_nhds hr
        have hdη : ∀ᶠ s in 𝓝 (t : ℝ), HasDerivAt (spiral ∘ α) (V ((spiral ∘ α) s)) s := by
          filter_upwards [Ioo_mem_nhds htε.1 htε.2, hp] with s hs hpos
          have hcomp := (htan _ hpos).1.scomp s (ha' _ hs)
          rw [(htan _ hpos).2] at hcomp
          exact hcomp
        have heq := liftEq (local_unique_right hV t.2 hc hd hdη (by simpa [ha] using hm))
        have hps : ∀ᶠ s : Ici (0 : ℝ) in 𝓝 t, 0 < α s := continuous_subtype_val.continuousAt.tendsto.eventually hp
        filter_upwards [heq, hps] with s hs hpos
        have hsP : s ∈ P := by
          show 1 < ‖γ s‖ ∧ γ s = spiral (radial (γ s))
          rw [hs]
          simp [spiral, polar_norm, polar_radial, hpos]
        exact iff_of_true hsP (⟨hext, hm⟩ : t ∈ P)
      · have hs : ContinuousAt (fun s : Ici (0 : ℝ) ↦ spiral (radial (γ s))) t :=
          (spiral_cont (radial_pos hext)).comp (f := fun s : Ici (0 : ℝ) ↦ radial (γ s))
            ((radial_cont hext).comp (f := fun s : Ici (0 : ℝ) ↦ γ s) (hγc.continuousAt (x := t)))
        have hn := ((hγc.continuousAt (x := t)).sub hs).eventually_ne (sub_ne_zero.mpr hm)
        filter_upwards [hn] with s hs
        exact iff_of_false (fun h : s ∈ P ↦ hs (sub_eq_zero.mpr h.2)) (fun h : t ∈ P ↦ hm h.2)
    · have hz := hzero (γ t) (le_of_not_gt hext)
      have hdη : ∀ᶠ s in 𝓝 (t : ℝ), HasDerivAt (fun _ : ℝ ↦ γ t) (V (γ t)) s := by
        simp [hz, hasDerivAt_const]
      have heq := liftEq (local_unique_right hV t.2 hc hd hdη rfl)
      filter_upwards [heq] with s hs
      exact iff_of_false (fun h : s ∈ P ↦ hext (hs ▸ h.1)) (fun h : t ∈ P ↦ hext h.1)
  have hcl : IsClopen P := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t ht
      filter_upwards [hloc t] with s hs
      exact fun hm ↦ ht (hs.mp hm)
    · rw [isOpen_iff_mem_nhds]
      intro t ht
      filter_upwards [hloc t] with s hs
      exact hs.mpr ht
  have : PreconnectedSpace (Ici (0 : ℝ)) := isPreconnected_iff_preconnectedSpace.mp (convex_Ici (0 : ℝ)).isPreconnected
  have hP := hcl.eq_univ ⟨_, h0⟩
  intro s hs
  exact (show (⟨s, hs⟩ : Ici (0 : ℝ)) ∈ P by simp [hP])
-- The flat factor makes the rapidly oscillating term smooth across the unit circle.
private def oscillation (k : ℕ) (x : ℝ) : ℂ :=
  (↑(x⁻¹ ^ k * expNegInvGlue x) : ℂ) * circleMap 0 1 (phase x)

private theorem phase_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt phase (2 / x^2) x := by
  have h := (hasDerivAt_const x (-2 : ℝ)).div (hasDerivAt_id x) hx
  change HasDerivAt phase _ x at h
  simpa only [id, zero_mul, one_mul, zero_sub, neg_neg, mul_one] using h

private theorem oscillation_zero (k : ℕ) {x : ℝ} (hx : x ≤ 0) : oscillation k x = 0 := by
  simp [oscillation, expNegInvGlue.zero_of_nonpos hx]

private theorem oscillation_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (oscillation k)
      ((1 + 2 * Complex.I) * oscillation (k + 2) x - (k : ℂ) * oscillation (k + 1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [oscillation_zero _ hx.le, mul_zero, sub_self]
    refine (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    exact oscillation_zero _ hy.le
  · rw [oscillation_zero _ le_rfl, oscillation_zero _ le_rfl, mul_zero, mul_zero, sub_self,
      hasDerivAt_iff_tendsto_slope]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (expNegInvGlue.tendsto_polynomial_inv_mul_zero (X ^ (k + 1))).norm
    simp only [norm_zero] at h
    refine (h.mono_left nhdsWithin_le_nhds).congr ?_
    intro y
    rw [slope_def_module, oscillation_zero _ le_rfl, sub_zero, sub_zero, norm_smul, oscillation,
      norm_mul (↑(y⁻¹ ^ k * expNegInvGlue y) : ℂ), Complex.norm_real, norm_circleMap_zero, abs_one, mul_one, ← norm_mul]
    simp only [eval_pow, eval_X]
    congr 1
    ring
  · have ha := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X ^ k) x).ofReal_comp
    have hθ := (hasDerivAt_circleMap 0 1 (phase x)).scomp x (phase_deriv hx.ne')
    have h := ha.fun_mul hθ
    simp only [eval_pow, eval_X, Function.comp_apply] at h
    change HasDerivAt (oscillation k) _ x at h
    convert h using 1
    simp only [oscillation, derivative_X_pow, eval_mul, eval_pow, eval_X, eval_sub,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.real_smul, Complex.ofReal_ofNat, div_eq_mul_inv,
      Complex.ofReal_inv]
    cases k with
    | zero =>
      simp
      ring
    | succ k => simp only [eval_C, pow_succ]; push_cast; ring

private theorem smooth_oscillation (k : ℕ) : ContDiff ℝ ∞ (oscillation k) := by
  apply contDiff_infty.2
  intro n
  induction n generalizing k with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.mpr fun x ↦ (oscillation_deriv k x).continuousAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = n + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun x ↦ (oscillation_deriv k x).differentiableAt, by simp, ?_⟩
    have hd : deriv (oscillation k) = fun x ↦
        (1 + 2 * Complex.I) * oscillation (k + 2) x - (k : ℂ) * oscillation (k + 1) x :=
      funext fun x ↦ (oscillation_deriv k x).deriv
    rw [hd]
    exact (contDiff_const.mul (ih _)).sub (contDiff_const.mul (ih _))


private def amplitude (x : ℝ) : ℝ := Real.exp (x^3 / 12)
private def flatAmp (x : ℝ) : ℝ := amplitude x * expNegInvGlue x
private def raw (z : ℂ) : ℝ := amplitude (radial z) *
  (expNegInvGlue (radial z) + (z * star (oscillation 0 (radial z))).im / (2 * ‖z‖))
private def squash (u : ℝ) : ℝ := u / (1 + u)
private def scalarMap (z : ℂ) : ℝ := squash (raw z)
private def scalarEnergy (u : ℝ) : ℝ := squash u ^ 2
private def energy (z : ℂ) : ℝ := scalarEnergy (raw z)

private theorem flatAmp_eq {x : ℝ} (hx : 0 < x) : flatAmp x = Real.exp (-x⁻¹ + x^3 / 12) := by
  simp [flatAmp, amplitude, expNegInvGlue, hx.not_ge, Real.exp_add, mul_comm]

private theorem flatAmp_pos {x : ℝ} (hx : 0 < x) : 0 < flatAmp x := by
  rw [flatAmp_eq hx]; positivity

private theorem raw_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : raw z = 0 := by
  have hr : radial z ≤ 0 := Real.log_nonpos (norm_nonneg z) hz
  simp [raw, expNegInvGlue.zero_of_nonpos hr, oscillation_zero _ hr]

private theorem polar_re (x θ : ℝ) : (polar x θ).re = Real.exp x * Real.cos θ :=
  circleMap_zero_re _ _

private theorem polar_im (x θ : ℝ) : (polar x θ).im = Real.exp x * Real.sin θ :=
  circleMap_zero_im _ _

private theorem polar_arg (z : ℂ) (hz : z ≠ 0) : polar (radial z) z.arg = z := by
  rw [polar, radial, Real.exp_log (norm_pos_iff.mpr hz), circleMap_zero, Complex.norm_mul_exp_arg_mul_I]

private theorem raw_polar (x θ : ℝ) :
    raw (polar x θ) = flatAmp x * (1 + Real.sin (θ - phase x) / 2) := by
  rw [raw, polar_radial, polar_norm]
  simp only [oscillation, pow_zero, one_mul, map_mul, Complex.star_def, Complex.conj_ofReal,
    ← mul_assoc, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_add, sub_zero, Complex.conj_re, Complex.conj_im, circleMap_zero_re,
    circleMap_zero_im, polar_re, polar_im, flatAmp, Real.sin_sub]
  field_simp [Real.exp_ne_zero]
  ring

private theorem raw_ge (x θ : ℝ) : flatAmp x / 2 ≤ raw (polar x θ) := by
  rw [raw_polar]
  have ha : 0 ≤ flatAmp x := mul_nonneg (Real.exp_pos _).le (expNegInvGlue.nonneg _)
  calc
    flatAmp x / 2 = flatAmp x * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_sin (θ - phase x)]) ha

private theorem raw_nonneg (z : ℂ) : 0 ≤ raw z := by
  by_cases hz : ‖z‖ ≤ 1
  · simp [raw_zero hz]
  have hz' : z ≠ 0 := by intro h; norm_num [h] at hz
  have h := raw_ge (radial z) z.arg
  rw [polar_arg z hz'] at h
  exact le_trans (half_pos (flatAmp_pos (radial_pos (lt_of_not_ge hz)))).le h

private theorem raw_pos {z : ℂ} (hz : 1 < ‖z‖) : 0 < raw z := by
  have hz' : z ≠ 0 := by intro h; norm_num [h] at hz
  have h := raw_ge (radial z) z.arg
  rw [polar_arg z hz'] at h
  exact lt_of_lt_of_le (half_pos (flatAmp_pos (radial_pos hz))) h

private theorem smooth_raw : ContDiff ℝ ∞ raw := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 1 := by
      exact continuous_norm.continuousAt.tendsto (Iio_mem_nhds (by simp))
    filter_upwards [h] with z hz
    exact raw_zero hz.le
  · have hn : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖z‖) z := contDiffAt_norm ℝ hz
    have hr : ContDiffAt ℝ ∞ radial z := hn.log (norm_ne_zero_iff.mpr hz)
    have ha : ContDiff ℝ ∞ amplitude := by unfold amplitude; fun_prop
    have ho : ContDiffAt ℝ ∞ (fun w ↦ oscillation 0 (radial w)) z :=
      (smooth_oscillation 0).contDiffAt.comp z hr
    have hg : ContDiffAt ℝ ∞ (fun w ↦ expNegInvGlue (radial w)) z :=
      expNegInvGlue.contDiff.contDiffAt.comp z hr
    unfold raw
    have hd : (2 : ℝ) * ‖z‖ ≠ 0 := mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hz)
    have hprod : ContDiffAt ℝ ∞ (fun w : ℂ ↦ w * star (oscillation 0 (radial w))) z :=
      contDiffAt_id.mul (Complex.conjCLE.contDiff.contDiffAt.comp z ho)
    have him := Complex.imCLM.contDiff.contDiffAt.comp z hprod
    exact (ha.contDiffAt.comp z hr).mul (hg.add (him.div (contDiffAt_const.mul hn) hd))

private theorem squash_deriv {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt squash (1 / (1 + u)^2) u := by
  have hd : 1 + u ≠ 0 := by linarith
  have h := (hasDerivAt_id u).div ((hasDerivAt_id u).const_add 1) hd
  change HasDerivAt squash _ u at h
  convert h using 1
  first | rfl | simp [id]

private theorem scalarEnergy_deriv {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt scalarEnergy (2 * squash u / (1 + u)^2) u := by
  have h := (squash_deriv hu).pow 2
  change HasDerivAt scalarEnergy _ u at h
  convert h using 1
  first | rfl | simp [div_eq_mul_inv]

private theorem smooth_scalar : ContDiff ℝ ∞ scalarMap := by
  unfold scalarMap squash
  exact smooth_raw.div (contDiff_const.add smooth_raw) fun z ↦ by linarith [raw_nonneg z]

private theorem scalar_nonneg (z : ℂ) : 0 ≤ scalarMap z := by
  unfold scalarMap squash
  have := raw_nonneg z
  positivity

private theorem scalar_lt_one (z : ℂ) : scalarMap z < 1 := by
  unfold scalarMap squash
  have := raw_nonneg z
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

private theorem scalar_zero_iff (z : ℂ) : scalarMap z = 0 ↔ ‖z‖ ≤ 1 := by
  unfold scalarMap squash
  have hp : 1 + raw z ≠ 0 := by linarith [raw_nonneg z]
  rw [div_eq_zero_iff, or_iff_left hp]
  exact ⟨fun h ↦ le_of_not_gt (fun hn ↦ (raw_pos hn).ne' h), raw_zero⟩

private def phaseSpeed (x : ℝ) : ℝ := 2 / x^2
private def ampSlope (x : ℝ) : ℝ := 1 / x^2 + x^2 / 4

private theorem flatAmp_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt flatAmp (flatAmp x * ampSlope x) x := by
  have hd := (((hasDerivAt_inv hx.ne').neg).add (((hasDerivAt_id x).pow 3).div_const 12)).exp
  have he : (fun y : ℝ ↦ Real.exp (-y⁻¹ + y^3 / 12)) =ᶠ[𝓝 x] flatAmp := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (flatAmp_eq hy).symm
  change HasDerivAt (fun y : ℝ ↦ Real.exp (-y⁻¹ + y^3 / 12)) _ x at hd
  convert hd.congr_of_eventuallyEq he.symm using 1 <;> try rfl
  rw [flatAmp_eq hx]
  simp [ampSlope, id, div_eq_mul_inv, pow_succ]
  ring

private theorem polar_hasDerivAt_radial (x θ : ℝ) :
    HasDerivAt (fun y ↦ polar y θ) (polar x θ) x := by
  simpa only [polar, circleMap_zero, Complex.ofReal_one, one_mul] using
    (Real.hasDerivAt_exp x).ofReal_comp.mul_const (circleMap 0 1 θ)

private theorem polar_hasDerivAt_angle (x θ : ℝ) :
    HasDerivAt (polar x) (polar x θ * Complex.I) θ := hasDerivAt_circleMap 0 _ _

private theorem raw_radial_deriv {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    fderiv ℝ raw (polar x θ) (polar x θ) = flatAmp x *
      (ampSlope x * (1 + Real.sin (θ - phase x) / 2) -
        Real.cos (θ - phase x) * phaseSpeed x / 2) := by
  have ha := (smooth_raw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
    (polar_hasDerivAt_radial x θ)
  have hb := (flatAmp_deriv hx).fun_mul
    (((((phase_deriv hx.ne').const_sub θ).sin).div_const 2).const_add 1)
  have hf : (fun y ↦ raw (polar y θ)) =
      (fun y ↦ flatAmp y * (1 + Real.sin (θ - phase y) / 2)) := funext fun y ↦ raw_polar y θ
  change HasDerivAt (fun y ↦ raw (polar y θ)) _ x at ha
  rw [hf] at ha
  rw [← ha.deriv, hb.deriv]
  unfold phaseSpeed
  ring

private theorem raw_angle_deriv (x θ : ℝ) :
    fderiv ℝ raw (polar x θ) (polar x θ * Complex.I) = flatAmp x * Real.cos (θ - phase x) / 2 := by
  have ha := (smooth_raw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
    (polar_hasDerivAt_angle x θ)
  have hb := (((((hasDerivAt_id θ).sub_const (phase x)).sin).div_const 2).const_add 1).const_mul (flatAmp x)
  have hf : (fun y ↦ raw (polar x y)) =
      (fun y ↦ flatAmp x * (1 + Real.sin (y - phase x) / 2)) := funext (raw_polar x)
  change HasDerivAt (fun y ↦ raw (polar x y)) _ θ at ha
  rw [hf] at ha
  simp only [id_eq] at hb
  rw [← ha.deriv, hb.deriv]
  simp [mul_div_assoc]

private theorem scalar_regular {z : ℂ} (hz : scalarMap z ≠ 0) :
    Function.Surjective (fderiv ℝ scalarMap z) := by
  have hext : 1 < ‖z‖ := lt_of_not_ge (fun h ↦ hz ((scalar_zero_iff z).mpr h))
  have hpos := radial_pos hext
  have hz' : z ≠ 0 := by intro h; norm_num [h] at hext
  let x := radial z
  let θ := z.arg
  have hp : polar x θ = z := polar_arg z hz'
  have hD : fderiv ℝ raw z ≠ 0 := by
    intro he
    have ha := raw_angle_deriv x θ
    rw [hp, he] at ha
    have hcos : Real.cos (θ - phase x) = 0 := by
      simp only [zero_apply] at ha
      exact (mul_eq_zero.mp (show flatAmp x * Real.cos (θ - phase x) = 0 by linarith)).resolve_left
        (flatAmp_pos hpos).ne'
    have hr := raw_radial_deriv hpos θ
    change fderiv ℝ raw (polar x θ) (polar x θ) = _ at hr
    rw [hp, he, hcos] at hr
    have ha' : 0 < ampSlope x := by unfold ampSlope; positivity
    have hs : 0 < 1 + Real.sin (θ - phase x) / 2 := by linarith [Real.neg_one_le_sin (θ - phase x)]
    have hprod : 0 < flatAmp x * (ampSlope x * (1 + Real.sin (θ - phase x) / 2)) :=
      mul_pos (flatAmp_pos hpos) (mul_pos ha' hs)
    simpa using (ne_of_gt hprod) (by simpa using hr.symm)
  have hsurj : Function.Surjective (fderiv ℝ raw z) := by
    change Function.Surjective (fderiv ℝ raw z).toLinearMap
    apply LinearMap.surjective_iff_ne_zero.mpr
    intro h
    apply hD
    ext v
    exact DFunLike.congr_fun h v
  have hd := (squash_deriv (raw_nonneg z)).hasFDerivAt.comp z
    (smooth_raw.differentiable (by simp) z).hasFDerivAt
  change HasFDerivAt scalarMap _ z at hd
  rw [hd.fderiv]
  intro y
  let c := 1 / (1 + raw z)^2
  have hc : 0 < c := by have := raw_nonneg z; dsimp [c]; positivity
  obtain ⟨v, hv⟩ := hsurj (y / c)
  refine ⟨v, ?_⟩
  change fderiv ℝ raw z v * c = y
  rw [hv, div_mul_cancel₀ _ hc.ne']

private def vecField (z : ℂ) : ℂ := -gradient energy z

private theorem smooth_vecField : ContDiff ℝ 1 vecField := by
  have h₂ := contDiff_infty.mp (smooth_scalar.pow 2) 2
  have h := h₂.fderiv_right (m := 1) (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)
  change ContDiff ℝ 1 (fun x ↦ fderiv ℝ energy x) at h
  unfold vecField gradient
  exact (((InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff).comp h).neg

private theorem vecField_zero (z : ℂ) (hz : ‖z‖ ≤ 1) : vecField z = 0 := by
  have hd := (smooth_scalar.differentiable (by simp) z).hasFDerivAt.pow 2
  change HasFDerivAt energy _ z at hd
  have hz' := (scalar_zero_iff z).mpr hz
  simp [hz'] at hd
  simp [vecField, gradient, hd.fderiv]

private theorem frame_ext {z : ℂ} (hz : z ≠ 0) {D₁ D₂ : ℂ →L[ℝ] ℝ}
    (h₁ : D₁ z = D₂ z) (h₂ : D₁ (z * Complex.I) = D₂ (z * Complex.I)) : D₁ = D₂ := by
  ext w
  have he : (w / z).re • z + (w / z).im • (z * Complex.I) = w := by
    simp only [Complex.real_smul]
    calc
      _ = ((↑(w / z).re : ℂ) + (↑(w / z).im : ℂ) * Complex.I) * z := by ring
      _ = w := by rw [Complex.re_add_im, div_mul_cancel₀ _ hz]
  conv_lhs => rw [← he]
  conv_rhs => rw [← he]
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, h₁, h₂]

private theorem inner_frame (z : ℂ) : inner ℝ z (z * Complex.I) = 0 := by
  simp [Complex.inner, Complex.mul_re, Complex.mul_im]
  ring

private theorem spiral_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt spiral (spiral x + phaseSpeed x • (spiral x * Complex.I)) x := by
  have hd := (Real.hasDerivAt_exp x).ofReal_comp.fun_mul
    ((hasDerivAt_circleMap 0 1 (phase x)).scomp x (phase_deriv hx.ne'))
  have hf : (fun y ↦ (↑(Real.exp y) : ℂ) * (circleMap 0 1 ∘ phase) y) = spiral := by
    funext y
    simp [spiral, polar, circleMap_zero]
  rw [hf] at hd
  convert hd using 1 <;> try rfl
  simp [spiral, polar, phaseSpeed, circleMap_zero, Complex.real_smul]
  ring

private def spiralSpeed (x : ℝ) : ℝ :=
  -(2 * squash (flatAmp x) / (1 + flatAmp x)^2) * (flatAmp x * (x^2 / 4)) / (Real.exp x)^2

private theorem smooth_spiralSpeed (x : ℝ) (hx : 0 < x) : ContDiffAt ℝ 1 spiralSpeed x := by
  have ha : ContDiff ℝ 1 flatAmp := by
    unfold flatAmp amplitude
    fun_prop
  have hden : 1 + flatAmp x ≠ 0 := by linarith [flatAmp_pos hx]
  have hden2 : (1 + flatAmp x)^2 ≠ 0 := pow_ne_zero _ hden
  have he : (Real.exp x)^2 ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero _)
  unfold spiralSpeed squash
  fun_prop (disch := first | exact hden | exact hden2 | exact he)

-- The radial and angular derivatives force the gradient to follow the spiral.
private theorem field_tangent (x : ℝ) (hx : 0 < x) :
    HasDerivAt spiral (deriv spiral x) x ∧
      spiralSpeed x • deriv spiral x = vecField (spiral x) := by
  have hd := spiral_hasDerivAt hx
  refine ⟨hd.deriv ▸ hd, ?_⟩
  rw [hd.deriv]
  let z := spiral x
  have hz : ‖z‖ = Real.exp x := polar_norm x (phase x)
  have hnz : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne (Real.exp_ne_zero _))
  have hF : raw z = flatAmp x := by simp [z, spiral, raw_polar]
  have h₁ := raw_radial_deriv hx (phase x)
  have h₂ := raw_angle_deriv x (phase x)
  change fderiv ℝ raw z z = _ at h₁
  change fderiv ℝ raw z (z * Complex.I) = _ at h₂
  have h₁' : fderiv ℝ raw z z = flatAmp x * (x^2 / 4) := by
    rw [h₁]
    simp [ampSlope, phaseSpeed]
    ring_nf
    simp
  have h₂' : fderiv ℝ raw z (z * Complex.I) = flatAmp x / 2 := by simpa using h₂
  have dF := (scalarEnergy_deriv (raw_nonneg z)).hasFDerivAt.comp z
    (smooth_raw.differentiable (by simp) z).hasFDerivAt
  change HasFDerivAt energy _ z at dF
  have dF' : ∀ v, fderiv ℝ energy z v =
      (2 * squash (flatAmp x) / (1 + flatAmp x)^2) * fderiv ℝ raw z v := by
    intro v
    rw [dF.fderiv]
    simp [hF, mul_comm]
  let a := -spiralSpeed x
  let g := a • (z + phaseSpeed x • (z * Complex.I))
  have hg : HasGradientAt energy g z := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    have hg' : (InnerProductSpace.toDual ℝ ℂ) g = fderiv ℝ energy z := by
      apply frame_ext hnz
      · change inner ℝ g z = _
        rw [dF', h₁']
        simp only [g, real_inner_smul_left, inner_add_left,
          real_inner_comm z (z * Complex.I), inner_frame, mul_zero, add_zero, real_inner_self_eq_norm_sq, hz]
        dsimp [a, spiralSpeed]
        field_simp [Real.exp_ne_zero]
      · change inner ℝ g (z * Complex.I) = _
        rw [dF', h₂']
        simp only [g, real_inner_smul_left, inner_add_left, inner_frame, zero_add,
          real_inner_self_eq_norm_sq, norm_mul, Complex.norm_I, mul_one, hz]
        dsimp [a, spiralSpeed, phaseSpeed]
        field_simp [Real.exp_ne_zero, hx.ne']
        ring
    rw [hg', dF.fderiv]
    exact dF
  change spiralSpeed x • (z + phaseSpeed x • (z * Complex.I)) = vecField z
  rw [vecField, hg.gradient]
  simp [g, a, add_comm]

private theorem radial_tendsto : Tendsto radial (cocompact ℂ) atTop :=
  Real.tendsto_log_atTop.comp tendsto_norm_cocompact_atTop

private theorem raw_tendsto : Tendsto raw (cocompact ℂ) atTop := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ 3 / 12) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).atTop_div_const (by norm_num)
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x⁻¹ + x^3 / 12)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_inv_atTop_zero.neg.add_atTop hpow)
  have hamp : Tendsto flatAmp atTop atTop := hexp.congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (flatAmp_eq hx).symm
  have hlow : Tendsto (fun z ↦ flatAmp (radial z) / 2) (cocompact ℂ) atTop :=
    (hamp.comp radial_tendsto).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (1 : ℝ)] with z hz
  have hz' : z ≠ 0 := by intro h; norm_num [h] at hz
  simpa only [polar_arg z hz'] using raw_ge (radial z) z.arg

private theorem scalar_tendsto : Tendsto scalarMap (cocompact ℂ) (𝓝 1) := by
  have h : Tendsto (fun z ↦ ((1 : ℝ) + raw z)⁻¹) (cocompact ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop raw_tendsto)
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  simp only [sub_zero] at ht
  refine ht.congr fun z ↦ ?_
  have hn : 1 + raw z ≠ 0 := by linarith [raw_nonneg z]
  simp only [scalarMap, squash]
  field_simp
  ring

private theorem no_spiral_limit {γ : ℝ → ℂ} {z : ℂ}
    (hcont : ContinuousOn γ (Ici 0))
    (hspiral : ∀ s ≥ 0, 1 < ‖γ s‖ ∧ γ s = spiral (radial (γ s)))
    (hz : ‖z‖ ≤ 1) (hlim : Tendsto γ atTop (𝓝 z)) : False := by
  have hnorm := hlim.norm
  have hext : ∀ᶠ s in atTop, 1 ≤ ‖γ s‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact (hspiral s hs).1.le
  have hnz : ‖z‖ = 1 := le_antisymm hz (ge_of_tendsto hnorm hext)
  have hr : Tendsto (fun s ↦ radial (γ s)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log (x := ‖z‖) (by simp [hnz])).tendsto.comp hnorm
    simpa only [radial, Function.comp_def, hnz, Real.log_one] using h
  have hr' : Tendsto (fun s ↦ radial (γ s)) atTop (𝓝[>] 0) := by
    rw [nhdsWithin, tendsto_inf]
    exact ⟨hr, tendsto_principal.mpr <| by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      exact radial_pos (hspiral s hs).1⟩
  have hph : Tendsto (fun s ↦ phase (radial (γ s))) atTop atBot := by
    have h := (tendsto_inv_nhdsGT_zero.comp hr').const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)
    simpa only [phase, div_eq_mul_inv, Function.comp_def] using h
  have hcp : ContinuousOn (fun s ↦ phase (radial (γ s))) (Ici 0) := by
    intro s hs
    have hz' := (hspiral s hs).1
    have hc : ContinuousAt phase (radial (γ s)) := (phase_deriv (radial_pos hz').ne').continuousAt
    exact hc.comp_continuousWithinAt (f := radial ∘ γ)
      ((radial_cont hz').comp_continuousWithinAt (hcont s hs))
  have hit : ∀ (s : ℝ) (_ : 0 ≤ s) (y : ℝ),
      y ≤ phase (radial (γ s)) → ∃ t ≥ s, phase (radial (γ t)) = y := by
    intro s hs y hy
    obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop s).and (hph.eventually_le_atBot y)).exists
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc' ht
      (hcp.mono (fun _ h ↦ hs.trans h.1)) (show y ∈ Icc _ _ from ⟨ht', hy⟩)
    exact ⟨u, hu.1, he⟩
  have hRe := Complex.continuous_re.continuousAt.tendsto.comp hlim
  have signs : ∀ s ≥ (0 : ℝ), (∃ t ≥ s, 1 ≤ (γ t).re) ∧ (∃ t ≥ s, (γ t).re ≤ -1) := by
    intro s hs
    obtain ⟨k, hk⟩ := exists_nat_gt (-phase (radial (γ s)) / (2 * Real.pi))
    have hk' := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk
    have hπ := Real.pi_pos
    obtain ⟨t, ht, he⟩ := hit s hs (-(k * (2 * Real.pi))) (by linarith)
    obtain ⟨u, hu, he'⟩ := hit s hs (-(k * (2 * Real.pi) + Real.pi)) (by linarith)
    have h₁ : 1 ≤ Real.exp (radial (γ t)) := Real.one_le_exp_iff.mpr (radial_pos (hspiral t (hs.trans ht)).1).le
    have h₂ : 1 ≤ Real.exp (radial (γ u)) := Real.one_le_exp_iff.mpr (radial_pos (hspiral u (hs.trans hu)).1).le
    refine ⟨⟨t, ht, ?_⟩, ⟨u, hu, ?_⟩⟩
    · calc
        1 ≤ Real.exp (radial (γ t)) := h₁
        _ = (γ t).re := by
          conv_rhs => rw [(hspiral t (hs.trans ht)).2]
          simp [spiral, polar_re, he, Real.cos_nat_mul_two_pi]
    · calc
        (γ u).re = -Real.exp (radial (γ u)) := by
          conv_lhs => rw [(hspiral u (hs.trans hu)).2]
          rw [spiral, polar_re, he', Real.cos_neg, Real.cos_nat_mul_two_pi_add_pi]
          ring
        _ ≤ -1 := by linarith
  rcases le_or_gt z.re 0 with hz' | hz'
  · have h := hRe.eventually (Iio_mem_nhds (show z.re < 1 by linarith))
    obtain ⟨s, hs⟩ := eventually_atTop.mp h
    obtain ⟨t, ht, ht'⟩ := (signs (max s 0) (le_max_right _ _)).1
    exact not_lt_of_ge ht' (hs _ ((le_max_left _ _).trans ht))
  · have h := hRe.eventually (Ioi_mem_nhds (show -1 < z.re by linarith))
    obtain ⟨s, hs⟩ := eventually_atTop.mp h
    obtain ⟨t, ht, ht'⟩ := (signs (max s 0) (le_max_right _ _)).2
    exact not_lt_of_ge ht' (hs _ ((le_max_left _ _).trans ht))

private def lineEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private def counterMap (z : ℂ) : EuclideanSpace ℝ (Fin 1) := lineEquiv (scalarMap z)

private theorem counter_mem (z : ℂ) : counterMap z ∈ ball 0 1 := by
  simpa [counterMap, Metric.mem_ball, Real.norm_eq_abs, abs_of_nonneg (scalar_nonneg z)] using scalar_lt_one z

private theorem counter_contDiff : ContDiff ℝ ∞ counterMap :=
  lineEquiv.toContinuousLinearEquiv.contDiff.comp smooth_scalar

private theorem counter_proper : IsProperMap (fun z ↦ (⟨counterMap z, counter_mem z⟩ : ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) := by
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨counter_contDiff.continuous.subtype_mk _, ?_⟩
  have hlim : Tendsto counterMap (cocompact ℂ) (𝓝 (lineEquiv 1)) :=
    lineEquiv.continuous.continuousAt.tendsto.comp scalar_tendsto
  intro s hs
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hs
  have hc := (hK.image continuous_subtype_val).isClosed
  have hn : lineEquiv 1 ∈ (Subtype.val '' K)ᶜ := by
    intro hm
    obtain ⟨y, hy, he⟩ := hm
    have h := y.property
    rw [he] at h
    simp [Metric.mem_ball] at h
  have hstay : ∀ᶠ z in cocompact ℂ, counterMap z ∉ Subtype.val '' K :=
    hlim (hc.isOpen_compl.mem_nhds hn)
  change ∀ᶠ z in cocompact ℂ, (⟨counterMap z, counter_mem z⟩ : ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ∈ s
  filter_upwards [hstay] with z hz
  apply hKs
  intro hmem
  exact hz ⟨_, hmem, rfl⟩

private theorem counter_regular (z : ℂ) (hz : counterMap z ≠ 0) :
    Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) counterMap z) := by
  rw [mfderiv_eq_fderiv]
  have hr : scalarMap z ≠ 0 := by intro he; exact hz (by simp [counterMap, he])
  have hd := lineEquiv.toContinuousLinearEquiv.hasFDerivAt.comp z
    (smooth_scalar.differentiable (by simp) z).hasFDerivAt
  change HasFDerivAt counterMap _ z at hd
  change Function.Surjective (fderiv ℝ counterMap z)
  rw [hd.fderiv]
  exact lineEquiv.surjective.comp (scalar_regular hr)

private theorem counter_energy : (fun z ↦ ‖counterMap z‖ ^ 2) = energy := by
  funext z
  simp [counterMap, energy, scalarEnergy, scalarMap]

private theorem counter_start_ne : counterMap (spiral 1) ≠ 0 := by
  intro he
  have hs : scalarMap (spiral 1) = 0 := lineEquiv.injective (by simpa [counterMap] using he)
  have hz := (scalar_zero_iff _).mp hs
  have hn : ‖spiral 1‖ = Real.exp 1 := polar_norm _ _
  rw [hn, Real.exp_le_one_iff] at hz
  norm_num at hz
-- A global chart transports the planar example to the theorem’s independent universes.
private abbrev singleChart {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (e : X ≃ₜ E) : ChartedSpace E X :=
  e.toOpenPartialHomeomorph.singletonChartedSpace rfl

private class GlobalChart (E X : Type*) [TopologicalSpace E] [TopologicalSpace X] where
  equiv : X ≃ₜ E

private instance {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [GlobalChart E X] :
    ChartedSpace E X := singleChart GlobalChart.equiv

private instance {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [GlobalChart E X] : IsManifold 𝓘(ℝ, E) ∞ X :=
  (GlobalChart.equiv (E := E) (X := X)).toOpenPartialHomeomorph.isManifold_singleton rfl

section
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace X]
    [GlobalChart E X]

omit [InnerProductSpace ℝ E] in
private theorem chart_source (x y : X) : y ∈ (chartAt E x).source := by
  change y ∈ Set.univ
  exact Set.mem_univ _

private theorem singleChart_ext (x : X) : (extChartAt 𝓘(ℝ, E) x : X → E) = (GlobalChart.equiv (E := E) (X := X)) := rfl

private theorem singleChart_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (GlobalChart.equiv (E := E) (X := X)) := by
  intro x
  rw [← singleChart_ext (E := E) x]
  exact contMDiffAt_extChartAt

private theorem singleChart_mfderiv (x : X) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (GlobalChart.equiv (E := E) (X := X)) x = ContinuousLinearMap.id ℝ E := by
  rw [← singleChart_ext (E := E) x]
  exact mfderiv_extChartAt_self

private theorem tangent_change (x y z : X) : tangentCoordChange 𝓘(ℝ, E) x y z =
    ContinuousLinearMap.id ℝ E := by
  have h : achart E x = achart E y := Subtype.ext rfl
  rw [show tangentCoordChange 𝓘(ℝ, E) x y z =
    (tangentBundleCore 𝓘(ℝ, E) X).coordChange (achart E x) (achart E y) z from rfl, ← h]
  ext v
  exact tangentCoordChange_self (I := 𝓘(ℝ, E)) (x := x) (z := z) (v := v) (by
    rw [extChartAt_source]
    exact chart_source (E := E) x z)

private def liftedMetric : OMA.S_mo_355463.SmoothMetric (E := E) X where
  inner _ := (innerSL ℝ (E := E) : E →L[ℝ] E →L[ℝ] ℝ)
  symm _ := (riemannianMetricVectorSpace E).symm 0
  pos _ := (riemannianMetricVectorSpace E).pos 0
  isVonNBounded _ := (riemannianMetricVectorSpace E).isVonNBounded 0
  contMDiff := by
    intro x
    erw [contMDiffAt_section]
    have h₁ (y : X) : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ y =
        ContinuousLinearMap.id ℝ E :=
      (TangentBundle.symmL_trivializationAt_eq_core (chart_source (E := E) x y)).trans (tangent_change (E := E) x y y)
    convert! contMDiffAt_const (c := innerSL ℝ (E := E))
    rename_i y
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    erw [hom_trivializationAt_apply]
    simp [ContinuousLinearMap.inCoordinates, h₁, hom_trivializationAt,
      Trivialization.continuousLinearMap_apply]
    rfl

end

private instance liftComplexInner : InnerProductSpace ℝ (ULift ℂ) where
  inner a b := inner ℝ a.down b.down
  norm_sq_eq_re_inner a := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) a.down
  conj_inner_symm a b := InnerProductSpace.conj_inner_symm (𝕜 := ℝ) a.down b.down
  add_left a b c := inner_add_left (𝕜 := ℝ) a.down b.down c.down
  smul_left a b r := inner_smul_left (𝕜 := ℝ) a.down b.down r

private def toComplex {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace X] [GlobalChart E X] (l : E ≃ₗᵢ[ℝ] ℂ) : X ≃ₜ ℂ :=
  GlobalChart.equiv.trans l.toContinuousLinearEquiv.toHomeomorph

section
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace X]
    [GlobalChart E X] (l : E ≃ₗᵢ[ℝ] ℂ)

private theorem toComplex_smooth :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (toComplex (X := X) l) :=
  l.toContinuousLinearEquiv.contDiff.contMDiff.comp singleChart_smooth

private theorem toComplex_mfderiv (x : X) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (toComplex l) x = (l.toContinuousLinearEquiv : E →L[ℝ] ℂ) := by
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
    ((l.toContinuousLinearEquiv : E → ℂ) ∘ GlobalChart.equiv) x = _
  have hl : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (l.toContinuousLinearEquiv : E → ℂ) :=
    l.toContinuousLinearEquiv.contDiff.contMDiff
  rw [mfderiv_comp x (hl.mdifferentiableAt (by simp))
    (singleChart_smooth.mdifferentiableAt (by simp))]
  rw [singleChart_mfderiv, mfderiv_eq_fderiv, l.toContinuousLinearEquiv.hasFDerivAt.fderiv]
  exact ContinuousLinearMap.comp_id _

end


section
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace X]
    [GlobalChart E X] (l : E ≃ₗᵢ[ℝ] ℂ)

private theorem transported_regular (x : X) (hx : counterMap (toComplex l x) ≠ 0) :
    Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (counterMap ∘ toComplex l) x) := by
  rw [mfderiv_comp x (counter_contDiff.contMDiff.mdifferentiableAt (by simp))
    ((toComplex_smooth l).mdifferentiableAt (by simp)), toComplex_mfderiv]
  exact (counter_regular _ hx).comp l.surjective

private theorem specialization_impossible
    (ψ : C({x : X // (counterMap ∘ toComplex l) x = counterMap (spiral 1)},
      {x : X // (counterMap ∘ toComplex l) x = 0})) :
    ¬ OMA.S_mo_355463.IsSpecialization (counterMap ∘ toComplex l)
      (counterMap (spiral 1)) (liftedMetric (E := E)) ψ := by
  let p : X ≃ₜ ℂ := toComplex l
  have hps := toComplex_smooth (X := X) l
  let a : {x : X // (counterMap ∘ toComplex l) x = counterMap (spiral 1)} :=
    ⟨p.symm (spiral 1), by simp [p]⟩
  intro h
  obtain ⟨γ, ⟨hzero, hcont, hdiff⟩, hlim⟩ := h a
  let δ : ℝ → ℂ := p ∘ γ
  have hδ0 : δ 0 = spiral 1 := by simp [δ, hzero, a]
  have hδc : ContinuousWithinAt δ (Ici 0) 0 :=
    p.continuous.continuousAt.comp_continuousWithinAt hcont
  have hδd : ∀ s > 0, HasDerivAt δ (vecField (δ s)) s := by
    intro s hs
    obtain ⟨hγ, he⟩ := hdiff s hs
    have hp := hps.mdifferentiableAt (x := γ s) (by simp)
    have hδ : DifferentiableAt ℝ δ s :=
      mdifferentiableAt_iff_differentiableAt.mp (hp.comp s hγ)
    have hδv : fderiv ℝ δ s 1 = l (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ s 1) := by
      rw [← mfderiv_eq_fderiv]
      change mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (toComplex l ∘ γ) s 1 = _
      rw [mfderiv_comp s hp hγ, toComplex_mfderiv]
      rfl
    have hen : (fun y ↦ ‖(counterMap ∘ toComplex l) y‖ ^ 2) = energy ∘ p := by
      rw [← counter_energy]
      rfl
    have hEn : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) energy (p (γ s)) :=
      (smooth_scalar.pow 2).contMDiff.mdifferentiableAt (by simp)
    have hgradient : deriv δ s = vecField (δ s) := by
      apply ext_inner_right ℝ
      intro w
      obtain ⟨v, rfl⟩ := l.surjective w
      have htest := he v
      rw [hen, mfderiv_comp _ hEn hp, toComplex_mfderiv, mfderiv_eq_fderiv] at htest
      have htest' : @inner ℝ E _ (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ s 1) v =
          -(fderiv ℝ energy (δ s) (l v)) := htest
      rw [vecField, inner_neg_left, inner_gradient_left, ← fderiv_apply_one_eq_deriv, hδv]
      erw [l.inner_map_map]
      exact htest'
    rw [← hgradient]
    exact hδ.hasDerivAt
  have hcont' : ContinuousOn δ (Ici 0) := by
    intro s hs
    rcases eq_or_lt_of_le (show 0 ≤ s from hs) with he | hp
    · subst s; exact hδc
    · exact (hδd s hp).continuousAt.continuousWithinAt
  have hz : ‖p (ψ a).1‖ ≤ 1 := by
    apply (scalar_zero_iff _).mp
    apply lineEquiv.injective
    have he := (ψ a).2
    change lineEquiv (scalarMap (p (ψ a).1)) = 0 at he
    simpa only [map_zero] using he
  exact no_spiral_limit hcont'
    (spiral_invariant smooth_vecField vecField_zero smooth_spiralSpeed field_tangent hδ0 hδc hδd)
    hz (p.continuous.continuousAt.tendsto.comp hlim)

end
end SpiralExample

open SpiralExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355463.main) := by
  intro hm
  let E := ULift ℂ
  let X := ULift ℂ
  let l : E ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.ulift ℝ ℂ
  let e : X ≃ₜ E := Homeomorph.ulift.trans l.toContinuousLinearEquiv.toHomeomorph.symm
  let : GlobalChart E X := ⟨e⟩
  let p : X ≃ₜ ℂ := toComplex l
  let : FiniteDimensional ℝ E := l.symm.toLinearEquiv.finiteDimensional
  let : T2Space X := p.symm.t2Space
  let : SecondCountableTopology X := p.secondCountableTopology
  let f := counterMap ∘ p
  have hf (x : X) : f x ∈ ball 0 1 := counter_mem (p x)
  have hprop : IsProperMap (fun x ↦ (⟨f x, hf x⟩ : ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
    counter_proper.comp p.isHomeomorph.isProperMap
  obtain ⟨ψ₁, ψ₂, h₁, h₂, hh⟩ := hm (E := E) (X := X) 1 1 zero_lt_one f hf hprop
    (counter_contDiff.contMDiff.comp (toComplex_smooth l)) (transported_regular l)
    (counterMap (spiral 1)) (counter_mem _) counter_start_ne (liftedMetric (E := E)) (liftedMetric (E := E))
  exact specialization_impossible l ψ₁ h₁

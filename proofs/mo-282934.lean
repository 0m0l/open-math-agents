import OMAStatements.S_mo_282934
import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @jeroen-van-kampen
-- Problem: mo-282934 (statement file statements/mo-282934.lean of lefttosolve2/open-math-agents).
-- Outline.
--   Dimension d >= 2: no function satisfies the hypotheses. With p the gradient of f:
--   (1) the Hessian condition and convexity give, for all x, y,
--         |p y - p x| * |y - x| <= K * <p y - p x, y - x>            (angle condition);
--   (2) minimisers of f + c |x|^2 with c -> 0 give points going to infinity where p -> 0, and a
--       limit direction w with  |p z| <= K * <-p z, w>  for all z   (call this A(w));
--   (3) if A(v) holds and v' is a unit vector with |v' - v| <= 1/(2K), then f decreases along every
--       ray in direction v', so p -> 0 along it (f is bounded below), and the angle condition
--       gives A(v');
--   (4) walking along a half great circle from w to -w gives A(-w), and A(w) with A(-w) forces
--       p = 0, a contradiction.
--   Dimension d = 1: the derivative has constant sign, the iterates are strictly monotone and
--   unbounded, so the normalised iterates are eventually constant.

open OMA.S_mo_282934
open scoped RealInnerProductSpace ContDiff Topology
open Filter

namespace OMA.Aux

section Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The data used by the core argument. -/
structure Setup (f : E → ℝ) (p : E → E) (K : ℝ) : Prop where
  hK : 1 ≤ K
  cont : Continuous p
  deriv : ∀ x v : E, ∀ s : ℝ, HasDerivAt (fun t : ℝ => f (x + t • v)) ⟪p (x + s • v), v⟫ s
  angle : ∀ x y : E, ‖p y - p x‖ * ‖y - x‖ ≤ K * ⟪p y - p x, y - x⟫
  nonneg : ∀ x, 0 ≤ f x
  ne : ∀ x, p x ≠ 0

variable {f : E → ℝ} {p : E → E} {K : ℝ}

lemma Setup.K_pos (S : Setup f p K) : 0 < K := lt_of_lt_of_le one_pos S.hK

/-- Along a line, the directional derivative is monotone. -/
lemma Setup.mono_line (S : Setup f p K) (x ν : E) :
    Monotone (fun t : ℝ => ⟪p (x + t • ν), ν⟫) := by
  intro s t hst
  rcases eq_or_lt_of_le hst with h | h
  · rw [h]
  · have h1 := S.angle (x + s • ν) (x + t • ν)
    have e : x + t • ν - (x + s • ν) = (t - s) • ν := by rw [sub_smul]; abel
    rw [e, inner_smul_right, inner_sub_left] at h1
    have h2 : 0 ≤ K * ((t - s) * (⟪p (x + t • ν), ν⟫ - ⟪p (x + s • ν), ν⟫)) :=
      le_trans (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1
    have h3 : 0 ≤ (t - s) * (⟪p (x + t • ν), ν⟫ - ⟪p (x + s • ν), ν⟫) := by
      by_contra hneg
      rw [not_le] at hneg
      nlinarith [S.K_pos]
    have h4 : 0 < t - s := sub_pos.2 h
    show ⟪p (x + s • ν), ν⟫ ≤ ⟪p (x + t • ν), ν⟫
    nlinarith

/-- If `f` decreases along a line at a rate comparable to `‖p‖`, then `p → 0` along it. -/
lemma ray_limit (S : Setup f p K) (x ν : E) (κ : ℝ) (hκ : 0 < κ)
    (h : ∀ t : ℝ, κ * ‖p (x + t • ν)‖ ≤ -⟪p (x + t • ν), ν⟫) :
    Tendsto (fun t : ℝ => p (x + t • ν)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < κ * ε := mul_pos hκ hε
  have hex : ∃ T : ℝ, -(κ * ε) < ⟪p (x + T • ν), ν⟫ := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • ν) + (κ * ε) * t)
        (⟪p (x + t • ν), ν⟫ + (κ * ε) * 1) t := fun t =>
      (S.deriv x ν t).add ((hasDerivAt_id t).const_mul (κ * ε))
    have hanti : Antitone (fun t : ℝ => f (x + t • ν) + (κ * ε) * t) := by
      apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
      intro t
      rw [(hd t).deriv]
      linarith [hcon t]
    have h0 : 0 ≤ f (x + (0 : ℝ) • ν) := S.nonneg _
    have hT : (0 : ℝ) ≤ (f (x + (0 : ℝ) • ν) + 1) / (κ * ε) := by positivity
    have h1 := hanti hT
    simp only at h1
    have h2 : (κ * ε) * ((f (x + (0 : ℝ) • ν) + 1) / (κ * ε)) = f (x + (0 : ℝ) • ν) + 1 := by
      field_simp
    have h3 := S.nonneg (x + ((f (x + (0 : ℝ) • ν) + 1) / (κ * ε)) • ν)
    linarith
  obtain ⟨T, hT⟩ := hex
  refine ⟨T, fun t ht => ?_⟩
  have hmono := S.mono_line x ν ht
  simp only at hmono
  have h1 := h t
  rw [dist_zero_right]
  have h2 : κ * ‖p (x + t • ν)‖ < κ * ε := by linarith
  exact lt_of_mul_lt_mul_left h2 hκ.le

/-- If `p → 0` along a ray in the unit direction `ν`, then every gradient lies in the cone
around `-ν`. -/
lemma limit_step (S : Setup f p K) (x ν : E) (hν : ‖ν‖ = 1)
    (h : Tendsto (fun t : ℝ => p (x + t • ν)) atTop (𝓝 0)) :
    ∀ z, ‖p z‖ ≤ K * ⟪-p z, ν⟫ := by
  intro z
  have key : ∀ᶠ t : ℝ in atTop,
      ‖p (x + t • ν) - p z‖ * ‖ν + t⁻¹ • (x - z)‖
        ≤ K * ⟪p (x + t • ν) - p z, ν + t⁻¹ • (x - z)⟫ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1 := S.angle z (x + t • ν)
    have e : x + t • ν - z = t • (ν + t⁻¹ • (x - z)) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]; abel
    rw [e, norm_smul, inner_smul_right, Real.norm_of_nonneg ht.le] at h1
    have h2 : t * (‖p (x + t • ν) - p z‖ * ‖ν + t⁻¹ • (x - z)‖)
        ≤ t * (K * ⟪p (x + t • ν) - p z, ν + t⁻¹ • (x - z)⟫) := by linarith
    exact le_of_mul_le_mul_left h2 ht
  have hw : Tendsto (fun t : ℝ => ν + t⁻¹ • (x - z)) atTop (𝓝 (ν + (0 : ℝ) • (x - z))) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.smul_const (x - z))
  have hq : Tendsto (fun t : ℝ => p (x + t • ν) - p z) atTop (𝓝 (0 - p z)) :=
    h.sub tendsto_const_nhds
  have hL := hq.norm.mul hw.norm
  have hR : Tendsto (fun t : ℝ => K * ⟪p (x + t • ν) - p z, ν + t⁻¹ • (x - z)⟫) atTop
      (𝓝 (K * ⟪0 - p z, ν + (0 : ℝ) • (x - z)⟫)) :=
    ((continuous_inner.tendsto (0 - p z, ν + (0 : ℝ) • (x - z))).comp
      (hq.prodMk_nhds hw)).const_mul K
  have := le_of_tendsto_of_tendsto hL hR key
  simpa [hν] using this

/-- Propagation: the cone property moves to nearby unit directions. -/
lemma propagate (S : Setup f p K) (ν ν' : E) (hν' : ‖ν'‖ = 1)
    (hA : ∀ z, ‖p z‖ ≤ K * ⟪-p z, ν⟫) (hd : ‖ν' - ν‖ ≤ 1 / (2 * K)) :
    ∀ z, ‖p z‖ ≤ K * ⟪-p z, ν'⟫ := by
  have hK0 : 0 < K := S.K_pos
  apply limit_step S 0 ν' hν'
  apply ray_limit S 0 ν' (1 / (2 * K)) (by positivity)
  intro t
  have h1 := hA (0 + t • ν')
  have h2 : ⟪p (0 + t • ν'), ν' - ν⟫ ≤ ‖p (0 + t • ν')‖ * ‖ν' - ν‖ := real_inner_le_norm _ _
  have e : -⟪p (0 + t • ν'), ν'⟫ = ⟪-p (0 + t • ν'), ν⟫ - ⟪p (0 + t • ν'), ν' - ν⟫ := by
    rw [inner_neg_left, inner_sub_right]; ring
  rw [e]
  have h3 : ‖p (0 + t • ν')‖ * ‖ν' - ν‖ ≤ ‖p (0 + t • ν')‖ * (1 / (2 * K)) :=
    mul_le_mul_of_nonneg_left hd (norm_nonneg _)
  have h4 : ‖p (0 + t • ν')‖ / K ≤ ⟪-p (0 + t • ν'), ν⟫ := by
    rw [div_le_iff₀ hK0]; linarith
  have h5 : 1 / (2 * K) * ‖p (0 + t • ν')‖
      = ‖p (0 + t • ν')‖ / K - ‖p (0 + t • ν')‖ * (1 / (2 * K)) := by
    field_simp; ring
  linarith

lemma norm_comb (e0 w : E) (he0 : ‖e0‖ = 1) (hw : ‖w‖ = 1) (he0w : ⟪e0, w⟫ = 0) (a b : ℝ) :
    ‖a • e0 + b • w‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    he0, hw, he0w]
  simp [sq_abs]

/-- Walking along a half great circle from `e0` to `-e0` gives a contradiction. -/
lemma walk (S : Setup f p K) (e0 w : E) (he0 : ‖e0‖ = 1) (hw : ‖w‖ = 1) (he0w : ⟪e0, w⟫ = 0)
    (hA : ∀ z, ‖p z‖ ≤ K * ⟪-p z, e0⟫) : False := by
  have hK0 : 0 < K := S.K_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi * K)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hθ0 : 0 ≤ Real.pi / N := by positivity
  have hθ : Real.pi / N ≤ 1 / (2 * K) := by
    rw [div_le_div_iff₀ hNpos (by positivity)]
    nlinarith
  have hnorm : ∀ k : ℕ, ‖Real.cos (k * (Real.pi / N)) • e0 + Real.sin (k * (Real.pi / N)) • w‖ = 1 := by
    intro k
    have h := norm_comb e0 w he0 hw he0w (Real.cos (k * (Real.pi / N))) (Real.sin (k * (Real.pi / N)))
    rw [Real.cos_sq_add_sin_sq] at h
    rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_one]
  have hstep : ∀ k : ℕ,
      ‖(Real.cos ((k + 1 : ℕ) * (Real.pi / N)) • e0 + Real.sin ((k + 1 : ℕ) * (Real.pi / N)) • w)
        - (Real.cos (k * (Real.pi / N)) • e0 + Real.sin (k * (Real.pi / N)) • w)‖ ≤ 1 / (2 * K) := by
    intro k
    set a' : ℝ := (k + 1 : ℕ) * (Real.pi / N) with ha'
    set a : ℝ := k * (Real.pi / N) with ha
    have e : (Real.cos a' • e0 + Real.sin a' • w) - (Real.cos a • e0 + Real.sin a • w)
        = (Real.cos a' - Real.cos a) • e0 + (Real.sin a' - Real.sin a) • w := by
      rw [sub_smul, sub_smul]; abel
    have hdiff : a' - a = Real.pi / N := by rw [ha', ha]; push_cast; ring
    have h := norm_comb e0 w he0 hw he0w (Real.cos a' - Real.cos a) (Real.sin a' - Real.sin a)
    have hcos : (Real.cos a' - Real.cos a) ^ 2 + (Real.sin a' - Real.sin a) ^ 2
        = 2 - 2 * Real.cos (Real.pi / N) := by
      rw [← hdiff, Real.cos_sub]
      linear_combination Real.cos_sq_add_sin_sq a' + Real.cos_sq_add_sin_sq a
    have hb : 1 - (Real.pi / N) ^ 2 / 2 ≤ Real.cos (Real.pi / N) := Real.one_sub_sq_div_two_le_cos
    rw [e]
    have hsq : ‖(Real.cos a' - Real.cos a) • e0 + (Real.sin a' - Real.sin a) • w‖ ^ 2
        ≤ (Real.pi / N) ^ 2 := by rw [h, hcos]; linarith
    have hle : ‖(Real.cos a' - Real.cos a) • e0 + (Real.sin a' - Real.sin a) • w‖ ≤ Real.pi / N := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [norm_nonneg ((Real.cos a' - Real.cos a) • e0 + (Real.sin a' - Real.sin a) • w)]
    exact le_trans hle hθ
  have hall : ∀ k : ℕ, ∀ z,
      ‖p z‖ ≤ K * ⟪-p z, Real.cos (k * (Real.pi / N)) • e0 + Real.sin (k * (Real.pi / N)) • w⟫ := by
    intro k
    induction k with
    | zero => simpa using hA
    | succ k ih => exact propagate S _ _ (hnorm (k + 1)) ih (hstep k)
  have h1 := hA 0
  have h2 := hall N 0
  have hNθ : (N : ℝ) * (Real.pi / N) = Real.pi := by field_simp
  rw [hNθ, Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul, inner_neg_right] at h2
  have h3 : ‖p 0‖ ≤ 0 := by nlinarith
  exact S.ne 0 (norm_le_zero_iff.1 h3)

/-- A minimiser of `f + c ‖x‖²` exists; there the gradient is `-(2c) x`. -/
lemma exists_reg_min [ProperSpace E] (S : Setup f p K) (hfc : Continuous f) (c : ℝ) (hc : 0 < c) :
    ∃ x : E, p x = -((2 * c) • x) ∧ c * ‖x‖ ^ 2 ≤ f 0 := by
  have hFc : Continuous (fun x : E => f x + c * ‖x‖ ^ 2) :=
    hfc.add (continuous_const.mul (continuous_norm.pow 2))
  have hlim : Tendsto (fun x : E => f x + c * ‖x‖ ^ 2) (cocompact E) atTop := by
    have h1 : Tendsto (fun x : E => c * ‖x‖ ^ 2) (cocompact E) atTop :=
      Tendsto.const_mul_atTop hc
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
    exact tendsto_atTop_mono (fun x => le_add_of_nonneg_left (S.nonneg x)) h1
  obtain ⟨x, hx⟩ := hFc.exists_forall_le hlim
  refine ⟨x, ?_, ?_⟩
  · have hd : HasDerivAt (fun t : ℝ => f (x + t • (p x + (2 * c) • x))
          + c * ‖x + t • (p x + (2 * c) • x)‖ ^ 2)
        (⟪p (x + (0 : ℝ) • (p x + (2 * c) • x)), p x + (2 * c) • x⟫
          + c * (2 * ⟪x + (0 : ℝ) • (p x + (2 * c) • x), p x + (2 * c) • x⟫)) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => x + t • (p x + (2 * c) • x)) (p x + (2 * c) • x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (p x + (2 * c) • x)).const_add x
      exact (S.deriv x _ 0).add ((h2.norm_sq).const_mul c)
    have hmin : IsLocalMin (fun t : ℝ => f (x + t • (p x + (2 * c) • x))
        + c * ‖x + t • (p x + (2 * c) • x)‖ ^ 2) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      simpa using hx (x + t • (p x + (2 * c) • x))
    have h0 := hmin.hasDerivAt_eq_zero hd
    simp only [zero_smul, add_zero] at h0
    have hv : ⟪p x + (2 * c) • x, p x + (2 * c) • x⟫ = 0 := by
      rw [inner_add_left, real_inner_smul_left]
      linear_combination h0
    have hz : p x + (2 * c) • x = 0 := inner_self_eq_zero.1 hv
    exact eq_neg_of_add_eq_zero_left hz
  · have h := hx 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at h
    linarith [S.nonneg x]

/-- There is a unit direction `e0` such that every gradient lies in the cone around `-e0`. -/
lemma initial_direction [FiniteDimensional ℝ E] (S : Setup f p K) (hfc : Continuous f) :
    ∃ e0 : E, ‖e0‖ = 1 ∧ ∀ z, ‖p z‖ ≤ K * ⟪-p z, e0⟫ := by
  have hex : ∀ n : ℕ, ∃ x : E, p x = -((2 * (1 / ((n : ℝ) + 1))) • x)
      ∧ (1 / ((n : ℝ) + 1)) * ‖x‖ ^ 2 ≤ f 0 :=
    fun n => exists_reg_min S hfc _ (by positivity)
  choose x hx1 hx2 using hex
  have hxne : ∀ n, x n ≠ 0 := by
    intro n h0
    apply S.ne (x n)
    rw [hx1 n, h0, smul_zero, neg_zero]
  have hbound : ∀ n : ℕ, ‖p (x n)‖ ^ 2 ≤ 4 * f 0 * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hc : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [hx1 n, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (1 / ((n : ℝ) + 1)))]
    nlinarith [mul_nonneg hc.le (sub_nonneg.2 (hx2 n)), sq_nonneg ‖x n‖]
  have hp0 : Tendsto (fun n => ‖p (x n)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.sqrt (4 * f 0 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ => 4 * f 0 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (4 * f 0 * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
      rw [mul_zero] at h2
      have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
      rw [Real.sqrt_zero] at h3
      exact h3
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h1
    calc ‖p (x n)‖ = Real.sqrt (‖p (x n)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (4 * f 0 * (1 / ((n : ℝ) + 1))) := Real.sqrt_le_sqrt (hbound n)
  have hp0' : Tendsto (fun n => p (x n)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hp0
  have hxinf : Tendsto (fun n => ‖x n‖) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : E) (max b 0)).exists_isMinOn
      ⟨0, by simp⟩ (S.cont.norm.continuousOn)
    have hmu : 0 < ‖p y‖ := norm_pos_iff.2 (S.ne y)
    filter_upwards [hp0.eventually (Iio_mem_nhds hmu)] with n hn
    by_contra hcon
    rw [not_le] at hcon
    have hmem : x n ∈ Metric.closedBall (0 : E) (max b 0) := by
      rw [mem_closedBall_zero_iff]; exact le_trans hcon.le (le_max_left _ _)
    have h3 : ‖p y‖ ≤ ‖p (x n)‖ := isMinOn_iff.1 hy _ hmem
    exact absurd (Set.mem_Iio.1 hn) (not_lt.2 h3)
  have hu : ∀ n, ‖x n‖⁻¹ • x n ∈ Metric.sphere (0 : E) 1 := by
    intro n
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hxne n))]
  obtain ⟨e0, he0, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hu
  refine ⟨e0, mem_sphere_zero_iff_norm.1 he0, fun z => ?_⟩
  have key : ∀ n, ‖p (x n) - p z‖ * ‖‖x n‖⁻¹ • x n - ‖x n‖⁻¹ • z‖
      ≤ K * ⟪p (x n) - p z, ‖x n‖⁻¹ • x n - ‖x n‖⁻¹ • z⟫ := by
    intro n
    have hpos : 0 < ‖x n‖ := norm_pos_iff.2 (hxne n)
    have h1 := S.angle z (x n)
    have e : x n - z = ‖x n‖ • (‖x n‖⁻¹ • x n - ‖x n‖⁻¹ • z) := by
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, one_smul]
    rw [e, norm_smul, inner_smul_right, norm_norm] at h1
    have h2 : ‖x n‖ * (‖p (x n) - p z‖ * ‖‖x n‖⁻¹ • x n - ‖x n‖⁻¹ • z‖)
        ≤ ‖x n‖ * (K * ⟪p (x n) - p z, ‖x n‖⁻¹ • x n - ‖x n‖⁻¹ • z⟫) := by linarith
    exact le_of_mul_le_mul_left h2 hpos
  have hq : Tendsto (fun n => p (x (φ n)) - p z) atTop (𝓝 (0 - p z)) :=
    (hp0'.comp hφ.tendsto_atTop).sub tendsto_const_nhds
  have hinv : Tendsto (fun n => ‖x (φ n)‖⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hxinf.comp hφ.tendsto_atTop)
  have hw : Tendsto (fun n => ‖x (φ n)‖⁻¹ • x (φ n) - ‖x (φ n)‖⁻¹ • z) atTop
      (𝓝 (e0 - (0 : ℝ) • z)) :=
    hlim.sub (hinv.smul_const z)
  have hL := hq.norm.mul hw.norm
  have hR : Tendsto (fun n => K * ⟪p (x (φ n)) - p z, ‖x (φ n)‖⁻¹ • x (φ n) - ‖x (φ n)‖⁻¹ • z⟫)
      atTop (𝓝 (K * ⟪0 - p z, e0 - (0 : ℝ) • z⟫)) :=
    ((continuous_inner.tendsto (0 - p z, e0 - (0 : ℝ) • z)).comp (hq.prodMk_nhds hw)).const_mul K
  have := le_of_tendsto_of_tendsto' hL hR (fun n => key (φ n))
  simpa [mem_sphere_zero_iff_norm.1 he0] using this

lemma exists_unit_orth (e0 w0 w1 : E) (h0 : ‖w0‖ = 1) (h1 : ‖w1‖ = 1) (h01 : ⟪w0, w1⟫ = 0) :
    ∃ w : E, ‖w‖ = 1 ∧ ⟪e0, w⟫ = 0 := by
  by_cases h : ⟪e0, w0⟫ = 0
  · exact ⟨w0, h0, h⟩
  · have hn : ‖⟪e0, w1⟫ • w0 + (-⟪e0, w0⟫) • w1‖ ^ 2 = ⟪e0, w1⟫ ^ 2 + (-⟪e0, w0⟫) ^ 2 :=
      norm_comb w0 w1 h0 h1 h01 _ _
    have hne : ⟪e0, w1⟫ • w0 + (-⟪e0, w0⟫) • w1 ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hn
      have h' : 0 < ⟪e0, w0⟫ ^ 2 := by positivity
      nlinarith [sq_nonneg ⟪e0, w1⟫]
    refine ⟨‖⟪e0, w1⟫ • w0 + (-⟪e0, w0⟫) • w1‖⁻¹ • (⟪e0, w1⟫ • w0 + (-⟪e0, w0⟫) • w1), ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
    · rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right]
      ring

/-- In a space with two orthonormal vectors, no such `f` exists. -/
lemma core_false [FiniteDimensional ℝ E] (S : Setup f p K) (hfc : Continuous f)
    (w0 w1 : E) (h0 : ‖w0‖ = 1) (h1 : ‖w1‖ = 1) (h01 : ⟪w0, w1⟫ = 0) : False := by
  obtain ⟨e0, he0, hA⟩ := initial_direction S hfc
  obtain ⟨w, hw, hew⟩ := exists_unit_orth e0 w0 w1 h0 h1 h01
  exact walk S e0 w he0 hw hew hA

end Core

section Calc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ}

lemma hasDerivAt_line (x v : E) (s : ℝ) : HasDerivAt (fun t : ℝ => x + t • v) v s := by
  simpa using ((hasDerivAt_id s).smul_const v).const_add x

lemma f_differentiable (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f := hf.differentiable (by simp)

lemma contDiff_two (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.2 le_top)

lemma fderiv_differentiable (hf : ContDiff ℝ ∞ f) : Differentiable ℝ (fderiv ℝ f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_two hf).fderiv_right (by norm_num)
  exact h1.differentiable one_ne_zero

lemma grad_differentiable (hf : ContDiff ℝ ∞ f) : Differentiable ℝ (gradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiable.comp
    (fderiv_differentiable hf)

lemma inner_hess (x u v : E) :
    ⟪fderiv ℝ (gradient f) x u, v⟫ = fderiv ℝ (fderiv ℝ f) x u v := by
  have hL : gradient f = (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv ∘ fderiv ℝ f :=
    rfl
  rw [hL, ContinuousLinearEquiv.comp_fderiv]
  exact InnerProductSpace.toDual_symm_apply

lemma hess_symm (hf : ContDiff ℝ ∞ f) (x u v : E) :
    ⟪fderiv ℝ (gradient f) x u, v⟫ = ⟪fderiv ℝ (gradient f) x v, u⟫ := by
  rw [inner_hess, inner_hess]
  exact ((contDiff_two hf).contDiffAt.isSymmSndFDerivAt (by simp)) u v

lemma line_deriv (hf : ContDiff ℝ ∞ f) (x v : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) ⟪gradient f (x + s • v), v⟫ s := by
  have h1 : HasFDerivAt f (fderiv ℝ f (x + s • v)) (x + s • v) :=
    (f_differentiable hf _).hasFDerivAt
  have h3 := h1.comp_hasDerivAt s (hasDerivAt_line x v s)
  rw [inner_gradient_left]
  exact h3

lemma line_deriv_grad (hf : ContDiff ℝ ∞ f) (x v w : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ⟪gradient f (x + t • v), w⟫)
      ⟪fderiv ℝ (gradient f) (x + s • v) v, w⟫ s := by
  have h1 : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) (x + s • v)) (x + s • v) :=
    (grad_differentiable hf _).hasFDerivAt
  have h3 := h1.comp_hasDerivAt s (hasDerivAt_line x v s)
  have h4 := HasDerivAt.inner ℝ h3 (hasDerivAt_const s w)
  simpa using h4

/-- Convexity gives a positive semidefinite Hessian. -/
lemma hess_nonneg (hf : ContDiff ℝ ∞ f) (hconv : ConvexOn ℝ Set.univ f) (x u : E) :
    0 ≤ ⟪fderiv ℝ (gradient f) x u, u⟫ := by
  have hg : ConvexOn ℝ Set.univ (fun t : ℝ => f (x + t • u)) := by
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
    have e : x + (s • a + t • b) • u = s • (x + a • u) + t • (x + b • u) := by
      have hx : x = s • x + t • x := by rw [← add_smul, hst, one_smul]
      simp only [smul_eq_mul, smul_add, smul_smul, add_smul]
      nth_rewrite 1 [hx]
      abel
    show f (x + (s • a + t • b) • u) ≤ s • f (x + a • u) + t • f (x + b • u)
    rw [e]
    exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst
  have hder : deriv (fun t : ℝ => f (x + t • u)) = fun t : ℝ => ⟪gradient f (x + t • u), u⟫ :=
    funext fun t => (line_deriv hf x u t).deriv
  have hmono : Monotone (fun t : ℝ => ⟪gradient f (x + t • u), u⟫) := by
    have := hg.monotoneOn_deriv (fun t _ => (line_deriv hf x u t).differentiableAt)
    rw [hder] at this
    exact fun a b hab => this (Set.mem_univ a) (Set.mem_univ b) hab
  have h0 := (line_deriv_grad hf x u u 0).deriv
  have h1 : 0 ≤ deriv (fun t : ℝ => ⟪gradient f (x + t • u), u⟫) 0 := hmono.deriv_nonneg
  rw [h0] at h1
  simpa using h1

/-- Cauchy-Schwarz for the Hessian form. -/
lemma hess_cs (hf : ContDiff ℝ ∞ f) (hconv : ConvexOn ℝ Set.univ f) (x a b : E) :
    ⟪fderiv ℝ (gradient f) x a, b⟫ ^ 2
      ≤ ⟪fderiv ℝ (gradient f) x a, a⟫ * ⟪fderiv ℝ (gradient f) x b, b⟫ := by
  have hq : ∀ t : ℝ, 0 ≤ ⟪fderiv ℝ (gradient f) x b, b⟫ * (t * t)
      + (2 * ⟪fderiv ℝ (gradient f) x a, b⟫) * t + ⟪fderiv ℝ (gradient f) x a, a⟫ := by
    intro t
    have h := hess_nonneg hf hconv x (a + t • b)
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, hess_symm hf x b a] at h
    simp only [conj_trivial] at h
    linarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith

/-- The pointwise consequence of the eigenvalue-ratio bound. -/
lemma hess_pointwise (hf : ContDiff ℝ ∞ f) (hconv : ConvexOn ℝ Set.univ f) {K : ℝ} (hK : 1 ≤ K)
    (hH : ∀ x u v : E, ‖v‖ ^ 2 * ⟪fderiv ℝ (gradient f) x u, u⟫
      ≤ K * ‖u‖ ^ 2 * ⟪fderiv ℝ (gradient f) x v, v⟫) (x v : E) :
    ‖fderiv ℝ (gradient f) x v‖ * ‖v‖ ≤ K * ⟪fderiv ℝ (gradient f) x v, v⟫ := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have ha : 0 ≤ ⟪fderiv ℝ (gradient f) x v, v⟫ := hess_nonneg hf hconv x v
  by_cases hn : fderiv ℝ (gradient f) x v = 0
  · rw [hn]; simp
  · have hnpos : 0 < ‖fderiv ℝ (gradient f) x v‖ := norm_pos_iff.2 hn
    have hcs := hess_cs hf hconv x v (fderiv ℝ (gradient f) x v)
    rw [real_inner_self_eq_norm_sq] at hcs
    have h2 := hH x (fderiv ℝ (gradient f) x v) v
    have hc : 0 ≤ ⟪fderiv ℝ (gradient f) x (fderiv ℝ (gradient f) x v), fderiv ℝ (gradient f) x v⟫ :=
      hess_nonneg hf hconv x _
    have h3 : ‖fderiv ℝ (gradient f) x v‖ ^ 2 * (‖fderiv ℝ (gradient f) x v‖ ^ 2 * ‖v‖ ^ 2)
        ≤ ‖fderiv ℝ (gradient f) x v‖ ^ 2 * (K * ⟪fderiv ℝ (gradient f) x v, v⟫ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_right hcs (sq_nonneg ‖v‖)]
    have h4 : ‖fderiv ℝ (gradient f) x v‖ ^ 2 * ‖v‖ ^ 2 ≤ K * ⟪fderiv ℝ (gradient f) x v, v⟫ ^ 2 :=
      le_of_mul_le_mul_left h3 (by positivity)
    by_contra hcon
    rw [not_le] at hcon
    have h5 := mul_self_lt_mul_self (mul_nonneg hK0.le ha) hcon
    nlinarith [mul_nonneg (mul_nonneg hK0.le (sub_nonneg.2 hK))
      (sq_nonneg ⟪fderiv ℝ (gradient f) x v, v⟫)]

/-- The integrated form: the gradient is monotone with a uniformly bounded angle. -/
lemma grad_angle (hf : ContDiff ℝ ∞ f) (hconv : ConvexOn ℝ Set.univ f) {K : ℝ} (hK : 1 ≤ K)
    (hH : ∀ x u v : E, ‖v‖ ^ 2 * ⟪fderiv ℝ (gradient f) x u, u⟫
      ≤ K * ‖u‖ ^ 2 * ⟪fderiv ℝ (gradient f) x v, v⟫) (x y : E) :
    ‖gradient f y - gradient f x‖ * ‖y - x‖ ≤ K * ⟪gradient f y - gradient f x, y - x⟫ := by
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => K * ‖gradient f y - gradient f x‖ * ⟪gradient f (x + t • (y - x)), y - x⟫
        - ‖y - x‖ * ⟪gradient f (x + t • (y - x)), gradient f y - gradient f x⟫)
      (K * ‖gradient f y - gradient f x‖
          * ⟪fderiv ℝ (gradient f) (x + t • (y - x)) (y - x), y - x⟫
        - ‖y - x‖ * ⟪fderiv ℝ (gradient f) (x + t • (y - x)) (y - x),
            gradient f y - gradient f x⟫) t := fun t =>
    ((line_deriv_grad hf x (y - x) (y - x) t).const_mul _).sub
      ((line_deriv_grad hf x (y - x) (gradient f y - gradient f x) t).const_mul _)
  have hmono := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) (fun t => by
    rw [(hd t).deriv]
    have h1 := hess_pointwise hf hconv hK hH (x + t • (y - x)) (y - x)
    have h2 : ⟪fderiv ℝ (gradient f) (x + t • (y - x)) (y - x), gradient f y - gradient f x⟫
        ≤ ‖fderiv ℝ (gradient f) (x + t • (y - x)) (y - x)‖ * ‖gradient f y - gradient f x‖ :=
      real_inner_le_norm _ _
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (gradient f y - gradient f x)),
      mul_le_mul_of_nonneg_left h2 (norm_nonneg (y - x))])
  have h01 := hmono (zero_le_one : (0 : ℝ) ≤ 1)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h01
  have key : ‖y - x‖ * ‖gradient f y - gradient f x‖ ^ 2
      ≤ K * ‖gradient f y - gradient f x‖ * ⟪gradient f y - gradient f x, y - x⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_left]
    nlinarith [h01]
  by_cases hD : gradient f y - gradient f x = 0
  · rw [hD]; simp
  · have hpos : 0 < ‖gradient f y - gradient f x‖ := norm_pos_iff.2 hD
    have h2 : ‖gradient f y - gradient f x‖ * (‖gradient f y - gradient f x‖ * ‖y - x‖)
        ≤ ‖gradient f y - gradient f x‖ * (K * ⟪gradient f y - gradient f x, y - x⟫) := by
      nlinarith
    exact le_of_mul_le_mul_left h2 hpos

/-- The hypotheses of the problem give the data of the core argument. -/
lemma setup_of_hyp (hf : ContDiff ℝ ∞ f) (hconv : ConvexOn ℝ Set.univ f) (hnn : ∀ x, 0 ≤ f x)
    (hgrad : ∀ x, gradient f x ≠ 0) {K : ℝ} (hK : 1 ≤ K)
    (hH : ∀ x u v : E, ‖v‖ ^ 2 * ⟪fderiv ℝ (gradient f) x u, u⟫
      ≤ K * ‖u‖ ^ 2 * ⟪fderiv ℝ (gradient f) x v, v⟫) : Setup f (gradient f) K :=
  ⟨hK, (grad_differentiable hf).continuous, fun x v s => line_deriv hf x v s,
    fun x y => grad_angle hf hconv hK hH x y, hnn, hgrad⟩

end Calc

section DimOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dimension one: a nonvanishing continuous field on a line pushes the iterates to infinity in a
fixed direction. -/
lemma dim_one_abstract (p : E → E) (hp : Continuous p) (hne : ∀ x, p x ≠ 0) (e : E)
    (he : ‖e‖ = 1) (hrep : ∀ v : E, v = ⟪e, v⟫ • e) (η : ℝ) (hη : 0 < η) (X : ℕ → E)
    (hX : ∀ n, X (n + 1) = X n - η • p (X n)) :
    ∃ u : E, ‖u‖ = 1 ∧ Tendsto (fun n => (‖X n‖)⁻¹ • X n) atTop (𝓝 u) := by
  have hpc : Continuous (fun x : E => ⟪e, p x⟫) := continuous_const.inner hp
  have hpne : ∀ x, ⟪e, p x⟫ ≠ 0 := by
    intro x h0
    apply hne x
    rw [hrep (p x), h0, zero_smul]
  have hsign : ∀ x y : E, 0 < ⟪e, p x⟫ → 0 < ⟪e, p y⟫ := by
    intro x y hx
    by_contra hy
    rw [not_lt] at hy
    have hy' : ⟪e, p y⟫ < 0 := lt_of_le_of_ne hy (hpne y)
    have hsub := intermediate_value_univ y x hpc
    obtain ⟨z, hz⟩ := hsub (Set.mem_Icc.2 ⟨hy'.le, hx.le⟩)
    exact hpne z hz
  obtain ⟨σ, hσ, hmove⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x, 0 < σ * (-⟪e, p x⟫) := by
    by_cases h0 : 0 < ⟪e, p (X 0)⟫
    · refine ⟨-1, Or.inr rfl, fun x => ?_⟩
      have := hsign (X 0) x h0
      linarith
    · refine ⟨1, Or.inl rfl, fun x => ?_⟩
      have hx : ¬ 0 < ⟪e, p x⟫ := fun hx => h0 (hsign x (X 0) hx)
      rw [not_lt] at hx
      have := lt_of_le_of_ne hx (hpne x)
      linarith
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hstep : ∀ n, σ * ⟪e, X (n + 1)⟫ = σ * ⟪e, X n⟫ + η * (σ * (-⟪e, p (X n)⟫)) := by
    intro n
    rw [hX n, inner_sub_right, inner_smul_right]
    ring
  have hmono : Monotone (fun n => σ * ⟪e, X n⟫) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hstep n]
    linarith [mul_pos hη (hmove (X n))]
  have hXrep : ∀ n, X n = (σ * (σ * ⟪e, X n⟫)) • e := by
    intro n
    rw [← mul_assoc, hσσ, one_mul]
    exact hrep (X n)
  rcases tendsto_atTop_of_monotone hmono with hinf | ⟨l, hl⟩
  · refine ⟨σ • e, ?_, ?_⟩
    · rw [norm_smul, he, mul_one]
      rcases hσ with h | h <;> rw [h] <;> simp
    · apply tendsto_const_nhds.congr'
      filter_upwards [hinf.eventually_gt_atTop 0] with n hn
      have hnorm : ‖X n‖ = σ * ⟪e, X n⟫ := by
        have h1 : ‖X n‖ = ‖(σ * (σ * ⟪e, X n⟫)) • e‖ := congrArg norm (hXrep n)
        rw [h1, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hn]
        rcases hσ with h | h <;> rw [h] <;> simp
      have hs0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
      have ha0 : ⟪e, X n⟫ ≠ 0 := fun h0 => hn.ne' (by rw [h0, mul_zero])
      have hsc : (σ * ⟪e, X n⟫)⁻¹ * (σ * (σ * ⟪e, X n⟫)) = σ := by
        field_simp
      rw [hnorm]
      nth_rewrite 2 [hXrep n]
      rw [smul_smul, hsc]
  · exfalso
    have hl1 : Tendsto (fun n => σ * ⟪e, X (n + 1)⟫) atTop (𝓝 l) :=
      hl.comp (tendsto_add_atTop_nat 1)
    have hpi : ∀ n, ⟪e, p (X n)⟫ = -σ * (σ * ⟪e, X (n + 1)⟫ - σ * ⟪e, X n⟫) / η := by
      intro n
      rw [hstep n]
      field_simp
      linear_combination (-(η * ⟪e, p (X n)⟫)) * hσσ
    have h1 : Tendsto (fun n => ⟪e, p (X n)⟫) atTop (𝓝 (-σ * (l - l) / η)) := by
      have := ((hl1.sub hl).const_mul (-σ)).div_const η
      exact this.congr (fun n => (hpi n).symm)
    rw [sub_self, mul_zero, zero_div] at h1
    have hXlim : Tendsto X atTop (𝓝 ((σ * l) • e)) := by
      have := (hl.const_mul σ).smul_const e
      exact this.congr (fun n => (hXrep n).symm)
    have h2 : Tendsto (fun n => ⟪e, p (X n)⟫) atTop (𝓝 ⟪e, p ((σ * l) • e)⟫) :=
      (hpc.tendsto _).comp hXlim
    exact hpne _ (tendsto_nhds_unique h2 h1)

end DimOne

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_282934.main := by
  intro d hd f hf hconv hnn hgrad hratio x₀
  rcases Nat.lt_or_ge 1 d with h2 | h1
  · exfalso
    obtain ⟨K, hK, hH⟩ := hratio
    have S := OMA.Aux.setup_of_hyp hf hconv hnn hgrad hK hH
    exact OMA.Aux.core_false S hf.continuous
      (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ))
      (EuclideanSpace.single (⟨1, h2⟩ : Fin d) (1 : ℝ)) (by simp) (by simp)
      (by simp [EuclideanSpace.inner_single_left, Fin.ext_iff])
  · have hd1 : d = 1 := by omega
    subst hd1
    refine ⟨1, one_pos, fun η hη _ => ?_⟩
    refine OMA.Aux.dim_one_abstract (gradient f) (OMA.Aux.grad_differentiable hf).continuous hgrad
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (by simp) (fun v => ?_) η hη _ (fun n => rfl)
    ext i
    fin_cases i
    simp [EuclideanSpace.inner_single_left]

import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1
import Mathlib

/-!
# Structural Reduction of Erdős Problem 114 Step R1.H2.R1.H1 (Uniform Circle Transfer, n ≥ 28)

Follows Teng Zhang (arXiv:2611.12830, Sections 3 and 6, Proposition `prop:uniform-circle-transfer`).
We prove the entire circle-to-line transfer for all degrees `n ≥ 28` in `main` from three
independent Section 3 hypotheses:
- `H1`: Short-arc straightening and curvature transfer (`lem:short-arc-normalization` and
  `lem:curvature256`) for centered monic polynomials of degree `n ≥ 6` with unit critical values
  and small critical-value diameter `4τ / (1 + τ²)` (`0 < τ ≤ 1/1000`).
- `H2`: Möbius mass-averaging identity (`prop:new-mass`) combined with the `k = 1` exterior
  Parseval bound (`lem:exterior-coefficients`, `lem:exterior-parseval`, `eq:affine-inverse`) and
  rescaled line-deficit averaging (`eq:circle-mean-28`).
- `H3`: Universal length-constant beta/gamma gap (`cor:universal-length-bound`, `eq:beta-gap`):
  `U_n ≤ ℓ(∂E₁(X^n - 1)) + 2π - 8 log 2` for all `n ≥ 2`.

All centering, translation invariance of `Erdos114.lemniscateLength`, critical-value diameter
extraction, short-arc disk confinement, Jensen circular-average lower bound (`≥ 1`), concavity
of `g_n`, and every real-analytic inequality for `n ≥ 28` are proved directly in this file.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal

section PolynomialCenteringAndDiameter

private lemma derivative_ne_zero_of_monic_pos {p : ℂ[X]} (hp : p.Monic) (hpos : 0 < p.natDegree) :
    p.derivative ≠ 0 := by
  intro h0
  have hlc : p.derivative.coeff (p.natDegree - 1) = (p.natDegree : ℂ) := by
    rw [coeff_derivative, show p.natDegree - 1 + 1 = p.natDegree by omega, hp.coeff_natDegree,
      one_mul]
    exact_mod_cast (Nat.sub_add_cancel hpos)
  rw [h0, coeff_zero] at hlc
  exact (Nat.cast_ne_zero.mpr hpos.ne') hlc.symm

private lemma coeff_X_sub_C_pow_pred (c : ℂ) :
    ∀ n : ℕ, 1 ≤ n → ((X - C c) ^ n).coeff (n - 1) = -(n : ℂ) * c := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp
    | succ k =>
      have hm : 1 ≤ k + 1 := by omega
      have hmon : ((X - C c) ^ (k + 1)).Monic := (monic_X_sub_C c).pow (k + 1)
      have hdeg : ((X - C c) ^ (k + 1)).natDegree = k + 1 := by
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      have hlead : ((X - C c) ^ (k + 1)).coeff (k + 1) = 1 := by
        simpa [hdeg] using hmon.coeff_natDegree
      have hih : ((X - C c) ^ (k + 1)).coeff k = -(k + 1 : ℂ) * c := by
        simpa using ih hm
      simp only [Nat.add_sub_cancel]
      rw [pow_succ, mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C, hih, hlead]
      push_cast
      ring

private lemma center_poly_props {n : ℕ} (hn : 2 ≤ n) {q : ℂ[X]}
    (hq : q.Monic) (hdq : q.natDegree = n)
    (hunit : ∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1)
    (hmulti : ∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ p.coeff (n - 1) = 0 ∧
      (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1) ∧
      (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) ∧
      Erdos114.lemniscateLength p = Erdos114.lemniscateLength q := by
  let c₀ : ℂ := q.coeff (n - 1) / (n : ℂ)
  let p : ℂ[X] := q.comp (X - C c₀)
  have hlin_mon : (X - C c₀).Monic := monic_X_sub_C c₀
  have hlin_deg : (X - C c₀).natDegree = 1 := natDegree_X_sub_C c₀
  have hp_mon : p.Monic := hq.comp hlin_mon (by rw [hlin_deg]; norm_num)
  have hp_deg : p.natDegree = n := by
    simp [p, natDegree_comp, hdq, hlin_deg]
  have hp_center : p.coeff (n - 1) = 0 := by
    have hsum : q = (∑ i ∈ Finset.range (n - 1), C (q.coeff i) * X ^ i) +
        C (q.coeff (n - 1)) * X ^ (n - 1) + X ^ n := by
      have h0 := q.as_sum_range_C_mul_X_pow
      rw [hdq, Finset.sum_range_succ, show n = (n - 1) + 1 by omega,
        Finset.sum_range_succ] at h0
      have hqn : q.coeff ((n - 1) + 1) = 1 := by
        rw [show (n - 1) + 1 = n by omega, ← hdq]
        exact hq.coeff_natDegree
      rw [hqn, map_one, one_mul] at h0
      simpa [show (n - 1) + 1 = n by omega] using h0
    have hcomp : p = (∑ i ∈ Finset.range (n - 1), C (q.coeff i) * (X - C c₀) ^ i) +
        C (q.coeff (n - 1)) * (X - C c₀) ^ (n - 1) + (X - C c₀) ^ n := by
      dsimp only [p]
      conv_lhs => rw [hsum]
      simp [add_comp, mul_comp, pow_comp, sum_comp]
    rw [hcomp, coeff_add, coeff_add, finsetSum_coeff]
    have hlow : ∑ i ∈ Finset.range (n - 1), (C (q.coeff i) * (X - C c₀) ^ i).coeff (n - 1) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      apply coeff_eq_zero_of_natDegree_lt
      have h1 : (C (q.coeff i) * (X - C c₀) ^ i).natDegree ≤
          (C (q.coeff i)).natDegree + ((X - C c₀) ^ i).natDegree := natDegree_mul_le
      have h2 : ((X - C c₀) ^ i).natDegree = i := by
        rw [natDegree_pow, hlin_deg, mul_one]
      rw [natDegree_C, zero_add, h2] at h1
      omega
    have hmid : (C (q.coeff (n - 1)) * (X - C c₀) ^ (n - 1)).coeff (n - 1) = q.coeff (n - 1) := by
      rw [coeff_C_mul]
      have hmon' : ((X - C c₀) ^ (n - 1)).Monic := hlin_mon.pow (n - 1)
      have hdeg' : ((X - C c₀) ^ (n - 1)).natDegree = n - 1 := by
        rw [natDegree_pow, hlin_deg, mul_one]
      have hlead' : ((X - C c₀) ^ (n - 1)).coeff (n - 1) = 1 := by
        simpa [hdeg'] using hmon'.coeff_natDegree
      rw [hlead', mul_one]
    have htop : ((X - C c₀) ^ n).coeff (n - 1) = -(n : ℂ) * c₀ :=
      coeff_X_sub_C_pow_pred c₀ n (by omega)
    rw [hlow, hmid, htop, zero_add]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [c₀]
    field_simp [hn_ne]
    ring
  have hderiv : p.derivative = q.derivative.comp (X - C c₀) := by
    dsimp only [p]
    rw [derivative_comp, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  have hcrit_iff : ∀ x : ℂ, p.derivative.IsRoot x ↔ q.derivative.IsRoot (x - c₀) := by
    intro x
    simp [IsRoot, hderiv, eval_comp]
  have heval : ∀ x : ℂ, p.eval x = q.eval (x - c₀) := by
    intro x
    simp [p, eval_comp]
  have hp_unit : ∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1 := by
    intro x hx
    rw [heval]
    exact hunit (x - c₀) ((hcrit_iff x).mp hx)
  have hp_multi : ∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧
      p.eval x ≠ p.eval y := by
    obtain ⟨x, y, hx, hy, hne⟩ := hmulti
    refine ⟨x + c₀, y + c₀, ?_, ?_, ?_⟩
    · rw [hcrit_iff]; simpa using hx
    · rw [hcrit_iff]; simpa using hy
    · rw [heval, heval]; simpa using hne
  have hp_len : Erdos114.lemniscateLength p = Erdos114.lemniscateLength q := by
    have hset : Erdos114.lemniscate p =
        (IsometryEquiv.addRight (-c₀)) ⁻¹' Erdos114.lemniscate q := by
      ext z
      change ‖p.eval z‖ = 1 ↔ ‖q.eval (z + (-c₀))‖ = 1
      rw [heval, sub_eq_add_neg]
    rw [Erdos114.lemniscateLength, Erdos114.lemniscateLength, hset,
      IsometryEquiv.hausdorffMeasure_preimage]
  exact ⟨p, hp_mon, hp_deg, hp_center, hp_unit, hp_multi, hp_len⟩

private lemma exists_max_crit_diam {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdp : p.natDegree = n)
    (hunit : ∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1)
    (hmulti : ∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) :
    ∃ x₁ x₂ : ℂ, p.derivative.IsRoot x₁ ∧ p.derivative.IsRoot x₂ ∧
      0 < ‖p.eval x₁ - p.eval x₂‖ / 2 ∧
      ‖p.eval x₁ - p.eval x₂‖ / 2 ≤ 1 ∧
      ∀ x y : ℂ, p.derivative.IsRoot x → p.derivative.IsRoot y →
        ‖p.eval x - p.eval y‖ ≤ ‖p.eval x₁ - p.eval x₂‖ := by
  classical
  have hdne : p.derivative ≠ 0 := derivative_ne_zero_of_monic_pos hp (hdp ▸ hn)
  let S : Finset ℂ := p.derivative.roots.toFinset
  have hmemS : ∀ x : ℂ, x ∈ S ↔ p.derivative.IsRoot x := by
    intro x
    simp [S, Multiset.mem_toFinset, Polynomial.mem_roots hdne]
  obtain ⟨x₀, y₀, hx₀, hy₀, hne₀⟩ := hmulti
  have hne : (S ×ˢ S).Nonempty := ⟨(x₀, y₀), Finset.mem_product.mpr ⟨(hmemS x₀).mpr hx₀, (hmemS y₀).mpr hy₀⟩⟩
  obtain ⟨⟨x₁, x₂⟩, hmem, hmax⟩ :=
    Finset.exists_max_image (S ×ˢ S) (fun z : ℂ × ℂ => ‖p.eval z.1 - p.eval z.2‖) hne
  have hx₁ : p.derivative.IsRoot x₁ := (hmemS x₁).mp (Finset.mem_product.mp hmem).1
  have hx₂ : p.derivative.IsRoot x₂ := (hmemS x₂).mp (Finset.mem_product.mp hmem).2
  have hle_all : ∀ x y : ℂ, p.derivative.IsRoot x → p.derivative.IsRoot y →
      ‖p.eval x - p.eval y‖ ≤ ‖p.eval x₁ - p.eval x₂‖ := by
    intro x y hx hy
    exact hmax (x, y) (Finset.mem_product.mpr ⟨(hmemS x).mpr hx, (hmemS y).mpr hy⟩)
  have hpos : 0 < ‖p.eval x₁ - p.eval x₂‖ / 2 := by
    have h0 : 0 < ‖p.eval x₀ - p.eval y₀‖ := norm_sub_pos_iff.mpr hne₀
    have h1 : ‖p.eval x₀ - p.eval y₀‖ ≤ ‖p.eval x₁ - p.eval x₂‖ := hle_all x₀ y₀ hx₀ hy₀
    linarith
  have hle1 : ‖p.eval x₁ - p.eval x₂‖ / 2 ≤ 1 := by
    have htri : ‖p.eval x₁ - p.eval x₂‖ ≤ ‖p.eval x₁‖ + ‖p.eval x₂‖ := norm_sub_le _ _
    rw [hunit x₁ hx₁, hunit x₂ hx₂] at htri
    linarith
  exact ⟨x₁, x₂, hx₁, hx₂, hpos, hle1, hle_all⟩

private lemma unit_arc_rotated_bound {r δ : ℝ} {w₁ w₂ z : ℂ}
    (hr0 : 0 < r) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hrsq : r ^ 2 = 1 - δ ^ 2)
    (hw₁_re : w₁.re = r) (hw₂_re : w₂.re = r)
    (hw₁_im_sq : w₁.im ^ 2 = δ ^ 2) (hw₂_im : w₂.im = -w₁.im)
    (hz_norm : ‖z‖ = 1) (hzd1 : ‖z - w₁‖ ≤ 2 * δ) (hzd2 : ‖z - w₂‖ ≤ 2 * δ) :
    ‖z - (r : ℂ)‖ ≤ δ := by
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz_norm, one_pow, Complex.normSq_apply] at this
    nlinarith only [this]
  have habs_w₁_im : |w₁.im| = δ := by
    have h1 : |w₁.im| ^ 2 = δ ^ 2 := by simpa [sq_abs] using hw₁_im_sq
    nlinarith only [h1, abs_nonneg w₁.im, hδ0]
  have hd1_sq : (z.re - r) ^ 2 + (z.im - w₁.im) ^ 2 ≤ 4 * δ ^ 2 := by
    have h1 : ‖z - w₁‖ ^ 2 ≤ (2 * δ) ^ 2 := by nlinarith only [hzd1, norm_nonneg (z - w₁), hδ0]
    have h2 : ‖z - w₁‖ ^ 2 = (z.re - w₁.re) ^ 2 + (z.im - w₁.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    rw [hw₁_re] at h2
    linarith only [h1, h2]
  have hd2_sq : (z.re - r) ^ 2 + (z.im + w₁.im) ^ 2 ≤ 4 * δ ^ 2 := by
    have h1 : ‖z - w₂‖ ^ 2 ≤ (2 * δ) ^ 2 := by nlinarith only [hzd2, norm_nonneg (z - w₂), hδ0]
    have h2 : ‖z - w₂‖ ^ 2 = (z.re - w₂.re) ^ 2 + (z.im - w₂.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    rw [hw₂_re, hw₂_im, sub_neg_eq_add] at h2
    linarith only [h1, h2]
  have hlin1 : 1 - 2 * δ ^ 2 ≤ r * z.re + w₁.im * z.im := by
    nlinarith only [hd1_sq, hz_sq, hrsq, hw₁_im_sq]
  have hlin2 : 1 - 2 * δ ^ 2 ≤ r * z.re - w₁.im * z.im := by
    nlinarith only [hd2_sq, hz_sq, hrsq, hw₁_im_sq]
  have hlin_abs : 1 - 2 * δ ^ 2 ≤ r * z.re - δ * |z.im| := by
    have hprod : |w₁.im * z.im| = δ * |z.im| := by rw [abs_mul, habs_w₁_im]
    rcases le_total 0 (w₁.im * z.im) with hge | hle
    · rw [abs_of_nonneg hge] at hprod; linarith only [hlin2, hprod]
    · rw [abs_of_nonpos hle] at hprod; linarith only [hlin1, hprod]
  have hz_re_ge : r ≤ z.re := by
    by_contra hlt
    push Not at hlt
    by_cases hneg : z.re ≤ 0
    · have h1 : r * z.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0.le hneg
      have h2 : 0 ≤ δ * |z.im| := mul_nonneg hδ0.le (abs_nonneg _)
      nlinarith only [hlin_abs, h1, h2, hδ0, hδhalf]
    · push Not at hneg
      have him_gt : δ < |z.im| := by
        have hsq : δ ^ 2 < |z.im| ^ 2 := by
          rw [sq_abs]
          have hre_lt : z.re ^ 2 < r ^ 2 := by nlinarith only [hneg, hlt]
          linarith only [hz_sq, hrsq, hre_lt]
        nlinarith only [hsq, abs_nonneg z.im, hδ0]
      have h1 : r * z.re < r ^ 2 := by nlinarith only [hr0, hlt]
      have h2 : δ ^ 2 < δ * |z.im| := by nlinarith only [hδ0, him_gt]
      linarith only [hlin_abs, hrsq, h1, h2]
  have hzc_sq : ‖z - (r : ℂ)‖ ^ 2 ≤ δ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    have hrz : r ^ 2 ≤ r * z.re := by nlinarith only [hr0, hz_re_ge]
    nlinarith only [hz_sq, hrsq, hrz]
  nlinarith only [hzc_sq, norm_nonneg (z - (r : ℂ)), hδ0]

private lemma unit_circle_arc_in_disk {v₁ v₂ : ℂ} {δ : ℝ}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (hdist : ‖v₁ - v₂‖ = 2 * δ)
    (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    ‖(v₁ + v₂) / 2‖ = Real.sqrt (1 - δ ^ 2) ∧
    ∀ w : ℂ, ‖w‖ = 1 → ‖w - v₁‖ ≤ 2 * δ → ‖w - v₂‖ ≤ 2 * δ →
      ‖w - (v₁ + v₂) / 2‖ ≤ δ := by
  have hpar : ‖v₁ + v₂‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 = 2 * ‖v₁‖ ^ 2 + 2 * ‖v₂‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have hsum_sq : ‖v₁ + v₂‖ ^ 2 = 4 * (1 - δ ^ 2) := by
    rw [hv₁, hv₂, hdist] at hpar
    nlinarith
  have h1m : 0 < 1 - δ ^ 2 := by nlinarith
  have hc_norm : ‖(v₁ + v₂) / 2‖ = Real.sqrt (1 - δ ^ 2) := by
    have hnn : 0 ≤ ‖(v₁ + v₂) / 2‖ := norm_nonneg _
    rw [← Real.sqrt_sq hnn]
    congr 1
    rw [norm_div, Complex.norm_ofNat, div_pow, hsum_sq]
    ring
  refine ⟨hc_norm, ?_⟩
  set c : ℂ := (v₁ + v₂) / 2 with hc_def
  set r : ℝ := ‖c‖ with hr_def
  have hr_pos : 0 < r := by
    rw [hc_norm]
    exact Real.sqrt_pos.mpr h1m
  have hr_sq : r ^ 2 = 1 - δ ^ 2 := by
    rw [hc_norm, Real.sq_sqrt h1m.le]
  set u : ℂ := c / (r : ℂ) with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      ← hr_def, div_self hr_pos.ne']
  have hu_ne : u ≠ 0 := by
    intro h0; simp [h0] at hu
  have hc_eq : c = u * (r : ℂ) := by
    rw [hu_def]
    have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    field_simp [hne]
  set w₁ : ℂ := u⁻¹ * v₁ with hw₁_def
  set w₂ : ℂ := u⁻¹ * v₂ with hw₂_def
  have hw₁_norm : ‖w₁‖ = 1 := by simp [hw₁_def, hu, hv₁]
  have hw₂_norm : ‖w₂‖ = 1 := by simp [hw₂_def, hu, hv₂]
  have hw_sum : w₁ + w₂ = (2 * r : ℂ) := by
    have hv_sum : v₁ + v₂ = 2 * (u * (r : ℂ)) := by
      rw [← hc_eq, hc_def]; ring
    calc w₁ + w₂ = u⁻¹ * (v₁ + v₂) := by rw [hw₁_def, hw₂_def]; ring
      _ = u⁻¹ * (2 * (u * (r : ℂ))) := by rw [hv_sum]
      _ = (u⁻¹ * u) * (2 * (r : ℂ)) := by ring
      _ = 2 * (r : ℂ) := by rw [inv_mul_cancel₀ hu_ne, one_mul]
  have hre_sum : w₁.re + w₂.re = 2 * r := by
    have := congrArg Complex.re hw_sum
    simpa using this
  have him_sum : w₁.im + w₂.im = 0 := by
    have := congrArg Complex.im hw_sum
    simpa using this
  have hw₁_sq : w₁.re ^ 2 + w₁.im ^ 2 = 1 := by
    have := Complex.sq_norm w₁
    rw [hw₁_norm, one_pow, Complex.normSq_apply] at this
    nlinarith only [this]
  have hw₂_sq : w₂.re ^ 2 + w₂.im ^ 2 = 1 := by
    have := Complex.sq_norm w₂
    rw [hw₂_norm, one_pow, Complex.normSq_apply] at this
    nlinarith only [this]
  have hw₁_re : w₁.re = r := by
    have him_eq : w₂.im = -w₁.im := by linarith only [him_sum]
    have hre_sq : w₁.re ^ 2 = w₂.re ^ 2 := by
      rw [him_eq, neg_sq] at hw₂_sq
      linarith only [hw₁_sq, hw₂_sq]
    have hre_sub : (w₁.re - w₂.re) * (w₁.re + w₂.re) = 0 := by nlinarith only [hre_sq]
    rcases mul_eq_zero.mp hre_sub with h | h <;> linarith only [h, hre_sum, hr_pos]
  have hw₂_re : w₂.re = r := by linarith only [hw₁_re, hre_sum]
  have hw₁_im_sq : w₁.im ^ 2 = δ ^ 2 := by
    rw [hw₁_re, hr_sq] at hw₁_sq
    linarith only [hw₁_sq]
  have hw₂_im : w₂.im = -w₁.im := by linarith only [him_sum]
  intro w hw hdv₁ hdv₂
  set z : ℂ := u⁻¹ * w with hz_def
  have hz_norm : ‖z‖ = 1 := by simp [hz_def, hu, hw]
  have hzd1 : ‖z - w₁‖ ≤ 2 * δ := by
    have : z - w₁ = u⁻¹ * (w - v₁) := by rw [hz_def, hw₁_def]; ring
    rw [this, norm_mul, norm_inv, hu, inv_one, one_mul]
    exact hdv₁
  have hzd2 : ‖z - w₂‖ ≤ 2 * δ := by
    have : z - w₂ = u⁻¹ * (w - v₂) := by rw [hz_def, hw₂_def]; ring
    rw [this, norm_mul, norm_inv, hu, inv_one, one_mul]
    exact hdv₂
  have hzc : ‖z - (r : ℂ)‖ ≤ δ :=
    unit_arc_rotated_bound hr_pos hδ0 hδhalf hr_sq hw₁_re hw₂_re hw₁_im_sq hw₂_im hz_norm hzd1 hzd2
  have hwc_eq : w - c = u * (z - (r : ℂ)) := by
    calc w - c = u * (u⁻¹ * w) - u * (r : ℂ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul, hc_eq]
      _ = u * (z - (r : ℂ)) := by rw [hz_def]; ring
  calc ‖w - (v₁ + v₂) / 2‖ = ‖w - c‖ := by rw [hc_def]
    _ = ‖u * (z - (r : ℂ))‖ := by rw [hwc_eq]
    _ = ‖z - (r : ℂ)‖ := by rw [norm_mul, hu, one_mul]
    _ ≤ δ := hzc

end PolynomialCenteringAndDiameter

section JensenCircleAverage

private lemma norm_exp_I_sub_one (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (u / 2)| := by
  have hnn1 : 0 ≤ ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  have hnn2 : 0 ≤ 2 * |Real.sin (u / 2)| := by positivity
  have hsq : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (u / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_mul_I]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, add_zero,
      Complex.one_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im, zero_add]
    have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have h := Real.cos_two_mul' (u / 2)
      rw [show 2 * (u / 2) = u by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (u / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq u
    rw [mul_pow, sq_abs]
    nlinarith
  nlinarith

private lemma norm_exp_I_sub_exp_I (θ φ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I)‖ =
      2 * |Real.sin ((θ - φ) / 2)| := by
  have hfac : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) * (Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_exp_I_sub_one]

private lemma intervalIntegrable_abs_rpow_neg {α : ℝ} (hα : α < 1) :
    IntervalIntegrable (fun t : ℝ => |t| ^ (-α)) volume (-Real.pi) Real.pi := by
  have hpos : IntervalIntegrable (fun t : ℝ => |t| ^ (-α)) volume 0 Real.pi := by
    have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-α)) volume 0 Real.pi :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine h0.congr_ae ?_
    exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => by
      rw [Set.uIoc_of_le Real.pi_pos.le] at ht
      simp [abs_of_nonneg ht.1.le]
  have hneg : IntervalIntegrable (fun t : ℝ => |t| ^ (-α)) volume (-Real.pi) 0 := by
    simpa [zero_sub, abs_neg] using (hpos.comp_sub_left 0).symm
  exact hneg.trans hpos

private lemma circleIntegrable_norm_sub_rpow_neg {a : ℂ} (ha : ‖a‖ = 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    CircleIntegrable (fun ξ : ℂ => ‖ξ - a‖ ^ (-α)) 0 1 := by
  have ha_exp : Complex.exp ((a.arg : ℂ) * Complex.I) = a := by
    have h := Complex.norm_mul_exp_arg_mul_I a
    rw [ha, Complex.ofReal_one, one_mul] at h
    exact h
  let φ : ℝ := a.arg
  have hrew : (fun θ : ℝ => ‖circleMap 0 1 θ - a‖ ^ (-α)) =
      fun θ : ℝ => (2 * |Real.sin ((θ - φ) / 2)|) ^ (-α) := by
    ext θ
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    rw [← ha_exp, norm_exp_I_sub_exp_I]
  change IntervalIntegrable (fun θ : ℝ => ‖circleMap 0 1 θ - a‖ ^ (-α)) volume 0 (2 * Real.pi)
  rw [hrew]
  let g : ℝ → ℝ := fun t => (2 * |Real.sin (t / 2)|) ^ (-α)
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro t
    dsimp only [g]
    have hsin : Real.sin ((t + 2 * Real.pi) / 2) = -Real.sin (t / 2) := by
      rw [show (t + 2 * Real.pi) / 2 = t / 2 + Real.pi by ring, Real.sin_add_pi]
    rw [hsin, abs_neg]
  have hg_base : IntervalIntegrable g volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
    have hdom : IntegrableOn (fun t : ℝ => (2 / Real.pi) ^ (-α) * |t| ^ (-α))
        (Set.Ioc (-Real.pi) Real.pi) volume :=
      (intervalIntegrable_abs_rpow_neg hα1).1.const_mul ((2 / Real.pi) ^ (-α))
    refine hdom.mono' ?_ ?_
    · exact (Measurable.aestronglyMeasurable (by dsimp only [g]; fun_prop))
    · have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
        rw [mem_ae_iff, compl_compl]
        exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hzero] with t ht ht0
      have ht_ne : t ≠ 0 := by simpa using ht0
      have htabs_pos : 0 < |t| := abs_pos.mpr ht_ne
      have htabs_le : |t| ≤ Real.pi := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have hjord : (2 / Real.pi) * |t| ≤ 2 * |Real.sin (t / 2)| := by
        have hsin_abs : |Real.sin (t / 2)| = Real.sin (|t| / 2) := by
          rcases le_or_gt 0 t with hge | hlt
          · rw [abs_of_nonneg hge, abs_of_nonneg]
            exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht.2, Real.pi_pos])
          · have hsin_neg_nn : 0 ≤ Real.sin (-t / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht.1, Real.pi_pos])
            have hsin_le : Real.sin (t / 2) ≤ 0 := by
              have h1 : Real.sin (-t / 2) = -Real.sin (t / 2) := by
                rw [show -t / 2 = -(t / 2) by ring, Real.sin_neg]
              linarith
            rw [abs_of_neg hlt, abs_of_nonpos hsin_le, show -t / 2 = -(t / 2) by ring, Real.sin_neg]
        rw [hsin_abs]
        have hm := Real.mul_le_sin (x := |t| / 2) (by linarith) (by linarith)
        linarith
      have hg_nonneg : 0 ≤ g t := Real.rpow_nonneg (by positivity) _
      rw [Real.norm_of_nonneg hg_nonneg]
      have h2pi_pos : 0 < 2 / Real.pi := by positivity
      calc g t = (2 * |Real.sin (t / 2)|) ^ (-α) := rfl
        _ ≤ ((2 / Real.pi) * |t|) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos h2pi_pos htabs_pos) hjord (by linarith)
        _ = (2 / Real.pi) ^ (-α) * |t| ^ (-α) :=
            Real.mul_rpow h2pi_pos.le htabs_pos.le
  have hg_base' : IntervalIntegrable g volume (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    convert hg_base using 1
    ring
  have hg_shift : IntervalIntegrable g volume (0 - φ) (2 * Real.pi - φ) :=
    hg_per.intervalIntegrable Real.two_pi_pos.ne' hg_base' (0 - φ) (2 * Real.pi - φ)
  simpa [g] using hg_shift.comp_sub_right φ

private lemma circleAverage_inv_rpow_ge_one {n : ℕ} (hn : 3 ≤ n) {v₁ v₂ : ℂ}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    1 ≤ Real.circleAverage (fun ξ : ℂ =>
      ‖1 - ξ * v₁‖ ^ (-(n : ℝ)⁻¹) * ‖1 - ξ * v₂‖ ^ (-(n : ℝ)⁻¹)) 0 1 := by
  let a₁ : ℂ := v₁⁻¹
  let a₂ : ℂ := v₂⁻¹
  have ha₁ : ‖a₁‖ = 1 := by simp [a₁, hv₁]
  have ha₂ : ‖a₂‖ = 1 := by simp [a₂, hv₂]
  have hv₁_ne : v₁ ≠ 0 := by intro h0; simp [h0] at hv₁
  have hv₂_ne : v₂ ≠ 0 := by intro h0; simp [h0] at hv₂
  have hnorm₁ : ∀ ξ : ℂ, ‖1 - ξ * v₁‖ = ‖ξ - a₁‖ := by
    intro ξ
    have h : 1 - ξ * v₁ = -(ξ - a₁) * v₁ := by dsimp only [a₁]; field_simp [hv₁_ne]; ring
    rw [h, norm_mul, norm_neg, hv₁, mul_one]
  have hnorm₂ : ∀ ξ : ℂ, ‖1 - ξ * v₂‖ = ‖ξ - a₂‖ := by
    intro ξ
    have h : 1 - ξ * v₂ = -(ξ - a₂) * v₂ := by dsimp only [a₂]; field_simp [hv₂_ne]; ring
    rw [h, norm_mul, norm_neg, hv₂, mul_one]
  let f : ℂ → ℝ := fun ξ => ‖ξ - a₁‖ ^ (-(n : ℝ)⁻¹) * ‖ξ - a₂‖ ^ (-(n : ℝ)⁻¹)
  have hfeq : (fun ξ : ℂ => ‖1 - ξ * v₁‖ ^ (-(n : ℝ)⁻¹) * ‖1 - ξ * v₂‖ ^ (-(n : ℝ)⁻¹)) = f := by
    ext ξ; simp [f, hnorm₁, hnorm₂]
  rw [hfeq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hα0 : 0 < 2 * (n : ℝ)⁻¹ := by positivity
  have hα1 : 2 * (n : ℝ)⁻¹ < 1 := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [← div_eq_mul_inv, div_lt_one hn_pos]
    linarith
  have hint₁ : CircleIntegrable (fun ξ : ℂ => ‖ξ - a₁‖ ^ (-(2 * (n : ℝ)⁻¹))) 0 1 :=
    circleIntegrable_norm_sub_rpow_neg ha₁ hα0 hα1
  have hint₂ : CircleIntegrable (fun ξ : ℂ => ‖ξ - a₂‖ ^ (-(2 * (n : ℝ)⁻¹))) 0 1 :=
    circleIntegrable_norm_sub_rpow_neg ha₂ hα0 hα1
  have hf_int : CircleIntegrable f 0 1 := by
    change IntervalIntegrable (fun θ => f (circleMap 0 1 θ)) volume 0 (2 * Real.pi)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    have hdom_ii : IntervalIntegrable (fun θ =>
        ((‖circleMap 0 1 θ - a₁‖ ^ (-(2 * (n : ℝ)⁻¹)) +
          ‖circleMap 0 1 θ - a₂‖ ^ (-(2 * (n : ℝ)⁻¹))) / 2)) volume 0 (2 * Real.pi) :=
      (hint₁.add hint₂).div_const 2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le] at hdom_ii
    refine hdom_ii.mono' ?_ ?_
    · exact Measurable.aestronglyMeasurable (by dsimp only [f]; fun_prop)
    · filter_upwards with θ
      have hf_nn : 0 ≤ f (circleMap 0 1 θ) := by
        dsimp only [f]; positivity
      rw [Real.norm_of_nonneg hf_nn]
      let x : ℝ := ‖circleMap 0 1 θ - a₁‖ ^ (-(n : ℝ)⁻¹)
      let y : ℝ := ‖circleMap 0 1 θ - a₂‖ ^ (-(n : ℝ)⁻¹)
      have hx2 : x ^ 2 = ‖circleMap 0 1 θ - a₁‖ ^ (-(2 * (n : ℝ)⁻¹)) := by
        dsimp only [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      have hy2 : y ^ 2 = ‖circleMap 0 1 θ - a₂‖ ^ (-(2 * (n : ℝ)⁻¹)) := by
        dsimp only [y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      have hamgm : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]
      simpa [f, x, y, hx2, hy2] using hamgm
  let g : ℂ → ℝ := fun ξ => 1 - (n : ℝ)⁻¹ * (Real.log ‖ξ - a₁‖ + Real.log ‖ξ - a₂‖)
  have hlog₁ : CircleIntegrable (fun ξ : ℂ => Real.log ‖ξ - a₁‖) 0 1 :=
    circleIntegrable_log_norm_sub_const 1
  have hlog₂ : CircleIntegrable (fun ξ : ℂ => Real.log ‖ξ - a₂‖) 0 1 :=
    circleIntegrable_log_norm_sub_const 1
  have hg_int : CircleIntegrable g 0 1 := by
    have h1 : CircleIntegrable (fun _ : ℂ => (1 : ℝ)) 0 1 := circleIntegrable_const 1 0 1
    have h2 : CircleIntegrable (fun ξ : ℂ => (n : ℝ)⁻¹ * (Real.log ‖ξ - a₁‖ + Real.log ‖ξ - a₂‖)) 0 1 :=
      (hlog₁.add hlog₂).smul (n : ℝ)⁻¹
    exact h1.sub h2
  have hg_avg : Real.circleAverage g 0 1 = 1 := by
    have hsum_int : CircleIntegrable (fun ξ : ℂ => Real.log ‖ξ - a₁‖ + Real.log ‖ξ - a₂‖) 0 1 :=
      hlog₁.add hlog₂
    have hmul_int : CircleIntegrable (fun ξ : ℂ => (n : ℝ)⁻¹ * (Real.log ‖ξ - a₁‖ + Real.log ‖ξ - a₂‖)) 0 1 :=
      hsum_int.smul (n : ℝ)⁻¹
    have h1 : Real.circleAverage g 0 1 =
        Real.circleAverage (fun _ : ℂ => (1 : ℝ)) 0 1 -
        Real.circleAverage (fun ξ : ℂ => (n : ℝ)⁻¹ • (Real.log ‖ξ - a₁‖ + Real.log ‖ξ - a₂‖)) 0 1 :=
      Real.circleAverage_fun_sub (circleIntegrable_const 1 0 1) hmul_int
    rw [h1, Real.circleAverage_const, Real.circleAverage_fun_smul,
      Real.circleAverage_fun_add hlog₁ hlog₂,
      circleAverage_log_norm_sub_const₁ ha₁, circleAverage_log_norm_sub_const₁ ha₂]
    simp
  calc (1 : ℝ) = Real.circleAverage g 0 1 := hg_avg.symm
    _ ≤ Real.circleAverage f 0 1 := by
      rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have hg_int' : IntegrableOn (fun θ => g (circleMap 0 1 θ)) (Set.Ioc 0 (2 * Real.pi)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hg_int
      have hf_int' : IntegrableOn (fun θ => f (circleMap 0 1 θ)) (Set.Ioc 0 (2 * Real.pi)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hf_int
      refine MeasureTheory.integral_mono_ae hg_int' hf_int' ?_
      have hbad : ∀ a : ℂ, ‖a‖ = 1 →
          volume {θ : ℝ | circleMap 0 1 θ = a} = 0 := by
        intro a ha
        have ha_exp : Complex.exp ((a.arg : ℂ) * Complex.I) = a := by
          have h := Complex.norm_mul_exp_arg_mul_I a
          rw [ha, Complex.ofReal_one, one_mul] at h
          exact h
        have hsub : {θ : ℝ | circleMap 0 1 θ = a} ⊆
            Set.range (fun k : ℤ => a.arg + (k : ℝ) * (2 * Real.pi)) := by
          intro θ hθ
          simp only [Set.mem_ofPred_eq, circleMap, zero_add, Complex.ofReal_one, one_mul] at hθ
          rw [← ha_exp, Complex.exp_eq_exp_iff_exists_int] at hθ
          obtain ⟨k, hk⟩ := hθ
          refine ⟨k, ?_⟩
          have him := congrArg Complex.im hk
          simp [Complex.mul_im, Complex.mul_re] at him
          linarith
        exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)
      have hae₁ : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), circleMap 0 1 θ ≠ a₁ := by
        rw [ae_iff]
        exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq
          (by simpa [not_ne_iff] using hbad a₁ ha₁))
      have hae₂ : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), circleMap 0 1 θ ≠ a₂ := by
        rw [ae_iff]
        exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq
          (by simpa [not_ne_iff] using hbad a₂ ha₂))
      filter_upwards [hae₁, hae₂] with θ hθ₁ hθ₂
      have hp₁ : 0 < ‖circleMap 0 1 θ - a₁‖ := norm_sub_pos_iff.mpr hθ₁
      have hp₂ : 0 < ‖circleMap 0 1 θ - a₂‖ := norm_sub_pos_iff.mpr hθ₂
      have h1 := Real.add_one_le_exp (-(n : ℝ)⁻¹ * (Real.log ‖circleMap 0 1 θ - a₁‖ +
        Real.log ‖circleMap 0 1 θ - a₂‖))
      have hexp : Real.exp (-(n : ℝ)⁻¹ * (Real.log ‖circleMap 0 1 θ - a₁‖ +
          Real.log ‖circleMap 0 1 θ - a₂‖)) = f (circleMap 0 1 θ) := by
        dsimp only [f]
        rw [mul_add, Real.exp_add, Real.rpow_def_of_pos hp₁, Real.rpow_def_of_pos hp₂]
        congr 1 <;> (congr 1; ring)
      dsimp only [g]
      linarith

end JensenCircleAverage

section RealAnalyticBounds

private lemma two_pi_sub_eight_log_two_lt :
    2 * Real.pi - 8 * Real.log 2 < (739 / 1000 : ℝ) := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hlog : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  linarith

private lemma tau_of_delta_small {n : ℕ} (hn : 28 ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ)
    (hδle : δ ≤ 2 * (128 * (n : ℝ) ^ 2)⁻¹ / (1 + ((128 * (n : ℝ) ^ 2)⁻¹) ^ 2)) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ (128 * (n : ℝ) ^ 2)⁻¹ ∧ τ ≤ (1 / 1000 : ℝ) ∧
      4 * τ / (1 + τ ^ 2) = 2 * δ := by
  let τ₀ : ℝ := (128 * (n : ℝ) ^ 2)⁻¹
  have hn_real : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hτ₀_pos : 0 < τ₀ := by dsimp only [τ₀]; positivity
  have hτ₀_le : τ₀ ≤ (1 / 1000 : ℝ) := by
    dsimp only [τ₀]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have hδ_lt1 : δ < 1 := by
    have h1 : 2 * τ₀ / (1 + τ₀ ^ 2) ≤ 2 * τ₀ :=
      div_le_self (by positivity) (by nlinarith)
    linarith
  let c : ℝ := Real.sqrt (1 - δ ^ 2)
  have h1m : 0 < 1 - δ ^ 2 := by nlinarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr h1m
  have hc_sq : c ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt h1m.le
  let τ : ℝ := δ / (1 + c)
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hτ_lt1 : τ < 1 := by
    dsimp only [τ]
    rw [div_lt_one (by linarith)]
    linarith
  have heq : 4 * τ / (1 + τ ^ 2) = 2 * δ := by
    have h1c_ne : (1 + c) ≠ 0 := by linarith
    have hden : 1 + τ ^ 2 = 2 / (1 + c) := by
      dsimp only [τ]
      field_simp [h1c_ne]
      nlinarith
    rw [hden]
    dsimp only [τ]
    field_simp [h1c_ne]
    ring
  have hτ_le_τ₀ : τ ≤ τ₀ := by
    by_contra hgt
    push Not at hgt
    have hdiff : 2 * τ / (1 + τ ^ 2) - 2 * τ₀ / (1 + τ₀ ^ 2) =
        2 * (τ - τ₀) * (1 - τ * τ₀) / ((1 + τ ^ 2) * (1 + τ₀ ^ 2)) := by
      have h1 : (1 + τ ^ 2) ≠ 0 := by positivity
      have h2 : (1 + τ₀ ^ 2) ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    have hprod : τ * τ₀ < 1 := by nlinarith
    have hpos : 0 < 2 * (τ - τ₀) * (1 - τ * τ₀) / ((1 + τ ^ 2) * (1 + τ₀ ^ 2)) := by
      apply div_pos
      · nlinarith
      · positivity
    have hδ_eq : δ = 2 * τ / (1 + τ ^ 2) := by
      have h2 : 4 * τ / (1 + τ ^ 2) = 2 * (2 * τ / (1 + τ ^ 2)) := by ring
      linarith
    linarith
  exact ⟨τ, hτ_pos, hτ_le_τ₀, hτ_le_τ₀.trans hτ₀_le, heq⟩

private lemma small_diameter_rhs_lt {n : ℕ} (hn : 28 ≤ n) {τ : ℝ}
    (hτ0 : 0 < τ) (hτle : τ ≤ (128 * (n : ℝ) ^ 2)⁻¹) :
    64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - (n : ℝ)⁻¹) < (4 / 5 : ℝ) := by
  have hn_real : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1 : 64 * (n : ℝ) ^ 2 * τ ≤ (1 / 2 : ℝ) := by
    calc 64 * (n : ℝ) ^ 2 * τ ≤ 64 * (n : ℝ) ^ 2 * (128 * (n : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hτle (by positivity)
      _ = 1 / 2 := by
          have hne : (n : ℝ) ^ 2 ≠ 0 := by positivity
          field_simp [hne]
          ring
  have hexp_pos : 0 < 1 - (n : ℝ)⁻¹ := by
    have : (n : ℝ)⁻¹ ≤ 1 / 28 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hn_real
    linarith
  have hτ_pow : τ ^ (1 - (n : ℝ)⁻¹) ≤
      (128 : ℝ) ^ (-(1 - (n : ℝ)⁻¹)) * (n : ℝ) ^ (-2 + 2 * (n : ℝ)⁻¹) := by
    calc τ ^ (1 - (n : ℝ)⁻¹)
        ≤ ((128 * (n : ℝ) ^ 2)⁻¹) ^ (1 - (n : ℝ)⁻¹) :=
          Real.rpow_le_rpow hτ0.le hτle hexp_pos.le
      _ = (128 * (n : ℝ) ^ 2) ^ (-(1 - (n : ℝ)⁻¹)) := by
          rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      _ = (128 : ℝ) ^ (-(1 - (n : ℝ)⁻¹)) * ((n : ℝ) ^ 2) ^ (-(1 - (n : ℝ)⁻¹)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (128 : ℝ) ^ (-(1 - (n : ℝ)⁻¹)) * (n : ℝ) ^ (-2 + 2 * (n : ℝ)⁻¹) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          congr 1
          push_cast
          ring
  have h2_a : (n : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (-2 + 2 * (n : ℝ)⁻¹) ≤ 1 := by
    rw [← Real.rpow_add hn_pos]
    have hexp : (3 : ℝ) / 2 + (-2 + 2 * (n : ℝ)⁻¹) ≤ 0 := by
      have : (n : ℝ)⁻¹ ≤ 1 / 28 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hn_real
      linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hexp
  have h2_b : (128 : ℝ) ^ (-(1 - (n : ℝ)⁻¹)) ≤ (128 : ℝ) ^ (-(5 : ℝ) / 6) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (n : ℝ)⁻¹ ≤ 1 / 28 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hn_real
    linarith
  have h2 : 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - (n : ℝ)⁻¹) ≤ 8 * (128 : ℝ) ^ (-(5 : ℝ) / 6) := by
    calc 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - (n : ℝ)⁻¹)
        ≤ 8 * (n : ℝ) ^ ((3 : ℝ) / 2) *
          ((128 : ℝ) ^ (-(1 - (n : ℝ)⁻¹)) * (n : ℝ) ^ (-2 + 2 * (n : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hτ_pow (by positivity)
      _ = 8 * (128 : ℝ) ^ (-(1 - (n : ℝ)⁻¹)) *
          ((n : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (-2 + 2 * (n : ℝ)⁻¹)) := by ring
      _ ≤ 8 * (128 : ℝ) ^ (-(1 - (n : ℝ)⁻¹)) * 1 :=
          mul_le_mul_of_nonneg_left h2_a (by positivity)
      _ = 8 * (128 : ℝ) ^ (-(1 - (n : ℝ)⁻¹)) := mul_one _
      _ ≤ 8 * (128 : ℝ) ^ (-(5 : ℝ) / 6) := mul_le_mul_of_nonneg_left h2_b (by norm_num)
  have h3 : 8 * (128 : ℝ) ^ (-(5 : ℝ) / 6) < (3 / 10 : ℝ) := by
    have hpos128 : (0 : ℝ) < (128 : ℝ) ^ ((5 : ℝ) / 6) := by positivity
    rw [show (-(5 : ℝ) / 6) = -((5 : ℝ) / 6) by ring, Real.rpow_neg (by norm_num)]
    rw [← div_eq_mul_inv, div_lt_iff₀ hpos128]
    have hpow6 : ((80 : ℝ)) ^ (6 : ℕ) < (3 * (128 : ℝ) ^ ((5 : ℝ) / 6)) ^ (6 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((128 : ℝ) ^ ((5 : ℝ) / 6)) 6,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hlt80 : (80 : ℝ) < 3 * (128 : ℝ) ^ ((5 : ℝ) / 6) := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by positivity) hge 6
      linarith
    linarith
  linarith

private lemma left_endpoint_pow_lt : ∀ n : ℕ, 28 ≤ n →
    128 * (n : ℝ) ^ 2 * (13 / 20 : ℝ) ^ n < 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num
  | succ k hk ih =>
    have hk_real : (28 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hratio : ((k + 1 : ℝ) / (k : ℝ)) ^ 2 * (13 / 20 : ℝ) ≤ 1 := by
      have h1 : (k + 1 : ℝ) / (k : ℝ) ≤ 29 / 28 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have h2 : ((k + 1 : ℝ) / (k : ℝ)) ^ 2 ≤ (29 / 28 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      nlinarith
    have hstep : 128 * ((k + 1 : ℕ) : ℝ) ^ 2 * (13 / 20 : ℝ) ^ (k + 1) =
        (128 * (k : ℝ) ^ 2 * (13 / 20 : ℝ) ^ k) * (((k + 1 : ℝ) / (k : ℝ)) ^ 2 * (13 / 20 : ℝ)) := by
      have hne : (k : ℝ) ≠ 0 := by linarith
      push_cast
      rw [pow_succ]
      field_simp [hne]
      ring
    rw [hstep]
    nlinarith [show 0 ≤ 128 * (k : ℝ) ^ 2 * (13 / 20 : ℝ) ^ k by positivity]

private lemma right_endpoint_pow_lt : ∀ n : ℕ, 28 ≤ n →
    (n : ℝ) * (739 / 800 : ℝ) ^ (2 * n) < (1 / 3 : ℝ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num
  | succ k hk ih =>
    have hk_real : (28 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hratio : ((k + 1 : ℝ) / (k : ℝ)) * (739 / 800 : ℝ) ^ 2 ≤ 1 := by
      have h1 : (k + 1 : ℝ) / (k : ℝ) ≤ 29 / 28 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      nlinarith
    have hstep : ((k + 1 : ℕ) : ℝ) * (739 / 800 : ℝ) ^ (2 * (k + 1)) =
        ((k : ℝ) * (739 / 800 : ℝ) ^ (2 * k)) * (((k + 1 : ℝ) / (k : ℝ)) * (739 / 800 : ℝ) ^ 2) := by
      have hne : (k : ℝ) ≠ 0 := by linarith
      push_cast
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      field_simp [hne]
    rw [hstep]
    nlinarith [show 0 ≤ (k : ℝ) * (739 / 800 : ℝ) ^ (2 * k) by positivity]

private lemma intermediate_g_gt {n : ℕ} (hn : 28 ≤ n) {δ : ℝ}
    (hlo : (128 * (n : ℝ) ^ 2)⁻¹ < δ) (hhi : δ < (739 / 800 : ℝ) ^ n) :
    (739 / 1000 : ℝ) <
      (4 / 5 : ℝ) * δ ^ ((n : ℝ)⁻¹) +
        (4 / 3 : ℝ) * ((1 / 2 : ℝ) * ((7 / 15 : ℝ) - Real.sqrt ((n : ℝ) / Real.pi) * δ) -
          (1 / 16 : ℝ)) := by
  let τ₀ : ℝ := (128 * (n : ℝ) ^ 2)⁻¹
  let qn : ℝ := (739 / 800 : ℝ) ^ n
  let A : ℝ := Real.sqrt ((n : ℝ) / Real.pi)
  have hn_real : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hτ₀_pos : 0 < τ₀ := by dsimp only [τ₀]; positivity
  have hqn_pos : 0 < qn := by dsimp only [qn]; positivity
  have hgap : 0 < qn - τ₀ := by linarith
  let s : ℝ := (δ - τ₀) / (qn - τ₀)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hgap.le
  have hs1 : s ≤ 1 := (div_le_one hgap).mpr (by linarith)
  have h1s0 : 0 ≤ 1 - s := by linarith
  have hδ_comb : (1 - s) * τ₀ + s * qn = δ := by
    dsimp only [s]
    have hne : qn - τ₀ ≠ 0 := hgap.ne'
    field_simp [hne]
    ring
  have hconc : (1 - s) * τ₀ ^ ((n : ℝ)⁻¹) + s * qn ^ ((n : ℝ)⁻¹) ≤ δ ^ ((n : ℝ)⁻¹) := by
    have hc := Real.concaveOn_rpow (p := (n : ℝ)⁻¹) (by positivity)
      (inv_le_one_of_one_le₀ (by linarith))
    have hmem1 : τ₀ ∈ Set.Ici (0 : ℝ) := hτ₀_pos.le
    have hmem2 : qn ∈ Set.Ici (0 : ℝ) := hqn_pos.le
    have h := hc.2 hmem1 hmem2 h1s0 hs0 (by ring)
    simpa [smul_eq_mul, hδ_comb] using h
  -- Left endpoint bound: g_n(τ₀) > 739 / 1000
  have hτ₀_rpow : (13 / 20 : ℝ) < τ₀ ^ ((n : ℝ)⁻¹) := by
    have hpow : (13 / 20 : ℝ) ^ n < τ₀ := by
      dsimp only [τ₀]
      rw [lt_inv_comm₀ (by positivity) (by positivity)]
      have h1 := left_endpoint_pow_lt n hn
      have hpos : (0 : ℝ) < (13 / 20 : ℝ) ^ n := by positivity
      rw [inv_eq_one_div, lt_div_iff₀ hpos]
      linarith
    have hr := Real.rpow_lt_rpow (by positivity) hpow (inv_pos.mpr hn_pos)
    have hsimp : ((13 / 20 : ℝ) ^ n) ^ ((n : ℝ)⁻¹) = (13 / 20 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hn_pos.ne',
        Real.rpow_one]
    rwa [hsimp] at hr
  have hleft_A : A * τ₀ < (1 / 120 : ℝ) := by
    have hnn : 0 ≤ A * τ₀ := by dsimp only [A, τ₀]; positivity
    have hsq : (A * τ₀) ^ 2 < (1 / 120 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      dsimp only [τ₀]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      rw [inv_pow, inv_eq_one_div, div_mul_div_comm, mul_one, one_div_pow]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hn3 : (28 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn_real 3
      have h1 : (n : ℝ) * 120 ^ 2 < 3 * (128 * (n : ℝ) ^ 2) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hleft_g : (739 / 1000 : ℝ) <
      (4 / 5 : ℝ) * τ₀ ^ ((n : ℝ)⁻¹) +
        (4 / 3 : ℝ) * ((1 / 2 : ℝ) * ((7 / 15 : ℝ) - A * τ₀) - (1 / 16 : ℝ)) := by
    linarith
  -- Right endpoint bound: g_n(qn) > 739 / 1000
  have hqn_rpow : qn ^ ((n : ℝ)⁻¹) = (739 / 800 : ℝ) := by
    dsimp only [qn]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hn_pos.ne',
      Real.rpow_one]
  have hright_A : A * qn < (1 / 3 : ℝ) := by
    have hnn : 0 ≤ A * qn := by dsimp only [A, qn]; positivity
    have hsq : (A * qn) ^ 2 < (1 / 3 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      dsimp only [qn]
      rw [← pow_mul, mul_comm n 2]
      have h1 : (n : ℝ) * (739 / 800 : ℝ) ^ (2 * n) < (1 / 3 : ℝ) := right_endpoint_pow_lt n hn
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
      nlinarith
    nlinarith
  have hright_g : (739 / 1000 : ℝ) <
      (4 / 5 : ℝ) * qn ^ ((n : ℝ)⁻¹) +
        (4 / 3 : ℝ) * ((1 / 2 : ℝ) * ((7 / 15 : ℝ) - A * qn) - (1 / 16 : ℝ)) := by
    rw [hqn_rpow]
    linarith
  -- Combine by concavity
  have hlin : (1 - s) * ((4 / 5 : ℝ) * τ₀ ^ ((n : ℝ)⁻¹) +
      (4 / 3 : ℝ) * ((1 / 2 : ℝ) * ((7 / 15 : ℝ) - A * τ₀) - (1 / 16 : ℝ))) +
      s * ((4 / 5 : ℝ) * qn ^ ((n : ℝ)⁻¹) +
      (4 / 3 : ℝ) * ((1 / 2 : ℝ) * ((7 / 15 : ℝ) - A * qn) - (1 / 16 : ℝ))) ≤
      (4 / 5 : ℝ) * δ ^ ((n : ℝ)⁻¹) +
      (4 / 3 : ℝ) * ((1 / 2 : ℝ) * ((7 / 15 : ℝ) - A * δ) - (1 / 16 : ℝ)) := by
    have hA_comb : (1 - s) * (A * τ₀) + s * (A * qn) = A * δ := by
      rw [← hδ_comb]; ring
    linarith
  have hcomb_gt : (739 / 1000 : ℝ) <
      (1 - s) * ((4 / 5 : ℝ) * τ₀ ^ ((n : ℝ)⁻¹) +
      (4 / 3 : ℝ) * ((1 / 2 : ℝ) * ((7 / 15 : ℝ) - A * τ₀) - (1 / 16 : ℝ))) +
      s * ((4 / 5 : ℝ) * qn ^ ((n : ℝ)⁻¹) +
      (4 / 3 : ℝ) * ((1 / 2 : ℝ) * ((7 / 15 : ℝ) - A * qn) - (1 / 16 : ℝ))) := by
    by_cases hs_zero : s = 0
    · rw [hs_zero]; linarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      nlinarith
  linarith

end RealAnalyticBounds

/-- Short-arc straightening (`lem:short-arc-normalization`) and curvature transfer
(`lem:curvature256`) for centered monic polynomials of degree `n ≥ 6` whose critical values lie on
the unit circle with diameter `4 * τ / (1 + τ ^ 2)` (`0 < τ ≤ 1/1000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
      (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
      ∀ τ : ℝ, 0 < τ → τ ≤ (1 / 1000 : ℝ) →
        (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧
          ‖p.eval x - p.eval y‖ = 4 * τ / (1 + τ ^ 2)) →
        (∀ x y : ℂ, p.derivative.IsRoot x → p.derivative.IsRoot y →
          ‖p.eval x - p.eval y‖ ≤ 4 * τ / (1 + τ ^ 2)) →
        ∃ F : ℂ[X], F.Monic ∧ F.natDegree = n ∧ F.coeff (n - 1) = 0 ∧
          (∃ x y : ℂ, F.derivative.IsRoot x ∧ F.derivative.IsRoot y ∧ ‖F.eval x - F.eval y‖ = 2) ∧
          (∀ x y : ℂ, F.derivative.IsRoot x → F.derivative.IsRoot y → ‖F.eval x - F.eval y‖ ≤ 2) ∧
          Erdos114.lemniscateLength p +
            ENNReal.ofReal ((2 * τ) ^ ((n : ℝ)⁻¹) *
              ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
                (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
                  ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)))) ≤
          Erdos114.lemniscateLength (X ^ n - 1) +
            ENNReal.ofReal ((2 * τ) ^ ((n : ℝ)⁻¹) *
              (64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - (n : ℝ)⁻¹)))

/-- Möbius mass-averaging identity (`prop:new-mass`) combined with the `k = 1` exterior Parseval
lower bound (`lem:exterior-coefficients`, `lem:exterior-parseval`, `eq:affine-inverse`) and
rescaled line-deficit averaging (`eq:circle-mean-28`). -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ μ : ℝ, 0 < μ →
      (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
        (∃ x y : ℂ, F.derivative.IsRoot x ∧ F.derivative.IsRoot y ∧ ‖F.eval x - F.eval y‖ = 2) →
        (∀ x y : ℂ, F.derivative.IsRoot x → F.derivative.IsRoot y → ‖F.eval x - F.eval y‖ ≤ 2) →
        ∀ w₀ : ℂ, ∀ ψ : ℝ, μ <
          (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
            (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
              (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))) →
      ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
        (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
        ∀ x₁ x₂ : ℂ, p.derivative.IsRoot x₁ → p.derivative.IsRoot x₂ → p.eval x₁ ≠ p.eval x₂ →
        ∀ c : ℂ, ∀ r : ℝ, 0 < r →
          (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x - c‖ ≤ r) →
          ∃ h : ℝ, 0 ≤ h ∧
            ((1 - (n : ℝ)⁻¹) / 2) * ‖c‖ - Real.sqrt ((n : ℝ) / Real.pi) * r ≤ h ∧
            Erdos114.lemniscateLength p +
              ENNReal.ofReal (2 * Real.pi * (((1 - (n : ℝ)⁻¹) / 2) ^ 2) * h ^ 2 +
                μ * (‖p.eval x₁ - p.eval x₂‖ / 2) ^ ((n : ℝ)⁻¹) *
                  Real.circleAverage (fun ξ : ℂ =>
                    ‖1 - ξ * p.eval x₁‖ ^ (-(n : ℝ)⁻¹) *
                    ‖1 - ξ * p.eval x₂‖ ^ (-(n : ℝ)⁻¹)) 0 1) ≤
              ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(n : ℝ)⁻¹) /
                (Real.Gamma ((1 - (n : ℝ)⁻¹) / 2)) ^ 2)

/-- Universal length-constant gap (`cor:universal-length-bound`, `eq:beta-gap`):
for every degree `n ≥ 2`, `U_n ≤ ℓ(∂E₁(X^n - 1)) + 2π - 8 log 2`. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(n : ℝ)⁻¹) /
        (Real.Gamma ((1 - (n : ℝ)⁻¹) / 2)) ^ 2) ≤
      Erdos114.lemniscateLength (X ^ n - 1) + ENNReal.ofReal (2 * Real.pi - 8 * Real.log 2)

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1.H1 := by
  intro h1 h2 h3 n hn hLine q hq hdq hunit hmulti
  obtain ⟨p, hp, hdp, hcp, hp_unit, hp_multi, hplen⟩ :=
    center_poly_props (by omega : 2 ≤ n) hq hdq hunit hmulti
  rw [← hplen]
  by_contra hlt
  push Not at hlt
  have hmod_ne_top : Erdos114.lemniscateLength (X ^ n - 1) ≠ ⊤ := hlt.ne_top
  obtain ⟨x₁, x₂, hx₁, hx₂, hδ0, hδ1, hdiam_le⟩ :=
    exists_max_crit_diam (by omega : 1 ≤ n) hp hdp hp_unit hp_multi
  let δ : ℝ := ‖p.eval x₁ - p.eval x₂‖ / 2
  have hdiam_eq : ‖p.eval x₁ - p.eval x₂‖ = 2 * δ := by dsimp only [δ]; ring
  have hne12 : p.eval x₁ ≠ p.eval x₂ := by
    intro heq
    have : δ = 0 := by dsimp only [δ]; simp [heq]
    linarith
  let τ₀ : ℝ := (128 * (n : ℝ) ^ 2)⁻¹
  have hn_real : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hτ₀_pos : 0 < τ₀ := by dsimp only [τ₀]; positivity
  -- Regime 1: Small critical-value diameter δ ≤ 2 τ₀ / (1 + τ₀²)
  by_cases hsmall : δ ≤ 2 * τ₀ / (1 + τ₀ ^ 2)
  · obtain ⟨τ, hτ0, hτ_le_τ₀, hτ_le_1000, hτ_eq⟩ := tau_of_delta_small hn hδ0 hsmall
    have hdiam_τ : ‖p.eval x₁ - p.eval x₂‖ = 4 * τ / (1 + τ ^ 2) := by linarith
    have hdiam_le_τ : ∀ x y : ℂ, p.derivative.IsRoot x → p.derivative.IsRoot y →
        ‖p.eval x - p.eval y‖ ≤ 4 * τ / (1 + τ ^ 2) := by
      intro x y hx hy
      linarith [hdiam_le x y hx hy]
    obtain ⟨F, hF, hdF, hcF, hF_eq, hF_le, hF_bound⟩ :=
      h1 n (by omega : 6 ≤ n) p hp hdp hcp hp_unit τ hτ0 hτ_le_1000
        ⟨x₁, x₂, hx₁, hx₂, hdiam_τ⟩ hdiam_le_τ
    have hF_def : (4 : ℝ) / 5 <
        (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
          (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) := by
      simpa using hLine F hF hdF hcF hF_eq hF_le 0 0
    have hstep1 : Erdos114.lemniscateLength (X ^ n - 1) +
        ENNReal.ofReal ((2 * τ) ^ ((n : ℝ)⁻¹) *
          ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
            (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
              ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)))) ≤
        Erdos114.lemniscateLength (X ^ n - 1) +
        ENNReal.ofReal ((2 * τ) ^ ((n : ℝ)⁻¹) *
          (64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - (n : ℝ)⁻¹))) :=
      (add_le_add hlt.le le_rfl).trans hF_bound
    have hstep2 := (ENNReal.add_le_add_iff_left hmod_ne_top).mp hstep1
    have hrhs_pos : 0 ≤ (2 * τ) ^ ((n : ℝ)⁻¹) *
        (64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - (n : ℝ)⁻¹)) := by
      positivity
    have hstep3 := (ENNReal.ofReal_le_ofReal_iff hrhs_pos).mp hstep2
    have hfac_pos : 0 < (2 * τ) ^ ((n : ℝ)⁻¹) := by positivity
    have hstep4 : (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤
        64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - (n : ℝ)⁻¹) :=
      le_of_mul_le_mul_left hstep3 hfac_pos
    have hrhs_lt := small_diameter_rhs_lt hn hτ0 hτ_le_τ₀
    linarith
  push Not at hsmall
  have hjensen : 1 ≤ Real.circleAverage (fun ξ : ℂ =>
      ‖1 - ξ * p.eval x₁‖ ^ (-(n : ℝ)⁻¹) * ‖1 - ξ * p.eval x₂‖ ^ (-(n : ℝ)⁻¹)) 0 1 :=
    circleAverage_inv_rpow_ge_one (by omega : 3 ≤ n) (hp_unit x₁ hx₁) (hp_unit x₂ hx₂)
  have hgap_lt : 2 * Real.pi - 8 * Real.log 2 < (739 / 1000 : ℝ) :=
    two_pi_sub_eight_log_two_lt
  have hgap_nn : 0 ≤ 2 * Real.pi - 8 * Real.log 2 := by
    have h1 : Real.pi > 3 := Real.pi_gt_three
    have h2 : Real.log 2 < 0.7 := by
      have := Real.log_two_lt_d9
      linarith
    linarith
  have hU_le := h3 n (by omega : 2 ≤ n)
  -- Regime 2: Large critical-value diameter (739 / 800)^n ≤ δ
  by_cases hlarge : (739 / 800 : ℝ) ^ n ≤ δ
  · obtain ⟨h, _hh0, _hh_lo, hmass⟩ :=
      h2 n (by omega : 3 ≤ n) (4 / 5 : ℝ) (by norm_num) hLine p hp hdp hcp hp_unit
        x₁ x₂ hx₁ hx₂ hne12 0 1 (by norm_num) (by intro x hx; simpa using (hp_unit x hx).le)
    have hcomb : Erdos114.lemniscateLength (X ^ n - 1) +
        ENNReal.ofReal (2 * Real.pi * (((1 - (n : ℝ)⁻¹) / 2) ^ 2) * h ^ 2 +
          (4 / 5 : ℝ) * δ ^ ((n : ℝ)⁻¹) *
            Real.circleAverage (fun ξ : ℂ =>
              ‖1 - ξ * p.eval x₁‖ ^ (-(n : ℝ)⁻¹) *
              ‖1 - ξ * p.eval x₂‖ ^ (-(n : ℝ)⁻¹)) 0 1) ≤
        Erdos114.lemniscateLength (X ^ n - 1) + ENNReal.ofReal (2 * Real.pi - 8 * Real.log 2) :=
      ((add_le_add hlt.le le_rfl).trans hmass).trans hU_le
    have hreal := (ENNReal.ofReal_le_ofReal_iff hgap_nn).mp
      ((ENNReal.add_le_add_iff_left hmod_ne_top).mp hcomb)
    have hE1_nn : 0 ≤ 2 * Real.pi * (((1 - (n : ℝ)⁻¹) / 2) ^ 2) * h ^ 2 := by positivity
    have hδ_rpow : (739 / 800 : ℝ) ≤ δ ^ ((n : ℝ)⁻¹) := by
      have hr := Real.rpow_le_rpow (by positivity) hlarge (inv_nonneg.mpr hn_pos.le)
      have hsimp : ((739 / 800 : ℝ) ^ n) ^ ((n : ℝ)⁻¹) = (739 / 800 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hn_pos.ne',
          Real.rpow_one]
      rwa [hsimp] at hr
    have hM_ge : (739 / 1000 : ℝ) ≤ (4 / 5 : ℝ) * δ ^ ((n : ℝ)⁻¹) *
        Real.circleAverage (fun ξ : ℂ =>
          ‖1 - ξ * p.eval x₁‖ ^ (-(n : ℝ)⁻¹) *
          ‖1 - ξ * p.eval x₂‖ ^ (-(n : ℝ)⁻¹)) 0 1 := by
      calc (739 / 1000 : ℝ) = (4 / 5 : ℝ) * (739 / 800 : ℝ) * 1 := by ring
        _ ≤ (4 / 5 : ℝ) * δ ^ ((n : ℝ)⁻¹) * 1 := by linarith
        _ ≤ (4 / 5 : ℝ) * δ ^ ((n : ℝ)⁻¹) *
            Real.circleAverage (fun ξ : ℂ =>
              ‖1 - ξ * p.eval x₁‖ ^ (-(n : ℝ)⁻¹) *
              ‖1 - ξ * p.eval x₂‖ ^ (-(n : ℝ)⁻¹)) 0 1 :=
          mul_le_mul_of_nonneg_left hjensen (by positivity)
    linarith
  -- Regime 3: Intermediate critical-value diameter τ₀ < 2 τ₀ / (1 + τ₀²) < δ < (739 / 800)^n
  push Not at hlarge
  have hτ₀_lt_frac : τ₀ < 2 * τ₀ / (1 + τ₀ ^ 2) := by
    have hτ₀_lt1 : τ₀ < 1 := by
      dsimp only [τ₀]
      rw [inv_lt_one_iff₀]
      right
      nlinarith
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hτ₀_lt_δ : τ₀ < δ := hτ₀_lt_frac.trans hsmall
  have hδ_lt_ninth : δ < (1 / 9 : ℝ) := by
    have hq28 : (739 / 800 : ℝ) ^ n ≤ (739 / 800 : ℝ) ^ 28 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hnum : (739 / 800 : ℝ) ^ 28 < (1 / 9 : ℝ) := by norm_num
    linarith
  obtain ⟨hc_norm, hdisk⟩ :=
    unit_circle_arc_in_disk (hp_unit x₁ hx₁) (hp_unit x₂ hx₂) hdiam_eq hδ0 (by linarith)
  have hcrit_in_disk : ∀ x : ℂ, p.derivative.IsRoot x →
      ‖p.eval x - (p.eval x₁ + p.eval x₂) / 2‖ ≤ δ := by
    intro x hx
    exact hdisk (p.eval x) (hp_unit x hx)
      (by linarith [hdiam_le x x₁ hx hx₁]) (by linarith [hdiam_le x x₂ hx hx₂])
  obtain ⟨h, _hh0, hh_lo, hmass⟩ :=
    h2 n (by omega : 3 ≤ n) (4 / 5 : ℝ) (by norm_num) hLine p hp hdp hcp hp_unit
      x₁ x₂ hx₁ hx₂ hne12 ((p.eval x₁ + p.eval x₂) / 2) δ hδ0 hcrit_in_disk
  have hcomb : Erdos114.lemniscateLength (X ^ n - 1) +
      ENNReal.ofReal (2 * Real.pi * (((1 - (n : ℝ)⁻¹) / 2) ^ 2) * h ^ 2 +
        (4 / 5 : ℝ) * δ ^ ((n : ℝ)⁻¹) *
          Real.circleAverage (fun ξ : ℂ =>
            ‖1 - ξ * p.eval x₁‖ ^ (-(n : ℝ)⁻¹) *
            ‖1 - ξ * p.eval x₂‖ ^ (-(n : ℝ)⁻¹)) 0 1) ≤
      Erdos114.lemniscateLength (X ^ n - 1) + ENNReal.ofReal (2 * Real.pi - 8 * Real.log 2) :=
    ((add_le_add hlt.le le_rfl).trans hmass).trans hU_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff hgap_nn).mp
    ((ENNReal.add_le_add_iff_left hmod_ne_top).mp hcomb)
  let b : ℝ := (1 - (n : ℝ)⁻¹) / 2
  have hb_ge : (27 / 56 : ℝ) ≤ b := by
    dsimp only [b]
    have hinv : (n : ℝ)⁻¹ ≤ (1 / 28 : ℝ) := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hn_real
    linarith
  have hbc_gt : (7 / 15 : ℝ) < b * Real.sqrt (1 - δ ^ 2) := by
    have h1 : (80 / 81 : ℝ) < 1 - δ ^ 2 := by nlinarith
    have hsq : (7 / 15 : ℝ) ^ 2 < (b * Real.sqrt (1 - δ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hb2 : (27 / 56 : ℝ) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by norm_num) hb_ge 2
      nlinarith
    have hnn : 0 ≤ b * Real.sqrt (1 - δ ^ 2) := by positivity
    nlinarith
  have h2pib2 : (4 / 3 : ℝ) < 2 * Real.pi * b ^ 2 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hb2 : (27 / 56 : ℝ) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by norm_num) hb_ge 2
    nlinarith
  have hh_ge : (7 / 15 : ℝ) - Real.sqrt ((n : ℝ) / Real.pi) * δ ≤ h := by
    rw [hc_norm] at hh_lo
    dsimp only [b] at hbc_gt
    linarith
  have hh_sq : (1 / 2 : ℝ) * ((7 / 15 : ℝ) - Real.sqrt ((n : ℝ) / Real.pi) * δ) - (1 / 16 : ℝ) ≤
      h ^ 2 := by
    have hquad : h / 2 - (1 / 16 : ℝ) ≤ h ^ 2 := by nlinarith [sq_nonneg (h - (1 / 4 : ℝ))]
    linarith
  have hE1_ge : (4 / 3 : ℝ) * ((1 / 2 : ℝ) * ((7 / 15 : ℝ) - Real.sqrt ((n : ℝ) / Real.pi) * δ) -
      (1 / 16 : ℝ)) ≤ 2 * Real.pi * b ^ 2 * h ^ 2 := by
    calc (4 / 3 : ℝ) * ((1 / 2 : ℝ) * ((7 / 15 : ℝ) - Real.sqrt ((n : ℝ) / Real.pi) * δ) -
          (1 / 16 : ℝ))
        ≤ (4 / 3 : ℝ) * h ^ 2 := mul_le_mul_of_nonneg_left hh_sq (by norm_num)
      _ ≤ 2 * Real.pi * b ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_right h2pib2.le (sq_nonneg h)
  have hM_ge : (4 / 5 : ℝ) * δ ^ ((n : ℝ)⁻¹) ≤ (4 / 5 : ℝ) * δ ^ ((n : ℝ)⁻¹) *
      Real.circleAverage (fun ξ : ℂ =>
        ‖1 - ξ * p.eval x₁‖ ^ (-(n : ℝ)⁻¹) *
        ‖1 - ξ * p.eval x₂‖ ^ (-(n : ℝ)⁻¹)) 0 1 := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hjensen (by positivity : 0 ≤ (4 / 5 : ℝ) * δ ^ ((n : ℝ)⁻¹))
  have hg_gt := intermediate_g_gt hn hτ₀_lt_δ hlarge
  change 2 * Real.pi * b ^ 2 * h ^ 2 +
    (4 / 5 : ℝ) * δ ^ ((n : ℝ)⁻¹) *
      Real.circleAverage (fun ξ : ℂ =>
        ‖1 - ξ * p.eval x₁‖ ^ (-(n : ℝ)⁻¹) *
        ‖1 - ξ * p.eval x₂‖ ^ (-(n : ℝ)⁻¹)) 0 1 ≤ 2 * Real.pi - 8 * Real.log 2 at hreal
  linarith

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1

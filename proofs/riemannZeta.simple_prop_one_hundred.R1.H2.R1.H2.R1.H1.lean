import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Riemann Zeta Zeros Onion Layer 1 Husk (`Nd ≤ N` via Upper Half-Plane Identity Theorem)
-/

open ZetaZeros Filter
open scoped Topology BigOperators

lemma finite_dyadic_zeros {T : ℝ} (hT : 0 < T) :
    (nontrivialZeros riemannZeta T (2 * T)).Finite := by
  apply ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + 2 * T)).finite_riemannZeta_zeros).subset
  intro z hz
  obtain ⟨hz0, hr0, hr1, hi0, hi1⟩ := hz
  refine ⟨?_, hz0⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hr0, abs_of_pos (hT.trans hi0)] at h
  linarith

lemma upper_half_analytic : AnalyticOnNhd ℂ riemannZeta {z : ℂ | 0 < z.im} := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : DifferentiableOn ℂ riemannZeta {z : ℂ | 0 < z.im} := by
    intro z hz
    have hne1 : z ≠ 1 := by
      intro h1
      subst h1
      simp at hz
    exact (differentiableAt_riemannZeta hne1).differentiableWithinAt
  exact hdiff.analyticOnNhd hopen

lemma upper_half_preconnected : IsPreconnected {z : ℂ | 0 < z.im} := by
  have hconv : Convex ℝ {z : ℂ | 0 < z.im} := by
    intro a ha b hb u v hu hv huv
    change 0 < a.im at ha
    change 0 < b.im at hb
    change 0 < (u • a + v • b).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rcases lt_or_eq_of_le hu with hu' | rfl
    · have h1 : 0 < u * a.im := mul_pos hu' ha
      have h2 : 0 ≤ v * b.im := mul_nonneg hv hb.le
      linarith
    · have hv1 : v = 1 := by linarith
      subst hv1
      linarith
  exact hconv.isPreconnected

lemma order_pos_of_mem_nontrivialZeros {T : ℝ} (hT : 0 < T) {z : ℂ}
    (hz : z ∈ nontrivialZeros riemannZeta T (2 * T)) :
    1 ≤ analyticOrderNatAt riemannZeta z := by
  obtain ⟨hz0, _, _, hi0, _⟩ := hz
  have hzU : z ∈ {w : ℂ | 0 < w.im} := lt_trans hT hi0
  have hanal := upper_half_analytic z hzU
  have hne_zero : analyticOrderAt riemannZeta z ≠ 0 := by
    intro h0
    exact (hanal.analyticOrderAt_eq_zero.mp h0) hz0
  have hne_top : analyticOrderAt riemannZeta z ≠ ⊤ := by
    intro htop
    have hev : riemannZeta =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
    have hwU : (2 + Complex.I) ∈ {w : ℂ | 0 < w.im} := by simp
    have heq := upper_half_analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      upper_half_preconnected hzU hev hwU
    have hnz : riemannZeta (2 + Complex.I) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by norm_num)
    exact hnz heq
  have hnat_ne : analyticOrderNatAt riemannZeta z ≠ 0 := by
    unfold analyticOrderNatAt
    exact (ENat.toNat_eq_zero.not).mpr (not_or.mpr ⟨hne_zero, hne_top⟩)
  exact Nat.pos_of_ne_zero hnat_ne

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1.H1 := by
  classical
  intro T hT
  have hfin := finite_dyadic_zeros hT
  let Z := hfin.toFinset
  have hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) := hfin.coe_toFinset
  have hNd : Nd riemannZeta T (2 * T) = Z.card := by
    unfold Nd
    rw [← hZ, Set.ncard_coe_finset]
  have hN : N riemannZeta T (2 * T) = ∑ z ∈ Z, analyticOrderNatAt riemannZeta z := by
    unfold N Complex.zeroCountOn
    rw [← hZ, finsum_mem_coe_finset]
  rw [hNd, hN]
  calc
    Z.card = ∑ _z ∈ Z, 1 := by simp
    _ ≤ ∑ z ∈ Z, analyticOrderNatAt riemannZeta z := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hmem : z ∈ nontrivialZeros riemannZeta T (2 * T) := by
        rw [← hZ]
        exact Finset.mem_coe.mpr hz
      exact order_pos_of_mem_nontrivialZeros hT hmem

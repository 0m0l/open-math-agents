import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R2_H2_R1
import Mathlib

-- Step riemannZeta.simple_prop_one_hundred.R2.H2.R1.H1: hypothesis H1 of reduction riemannZeta.simple_prop_one_hundred.R2.H2.R1
-- Credit: @vavo

-- uses note #2662808
-- Conjugation and finite analytic order adapted from @ptc-prover-bot's Zeta23 material.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b1eb3df73dea896bad72d49729553f57e6c5c19/proofs/riemannZeta.simple_prop_one_hundred.R1.H2.R2.H3.lean
-- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
-- SPDX-License-Identifier: Apache-2.0

namespace WindowReflection
open Complex Set Filter Topology
open scoped ComplexConjugate

lemma riemannZeta_analyticOnNhd_compl_one : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
  intro s hs
  exact (differentiableAt_riemannZeta hs).differentiableWithinAt

lemma isConnected_compl_one : IsConnected ({1}ᶜ : Set ℂ) :=
  isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1

lemma analyticOrderAt_riemannZeta_ne_top {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta s ≠ ⊤ := by
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  refine riemannZeta_analyticOnNhd_compl_one.analyticOrderAt_ne_top_of_isPreconnected
    isConnected_compl_one.isPreconnected h2 hs ?_
  rw [(riemannZeta_analyticOnNhd_compl_one 2 h2).analyticOrderAt_eq_zero.mpr
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))]
  exact ENat.zero_ne_top

private lemma zeta_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    conj (riemannZeta (conj s)) = riemannZeta s := by
  have hs' : (1 : ℝ) < (conj s).re := by rwa [Complex.conj_re]
  rw [zeta_eq_tsum_one_div_nat_cpow hs', zeta_eq_tsum_one_div_nat_cpow hs]
  have hstar : star (∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star ((1 : ℂ) / (n : ℂ) ^ (conj s)) := tsum_star
  calc conj (∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star ((1 : ℂ) / (n : ℂ) ^ (conj s)) := hstar
    _ = ∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ s := by
        congr 1
        funext n
        have harg : ((n : ℂ)).arg ≠ Real.pi := by
          rw [Complex.natCast_arg]
          exact Ne.symm Real.pi_ne_zero
        have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
          have h := Complex.cpow_conj (n : ℂ) s harg
          rwa [Complex.conj_natCast] at h
        show star ((1 : ℂ) / (n : ℂ) ^ (conj s)) = 1 / (n : ℂ) ^ s
        rw [star_div₀, star_one, hpow]
        simp

theorem riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hU_conn : IsPreconnected ({(1 : ℂ)}ᶜ) :=
    (isPathConnected_compl_singleton_of_one_lt_rank hrank 1).isConnected.isPreconnected
  have hζ : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    exact (differentiableAt_riemannZeta (by simpa using hz)).differentiableWithinAt
  have hζt : AnalyticOnNhd ℂ (fun z => conj (riemannZeta (conj z))) ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    have hz1 : conj z ≠ 1 := by
      intro h
      have h2 := congrArg (starRingEnd ℂ) h
      simp only [Complex.conj_conj, map_one] at h2
      exact (by simpa using hz : z ≠ 1) h2
    have hd : DifferentiableAt ℂ riemannZeta (conj z) := differentiableAt_riemannZeta hz1
    have h3 := hd.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hagree : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (2 : ℂ)] riemannZeta := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      simp only [Set.mem_ofPred_eq]
      norm_num
    filter_upwards [hopen.mem_nhds h2] with z hz
    exact zeta_conj_of_one_lt_re hz
  have heq := hζt.eqOn_of_preconnected_of_eventuallyEq hζ hU_conn h2mem hagree
  have h3 : conj (riemannZeta (conj s)) = riemannZeta s := heq (by simpa using hs)
  calc riemannZeta (conj s) = conj (conj (riemannZeta (conj s))) := (Complex.conj_conj _).symm
    _ = conj (riemannZeta s) := by rw [h3]

private lemma order_pos {w : ℂ} (hw : w ≠ 1) (hz : riemannZeta w = 0) :
    0 < analyticOrderNatAt riemannZeta w := by
  have ha := riemannZeta_analyticOnNhd_compl_one w hw
  have hne := ha.analyticOrderAt_ne_zero.mpr hz
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (analyticOrderAt_riemannZeta_ne_top hw)
  unfold analyticOrderNatAt
  rw [← hn] at hne ⊢
  simp only [ENat.toNat_natCast, ne_eq, Nat.cast_eq_zero] at hne ⊢
  omega

end WindowReflection

open ZetaZeros WindowReflection
open scoped ComplexConjugate

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_one_hundred_R2_H2_R1.H1 := by
  classical
  intro T hT
  have hf : (nontrivialZeros riemannZeta T (2*T)).Finite := by
    apply (isCompact_closedBall (0 : ℂ) (1 + 2*T)).inter_riemannZetaZeros_finite.subset
    rintro z ⟨hz, h0, h1, hlo, hhi⟩
    refine ⟨?_, mem_riemannZetaZeros.mpr hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (Complex.norm_le_abs_re_add_abs_im z).trans
    rw [abs_of_pos h0, abs_of_pos (hT.trans hlo)]
    linarith
  refine ⟨hf.toFinset, hf.coe_toFinset, ?_⟩
  intro z hz hoff
  obtain ⟨hz0, h0, h1, hlo, hhi⟩ := hf.mem_toFinset.mp hz
  let w := conj (1 - z)
  have hr : w.re = 1 - z.re := by simp [w]
  have hi : w.im = z.im := by simp [w]
  have hne : z ≠ 1 := fun h => by simp [h] at h1
  have hs : 1 - z ≠ 1 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hn (n : ℕ) : z ≠ -↑n := by
    intro h
    simp [h] at h0
    exact (Nat.cast_nonneg n).not_gt h0
  have hw : riemannZeta w = 0 := by
    unfold w
    rw [WindowReflection.riemannZeta_conj hs, riemannZeta_one_sub hn hne, hz0]
    simp
  have hw1 : w ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hr
    linarith
  refine ⟨w, hf.mem_toFinset.mpr ⟨hw, by linarith, by linarith, by linarith, by linarith⟩,
    ?_, hi, WindowReflection.order_pos hw1 hw⟩
  intro h
  rw [h] at hr
  exact hoff (by linarith)

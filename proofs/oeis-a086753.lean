/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit 50ca731cf55d3a57f3f4355e9370930257692fcc).
Proof from @csjune (PR #202592, commit e7456b19e759b0bdb0da7538c68346ef315fe3e8).
Source: https://github.com/csjune/open-math-agents/blob/e7456b19e759b0bdb0da7538c68346ef315fe3e8/proofs/oeis-a086753.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a086753

-- Problem: A086753: Number of distinct entries in a slice of A046816.
-- Upstream: formal-conjectures statements/oeis-a086753.lean:0 (declaration OMA.S_oeis_a086753.main)
-- Credit: @csjune (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA_oeis_a086753

section Defs
open scoped Chebyshev

private noncomputable def zetaReg (s : ℂ) : ℂ :=
  if s = 1 then 1 else (s - 1) * riemannZeta s

private noncomputable def gPsi (z : ℂ) : ℂ :=
  if z = 0 then
    -1 - deriv zetaReg 1
  else
    -deriv riemannZeta (z + 1) / ((z + 1) * riemannZeta (z + 1)) - 1 / z

private noncomputable def fPsiReal (t : ℝ) : ℝ :=
  Real.exp (-t) * ψ (Real.exp t) - 1

private noncomputable def fPsi (t : ℝ) : ℂ :=
  (fPsiReal t : ℂ)

private noncomputable def gT (f : ℝ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))

private def sortedTriples (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter (fun p => p.1 ≤ p.2 ∧ p.1 + 2 * p.2 ≤ n)

private def factProd (n : ℕ) (p : ℕ × ℕ) : ℕ :=
  p.1.factorial * p.2.factorial * (n - p.1 - p.2).factorial

private def retainedTriples (n : ℕ) : Finset (ℕ × ℕ) :=
  (sortedTriples n).filter (fun p =>
    ∀ q ∈ sortedTriples n, factProd n p = factProd n q → p.1 + p.2 ≤ q.1 + q.2)

private def discardedTriples (n : ℕ) : Finset (ℕ × ℕ) :=
  (sortedTriples n).filter (fun p =>
    ∃ q ∈ sortedTriples n, factProd n p = factProd n q ∧ q.1 + q.2 < p.1 + p.2)

open scoped Classical in
private noncomputable def medShell (n D K H j : ℕ) : Finset (ℕ × ℕ) :=
  (discardedTriples n).filter (fun p =>
    n ≤ D * (p.2 - p.1) ∧
    ∃ r s : ℕ, 1 ≤ r ∧ r ≤ K * s ∧ H < s ∧ 2 ^ j * s ≤ n ∧ n < 2 ^ (j + 1) * s ∧
      2 * r + s ≤ p.2 - p.1 ∧
      (∏ i ∈ Finset.Icc 1 r, (p.1 + i)) * (∏ l ∈ Finset.Icc 1 s, ((n - p.1 - p.2) + l)) =
        ∏ l ∈ Finset.range (r + s), (p.2 - l))

end Defs

section PNT
open Complex Real Filter MeasureTheory Set Topology
open scoped Chebyshev ArithmeticFunction

private lemma Ioi_zero_inter_Ici_ae {a : ℝ} (ha : 0 ≤ a) :
    ((Ioi (0 : ℝ) ∩ Ici a : Set ℝ)) =ᵐ[volume] Ioi a := by
  have hsub : (Ioi (0 : ℝ) ∩ Ici a : Set ℝ) ⊆ Ioi a ∪ {a} := by
    intro t ht
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht.2) with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl hlt
  have hsup : Ioi a ⊆ (Ioi (0 : ℝ) ∩ Ici a : Set ℝ) :=
    fun t ht => ⟨lt_of_le_of_lt ha ht, Set.mem_Ici.mpr (le_of_lt ht)⟩
  refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
  · refine measure_mono_null (fun t ht => ?_) (measure_singleton a)
    rcases hsub ht.1 with hlt | heq
    · exact (ht.2 hlt).elim
    · exact heq
  · exact measure_mono_null (fun t ht => (ht.2 (hsup ht.1)).elim) measure_empty

private lemma integral_exp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) (a : ℝ) :
    ∫ t in Ioi a, Complex.exp (-z * (t : ℂ)) = Complex.exp (-z * (a : ℂ)) / z := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hderiv : ∀ t ∈ Ici a,
      HasDerivAt (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z) (Complex.exp (-z * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -z * (x : ℂ)) (-z) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-z * (x : ℂ))) ((-z) * Complex.exp (-z * (t : ℂ))) t :=
      (Complex.hasDerivAt_exp (-z * (t : ℂ))).scomp t h1
    have h3 : HasDerivAt (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z)
        (-((-z) * Complex.exp (-z * (t : ℂ))) / z) t := (h2.neg).div_const z
    refine h3.congr_deriv ?_
    have : -((-z) * Complex.exp (-z * ↑t)) / z = Complex.exp (-z * ↑t) * (z / z) := by ring
    rw [this, div_self hz0, mul_one]
  have htend : Tendsto (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ x : ℝ, ‖-Complex.exp (-z * (x : ℂ)) / z‖ = Real.exp (-z.re * x) / ‖z‖ := by
      intro x
      rw [norm_div, norm_neg, Complex.norm_exp]
      simp [Complex.mul_re]
    simp_rw [hnorm]
    have h1 : Tendsto (fun x : ℝ => Real.exp (-z.re * x)) atTop (𝓝 0) := by
      have : Tendsto (fun x : ℝ => -z.re * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hz) tendsto_id
      exact Real.tendsto_exp_atBot.comp this
    simpa using h1.div_const ‖z‖
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Ioi a) := by
    have hcont : Continuous (fun t : ℝ => Complex.exp (-z * (t : ℂ))) := by fun_prop
    have hnorm_int : IntegrableOn (fun t : ℝ => Real.exp (-z.re * t)) (Ioi a) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) a
    refine Integrable.mono' hnorm_int hcont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [neg_div, neg_neg] using h

private lemma integral_Ioi_exp_neg_mul_norm {x : ℝ} (hx : 0 < x) (a : ℝ) :
    ∫ t in Ioi a, Real.exp (-x * t) = Real.exp (-x * a) / x := by
  have h := congrArg Complex.re (integral_exp_neg_mul_Ioi (z := (x : ℂ)) (by simpa using hx) a)
  have h1 : (∫ t in Ioi a, Complex.exp (-(x : ℂ) * (t : ℂ))).re =
      ∫ t in Ioi a, (Complex.exp (-(x : ℂ) * (t : ℂ))).re := by
    rw [← Complex.reCLM_apply]
    have hint : IntegrableOn (fun t : ℝ => Complex.exp (-(x : ℂ) * (t : ℂ))) (Ioi a) := by
      refine Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) a)
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (-(x : ℂ) * (t : ℂ))).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Complex.norm_exp]; simp
    exact (Complex.reCLM.integral_comp_comm hint).symm
  rw [h1] at h
  have h2 : ∀ t : ℝ, (Complex.exp (-(x : ℂ) * (t : ℂ))).re = Real.exp (-x * t) := by
    intro t
    have : -(x : ℂ) * (t : ℂ) = ((-x * t : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_exp, Complex.ofReal_re]
  simp_rw [h2] at h
  rw [h]
  have : -(x : ℂ) * (a : ℂ) = ((-x * a : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← Complex.ofReal_exp, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma psi_exp_eq_tsum (t : ℝ) :
    (ψ (Real.exp t) : ℂ) = ∑' n : ℕ, if 1 ≤ n ∧ (n : ℝ) ≤ Real.exp t then (Λ n : ℂ) else 0 := by
  rw [Chebyshev.psi]
  rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊Real.exp t⌋₊)]
  · push_cast
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Ioc] at hn
    have h1 : 1 ≤ n := hn.1
    have h2 : (n : ℝ) ≤ Real.exp t := (Nat.le_floor_iff (Real.exp_nonneg t)).mp hn.2
    simp [h1, h2]
  · intro n hn
    simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
    split_ifs with h
    · exfalso
      rcases hn with h0 | hgt
      · omega
      · have := (Nat.le_floor_iff (Real.exp_nonneg t)).mpr h.2
        omega
    · rfl

private lemma laplace_psi_eq {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * ψ (Real.exp t) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) =
      -deriv riemannZeta (z + 1) / ((z + 1) * riemannZeta (z + 1)) := by
  set s : ℂ := z + 1
  have hs : 1 < s.re := by simp [s]; linarith
  have hs0 : 0 < s.re := by linarith
  have hterm : ∀ t : ℝ,
      ((Real.exp (-t) * ψ (Real.exp t) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) =
        ∑' n : ℕ, (if 1 ≤ n ∧ (n : ℝ) ≤ Real.exp t then (Λ n : ℂ) * Complex.exp (-s * (t : ℂ)) else 0) := by
    intro t
    rw [Complex.ofReal_mul, psi_exp_eq_tsum t]
    have hmul : (Real.exp (-t) : ℂ) * Complex.exp (-z * (t : ℂ)) = Complex.exp (-s * (t : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; simp [s]; ring
    rw [mul_comm (Real.exp (-t) : ℂ), mul_assoc, hmul, ← tsum_mul_right]
    congr 1; ext n; split_ifs <;> ring
  simp_rw [hterm]
  have hF_eq : ∀ n : ℕ, 1 ≤ n →
      (fun t : ℝ => if 1 ≤ n ∧ (n : ℝ) ≤ Real.exp t then (Λ n : ℂ) * Complex.exp (-s * (t : ℂ)) else 0) =
      (Ici (Real.log n)).indicator (fun t : ℝ => (Λ n : ℂ) * Complex.exp (-s * (t : ℂ))) := by
    intro n hn
    ext t
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Set.indicator, Set.mem_Ici, hn, true_and, Real.log_le_iff_le_exp hn_pos]
  have hInt_n : ∀ n : ℕ,
      IntegrableOn (fun t : ℝ => if 1 ≤ n ∧ (n : ℝ) ≤ Real.exp t then (Λ n : ℂ) * Complex.exp (-s * (t : ℂ)) else 0)
        (Ioi (0 : ℝ)) := by
    intro n
    by_cases hn : 1 ≤ n
    · rw [hF_eq n hn]
      have hsub : IntegrableOn (fun t : ℝ => (Λ n : ℂ) * Complex.exp (-s * (t : ℂ))) (Ioi (0 : ℝ)) := by
        refine (Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs0) 0)
          (by fun_prop : Continuous fun t : ℝ => Complex.exp (-s * (t : ℂ))).aestronglyMeasurable ?_).const_mul _
        filter_upwards with t
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      exact hsub.indicator measurableSet_Ici
    · simp [hn]
  have hInt_val : ∀ n : ℕ,
      ∫ t in Ioi (0 : ℝ), (if 1 ≤ n ∧ (n : ℝ) ≤ Real.exp t then (Λ n : ℂ) * Complex.exp (-s * (t : ℂ)) else 0) =
        LSeries.term (fun k => (Λ k : ℂ)) s n / s := by
    intro n
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
      rw [hF_eq n hn1, MeasureTheory.setIntegral_indicator measurableSet_Ici,
        MeasureTheory.setIntegral_congr_set (Ioi_zero_inter_Ici_ae hlog_nonneg),
        MeasureTheory.integral_const_mul, integral_exp_neg_mul_Ioi hs0 (Real.log n),
        LSeries.term_of_ne_zero hn]
      have hcpow : Complex.exp (-s * (Real.log n : ℂ)) = ((n : ℂ) ^ s)⁻¹ := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), ← Complex.exp_neg,
          ← Complex.ofReal_natCast, ← Complex.ofReal_log (le_of_lt hn_pos)]
        congr 1; ring
      rw [hcpow]
      ring
  have hNorm_val : ∀ n : ℕ,
      ∫ t in Ioi (0 : ℝ), ‖if 1 ≤ n ∧ (n : ℝ) ≤ Real.exp t then (Λ n : ℂ) * Complex.exp (-s * (t : ℂ)) else 0‖ =
        ‖LSeries.term (fun k => (Λ k : ℂ)) s n‖ / s.re := by
    intro n
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
      have hpt : ∀ t : ℝ,
          ‖if 1 ≤ n ∧ (n : ℝ) ≤ Real.exp t then (Λ n : ℂ) * Complex.exp (-s * (t : ℂ)) else 0‖ =
            (Ici (Real.log n)).indicator (fun t : ℝ => Λ n * Real.exp (-s.re * t)) t := by
        intro t
        simp only [Set.indicator, Set.mem_Ici, hn1, true_and, Real.log_le_iff_le_exp hn_pos]
        split_ifs
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Complex.norm_exp]
          simp [Complex.mul_re]
        · simp
      simp_rw [hpt]
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ici,
        MeasureTheory.setIntegral_congr_set (Ioi_zero_inter_Ici_ae hlog_nonneg),
        MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_mul_norm hs0 (Real.log n),
        LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hexp : Real.exp (-s.re * Real.log n) = ((n : ℝ) ^ s.re)⁻¹ := by
        rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
        congr 1; ring
      rw [hexp]
      ring
  have hSumm : Summable (fun n : ℕ =>
      ∫ t in Ioi (0 : ℝ), ‖if 1 ≤ n ∧ (n : ℝ) ≤ Real.exp t then (Λ n : ℂ) * Complex.exp (-s * (t : ℂ)) else 0‖) := by
    simp_rw [hNorm_val]
    have hL : LSeriesSummable (fun k => (Λ k : ℂ)) s := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    exact (hL.norm).div_const s.re
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hInt_n hSumm]
  simp_rw [hInt_val, tsum_div_const]
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  change LSeries (fun k => (Λ k : ℂ)) s / s = _
  rw [hL]
  ring

private lemma fPsiReal_measurable : Measurable fPsiReal := by
  have hpsi : Measurable (fun t : ℝ => ψ (Real.exp t)) := by
    have hmono : Monotone (fun t : ℝ => ψ (Real.exp t)) :=
      fun _ _ hab => Chebyshev.psi_mono (Real.exp_le_exp.mpr hab)
    exact hmono.measurable
  exact ((Real.continuous_exp.comp continuous_neg).measurable.mul hpsi).sub measurable_const

private lemma fPsi_measurable : Measurable fPsi :=
  Complex.continuous_ofReal.measurable.comp fPsiReal_measurable

private lemma fPsiReal_bound (t : ℝ) : |fPsiReal t| ≤ Real.log 4 + 5 := by
  dsimp [fPsiReal]
  have h1 : 0 ≤ Real.exp (-t) * ψ (Real.exp t) :=
    mul_nonneg (Real.exp_nonneg _) (Chebyshev.psi_nonneg _)
  have h2 : Real.exp (-t) * ψ (Real.exp t) ≤ Real.log 4 + 4 := by
    have hle := Chebyshev.psi_le_const_mul_self (Real.exp_nonneg t)
    calc Real.exp (-t) * ψ (Real.exp t)
        ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
      _ = (Real.log 4 + 4) * (Real.exp (-t) * Real.exp t) := by ring
      _ = Real.log 4 + 4 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private lemma fPsi_bound (t : ℝ) : ‖fPsi t‖ ≤ Real.log 4 + 5 := by
  rw [fPsi, Complex.norm_real, Real.norm_eq_abs]
  exact fPsiReal_bound t

private lemma laplace_fPsi_eq {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), fPsi t * Complex.exp (-z * (t : ℂ)) = gPsi z := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hsplit : ∀ t : ℝ,
      fPsi t * Complex.exp (-z * (t : ℂ)) =
        ((Real.exp (-t) * ψ (Real.exp t) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) -
        Complex.exp (-z * (t : ℂ)) := by
    intro t; simp [fPsi, fPsiReal, sub_mul]
  simp_rw [hsplit]
  have hInt2 : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Ioi (0 : ℝ)) := by
    refine Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0)
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * (t : ℂ))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hInt1 : IntegrableOn (fun t : ℝ => ((Real.exp (-t) * ψ (Real.exp t) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)))
      (Ioi (0 : ℝ)) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ =>
        ((Real.exp (-t) * ψ (Real.exp t) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))) (volume.restrict (Ioi 0)) := by
      have h1 : Measurable (fun t : ℝ => ((Real.exp (-t) * ψ (Real.exp t) : ℝ) : ℂ)) := by
        have hsum : (fun t : ℝ => ((Real.exp (-t) * ψ (Real.exp t) : ℝ) : ℂ)) = fun t => fPsi t + 1 := by
          ext t; simp [fPsi, fPsiReal]
        rw [hsum]
        exact fPsi_measurable.add measurable_const
      exact (h1.mul (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * (t : ℂ))).measurable).aestronglyMeasurable
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul (Real.log 4 + 4)) hmeas ?_
    filter_upwards with t
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Chebyshev.psi_nonneg _)),
      Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      mul_zero, sub_zero]
    have hle := Chebyshev.psi_le_const_mul_self (Real.exp_nonneg t)
    have hmul : Real.exp (-t) * ψ (Real.exp t) ≤ Real.log 4 + 4 := by
      calc Real.exp (-t) * ψ (Real.exp t)
          ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
        _ = (Real.log 4 + 4) * (Real.exp (-t) * Real.exp t) := by ring
        _ = Real.log 4 + 4 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
  rw [MeasureTheory.integral_sub hInt1 hInt2, laplace_psi_eq hz, integral_exp_neg_mul_Ioi hz 0]
  simp [gPsi, hz0]

private lemma zetaReg_analyticAt_one : AnalyticAt ℂ zetaReg 1 := by
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s ≠ 1 := hs
    have hEq : zetaReg =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      simp [zetaReg, hw]
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hne)).congr_of_eventuallyEq hEq
  · rw [ContinuousAt, zetaReg, if_pos rfl, Metric.tendsto_nhds]
    intro ε hε
    have hres := Metric.tendsto_nhds.mp riemannZeta_residue_one ε hε
    rw [Filter.eventually_iff_exists_mem] at hres ⊢
    rcases hres with ⟨S, hS, hSε⟩
    rw [mem_nhdsWithin] at hS
    rcases hS with ⟨U, hUopen, h1U, hUS⟩
    refine ⟨U, hUopen.mem_nhds h1U, fun s hs => ?_⟩
    by_cases hs1 : s = 1
    · subst hs1; simp [zetaReg, hε]
    · simpa [zetaReg, hs1] using hSε s (hUS ⟨hs, hs1⟩)

private lemma analyticAt_comp_add_one {F : ℂ → ℂ} {z : ℂ} (hF : AnalyticAt ℂ F (z + 1)) :
    AnalyticAt ℂ (fun w : ℂ => F (w + 1)) z :=
  AnalyticAt.comp (g := F) (f := fun w : ℂ => w + 1) hF (analyticAt_id.add analyticAt_const)

private lemma gPsi_analyticAt {z : ℂ} (hz : 0 ≤ z.re) : AnalyticAt ℂ gPsi z := by
  by_cases hz0 : z = 0
  · subst hz0
    have hreg : AnalyticAt ℂ (fun w : ℂ => zetaReg (w + 1)) 0 :=
      analyticAt_comp_add_one (by simpa using zetaReg_analyticAt_one)
    have hderiv_an : AnalyticAt ℂ (fun w : ℂ => deriv zetaReg (w + 1)) 0 :=
      analyticAt_comp_add_one (by simpa using zetaReg_analyticAt_one.deriv)
    have hden_ne : ((0 : ℂ) + 1) * zetaReg ((0 : ℂ) + 1) ≠ 0 := by simp [zetaReg]
    have haux : AnalyticAt ℂ (fun w : ℂ => -1 / (w + 1) - deriv zetaReg (w + 1) / ((w + 1) * zetaReg (w + 1))) 0 := by
      refine ((analyticAt_const.div (analyticAt_id.add analyticAt_const) (by norm_num)).sub ?_)
      exact hderiv_an.div ((analyticAt_id.add analyticAt_const).mul hreg) hden_ne
    refine haux.congr ?_
    have hball : ∀ᶠ w in 𝓝 (0 : ℂ), w + 1 ≠ 0 ∧ riemannZeta (w + 1) ≠ 0 := by
      have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w + 1 ≠ 0 :=
        (continuous_id.add continuous_const).continuousAt.eventually_ne (by norm_num)
      have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), zetaReg (w + 1) ≠ 0 :=
        hreg.continuousAt.eventually_ne (by simp [zetaReg])
      filter_upwards [h1, h2] with w hw1 hw2
      refine ⟨hw1, ?_⟩
      by_cases hw0 : w = 0
      · subst hw0; simp [riemannZeta_ne_zero_of_one_le_re]
      · have hne : w + 1 ≠ 1 := by intro h; apply hw0; linear_combination h
        have hzv : zetaReg (w + 1) = w * riemannZeta (w + 1) := by simp [zetaReg, hne]
        intro hz; rw [hz, mul_zero] at hzv; exact hw2 hzv
    filter_upwards [hball] with w ⟨hw1, hwz⟩
    by_cases hw0 : w = 0
    · subst hw0; simp [gPsi, zetaReg]
    · have hne : w + 1 ≠ 1 := by intro h; apply hw0; linear_combination h
      have hreg_eq : zetaReg =ᶠ[𝓝 (w + 1)] fun s => (s - 1) * riemannZeta s := by
        filter_upwards [isOpen_ne.mem_nhds hne] with s hs
        simp [zetaReg, hs]
      have hd : deriv zetaReg (w + 1) = riemannZeta (w + 1) + w * deriv riemannZeta (w + 1) := by
        rw [hreg_eq.deriv_eq]
        have h1 : HasDerivAt (fun s : ℂ => s - 1) 1 (w + 1) := (hasDerivAt_id (w + 1)).sub_const 1
        have h2 : HasDerivAt riemannZeta (deriv riemannZeta (w + 1)) (w + 1) :=
          (differentiableAt_riemannZeta hne).hasDerivAt
        have h3 : HasDerivAt (fun s : ℂ => (s - 1) * riemannZeta s)
            (1 * riemannZeta (w + 1) + (w + 1 - 1) * deriv riemannZeta (w + 1)) (w + 1) := h1.mul h2
        simpa [add_sub_cancel_right] using h3.deriv
      have hval : zetaReg (w + 1) = w * riemannZeta (w + 1) := by simp [zetaReg, hne]
      simp only [gPsi, hw0, ↓reduceIte]
      rw [hd, hval]
      field_simp [hw0, hw1, hwz]
      ring
  · have hne : z + 1 ≠ 1 := by intro h; apply hz0; linear_combination h
    have hne0 : z + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    have hzre : 1 ≤ (z + 1).re := by simp; linarith
    have hzne : riemannZeta (z + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hzre
    have hzeta_an : AnalyticAt ℂ riemannZeta (z + 1) :=
      analyticOn_riemannZeta (z + 1) hne
    have hcomp_z : AnalyticAt ℂ (fun w : ℂ => riemannZeta (w + 1)) z :=
      analyticAt_comp_add_one hzeta_an
    have hcomp_dz : AnalyticAt ℂ (fun w : ℂ => deriv riemannZeta (w + 1)) z :=
      analyticAt_comp_add_one hzeta_an.deriv
    have haux : AnalyticAt ℂ (fun w : ℂ => -deriv riemannZeta (w + 1) / ((w + 1) * riemannZeta (w + 1)) - 1 / w) z := by
      refine (hcomp_dz.neg.div ((analyticAt_id.add analyticAt_const).mul hcomp_z) (mul_ne_zero hne0 hzne)).sub ?_
      exact analyticAt_const.div analyticAt_id hz0
    refine haux.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    simp [gPsi, hw]

private lemma semicircle_integral_eq_vertical {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, ‖z‖ ≤ R → 0 ≤ z.re → AnalyticAt ℂ F z) :
    (∫ phi in (-Real.pi / 2)..(Real.pi / 2),
        Complex.I * (R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)) *
          F ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)))) =
      Complex.I * ∫ y in (-R)..R, F ((y : ℂ) * Complex.I) := by
  let zf : ℝ → ℝ → ℂ := fun r phi => (r : ℂ) * Complex.exp (Complex.I * (phi : ℂ))
  let G : ℝ → ℝ → ℂ := fun r phi =>
    Complex.I * Complex.exp (Complex.I * (phi : ℂ)) * (F (zf r phi) + zf r phi * deriv F (zf r phi))
  have hmem : ∀ r ∈ uIcc (0 : ℝ) R, ∀ phi ∈ uIcc (-Real.pi / 2) (Real.pi / 2),
      ‖zf r phi‖ ≤ R ∧ 0 ≤ (zf r phi).re := by
    intro r hr phi hphi
    rw [uIcc_of_le hR.le] at hr
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hphi
    have hnorm : ‖zf r phi‖ = r := by
      simp only [zf, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
      have : ‖Complex.exp (Complex.I * (phi : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [this, mul_one]
    have hre : (zf r phi).re = r * Real.cos phi := by
      simp only [zf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [mul_comm Complex.I (phi : ℂ), Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact ⟨hnorm.le.trans hr.2, hre ▸ mul_nonneg hr.1 (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hphi.1], hphi.2⟩)⟩
  have hGcont : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2)
      (uIcc (0 : ℝ) R ×ˢ uIcc (-Real.pi / 2) (Real.pi / 2)) := by
    intro p hp
    have hm := hmem p.1 hp.1 p.2 hp.2
    have hAn : AnalyticAt ℂ F (zf p.1 p.2) := hF _ hm.1 hm.2
    have hzf : Continuous (fun q : ℝ × ℝ => zf q.1 q.2) := by
      dsimp [zf]; fun_prop
    have h1 : ContinuousAt (fun q : ℝ × ℝ => F (zf q.1 q.2)) p :=
      ContinuousAt.comp (f := fun q : ℝ × ℝ => zf q.1 q.2) hAn.continuousAt hzf.continuousAt
    have h2 : ContinuousAt (fun q : ℝ × ℝ => deriv F (zf q.1 q.2)) p :=
      ContinuousAt.comp (f := fun q : ℝ × ℝ => zf q.1 q.2) hAn.deriv.continuousAt hzf.continuousAt
    have h3 : ContinuousAt (fun q : ℝ × ℝ => G q.1 q.2) p := by
      dsimp [G]
      exact ((continuousAt_const.mul (by fun_prop : Continuous fun q : ℝ × ℝ => Complex.exp (Complex.I * (q.2 : ℂ))).continuousAt).mul
        (h1.add (hzf.continuousAt.mul h2)))
    exact h3.continuousWithinAt
  have hswap : (∫ phi in (-Real.pi / 2)..(Real.pi / 2), ∫ r in (0 : ℝ)..R, G r phi) =
      ∫ r in (0 : ℝ)..R, ∫ phi in (-Real.pi / 2)..(Real.pi / 2), G r phi := by
    have hpi_le : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    simp_rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hpi_le]
    symm
    have hIntProd : Integrable (Function.uncurry G) ((volume.restrict (Ioc (0 : ℝ) R)).prod (volume.restrict (Ioc (-Real.pi / 2) (Real.pi / 2)))) := by
      rw [Measure.prod_restrict]
      have hsub : Ioc (0 : ℝ) R ×ˢ Ioc (-Real.pi / 2) (Real.pi / 2) ⊆
          Icc (0 : ℝ) R ×ˢ Icc (-Real.pi / 2) (Real.pi / 2) :=
        Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
      have hc : ContinuousOn (Function.uncurry G) (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi / 2) (Real.pi / 2)) := by
        have hG' := hGcont
        rw [uIcc_of_le hR.le, uIcc_of_le hpi_le] at hG'
        exact hG'
      exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
    exact MeasureTheory.integral_integral_swap hIntProd
  have hInnerR : ∀ phi ∈ uIcc (-Real.pi / 2) (Real.pi / 2),
      (∫ r in (0 : ℝ)..R, G r phi) =
        Complex.I * (R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)) * F (zf R phi) := by
    intro phi hphi
    have hder : ∀ r ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ) * Complex.exp (Complex.I * (phi : ℂ)) * F (zf x phi))
          (G r phi) r := by
      intro r hr
      have hm := hmem r hr phi hphi
      have hFz : HasDerivAt F (deriv F (zf r phi)) (zf r phi) := (hF _ hm.1 hm.2).differentiableAt.hasDerivAt
      have hz_der : HasDerivAt (fun x : ℝ => zf x phi) (Complex.exp (Complex.I * (phi : ℂ))) r := by
        simpa [zf] using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (Complex.exp (Complex.I * (phi : ℂ)))
      have hFcomp : HasDerivAt (fun x : ℝ => F (zf x phi)) (Complex.exp (Complex.I * (phi : ℂ)) * deriv F (zf r phi)) r :=
        hFz.scomp r hz_der
      have hpre : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ) * Complex.exp (Complex.I * (phi : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (phi : ℂ))) r := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := r)).const_mul Complex.I).mul_const (Complex.exp (Complex.I * (phi : ℂ)))
        simpa using this
      refine (hpre.mul hFcomp).congr_deriv ?_
      dsimp [G, zf]; ring
    have hint : IntervalIntegrable (fun r => G r phi) volume 0 R := by
      refine ContinuousOn.intervalIntegrable (fun r hr => ?_)
      have hcont := hGcont (r, phi) ⟨hr, hphi⟩
      have hcomp : ContinuousWithinAt (fun x : ℝ => (x, phi)) (uIcc (0 : ℝ) R) r :=
        continuousWithinAt_id.prodMk continuousWithinAt_const
      exact ContinuousWithinAt.comp (f := fun x : ℝ => (x, phi)) (g := fun p : ℝ × ℝ => G p.1 p.2)
        hcont hcomp (fun x hx => ⟨hx, hphi⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    simp
  have hInnerT : ∀ r ∈ uIcc (0 : ℝ) R,
      (∫ phi in (-Real.pi / 2)..(Real.pi / 2), G r phi) =
        Complex.I * (F ((r : ℂ) * Complex.I) + F (-(r : ℂ) * Complex.I)) := by
    intro r hr
    have hder : ∀ phi ∈ uIcc (-Real.pi / 2) (Real.pi / 2),
        HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)) * F (zf r t)) (G r phi) phi := by
      intro phi hphi
      have hm := hmem r hr phi hphi
      have hFz : HasDerivAt F (deriv F (zf r phi)) (zf r phi) := (hF _ hm.1 hm.2).differentiableAt.hasDerivAt
      have he_der : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (phi : ℂ))) phi := by
        have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I phi := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := phi)).const_mul Complex.I
        exact (Complex.hasDerivAt_exp _).scomp phi h1
      have hz_der : HasDerivAt (fun t : ℝ => zf r t) ((r : ℂ) * (Complex.I * Complex.exp (Complex.I * (phi : ℂ)))) phi :=
        he_der.const_mul (r : ℂ)
      have hFcomp : HasDerivAt (fun t : ℝ => F (zf r t))
          (((r : ℂ) * (Complex.I * Complex.exp (Complex.I * (phi : ℂ)))) * deriv F (zf r phi)) phi :=
        hFz.scomp phi hz_der
      refine (he_der.mul hFcomp).congr_deriv ?_
      dsimp [G, zf]; ring
    have hint : IntervalIntegrable (fun phi => G r phi) volume (-Real.pi / 2) (Real.pi / 2) := by
      refine ContinuousOn.intervalIntegrable (fun phi hphi => ?_)
      have hcont := hGcont (r, phi) ⟨hr, hphi⟩
      have hcomp : ContinuousWithinAt (fun t : ℝ => (r, t)) (uIcc (-Real.pi / 2) (Real.pi / 2)) phi :=
        continuousWithinAt_const.prodMk continuousWithinAt_id
      exact ContinuousWithinAt.comp (f := fun t : ℝ => (r, t)) (g := fun p : ℝ × ℝ => G p.1 p.2)
        hcont hcomp (fun t ht => ⟨hr, ht⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    have hp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp
    have hm' : Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [neg_div]
    dsimp [zf]
    rw [hp, hm']
    ring_nf
  have hLHS : (∫ phi in (-Real.pi / 2)..(Real.pi / 2),
        Complex.I * (R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)) * F (zf R phi)) =
      ∫ phi in (-Real.pi / 2)..(Real.pi / 2), ∫ r in (0 : ℝ)..R, G r phi := by
    symm
    exact intervalIntegral.integral_congr (fun phi hphi => hInnerR phi hphi)
  have hRHS : (∫ r in (0 : ℝ)..R, ∫ phi in (-Real.pi / 2)..(Real.pi / 2), G r phi) =
      Complex.I * ∫ y in (-R)..R, F ((y : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_congr (fun r hr => hInnerT r hr), intervalIntegral.integral_const_mul]
    congr 1
    have hcont : ContinuousOn (fun y : ℝ => F ((y : ℂ) * Complex.I)) (uIcc (-R) R) := by
      intro y hy
      rw [uIcc_of_le (by linarith)] at hy
      have hnorm : ‖(y : ℂ) * Complex.I‖ ≤ R := by simp [abs_le.mpr hy]
      have hre : ((y : ℂ) * Complex.I).re = 0 := by simp
      have hAn := hF _ hnorm (le_of_eq hre.symm)
      exact (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) * Complex.I) hAn.continuousAt (by fun_prop)).continuousWithinAt
    have hint1 : IntervalIntegrable (fun y : ℝ => F ((y : ℂ) * Complex.I)) volume (-R) 0 :=
      (hcont.mono (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hR.le⟩))).intervalIntegrable
    have hint2 : IntervalIntegrable (fun y : ℝ => F ((y : ℂ) * Complex.I)) volume 0 R :=
      (hcont.mono (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hR.le⟩) right_mem_uIcc)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hneg : (∫ y in (-R)..(0 : ℝ), F ((y : ℂ) * Complex.I)) =
        ∫ r in (0 : ℝ)..R, F (-(r : ℂ) * Complex.I) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) (f := fun y : ℝ => F ((y : ℂ) * Complex.I))
      simp only [neg_zero] at h
      rw [← h]
      congr 1; ext r; push_cast; ring_nf
    have hint_neg : IntervalIntegrable (fun r : ℝ => F (-(r : ℂ) * Complex.I)) volume 0 R := by
      have hcont_neg : ContinuousOn (fun r : ℝ => F (-(r : ℂ) * Complex.I)) (uIcc 0 R) := by
        have h1 : ContinuousOn (fun r : ℝ => F (((-r : ℝ) : ℂ) * Complex.I)) (uIcc 0 R) :=
          hcont.comp continuous_neg.continuousOn (fun r hr => by
            rw [uIcc_of_le hR.le] at hr
            rw [uIcc_of_le (by linarith)]
            exact ⟨by linarith [hr.2], by linarith [hr.1]⟩)
        refine h1.congr (fun r _ => ?_)
        simp
      exact hcont_neg.intervalIntegrable
    rw [hneg, add_comm, ← intervalIntegral.integral_add hint2 hint_neg]
  rw [hLHS, hswap, hRHS]

private lemma rect_left_inv_integral {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    -(∫ x in (-δ)..(0 : ℝ), (1 : ℂ) / ((x : ℂ) - (R : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-R)..R, (1 : ℂ) / (-(δ : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ x in (-δ)..(0 : ℝ), (1 : ℂ) / ((x : ℂ) + (R : ℂ) * Complex.I)) =
    -(Real.pi * Complex.I) := by
  let L : ℂ → ℂ := fun z => Complex.log (-z)
  have hLder : ∀ z : ℂ, -z ∈ Complex.slitPlane → HasDerivAt L (1 / z) z := by
    intro z hz
    have h1 := (Complex.hasDerivAt_log hz).comp z (hasDerivAt_neg z)
    refine h1.congr_deriv ?_
    have hz0 : z ≠ 0 := by intro h; subst h; simp [Complex.slitPlane] at hz
    have : (-z)⁻¹ * (-1 : ℂ) = 1 / z := by
      rw [inv_neg, neg_mul_neg, mul_one, one_div]
    exact this
  have hBot : (∫ x in (-δ)..(0 : ℝ), (1 : ℂ) / ((x : ℂ) - (R : ℂ) * Complex.I)) =
      L (-(R : ℂ) * Complex.I) - L (-(δ : ℂ) - (R : ℂ) * Complex.I) := by
    have hder : ∀ x ∈ uIcc (-δ) (0 : ℝ),
        HasDerivAt (fun t : ℝ => L ((t : ℂ) - (R : ℂ) * Complex.I)) (1 / ((x : ℂ) - (R : ℂ) * Complex.I)) x := by
      intro x _
      have hslit : -((x : ℂ) - (R : ℂ) * Complex.I) ∈ Complex.slitPlane := by
        right; simp [hR.ne']
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) - (R : ℂ) * Complex.I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const ((R : ℂ) * Complex.I)
      refine ((hLder _ hslit).scomp x h1).congr_deriv ?_
      simp
    have hint : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) - (R : ℂ) * Complex.I)) volume (-δ) 0 := by
      refine ContinuousOn.intervalIntegrable (fun x _ => ?_)
      have hne : (x : ℂ) - (R : ℂ) * Complex.I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      exact (continuousAt_const.div ((Complex.continuous_ofReal.continuousAt).sub continuousAt_const) hne).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    simp
  have hTop : (∫ x in (-δ)..(0 : ℝ), (1 : ℂ) / ((x : ℂ) + (R : ℂ) * Complex.I)) =
      L ((R : ℂ) * Complex.I) - L (-(δ : ℂ) + (R : ℂ) * Complex.I) := by
    have hder : ∀ x ∈ uIcc (-δ) (0 : ℝ),
        HasDerivAt (fun t : ℝ => L ((t : ℂ) + (R : ℂ) * Complex.I)) (1 / ((x : ℂ) + (R : ℂ) * Complex.I)) x := by
      intro x _
      have hslit : -((x : ℂ) + (R : ℂ) * Complex.I) ∈ Complex.slitPlane := by
        right; simp [hR.ne']
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (R : ℂ) * Complex.I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((R : ℂ) * Complex.I)
      refine ((hLder _ hslit).scomp x h1).congr_deriv ?_
      simp
    have hint : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (R : ℂ) * Complex.I)) volume (-δ) 0 := by
      refine ContinuousOn.intervalIntegrable (fun x _ => ?_)
      have hne : (x : ℂ) + (R : ℂ) * Complex.I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      exact (continuousAt_const.div ((Complex.continuous_ofReal.continuousAt).add continuousAt_const) hne).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    simp
  have hLeft : Complex.I * (∫ y in (-R)..R, (1 : ℂ) / (-(δ : ℂ) + (y : ℂ) * Complex.I)) =
      L (-(δ : ℂ) + (R : ℂ) * Complex.I) - L (-(δ : ℂ) - (R : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    have hder : ∀ y ∈ uIcc (-R) R,
        HasDerivAt (fun t : ℝ => L (-(δ : ℂ) + (t : ℂ) * Complex.I))
          (Complex.I * (1 / (-(δ : ℂ) + (y : ℂ) * Complex.I))) y := by
      intro y _
      have hslit : -(-(δ : ℂ) + (y : ℂ) * Complex.I) ∈ Complex.slitPlane := by
        left; simp [hδ]
      have h1 : HasDerivAt (fun t : ℝ => -(δ : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (-(δ : ℂ))
      exact (hLder _ hslit).scomp y h1
    have hint : IntervalIntegrable (fun y : ℝ => Complex.I * (1 / (-(δ : ℂ) + (y : ℂ) * Complex.I))) volume (-R) R := by
      refine ContinuousOn.intervalIntegrable (fun y _ => ?_)
      have hne : -(δ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      exact (continuousAt_const.mul (continuousAt_const.div
        (continuousAt_const.add ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const)) hne)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    simp [sub_eq_add_neg]
  rw [hBot, hTop, hLeft]
  have htel : -(L (-(R : ℂ) * Complex.I) - L (-(δ : ℂ) - (R : ℂ) * Complex.I)) +
      (L (-(δ : ℂ) + (R : ℂ) * Complex.I) - L (-(δ : ℂ) - (R : ℂ) * Complex.I)) +
      (L ((R : ℂ) * Complex.I) - L (-(δ : ℂ) + (R : ℂ) * Complex.I)) =
      L ((R : ℂ) * Complex.I) - L (-(R : ℂ) * Complex.I) := by ring
  rw [htel]
  dsimp [L]
  have h1 : -((R : ℂ) * Complex.I) = ((R : ℂ)) * (-Complex.I) := by ring
  have h2 : -(-(R : ℂ) * Complex.I) = ((R : ℂ)) * Complex.I := by ring
  rw [h1, h2]
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.sub_im, Complex.log_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    rw [Complex.arg_real_mul (-Complex.I) hR, Complex.arg_real_mul Complex.I hR,
      Complex.arg_neg_I, Complex.arg_I]
    ring

private lemma gT_differentiable {f : ℝ → ℂ} {M : ℝ} (hf_meas : Measurable f)
    (hf_bd : ∀ t, ‖f t‖ ≤ M) (hM : 0 ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (gT f T) := by
  intro z₀
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball z₀ 1) (F := fun z t => f t * Complex.exp (-z * (t : ℂ)))
    (F' := fun z t => f t * (-(t : ℂ) * Complex.exp (-z * (t : ℂ))))
    (x₀ := z₀) (a := (0 : ℝ)) (b := T)
    (bound := fun _ => M * T * Real.exp ((‖z₀‖ + 1) * T))
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (by
      filter_upwards with z
      exact (hf_meas.mul (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * (t : ℂ))).measurable).aestronglyMeasurable)
    (by
      have hmeas : AEStronglyMeasurable (fun t : ℝ => f t * Complex.exp (-z₀ * (t : ℂ)))
          (volume.restrict (uIoc 0 T)) :=
        (hf_meas.mul (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z₀ * (t : ℂ))).measurable).aestronglyMeasurable
      refine (intervalIntegrable_const (c := M * Real.exp (‖z₀‖ * T))).mono_fun' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le hT] at ht
      rw [norm_mul, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
        mul_zero, sub_zero]
      refine mul_le_mul (hf_bd t) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hM
      have hre : -z₀.re ≤ ‖z₀‖ := (neg_le_abs z₀.re).trans (Complex.abs_re_le_norm z₀)
      nlinarith [ht.1, ht.2, norm_nonneg z₀])
    (by
      exact (hf_meas.mul (by fun_prop : Continuous fun t : ℝ => -(t : ℂ) * Complex.exp (-z₀ * (t : ℂ))).measurable).aestronglyMeasurable)
    (by
      refine ae_of_all _ (fun t ht z hz => ?_)
      rw [uIoc_of_le hT] at ht
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have := norm_sub_norm_le z z₀
        linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
        mul_zero, sub_zero]
      have hre : -z.re ≤ ‖z₀‖ + 1 :=
        ((neg_le_abs z.re).trans (Complex.abs_re_le_norm z)).trans hzn
      have hexp : Real.exp (-z.re * t) ≤ Real.exp ((‖z₀‖ + 1) * T) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2, norm_nonneg z₀])
      have h1 : t * Real.exp (-z.re * t) ≤ T * Real.exp ((‖z₀‖ + 1) * T) :=
        mul_le_mul ht.2 hexp (Real.exp_nonneg _) hT
      calc ‖f t‖ * (t * Real.exp (-z.re * t))
          ≤ M * (T * Real.exp ((‖z₀‖ + 1) * T)) :=
            mul_le_mul (hf_bd t) h1 (mul_nonneg ht.1.le (Real.exp_nonneg _)) hM
        _ = M * T * Real.exp ((‖z₀‖ + 1) * T) := by ring)
    intervalIntegrable_const
    (by
      refine ae_of_all _ (fun t _ z _ => ?_)
      have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
      have h2 := (Complex.hasDerivAt_exp _).comp z h1
      have h3 := h2.const_mul (f t)
      refine h3.congr_deriv ?_
      ring)
  exact h.2.differentiableAt

private lemma newman_analytic_theorem {f : ℝ → ℂ} {g : ℂ → ℂ} {M : ℝ}
    (hf_meas : Measurable f) (hf_bd : ∀ t, ‖f t‖ ≤ M) (hM : 0 < M)
    (hg_an : ∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ g z)
    (hg_eq : ∀ z : ℂ, 0 < z.re → ∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ)) = g z) :
    Tendsto (fun T : ℝ => gT f T 0) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hRpos, hMR⟩ : ∃ R : ℝ, 0 < R ∧ 2 * M / R < ε / 2 := by
    refine ⟨max 1 (8 * M / ε), by positivity, ?_⟩
    have hRpos : (0 : ℝ) < max 1 (8 * M / ε) := by positivity
    rw [div_lt_iff₀ hRpos]
    have hle : 8 * M / ε ≤ max 1 (8 * M / ε) := le_max_right _ _
    have hmul : 4 * M ≤ (ε / 2) * max 1 (8 * M / ε) := by
      calc 4 * M = (ε / 2) * (8 * M / ε) := by field_simp [hε.ne']; ring
        _ ≤ (ε / 2) * max 1 (8 * M / ε) := mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  have hcomp : IsCompact ((fun y : ℝ => (y : ℂ) * Complex.I) '' Icc (-R) R) :=
    isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
  have hopen_an : IsOpen {z : ℂ | AnalyticAt ℂ g z} := isOpen_analyticAt ℂ g
  have hsub_an : ((fun y : ℝ => (y : ℂ) * Complex.I) '' Icc (-R) R) ⊆ {z : ℂ | AnalyticAt ℂ g z} := by
    rintro _ ⟨y, _, rfl⟩
    exact hg_an _ (by simp)
  obtain ⟨δ, hδpos, hδball⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| ≤ R → AnalyticAt ℂ g z := by
    have hthick := hcomp.exists_thickening_subset_open hopen_an hsub_an
    rcases hthick with ⟨r, hrpos, hrsub⟩
    refine ⟨r / 2, by positivity, fun z hz1 hz2 hzim => ?_⟩
    apply hrsub
    rw [Metric.mem_thickening_iff]
    refine ⟨(z.im : ℂ) * Complex.I, ⟨z.im, abs_le.mp hzim, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hdiff : z - (z.im : ℂ) * Complex.I = (z.re : ℂ) := by
      apply Complex.ext <;> simp
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hz2]
    linarith
  have hg_an_all : ∀ z : ℂ, -δ ≤ z.re → (z.re ≤ 0 → |z.im| ≤ R) → AnalyticAt ℂ g z := by
    intro z hz1 hz2
    by_cases h0 : 0 ≤ z.re
    · exact hg_an z h0
    · exact hδball z hz1 (le_of_not_ge h0) (hz2 (le_of_not_ge h0))
  let ker : ℝ → ℂ → ℂ := fun T z => Complex.exp (T * z) * (1 + z ^ 2 / (R : ℂ) ^ 2)
  have hKer0 : ∀ T : ℝ, ker T 0 = 1 := fun T => by simp [ker]
  have hKerAn : ∀ T z, AnalyticAt ℂ (ker T) z := by
    intro T z
    exact ((analyticAt_const.mul analyticAt_id).cexp).mul
      (analyticAt_const.add ((analyticAt_id.pow 2).div analyticAt_const (pow_ne_zero 2 (by exact_mod_cast hRpos.ne'))))
  let leftInt : ℝ → ℂ := fun T =>
    -(∫ x in (-δ)..(0 : ℝ), g ((x : ℂ) - (R : ℂ) * Complex.I) * ker T ((x : ℂ) - (R : ℂ) * Complex.I) /
        ((x : ℂ) - (R : ℂ) * Complex.I)) +
    Complex.I * (∫ y in (-R)..R, g (-(δ : ℂ) + (y : ℂ) * Complex.I) * ker T (-(δ : ℂ) + (y : ℂ) * Complex.I) /
        (-(δ : ℂ) + (y : ℂ) * Complex.I)) +
    (∫ x in (-δ)..(0 : ℝ), g ((x : ℂ) + (R : ℂ) * Complex.I) * ker T ((x : ℂ) + (R : ℂ) * Complex.I) /
        ((x : ℂ) + (R : ℂ) * Complex.I))
  have hne0_Ioc : ∀ᵐ x ∂(volume.restrict (Ioc (-δ) (0 : ℝ))), x < 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hsub : {x : ℝ | ¬(x ∈ Ioc (-δ) 0 → x < 0)} ⊆ {0} := by
      intro x hx
      by_contra hx0
      exact hx (fun h => lt_of_le_of_ne h.2 hx0)
    exact measure_mono_null hsub (measure_singleton 0)
  have hLeftTend : Tendsto leftInt atTop (𝓝 0) := by
    have hBotT : Tendsto (fun T : ℝ =>
        ∫ x in (-δ)..(0 : ℝ), g ((x : ℂ) - (R : ℂ) * Complex.I) * ker T ((x : ℂ) - (R : ℂ) * Complex.I) /
          ((x : ℂ) - (R : ℂ) * Complex.I)) atTop (𝓝 0) := by
      let b : ℝ → ℂ := fun x =>
        g ((x : ℂ) - (R : ℂ) * Complex.I) * (1 + ((x : ℂ) - (R : ℂ) * Complex.I) ^ 2 / (R : ℂ) ^ 2) /
          ((x : ℂ) - (R : ℂ) * Complex.I)
      have hb_cont : ContinuousOn b (Icc (-δ) 0) := by
        intro x hx
        have hAn := hδball ((x : ℂ) - (R : ℂ) * Complex.I) (by simp [hx.1]) (by simp [hx.2]) (by simp [abs_of_pos hRpos])
        have hne : (x : ℂ) - (R : ℂ) * Complex.I ≠ 0 := by
          intro h; have := congrArg Complex.im h; simp at this; linarith
        have h1 : ContinuousAt (fun t : ℝ => g ((t : ℂ) - (R : ℂ) * Complex.I)) x :=
          ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) - (R : ℂ) * Complex.I) hAn.continuousAt (by fun_prop)
        have h2 : ContinuousAt (fun t : ℝ => 1 + ((t : ℂ) - (R : ℂ) * Complex.I) ^ 2 / (R : ℂ) ^ 2) x := by fun_prop
        exact ((h1.mul h2).div (by fun_prop : Continuous fun t : ℝ => (t : ℂ) - (R : ℂ) * Complex.I).continuousAt hne).continuousWithinAt
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb_cont
      have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 ⟨by linarith, le_rfl⟩)
      have hrew : ∀ T : ℝ, (∫ x in (-δ)..(0 : ℝ), g ((x : ℂ) - (R : ℂ) * Complex.I) * ker T ((x : ℂ) - (R : ℂ) * Complex.I) /
          ((x : ℂ) - (R : ℂ) * Complex.I)) =
          ∫ x in Ioc (-δ) 0, b x * Complex.exp ((T : ℂ) * ((x : ℂ) - (R : ℂ) * Complex.I)) := by
        intro T
        rw [intervalIntegral.integral_of_le (by linarith)]
        congr 1; ext x; dsimp [b, ker]; ring
      simp_rw [hrew]
      have h0 : (0 : ℂ) = ∫ _ in Ioc (-δ) (0 : ℝ), (0 : ℂ) := by simp
      rw [h0]
      apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
        have hc : ContinuousOn (fun x : ℝ => b x * Complex.exp ((T : ℂ) * ((x : ℂ) - (R : ℂ) * Complex.I))) (Icc (-δ) 0) :=
          hb_cont.mul (by fun_prop : Continuous fun x : ℝ => Complex.exp ((T : ℂ) * ((x : ℂ) - (R : ℂ) * Complex.I))).continuousOn
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_mul, Complex.norm_exp]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.I_re, Complex.I_im,
          mul_zero, Complex.ofReal_im, zero_mul, sub_zero]
        have hexp : Real.exp (T * x) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hT hx.2)
        calc ‖b x‖ * Real.exp (T * x) ≤ C * 1 := mul_le_mul (hC x (Ioc_subset_Icc_self hx)) hexp (Real.exp_nonneg _) hC0
          _ = C := mul_one C
      · exact integrableOn_const (by simp)
      · filter_upwards [hne0_Ioc] with x hx
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : ∀ T : ℝ, ‖b x * Complex.exp ((T : ℂ) * ((x : ℂ) - (R : ℂ) * Complex.I))‖ =
            ‖b x‖ * Real.exp (x * T) := by
          intro T; rw [norm_mul, Complex.norm_exp]; simp [mul_comm]
        simp_rw [hnorm]
        have ht : Tendsto (fun T : ℝ => Real.exp (x * T)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hx tendsto_id)
        simpa using ht.const_mul ‖b x‖
    have hTopT : Tendsto (fun T : ℝ =>
        ∫ x in (-δ)..(0 : ℝ), g ((x : ℂ) + (R : ℂ) * Complex.I) * ker T ((x : ℂ) + (R : ℂ) * Complex.I) /
          ((x : ℂ) + (R : ℂ) * Complex.I)) atTop (𝓝 0) := by
      let b : ℝ → ℂ := fun x =>
        g ((x : ℂ) + (R : ℂ) * Complex.I) * (1 + ((x : ℂ) + (R : ℂ) * Complex.I) ^ 2 / (R : ℂ) ^ 2) /
          ((x : ℂ) + (R : ℂ) * Complex.I)
      have hb_cont : ContinuousOn b (Icc (-δ) 0) := by
        intro x hx
        have hAn := hδball ((x : ℂ) + (R : ℂ) * Complex.I) (by simp [hx.1]) (by simp [hx.2]) (by simp [abs_of_pos hRpos])
        have hne : (x : ℂ) + (R : ℂ) * Complex.I ≠ 0 := by
          intro h; have := congrArg Complex.im h; simp at this; linarith
        have h1 : ContinuousAt (fun t : ℝ => g ((t : ℂ) + (R : ℂ) * Complex.I)) x :=
          ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + (R : ℂ) * Complex.I) hAn.continuousAt (by fun_prop)
        have h2 : ContinuousAt (fun t : ℝ => 1 + ((t : ℂ) + (R : ℂ) * Complex.I) ^ 2 / (R : ℂ) ^ 2) x := by fun_prop
        exact ((h1.mul h2).div (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + (R : ℂ) * Complex.I).continuousAt hne).continuousWithinAt
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb_cont
      have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 ⟨by linarith, le_rfl⟩)
      have hrew : ∀ T : ℝ, (∫ x in (-δ)..(0 : ℝ), g ((x : ℂ) + (R : ℂ) * Complex.I) * ker T ((x : ℂ) + (R : ℂ) * Complex.I) /
          ((x : ℂ) + (R : ℂ) * Complex.I)) =
          ∫ x in Ioc (-δ) 0, b x * Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * Complex.I)) := by
        intro T
        rw [intervalIntegral.integral_of_le (by linarith)]
        congr 1; ext x; dsimp [b, ker]; ring
      simp_rw [hrew]
      have h0 : (0 : ℂ) = ∫ _ in Ioc (-δ) (0 : ℝ), (0 : ℂ) := by simp
      rw [h0]
      apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
        have hc : ContinuousOn (fun x : ℝ => b x * Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * Complex.I))) (Icc (-δ) 0) :=
          hb_cont.mul (by fun_prop : Continuous fun x : ℝ => Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * Complex.I))).continuousOn
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_mul, Complex.norm_exp]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.I_re, Complex.I_im,
          mul_zero, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        have hexp : Real.exp (T * x) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hT hx.2)
        calc ‖b x‖ * Real.exp (T * x) ≤ C * 1 := mul_le_mul (hC x (Ioc_subset_Icc_self hx)) hexp (Real.exp_nonneg _) hC0
          _ = C := mul_one C
      · exact integrableOn_const (by simp)
      · filter_upwards [hne0_Ioc] with x hx
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : ∀ T : ℝ, ‖b x * Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * Complex.I))‖ =
            ‖b x‖ * Real.exp (x * T) := by
          intro T; rw [norm_mul, Complex.norm_exp]; simp [mul_comm]
        simp_rw [hnorm]
        have ht : Tendsto (fun T : ℝ => Real.exp (x * T)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hx tendsto_id)
        simpa using ht.const_mul ‖b x‖
    have hLeftT : Tendsto (fun T : ℝ =>
        ∫ y in (-R)..R, g (-(δ : ℂ) + (y : ℂ) * Complex.I) * ker T (-(δ : ℂ) + (y : ℂ) * Complex.I) /
          (-(δ : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      let b : ℝ → ℂ := fun y =>
        g (-(δ : ℂ) + (y : ℂ) * Complex.I) * (1 + (-(δ : ℂ) + (y : ℂ) * Complex.I) ^ 2 / (R : ℂ) ^ 2) /
          (-(δ : ℂ) + (y : ℂ) * Complex.I)
      have hb_cont : ContinuousOn b (Icc (-R) R) := by
        intro y hy
        have hAn := hδball (-(δ : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp [hδpos.le]) (by simp [abs_le.mpr hy])
        have hne : -(δ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith
        have h1 : ContinuousAt (fun t : ℝ => g (-(δ : ℂ) + (t : ℂ) * Complex.I)) y :=
          ContinuousAt.comp (f := fun t : ℝ => -(δ : ℂ) + (t : ℂ) * Complex.I) hAn.continuousAt (by fun_prop)
        have h2 : ContinuousAt (fun t : ℝ => 1 + (-(δ : ℂ) + (t : ℂ) * Complex.I) ^ 2 / (R : ℂ) ^ 2) y := by fun_prop
        exact ((h1.mul h2).div (by fun_prop : Continuous fun t : ℝ => -(δ : ℂ) + (t : ℂ) * Complex.I).continuousAt hne).continuousWithinAt
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb_cont
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : ∀ T : ℝ, ‖∫ y in (-R)..R, g (-(δ : ℂ) + (y : ℂ) * Complex.I) * ker T (-(δ : ℂ) + (y : ℂ) * Complex.I) /
          (-(δ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (-δ * T) * (2 * R) := by
        intro T
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
          (C := C * Real.exp (-δ * T)) (f := fun y : ℝ =>
            g (-(δ : ℂ) + (y : ℂ) * Complex.I) * ker T (-(δ : ℂ) + (y : ℂ) * Complex.I) /
              (-(δ : ℂ) + (y : ℂ) * Complex.I)) (by
          intro y hy
          rw [uIoc_of_le (by linarith)] at hy
          have heq : g (-(δ : ℂ) + (y : ℂ) * Complex.I) * ker T (-(δ : ℂ) + (y : ℂ) * Complex.I) /
              (-(δ : ℂ) + (y : ℂ) * Complex.I) =
              b y * Complex.exp ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * Complex.I)) := by
            dsimp [b, ker]; ring
          rw [heq, norm_mul, Complex.norm_exp]
          have hre : ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * Complex.I)).re = -δ * T := by simp; ring
          rw [hre]
          exact mul_le_mul_of_nonneg_right (hC y (Ioc_subset_Icc_self hy)) (Real.exp_nonneg _))
        have habs : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
        rwa [habs] at hle
      refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
      have ht : Tendsto (fun T : ℝ => Real.exp (-δ * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδpos) tendsto_id)
      simpa using (ht.const_mul C).mul_const (2 * R)
    have hsum := (hBotT.neg.add (hLeftT.const_mul Complex.I)).add hTopT
    simpa [leftInt] using hsum
  have hLeftSmall : ∀ᶠ T : ℝ in atTop, ‖leftInt T‖ / (2 * Real.pi) < ε / 2 := by
    have h1 : Tendsto (fun T : ℝ => ‖leftInt T‖ / (2 * Real.pi)) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hLeftTend).div_const (2 * Real.pi)
    exact h1.eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop (0 : ℝ), hLeftSmall] with T hT hLsmall
  let A : ℂ → ℂ := fun z => g z * ker T z
  let B : ℂ → ℂ := fun z => gT f T z * ker T z
  have hA0 : A 0 = g 0 := by simp [A, hKer0]
  have hB0 : B 0 = gT f T 0 := by simp [B, hKer0]
  have hA_an : ∀ z : ℂ, -δ ≤ z.re → (z.re ≤ 0 → |z.im| ≤ R) → AnalyticAt ℂ A z :=
    fun z h1 h2 => (hg_an_all z h1 h2).mul (hKerAn T z)
  have hF1_an : ∀ z : ℂ, -δ ≤ z.re → (z.re ≤ 0 → |z.im| ≤ R) → AnalyticAt ℂ (dslope A 0) z := by
    intro z h1 h2
    by_cases hz0 : z = 0
    · subst hz0
      have hA_at0 := hA_an 0 (by linarith) (fun _ => by simp [hRpos.le])
      exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (by
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds hA_at0.eventually_analyticAt,
            self_mem_nhdsWithin] with w hw hne
          exact (differentiableAt_dslope_of_ne hne).mpr hw.differentiableAt)
        ((continuousAt_dslope_same).mpr hA_at0.differentiableAt)
    · have hA_atz := hA_an z h1 h2
      have hEq : dslope A 0 =ᶠ[𝓝 z] fun w => (A w - A 0) / w := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        simp [dslope_of_ne, hw, slope_def_field]
      exact ((hA_atz.sub analyticAt_const).div analyticAt_id hz0).congr hEq.symm
  have hSemiA : (∫ phi in (-Real.pi / 2)..(Real.pi / 2),
        Complex.I * A ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)))) - Real.pi * Complex.I * A 0 =
      Complex.I * ∫ y in (-R)..R, dslope A 0 ((y : ℂ) * Complex.I) := by
    have hF1_pos : ∀ z : ℂ, ‖z‖ ≤ R → 0 ≤ z.re → AnalyticAt ℂ (dslope A 0) z := by
      intro z hz hre
      apply hF1_an z (by linarith)
      intro _
      exact (Complex.abs_im_le_norm z).trans hz
    have hS := semicircle_integral_eq_vertical hRpos hF1_pos
    have hrew : ∀ phi : ℝ,
        Complex.I * (R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)) *
          dslope A 0 ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))) =
        Complex.I * A ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))) - Complex.I * A 0 := by
      intro phi
      have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hRpos.ne'
      have hne : (R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)) ≠ 0 :=
        mul_ne_zero hR0 (Complex.exp_ne_zero _)
      rw [dslope_of_ne _ hne, slope_def_field, sub_zero]
      field_simp [hne, hR0]
    simp_rw [hrew] at hS
    have hcontA : ContinuousOn (fun phi : ℝ => Complex.I * A ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))))
        (uIcc (-Real.pi / 2) (Real.pi / 2)) := by
      intro phi hphi
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hphi
      have hre : 0 ≤ ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          mul_comm Complex.I, Complex.exp_mul_I]
        simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
        exact mul_nonneg hRpos.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hphi.1], hphi.2⟩)
      have hAn := hA_an _ (by linarith) (fun _ => by
        have hnorm : ‖(R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))‖ = R := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le, Complex.norm_exp]
          simp [Complex.mul_re]
        exact (Complex.abs_im_le_norm _).trans hnorm.le)
      exact (continuousAt_const.mul (ContinuousAt.comp (f := fun t : ℝ => (R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
        hAn.continuousAt (by fun_prop))).continuousWithinAt
    rw [intervalIntegral.integral_sub hcontA.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, Complex.real_smul] at hS
    have hpi : ((Real.pi / 2 - -Real.pi / 2 : ℝ) : ℂ) * (Complex.I * A 0) = Real.pi * Complex.I * A 0 := by
      push_cast; ring
    rwa [hpi] at hS
  have hRectA : Complex.I * ∫ y in (-R)..R, dslope A 0 ((y : ℂ) * Complex.I) =
      leftInt T + Real.pi * Complex.I * A 0 := by
    set z₀ : ℂ := -(δ : ℂ) - (R : ℂ) * Complex.I
    set w₀ : ℂ := (0 : ℂ) + (R : ℂ) * Complex.I
    have hz₀re : z₀.re = -δ := by simp [z₀]
    have hz₀im : z₀.im = -R := by simp [z₀]
    have hw₀re : w₀.re = 0 := by simp [w₀]
    have hw₀im : w₀.im = R := by simp [w₀]
    have hdiff : DifferentiableOn ℂ (dslope A 0) (uIcc z₀.re w₀.re ×ℂ uIcc z₀.im w₀.im) := by
      intro z hz
      rw [Complex.mem_reProdIm, hz₀re, hw₀re, hz₀im, hw₀im, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
      exact (hF1_an z hz.1.1 (fun _ => abs_le.mpr hz.2)).differentiableAt.differentiableWithinAt
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope A 0) z₀ w₀ hdiff
    rw [hz₀re, hw₀re, hz₀im, hw₀im] at hrect
    simp only [smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_zero] at hrect
    have hsolve : Complex.I * ∫ y in (-R)..R, dslope A 0 ((y : ℂ) * Complex.I) =
        -(∫ x in (-δ)..(0 : ℝ), dslope A 0 ((x : ℂ) - (R : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-R)..R, dslope A 0 (-(δ : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ x in (-δ)..(0 : ℝ), dslope A 0 ((x : ℂ) + (R : ℂ) * Complex.I)) := by
      have hzero_add : ∀ y : ℝ, (0 : ℂ) + (y : ℂ) * Complex.I = (y : ℂ) * Complex.I := fun y => zero_add _
      have hneg_R : ∀ x : ℝ, (x : ℂ) + -(R : ℂ) * Complex.I = (x : ℂ) - (R : ℂ) * Complex.I := fun x => by ring
      simp_rw [hzero_add, hneg_R] at hrect
      linear_combination hrect
    rw [hsolve]
    have hsplit_bot : (∫ x in (-δ)..(0 : ℝ), dslope A 0 ((x : ℂ) - (R : ℂ) * Complex.I)) =
        (∫ x in (-δ)..(0 : ℝ), A ((x : ℂ) - (R : ℂ) * Complex.I) / ((x : ℂ) - (R : ℂ) * Complex.I)) -
        A 0 * (∫ x in (-δ)..(0 : ℝ), 1 / ((x : ℂ) - (R : ℂ) * Complex.I)) := by
      have hne : ∀ x : ℝ, (x : ℂ) - (R : ℂ) * Complex.I ≠ 0 := fun x h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hpt : ∀ x : ℝ, dslope A 0 ((x : ℂ) - (R : ℂ) * Complex.I) =
          A ((x : ℂ) - (R : ℂ) * Complex.I) / ((x : ℂ) - (R : ℂ) * Complex.I) -
          A 0 * (1 / ((x : ℂ) - (R : ℂ) * Complex.I)) := by
        intro x; rw [dslope_of_ne _ (hne x), slope_def_field, sub_zero]; ring
      simp_rw [hpt]
      have h1 : IntervalIntegrable (fun x : ℝ => A ((x : ℂ) - (R : ℂ) * Complex.I) / ((x : ℂ) - (R : ℂ) * Complex.I)) volume (-δ) 0 := by
        refine ContinuousOn.intervalIntegrable (fun x hx => ?_)
        rw [uIcc_of_le (by linarith)] at hx
        have hAn := hA_an ((x : ℂ) - (R : ℂ) * Complex.I) (by simp [hx.1]) (fun _ => by simp [abs_of_pos hRpos])
        exact ((ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) - (R : ℂ) * Complex.I) hAn.continuousAt (by fun_prop)).div
          (by fun_prop : Continuous fun t : ℝ => (t : ℂ) - (R : ℂ) * Complex.I).continuousAt (hne x)).continuousWithinAt
      have h2 : IntervalIntegrable (fun x : ℝ => A 0 * (1 / ((x : ℂ) - (R : ℂ) * Complex.I))) volume (-δ) 0 := by
        refine ContinuousOn.intervalIntegrable (fun x _ => ?_)
        exact (continuousAt_const.mul (continuousAt_const.div
          (by fun_prop : Continuous fun t : ℝ => (t : ℂ) - (R : ℂ) * Complex.I).continuousAt (hne x))).continuousWithinAt
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
    have hsplit_top : (∫ x in (-δ)..(0 : ℝ), dslope A 0 ((x : ℂ) + (R : ℂ) * Complex.I)) =
        (∫ x in (-δ)..(0 : ℝ), A ((x : ℂ) + (R : ℂ) * Complex.I) / ((x : ℂ) + (R : ℂ) * Complex.I)) -
        A 0 * (∫ x in (-δ)..(0 : ℝ), 1 / ((x : ℂ) + (R : ℂ) * Complex.I)) := by
      have hne : ∀ x : ℝ, (x : ℂ) + (R : ℂ) * Complex.I ≠ 0 := fun x h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hpt : ∀ x : ℝ, dslope A 0 ((x : ℂ) + (R : ℂ) * Complex.I) =
          A ((x : ℂ) + (R : ℂ) * Complex.I) / ((x : ℂ) + (R : ℂ) * Complex.I) -
          A 0 * (1 / ((x : ℂ) + (R : ℂ) * Complex.I)) := by
        intro x; rw [dslope_of_ne _ (hne x), slope_def_field, sub_zero]; ring
      simp_rw [hpt]
      have h1 : IntervalIntegrable (fun x : ℝ => A ((x : ℂ) + (R : ℂ) * Complex.I) / ((x : ℂ) + (R : ℂ) * Complex.I)) volume (-δ) 0 := by
        refine ContinuousOn.intervalIntegrable (fun x hx => ?_)
        rw [uIcc_of_le (by linarith)] at hx
        have hAn := hA_an ((x : ℂ) + (R : ℂ) * Complex.I) (by simp [hx.1]) (fun _ => by simp [abs_of_pos hRpos])
        exact ((ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + (R : ℂ) * Complex.I) hAn.continuousAt (by fun_prop)).div
          (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + (R : ℂ) * Complex.I).continuousAt (hne x)).continuousWithinAt
      have h2 : IntervalIntegrable (fun x : ℝ => A 0 * (1 / ((x : ℂ) + (R : ℂ) * Complex.I))) volume (-δ) 0 := by
        refine ContinuousOn.intervalIntegrable (fun x _ => ?_)
        exact (continuousAt_const.mul (continuousAt_const.div
          (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + (R : ℂ) * Complex.I).continuousAt (hne x))).continuousWithinAt
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
    have hsplit_left : (∫ y in (-R)..R, dslope A 0 (-(δ : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ y in (-R)..R, A (-(δ : ℂ) + (y : ℂ) * Complex.I) / (-(δ : ℂ) + (y : ℂ) * Complex.I)) -
        A 0 * (∫ y in (-R)..R, 1 / (-(δ : ℂ) + (y : ℂ) * Complex.I)) := by
      have hne : ∀ y : ℝ, -(δ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun y h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hpt : ∀ y : ℝ, dslope A 0 (-(δ : ℂ) + (y : ℂ) * Complex.I) =
          A (-(δ : ℂ) + (y : ℂ) * Complex.I) / (-(δ : ℂ) + (y : ℂ) * Complex.I) -
          A 0 * (1 / (-(δ : ℂ) + (y : ℂ) * Complex.I)) := by
        intro y; rw [dslope_of_ne _ (hne y), slope_def_field, sub_zero]; ring
      simp_rw [hpt]
      have h1 : IntervalIntegrable (fun y : ℝ => A (-(δ : ℂ) + (y : ℂ) * Complex.I) / (-(δ : ℂ) + (y : ℂ) * Complex.I)) volume (-R) R := by
        refine ContinuousOn.intervalIntegrable (fun y hy => ?_)
        rw [uIcc_of_le (by linarith)] at hy
        have hAn := hA_an (-(δ : ℂ) + (y : ℂ) * Complex.I) (by simp) (fun _ => by simp [abs_le.mpr hy])
        exact ((ContinuousAt.comp (f := fun t : ℝ => -(δ : ℂ) + (t : ℂ) * Complex.I) hAn.continuousAt (by fun_prop)).div
          (by fun_prop : Continuous fun t : ℝ => -(δ : ℂ) + (t : ℂ) * Complex.I).continuousAt (hne y)).continuousWithinAt
      have h2 : IntervalIntegrable (fun y : ℝ => A 0 * (1 / (-(δ : ℂ) + (y : ℂ) * Complex.I))) volume (-R) R := by
        refine ContinuousOn.intervalIntegrable (fun y _ => ?_)
        exact (continuousAt_const.mul (continuousAt_const.div
          (by fun_prop : Continuous fun t : ℝ => -(δ : ℂ) + (t : ℂ) * Complex.I).continuousAt (hne y))).continuousWithinAt
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
    rw [hsplit_bot, hsplit_top, hsplit_left]
    have hinv := rect_left_inv_integral hδpos hRpos
    dsimp [leftInt, A]
    linear_combination -A 0 * hinv
  have h2piA : (2 * Real.pi * Complex.I : ℂ) * A 0 =
      (∫ phi in (-Real.pi / 2)..(Real.pi / 2),
        Complex.I * A ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)))) - leftInt T := by
    have heq := hSemiA.trans hRectA
    linear_combination -heq
  have hB_diff : Differentiable ℂ B :=
    (gT_differentiable hf_meas hf_bd hM.le hT).mul (fun z => (hKerAn T z).differentiableAt)
  have h2piB : (2 * Real.pi * Complex.I : ℂ) * B 0 =
      (∫ phi in (-Real.pi / 2)..(Real.pi / 2),
        Complex.I * B ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)))) +
      (∫ phi in (Real.pi / 2)..(3 * Real.pi / 2),
        Complex.I * B ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)))) := by
    have hci := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (c := (0 : ℂ)) (w := (0 : ℂ)) (s := ∅) Set.countable_empty
      (Metric.mem_ball_self hRpos) hB_diff.continuous.continuousOn
      (fun z _ => hB_diff z)
    rw [circleIntegral] at hci
    have hrew : ∀ phi : ℝ,
        deriv (circleMap (0 : ℂ) R) phi • ((circleMap (0 : ℂ) R phi - 0)⁻¹ • B (circleMap (0 : ℂ) R phi)) =
        Complex.I * B ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))) := by
      intro phi
      have hne : (R : ℂ) * Complex.exp ((phi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hRpos.ne') (Complex.exp_ne_zero _)
      simp only [circleMap, deriv_circleMap, zero_add, sub_zero, smul_eq_mul]
      have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hRpos.ne'
      have hcomm : (phi : ℂ) * Complex.I = Complex.I * (phi : ℂ) := mul_comm _ _
      rw [hcomm]
      have hne' : (R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)) ≠ 0 := by rwa [← hcomm]
      field_simp [hne', hR0]
    simp_rw [hrew] at hci
    have hper : Function.Periodic (fun phi : ℝ => Complex.I * B ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)))) (2 * Real.pi) := by
      intro phi
      have hexp : Complex.exp (Complex.I * ((phi + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (phi : ℂ)) := by
        have : Complex.I * ((phi + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (phi : ℂ) + 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      dsimp only
      rw [hexp]
    have hshift := hper.intervalIntegral_add_eq (t := 0) (s := -Real.pi / 2)
    have hadd : -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 := by ring
    rw [zero_add, hadd] at hshift
    have hcontB : Continuous (fun phi : ℝ => Complex.I * B ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)))) :=
      continuous_const.mul (hB_diff.continuous.comp (by fun_prop))
    rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
      (hcontB.intervalIntegrable _ _) (hcontB.intervalIntegrable _ _)] at hci
    simpa [smul_eq_mul] using hci.symm
  have hDiff : (2 * Real.pi * Complex.I : ℂ) * (g 0 - gT f T 0) =
      (∫ phi in (-Real.pi / 2)..(Real.pi / 2),
        Complex.I * (A ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))) -
                     B ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))))) -
      (∫ phi in (Real.pi / 2)..(3 * Real.pi / 2),
        Complex.I * B ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)))) - leftInt T := by
    have hcontA : ContinuousOn (fun phi : ℝ => Complex.I * A ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))))
        (uIcc (-Real.pi / 2) (Real.pi / 2)) := by
      intro phi hphi
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hphi
      have hre : 0 ≤ ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          mul_comm Complex.I, Complex.exp_mul_I]
        simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
        exact mul_nonneg hRpos.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hphi.1], hphi.2⟩)
      have hAn := hA_an _ (by linarith) (fun _ => by
        have hnorm : ‖(R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))‖ = R := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le, Complex.norm_exp]; simp [Complex.mul_re]
        exact (Complex.abs_im_le_norm _).trans hnorm.le)
      exact (continuousAt_const.mul (ContinuousAt.comp (f := fun t : ℝ => (R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
        hAn.continuousAt (by fun_prop))).continuousWithinAt
    have hcontB : Continuous (fun phi : ℝ => Complex.I * B ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)))) :=
      continuous_const.mul (hB_diff.continuous.comp (by fun_prop))
    have hsub_int : (∫ phi in (-Real.pi / 2)..(Real.pi / 2),
          Complex.I * (A ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))) -
                       B ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))))) =
        (∫ phi in (-Real.pi / 2)..(Real.pi / 2), Complex.I * A ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)))) -
        (∫ phi in (-Real.pi / 2)..(Real.pi / 2), Complex.I * B ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)))) := by
      simp_rw [mul_sub]
      exact intervalIntegral.integral_sub hcontA.intervalIntegrable (hcontB.intervalIntegrable _ _)
    rw [hsub_int, ← hA0, ← hB0]
    linear_combination h2piA - h2piB
  have hKer_arc : ∀ phi : ℝ, ‖1 + ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))) ^ 2 / (R : ℂ) ^ 2‖ = 2 * |Real.cos phi| := by
    intro phi
    have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hRpos.ne'
    have hsimp : 1 + ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))) ^ 2 / (R : ℂ) ^ 2 =
        Complex.exp (Complex.I * (phi : ℂ)) * (Complex.exp (-(Complex.I * (phi : ℂ))) + Complex.exp (Complex.I * (phi : ℂ))) := by
      have : ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))) ^ 2 / (R : ℂ) ^ 2 =
          Complex.exp (Complex.I * (phi : ℂ)) * Complex.exp (Complex.I * (phi : ℂ)) := by
        field_simp [hR0]
      rw [this, mul_add, ← Complex.exp_add (Complex.I * (phi : ℂ)) (-(Complex.I * (phi : ℂ))),
        add_neg_cancel, Complex.exp_zero]
    rw [hsimp, norm_mul]
    have h1 : ‖Complex.exp (Complex.I * (phi : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have h2 : Complex.exp (-(Complex.I * (phi : ℂ))) + Complex.exp (Complex.I * (phi : ℂ)) = (2 * Real.cos phi : ℂ) := by
      have ha : Complex.I * (phi : ℂ) = (phi : ℂ) * Complex.I := mul_comm _ _
      rw [ha, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast; simp; ring
    rw [h1, one_mul, h2]
    norm_cast
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hTerm1 : ‖∫ phi in (-Real.pi / 2)..(Real.pi / 2),
      Complex.I * (A ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))) -
                   B ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))))‖ ≤ 2 * Real.pi * M / R := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi / 2) (b := Real.pi / 2)
      (C := 2 * M / R) (f := fun phi : ℝ =>
        Complex.I * (A ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))) -
                     B ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))))) (by
      intro phi hphi
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hphi
      set z : ℂ := (R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))
      have hzre : z.re = R * Real.cos phi := by
        dsimp [z]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          mul_comm Complex.I, Complex.exp_mul_I]
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hcos_nn : 0 ≤ Real.cos phi := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hphi.1], hphi.2⟩
      by_cases hcos0 : Real.cos phi = 0
      · have hker0 : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ = 0 := by rw [hKer_arc phi, hcos0, abs_zero, mul_zero]
        have hker0' : 1 + z ^ 2 / (R : ℂ) ^ 2 = 0 := norm_eq_zero.mp hker0
        have : Complex.I * (A z - B z) = 0 := by dsimp [A, B, ker]; rw [hker0']; ring
        rw [this, norm_zero]; positivity
      · have hcos_pos : 0 < Real.cos phi := lt_of_le_of_ne hcos_nn (Ne.symm hcos0)
        have hz_pos : 0 < z.re := by rw [hzre]; positivity
        have hdiff_eq : g z - gT f T z = ∫ t in Ioi T, f t * Complex.exp (-z * (t : ℂ)) := by
          rw [← hg_eq z hz_pos]
          dsimp [gT]
          rw [intervalIntegral.integral_of_le hT]
          have hIntAll : IntegrableOn (fun t : ℝ => f t * Complex.exp (-z * (t : ℂ))) (Ioi (0 : ℝ)) := by
            refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz_pos) 0).const_mul M)
              (hf_meas.mul (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * (t : ℂ))).measurable).aestronglyMeasurable ?_
            filter_upwards with t
            rw [norm_mul, Complex.norm_exp]
            simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
              mul_zero, sub_zero]
            exact mul_le_mul_of_nonneg_right (hf_bd t) (Real.exp_nonneg _)
          have hUn : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT).symm
          have hDisj : Disjoint (Ioc (0 : ℝ) T) (Ioi T) := Ioc_disjoint_Ioi_same
          rw [hUn, MeasureTheory.setIntegral_union hDisj measurableSet_Ioi
            (hIntAll.mono_set Ioc_subset_Ioi_self) (hIntAll.mono_set (Ioi_subset_Ioi hT))]
          ring
        have htail : ‖g z - gT f T z‖ ≤ M * Real.exp (-z.re * T) / z.re := by
          rw [hdiff_eq]
          have hIntTail : IntegrableOn (fun t : ℝ => M * Real.exp (-z.re * t)) (Ioi T) :=
            (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz_pos) T).const_mul M
          calc ‖∫ t in Ioi T, f t * Complex.exp (-z * (t : ℂ))‖
              ≤ ∫ t in Ioi T, ‖f t * Complex.exp (-z * (t : ℂ))‖ := MeasureTheory.norm_integral_le_integral_norm _
            _ ≤ ∫ t in Ioi T, M * Real.exp (-z.re * t) := by
                refine MeasureTheory.integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) hIntTail ?_
                filter_upwards with t
                rw [norm_mul, Complex.norm_exp]
                simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
                  mul_zero, sub_zero]
                exact mul_le_mul_of_nonneg_right (hf_bd t) (Real.exp_nonneg _)
            _ = M * (Real.exp (-z.re * T) / z.re) := by
                rw [MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_mul_norm hz_pos T]
            _ = M * Real.exp (-z.re * T) / z.re := by ring
        have hAB : Complex.I * (A z - B z) =
            Complex.I * (g z - gT f T z) * Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / (R : ℂ) ^ 2) := by
          dsimp [A, B, ker]; ring
        rw [hAB, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp, hKer_arc phi,
          abs_of_pos hcos_pos]
        have hreT : ((T : ℂ) * z).re = T * z.re := by simp
        rw [hreT]
        calc ‖g z - gT f T z‖ * Real.exp (T * z.re) * (2 * Real.cos phi)
            ≤ (M * Real.exp (-z.re * T) / z.re) * Real.exp (T * z.re) * (2 * Real.cos phi) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htail (Real.exp_nonneg _)) (by positivity)
          _ = (M / z.re) * (Real.exp (-z.re * T) * Real.exp (T * z.re)) * (2 * Real.cos phi) := by ring
          _ = (M / (R * Real.cos phi)) * 1 * (2 * Real.cos phi) := by
              rw [← Real.exp_add, show -z.re * T + T * z.re = 0 by ring, Real.exp_zero, hzre]
          _ = 2 * M / R := by field_simp [hRpos.ne', hcos_pos.ne'])
    have habs : |Real.pi / 2 - -Real.pi / 2| = Real.pi := by
      rw [show Real.pi / 2 - -Real.pi / 2 = Real.pi by ring, abs_of_pos Real.pi_pos]
    rw [habs] at hle
    linarith [show 2 * M / R * Real.pi = 2 * Real.pi * M / R by ring]
  have hTerm2 : ‖∫ phi in (Real.pi / 2)..(3 * Real.pi / 2),
      Complex.I * B ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)))‖ ≤ 2 * Real.pi * M / R := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.pi / 2) (b := 3 * Real.pi / 2)
      (C := 2 * M / R) (f := fun phi : ℝ => Complex.I * B ((R : ℂ) * Complex.exp (Complex.I * (phi : ℂ)))) (by
      intro phi hphi
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hphi
      set z : ℂ := (R : ℂ) * Complex.exp (Complex.I * (phi : ℂ))
      have hzre : z.re = R * Real.cos phi := by
        dsimp [z]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          mul_comm Complex.I, Complex.exp_mul_I]
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hcos_np : Real.cos phi ≤ 0 := by
        have h1 : Real.cos phi = -Real.cos (phi - Real.pi) := by
          rw [Real.cos_sub_pi]; ring
        rw [h1]
        have h2 : phi - Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hphi.1], by linarith [hphi.2]⟩
        linarith [Real.cos_nonneg_of_mem_Icc h2]
      by_cases hcos0 : Real.cos phi = 0
      · have hker0 : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ = 0 := by rw [hKer_arc phi, hcos0, abs_zero, mul_zero]
        have hker0' : 1 + z ^ 2 / (R : ℂ) ^ 2 = 0 := norm_eq_zero.mp hker0
        have : Complex.I * B z = 0 := by dsimp [B, ker]; rw [hker0']; ring
        rw [this, norm_zero]; positivity
      · have hcos_neg : Real.cos phi < 0 := lt_of_le_of_ne hcos_np hcos0
        have hz_neg : z.re < 0 := by rw [hzre]; exact mul_neg_of_pos_of_neg hRpos hcos_neg
        have hgT_bd : ‖gT f T z‖ ≤ M * Real.exp (-z.re * T) / (-z.re) := by
          dsimp [gT]
          rw [intervalIntegral.integral_of_le hT]
          have hInt : IntegrableOn (fun t : ℝ => M * Real.exp (-z.re * t)) (Ioc 0 T) :=
            ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
          have hval : ∫ t in Ioc (0 : ℝ) T, Real.exp (-z.re * t) = (Real.exp (-z.re * T) - 1) / (-z.re) := by
            rw [← intervalIntegral.integral_of_le hT]
            have hder : ∀ t ∈ uIcc (0 : ℝ) T,
                HasDerivAt (fun x : ℝ => Real.exp (-z.re * x) / (-z.re)) (Real.exp (-z.re * t)) t := by
              intro t _
              have h1 : HasDerivAt (fun x : ℝ => -z.re * x) (-z.re) t := by
                simpa using (hasDerivAt_id t).const_mul (-z.re)
              have h2 := ((Real.hasDerivAt_exp _).comp t h1).div_const (-z.re)
              refine h2.congr_deriv ?_
              have hne : z.re ≠ 0 := hz_neg.ne
              field_simp [hne]
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
              ((by fun_prop : Continuous fun x : ℝ => Real.exp (-z.re * x)).intervalIntegrable 0 T)]
            simp [sub_div]
          calc ‖∫ t in Ioc (0 : ℝ) T, f t * Complex.exp (-z * (t : ℂ))‖
              ≤ ∫ t in Ioc (0 : ℝ) T, ‖f t * Complex.exp (-z * (t : ℂ))‖ := MeasureTheory.norm_integral_le_integral_norm _
            _ ≤ ∫ t in Ioc (0 : ℝ) T, M * Real.exp (-z.re * t) := by
                refine MeasureTheory.integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) hInt ?_
                filter_upwards with t
                rw [norm_mul, Complex.norm_exp]
                simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
                  mul_zero, sub_zero]
                exact mul_le_mul_of_nonneg_right (hf_bd t) (Real.exp_nonneg _)
            _ = M * ((Real.exp (-z.re * T) - 1) / (-z.re)) := by
                rw [MeasureTheory.integral_const_mul, hval]
            _ ≤ M * (Real.exp (-z.re * T) / (-z.re)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by linarith)) hM.le
            _ = M * Real.exp (-z.re * T) / (-z.re) := by ring
        have hBeq : Complex.I * B z =
            Complex.I * gT f T z * Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / (R : ℂ) ^ 2) := by
          dsimp [B, ker]; ring
        rw [hBeq, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp, hKer_arc phi,
          abs_of_neg hcos_neg]
        have hreT : ((T : ℂ) * z).re = T * z.re := by simp
        rw [hreT]
        calc ‖gT f T z‖ * Real.exp (T * z.re) * (2 * -Real.cos phi)
            ≤ (M * Real.exp (-z.re * T) / (-z.re)) * Real.exp (T * z.re) * (2 * -Real.cos phi) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgT_bd (Real.exp_nonneg _)) (by linarith)
          _ = (M / (-z.re)) * (Real.exp (-z.re * T) * Real.exp (T * z.re)) * (2 * -Real.cos phi) := by ring
          _ = (M / (-(R * Real.cos phi))) * 1 * (2 * -Real.cos phi) := by
              rw [← Real.exp_add, show -z.re * T + T * z.re = 0 by ring, Real.exp_zero, hzre]
          _ = 2 * M / R := by field_simp [hRpos.ne', hcos_neg.ne])
    have habs : |3 * Real.pi / 2 - Real.pi / 2| = Real.pi := by
      rw [show 3 * Real.pi / 2 - Real.pi / 2 = Real.pi by ring, abs_of_pos Real.pi_pos]
    rw [habs] at hle
    linarith [show 2 * M / R * Real.pi = 2 * Real.pi * M / R by ring]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnorm_lhs : ‖(2 * Real.pi * Complex.I : ℂ) * (g 0 - gT f T 0)‖ = 2 * Real.pi * ‖g 0 - gT f T 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  have htri : 2 * Real.pi * ‖g 0 - gT f T 0‖ ≤ 2 * Real.pi * M / R + 2 * Real.pi * M / R + ‖leftInt T‖ := by
    rw [← hnorm_lhs, hDiff]
    calc ‖_ - _ - leftInt T‖
        ≤ ‖_ - _‖ + ‖leftInt T‖ := norm_sub_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖leftInt T‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (2 * Real.pi * M / R + 2 * Real.pi * M / R) + ‖leftInt T‖ :=
          add_le_add (add_le_add hTerm1 hTerm2) le_rfl
  rw [dist_eq_norm, norm_sub_rev]
  have hdiv : ‖g 0 - gT f T 0‖ ≤ 2 * M / R + ‖leftInt T‖ / (2 * Real.pi) := by
    rw [← mul_le_mul_iff_right₀ h2pi_pos]
    calc 2 * Real.pi * ‖g 0 - gT f T 0‖
        ≤ 2 * Real.pi * M / R + 2 * Real.pi * M / R + ‖leftInt T‖ := htri
      _ = 2 * Real.pi * (2 * M / R + ‖leftInt T‖ / (2 * Real.pi)) := by field_simp [Real.pi_ne_zero]; ring
  linarith

private lemma psi_asymptotic_one :
    Tendsto (fun x : ℝ => ψ x / x) atTop (𝓝 1) := by
  have hint_f : ∀ a b : ℝ, IntervalIntegrable fPsiReal volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := Real.log 4 + 5)).mono_fun' fPsiReal_measurable.aestronglyMeasurable
      (ae_of_all _ fun t => by dsimp only; rw [Real.norm_eq_abs]; exact fPsiReal_bound t)
  have hconv : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, fPsiReal t) atTop (𝓝 (gPsi 0).re) := by
    have hNew := newman_analytic_theorem fPsi_measurable fPsi_bound (by positivity : (0 : ℝ) < Real.log 4 + 5)
      (fun z hz => gPsi_analyticAt hz) (fun z hz => laplace_fPsi_eq hz)
    have hre := (Complex.continuous_re.tendsto (gPsi 0)).comp hNew
    refine hre.congr fun T => ?_
    change (∫ t in (0 : ℝ)..T, fPsi t * Complex.exp (-0 * (t : ℂ))).re = _
    simp only [neg_zero, zero_mul, Complex.exp_zero, mul_one, fPsi]
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hcauchy : ∀ c : ℝ, 0 < c → Tendsto (fun a : ℝ => ∫ t in a..(a + c), fPsiReal t) atTop (𝓝 0) := by
    intro c _
    have h1 : Tendsto (fun a : ℝ => ∫ t in (0 : ℝ)..(a + c), fPsiReal t) atTop (𝓝 (gPsi 0).re) :=
      hconv.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hsub := h1.sub hconv
    rw [sub_self] at hsub
    refine hsub.congr fun a => ?_
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint_f 0 a) (hint_f a (a + c))
    linarith
  have hanti_der : ∀ (c : ℝ) (t : ℝ),
      HasDerivAt (fun u : ℝ => -(c * Real.exp (-u)) - u) (c * Real.exp (-t) - 1) t := by
    intro c t
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    have h2 := ((h1.const_mul c).neg).sub (hasDerivAt_id t)
    refine h2.congr_deriv ?_
    ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hUpper : ∀ᶠ x : ℝ in atTop, ψ x / x < 1 + ε := by
    set δ : ℝ := min ε 1
    have hδpos : 0 < δ := lt_min hε zero_lt_one
    have hc_pos : 0 < Real.log (1 + δ / 2) := Real.log_pos (by linarith)
    set eta : ℝ := (1 + δ) * (1 - 1 / (1 + δ / 2)) - Real.log (1 + δ / 2)
    have heta_pos : 0 < eta := by
      have hlog : Real.log (1 + δ / 2) ≤ δ / 2 := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + δ / 2)
        linarith
      dsimp [eta]
      have h1 : (1 + δ) * (1 - 1 / (1 + δ / 2)) = (1 + δ) * (δ / 2) / (1 + δ / 2) := by
        field_simp [show (1 + δ / 2 : ℝ) ≠ 0 by linarith]; ring
      rw [h1]
      have h2 : δ / 2 < (1 + δ) * (δ / 2) / (1 + δ / 2) := by
        rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + δ / 2)]
        nlinarith
      linarith
    have hsmall := (hcauchy (Real.log (1 + δ / 2)) hc_pos).eventually (gt_mem_nhds heta_pos)
    rw [Filter.eventually_atTop] at hsmall ⊢
    rcases hsmall with ⟨A, hA⟩
    refine ⟨max 1 (Real.exp A), fun x hx => ?_⟩
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
    have hxpos : 0 < x := by linarith
    have hlogx : A ≤ Real.log x := by
      have := le_trans (le_max_right _ _) hx
      rwa [Real.le_log_iff_exp_le hxpos]
    by_contra hge
    push Not at hge
    have hpsi_ge : (1 + δ) * x ≤ ψ x := by
      have hδle : δ ≤ ε := min_le_left _ _
      have : (1 + δ) * x ≤ (1 + ε) * x := by nlinarith
      exact this.trans ((le_div_iff₀ hxpos).mp hge)
    have hlow : eta ≤ ∫ t in (Real.log x)..(Real.log x + Real.log (1 + δ / 2)), fPsiReal t := by
      have hmono : ∀ t ∈ Icc (Real.log x) (Real.log x + Real.log (1 + δ / 2)),
          (1 + δ) * x * Real.exp (-t) - 1 ≤ fPsiReal t := by
        intro t ht
        have hx_le : x ≤ Real.exp t := by
          rw [← Real.log_le_iff_le_exp hxpos]; exact ht.1
        have hpm := Chebyshev.psi_mono hx_le
        dsimp [fPsiReal]
        nlinarith [Real.exp_nonneg (-t)]
      have hintL : IntervalIntegrable (fun t : ℝ => (1 + δ) * x * Real.exp (-t) - 1) volume
          (Real.log x) (Real.log x + Real.log (1 + δ / 2)) :=
        ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).sub continuous_const).intervalIntegrable _ _
      have hcalc : (∫ t in (Real.log x)..(Real.log x + Real.log (1 + δ / 2)),
          ((1 + δ) * x * Real.exp (-t) - 1)) = eta := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hanti_der ((1 + δ) * x) t) hintL]
        have he1 : Real.exp (-(Real.log x)) = x⁻¹ := by rw [Real.exp_neg, Real.exp_log hxpos]
        have he2 : Real.exp (-(Real.log x + Real.log (1 + δ / 2))) = x⁻¹ * (1 + δ / 2)⁻¹ := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hxpos,
            Real.exp_log (by linarith)]
        rw [he1, he2]
        dsimp [eta]
        field_simp [hxpos.ne', show (1 + δ / 2 : ℝ) ≠ 0 by linarith]
        ring
      rw [← hcalc]
      exact intervalIntegral.integral_mono_on (by linarith) hintL (hint_f _ _) hmono
    linarith [hA (Real.log x) hlogx]
  have hLower : ∀ᶠ x : ℝ in atTop, 1 - ε < ψ x / x := by
    set δ : ℝ := min (ε / 2) (1 / 2)
    have hδpos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδlt : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hc_pos : 0 < -Real.log (1 - δ / 2) := by
      have : Real.log (1 - δ / 2) < 0 := Real.log_neg (by linarith) (by linarith)
      linarith
    set eta : ℝ := -Real.log (1 - δ / 2) - (1 - δ) * (1 / (1 - δ / 2) - 1)
    have heta_pos : 0 < eta := by
      have hlog : δ / 2 ≤ -Real.log (1 - δ / 2) := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - δ / 2)
        linarith
      dsimp [eta]
      have hne : (1 - δ / 2 : ℝ) ≠ 0 := by linarith
      have h1 : (1 - δ) * (1 / (1 - δ / 2) - 1) = (1 - δ) * (δ / 2) / (1 - δ / 2) := by
        rw [div_sub_one hne]
        ring
      rw [h1]
      have h2 : (1 - δ) * (δ / 2) / (1 - δ / 2) < δ / 2 := by
        rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 - δ / 2)]
        nlinarith
      linarith
    have hsmall := (hcauchy (-Real.log (1 - δ / 2)) hc_pos).eventually (lt_mem_nhds (neg_lt_zero.mpr heta_pos))
    rw [Filter.eventually_atTop] at hsmall ⊢
    rcases hsmall with ⟨A, hA⟩
    refine ⟨max 2 (Real.exp (A - Real.log (1 - δ / 2))), fun x hx => ?_⟩
    have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
    have hxpos : 0 < x := by linarith
    have hloga : A ≤ Real.log x + Real.log (1 - δ / 2) := by
      have h1 := le_trans (le_max_right _ _) hx
      rw [← Real.le_log_iff_exp_le hxpos] at h1
      linarith
    by_contra hle
    push Not at hle
    have hpsi_le : ψ x ≤ (1 - δ) * x := by
      have hδle : δ ≤ ε := le_trans (min_le_left _ _) (by linarith)
      have : (1 - ε) * x ≤ (1 - δ) * x := by nlinarith
      exact ((div_le_iff₀ hxpos).mp hle).trans this
    set a : ℝ := Real.log x + Real.log (1 - δ / 2)
    have hac : a + (-Real.log (1 - δ / 2)) = Real.log x := by dsimp [a]; ring
    have hhi : ∫ t in a..(a + -Real.log (1 - δ / 2)), fPsiReal t ≤ -eta := by
      have hmono : ∀ t ∈ Icc a (a + -Real.log (1 - δ / 2)),
          fPsiReal t ≤ (1 - δ) * x * Real.exp (-t) - 1 := by
        intro t ht
        have htx : Real.exp t ≤ x := by
          rw [← Real.le_log_iff_exp_le hxpos]; rw [hac] at ht; exact ht.2
        have hpm := Chebyshev.psi_mono htx
        dsimp [fPsiReal]
        nlinarith [Real.exp_nonneg (-t)]
      have hintR : IntervalIntegrable (fun t : ℝ => (1 - δ) * x * Real.exp (-t) - 1) volume
          a (a + -Real.log (1 - δ / 2)) :=
        ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).sub continuous_const).intervalIntegrable _ _
      have hcalc : (∫ t in a..(a + -Real.log (1 - δ / 2)), ((1 - δ) * x * Real.exp (-t) - 1)) = -eta := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hanti_der ((1 - δ) * x) t) hintR, hac]
        have he1 : Real.exp (-Real.log x) = x⁻¹ := by rw [Real.exp_neg, Real.exp_log hxpos]
        have he2 : Real.exp (-a) = x⁻¹ * (1 - δ / 2)⁻¹ := by
          dsimp [a]
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hxpos,
            Real.exp_log (by linarith)]
        rw [he1, he2]
        dsimp [eta, a]
        have hne : (1 - δ / 2 : ℝ) ≠ 0 := by linarith
        have hmul1 : (1 - δ) * x * x⁻¹ = 1 - δ := by field_simp [hxpos.ne']
        have hmul2 : (1 - δ) * x * (x⁻¹ * (1 - δ / 2)⁻¹) = (1 - δ) * (1 / (1 - δ / 2)) := by
          field_simp [hxpos.ne', hne]
        rw [hmul1, hmul2]
        ring
      rw [← hcalc]
      exact intervalIntegral.integral_mono_on (by linarith) (hint_f _ _) hintR hmono
    linarith [hA a hloga]
  filter_upwards [hUpper, hLower] with x hu hl
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma theta_asymptotic_one :
    Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1) := by
  have hdiff : Tendsto (fun x : ℝ => (ψ x - θ x) / x) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun x : ℝ => 2 * (Real.log x / Real.sqrt x)) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
      have h2 : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
        simp [Real.sqrt_eq_rpow]
      simpa using h2.const_mul 2
    refine squeeze_zero' ?_ ?_ hsqrt
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) (by linarith)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have h1 := Chebyshev.psi_sub_theta_le hx
      have hxpos : 0 < x := by linarith
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
      rw [div_le_iff₀ hxpos]
      calc ψ x - θ x ≤ 2 * Real.sqrt x * Real.log x := h1
        _ = 2 * (Real.log x / Real.sqrt x) * (Real.sqrt x * Real.sqrt x) := by
            field_simp [(Real.sqrt_pos.mpr hxpos).ne']
        _ = 2 * (Real.log x / Real.sqrt x) * x := by rw [hsq]
  have h := psi_asymptotic_one.sub hdiff
  rw [sub_zero] at h
  refine h.congr fun x => ?_
  ring

private lemma pnt_short_gap (η : ℝ) (hη : 0 < η) :
    ∀ᶠ z : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℝ) ≤ (1 + η) * z := by
  have h1 := theta_asymptotic_one
  have h2 : Tendsto (fun z : ℝ => θ ((1 + η) * z) / ((1 + η) * z)) atTop (𝓝 1) :=
    h1.comp (Tendsto.const_mul_atTop (by linarith) tendsto_id)
  have hratio : Tendsto (fun z : ℝ => (θ ((1 + η) * z) - θ z) / z) atTop (𝓝 η) := by
    have hmul := (h2.const_mul (1 + η)).sub h1
    have hlim : (1 + η) * 1 - 1 = η := by ring
    rw [hlim] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hz0 : z ≠ 0 := by linarith
    have h1η : (1 + η : ℝ) ≠ 0 := by linarith
    field_simp [hz0, h1η]
  have hpos := hratio.eventually (lt_mem_nhds hη)
  rw [Filter.eventually_atTop] at hpos ⊢
  rcases hpos with ⟨Z, hZ⟩
  refine ⟨max 1 (Nat.ceil Z), fun z hz => ?_⟩
  have hz1 : 1 ≤ z := le_trans (le_max_left _ _) hz
  have hzZ : Z ≤ (z : ℝ) := le_trans (Nat.le_ceil Z) (by exact_mod_cast le_trans (le_max_right _ _) hz)
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hz1
  have hlt : θ (z : ℝ) < θ ((1 + η) * (z : ℝ)) := by
    have h0 : 0 < (θ ((1 + η) * (z : ℝ)) - θ (z : ℝ)) / (z : ℝ) := hZ (z : ℝ) hzZ
    have h1 := (lt_div_iff₀ hzpos).mp h0
    linarith
  by_contra hnone
  push Not at hnone
  have hle : θ ((1 + η) * (z : ℝ)) ≤ θ (z : ℝ) := by
    rw [Chebyshev.theta, Chebyshev.theta]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
      refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
      rw [Nat.floor_natCast]
      have hple : (p : ℝ) ≤ (1 + η) * (z : ℝ) := (Nat.le_floor_iff (by positivity)).mp hp.1.2
      by_contra hgt
      push Not at hgt
      linarith [hnone p hp.2 hgt]
    · intro p hp _
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      exact Real.log_nonneg (by exact_mod_cast hp.2.one_le)
  linarith


end PNT

section Comb
open Finset Filter Asymptotics OMA.S_oeis_a086753
open scoped Topology Chebyshev Nat.Prime

private lemma mem_medShell {n D K H j : ℕ} {p : ℕ × ℕ} :
    p ∈ medShell n D K H j ↔ p ∈ discardedTriples n ∧ n ≤ D * (p.2 - p.1) ∧
      ∃ r s : ℕ, 1 ≤ r ∧ r ≤ K * s ∧ H < s ∧ 2 ^ j * s ≤ n ∧ n < 2 ^ (j + 1) * s ∧
        2 * r + s ≤ p.2 - p.1 ∧
        (∏ i ∈ Finset.Icc 1 r, (p.1 + i)) * (∏ l ∈ Finset.Icc 1 s, ((n - p.1 - p.2) + l)) =
          ∏ l ∈ Finset.range (r + s), (p.2 - l) := by
  classical
  simp only [medShell, mem_filter]

private lemma mem_sortedTriples {n : ℕ} {p : ℕ × ℕ} :
    p ∈ sortedTriples n ↔ p.1 ≤ p.2 ∧ p.1 + 2 * p.2 ≤ n := by
  simp only [sortedTriples, mem_filter, mem_product, mem_range]
  omega

private lemma mem_retainedTriples {n : ℕ} {p : ℕ × ℕ} :
    p ∈ retainedTriples n ↔ p ∈ sortedTriples n ∧
      ∀ q ∈ sortedTriples n, factProd n p = factProd n q → p.1 + p.2 ≤ q.1 + q.2 :=
  mem_filter

private lemma lt_div_succ_mul (a b : ℕ) (hb : 0 < b) : a < (a / b + 1) * b := by
  have hm := Nat.div_add_mod a b
  have hr := Nat.mod_lt a hb
  have hmul : (a / b + 1) * b = b * (a / b) + b := by ring
  omega

private lemma mem_discardedTriples {n : ℕ} {p : ℕ × ℕ} :
    p ∈ discardedTriples n ↔ p ∈ sortedTriples n ∧
      ∃ q ∈ sortedTriples n, factProd n p = factProd n q ∧ q.1 + q.2 < p.1 + p.2 :=
  mem_filter

private lemma sum_biUnion_le_sum_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hun : ∑ a ∈ t i ∪ s.biUnion t, f a ≤ ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg (fun a _ => hf a)
      linarith
    linarith

private lemma card_sortedTriples_add_three (n : ℕ) :
    (sortedTriples (n + 3)).card = (sortedTriples n).card + (n + 3) / 2 + 1 := by
  have hpart : sortedTriples (n + 3) =
      ((sortedTriples (n + 3)).filter (fun p => p.1 = 0)) ∪
      ((sortedTriples (n + 3)).filter (fun p => 1 ≤ p.1)) := by
    ext p
    simp only [mem_union, mem_filter]
    constructor
    · intro hp; by_cases h0 : p.1 = 0 <;> [exact Or.inl ⟨hp, h0⟩; exact Or.inr ⟨hp, by omega⟩]
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint ((sortedTriples (n + 3)).filter (fun p => p.1 = 0))
      ((sortedTriples (n + 3)).filter (fun p => 1 ≤ p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter] at hp1 hp2
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  have h0 : ((sortedTriples (n + 3)).filter (fun p => p.1 = 0)).card = (n + 3) / 2 + 1 := by
    have heq : (sortedTriples (n + 3)).filter (fun p => p.1 = 0) =
        (Finset.range ((n + 3) / 2 + 1)).image (fun y => (0, y)) := by
      ext ⟨x, y⟩
      simp only [sortedTriples, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _⟩, _, hle⟩, rfl⟩
        exact ⟨y, by omega, rfl, rfl⟩
      · rintro ⟨k, hk, rfl, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
  have h1 : ((sortedTriples (n + 3)).filter (fun p => 1 ≤ p.1)).card = (sortedTriples n).card := by
    have heq : (sortedTriples (n + 3)).filter (fun p => 1 ≤ p.1) =
        (sortedTriples n).image (fun p => (p.1 + 1, p.2 + 1)) := by
      ext ⟨x, y⟩
      simp only [sortedTriples, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hxy, hle⟩, hx1⟩
        refine ⟨(x - 1, y - 1), ⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_, ?_⟩ <;> omega
      · rintro ⟨⟨a, b⟩, ⟨⟨_, _⟩, hab, hle⟩, rfl, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
    rw [heq, Finset.card_image_of_injective _ (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega))]
  omega

private lemma card_sortedTriples_bounds (n : ℕ) :
    n ^ 2 + 6 * n ≤ 12 * (sortedTriples n).card ∧ 12 * (sortedTriples n).card ≤ n ^ 2 + 6 * n + 12 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h6 : n < 6
    · interval_cases n <;> decide
    · have hm : n - 6 < n := by omega
      have hih := ih (n - 6) hm
      have h3a := card_sortedTriples_add_three (n - 6)
      have h3b := card_sortedTriples_add_three (n - 3)
      have heq1 : n - 6 + 3 = n - 3 := by omega
      have heq2 : n - 3 + 3 = n := by omega
      rw [heq1] at h3a
      rw [heq2] at h3b
      have hstep : (sortedTriples n).card = (sortedTriples (n - 6)).card + n := by omega
      have hsq : n ^ 2 + 6 * n = (n - 6) ^ 2 + 6 * (n - 6) + 12 * n := by
        zify [show 6 ≤ n by omega]; ring
      omega

private lemma factProd_dvd_factorial {n i j : ℕ} (hij : i + j ≤ n) :
    factProd n (i, j) ∣ n.factorial := by
  dsimp [factProd]
  have h1 : i.factorial * j.factorial ∣ (i + j).factorial :=
    Nat.factorial_mul_factorial_dvd_factorial_add i j
  have h2 : (i + j).factorial * (n - (i + j)).factorial ∣ n.factorial :=
    Nat.factorial_mul_factorial_dvd_factorial hij
  have h3 : n - i - j = n - (i + j) := by omega
  rw [h3]
  exact (mul_dvd_mul_right h1 _).trans h2

private lemma trinom_eq_iff {n i j i' j' : ℕ} (h1 : i + j ≤ n) (h2 : i' + j' ≤ n) :
    trinom n i j = trinom n i' j' ↔ factProd n (i, j) = factProd n (i', j') := by
  constructor
  · intro heq
    have hd1 := factProd_dvd_factorial h1
    have hd2 := factProd_dvd_factorial h2
    have hmul1 : trinom n i j * factProd n (i, j) = n.factorial := Nat.div_mul_cancel hd1
    have hmul2 : trinom n i' j' * factProd n (i', j') = n.factorial := Nat.div_mul_cancel hd2
    have hpos : 0 < trinom n i j := by
      have hfpos : 0 < n.factorial := Nat.factorial_pos n
      by_contra h0
      have hz : trinom n i j = 0 := by omega
      rw [hz, zero_mul] at hmul1
      omega
    rw [heq] at hmul1
    have : trinom n i' j' * factProd n (i, j) = trinom n i' j' * factProd n (i', j') := hmul1.trans hmul2.symm
    exact Nat.eq_of_mul_eq_mul_left (heq ▸ hpos) this
  · intro heq
    simp only [trinom, factProd] at heq ⊢
    rw [heq]

private lemma prod_Icc_eq_factorial_div (a k : ℕ) :
    (∏ i ∈ Finset.Icc 1 k, (a + i)) * a.factorial = (a + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), show a + (k + 1) = (a + k) + 1 by omega,
      mul_comm (∏ _ ∈ _, _), mul_assoc, ih, Nat.factorial_succ]

private lemma prod_range_sub_eq_factorial (y m : ℕ) (hm : m ≤ y) :
    (∏ l ∈ Finset.range m, (y - l)) * (y - m).factorial = y.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hle : m ≤ y := by omega
    rw [Finset.prod_range_succ, mul_assoc,
      show (y - m) * (y - (m + 1)).factorial = (y - m).factorial by
        have hpos : y - m = (y - (m + 1)) + 1 := by omega
        rw [hpos, Nat.factorial_succ],
      ih hle]

private lemma factorial_mul_strict_mono {x x' y y' : ℕ}
    (hsum : x + y = x' + y') (hlt : x < x') (hle : x' ≤ y') :
    x'.factorial * y'.factorial < x.factorial * y.factorial := by
  set k := x' - x
  have hk : 1 ≤ k := by omega
  have hx' : x' = x + k := by omega
  have hy : y = y' + k := by omega
  rw [hx', hy, ← prod_Icc_eq_factorial_div x k, ← prod_Icc_eq_factorial_div y' k]
  have hprod : ∏ i ∈ Finset.Icc 1 k, (x + i) < ∏ i ∈ Finset.Icc 1 k, (y' + i) := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro i hi; exact Nat.pos_of_ne_zero (by simp only [mem_Icc] at hi; omega)
    · intro i hi; simp only [mem_Icc] at hi; omega
    · exact ⟨1, by simp only [mem_Icc]; omega⟩
  have hfac : 0 < x.factorial * y'.factorial := mul_pos (Nat.factorial_pos x) (Nat.factorial_pos y')
  calc ((∏ i ∈ Finset.Icc 1 k, (x + i)) * x.factorial) * y'.factorial
      = (∏ i ∈ Finset.Icc 1 k, (x + i)) * (x.factorial * y'.factorial) := by ring
    _ < (∏ i ∈ Finset.Icc 1 k, (y' + i)) * (x.factorial * y'.factorial) :=
        Nat.mul_lt_mul_of_pos_right hprod hfac
    _ = x.factorial * ((∏ i ∈ Finset.Icc 1 k, (y' + i)) * y'.factorial) := by ring

private lemma card_retainedTriples_eq_a (n : ℕ) : (retainedTriples n).card = a n := by
  dsimp [a]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => trinom n p.1 p.2) (retainedTriples n : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    rw [Finset.mem_coe, mem_retainedTriples] at hp hq
    have hpS := mem_sortedTriples.mp hp.1
    have hqS := mem_sortedTriples.mp hq.1
    have hfp : factProd n p = factProd n q := (trinom_eq_iff (by omega) (by omega)).mp heq
    have hsum1 : p.1 + p.2 ≤ q.1 + q.2 := hp.2 q hq.1 hfp
    have hsum2 : q.1 + q.2 ≤ p.1 + p.2 := hq.2 p hp.1 hfp.symm
    have hsum : p.1 + p.2 = q.1 + q.2 := le_antisymm hsum1 hsum2
    have hmul : p.1.factorial * p.2.factorial = q.1.factorial * q.2.factorial := by
      dsimp [factProd] at hfp
      have hz : n - p.1 - p.2 = n - q.1 - q.2 := by omega
      rw [hz] at hfp
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) hfp
    rcases lt_trichotomy p.1 q.1 with hlt | heq1 | hgt
    · exact absurd hmul (ne_of_gt (factorial_mul_strict_mono hsum hlt (by omega)))
    · exact Prod.ext heq1 (by omega)
    · exact absurd hmul.symm (ne_of_gt (factorial_mul_strict_mono hsum.symm hgt (by omega)))
  have himg : (retainedTriples n).image (fun p => trinom n p.1 p.2) =
      (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter (fun p => p.1 + p.2 ≤ n)).image
        (fun p => trinom n p.1 p.2) := by
    ext v
    simp only [mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpS := mem_sortedTriples.mp (mem_retainedTriples.mp hp).1
      exact ⟨p, by simp only [mem_filter, mem_product, mem_range]; omega, rfl⟩
    · rintro ⟨⟨i, j⟩, hij, rfl⟩
      simp only [mem_filter, mem_product, mem_range] at hij
      set k := n - i - j
      -- Sort (i, j, k)
      have hex_sorted : ∃ p ∈ sortedTriples n, trinom n p.1 p.2 = trinom n i j := by
        have hperm : ∀ u v w : ℕ, u + v + w = n → u ≤ v → v ≤ w →
            u.factorial * v.factorial * w.factorial = i.factorial * j.factorial * k.factorial →
            ∃ p ∈ sortedTriples n, trinom n p.1 p.2 = trinom n i j := by
          intro u v w hsum huv hvw hfac
          refine ⟨(u, v), by simp only [sortedTriples, mem_filter, mem_product, mem_range]; omega, ?_⟩
          rw [trinom_eq_iff (by omega) (by omega)]
          dsimp [factProd]
          have hw : n - u - v = w := by omega
          rw [hw]; exact hfac
        by_cases h1 : i ≤ j
        · by_cases h2 : j ≤ k
          · exact hperm i j k (by omega) h1 h2 rfl
          · by_cases h3 : i ≤ k
            · exact hperm i k j (by omega) h3 (by omega) (by ring)
            · exact hperm k i j (by omega) (by omega) h1 (by ring)
        · by_cases h2 : i ≤ k
          · exact hperm j i k (by omega) (by omega) h2 (by ring)
          · by_cases h3 : j ≤ k
            · exact hperm j k i (by omega) h3 (by omega) (by ring)
            · exact hperm k j i (by omega) (by omega) (by omega) (by ring)
      rcases hex_sorted with ⟨p₀, hp₀, hp₀_tr⟩
      set S := (sortedTriples n).filter (fun q => factProd n q = factProd n p₀)
      have hSne : S.Nonempty := ⟨p₀, mem_filter.mpr ⟨hp₀, rfl⟩⟩
      obtain ⟨q, hqS, hqmin⟩ := S.exists_min_image (fun q => q.1 + q.2) hSne
      simp only [S, mem_filter] at hqS
      refine ⟨q, ?_, ?_⟩
      · simp only [retainedTriples, mem_filter]
        refine ⟨hqS.1, fun q' hq' hfp' => ?_⟩
        exact hqmin q' (mem_filter.mpr ⟨hq', hfp'.symm.trans hqS.2⟩)
      · rw [← hp₀_tr]
        have hq_le : q.1 + q.2 ≤ n := by
          simp only [sortedTriples, mem_filter, mem_product, mem_range] at hqS; omega
        have hp₀_le : p₀.1 + p₀.2 ≤ n := by
          simp only [sortedTriples, mem_filter, mem_product, mem_range] at hp₀; omega
        exact (trinom_eq_iff hq_le hp₀_le).mpr hqS.2
  rw [← himg, Finset.card_image_of_injOn hinj]

private lemma card_sortedTriples_eq_add (n : ℕ) :
    (sortedTriples n).card = a n + (discardedTriples n).card := by
  rw [← card_retainedTriples_eq_a n]
  have hpart : sortedTriples n = retainedTriples n ∪ discardedTriples n := by
    ext p
    simp only [mem_union, retainedTriples, discardedTriples, mem_filter]
    constructor
    · intro hp
      by_cases h : ∀ q ∈ sortedTriples n, factProd n p = factProd n q → p.1 + p.2 ≤ q.1 + q.2
      · exact Or.inl ⟨hp, h⟩
      · push Not at h; exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint (retainedTriples n) (discardedTriples n) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [retainedTriples, discardedTriples, mem_filter] at hp1 hp2
    rcases hp2.2 with ⟨q, hq, hfp, hlt⟩
    linarith [hp1.2 q hq hfp]
  rw [hpart, Finset.card_union_of_disjoint hdisj]

private lemma discarded_has_collision {n x y : ℕ} (hmem : (x, y) ∈ discardedTriples n) :
    let z := n - x - y
    ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ 2 * r + s ≤ y - x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      (∏ i ∈ Finset.Icc 1 r, (x + i)) * (∏ j ∈ Finset.Icc 1 s, (z + j)) =
        ∏ l ∈ Finset.range (r + s), (y - l) ∧
      ∀ p : ℕ, p.Prime → z < p → ¬ p ≤ z + s := by
  rcases mem_discardedTriples.mp hmem with ⟨hpS, ⟨x', y'⟩, hqS, hfp, hsumlt⟩
  obtain ⟨hxy, h2y⟩ := mem_sortedTriples.mp hpS
  obtain ⟨hx'y', h2y'⟩ := mem_sortedTriples.mp hqS
  set z := n - x - y
  set z' := n - x' - y'
  have hz_sum : x + y + z = n := by omega
  have hz'_sum : x' + y' + z' = n := by omega
  have hyz : y ≤ z := by omega
  have hy'z' : y' ≤ z' := by omega
  have hzlt : z < z' := by omega
  set s := z' - z
  have hs1 : 1 ≤ s := by omega
  have hz'eq : z' = z + s := by omega
  -- Prove x < x'
  have hxx' : x < x' := by
    by_contra hle
    push Not at hle
    set d := x - x'
    have hx_eq : x = x' + d := by omega
    by_cases hds : d ≤ s
    · have hy_eq : y = y' + (s - d) := by omega
      have h1 : (∏ i ∈ Finset.Icc 1 d, (x' + i)) * (∏ j ∈ Finset.Icc 1 (s - d), (y' + j)) <
          ∏ j ∈ Finset.Icc 1 s, (z + j) := by
        have hA : ∏ i ∈ Finset.Icc 1 d, (x' + i) ≤ z ^ d := by
          calc ∏ i ∈ Finset.Icc 1 d, (x' + i) ≤ ∏ _ ∈ Finset.Icc 1 d, z := by
                apply Finset.prod_le_prod'
                intro i hi; simp only [mem_Icc] at hi; omega
            _ = z ^ d := by simp
        have hB : ∏ j ∈ Finset.Icc 1 (s - d), (y' + j) ≤ z ^ (s - d) := by
          calc ∏ j ∈ Finset.Icc 1 (s - d), (y' + j) ≤ ∏ _ ∈ Finset.Icc 1 (s - d), z := by
                apply Finset.prod_le_prod'
                intro j hj; simp only [mem_Icc] at hj; omega
            _ = z ^ (s - d) := by simp
        have hC : z ^ s < ∏ j ∈ Finset.Icc 1 s, (z + j) := by
          by_cases hz0 : z = 0
          · rw [hz0, zero_pow (by omega)]
            exact Finset.prod_pos (fun j hj => by simp only [mem_Icc] at hj; omega)
          · have hpow : z ^ s = ∏ _ ∈ Finset.Icc 1 s, z := by simp
            rw [hpow]
            apply Finset.prod_lt_prod_of_nonempty
            · intro _ _; omega
            · intro j hj; simp only [mem_Icc] at hj; omega
            · exact ⟨1, by simp only [mem_Icc]; omega⟩
        calc (∏ i ∈ Finset.Icc 1 d, (x' + i)) * (∏ j ∈ Finset.Icc 1 (s - d), (y' + j))
            ≤ z ^ d * z ^ (s - d) := Nat.mul_le_mul hA hB
          _ = z ^ (d + (s - d)) := (pow_add z d (s - d)).symm
          _ = z ^ s := by rw [Nat.add_sub_cancel' hds]
          _ < ∏ j ∈ Finset.Icc 1 s, (z + j) := hC
      have hfac_eq : x.factorial * y.factorial * z.factorial = x'.factorial * y'.factorial * z'.factorial := hfp
      rw [hx_eq, hy_eq, hz'eq, ← prod_Icc_eq_factorial_div x' d, ← prod_Icc_eq_factorial_div y' (s - d),
        ← prod_Icc_eq_factorial_div z s] at hfac_eq
      have hpos : 0 < x'.factorial * y'.factorial * z.factorial :=
        mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
      have heq_p : (∏ i ∈ Finset.Icc 1 d, (x' + i)) * (∏ j ∈ Finset.Icc 1 (s - d), (y' + j)) =
          ∏ j ∈ Finset.Icc 1 s, (z + j) := by
        apply Nat.eq_of_mul_eq_mul_right hpos
        linear_combination hfac_eq
      omega
    · have hsd : s < d := by omega
      have hy'_eq : y' = y + (d - s) := by omega
      have h1 : ∏ i ∈ Finset.Icc 1 d, (x' + i) <
          (∏ j ∈ Finset.Icc 1 (d - s), (y + j)) * (∏ j ∈ Finset.Icc 1 s, (z + j)) := by
        have hA : ∏ i ∈ Finset.Icc 1 d, (x' + i) ≤ x ^ d := by
          calc ∏ i ∈ Finset.Icc 1 d, (x' + i) ≤ ∏ _ ∈ Finset.Icc 1 d, x := by
                apply Finset.prod_le_prod'
                intro i hi; simp only [mem_Icc] at hi; omega
            _ = x ^ d := by simp
        have hB : x ^ (d - s) < ∏ j ∈ Finset.Icc 1 (d - s), (y + j) := by
          have hpow : x ^ (d - s) = ∏ _ ∈ Finset.Icc 1 (d - s), x := by simp
          rw [hpow]
          apply Finset.prod_lt_prod_of_nonempty
          · intro _ _; omega
          · intro j hj; simp only [mem_Icc] at hj; omega
          · exact ⟨1, by simp only [mem_Icc]; omega⟩
        have hC : x ^ s < ∏ j ∈ Finset.Icc 1 s, (z + j) := by
          have hpow : x ^ s = ∏ _ ∈ Finset.Icc 1 s, x := by simp
          rw [hpow]
          apply Finset.prod_lt_prod_of_nonempty
          · intro _ _; omega
          · intro j hj; simp only [mem_Icc] at hj; omega
          · exact ⟨1, by simp only [mem_Icc]; omega⟩
        calc ∏ i ∈ Finset.Icc 1 d, (x' + i)
            ≤ x ^ d := hA
          _ = x ^ (d - s) * x ^ s := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hsd)]
          _ < (∏ j ∈ Finset.Icc 1 (d - s), (y + j)) * (∏ j ∈ Finset.Icc 1 s, (z + j)) :=
              Nat.mul_lt_mul_of_lt_of_lt hB hC
      have hfac_eq : x.factorial * y.factorial * z.factorial = x'.factorial * y'.factorial * z'.factorial := hfp
      rw [hx_eq, hy'_eq, hz'eq, ← prod_Icc_eq_factorial_div x' d, ← prod_Icc_eq_factorial_div y (d - s),
        ← prod_Icc_eq_factorial_div z s] at hfac_eq
      have hpos : 0 < x'.factorial * y.factorial * z.factorial :=
        mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
      have heq_p : ∏ i ∈ Finset.Icc 1 d, (x' + i) =
          (∏ j ∈ Finset.Icc 1 (d - s), (y + j)) * (∏ j ∈ Finset.Icc 1 s, (z + j)) := by
        apply Nat.eq_of_mul_eq_mul_right hpos
        linear_combination hfac_eq
      omega
  set r := x' - x
  have hr1 : 1 ≤ r := by omega
  have hx'eq : x' = x + r := by omega
  have hy'eq : y' = y - (r + s) := by omega
  have h2rs : 2 * r + s ≤ y - x := by omega
  have hrs_le_y : r + s ≤ y := by omega
  have hprod : (∏ i ∈ Finset.Icc 1 r, (x + i)) * (∏ j ∈ Finset.Icc 1 s, (z + j)) =
      ∏ l ∈ Finset.range (r + s), (y - l) := by
    have hfac_eq : x.factorial * y.factorial * z.factorial = x'.factorial * y'.factorial * z'.factorial := hfp
    rw [hx'eq, hy'eq, hz'eq, ← prod_Icc_eq_factorial_div x r, ← prod_Icc_eq_factorial_div z s,
      ← prod_range_sub_eq_factorial y (r + s) hrs_le_y] at hfac_eq
    have hpos : 0 < x.factorial * (y - (r + s)).factorial * z.factorial :=
      mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    linear_combination -hfac_eq
  have hnoprime : ∀ p : ℕ, p.Prime → z < p → ¬ p ≤ z + s := by
    intro p hp hzp hpzs
    have hdvd : p ∣ (z + s).factorial := hp.dvd_factorial.mpr hpzs
    have hdvd_rhs : p ∣ x'.factorial * y'.factorial * z'.factorial :=
      dvd_mul_of_dvd_right (hz'eq ▸ hdvd) _
    have hfac_eq : x.factorial * y.factorial * z.factorial = x'.factorial * y'.factorial * z'.factorial := hfp
    have hdvd_lhs : p ∣ x.factorial * y.factorial * z.factorial := hfac_eq.symm ▸ hdvd_rhs
    rcases hp.dvd_mul.mp hdvd_lhs with h1 | h3
    · rcases hp.dvd_mul.mp h1 with h1a | h2a
      · exact absurd (hp.dvd_factorial.mp h1a) (by omega)
      · exact absurd (hp.dvd_factorial.mp h2a) (by omega)
    · exact absurd (hp.dvd_factorial.mp h3) (by omega)
  exact ⟨r, s, hr1, hs1, h2rs, hxy, hyz, hz_sum, hprod, hnoprime⟩

private lemma collision_r_le_K_mul_s {n x y z r s D : ℕ}
    (hD : 4 ≤ D) (hr : 1 ≤ r) (hs : 1 ≤ s) (h2rs : 2 * r + s ≤ y - x)
    (hxy : x ≤ y) (hyz : y ≤ z) (hsum : x + y + z = n) (hband : n ≤ D * (y - x))
    (hprod : (∏ i ∈ Finset.Icc 1 r, (x + i)) * (∏ j ∈ Finset.Icc 1 s, (z + j)) =
      ∏ l ∈ Finset.range (r + s), (y - l)) :
    r ≤ (16 * D ^ 2 + 1) * s := by
  by_cases hsbig : n < 2 * D * s
  · have hry : r ≤ n := by omega
    have h1 : 2 * D * s ≤ (16 * D ^ 2 + 1) * s := Nat.mul_le_mul_right s (by nlinarith)
    omega
  · push Not at hsbig
    -- Split range (r + s) into first s terms and next r terms
    have hsplit : ∏ l ∈ Finset.range (r + s), (y - l) =
        (∏ j ∈ Finset.Icc 1 s, (y + 1 - j)) * (∏ i ∈ Finset.Icc 1 r, (y - s + 1 - i)) := by
      rw [add_comm r s, Finset.prod_range_add]
      congr 1
      · refine Finset.prod_bij (fun l _ => l + 1) (fun l hl => by simp only [mem_range] at hl; simp only [mem_Icc]; omega)
          (fun _ _ _ _ h => by omega) (fun j hj => ⟨j - 1, by simp only [mem_Icc] at hj; simp only [mem_range]; omega, by
            simp only [mem_Icc] at hj; omega⟩) (fun l _ => by omega)
      · refine Finset.prod_bij (fun l _ => l + 1) (fun l hl => by simp only [mem_range] at hl; simp only [mem_Icc]; omega)
          (fun _ _ _ _ h => by omega) (fun i hi => ⟨i - 1, by simp only [mem_Icc] at hi; simp only [mem_range]; omega, by
            simp only [mem_Icc] at hi; omega⟩) (fun l _ => by omega)
    rw [hsplit] at hprod
    have hprodR : (∏ i ∈ Finset.Icc 1 r, ((x + i : ℕ) : ℝ)) * (∏ j ∈ Finset.Icc 1 s, ((z + j : ℕ) : ℝ)) =
        (∏ j ∈ Finset.Icc 1 s, ((y + 1 - j : ℕ) : ℝ)) * (∏ i ∈ Finset.Icc 1 r, ((y - s + 1 - i : ℕ) : ℝ)) := by
      exact_mod_cast hprod
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hLHS_ge : (1 + 1 / (4 * (D : ℝ))) ^ (r / 2) ≤
        ∏ i ∈ Finset.Icc 1 r, ((y - s + 1 - i : ℕ) : ℝ) / ((x + i : ℕ) : ℝ) := by
      have hge1 : ∀ i ∈ Finset.Icc 1 r, (1 : ℝ) ≤ ((y - s + 1 - i : ℕ) : ℝ) / ((x + i : ℕ) : ℝ) := by
        intro i hi
        simp only [mem_Icc] at hi
        rw [one_le_div (by exact_mod_cast (by omega : 0 < x + i))]
        exact_mod_cast (by omega : x + i ≤ y - s + 1 - i)
      have hhalf : Finset.Icc 1 (r / 2) ⊆ Finset.Icc 1 r := by
        intro i hi; simp only [mem_Icc] at hi ⊢; omega
      have hstep1 : ∏ i ∈ Finset.Icc 1 (r / 2), ((y - s + 1 - i : ℕ) : ℝ) / ((x + i : ℕ) : ℝ) ≤
          ∏ i ∈ Finset.Icc 1 r, ((y - s + 1 - i : ℕ) : ℝ) / ((x + i : ℕ) : ℝ) := by
        have hunion : Finset.Icc 1 r = Finset.Icc 1 (r / 2) ∪ Finset.Ioc (r / 2) r := by
          ext i; simp only [mem_union, mem_Icc, mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Icc 1 (r / 2)) (Finset.Ioc (r / 2) r) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [mem_Icc, mem_Ioc] at hi1 hi2; omega
        rw [hunion, Finset.prod_union hdisj]
        have hge_rest : (1 : ℝ) ≤ ∏ i ∈ Finset.Ioc (r / 2) r, ((y - s + 1 - i : ℕ) : ℝ) / ((x + i : ℕ) : ℝ) :=
          Finset.one_le_prod (fun i hi => hge1 i (by simp only [mem_Ioc, mem_Icc] at hi ⊢; omega))
        have hnn : (0 : ℝ) ≤ ∏ i ∈ Finset.Icc 1 (r / 2), ((y - s + 1 - i : ℕ) : ℝ) / ((x + i : ℕ) : ℝ) :=
          Finset.prod_nonneg (fun _ _ => by positivity)
        calc _ = (∏ i ∈ Finset.Icc 1 (r / 2), ((y - s + 1 - i : ℕ) : ℝ) / ((x + i : ℕ) : ℝ)) * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hge_rest hnn
      have hstep2 : (1 + 1 / (4 * (D : ℝ))) ^ (r / 2) ≤
          ∏ i ∈ Finset.Icc 1 (r / 2), ((y - s + 1 - i : ℕ) : ℝ) / ((x + i : ℕ) : ℝ) := by
        have hpow : (1 + 1 / (4 * (D : ℝ))) ^ (r / 2) = ∏ _ ∈ Finset.Icc 1 (r / 2), (1 + 1 / (4 * (D : ℝ))) := by simp
        rw [hpow]
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro i hi
        simp only [mem_Icc] at hi
        have hden : (0 : ℝ) < ((x + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < x + i)
        have hden_le : ((x + i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : x + i ≤ n)
        have hgap : n ≤ 4 * D * (y - s + 1 - i - (x + i)) := by
          have hlin : y - x - s ≤ 2 * (y - s + 1 - i - (x + i)) := by omega
          have hsplit : y - x = (y - x - s) + s := by omega
          have hmul_eq : 2 * D * (y - x) = 2 * D * (y - x - s) + 2 * D * s := by
            conv_lhs => rw [hsplit]
            ring
          nlinarith only [hband, hsbig, hlin, hmul_eq]
        have hgapR : (n : ℝ) ≤ 4 * (D : ℝ) * (((y - s + 1 - i : ℕ) : ℝ) - ((x + i : ℕ) : ℝ)) := by
          have hsub : ((y - s + 1 - i - (x + i) : ℕ) : ℝ) = ((y - s + 1 - i : ℕ) : ℝ) - ((x + i : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          rw [← hsub]; exact_mod_cast hgap
        rw [le_div_iff₀ hden]
        have h1 : (1 / (4 * (D : ℝ))) * ((x + i : ℕ) : ℝ) ≤ (n : ℝ) / (4 * (D : ℝ)) := by
          rw [one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right hden_le (by positivity)
        have h2 : (n : ℝ) / (4 * (D : ℝ)) ≤ ((y - s + 1 - i : ℕ) : ℝ) - ((x + i : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith
      exact hstep2.trans hstep1
    have hRHS_le : ∏ j ∈ Finset.Icc 1 s, ((z + j : ℕ) : ℝ) / ((y + 1 - j : ℕ) : ℝ) ≤ (2 * (D : ℝ)) ^ s := by
      have hpow : (2 * (D : ℝ)) ^ s = ∏ _ ∈ Finset.Icc 1 s, (2 * (D : ℝ)) := by simp
      rw [hpow]
      apply Finset.prod_le_prod
      · intro j hj; positivity
      · intro j hj
        simp only [mem_Icc] at hj
        have hden : (0 : ℝ) < ((y + 1 - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < y + 1 - j)
        rw [div_le_iff₀ hden]
        have hle : z + j ≤ 2 * D * (y + 1 - j) := by
          have hzj : z + j ≤ n := by omega
          have hDy : n ≤ D * y := hband.trans (Nat.mul_le_mul_left D (by omega))
          have hDj : 2 * D * j ≤ n := (Nat.mul_le_mul_left (2 * D) hj.2).trans hsbig
          have hadd : (y + 1 - j) + j = y + 1 := by omega
          nlinarith only [hzj, hDy, hDj, hadd, hD]
        exact_mod_cast hle
    have hEq_div : ∏ i ∈ Finset.Icc 1 r, ((y - s + 1 - i : ℕ) : ℝ) / ((x + i : ℕ) : ℝ) =
        ∏ j ∈ Finset.Icc 1 s, ((z + j : ℕ) : ℝ) / ((y + 1 - j : ℕ) : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
      have hne1 : (∏ i ∈ Finset.Icc 1 r, ((x + i : ℕ) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i hi => by simp only [mem_Icc] at hi; exact_mod_cast (by omega : x + i ≠ 0))
      have hne2 : (∏ j ∈ Finset.Icc 1 s, ((y + 1 - j : ℕ) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j hj => by simp only [mem_Icc] at hj; exact_mod_cast (by omega : y + 1 - j ≠ 0))
      rw [div_eq_div_iff hne1 hne2]
      linarith
    have hcomb : (1 + 1 / (4 * (D : ℝ))) ^ (r / 2) ≤ (2 * (D : ℝ)) ^ s :=
      hLHS_ge.trans (hEq_div ▸ hRHS_le)
    have hbern : (2 : ℝ) ≤ (1 + 1 / (4 * (D : ℝ))) ^ (4 * D) := by
      have h1 := one_add_mul_le_pow
        (show (-2 : ℝ) ≤ 1 / (4 * (D : ℝ)) by linarith [show (0 : ℝ) < 1 / (4 * (D : ℝ)) by positivity]) (4 * D)
      have h2 : (4 * D : ℕ) * (1 / (4 * (D : ℝ))) = 1 := by push_cast; field_simp [hDpos.ne']
      linarith
    have h2pow : (2 * (D : ℝ)) ≤ (2 : ℝ) ^ (2 * D) := by
      have hnat : 2 * D ≤ 2 ^ (2 * D) := le_of_lt Nat.lt_two_pow_self
      exact_mod_cast hnat
    have hbound : (2 * (D : ℝ)) ^ s ≤ (1 + 1 / (4 * (D : ℝ))) ^ (8 * D ^ 2 * s) := by
      calc (2 * (D : ℝ)) ^ s
          ≤ ((2 : ℝ) ^ (2 * D)) ^ s := pow_le_pow_left₀ (by positivity) h2pow s
        _ ≤ (((1 + 1 / (4 * (D : ℝ))) ^ (4 * D)) ^ (2 * D)) ^ s :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbern _) s
        _ = (1 + 1 / (4 * (D : ℝ))) ^ (8 * D ^ 2 * s) := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hbase : (1 : ℝ) < 1 + 1 / (4 * (D : ℝ)) := by linarith [show (0 : ℝ) < 1 / (4 * (D : ℝ)) by positivity]
    have hle_exp : r / 2 ≤ 8 * D ^ 2 * s := by
      by_contra hgt
      push Not at hgt
      have hlt : (1 + 1 / (4 * (D : ℝ))) ^ (8 * D ^ 2 * s) < (1 + 1 / (4 * (D : ℝ))) ^ (r / 2) :=
        pow_lt_pow_right₀ hbase hgt
      linarith
    have hmul : 2 * (r / 2) ≤ 16 * D ^ 2 * s := by
      have := Nat.mul_le_mul_left 2 hle_exp
      linarith only [this]
    have hr_div : r ≤ 2 * (r / 2) + 1 := by omega
    calc r ≤ 2 * (r / 2) + 1 := hr_div
      _ ≤ 16 * D ^ 2 * s + s := Nat.add_le_add hmul hs
      _ = (16 * D ^ 2 + 1) * s := by ring

private lemma collision_x_unique {n z r s x₁ x₂ : ℕ}
    (hr : 1 ≤ r) (h1 : r + s ≤ n - z - x₁) (h2 : r + s ≤ n - z - x₂)
    (heq1 : (∏ i ∈ Finset.Icc 1 r, (x₁ + i)) * (∏ j ∈ Finset.Icc 1 s, (z + j)) =
      ∏ l ∈ Finset.range (r + s), (n - z - x₁ - l))
    (heq2 : (∏ i ∈ Finset.Icc 1 r, (x₂ + i)) * (∏ j ∈ Finset.Icc 1 s, (z + j)) =
      ∏ l ∈ Finset.range (r + s), (n - z - x₂ - l)) :
    x₁ = x₂ := by
  have hmono : ∀ a b : ℕ, a < b → r + s ≤ n - z - a → r + s ≤ n - z - b →
      (∏ i ∈ Finset.Icc 1 r, (a + i)) * (∏ j ∈ Finset.Icc 1 s, (z + j)) =
        ∏ l ∈ Finset.range (r + s), (n - z - a - l) →
      (∏ i ∈ Finset.Icc 1 r, (b + i)) * (∏ j ∈ Finset.Icc 1 s, (z + j)) =
        ∏ l ∈ Finset.range (r + s), (n - z - b - l) → False := by
    intro a b hab ha hb hA hB
    have hL : ∏ i ∈ Finset.Icc 1 r, (a + i) < ∏ i ∈ Finset.Icc 1 r, (b + i) := by
      apply Finset.prod_lt_prod_of_nonempty
      · intro i hi; simp only [mem_Icc] at hi; omega
      · intro i _; omega
      · exact ⟨1, by simp only [mem_Icc]; omega⟩
    have hR : ∏ l ∈ Finset.range (r + s), (n - z - b - l) <
        ∏ l ∈ Finset.range (r + s), (n - z - a - l) := by
      apply Finset.prod_lt_prod_of_nonempty
      · intro l hl; simp only [mem_range] at hl; omega
      · intro l hl; simp only [mem_range] at hl; omega
      · exact ⟨0, by simp only [mem_range]; omega⟩
    have hzpos : 0 < ∏ j ∈ Finset.Icc 1 s, (z + j) :=
      Finset.prod_pos (fun j hj => by simp only [mem_Icc] at hj; omega)
    have hmul := Nat.mul_lt_mul_of_pos_right hL hzpos
    omega
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact absurd hlt (fun h => hmono x₁ x₂ h h1 h2 heq1 heq2)
  · rfl
  · exact absurd hgt (fun h => hmono x₂ x₁ h h2 h1 heq2 heq1)

private lemma prime_pow_padicValNat_choose_le {p m k : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hk : k ≤ m) :
    p ^ padicValNat p (m.choose k) ≤ m := by
  have : Fact p.Prime := ⟨hp⟩
  have hfac : m.choose k * k.factorial * (m - k).factorial = m.factorial := by
    simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hk
  have hval : padicValNat p (m.choose k) + padicValNat p k.factorial + padicValNat p (m - k).factorial =
      padicValNat p m.factorial := by
    have hc0 : m.choose k ≠ 0 := (Nat.choose_pos hk).ne'
    have h1 : m.choose k * k.factorial ≠ 0 := mul_ne_zero hc0 (Nat.factorial_ne_zero k)
    rw [← padicValNat.mul hc0 (Nat.factorial_ne_zero k), ← padicValNat.mul h1 (Nat.factorial_ne_zero _), hfac]
  set b := Nat.log p m + 1
  have hb_m : Nat.log p m < b := Nat.lt_succ_self _
  have hb_k : Nat.log p k < b := lt_of_le_of_lt (Nat.log_mono_right hk) hb_m
  have hb_mk : Nat.log p (m - k) < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.sub_le m k)) hb_m
  rw [padicValNat_factorial hb_m, padicValNat_factorial hb_k, padicValNat_factorial hb_mk] at hval
  have hle : padicValNat p (m.choose k) ≤ Nat.log p m := by
    have hsum_le : ∑ i ∈ Finset.Ico 1 b, m / p ^ i ≤
        (∑ i ∈ Finset.Ico 1 b, k / p ^ i) + (∑ i ∈ Finset.Ico 1 b, (m - k) / p ^ i) + Nat.log p m := by
      have hcard : ∑ _ ∈ Finset.Ico 1 b, (1 : ℕ) = Nat.log p m := by simp [b]
      rw [← hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have hd : 0 < p ^ i := pow_pos hp.pos i
      have hdiv : (k + (m - k)) / p ^ i ≤ k / p ^ i + (m - k) / p ^ i + 1 := by
        have h1 := Nat.div_add_mod k (p ^ i)
        have h2 := Nat.div_add_mod (m - k) (p ^ i)
        have hm1 := Nat.mod_lt k hd
        have hm2 := Nat.mod_lt (m - k) hd
        have hlt : k + (m - k) < p ^ i * (k / p ^ i + (m - k) / p ^ i + 2) := by nlinarith
        have hle' := Nat.div_lt_of_lt_mul hlt
        omega
      rw [Nat.add_sub_cancel' hk] at hdiv
      simpa using hdiv
    omega
  exact (Nat.pow_le_pow_right hp.pos hle).trans (Nat.pow_log_le_self p (by omega))

private lemma choose_ge_div_pow (z s : ℕ) (hs : 1 ≤ s) :
    (((z + s : ℕ) : ℝ) / (s : ℝ)) ^ s ≤ ((z + s).choose s : ℝ) := by
  have hmul : ((z + s).choose s : ℝ) * (s.factorial : ℝ) = ∏ i ∈ Finset.range s, ((z + s - i : ℕ) : ℝ) := by
    have hnat : (z + s).choose s * s.factorial = ∏ i ∈ Finset.range s, (z + s - i) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show s ≤ z + s by omega)
      have h2 := prod_range_sub_eq_factorial (z + s) s (by omega)
      rw [show z + s - s = z by omega] at h1 h2
      apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos z)
      linarith
    exact_mod_cast hnat
  have hfac : (s.factorial : ℝ) = ∏ i ∈ Finset.range s, ((s - i : ℕ) : ℝ) := by
    have hnat : s.factorial = ∏ i ∈ Finset.range s, (s - i) := by
      have h2 := prod_range_sub_eq_factorial s s le_rfl
      simpa using h2.symm
    exact_mod_cast hnat
  have hs_ne : (s.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have hdiv : ((z + s).choose s : ℝ) = ∏ i ∈ Finset.range s, (((z + s - i : ℕ) : ℝ) / ((s - i : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, ← hfac, eq_div_iff hs_ne]
    exact hmul
  rw [hdiv]
  have hpow : (((z + s : ℕ) : ℝ) / (s : ℝ)) ^ s = ∏ _ ∈ Finset.range s, (((z + s : ℕ) : ℝ) / (s : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow]
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro i hi
  simp only [mem_range] at hi
  rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < s)) (by exact_mod_cast (by omega : 0 < s - i))]
  have hnat : (z + s) * (s - i) ≤ (z + s - i) * s := by
    zify [show i ≤ s by omega, show i ≤ z + s by omega]; nlinarith
  exact_mod_cast hnat

private lemma eventually_primeCounting_le_two :
    ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → (Nat.primeCounting m : ℝ) ≤ 2 * (m : ℝ) / Real.log m := by
  have hlog4 : Real.log 4 + 1 / 2 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp (3 / 2) := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : (16 : ℝ) ≤ (Real.exp (3 / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        have h3 : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) * 1 := by norm_num
        rw [h3, Real.exp_nat_mul]
        have hcube : (16 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
        exact hcube.trans (pow_le_pow_left₀ (by positivity) h1.le 3)
      nlinarith [Real.exp_nonneg (3 / 2)]
    have := Real.log_le_log (by norm_num) h4
    rw [Real.log_exp] at this
    linarith
  have hev := Chebyshev.eventually_primeCounting_le (ε := 1 / 2) (by norm_num)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨X, hX⟩
  refine ⟨max 16 (Nat.ceil X), le_max_left _ _, fun m hm => ?_⟩
  have hmX : X ≤ (m : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast le_trans (le_max_right _ _) hm)
  have h1 := hX (m : ℝ) hmX
  rw [Nat.floor_natCast] at h1
  have hlogpos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  refine h1.trans ?_
  gcongr

private lemma sum_inv_prime_sq_tail {M₀ M n : ℕ}
    (hM₀ : ∀ m : ℕ, M₀ ≤ m → (Nat.primeCounting m : ℝ) ≤ 2 * (m : ℝ) / Real.log m)
    (hMM₀ : M₀ ≤ M) (hM2 : 2 ≤ M) :
    ∑ p ∈ (Finset.Ioc M n).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 8 / ((M : ℝ) * Real.log M) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  set T := Nat.log 2 n + 1
  have hcover : (Finset.Ioc M n).filter Nat.Prime ⊆
      (Finset.range T).biUnion (fun t => (Finset.Ioc (2 ^ t * M) (2 ^ (t + 1) * M)).filter Nat.Prime) := by
    intro p hp
    simp only [mem_filter, mem_Ioc, mem_biUnion, mem_range] at hp ⊢
    set t := Nat.log 2 (p / M)
    have hpM : 1 ≤ p / M := Nat.div_pos (by omega) (by omega)
    have ht1 : 2 ^ t ≤ p / M := Nat.pow_log_le_self 2 (by omega)
    have ht2 : p / M < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by omega) (p / M)
    have htT : t < T := by
      have hle : p / M ≤ n := (Nat.div_le_self p M).trans hp.1.2
      have := Nat.log_mono_right (b := 2) hle
      omega
    have hgt : 2 ^ t * M < p := by
      by_cases ht0 : t = 0
      · rw [ht0]; simpa using hp.1.1
      · have hle : 2 ^ t * M ≤ p := (Nat.le_div_iff_mul_le (by omega)).mp ht1
        rcases eq_or_lt_of_le hle with heq | hlt
        · exfalso
          have hdvd : M ∣ p := ⟨2 ^ t, by linarith⟩
          rcases hp.2.eq_one_or_self_of_dvd M hdvd with h1 | hself
          · omega
          · have h2t : 2 ^ t = 1 := by nlinarith
            have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        · exact hlt
    have hle2 : p ≤ 2 ^ (t + 1) * M := by
      have h1 : p < (p / M + 1) * M := by
        have hm := Nat.div_add_mod p M
        have hr := Nat.mod_lt p (by omega : 0 < M)
        nlinarith
      have h2 : p / M + 1 ≤ 2 ^ (t + 1) := ht2
      have h3 := Nat.mul_le_mul_right M h2
      omega
    exact ⟨t, htT, ⟨hgt, hle2⟩, hp.2⟩
  have hstep1 : ∑ p ∈ (Finset.Ioc M n).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      ∑ t ∈ Finset.range T, ∑ p ∈ (Finset.Ioc (2 ^ t * M) (2 ^ (t + 1) * M)).filter Nat.Prime,
        (1 : ℝ) / ((p : ℝ) ^ 2) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)).trans
      (sum_biUnion_le_sum_nonneg _ _ _ (fun _ => by positivity))
  have hshell : ∀ t : ℕ,
      ∑ p ∈ (Finset.Ioc (2 ^ t * M) (2 ^ (t + 1) * M)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
        (4 / ((M : ℝ) * Real.log M)) * ((1 / 2 : ℝ) ^ t) := by
    intro t
    set Pt := (Finset.Ioc (2 ^ t * M) (2 ^ (t + 1) * M)).filter Nat.Prime
    have hcard_le : Pt.card ≤ Nat.primeCounting (2 ^ (t + 1) * M) := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      apply Finset.card_le_card
      intro p hp
      simp only [Pt, mem_filter, mem_Ioc, mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hterm_le : ∀ p ∈ Pt, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (((2 ^ t * M : ℕ) : ℝ) ^ 2) := by
      intro p hp
      simp only [Pt, mem_filter, mem_Ioc] at hp
      have hpos : (0 : ℝ) < ((2 ^ t * M : ℕ) : ℝ) := by positivity
      have hle : ((2 ^ t * M : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1.le
      gcongr
    have hsum1 : ∑ p ∈ Pt, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
        (Pt.card : ℝ) * (1 / (((2 ^ t * M : ℕ) : ℝ) ^ 2)) := by
      calc ∑ p ∈ Pt, (1 : ℝ) / ((p : ℝ) ^ 2)
          ≤ ∑ _ ∈ Pt, (1 / (((2 ^ t * M : ℕ) : ℝ) ^ 2)) := Finset.sum_le_sum hterm_le
        _ = (Pt.card : ℝ) * (1 / (((2 ^ t * M : ℕ) : ℝ) ^ 2)) := by simp [nsmul_eq_mul]
    have h2M : M₀ ≤ 2 ^ (t + 1) * M := le_trans hMM₀ (Nat.le_mul_of_pos_left M (by positivity))
    have hpi := hM₀ (2 ^ (t + 1) * M) h2M
    have hlog_ge : Real.log (M : ℝ) ≤ Real.log ((2 ^ (t + 1) * M : ℕ) : ℝ) :=
      Real.log_le_log hMpos (by exact_mod_cast Nat.le_mul_of_pos_left M (by positivity))
    have hpi2 : (Nat.primeCounting (2 ^ (t + 1) * M) : ℝ) ≤
        2 * ((2 ^ (t + 1) * M : ℕ) : ℝ) / Real.log M :=
      hpi.trans (div_le_div_of_nonneg_left (by positivity) hlogM hlog_ge)
    have hcardR : (Pt.card : ℝ) ≤ 2 * ((2 ^ (t + 1) * M : ℕ) : ℝ) / Real.log M :=
      (by exact_mod_cast hcard_le : (_ : ℝ) ≤ _).trans hpi2
    calc ∑ p ∈ Pt, (1 : ℝ) / ((p : ℝ) ^ 2)
        ≤ (2 * ((2 ^ (t + 1) * M : ℕ) : ℝ) / Real.log M) * (1 / (((2 ^ t * M : ℕ) : ℝ) ^ 2)) :=
          hsum1.trans (mul_le_mul_of_nonneg_right hcardR (by positivity))
      _ = (4 / ((M : ℝ) * Real.log M)) * ((1 / 2 : ℝ) ^ t) := by
          push_cast
          rw [pow_succ, one_div_pow]
          have h2t : ((2 : ℝ) ^ t) ≠ 0 := by positivity
          field_simp [hMpos.ne', hlogM.ne', h2t]
          ring
  have hgeom : ∑ t ∈ Finset.range T, ((1 / 2 : ℝ) ^ t) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ T := by positivity
    have halg : ((1 / 2 : ℝ) ^ T - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ T := by ring
    linarith
  calc ∑ p ∈ (Finset.Ioc M n).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)
      ≤ ∑ t ∈ Finset.range T, (4 / ((M : ℝ) * Real.log M)) * ((1 / 2 : ℝ) ^ t) :=
        hstep1.trans (Finset.sum_le_sum (fun t _ => hshell t))
    _ = (4 / ((M : ℝ) * Real.log M)) * ∑ t ∈ Finset.range T, ((1 / 2 : ℝ) ^ t) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (4 / ((M : ℝ) * Real.log M)) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 8 / ((M : ℝ) * Real.log M) := by ring

private lemma many_large_primes_dvd_choose {M₀ n z s j S M : ℕ}
    (hM₀ : ∀ m : ℕ, M₀ ≤ m → (Nat.primeCounting m : ℝ) ≤ 2 * (m : ℝ) / Real.log m)
    (hj : 12 ≤ j) (hS1 : 1 ≤ S) (hsS : S ≤ s) (h2js : 2 ^ j * s ≤ n)
    (hz : n ≤ 3 * z) (hzs : z + s ≤ n)
    (hM_eq : M = j * S / 100) (hMM₀ : M₀ ≤ M) (hlogM : Real.log (n : ℝ) ≤ 4 * Real.log (M : ℝ))
    (hn2 : 2 ≤ n) :
    ((j : ℝ) * (S : ℝ)) / (3 * Real.log (n : ℝ)) ≤
      (((Finset.Ioc M n).filter (fun p => p.Prime ∧ p ∣ (z + s).choose s)).card : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hs1 : 1 ≤ s := by omega
  -- Lower bound log (choose (z+s) s)
  have hratio : (2 : ℝ) ^ (j - 2) ≤ ((z + s : ℕ) : ℝ) / (s : ℝ) := by
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
    rw [le_div_iff₀ hs_pos]
    have hnat : 2 ^ (j - 2) * s ≤ z := by
      have h1 : 4 * 2 ^ (j - 2) = 2 ^ j := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (j - 2) = j by omega]
      nlinarith
    have hnat' : 2 ^ (j - 2) * s ≤ z + s := by omega
    exact_mod_cast hnat'
  have hch_ge : ((2 : ℝ) ^ (j - 2)) ^ s ≤ ((z + s).choose s : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hratio s).trans (choose_ge_div_pow z s hs1)
  have hlog_ch_ge : (1 / 2 : ℝ) * (j : ℝ) * (S : ℝ) ≤ Real.log ((z + s).choose s : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hch_ge
    rw [Real.log_pow, Real.log_pow] at h1
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hj_sub : ((j - 2 : ℕ) : ℝ) = (j : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hj_sub] at h1
    have hS_le : (S : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsS
    have hj_ge : (12 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hlin : (1 / 2 : ℝ) * (j : ℝ) ≤ ((j : ℝ) - 2) * Real.log 2 := by nlinarith
    calc (1 / 2 : ℝ) * (j : ℝ) * (S : ℝ)
        ≤ (((j : ℝ) - 2) * Real.log 2) * (S : ℝ) := mul_le_mul_of_nonneg_right hlin (by positivity)
      _ ≤ (((j : ℝ) - 2) * Real.log 2) * (s : ℝ) :=
          mul_le_mul_of_nonneg_left hS_le (by nlinarith)
      _ = (s : ℝ) * (((j : ℝ) - 2) * Real.log 2) := by ring
      _ ≤ Real.log ((z + s).choose s : ℝ) := h1
  -- Upper bound log (choose (z+s) s) by sum over prime factors
  set c := (z + s).choose s
  have hc_pos : 0 < c := Nat.choose_pos (by omega)
  have hfac_prod : c = ∏ p ∈ c.primeFactors, p ^ padicValNat p c := by
    have h := Nat.prod_factorization_pow_eq_self hc_pos.ne'
    rw [Finsupp.prod] at h
    conv_lhs => rw [← h]
    rw [Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_def c (Nat.prime_of_mem_primeFactors hp)]
  have hlog_ch_le : Real.log (c : ℝ) ≤ (c.primeFactors.card : ℝ) * Real.log (n : ℝ) := by
    have hprod_le : c ≤ n ^ c.primeFactors.card := by
      conv_lhs => rw [hfac_prod]
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod'
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact (prime_pow_padicValNat_choose_le hpp (by omega) (by omega)).trans hzs
    have h1 := Real.log_le_log (by exact_mod_cast hc_pos) (by exact_mod_cast hprod_le : (c : ℝ) ≤ (n : ℝ) ^ c.primeFactors.card)
    rwa [Real.log_pow] at h1
  -- Split c.primeFactors into <= M and > M
  have hcard_split : c.primeFactors.card ≤ Nat.primeCounting M +
      ((Finset.Ioc M n).filter (fun p => p.Prime ∧ p ∣ c)).card := by
    have hsub : c.primeFactors ⊆
        ((Finset.range (M + 1)).filter Nat.Prime) ∪
        ((Finset.Ioc M n).filter (fun p => p.Prime ∧ p ∣ c)) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ c := Nat.dvd_of_mem_primeFactors hp
      have hpn : p ≤ n := by
        have hdvd_fac : p ∣ (z + s).factorial := by
          have h := Nat.choose_mul_factorial_mul_factorial (show s ≤ z + s by omega)
          exact hdvd.trans ⟨s.factorial * (z + s - s).factorial, by linarith⟩
        exact (hpp.dvd_factorial.mp hdvd_fac).trans hzs
      simp only [mem_union, mem_filter, mem_range, mem_Ioc]
      by_cases hle : p ≤ M
      · exact Or.inl ⟨by omega, hpp⟩
      · exact Or.inr ⟨⟨by omega, hpn⟩, hpp, hdvd⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rwa [← Nat.count_eq_card_filter_range, ← Nat.primeCounting', ← Nat.primeCounting] at hle
  have hpiM : (Nat.primeCounting M : ℝ) * Real.log (n : ℝ) ≤ (8 / 100 : ℝ) * (j : ℝ) * (S : ℝ) := by
    have h1 := hM₀ M hMM₀
    have h2 : (Nat.primeCounting M : ℝ) * Real.log (n : ℝ) ≤ 8 * (M : ℝ) := by
      calc (Nat.primeCounting M : ℝ) * Real.log (n : ℝ)
          ≤ (2 * (M : ℝ) / Real.log M) * Real.log n := mul_le_mul_of_nonneg_right h1 hlogn.le
        _ ≤ (2 * (M : ℝ) / Real.log M) * (4 * Real.log M) :=
            mul_le_mul_of_nonneg_left hlogM (by positivity)
        _ = 8 * (M : ℝ) := by field_simp [hlogM_pos.ne']; ring
    have hM_le : (M : ℝ) ≤ (j : ℝ) * (S : ℝ) / 100 := by
      rw [hM_eq]
      have hnat : (j * S / 100) * 100 ≤ j * S := Nat.div_mul_le_self (j * S) 100
      have hR : ((j * S / 100 : ℕ) : ℝ) * 100 ≤ (j : ℝ) * (S : ℝ) := by exact_mod_cast hnat
      linarith
    linarith
  have hcardR : (c.primeFactors.card : ℝ) ≤ (Nat.primeCounting M : ℝ) +
      (((Finset.Ioc M n).filter (fun p => p.Prime ∧ p ∣ c)).card : ℝ) := by exact_mod_cast hcard_split
  rw [div_le_iff₀ (by positivity)]
  have hmul : (1 / 2 : ℝ) * (j : ℝ) * (S : ℝ) ≤
      ((Nat.primeCounting M : ℝ) + (((Finset.Ioc M n).filter (fun p => p.Prime ∧ p ∣ c)).card : ℝ)) * Real.log (n : ℝ) :=
    hlog_ch_ge.trans (hlog_ch_le.trans (mul_le_mul_of_nonneg_right hcardR hlogn.le))
  nlinarith

private lemma card_mult_window_z (n B p : ℕ) (hp : 1 ≤ p) (hB : B ≤ n) :
    (((Finset.range (n + 1)).filter (fun z => ∃ a ∈ Finset.Icc 1 B, p ∣ z + a)).card : ℝ) ≤
      2 * (n : ℝ) * (B : ℝ) / (p : ℝ) := by
  set S := ((Finset.Icc 1 ((n + B) / p)) ×ˢ (Finset.Icc 1 B)).image (fun qa => qa.1 * p - qa.2)
  have hsub : (Finset.range (n + 1)).filter (fun z => ∃ a ∈ Finset.Icc 1 B, p ∣ z + a) ⊆ S := by
    intro z hz
    simp only [mem_filter, mem_range, mem_Icc] at hz
    rcases hz.2 with ⟨a, ⟨ha1, haB⟩, ⟨q, hq⟩⟩
    have hq1 : 1 ≤ q := by
      by_contra h0; have : q = 0 := by omega
      rw [this, mul_zero] at hq; omega
    have hqle : q ≤ (n + B) / p := by
      rw [Nat.le_div_iff_mul_le hp]
      have : z + a ≤ n + B := by omega
      linarith
    simp only [S, mem_image, mem_product, mem_Icc]
    refine ⟨(q, a), ⟨⟨hq1, hqle⟩, ⟨ha1, haB⟩⟩, ?_⟩
    dsimp only
    have : q * p = z + a := by linarith
    omega
  have hcard : ((Finset.range (n + 1)).filter (fun z => ∃ a ∈ Finset.Icc 1 B, p ∣ z + a)).card ≤
      ((n + B) / p) * B := by
    calc _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ ((Finset.Icc 1 ((n + B) / p)) ×ˢ (Finset.Icc 1 B)).card := Finset.card_image_le
      _ = ((n + B) / p) * B := by simp
  have hdiv : (((n + B) / p : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hp : (0 : ℝ) < p)]
    have h1 : ((n + B) / p) * p ≤ n + B := Nat.div_mul_le_self (n + B) p
    have h2 : ((n + B) / p) * p ≤ 2 * n := by omega
    exact_mod_cast h2
  calc (((Finset.range (n + 1)).filter _).card : ℝ)
      ≤ (((n + B) / p : ℕ) : ℝ) * (B : ℝ) := by exact_mod_cast hcard
    _ ≤ (2 * (n : ℝ) / (p : ℝ)) * (B : ℝ) := mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = 2 * (n : ℝ) * (B : ℝ) / (p : ℝ) := by ring

private lemma card_mult_window_y (n B p : ℕ) (hp : 1 ≤ p) :
    (((Finset.range (n + 1)).filter (fun y => ∃ b ∈ Finset.range B, b < y ∧ p ∣ y - b)).card : ℝ) ≤
      (n : ℝ) * (B : ℝ) / (p : ℝ) := by
  set S := ((Finset.Icc 1 (n / p)) ×ˢ (Finset.range B)).image (fun qb => qb.1 * p + qb.2)
  have hsub : (Finset.range (n + 1)).filter (fun y => ∃ b ∈ Finset.range B, b < y ∧ p ∣ y - b) ⊆ S := by
    intro y hy
    simp only [mem_filter, mem_range] at hy
    rcases hy.2 with ⟨b, hbB, hby, ⟨q, hq⟩⟩
    have hq1 : 1 ≤ q := by
      by_contra h0; have : q = 0 := by omega
      rw [this, mul_zero] at hq; omega
    have hqle : q ≤ n / p := by
      rw [Nat.le_div_iff_mul_le hp]
      have : y - b ≤ n := by omega
      linarith
    simp only [S, mem_image, mem_product, mem_Icc, mem_range]
    refine ⟨(q, b), ⟨⟨hq1, hqle⟩, hbB⟩, ?_⟩
    dsimp only
    have : q * p = y - b := by linarith
    omega
  have hcard : ((Finset.range (n + 1)).filter (fun y => ∃ b ∈ Finset.range B, b < y ∧ p ∣ y - b)).card ≤
      (n / p) * B := by
    calc _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ ((Finset.Icc 1 (n / p)) ×ˢ (Finset.range B)).card := Finset.card_image_le
      _ = (n / p) * B := by simp
  have hdiv : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hp : (0 : ℝ) < p)]
    exact_mod_cast Nat.div_mul_le_self n p
  calc (((Finset.range (n + 1)).filter _).card : ℝ)
      ≤ ((n / p : ℕ) : ℝ) * (B : ℝ) := by exact_mod_cast hcard
    _ ≤ ((n : ℝ) / (p : ℝ)) * (B : ℝ) := mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = (n : ℝ) * (B : ℝ) / (p : ℝ) := by ring

private lemma sum_inv_sq_tail (J N : ℕ) (hJ : 2 ≤ J) :
    ∑ j ∈ Finset.Icc J N, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 / ((J - 1 : ℕ) : ℝ) := by
  have hterm : ∀ j ∈ Finset.Icc J N,
      (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) := by
    intro j hj
    simp only [mem_Icc] at hj
    have hj1 : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
    have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hsub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [div_sub_div _ _ hj1.ne' hj0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    rw [hsub]; nlinarith
  calc ∑ j ∈ Finset.Icc J N, (1 : ℝ) / ((j : ℝ) ^ 2)
      ≤ ∑ j ∈ Finset.Icc J N, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) := Finset.sum_le_sum hterm
    _ ≤ 1 / ((J - 1 : ℕ) : ℝ) := by
        by_cases hJN : J ≤ N
        · have htel : ∀ k : ℕ,
              ∑ j ∈ Finset.Icc J (J + k), (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) =
                1 / ((J - 1 : ℕ) : ℝ) - 1 / ((J + k : ℕ) : ℝ) := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              rw [show J + (k + 1) = (J + k) + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih]
              simp only [Nat.add_sub_cancel]
              ring
          have h := htel (N - J)
          rw [Nat.add_sub_cancel' hJN] at h
          rw [h]
          have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          linarith
        · have hempty : Finset.Icc J N = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hempty, Finset.sum_empty]
          positivity

private lemma medShell_card_le {M₀ n D K J j : ℕ}
    (hM₀16 : 16 ≤ M₀)
    (hM₀ : ∀ m : ℕ, M₀ ≤ m → (Nat.primeCounting m : ℝ) ≤ 2 * (m : ℝ) / Real.log m)
    (hJ12 : 12 ≤ J) (hjJ : J ≤ j)
    (hn_ge_1e6 : 1000000 ≤ n) (hn_ge_M0 : M₀ ^ 4 ≤ n)
    (hnfrac : 100 * (n : ℝ) ^ (1 / 4 : ℝ) + 400 ≤ (n : ℝ) ^ (1 / 3 : ℝ))
    (h800 : (800 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ)) :
    ((medShell n D K (Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ))) j).card : ℝ) ≤
      345600 * ((K + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) / ((j : ℝ) ^ 2) := by
  classical
  set H := Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hH_gt : (n : ℝ) ^ (1 / 3 : ℝ) - 1 < (H : ℝ) := Nat.sub_one_lt_floor _
  by_cases hempty : (medShell n D K H j).Nonempty
  · rcases hempty with ⟨p₀, hp₀⟩
    rcases (mem_medShell.mp hp₀).2.2 with ⟨r₀, s₀, _, _, hs₀H, h2js₀, h2j1s₀, _, _⟩
    set S := n / 2 ^ (j + 1)
    have hS_lt_s₀ : S < s₀ := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by linarith only [h2j1s₀])
    have hS_ge_half : H / 2 ≤ S := by
      have h2 : s₀ ≤ 2 * S + 1 := by
        have h3 : n < (S + 1) * 2 ^ (j + 1) := lt_div_succ_mul n (2 ^ (j + 1)) (by positivity)
        rw [pow_succ] at h3
        nlinarith only [h2js₀, h3]
      omega
    have hH_big : 799 ≤ H := by
      have : (799 : ℝ) < (H : ℝ) := by linarith only [hH_gt, h800]
      exact_mod_cast this.le
    have hS_big : 399 ≤ S := by omega
    have hS_real : (n : ℝ) ^ (1 / 3 : ℝ) / 3 ≤ (S : ℝ) := by
      have h1 : ((H / 2 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_ge_half
      have h2 : (H : ℝ) - 1 ≤ 2 * ((H / 2 : ℕ) : ℝ) := by
        have : H - 1 ≤ 2 * (H / 2) := by omega
        have hsub : ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [← hsub]; exact_mod_cast this
      linarith only [h1, h2, hH_gt, h800]
    set M := j * S / 100
    have hj12 : 12 ≤ j := le_trans hJ12 hjJ
    have hM_ge_pow : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (M : ℝ) := by
      have hjS : 12 * ((n : ℝ) ^ (1 / 3 : ℝ) / 3) ≤ (j : ℝ) * (S : ℝ) :=
        mul_le_mul (by exact_mod_cast hj12) hS_real (by positivity) (by positivity)
      have hdiv : (j : ℝ) * (S : ℝ) / 100 - 1 ≤ (M : ℝ) := by
        have h1 : j * S < (M + 1) * 100 := lt_div_succ_mul (j * S) 100 (by norm_num)
        have h2 : (j : ℝ) * (S : ℝ) ≤ ((M : ℝ) + 1) * 100 := by exact_mod_cast h1.le
        linarith only [h2]
      linarith only [hjS, hdiv, hnfrac]
    have hM_ge_M0 : M₀ ≤ M := by
      have h1 : (M₀ : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        have hpow : ((M₀ : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn_ge_M0) (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
        simpa using hpow
      exact_mod_cast h1.trans hM_ge_pow
    have hM2 : 2 ≤ M := le_trans (by omega : 2 ≤ M₀) hM_ge_M0
    have hM_ge_half : (j : ℝ) * (S : ℝ) / 200 ≤ (M : ℝ) := by
      have h1 : j * S < (M + 1) * 100 := lt_div_succ_mul (j * S) 100 (by norm_num)
      have h2 : 200 ≤ j * S := by nlinarith only [hj12, hS_big]
      have h3 : (j : ℝ) * (S : ℝ) ≤ ((M : ℝ) + 1) * 100 := by exact_mod_cast h1.le
      have h4 : (200 : ℝ) ≤ (j : ℝ) * (S : ℝ) := by exact_mod_cast h2
      linarith only [h3, h4]
    have hlogM : Real.log (n : ℝ) ≤ 4 * Real.log (M : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hM_ge_pow
      rw [Real.log_rpow hn_pos] at h1
      linarith only [h1]
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hlogM, hlogn_pos]
    let Primes := (Finset.Ioc M n).filter Nat.Prime
    let goodZ : ℕ → Finset ℕ := fun p =>
      (Finset.range (n + 1)).filter (fun z => ∃ a ∈ Finset.Icc 1 (3 * S), p ∣ z + a)
    let goodY : ℕ → Finset ℕ := fun p =>
      (Finset.range (n + 1)).filter (fun y => ∃ b ∈ Finset.range (3 * (K + 1) * S), b < y ∧ p ∣ y - b)
    let Inc := ((medShell n D K H j) ×ˢ Primes).filter (fun qp =>
      (n - qp.1.1 - qp.1.2) ∈ goodZ qp.2 ∧ qp.1.2 ∈ goodY qp.2)
    have hInc_low : ((medShell n D K H j).card : ℝ) * (((j : ℝ) * (S : ℝ)) / (3 * Real.log (n : ℝ))) ≤ (Inc.card : ℝ) := by
      have hcard_eq : Inc.card = ∑ q ∈ medShell n D K H j, (Primes.filter (fun p =>
          (n - q.1 - q.2) ∈ goodZ p ∧ q.2 ∈ goodY p)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun q _ => ?_
        conv_rhs => rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hcard_eq, Nat.cast_sum]
      calc ((medShell n D K H j).card : ℝ) * (((j : ℝ) * (S : ℝ)) / (3 * Real.log (n : ℝ)))
          = ∑ _ ∈ medShell n D K H j, (((j : ℝ) * (S : ℝ)) / (3 * Real.log (n : ℝ))) := by simp [nsmul_eq_mul]
        _ ≤ ∑ q ∈ medShell n D K H j, ((Primes.filter (fun p => (n - q.1 - q.2) ∈ goodZ p ∧ q.2 ∈ goodY p)).card : ℝ) := by
            apply Finset.sum_le_sum
            intro ⟨x, y⟩ hq
            have hq_full := mem_medShell.mp hq
            have hq_disc := mem_sortedTriples.mp (mem_discardedTriples.mp hq_full.1).1
            rcases hq_full.2.2 with ⟨r, s, hr1, hrK, hsH, h2js, h2j1s, h2rs, hprod⟩
            set z := n - x - y
            have hs_ge_S : S ≤ s := by
              have := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by linarith only [h2j1s] : n < s * 2 ^ (j + 1))
              omega
            have hs_le_3S : s ≤ 3 * S := by
              have h1 : n < (S + 1) * 2 ^ (j + 1) := lt_div_succ_mul n (2 ^ (j + 1)) (by positivity)
              rw [pow_succ] at h1
              have h2 : s ≤ 2 * S + 1 := by nlinarith only [h2js, h1]
              omega
            have hchoose_lb := many_large_primes_dvd_choose (z := z) hM₀ hj12 (by omega) hs_ge_S h2js
              (by omega) (by omega) rfl hM_ge_M0 hlogM (by omega)
            refine hchoose_lb.trans ?_
            exact_mod_cast Finset.card_le_card (fun p hp => by
              simp only [mem_filter, mem_Ioc] at hp
              simp only [Primes, mem_filter, mem_Ioc, goodZ, goodY, mem_range]
              have hdvd_prod : p ∣ ∏ l ∈ Finset.Icc 1 s, (z + l) := by
                have hch_eq : (z + s).choose s * s.factorial = ∏ l ∈ Finset.Icc 1 s, (z + l) := by
                  have h1 := Nat.choose_mul_factorial_mul_factorial (show s ≤ z + s by omega)
                  have h2 := prod_Icc_eq_factorial_div z s
                  rw [show z + s - s = z by omega] at h1
                  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos z)
                  linarith only [h1, h2]
                exact hp.2.2.trans ⟨s.factorial, hch_eq.symm⟩
              refine ⟨⟨hp.1, hp.2.1⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
              · obtain ⟨a, ha, hpa⟩ := (hp.2.1.prime.dvd_finsetProd_iff _).mp hdvd_prod
                simp only [mem_Icc] at ha
                exact ⟨a, by simp only [mem_Icc]; omega, hpa⟩
              · have hdvd_y : p ∣ ∏ l ∈ Finset.range (r + s), (y - l) :=
                  hprod ▸ dvd_mul_of_dvd_right hdvd_prod _
                obtain ⟨b, hb, hpb⟩ := (hp.2.1.prime.dvd_finsetProd_iff _).mp hdvd_y
                simp only [mem_range] at hb
                have hrs_le : r + s ≤ 3 * (K + 1) * S := by nlinarith only [hrK, hs_le_3S]
                exact ⟨b, by omega, by omega, hpb⟩)
    have hInc_hi : (Inc.card : ℝ) ≤
        115200 * ((K + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) * (S : ℝ) / ((j : ℝ) * Real.log (n : ℝ)) := by
      have hcard_swap : Inc.card = ∑ p ∈ Primes,
          ((medShell n D K H j).filter (fun q => (n - q.1 - q.2) ∈ goodZ p ∧ q.2 ∈ goodY p)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hcard_swap, Nat.cast_sum]
      have hper_p : ∀ p ∈ Primes,
          (((medShell n D K H j).filter (fun q => (n - q.1 - q.2) ∈ goodZ p ∧ q.2 ∈ goodY p)).card : ℝ) ≤
            18 * ((K + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) * ((S : ℝ) ^ 2) / ((p : ℝ) ^ 2) := by
        intro p hp
        simp only [Primes, mem_filter, mem_Ioc] at hp
        have hpinj : ((medShell n D K H j).filter (fun q => (n - q.1 - q.2) ∈ goodZ p ∧ q.2 ∈ goodY p)).card ≤
            ((goodZ p) ×ˢ (goodY p)).card := by
          apply Finset.card_le_card_of_injOn (fun q => (n - q.1 - q.2, q.2))
          · intro q hq
            simp only [Finset.mem_coe, mem_filter, mem_product] at hq ⊢
            exact hq.2
          · intro q₁ hq₁ q₂ hq₂ heq
            simp only [Finset.mem_coe] at hq₁ hq₂
            have hs1 := mem_sortedTriples.mp (mem_discardedTriples.mp (mem_medShell.mp (mem_filter.mp hq₁).1).1).1
            have hs2 := mem_sortedTriples.mp (mem_discardedTriples.mp (mem_medShell.mp (mem_filter.mp hq₂).1).1).1
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext (by omega) heq.2
        have h3S_le_n : 3 * S ≤ n := by
          have h2pow : 2 ^ 13 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h1 : S * 2 ^ (j + 1) ≤ n := Nat.div_mul_le_self n (2 ^ (j + 1))
          have h2 : 2 ^ 13 = 8192 := by norm_num
          nlinarith only [h2pow, h1, h2]
        have hZ_bd := card_mult_window_z n (3 * S) p hp.2.pos h3S_le_n
        have hY_bd := card_mult_window_y n (3 * (K + 1) * S) p hp.2.pos
        calc (((medShell n D K H j).filter _).card : ℝ)
            ≤ (((goodZ p) ×ˢ (goodY p)).card : ℝ) := by exact_mod_cast hpinj
          _ = ((goodZ p).card : ℝ) * ((goodY p).card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
          _ ≤ (2 * (n : ℝ) * ((3 * S : ℕ) : ℝ) / (p : ℝ)) * ((n : ℝ) * ((3 * (K + 1) * S : ℕ) : ℝ) / (p : ℝ)) :=
              mul_le_mul hZ_bd hY_bd (by positivity) (by positivity)
          _ = 18 * ((K + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) * ((S : ℝ) ^ 2) / ((p : ℝ) ^ 2) := by
              push_cast; ring
      have htail := sum_inv_prime_sq_tail hM₀ hM_ge_M0 hM2 (n := n)
      have htail2 : 8 / ((M : ℝ) * Real.log M) ≤ 6400 / ((j : ℝ) * (S : ℝ) * Real.log n) := by
        have hden_le : (j : ℝ) * (S : ℝ) * Real.log n / 800 ≤ (M : ℝ) * Real.log M := by
          have h1 : ((j : ℝ) * (S : ℝ) / 200) * (Real.log n / 4) ≤ (M : ℝ) * Real.log M :=
            mul_le_mul hM_ge_half (by linarith only [hlogM]) (by positivity) (by positivity)
          linarith only [h1]
        have hpos1 : (0 : ℝ) < (j : ℝ) * (S : ℝ) * Real.log n / 800 := by positivity
        calc 8 / ((M : ℝ) * Real.log M)
            ≤ 8 / ((j : ℝ) * (S : ℝ) * Real.log n / 800) := div_le_div_of_nonneg_left (by norm_num) hpos1 hden_le
          _ = 6400 / ((j : ℝ) * (S : ℝ) * Real.log n) := by ring
      calc ∑ p ∈ Primes, (((medShell n D K H j).filter _).card : ℝ)
          ≤ ∑ p ∈ Primes, (18 * ((K + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) * ((S : ℝ) ^ 2) / ((p : ℝ) ^ 2)) :=
            Finset.sum_le_sum hper_p
        _ = (18 * ((K + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) * ((S : ℝ) ^ 2)) *
              ∑ p ∈ Primes, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ (18 * ((K + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) * ((S : ℝ) ^ 2)) *
              (6400 / ((j : ℝ) * (S : ℝ) * Real.log n)) :=
            mul_le_mul_of_nonneg_left (htail.trans htail2) (by positivity)
        _ = 115200 * ((K + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) * (S : ℝ) / ((j : ℝ) * Real.log (n : ℝ)) := by
            have hS0 : (S : ℝ) ≠ 0 := by positivity
            field_simp [hS0, (by positivity : (j : ℝ) ≠ 0), hlogn_pos.ne']
            ring
    have hcomb := hInc_low.trans hInc_hi
    have hfac_pos : (0 : ℝ) < ((j : ℝ) * (S : ℝ)) / (3 * Real.log (n : ℝ)) := by positivity
    rw [← mul_le_mul_iff_left₀ hfac_pos]
    calc ((medShell n D K H j).card : ℝ) * (((j : ℝ) * (S : ℝ)) / (3 * Real.log (n : ℝ)))
        ≤ 115200 * ((K + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) * (S : ℝ) / ((j : ℝ) * Real.log (n : ℝ)) := hcomb
      _ = (345600 * ((K + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) / ((j : ℝ) ^ 2)) *
            (((j : ℝ) * (S : ℝ)) / (3 * Real.log (n : ℝ))) := by
          field_simp [(by positivity : (j : ℝ) ≠ 0), (by positivity : (S : ℝ) ≠ 0), hlogn_pos.ne']
          ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma main_from_pnt
    (hpnt : ∀ η : ℝ, 0 < η → ∀ᶠ z : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℝ) ≤ (1 + η) * z) :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => ((n : ℝ) ^ 2 + 6 * (n : ℝ) - 12) / 12) := by
  -- Prove (discardedTriples n).card / n^2 -> 0
  have hdisc : Tendsto (fun n : ℕ => ((discardedTriples n).card : ℝ) / ((n : ℝ) ^ 2)) atTop (𝓝 0) := by
    classical
    obtain ⟨M₀, hM₀16, hM₀⟩ := eventually_primeCounting_le_two
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨D, hD4, hDe⟩ : ∃ D : ℕ, 4 ≤ D ∧ 2 / (D : ℝ) < ε / 3 := by
      set D' := max 4 (Nat.ceil (6 / ε) + 1)
      refine ⟨D', le_max_left _ _, ?_⟩
      have h1 : 6 / ε < (D' : ℝ) := by
        have h2 : 6 / ε ≤ (Nat.ceil (6 / ε) : ℝ) := Nat.le_ceil _
        have h3 : ((Nat.ceil (6 / ε) + 1 : ℕ) : ℝ) ≤ (D' : ℝ) := by
          exact_mod_cast le_max_right 4 (Nat.ceil (6 / ε) + 1)
        push_cast at h3; linarith
      have hD'pos : (0 : ℝ) < (D' : ℝ) := by exact_mod_cast (by omega : 0 < D')
      rw [div_lt_iff₀ hD'pos]
      have h4 := (div_lt_iff₀ hε).mp h1
      linarith
    set K := 16 * D ^ 2 + 1
    obtain ⟨J, hJ12, hJe⟩ : ∃ J : ℕ, 12 ≤ J ∧
        (345600 * ((K + 1 : ℕ) : ℝ)) / ((J - 1 : ℕ) : ℝ) < ε / 3 := by
      set C : ℝ := 345600 * ((K + 1 : ℕ) : ℝ)
      refine ⟨max 12 (Nat.ceil (3 * C / ε) + 2), le_max_left _ _, ?_⟩
      set J' := max 12 (Nat.ceil (3 * C / ε) + 2)
      have h1 : 3 * C / ε < ((J' - 1 : ℕ) : ℝ) := by
        have h2 : 3 * C / ε ≤ (Nat.ceil (3 * C / ε) : ℝ) := Nat.le_ceil _
        have h3 : Nat.ceil (3 * C / ε) + 1 ≤ J' - 1 := by omega
        have h4 : ((Nat.ceil (3 * C / ε) + 1 : ℕ) : ℝ) ≤ ((J' - 1 : ℕ) : ℝ) := by exact_mod_cast h3
        push_cast at h4; linarith
      rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < J' - 1) : (0 : ℝ) < ((J' - 1 : ℕ) : ℝ))]
      have h5 := (div_lt_iff₀ hε).mp h1
      linarith
    have hpntJ := hpnt ((1 : ℝ) / (2 : ℝ) ^ J) (by positivity)
    rw [Filter.eventually_atTop] at hpntJ
    rcases hpntJ with ⟨Z₀, hZ₀⟩
    -- Choose N₀ large enough for all asymptotic inequalities
    have hlog_pow : Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / 4 : ℝ)) / ((n : ℝ) ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 12 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Function.comp_apply, ← Real.rpow_sub hn0]
      norm_num
    have hsmall_tend : Tendsto (fun n : ℕ =>
        (((n + 1 : ℕ) : ℝ) * (((n / D + 1 : ℕ) : ℝ)) +
         ((n + 1 : ℕ) : ℝ) * (K : ℝ) * ((Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ^ 2)) / ((n : ℝ) ^ 2))
        atTop (𝓝 (1 / (D : ℝ))) := by
      have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hcube : Tendsto (fun n : ℕ => ((n : ℝ) ^ (2 / 3 : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by norm_num)
        refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        rw [Function.comp_apply, show (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ ((2 / 3 : ℝ) - 1) by norm_num,
          Real.rpow_sub hn0, Real.rpow_one]
      have hlim : Tendsto (fun n : ℕ =>
          (1 / (D : ℝ)) + (2 + 1 / (D : ℝ)) * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ ^ 2 +
            (2 * (K : ℝ)) * (((n : ℝ) ^ (2 / 3 : ℝ)) / (n : ℝ))) atTop (𝓝 (1 / (D : ℝ))) := by
        have h := (((tendsto_const_nhds (x := (1 / (D : ℝ)))).add
          ((tendsto_const_nhds (x := (2 + 1 / (D : ℝ)))).mul hinv)).add (hinv.pow 2)).add
          ((tendsto_const_nhds (x := (2 * (K : ℝ)))).mul hcube)
        simpa using h
      -- Actually we only need eventually < 2 / D!
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (1 / (D : ℝ)))
        (h := fun n : ℕ => (1 / (D : ℝ)) + (2 + 1 / (D : ℝ)) * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ ^ 2 +
            (2 * (K : ℝ)) * (((n : ℝ) ^ (2 / 3 : ℝ)) / (n : ℝ)))
        tendsto_const_nhds hlim
        (by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
          have hq : (n : ℝ) / (D : ℝ) ≤ ((n / D + 1 : ℕ) : ℝ) := by
            rw [div_le_iff₀ hD0]
            have h1 : n < (n / D + 1) * D := by
              have hm := Nat.div_add_mod n D
              have hr := Nat.mod_lt n (by omega : 0 < D)
              nlinarith
            have h2 : (n : ℝ) ≤ ((n / D + 1 : ℕ) : ℝ) * (D : ℝ) := by exact_mod_cast h1.le
            exact h2
          rw [div_le_div_iff₀ hD0 (sq_pos_of_pos hn0)]
          have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (K : ℝ) * ((Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ^ 2) := by positivity
          have hn1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
          have hmul : (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * ((n / D + 1 : ℕ) : ℝ) * (D : ℝ) := by
            calc (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) := sq (n : ℝ)
              _ ≤ ((n + 1 : ℕ) : ℝ) * (((n / D + 1 : ℕ) : ℝ) * (D : ℝ)) :=
                  mul_le_mul hn1 ((div_le_iff₀ hD0).mp hq) hn0.le (by positivity)
              _ = _ := by ring
          nlinarith)
        (by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
          have hq : ((n / D : ℕ) : ℝ) ≤ (n : ℝ) / (D : ℝ) := by
            rw [le_div_iff₀ hD0]; exact_mod_cast Nat.div_mul_le_self n D
          have hfl : (Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
            have h1 : (Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
              Nat.floor_le (by positivity)
            calc _ ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
              _ = (n : ℝ) ^ (2 / 3 : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
          have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
          rw [div_le_iff₀ (sq_pos_of_pos hn0)]
          have hA : ((n + 1 : ℕ) : ℝ) * ((n / D + 1 : ℕ) : ℝ) ≤
              ((n : ℝ) + 1) * ((n : ℝ) / (D : ℝ) + 1) := by
            push_cast; gcongr
          have hB : ((n + 1 : ℕ) : ℝ) * (K : ℝ) * ((Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ^ 2) ≤
              (2 * (n : ℝ)) * (K : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ)) := by
            gcongr
          have halg : ((n : ℝ) + 1) * ((n : ℝ) / (D : ℝ) + 1) +
              (2 * (n : ℝ)) * (K : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ)) ≤
              (1 / (D : ℝ) + (2 + 1 / (D : ℝ)) * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ ^ 2 +
                2 * (K : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ))) * (n : ℝ) ^ 2 := by
            field_simp [hn0.ne', hD0.ne']
            nlinarith [sq_nonneg (n : ℝ)]
          linarith)
    have hsmall_ev : ∀ᶠ n : ℕ in atTop,
        (((n + 1 : ℕ) : ℝ) * (((n / D + 1 : ℕ) : ℝ)) +
         ((n + 1 : ℕ) : ℝ) * (K : ℝ) * ((Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ^ 2)) / ((n : ℝ) ^ 2) < 2 / (D : ℝ) :=
      hsmall_tend.eventually (gt_mem_nhds (by
        have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
        exact div_lt_div_of_pos_right (by norm_num) hD0))
    have hbig_n : ∀ᶠ n : ℕ in atTop,
        (max (3 * Z₀) (max 1000000 (M₀ ^ 4)) ≤ n) ∧
        (100 * (n : ℝ) ^ (1 / 4 : ℝ) + 400 ≤ (n : ℝ) ^ (1 / 3 : ℝ)) ∧
        ((800 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ)) := by
      have h1 : ∀ᶠ n : ℕ in atTop, ((n : ℝ) ^ (1 / 4 : ℝ)) / ((n : ℝ) ^ (1 / 3 : ℝ)) < 1 / 200 :=
        hlog_pow.eventually (gt_mem_nhds (by norm_num))
      have h2 : ∀ᶠ n : ℕ in atTop, (800 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
        have ht : Tendsto (fun x : ℝ => x ^ (1 / 3 : ℝ)) atTop atTop :=
          tendsto_rpow_atTop (by norm_num)
        exact (ht.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (800 : ℝ))
      filter_upwards [eventually_ge_atTop (max (3 * Z₀) (max 1000000 (M₀ ^ 4))), h1, h2] with n hn h1n h2n
      refine ⟨hn, ?_, h2n⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := by linarith
      have hmul := (div_lt_iff₀ hn_pos).mp h1n
      linarith
    filter_upwards [hsmall_ev, hbig_n] with n hsm ⟨hnbig, hnfrac, h800⟩
    have hn_ge_1e6 : 1000000 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnbig)
    have hn_ge_Z : 3 * Z₀ ≤ n := le_trans (le_max_left _ _) hnbig
    have hn_ge_M0 : M₀ ^ 4 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnbig)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    set H := Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ))
    let Band := (discardedTriples n).filter (fun p => D * (p.2 - p.1) < n)
    let SmallS := (discardedTriples n).filter (fun p =>
      n ≤ D * (p.2 - p.1) ∧
      ∃ r s : ℕ, 1 ≤ r ∧ r ≤ K * H ∧ 1 ≤ s ∧ s ≤ H ∧
        r + s ≤ n - (n - p.1 - p.2) - p.1 ∧
        (∏ i ∈ Finset.Icc 1 r, (p.1 + i)) * (∏ j ∈ Finset.Icc 1 s, ((n - p.1 - p.2) + j)) =
          ∏ l ∈ Finset.range (r + s), (n - (n - p.1 - p.2) - p.1 - l))
    let MedShell : ℕ → Finset (ℕ × ℕ) := fun j => medShell n D K H j
    have hcover : discardedTriples n ⊆
        Band ∪ SmallS ∪ (Finset.Icc J (Nat.log 2 n)).biUnion MedShell := by
      intro ⟨x, y⟩ hp
      simp only [mem_union, mem_biUnion, mem_Icc]
      by_cases hband : D * (y - x) < n
      · exact Or.inl (Or.inl (mem_filter.mpr ⟨hp, hband⟩))
      · push Not at hband
        obtain ⟨r, s, hr1, hs1, h2rs, hxy, hyz, hsum, hprod, hnoprime⟩ := discarded_has_collision hp
        have hrK : r ≤ K * s := collision_r_le_K_mul_s hD4 hr1 hs1 h2rs hxy hyz hsum hband hprod
        by_cases hsH : s ≤ H
        · refine Or.inl (Or.inr (mem_filter.mpr ⟨hp, hband, r, s, hr1,
            hrK.trans (Nat.mul_le_mul_left K hsH), hs1, hsH, by omega, ?_⟩))
          have hyeq : n - (n - x - y) - x = y := by omega
          simpa [hyeq] using hprod
        · push Not at hsH
          -- Show 2^J * s <= n using hpntJ
          have h2Js : 2 ^ J * s ≤ n := by
            by_contra hbig
            push Not at hbig
            set z := n - x - y
            have hz_ge : Z₀ ≤ z := by omega
            obtain ⟨p, hpp, hzp, hp_le⟩ := hZ₀ z hz_ge
            have hpzs : p ≤ z + s := by
              have hz_le_n : (z : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : z ≤ n)
              have hs_gt : (n : ℝ) / (2 : ℝ) ^ J < (s : ℝ) := by
                rw [div_lt_iff₀ (by positivity)]
                have : (n : ℝ) < ((2 ^ J * s : ℕ) : ℝ) := by exact_mod_cast hbig
                simpa [mul_comm] using this
              have hp_le' : (p : ℝ) ≤ (z : ℝ) + (z : ℝ) / (2 : ℝ) ^ J := by
                have : (1 + (1 : ℝ) / (2 : ℝ) ^ J) * (z : ℝ) = (z : ℝ) + (z : ℝ) / (2 : ℝ) ^ J := by ring
                linarith
              have hlt : (p : ℝ) < ((z + s : ℕ) : ℝ) := by
                push_cast
                have : (z : ℝ) / (2 : ℝ) ^ J ≤ (n : ℝ) / (2 : ℝ) ^ J :=
                  div_le_div_of_nonneg_right hz_le_n (by positivity)
                linarith
              exact_mod_cast hlt.le
            exact hnoprime p hpp hzp hpzs
          set j := Nat.log 2 (n / s)
          have hns_pos : 1 ≤ n / s := Nat.div_pos (by omega) (by omega)
          have hj1 : 2 ^ j * s ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp (Nat.pow_log_le_self 2 (by omega))
          have hj2 : n < 2 ^ (j + 1) * s := by
            have hlt : n / s < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) (n / s)
            have h1 : n < (n / s + 1) * s := lt_div_succ_mul n s (by omega)
            have h2 : (n / s + 1) * s ≤ 2 ^ (j + 1) * s := Nat.mul_le_mul_right s (by omega)
            linarith only [h1, h2]
          have hjJ : J ≤ j := by
            have h1 : 2 ^ J ≤ n / s := (Nat.le_div_iff_mul_le (by omega)).mpr h2Js
            have h2 := Nat.log_mono_right (b := 2) h1
            rwa [Nat.log_pow (by omega)] at h2
          have hj_hi : j ≤ Nat.log 2 n := Nat.log_mono_right (Nat.div_le_self n s)
          exact Or.inr ⟨j, ⟨hjJ, hj_hi⟩, mem_medShell.mpr ⟨hp, hband, r, s, hr1, hrK, hsH, hj1, hj2, h2rs, hprod⟩⟩
    -- Bound 1: Band.card
    have hBand_le : Band.card ≤ (n + 1) * (n / D + 1) := by
      set Box := (Finset.range (n + 1)) ×ˢ (Finset.range (n / D + 1))
      have hinj : Band.card ≤ (Box.image (fun xd => (xd.1, xd.1 + xd.2))).card := by
        apply Finset.card_le_card
        intro ⟨x, y⟩ hp
        have hp' := mem_filter.mp hp
        have hpS := mem_sortedTriples.mp (mem_discardedTriples.mp hp'.1).1
        have hband : D * (y - x) < n := hp'.2
        simp only [Box, mem_image, mem_product, mem_range]
        refine ⟨(x, y - x), ⟨by omega, ?_⟩, Prod.ext rfl (by omega)⟩
        have hlt : y - x < n / D + 1 := by
          have hm := Nat.div_add_mod n D
          have hr := Nat.mod_lt n (by omega : 0 < D)
          nlinarith
        exact hlt
      exact hinj.trans (Finset.card_image_le.trans (by simp [Box]))
    -- Bound 2: SmallS.card
    have hSmall_le : SmallS.card ≤ (n + 1) * (K * H) * H := by
      let f : ℕ × ℕ → (ℕ × ℕ × ℕ) := fun p =>
        if h : p ∈ SmallS then
          let hmem := (mem_filter.mp h).2.2
          (n - p.1 - p.2, Classical.choose hmem, Classical.choose (Classical.choose_spec hmem))
        else (0, 0, 0)
      have hmaps : ∀ p ∈ SmallS, f p ∈ (Finset.range (n + 1)) ×ˢ ((Finset.Icc 1 (K * H)) ×ˢ (Finset.Icc 1 H)) := by
        intro p hp
        simp only [f, dif_pos hp, mem_product, mem_range, mem_Icc]
        have hsp := Classical.choose_spec (Classical.choose_spec (mem_filter.mp hp).2.2)
        exact ⟨by omega, ⟨hsp.1, hsp.2.1⟩, ⟨hsp.2.2.1, hsp.2.2.2.1⟩⟩
      have hinj : Set.InjOn f (SmallS : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe] at hp₁ hp₂
        simp only [f, dif_pos hp₁, dif_pos hp₂, Prod.mk.injEq] at heq
        rcases heq with ⟨hz, hr_eq, hs_eq⟩
        set hmem1 := (mem_filter.mp hp₁).2.2
        set hmem2 := (mem_filter.mp hp₂).2.2
        set r₁ := Classical.choose hmem1
        set s₁ := Classical.choose (Classical.choose_spec hmem1)
        set r₂ := Classical.choose hmem2
        set s₂ := Classical.choose (Classical.choose_spec hmem2)
        have hsp1 := Classical.choose_spec (Classical.choose_spec hmem1)
        have hsp2 := Classical.choose_spec (Classical.choose_spec hmem2)
        have hr_eq' : r₁ = r₂ := hr_eq
        have hs_eq' : s₁ = s₂ := hs_eq
        have h2a : r₂ + s₂ ≤ n - (n - p₂.1 - p₂.2) - p₂.1 := hsp2.2.2.2.2.1
        have h2b : (∏ i ∈ Finset.Icc 1 r₂, (p₂.1 + i)) * (∏ j ∈ Finset.Icc 1 s₂, ((n - p₂.1 - p₂.2) + j)) =
            ∏ l ∈ Finset.range (r₂ + s₂), (n - (n - p₂.1 - p₂.2) - p₂.1 - l) := hsp2.2.2.2.2.2
        rw [← hz, ← hr_eq', ← hs_eq'] at h2a h2b
        have hx : p₁.1 = p₂.1 := collision_x_unique hsp1.1 hsp1.2.2.2.2.1 h2a
          hsp1.2.2.2.2.2 h2b
        have hsum1 := mem_sortedTriples.mp (mem_discardedTriples.mp (mem_filter.mp hp₁).1).1
        have hsum2 := mem_sortedTriples.mp (mem_discardedTriples.mp (mem_filter.mp hp₂).1).1
        exact Prod.ext hx (by omega)
      calc SmallS.card ≤ ((Finset.range (n + 1)) ×ˢ ((Finset.Icc 1 (K * H)) ×ˢ (Finset.Icc 1 H))).card :=
            Finset.card_le_card_of_injOn f hmaps hinj
        _ = (n + 1) * (K * H) * H := by simp [mul_assoc]
    -- Bound 3: MedShell j card for each j in Icc J (Nat.log 2 n)
    have hMed_le : ∀ j ∈ Finset.Icc J (Nat.log 2 n),
        ((MedShell j).card : ℝ) ≤ 345600 * ((K + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) / ((j : ℝ) ^ 2) := by
      intro j hj
      simp only [mem_Icc] at hj
      exact medShell_card_le hM₀16 hM₀ hJ12 hj.1 hn_ge_1e6 hn_ge_M0 hnfrac h800
    -- Combine all three bounds for discardedTriples n
    have hcard_total : ((discardedTriples n).card : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) * ((n / D + 1 : ℕ) : ℝ) +
        ((n + 1 : ℕ) : ℝ) * (K : ℝ) * ((H : ℝ) ^ 2) +
        (345600 * ((K + 1 : ℕ) : ℝ)) / ((J - 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) := by
      have hsub1 : (discardedTriples n).card ≤ Band.card + SmallS.card +
          ((Finset.Icc J (Nat.log 2 n)).biUnion MedShell).card := by
        calc (discardedTriples n).card
            ≤ (Band ∪ SmallS ∪ (Finset.Icc J (Nat.log 2 n)).biUnion MedShell).card := Finset.card_le_card hcover
          _ ≤ (Band ∪ SmallS).card + ((Finset.Icc J (Nat.log 2 n)).biUnion MedShell).card := Finset.card_union_le _ _
          _ ≤ Band.card + SmallS.card + ((Finset.Icc J (Nat.log 2 n)).biUnion MedShell).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
      have hbi : (((Finset.Icc J (Nat.log 2 n)).biUnion MedShell).card : ℝ) ≤
          (345600 * ((K + 1 : ℕ) : ℝ)) / ((J - 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) := by
        have h1 : (((Finset.Icc J (Nat.log 2 n)).biUnion MedShell).card : ℝ) ≤
            ∑ j ∈ Finset.Icc J (Nat.log 2 n), ((MedShell j).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        calc _ ≤ ∑ j ∈ Finset.Icc J (Nat.log 2 n), (345600 * ((K + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) / ((j : ℝ) ^ 2)) :=
              h1.trans (Finset.sum_le_sum hMed_le)
          _ = (345600 * ((K + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2)) *
                ∑ j ∈ Finset.Icc J (Nat.log 2 n), (1 : ℝ) / ((j : ℝ) ^ 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ (345600 * ((K + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2)) * (1 / ((J - 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_sq_tail J (Nat.log 2 n) (by omega)) (by positivity)
          _ = (345600 * ((K + 1 : ℕ) : ℝ)) / ((J - 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) := by ring
      have hB_R : (Band.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n / D + 1 : ℕ) : ℝ) := by exact_mod_cast hBand_le
      have hS_R : (SmallS.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (K : ℝ) * ((H : ℝ) ^ 2) := by
        have h1 : (SmallS.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((K * H : ℕ) : ℝ) * (H : ℝ) := by exact_mod_cast hSmall_le
        rw [Nat.cast_mul] at h1
        linarith
      have htotR : ((discardedTriples n).card : ℝ) ≤ (Band.card : ℝ) + (SmallS.card : ℝ) +
          (((Finset.Icc J (Nat.log 2 n)).biUnion MedShell).card : ℝ) := by exact_mod_cast hsub1
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hdiv_tot : ((discardedTriples n).card : ℝ) / ((n : ℝ) ^ 2) ≤
        (((n + 1 : ℕ) : ℝ) * ((n / D + 1 : ℕ) : ℝ) +
         ((n + 1 : ℕ) : ℝ) * (K : ℝ) * ((H : ℝ) ^ 2)) / ((n : ℝ) ^ 2) +
        (345600 * ((K + 1 : ℕ) : ℝ)) / ((J - 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
      calc ((discardedTriples n).card : ℝ)
          ≤ ((n + 1 : ℕ) : ℝ) * ((n / D + 1 : ℕ) : ℝ) +
            ((n + 1 : ℕ) : ℝ) * (K : ℝ) * ((H : ℝ) ^ 2) +
            (345600 * ((K + 1 : ℕ) : ℝ)) / ((J - 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2) := hcard_total
        _ = ((((n + 1 : ℕ) : ℝ) * ((n / D + 1 : ℕ) : ℝ) +
              ((n + 1 : ℕ) : ℝ) * (K : ℝ) * ((H : ℝ) ^ 2)) / ((n : ℝ) ^ 2) +
             (345600 * ((K + 1 : ℕ) : ℝ)) / ((J - 1 : ℕ) : ℝ)) * ((n : ℝ) ^ 2) := by
            field_simp [hn_pos.ne']
    linarith
  -- Squeeze a n / n^2 -> 1 / 12 and conclude IsEquivalent
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlower : Tendsto (fun n : ℕ => (1 / 12 : ℝ) - ((discardedTriples n).card : ℝ) / ((n : ℝ) ^ 2))
      atTop (𝓝 (1 / 12)) := by
    simpa using (tendsto_const_nhds (x := (1 / 12 : ℝ))).sub hdisc
  have hupper : Tendsto (fun n : ℕ => (1 / 12 : ℝ) + (1 / 2 : ℝ) * (n : ℝ)⁻¹ + ((n : ℝ)⁻¹) ^ 2)
      atTop (𝓝 (1 / 12)) := by
    simpa using ((tendsto_const_nhds (x := (1 / 12 : ℝ))).add ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hinv)).add (hinv.pow 2)
  have hden : Tendsto (fun n : ℕ => (1 / 12 : ℝ) + (1 / 2 : ℝ) * (n : ℝ)⁻¹ - ((n : ℝ)⁻¹) ^ 2)
      atTop (𝓝 (1 / 12)) := by
    simpa using ((tendsto_const_nhds (x := (1 / 12 : ℝ))).add ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hinv)).sub (hinv.pow 2)
  have hnum : Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) ^ 2)) atTop (𝓝 (1 / 12)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hlo : (n : ℝ) ^ 2 + 6 * (n : ℝ) ≤ 12 * ((a n : ℝ) + ((discardedTriples n).card : ℝ)) := by
        have h1 := (card_sortedTriples_bounds n).1
        rw [card_sortedTriples_eq_add n] at h1
        exact_mod_cast h1
      field_simp [hn_pos.ne']
      nlinarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hhi : 12 * (a n : ℝ) ≤ (n : ℝ) ^ 2 + 6 * (n : ℝ) + 12 := by
        have h1 := (card_sortedTriples_bounds n).2
        rw [card_sortedTriples_eq_add n] at h1
        have h2 : 12 * a n ≤ n ^ 2 + 6 * n + 12 := by omega
        exact_mod_cast h2
      field_simp [hn_pos.ne']
      nlinarith
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hq := hnum.div hden (by norm_num : (1 / 12 : ℝ) ≠ 0)
  rw [div_self (by norm_num : (1 / 12 : ℝ) ≠ 0)] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 + 6 * (n : ℝ) - 12 := by nlinarith
  have he : (1 / 12 : ℝ) + (1 / 2 : ℝ) * (n : ℝ)⁻¹ - ((n : ℝ)⁻¹) ^ 2 =
      (((n : ℝ) ^ 2 + 6 * (n : ℝ) - 12) / 12) / ((n : ℝ) ^ 2) := by
    field_simp [hn_pos.ne']; ring
  dsimp
  rw [he]
  field_simp [hn_pos.ne', hden_pos.ne']


end Comb

end OMA_oeis_a086753

theorem OMA.solution : type_of% @OMA.S_oeis_a086753.main :=
  OMA_oeis_a086753.main_from_pnt OMA_oeis_a086753.pnt_short_gap

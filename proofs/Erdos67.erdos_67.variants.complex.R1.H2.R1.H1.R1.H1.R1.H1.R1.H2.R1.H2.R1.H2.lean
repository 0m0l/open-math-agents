import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2`

Proves `H2` (the intermediate small-scale region `T₂` bound for MRT Proposition A.3),
following Sections 5 & 8.2 of Matomäki–Radziwiłł (arXiv:1501.04585):
1. General `ℓ²` Mean Value Theorem (`mvt_dirpoly_general`) on `[X, N]`.
2. Elementary moment bound (`moment_bound`, MR Lemma 13) replacing Shiu's theorem by the
   exact convolution identity `g_B(n)² = ∑_{d ∣ n} h_B(d)` with `h_B(p^m) = 2m + 1` for
   `p ∈ B`, yielding `∑_{n ∈ [X, N]} g_B(n)² / n² ≤ 2 e²⁰ / X`.
3. Scale separation and exponential decay inequalities for `j ≥ 2` with `P₀ = e^{10000}`.
4. Generalized Ramaré factorization at any active scale `j ≥ 2`.
5. Partitioning `T₂` by the smallest active small scale `j ≥ 2`, multiplying by
   `(|Q_{j-1,r}(t)| e^{α_{j-1} r / H_{j-1}})^{2ℓ} ≥ 1`, applying `moment_bound`, and summing
   `∑_{j ≥ 2} 1 / j² ≤ 1`.
-/

open Finset MeasureTheory Set Complex
open scoped Classical
open OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

namespace Erdos67F1H2

/- ## Local copies of private scale definitions -/

private noncomputable def Pscale (P₁ Q₁ : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)

private noncomputable def Qscale (Q₁ : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)

private def activeScale (X Q₁ : ℝ) (j : ℕ) : Prop :=
  1 ≤ j ∧ Qscale Q₁ j ≤ Real.exp (Real.sqrt (Real.log X))

private def typicalSet (X P₁ Q₁ : ℝ) : Set ℕ :=
  {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, activeScale X Q₁ j →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Pscale P₁ Q₁ j ≤ p ∧ (p : ℝ) ≤ Qscale Q₁ j}

private noncomputable def Hscale (P₁ Q₁ : ℝ) (j : ℕ) : ℕ :=
  max 1 ⌈(j : ℝ) ^ 2 * (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))⌉₊

private noncomputable def primeBlock (P₁ Q₁ : ℝ) (f : ℕ → ℂ) (j v : ℕ) (t : ℝ) : ℂ :=
  let H : ℝ := (Hscale P₁ Q₁ j : ℝ)
  ∑ p ∈ (Finset.Icc ⌈Pscale P₁ Q₁ j⌉₊ ⌊Qscale Q₁ j⌋₊).filter
      (fun p : ℕ => p.Prime ∧ Real.exp ((v : ℝ) / H) ≤ (p : ℝ) ∧
        (p : ℝ) < Real.exp (((v + 1 : ℕ) : ℝ) / H)),
    f p * (p : ℂ) ^ (-(1 + Complex.I * t))

private noncomputable def alphaScale (j : ℕ) : ℝ :=
  (1 / 6 : ℝ) - 1 / (24 * (j : ℝ))

private def smallScale (P₁ Q₁ : ℝ) (f : ℕ → ℂ) (j : ℕ) (t : ℝ) : Prop :=
  let H : ℝ := (Hscale P₁ Q₁ j : ℝ)
  ∀ v : ℕ, ‖primeBlock P₁ Q₁ f j v t‖ ≤ Real.exp (-alphaScale j * (v : ℝ) / H)

private def T2 (X P₁ Q₁ : ℝ) (f : ℕ → ℂ) : Set ℝ :=
  {t | ¬ smallScale P₁ Q₁ f 1 t ∧ ∃ j : ℕ, activeScale X Q₁ j ∧ smallScale P₁ Q₁ f j t}

private lemma primeBlock_cont (P₁ Q₁ : ℝ) (f : ℕ → ℂ) (j v : ℕ) :
    Continuous (primeBlock P₁ Q₁ f j v) := by
  apply dirpoly_cont
  intro p hp
  exact (Finset.mem_filter.mp hp).2.1.pos

private lemma measurableSet_smallScale (P₁ Q₁ : ℝ) (f : ℕ → ℂ) (j : ℕ) :
    MeasurableSet {t : ℝ | smallScale P₁ Q₁ f j t} := by
  have heq : {t : ℝ | smallScale P₁ Q₁ f j t} =
      ⋂ v : ℕ, {t : ℝ | ‖primeBlock P₁ Q₁ f j v t‖ ≤
        Real.exp (-alphaScale j * (v : ℝ) / (Hscale P₁ Q₁ j : ℝ))} := by
    ext t; simp [smallScale]
  rw [heq]
  exact MeasurableSet.iInter fun v =>
    (isClosed_le (primeBlock_cont P₁ Q₁ f j v).norm continuous_const).measurableSet

/- ## Section 1: General `ℓ²` Mean Value Theorem on `[X, N]` -/

private lemma log_dist_lowerN (X N : ℝ) (hX : 1 ≤ X) (_hXN : X ≤ N) (m n : ℕ)
    (hm1 : X ≤ m) (hm2 : (m : ℝ) ≤ N) (hn1 : X ≤ n) (hn2 : (n : ℝ) ≤ N) :
    |(m : ℝ) - n| / N ≤ |Real.log ((m : ℝ) / n)| := by
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  rw [Real.log_div hm0.ne' hn0.ne']
  rcases le_total (n : ℝ) m with hnm | hmn
  · rw [abs_of_nonneg (sub_nonneg.mpr hnm),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn0 hnm))]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn0 hm0)
    rw [Real.log_div hn0.ne' hm0.ne'] at hlog
    have hstep : 1 - (n : ℝ) / m ≤ Real.log m - Real.log n := by linarith
    have hstep2 : ((m : ℝ) - n) / N ≤ 1 - (n : ℝ) / m := by
      rw [one_sub_div hm0.ne']
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hnm) hm0 hm2
    exact hstep2.trans hstep
  · rw [abs_of_nonpos (sub_nonpos.mpr hmn),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hm0 hmn))]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
    rw [Real.log_div hm0.ne' hn0.ne'] at hlog
    have hstep : 1 - (m : ℝ) / n ≤ Real.log n - Real.log m := by linarith
    have hstep2 : -((m : ℝ) - n) / N ≤ 1 - (m : ℝ) / n := by
      rw [one_sub_div hn0.ne', neg_sub]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hmn) hn0 hn2
    simpa [neg_div] using hstep2.trans hstep

set_option maxHeartbeats 800000 in
/-- General weighted `ℓ²` Mean Value Theorem on `[X, N]`. -/
lemma mvt_dirpoly_general (X N A : ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hA : 0 < A) (a : ℕ → ℂ) :
    ∫ t in (-A)..A,
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊N⌋₊, a n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      80 * (A + N) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊N⌋₊, ‖a n‖ ^ 2 / (n : ℝ) ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hN0 : 0 < N := by linarith
  set I := Finset.Icc ⌈X⌉₊ ⌊N⌋₊ with hI
  set F : ℝ → ℂ := fun t => ∑ n ∈ I, a n * (n : ℂ) ^ (-(1 + Complex.I * t))
  have hmem_bounds : ∀ n ∈ I, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ N ∧ 0 < n := by
    intro n hn
    have h1 : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
    have h2 : (n : ℝ) ≤ N :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) (Nat.floor_le hN0.le)
    have h3 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    exact ⟨h1, h2, h3⟩
  have hF_cont : Continuous F := dirpoly_cont I a (fun n hn => (hmem_bounds n hn).2.2)
  have hF_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖F t‖ ^ 2 ≤ B := by
    refine ⟨(∑ n ∈ I, ‖a n‖) ^ 2, sq_nonneg _, fun t => ?_⟩
    have h1 : ‖F t‖ ≤ ∑ n ∈ I, ‖a n‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (hmem_bounds n hn).2.2
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (hmem_bounds n hn).2.2]
      have hre : (-(1 + Complex.I * (t : ℂ))).re = -1 := by simp
      rw [hre, Real.rpow_neg_one]
      have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans hX (hmem_bounds n hn).1)
      nlinarith [norm_nonneg (a n)]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  obtain ⟨B, _, hFB⟩ := hF_bd
  have hwt_int : Integrable (fun t : ℝ => Real.exp (-|t| / A) * ‖F t‖ ^ 2) := by
    refine ((exp_abs_div_integrable A hA).mul_const B).mono'
      (Continuous.mul (by fun_prop) (hF_cont.norm.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hFB t) (Real.exp_pos _).le
  have hstep1 : ∫ t in (-A)..A, ‖F t‖ ^ 2 ≤
      Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hmono : ∫ t in Ioc (-A) A, ‖F t‖ ^ 2 ≤
        ∫ t in Ioc (-A) A, Real.exp 1 * (Real.exp (-|t| / A) * ‖F t‖ ^ 2) := by
      refine setIntegral_mono_on (hF_cont.norm.pow 2).integrableOn_Ioc
        ((hwt_int.const_mul (Real.exp 1)).integrableOn) measurableSet_Ioc fun t ht => ?_
      have habs : |t| ≤ A := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have h1 : -1 ≤ -|t| / A := by rw [le_div_iff₀ hA]; linarith
      have hexp : 1 ≤ Real.exp 1 * Real.exp (-|t| / A) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
      nlinarith [sq_nonneg ‖F t‖]
    have hset : ∫ t in Ioc (-A) A, Real.exp 1 * (Real.exp (-|t| / A) * ‖F t‖ ^ 2) ≤
        ∫ t : ℝ, Real.exp 1 * (Real.exp (-|t| / A) * ‖F t‖ ^ 2) :=
      setIntegral_le_integral (hwt_int.const_mul _)
        (Filter.Eventually.of_forall fun t => by positivity)
    exact hmono.trans (hset.trans_eq (integral_const_mul _ _))
  have hexpand : ∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2 =
      ∑ m ∈ I, ∑ n ∈ I,
        ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re *
          (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2)) := by
    have hpt : ∀ t : ℝ, ((Real.exp (-|t| / A) * ‖F t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ I, ∑ n ∈ I,
          ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))) *
            (((Real.exp (-|t| / A) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (t * Real.log ((n : ℝ) / m) : ℝ))) := by
      intro t
      have hnorm : ((‖F t‖ ^ 2 : ℝ) : ℂ) = F t * starRingEnd ℂ (F t) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [Complex.ofReal_mul, hnorm]
      simp only [F, map_sum]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (hmem_bounds m hm).2.2
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (hmem_bounds n hn).2.2
      have hm_pow : (m : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) =
          (m : ℂ)⁻¹ * Complex.exp (-Complex.I * (t * Real.log (m : ℝ) : ℝ)) := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hm0.ne')]
        have hlog : Complex.log (m : ℂ) = (Real.log (m : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hm0.le]
        rw [hlog, mul_neg, mul_add, mul_one, Complex.exp_neg, Complex.exp_add,
          ← Complex.ofReal_exp, Real.exp_log hm0, Complex.ofReal_natCast, mul_inv,
          ← Complex.exp_neg]
        congr 1; push_cast; ring
      have hn_pow : starRingEnd ℂ ((n : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))) =
          (n : ℂ)⁻¹ * Complex.exp (Complex.I * (t * Real.log (n : ℝ) : ℝ)) := by
        have hpow : (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) =
            (n : ℂ)⁻¹ * Complex.exp (-Complex.I * (t * Real.log (n : ℝ) : ℝ)) := by
          rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0.ne')]
          have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast, Complex.ofReal_log hn0.le]
          rw [hlog, mul_neg, mul_add, mul_one, Complex.exp_neg, Complex.exp_add,
            ← Complex.ofReal_exp, Real.exp_log hn0, Complex.ofReal_natCast, mul_inv,
            ← Complex.exp_neg]
          congr 1; push_cast; ring
        rw [hpow, map_mul, map_inv₀, map_natCast, ← Complex.exp_conj]
        congr 2; rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [map_mul, hm_pow, hn_pow]
      have hexp_comb : Complex.exp (-Complex.I * (t * Real.log (m : ℝ) : ℝ)) *
          Complex.exp (Complex.I * (t * Real.log (n : ℝ) : ℝ)) =
          Complex.exp (Complex.I * (t * Real.log ((n : ℝ) / m) : ℝ)) := by
        rw [← Complex.exp_add, Real.log_div hn0.ne' hm0.ne']
        congr 1; push_cast; ring
      calc ((Real.exp (-|t| / A) : ℝ) : ℂ) *
            (a m * ((m : ℂ)⁻¹ * Complex.exp (-Complex.I * ↑(t * Real.log ↑m))) *
              (starRingEnd ℂ (a n) * ((n : ℂ)⁻¹ * Complex.exp (Complex.I * ↑(t * Real.log ↑n)))))
          = (a m * starRingEnd ℂ (a n) / ((m : ℂ) * (n : ℂ))) *
              (((Real.exp (-|t| / A) : ℝ) : ℂ) *
                (Complex.exp (-Complex.I * ↑(t * Real.log ↑m)) *
                  Complex.exp (Complex.I * ↑(t * Real.log ↑n)))) := by
            rw [div_eq_mul_inv (a := a m * starRingEnd ℂ (a n)), mul_inv_rev]; ring
        _ = (a m * starRingEnd ℂ (a n) / ((m : ℂ) * (n : ℂ))) *
              (((Real.exp (-|t| / A) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ↑(t * Real.log (↑n / ↑m)))) := by
            rw [hexp_comb]
    have hker_int : ∀ ξ : ℝ, Integrable (fun t : ℝ =>
        ((Real.exp (-|t| / A) : ℝ) : ℂ) * Complex.exp (Complex.I * (t * ξ : ℝ))) := by
      intro ξ
      refine (exp_abs_div_integrable A hA).mono'
        (Continuous.mul (by fun_prop) (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hC : ((∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ I, ∑ n ∈ I,
          ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))) *
            ((2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2) : ℝ) : ℂ) := by
      change Complex.ofRealCLM (∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2) = _
      rw [← Complex.ofRealCLM.integral_comp_comm hwt_int]
      change ∫ t : ℝ, ((Real.exp (-|t| / A) * ‖F t‖ ^ 2 : ℝ) : ℂ) = _
      simp_rw [hpt]
      rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ =>
        (hker_int _).const_mul _))]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_finsetSum _ (fun n _ => (hker_int _).const_mul _)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul, exp_kernel_integral A _ hA]
    have := congrArg Complex.re hC
    simpa only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero] using this
  set K : ℕ → ℕ → ℝ := fun m n =>
    (1 : ℝ) / (1 + (A / N * |(n : ℝ) - m|) ^ 2)
  have hK_symm : ∀ m n, K m n = K n m := fun m n => by simp only [K, abs_sub_comm]
  set w : ℕ → ℝ := fun n => ‖a n‖ ^ 2 / (n : ℝ) ^ 2
  have hterm : ∀ m ∈ I, ∀ n ∈ I,
      ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re *
        (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2)) ≤
      A * ((w m + w n) * K m n) := by
    intro m hm n hn
    have ⟨hm1, hm2, _⟩ := hmem_bounds m hm
    have ⟨hn1, hn2, _⟩ := hmem_bounds n hn
    have hre : ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re ≤ (w m + w n) / 2 := by
      calc ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re
          ≤ ‖(a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))‖ := Complex.re_le_norm _
        _ = (‖a m‖ / m) * (‖a n‖ / n) := by
            rw [norm_div, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast,
              Complex.norm_natCast]; ring
        _ ≤ ((‖a m‖ / m) ^ 2 + (‖a n‖ / n) ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖a m‖ / m - ‖a n‖ / n)]
        _ = (w m + w n) / 2 := by simp only [w, div_pow]
    have hlog : |(n : ℝ) - m| / N ≤ |Real.log ((n : ℝ) / m)| :=
      log_dist_lowerN X N hX hXN n m hn1 hn2 hm1 hm2
    have hden : (A / N * |(n : ℝ) - m|) ^ 2 ≤ (A * Real.log ((n : ℝ) / m)) ^ 2 := by
      have h1 : A / N * |(n : ℝ) - m| ≤ A * |Real.log ((n : ℝ) / m)| := by
        have := mul_le_mul_of_nonneg_left hlog hA.le
        linarith [show A / N * |(n : ℝ) - m| = A * (|(n : ℝ) - m| / N) by ring]
      have h2 : 0 ≤ A / N * |(n : ℝ) - m| := by positivity
      rw [show (A * Real.log ((n : ℝ) / m)) ^ 2 = (A * |Real.log ((n : ℝ) / m)|) ^ 2 by
        rw [mul_pow, mul_pow, sq_abs]]
      nlinarith
    have hfrac : 2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2) ≤ 2 * A * K m n := by
      rw [show 2 * A * K m n = 2 * A / (1 + (A / N * |(n : ℝ) - m|) ^ 2) by
        simp [K]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    calc ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re *
          (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2))
        ≤ ((w m + w n) / 2) * (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2)) :=
          mul_le_mul_of_nonneg_right hre (by positivity)
      _ ≤ ((w m + w n) / 2) * (2 * A * K m n) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = A * ((w m + w n) * K m n) := by ring
  have hinner : ∀ m ∈ I, ∑ n ∈ I, K m n ≤ 3 + Real.pi * N / A := by
    intro m hm
    set c := A / N with hc
    have hc0 : 0 < c := by positivity
    set M := ⌊N⌋₊ with hM
    have hsplit : ∑ n ∈ I, K m n ≤
        1 + 2 * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (1 + (c * k) ^ 2) := by
      have hsub : I ⊆ {m} ∪ (Finset.Icc 1 M).image (fun k => m + k) ∪
          (Finset.Icc 1 (min M m)).image (fun k => m - k) := by
        intro n hn
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
        rcases lt_trichotomy n m with hlt | rfl | hgt
        · right; refine ⟨m - n, ⟨by omega, le_min ?_ (by omega)⟩, by omega⟩
          have := (Finset.mem_Icc.mp hm).2; omega
        · left; left; rfl
        · left; right; refine ⟨n - m, ⟨by omega, ?_⟩, by omega⟩
          have := (Finset.mem_Icc.mp hn).2; omega
      calc ∑ n ∈ I, K m n
          ≤ ∑ n ∈ ({m} ∪ (Finset.Icc 1 M).image (fun k => m + k) ∪
              (Finset.Icc 1 (min M m)).image (fun k => m - k)), K m n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by simp [K]; positivity)
        _ ≤ K m m +
            ∑ n ∈ (Finset.Icc 1 M).image (fun k => m + k), K m n +
            ∑ n ∈ (Finset.Icc 1 (min M m)).image (fun k => m - k), K m n := by
            have hu : ∀ s₁ s₂ : Finset ℕ,
                ∑ n ∈ s₁ ∪ s₂, K m n ≤ ∑ n ∈ s₁, K m n + ∑ n ∈ s₂, K m n := by
              intro s₁ s₂
              have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun n => K m n)
              have hnn : 0 ≤ ∑ n ∈ s₁ ∩ s₂, K m n :=
                Finset.sum_nonneg (fun _ _ => by simp [K]; positivity)
              linarith
            have h1 := hu ({m} ∪ (Finset.Icc 1 M).image (fun k => m + k))
              ((Finset.Icc 1 (min M m)).image (fun k => m - k))
            have h2 := hu {m} ((Finset.Icc 1 M).image (fun k => m + k))
            simp only [Finset.sum_singleton] at h2
            linarith
        _ ≤ 1 + ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (1 + (c * k) ^ 2) +
            ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (1 + (c * k) ^ 2) := by
            have h0 : K m m = 1 := by simp [K]
            have hplus : ∑ n ∈ (Finset.Icc 1 M).image (fun k => m + k), K m n ≤
                ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (1 + (c * k) ^ 2) := by
              refine (Finset.sum_image_le_of_nonneg (fun _ _ => by simp [K]; positivity)).trans
                (le_of_eq ?_)
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [K, hc, Nat.cast_add, add_sub_cancel_left,
                abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
            have hminus : ∑ n ∈ (Finset.Icc 1 (min M m)).image (fun k => m - k), K m n ≤
                ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (1 + (c * k) ^ 2) := by
              refine (Finset.sum_image_le_of_nonneg (fun _ _ => by simp [K]; positivity)).trans ?_
              have hmin_eq : ∑ k ∈ Finset.Icc 1 (min M m), K m (m - k) =
                  ∑ k ∈ Finset.Icc 1 (min M m), (1 : ℝ) / (1 + (c * k) ^ 2) := by
                refine Finset.sum_congr rfl fun k hk => ?_
                have hkm : k ≤ m := le_trans (Finset.mem_Icc.mp hk).2 (min_le_right _ _)
                simp only [K, hc, Nat.cast_sub hkm, show (m : ℝ) - k - m = -(k : ℝ) by ring,
                  abs_neg, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
              rw [hmin_eq]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (min_le_left _ _)) (fun _ _ _ => by positivity)
            linarith
        _ = 1 + 2 * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (1 + (c * k) ^ 2) := by ring
    have htail := sum_inv_one_add_sq_le c hc0 M
    have hc_eq : Real.pi / (2 * c) = Real.pi * N / (2 * A) := by
      rw [hc]; field_simp
    have hc_eq2 : 2 * (Real.pi * N / (2 * A)) = Real.pi * N / A := by ring
    linarith
  have hsum_bd : ∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2 ≤
      2 * A * (3 + Real.pi * N / A) * ∑ m ∈ I, w m := by
    rw [hexpand]
    calc ∑ m ∈ I, ∑ n ∈ I,
            ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re *
              (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2))
        ≤ ∑ m ∈ I, ∑ n ∈ I, A * ((w m + w n) * K m n) :=
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hterm m hm n hn
      _ = A * (∑ m ∈ I, ∑ n ∈ I, w m * K m n + ∑ m ∈ I, ∑ n ∈ I, w n * K m n) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => by ring
      _ = 2 * A * ∑ m ∈ I, w m * ∑ n ∈ I, K m n := by
          have hswap : ∑ m ∈ I, ∑ n ∈ I, w n * K m n = ∑ m ∈ I, ∑ n ∈ I, w m * K m n := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
            rw [hK_symm]
          rw [hswap]; simp_rw [← Finset.mul_sum]; ring
      _ ≤ 2 * A * ∑ m ∈ I, w m * (3 + Real.pi * N / A) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m hm =>
              mul_le_mul_of_nonneg_left (hinner m hm) (by simp [w]; positivity))
            (by positivity)
      _ = 2 * A * (3 + Real.pi * N / A) * ∑ m ∈ I, w m := by
          rw [← Finset.sum_mul]; ring
  have hcoef : Real.exp 1 * (2 * A * (3 + Real.pi * N / A)) ≤ 80 * (A + N) := by
    have heq : 2 * A * (3 + Real.pi * N / A) = 6 * A + 2 * Real.pi * N := by field_simp; ring
    rw [heq]
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hpi : Real.pi ≤ 3.15 := by linarith [Real.pi_lt_d2]
    have h1 : 6 * A + 2 * Real.pi * N ≤ 7 * (A + N) := by nlinarith
    have h2 : 0 ≤ 6 * A + 2 * Real.pi * N := by nlinarith [Real.pi_pos]
    nlinarith [Real.exp_pos 1]
  have hS0 : 0 ≤ ∑ m ∈ I, w m := Finset.sum_nonneg (fun _ _ => by simp [w]; positivity)
  calc ∫ t in (-A)..A, ‖F t‖ ^ 2
      ≤ Real.exp 1 * (2 * A * (3 + Real.pi * N / A) * ∑ m ∈ I, w m) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hsum_bd (Real.exp_pos 1).le)
    _ = (Real.exp 1 * (2 * A * (3 + Real.pi * N / A))) * ∑ m ∈ I, w m := by ring
    _ ≤ 80 * (A + N) * ∑ m ∈ I, w m := mul_le_mul_of_nonneg_right hcoef hS0

private lemma mvt_dirpoly_l2 (X A : ℝ) (hX : 1 ≤ X) (hA : 0 < A) (a : ℕ → ℂ) :
    ∫ t in (-A)..A,
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, a n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      320 * (A / X + 1) * ((1 / X) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, ‖a n‖ ^ 2) := by
  have hX0 : 0 < X := by linarith
  have h1 := mvt_dirpoly_general X (4 * X) A hX (by linarith) hA a
  have hsum : ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, ‖a n‖ ^ 2 / (n : ℝ) ^ 2 ≤
      (1 / X ^ 2) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnX : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  calc _ ≤ 80 * (A + 4 * X) * ((1 / X ^ 2) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, ‖a n‖ ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = 80 * (A / X + 4) * ((1 / X) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, ‖a n‖ ^ 2) := by
        field_simp
    _ ≤ 320 * (A / X + 1) * ((1 / X) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, ‖a n‖ ^ 2) := by
        have hS0 : 0 ≤ (1 / X) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, ‖a n‖ ^ 2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have : A / X + 4 ≤ 4 * (A / X + 1) := by linarith [div_nonneg hA.le hX0.le]
        nlinarith

/- ## Section 2: Elementary Moment Bound (MR Lemma 13, Shiu-Free) -/

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : Real.exp (-x) ≥ 1 - x := by linarith [Real.add_one_le_exp (-x)]
  have h2 : 1 - x > 0 := by linarith
  have h3 : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x), ← Real.exp_neg]
    exact inv_anti₀ h2 h1
  have h4 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_comm₀ h2 (by linarith)]
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  exact h3.trans h4

private lemma sum_inv_sq_Icc_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
  rcases lt_or_ge b a with hlt | hle
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have htel : ∀ k ∈ Finset.Icc a b,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := le_trans ha (Finset.mem_Icc.mp hk).1
      have hk0 : (0 : ℝ) < k := by positivity
      have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < k - 1 by omega)
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast, div_sub_div _ _ (by linarith) hk0.ne', one_mul, mul_one,
        show (k : ℝ) - ((k : ℝ) - 1) = 1 by ring]
      exact div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)
    calc ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Icc a b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum htel
      _ = 1 / ((a - 1 : ℕ) : ℝ) - 1 / (b : ℝ) := by
          clear htel
          induction b, hle using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            rw [Finset.sum_Icc_succ_top (by omega), ih]
            simp only [Nat.add_sub_cancel]; ring
      _ ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
          linarith

private lemma sum_inv_sq_from_ge (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / (a : ℝ) := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · rcases lt_or_ge b 1 with hb | hb
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
    · have hsplit : Finset.Icc 1 b = insert 1 (Finset.Icc 2 b) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have htail := sum_inv_sq_Icc_le 2 b le_rfl
      norm_num at htail ⊢
      linarith
  · have htail := sum_inv_sq_Icc_le a b (by omega)
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have ha2r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 2 ≤ a by omega)
    have hinv : 1 / ((a - 1 : ℕ) : ℝ) ≤ 2 / (a : ℝ) := by
      rw [hcast, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    exact htail.trans hinv

private lemma sum_geom_odd_le (p : ℝ) (hp : 2 ≤ p) (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, ((2 * m + 1 : ℕ) : ℝ) / p ^ m ≤ 10 / p := by
  set x : ℝ := 1 / p with hx_def
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    rw [hx_def, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hrew : ∑ m ∈ Finset.Icc 1 K, ((2 * m + 1 : ℕ) : ℝ) / p ^ m =
      ∑ m ∈ Finset.Icc 1 K, (2 * (m : ℝ) + 1) * x ^ m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hx_def, one_div_pow, div_eq_mul_inv, one_div]
    push_cast; rfl
  rw [hrew]
  have hsum_id : ∀ n : ℕ,
      (1 - x) ^ 2 * ∑ m ∈ Finset.Icc 1 n, (2 * (m : ℝ) + 1) * x ^ m =
        3 * x - x ^ 2 - (2 * (n : ℝ) + 3) * x ^ (n + 1) + (2 * (n : ℝ) + 1) * x ^ (n + 2) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_add, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
        Finset.sum_empty, mul_zero]
      ring
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      push_cast; ring
  have htail_nonneg : 0 ≤ (2 * (K : ℝ) + 3) * x ^ (K + 1) - (2 * (K : ℝ) + 1) * x ^ (K + 2) := by
    have : (2 * (K : ℝ) + 1) * x ^ (K + 2) = (2 * (K : ℝ) + 1) * x * x ^ (K + 1) := by ring
    rw [this]
    have hcoeff : (2 * (K : ℝ) + 1) * x ≤ 2 * (K : ℝ) + 3 := by nlinarith
    nlinarith [pow_nonneg hx0.le (K + 1)]
  have hbound : (1 - x) ^ 2 * ∑ m ∈ Finset.Icc 1 K, (2 * (m : ℝ) + 1) * x ^ m ≤ 3 * x - x ^ 2 := by
    linarith [hsum_id K]
  have h1mx_pos : 0 < (1 - x) ^ 2 := by nlinarith
  have hfrac : (3 * x - x ^ 2) / (1 - x) ^ 2 ≤ 10 * x := by
    rw [div_le_iff₀ h1mx_pos]
    have hfac : 10 * x * (1 - x) ^ 2 - (3 * x - x ^ 2) = x * (1 - 2 * x) * (7 - 5 * x) := by ring
    have hnn : 0 ≤ x * (1 - 2 * x) * (7 - 5 * x) :=
      mul_nonneg (mul_nonneg hx0.le (by linarith)) (by linarith)
    linarith
  have hle : ∑ m ∈ Finset.Icc 1 K, (2 * (m : ℝ) + 1) * x ^ m ≤ (3 * x - x ^ 2) / (1 - x) ^ 2 :=
    (le_div_iff₀' h1mx_pos).mpr hbound
  exact (hle.trans hfrac).trans_eq (by rw [hx_def]; ring)

private lemma card_prime_tuples_le_factorial (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∀ (ℓ d : ℕ), (Finset.univ.filter (fun t : Fin ℓ → B => ∏ i, (t i : ℕ) = d)).card ≤ ℓ.factorial
  | 0, d => by
      calc (Finset.univ.filter (fun t : Fin 0 → B => ∏ i, (t i : ℕ) = d)).card
          ≤ Fintype.card (Fin 0 → B) := Finset.card_le_univ _
        _ = 1 := by simp
        _ = Nat.factorial 0 := rfl
  | ℓ + 1, d => by
      rcases le_or_gt d 1 with hd1 | hd2
      · have hemp : Finset.univ.filter (fun t : Fin (ℓ + 1) → B => ∏ i, (t i : ℕ) = d) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun t _ => ?_
          have hge2 : 2 ≤ ∏ i : Fin (ℓ + 1), (t i : ℕ) := by
            have h0 : 2 ≤ (t 0 : ℕ) := (hB (t 0 : ℕ) (t 0).2).two_le
            have hprod := Finset.single_le_prod' (f := fun i : Fin (ℓ + 1) => (t i : ℕ))
              (fun i _ => (hB (t i : ℕ) (t i).2).pos) (Finset.mem_univ (0 : Fin (ℓ + 1)))
            omega
          omega
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      · set q : ℕ := d.minFac
        have hq_pr : q.Prime := Nat.minFac_prime (by omega)
        have hq_dvd : q ∣ d := Nat.minFac_dvd d
        have hcov : Finset.univ.filter (fun t : Fin (ℓ + 1) → B => ∏ i, (t i : ℕ) = d) ⊆
            Finset.univ.biUnion (fun i₀ : Fin (ℓ + 1) =>
              Finset.univ.filter (fun t : Fin (ℓ + 1) → B =>
                (t i₀ : ℕ) = q ∧ ∏ j : Fin ℓ, (t (i₀.succAbove j) : ℕ) = d / q)) := by
          intro t ht
          have hprod : ∏ i : Fin (ℓ + 1), (t i : ℕ) = d := (Finset.mem_filter.mp ht).2
          have hq_prod : q ∣ ∏ i : Fin (ℓ + 1), (t i : ℕ) := hprod ▸ hq_dvd
          obtain ⟨i₀, _, hi₀⟩ := (hq_pr.prime.dvd_finsetProd_iff (fun i => (t i : ℕ))).mp hq_prod
          have hti0 : (t i₀ : ℕ) = q :=
            ((Nat.prime_dvd_prime_iff_eq hq_pr (hB (t i₀ : ℕ) (t i₀).2)).mp hi₀).symm
          have hrest : ∏ j : Fin ℓ, (t (i₀.succAbove j) : ℕ) = d / q := by
            have hsplit := Fin.prod_univ_succAbove (fun i : Fin (ℓ + 1) => (t i : ℕ)) i₀
            rw [hti0, hprod] at hsplit
            have : q * ∏ j : Fin ℓ, (t (i₀.succAbove j) : ℕ) = q * (d / q) := by
              rw [Nat.mul_div_cancel' hq_dvd, ← hsplit]
            exact Nat.eq_of_mul_eq_mul_left hq_pr.pos this
          exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti0, hrest⟩⟩
        have hslice : ∀ i₀ : Fin (ℓ + 1),
            (Finset.univ.filter (fun t : Fin (ℓ + 1) → B =>
              (t i₀ : ℕ) = q ∧ ∏ j : Fin ℓ, (t (i₀.succAbove j) : ℕ) = d / q)).card ≤
            (Finset.univ.filter (fun s : Fin ℓ → B => ∏ j, (s j : ℕ) = d / q)).card := by
          intro i₀
          refine Finset.card_le_card_of_injOn (fun t j => t (i₀.succAbove j)) ?_ ?_
          · intro t ht
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            exact ht.2
          · intro t₁ ht₁ t₂ ht₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
            funext i
            by_cases hi : i = i₀
            · subst hi; exact Subtype.ext (ht₁.1.trans ht₂.1.symm)
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
              exact congrFun heq j
        calc (Finset.univ.filter (fun t : Fin (ℓ + 1) → B => ∏ i, (t i : ℕ) = d)).card
            ≤ ∑ i₀ : Fin (ℓ + 1), (Finset.univ.filter (fun t : Fin (ℓ + 1) → B =>
                (t i₀ : ℕ) = q ∧ ∏ j : Fin ℓ, (t (i₀.succAbove j) : ℕ) = d / q)).card :=
              (Finset.card_le_card hcov).trans Finset.card_biUnion_le
          _ ≤ ∑ _i₀ : Fin (ℓ + 1), ℓ.factorial :=
              Finset.sum_le_sum fun i₀ _ =>
                (hslice i₀).trans (card_prime_tuples_le_factorial B hB ℓ (d / q))
          _ = (ℓ + 1).factorial := by simp [Nat.factorial_succ]

private def isBsmooth (B : Finset ℕ) (d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ d → p ∈ B

private noncomputable def gB (B : Finset ℕ) (n : ℕ) : ℕ :=
  (n.divisors.filter (isBsmooth B)).card

private noncomputable def hB (B : Finset ℕ) (d : ℕ) : ℝ :=
  if d = 0 ∨ ¬ isBsmooth B d then 0
  else ∏ p ∈ B, ((2 * d.factorization p + 1 : ℕ) : ℝ)

private lemma smooth_eq_prod (B : Finset ℕ) (_hBpr : ∀ p ∈ B, p.Prime)
    {d : ℕ} (hd : d ≠ 0) (hsm : isBsmooth B d) :
    d = ∏ p ∈ B, p ^ d.factorization p := by
  have hsub : d.primeFactors ⊆ B := by
    intro p hp
    exact hsm p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have h1 : ∏ p ∈ d.primeFactors, p ^ d.factorization p = d :=
    Nat.prod_factorization_pow_eq_self hd
  calc d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := h1.symm
    _ = ∏ p ∈ B, p ^ d.factorization p :=
        Finset.prod_subset hsub (fun p _ hp => by
          rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero])

private lemma factorization_prod_prime_pow (B : Finset ℕ) (hBpr : ∀ p ∈ B, p.Prime)
    (e : ℕ → ℕ) {p : ℕ} (hp : p ∈ B) :
    (∏ q ∈ B, q ^ e q).factorization p = e p := by
  have hne : ∀ q ∈ B, q ^ e q ≠ 0 := fun q hq => pow_ne_zero _ (hBpr q hq).ne_zero
  rw [Nat.factorization_prod hne, Finset.sum_apply']
  have hterm : ∀ q ∈ B, (q ^ e q).factorization p = if q = p then e p else 0 := by
    intro q hq
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      (hBpr q hq).factorization, Finsupp.single_apply]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' B p]
  simp [hp]

private lemma gB_sq_eq_sum_hB (B : Finset ℕ) (hBpr : ∀ p ∈ B, p.Prime)
    {n : ℕ} (hn : n ≠ 0) :
    (gB B n : ℝ) ^ 2 = ∑ d ∈ n.divisors, hB B d := by
  set E := Fintype.piFinset (fun p : B => Finset.Icc 0 (n.factorization (p : ℕ)))
  have hcard : gB B n = E.card := by
    refine Finset.card_bij (fun d _ (p : B) => d.factorization (p : ℕ)) ?_ ?_ ?_
    · intro d hd
      have ⟨hd_div, _⟩ := Finset.mem_filter.mp hd
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd_div
      simp only [E, Fintype.mem_piFinset, Finset.mem_Icc, Nat.zero_le, true_and]
      intro p
      exact (Nat.factorization_le_iff_dvd (Nat.pos_of_mem_divisors hd_div).ne' hn).mpr hdvd p
    · intro d₁ hd₁ d₂ hd₂ heq
      have ⟨hd1, hsm1⟩ := Finset.mem_filter.mp hd₁
      have ⟨hd2, hsm2⟩ := Finset.mem_filter.mp hd₂
      rw [smooth_eq_prod B hBpr (Nat.pos_of_mem_divisors hd1).ne' hsm1,
          smooth_eq_prod B hBpr (Nat.pos_of_mem_divisors hd2).ne' hsm2]
      refine Finset.prod_congr rfl fun p hp => ?_
      have := congrFun heq ⟨p, hp⟩
      simp only at this
      rw [this]
    · intro e he
      simp only [E, Fintype.mem_piFinset, Finset.mem_Icc, Nat.zero_le, true_and] at he
      set d := ∏ p : B, (p : ℕ) ^ e p
      have hd_pos : 0 < d := Finset.prod_pos fun p _ => pow_pos (hBpr p.1 p.2).pos _
      have hd_sm : isBsmooth B d := by
        intro q hq hqd
        obtain ⟨p, _, hqp⟩ := (hq.prime.dvd_finsetProd_iff (fun p : B => (p : ℕ) ^ e p)).mp hqd
        have hqp' := hq.dvd_of_dvd_pow hqp
        have : q = (p : ℕ) := (Nat.prime_dvd_prime_iff_eq hq (hBpr p.1 p.2)).mp hqp'
        rw [this]; exact p.2
      have hd_eq_e : ∀ p : B, d.factorization (p : ℕ) = e p := by
        intro p
        have hrew : d = ∏ q ∈ B, q ^ (if h : q ∈ B then e ⟨q, h⟩ else 0) := by
          simp only [d]
          rw [← Finset.prod_attach B]
          refine Finset.prod_congr rfl fun q _ => by simp [q.2]
        rw [hrew, factorization_prod_prime_pow B hBpr _ p.2]
        simp [p.2]
      have hd_dvd : d ∣ n := by
        rw [← Nat.factorization_le_iff_dvd hd_pos.ne' hn]
        intro q
        by_cases hq : q ∈ B
        · have := hd_eq_e ⟨q, hq⟩; rw [this]; exact he ⟨q, hq⟩
        · have : d.factorization q = 0 := by
            by_cases hqpr : q.Prime
            · exact Nat.factorization_eq_zero_of_not_dvd (fun hqd => hq (hd_sm q hqpr hqd))
            · exact Nat.factorization_eq_zero_of_not_prime d hqpr
          rw [this]; exact Nat.zero_le _
      refine ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hn⟩, hd_sm⟩, ?_⟩
      funext p; exact hd_eq_e p
  have hsq_id : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 = ∑ m ∈ Finset.Icc 0 k, ((2 * m + 1 : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ← ih]
      push_cast; ring
  have hE_card : (E.card : ℝ) = ∏ p : B, ((n.factorization (p : ℕ) + 1 : ℕ) : ℝ) := by
    have : E.card = ∏ p : B, (Finset.Icc 0 (n.factorization (p : ℕ))).card := by
      simp only [E, Fintype.card_piFinset]
    rw [this, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [Nat.card_Icc]
  have hprod_sq : (gB B n : ℝ) ^ 2 =
      ∑ e ∈ E, ∏ p : B, ((2 * e p + 1 : ℕ) : ℝ) := by
    rw [hcard, hE_card, ← Finset.prod_pow]
    have hrew : ∏ p : B, ((n.factorization (p : ℕ) + 1 : ℕ) : ℝ) ^ 2 =
        ∏ p : B, ∑ m ∈ Finset.Icc 0 (n.factorization (p : ℕ)), ((2 * m + 1 : ℕ) : ℝ) :=
      Finset.prod_congr rfl fun p _ => hsq_id _
    rw [hrew]
    have hps := Finset.prod_sum (Finset.univ : Finset B)
      (fun p : B => Finset.Icc 0 (n.factorization (p : ℕ)))
      (fun (_p : B) m => ((2 * m + 1 : ℕ) : ℝ))
    rw [hps]
    refine Finset.sum_bij (fun g _ p => g p (Finset.mem_univ p)) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_pi, Finset.mem_univ, forall_true_left] at hg
      simp only [E, Fintype.mem_piFinset]
      exact hg
    · intro g₁ _ g₂ _ heq
      funext p hp
      exact congrFun heq p
    · intro e he
      simp only [E, Fintype.mem_piFinset] at he
      refine ⟨fun p _ => e p, ?_, rfl⟩
      simp only [Finset.mem_pi, Finset.mem_univ, forall_true_left]
      exact he
    · intro g _
      exact Finset.prod_attach Finset.univ (fun p : B => ((2 * g p (Finset.mem_univ p) + 1 : ℕ) : ℝ))
  rw [hprod_sq]
  have hsum_eq : ∑ d ∈ n.divisors, hB B d =
      ∑ d ∈ n.divisors.filter (isBsmooth B), ∏ p : B, ((2 * d.factorization (p : ℕ) + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp only [hB, hd0, false_or]
    split_ifs with hsm
    · exact (Finset.prod_attach B (fun p => ((2 * d.factorization p + 1 : ℕ) : ℝ))).symm
    · rfl
  rw [hsum_eq]
  symm
  refine Finset.sum_bij (fun d _ (p : B) => d.factorization (p : ℕ)) ?_ ?_ ?_ ?_
  · intro d hd
    have ⟨hd_div, _⟩ := Finset.mem_filter.mp hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd_div
    simp only [E, Fintype.mem_piFinset, Finset.mem_Icc, Nat.zero_le, true_and]
    intro p
    exact (Nat.factorization_le_iff_dvd (Nat.pos_of_mem_divisors hd_div).ne' hn).mpr hdvd p
  · intro d₁ hd₁ d₂ hd₂ heq
    have ⟨hd1, hsm1⟩ := Finset.mem_filter.mp hd₁
    have ⟨hd2, hsm2⟩ := Finset.mem_filter.mp hd₂
    rw [smooth_eq_prod B hBpr (Nat.pos_of_mem_divisors hd1).ne' hsm1,
        smooth_eq_prod B hBpr (Nat.pos_of_mem_divisors hd2).ne' hsm2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have := congrFun heq ⟨p, hp⟩
    simp only at this
    rw [this]
  · intro e he
    simp only [E, Fintype.mem_piFinset, Finset.mem_Icc, Nat.zero_le, true_and] at he
    set d := ∏ p : B, (p : ℕ) ^ e p
    have hd_pos : 0 < d := Finset.prod_pos fun p _ => pow_pos (hBpr p.1 p.2).pos _
    have hd_sm : isBsmooth B d := by
      intro q hq hqd
      obtain ⟨p, _, hqp⟩ := (hq.prime.dvd_finsetProd_iff (fun p : B => (p : ℕ) ^ e p)).mp hqd
      have hqp' := hq.dvd_of_dvd_pow hqp
      have : q = (p : ℕ) := (Nat.prime_dvd_prime_iff_eq hq (hBpr p.1 p.2)).mp hqp'
      rw [this]; exact p.2
    have hd_eq_e : ∀ p : B, d.factorization (p : ℕ) = e p := by
      intro p
      have hrew : d = ∏ q ∈ B, q ^ (if h : q ∈ B then e ⟨q, h⟩ else 0) := by
        simp only [d]
        rw [← Finset.prod_attach B]
        refine Finset.prod_congr rfl fun q _ => by simp [q.2]
      rw [hrew, factorization_prod_prime_pow B hBpr _ p.2]
      simp [p.2]
    have hd_dvd : d ∣ n := by
      rw [← Nat.factorization_le_iff_dvd hd_pos.ne' hn]
      intro q
      by_cases hq : q ∈ B
      · rw [hd_eq_e ⟨q, hq⟩]; exact he ⟨q, hq⟩
      · have h0 : d.factorization q = 0 := by
          by_cases hqpr : q.Prime
          · exact Nat.factorization_eq_zero_of_not_dvd (fun hqd => hq (hd_sm q hqpr hqd))
          · exact Nat.factorization_eq_zero_of_not_prime d hqpr
        rw [h0]; exact Nat.zero_le _
    refine ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hn⟩, hd_sm⟩, ?_⟩
    funext p; exact hd_eq_e p
  · intro d _; rfl

private lemma sum_hB_div_le (Y₁ : ℝ) (hY₁ : 2 ≤ Y₁) (B : Finset ℕ)
    (hB_sub : ∀ p ∈ B, p.Prime ∧ Y₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y₁) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, hB B d / (d : ℝ) ≤ Real.exp 20 := by
  have hBpr : ∀ p ∈ B, p.Prime := fun p hp => (hB_sub p hp).1
  set E := Fintype.piFinset (fun _ : B => Finset.range (N + 1))
  have h1 : ∑ d ∈ Finset.Icc 1 N, hB B d / (d : ℝ) ≤
      ∑ e ∈ E, ∏ p : B, (((2 * e p + 1 : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ e p) := by
    have hfilt : ∑ d ∈ Finset.Icc 1 N, hB B d / (d : ℝ) =
        ∑ d ∈ (Finset.Icc 1 N).filter (isBsmooth B), hB B d / (d : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
      by_cases hsm : isBsmooth B d
      · simp [hsm]
      · simp [hB, hd0, hsm]
    rw [hfilt]
    have hinj : ∀ d ∈ (Finset.Icc 1 N).filter (isBsmooth B),
        ∃ e ∈ E, (fun p : B => d.factorization (p : ℕ)) = e ∧
          hB B d / (d : ℝ) = ∏ p : B, (((2 * e p + 1 : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ e p) := by
      intro d hd
      have ⟨hd_icc, hsm⟩ := Finset.mem_filter.mp hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_icc).1
      have hdN : d ≤ N := (Finset.mem_Icc.mp hd_icc).2
      have hd0 : d ≠ 0 := by omega
      refine ⟨fun p : B => d.factorization (p : ℕ), ?_, rfl, ?_⟩
      · simp only [E, Fintype.mem_piFinset, Finset.mem_range]
        intro p
        have hpow_le : (p : ℕ) ^ d.factorization (p : ℕ) ≤ d :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d (p : ℕ))
        have h2pow : 2 ^ d.factorization (p : ℕ) ≤ d :=
          (Nat.pow_le_pow_left (hBpr p.1 p.2).two_le _).trans hpow_le
        have hlt : d.factorization (p : ℕ) < 2 ^ d.factorization (p : ℕ) :=
          Nat.lt_two_pow_self
        omega
      · rw [show hB B d = ∏ p ∈ B, ((2 * d.factorization p + 1 : ℕ) : ℝ) by
            simp only [hB, hd0, hsm, false_or, not_true_eq_false, ↓reduceIte]]
        have hd_prod : (d : ℝ) = ∏ p : B, ((p : ℕ) : ℝ) ^ d.factorization (p : ℕ) := by
          conv_lhs => rw [smooth_eq_prod B hBpr hd0 hsm]
          rw [Nat.cast_prod, ← Finset.prod_attach B]
          refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
        rw [hd_prod, ← Finset.prod_coe_sort B (fun p => ((2 * d.factorization p + 1 : ℕ) : ℝ)),
          ← Finset.prod_div_distrib]
    let f_inj : ℕ → (B → ℕ) := fun d p => d.factorization (p : ℕ)
    have hmap : ∑ d ∈ (Finset.Icc 1 N).filter (isBsmooth B), hB B d / (d : ℝ) =
        ∑ e ∈ ((Finset.Icc 1 N).filter (isBsmooth B)).image f_inj,
          ∏ p : B, (((2 * e p + 1 : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ e p) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨e, _, heq, hval⟩ := hinj d hd
        rw [hval, ← heq]
      · intro d₁ hd₁ d₂ hd₂ heq
        have ⟨hd1, hsm1⟩ := Finset.mem_filter.mp hd₁
        have ⟨hd2, hsm2⟩ := Finset.mem_filter.mp hd₂
        have hd10 : d₁ ≠ 0 := by have := (Finset.mem_Icc.mp hd1).1; omega
        have hd20 : d₂ ≠ 0 := by have := (Finset.mem_Icc.mp hd2).1; omega
        rw [smooth_eq_prod B hBpr hd10 hsm1, smooth_eq_prod B hBpr hd20 hsm2]
        refine Finset.prod_congr rfl fun p hp => ?_
        have := congrFun heq ⟨p, hp⟩
        simp only [f_inj] at this
        rw [this]
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨e', he', heq, _⟩ := hinj d hd
    rwa [show f_inj d = e' from heq]
  calc ∑ d ∈ Finset.Icc 1 N, hB B d / (d : ℝ)
      ≤ ∑ e ∈ E, ∏ p : B, (((2 * e p + 1 : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ e p) := h1
    _ = ∏ p : B, ∑ m ∈ Finset.range (N + 1), (((2 * m + 1 : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ m) := by
        exact Finset.sum_prod_piFinset (Finset.range (N + 1))
          (fun (p : B) m => ((2 * m + 1 : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ m)
    _ ≤ ∏ p : B, (1 + 10 / ((p : ℕ) : ℝ)) := by
        refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p _ => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast (hBpr p.1 p.2).two_le
        have hrange : ∑ m ∈ Finset.range (N + 1), (((2 * m + 1 : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ m) =
            1 + ∑ m ∈ Finset.Icc 1 N, (((2 * m + 1 : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ m) := by
          have : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
            ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [this, Finset.sum_insert (by simp)]
          norm_num
        rw [hrange]
        linarith [sum_geom_odd_le ((p : ℕ) : ℝ) hp2 N]
    _ ≤ ∏ p : B, Real.exp (10 / ((p : ℕ) : ℝ)) :=
        Finset.prod_le_prod (fun _ _ => by positivity) fun p _ => by
          linarith [Real.add_one_le_exp (10 / ((p : ℕ) : ℝ))]
    _ = Real.exp (10 * ∑ p ∈ B, (1 : ℝ) / (p : ℝ)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1
        rw [← Finset.sum_attach B]
        refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ Real.exp 20 := by
        refine Real.exp_le_exp.mpr ?_
        have hcard : (B.card : ℝ) ≤ 2 * Y₁ := by
          have hsub : B ⊆ Finset.Icc ⌈Y₁⌉₊ ⌊2 * Y₁⌋₊ := fun p hp =>
            Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (hB_sub p hp).2.1, Nat.le_floor (hB_sub p hp).2.2⟩
          have hc := Finset.card_le_card hsub
          have hlen : (Finset.Icc ⌈Y₁⌉₊ ⌊2 * Y₁⌋₊).card ≤ ⌊2 * Y₁⌋₊ - ⌈Y₁⌉₊ + 1 := by
            simp [Nat.card_Icc]; omega
          rcases le_or_gt ⌈Y₁⌉₊ ⌊2 * Y₁⌋₊ with hle | hgt
          · have : ((Finset.Icc ⌈Y₁⌉₊ ⌊2 * Y₁⌋₊).card : ℝ) =
                (⌊2 * Y₁⌋₊ : ℝ) - (⌈Y₁⌉₊ : ℝ) + 1 := by
              rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
            have h1 : (B.card : ℝ) ≤ (⌊2 * Y₁⌋₊ : ℝ) - (⌈Y₁⌉₊ : ℝ) + 1 := by
              rw [← this]; exact_mod_cast hc
            linarith [Nat.floor_le (show 0 ≤ 2 * Y₁ by linarith), Nat.le_ceil Y₁]
          · have : (Finset.Icc ⌈Y₁⌉₊ ⌊2 * Y₁⌋₊).card = 0 := by
              simp [Finset.Icc_eq_empty (not_le_of_gt hgt)]
            have : B.card = 0 := by omega
            rw [this, Nat.cast_zero]; linarith
        have hsum_p : ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ 2 := by
          calc ∑ p ∈ B, (1 : ℝ) / (p : ℝ)
              ≤ ∑ _p ∈ B, (1 : ℝ) / Y₁ :=
                Finset.sum_le_sum fun p hp =>
                  div_le_div_of_nonneg_left zero_le_one (by linarith) (hB_sub p hp).2.1
            _ = (B.card : ℝ) / Y₁ := by simp [div_eq_mul_inv]
            _ ≤ (2 * Y₁) / Y₁ := div_le_div_of_nonneg_right hcard (by linarith)
            _ = 2 := by field_simp
        linarith

private lemma sum_gB_sq_div_sq_le (X N Y₁ : ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hY₁ : 2 ≤ Y₁)
    (B : Finset ℕ) (hB_sub : ∀ p ∈ B, p.Prime ∧ Y₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y₁) :
    ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊N⌋₊, (gB B n : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 2 * Real.exp 20 / X := by
  have hX0 : 0 < X := by linarith
  have hN0 : 0 < N := by linarith
  have hBpr : ∀ p ∈ B, p.Prime := fun p hp => (hB_sub p hp).1
  set I := Finset.Icc ⌈X⌉₊ ⌊N⌋₊
  set D := Finset.Icc 1 ⌊N⌋₊
  have hrew : ∑ n ∈ I, (gB B n : ℝ) ^ 2 / (n : ℝ) ^ 2 =
      ∑ d ∈ D, (hB B d / (d : ℝ) ^ 2) *
        ∑ k ∈ I.filter (fun n => d ∣ n) |>.image (fun n => n / d), (1 : ℝ) / (k : ℝ) ^ 2 := by
    calc ∑ n ∈ I, (gB B n : ℝ) ^ 2 / (n : ℝ) ^ 2
        = ∑ n ∈ I, ∑ d ∈ n.divisors, hB B d / (n : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by
            have : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
            exact_mod_cast (show (n : ℝ) ≠ 0 by linarith)
          rw [gB_sq_eq_sum_hB B hBpr hn0, Finset.sum_div]
      _ = ∑ n ∈ I, ∑ d ∈ D, if d ∣ n then hB B d / (n : ℝ) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn_le : n ≤ ⌊N⌋₊ := (Finset.mem_Icc.mp hn).2
          have hn0 : n ≠ 0 := by
            have : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
            exact_mod_cast (show (n : ℝ) ≠ 0 by linarith)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext d
          simp only [D, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨hd, _⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn0),
              (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans hn_le⟩, hd⟩
          · rintro ⟨_, hd⟩; exact ⟨hd, hn0⟩
      _ = ∑ d ∈ D, ∑ n ∈ I.filter (fun n => d ∣ n), hB B d / (n : ℝ) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => by rw [Finset.sum_filter]
      _ = ∑ d ∈ D, (hB B d / (d : ℝ) ^ 2) *
            ∑ k ∈ (I.filter (fun n => d ∣ n)).image (fun n => n / d), (1 : ℝ) / (k : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [Finset.mul_sum, Finset.sum_image]
          · refine Finset.sum_congr rfl fun n hn => ?_
            have hdvd : d ∣ n := (Finset.mem_filter.mp hn).2
            have hn_eq : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
              rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
            rw [hn_eq, mul_pow]; ring
          · intro n₁ hn₁ n₂ hn₂ heq
            dsimp only at heq
            have h1 := (Finset.mem_filter.mp hn₁).2
            have h2 := (Finset.mem_filter.mp hn₂).2
            rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
  rw [hrew]
  have hinner : ∀ d ∈ D,
      (hB B d / (d : ℝ) ^ 2) *
        ∑ k ∈ (I.filter (fun n => d ∣ n)).image (fun n => n / d), (1 : ℝ) / (k : ℝ) ^ 2 ≤
      (2 / X) * (hB B d / (d : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    set a := max 1 ⌈X / (d : ℝ)⌉₊
    have hsub : (I.filter (fun n => d ∣ n)).image (fun n => n / d) ⊆ Finset.Icc a ⌊N⌋₊ := by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      have ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
      have hn_lo : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).1)
      have hn_hi : n ≤ ⌊N⌋₊ := (Finset.mem_Icc.mp hnI).2
      have hcast : ((n / d : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) := Nat.cast_div hdvd hd_pos.ne'
      have hk_ge1 : 1 ≤ n / d := by
        have hpos : 0 < (n : ℝ) / (d : ℝ) := div_pos (by linarith) hd_pos
        have : 0 < ((n / d : ℕ) : ℝ) := by rwa [hcast]
        exact_mod_cast (show 0 < n / d by exact_mod_cast this)
      have hk_ge_ceil : ⌈X / (d : ℝ)⌉₊ ≤ n / d := by
        refine Nat.ceil_le.mpr ?_
        rw [hcast]
        exact div_le_div_of_nonneg_right hn_lo hd_pos.le
      exact Finset.mem_Icc.mpr ⟨max_le hk_ge1 hk_ge_ceil, (Nat.div_le_self n d).trans hn_hi⟩
    have hsum_k : ∑ k ∈ (I.filter (fun n => d ∣ n)).image (fun n => n / d), (1 : ℝ) / (k : ℝ) ^ 2 ≤
        2 * (d : ℝ) / X := by
      calc _ ≤ ∑ k ∈ Finset.Icc a ⌊N⌋₊, (1 : ℝ) / (k : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 2 / (a : ℝ) := sum_inv_sq_from_ge a ⌊N⌋₊ (le_max_left 1 _)
        _ ≤ 2 / (X / (d : ℝ)) := by
            have ha_ge : X / (d : ℝ) ≤ (a : ℝ) :=
              (Nat.le_ceil (X / (d : ℝ))).trans (by exact_mod_cast le_max_right 1 ⌈X / (d : ℝ)⌉₊)
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) ha_ge
        _ = 2 * (d : ℝ) / X := by field_simp
    have hB_nn : 0 ≤ hB B d := by
      simp only [hB]
      split_ifs
      · exact le_rfl
      · exact Finset.prod_nonneg fun _ _ => by positivity
    calc (hB B d / (d : ℝ) ^ 2) *
          ∑ k ∈ (I.filter (fun n => d ∣ n)).image (fun n => n / d), (1 : ℝ) / (k : ℝ) ^ 2
        ≤ (hB B d / (d : ℝ) ^ 2) * (2 * (d : ℝ) / X) :=
          mul_le_mul_of_nonneg_left hsum_k (by positivity)
      _ = (2 / X) * (hB B d / (d : ℝ)) := by field_simp
  calc ∑ d ∈ D, (hB B d / (d : ℝ) ^ 2) *
        ∑ k ∈ (I.filter (fun n => d ∣ n)).image (fun n => n / d), (1 : ℝ) / (k : ℝ) ^ 2
      ≤ ∑ d ∈ D, (2 / X) * (hB B d / (d : ℝ)) := Finset.sum_le_sum hinner
    _ = (2 / X) * ∑ d ∈ D, hB B d / (d : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (2 / X) * Real.exp 20 :=
        mul_le_mul_of_nonneg_left (sum_hB_div_le Y₁ hY₁ B hB_sub ⌊N⌋₊) (by positivity)
    _ = 2 * Real.exp 20 / X := by ring

set_option maxHeartbeats 1200000 in
/-- Elementary replacement for Matomäki–Radziwiłł Lemma 13 (`le:moment`). -/
private lemma moment_bound (X Y₁ Y₂ T : ℝ) (hX : 1 ≤ X) (hY₁ : 2 ≤ Y₁) (hY₂ : 1 ≤ Y₂)
    (_hY₂X : Y₂ ≤ X) (hT : 0 < T) (ℓ : ℕ) (_hℓ : 1 ≤ ℓ)
    (hpow_lo : Y₂ ≤ Y₁ ^ ℓ) (hpow_hi : Y₁ ^ ℓ ≤ Y₁ * Y₂)
    (B M : Finset ℕ)
    (hB_sub : ∀ p ∈ B, p.Prime ∧ Y₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y₁)
    (hM_sub : ∀ m ∈ M, X / Y₂ ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * X / Y₂)
    (f c : ℕ → ℂ) (hf : ∀ p, ‖f p‖ ≤ 1) (hc : ∀ m, ‖c m‖ ≤ 1) :
    ∫ t in (-T)..T,
      ‖(∑ p ∈ B, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) ^ ℓ *
        (∑ m ∈ M, c m * (m : ℂ) ^ (-(1 + Complex.I * t)))‖ ^ 2 ≤
      160 * Real.exp 20 * (T / X + 2 ^ (ℓ + 1) * Y₁) * ((ℓ.factorial : ℝ) ^ 2) := by
  have hX0 : 0 < X := by linarith
  have hY₁0 : 0 < Y₁ := by linarith
  have hY₂0 : 0 < Y₂ := by linarith
  have hBpr : ∀ p ∈ B, p.Prime := fun p hp => (hB_sub p hp).1
  set N : ℝ := 2 ^ (ℓ + 1) * Y₁ * X
  have hXN : X ≤ N := by
    have h2 : (1 : ℝ) ≤ 2 ^ (ℓ + 1) * Y₁ := by
      have : (1 : ℝ) ≤ 2 ^ (ℓ + 1) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    nlinarith
  set J := Finset.Icc ⌈X⌉₊ ⌊N⌋₊
  set prodSet := (Finset.univ : Finset (Fin ℓ → B)) ×ˢ M
  set b : ℕ → ℂ := fun n =>
    ∑ x ∈ prodSet, if (∏ i, (x.1 i : ℕ)) * x.2 = n then (∏ i, f (x.1 i)) * c x.2 else 0
  have hmem_J : ∀ x ∈ prodSet, (∏ i, (x.1 i : ℕ)) * x.2 ∈ J := by
    intro x hx
    have hm : x.2 ∈ M := (Finset.mem_product.mp hx).2
    have hlo_p : Y₁ ^ ℓ ≤ ((∏ i : Fin ℓ, (x.1 i : ℕ) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      calc Y₁ ^ ℓ = ∏ _i : Fin ℓ, Y₁ := by simp
        _ ≤ ∏ i : Fin ℓ, ((x.1 i : ℕ) : ℝ) :=
          Finset.prod_le_prod (fun _ _ => by linarith) (fun i _ => (hB_sub (x.1 i).1 (x.1 i).2).2.1)
    have hhi_p : ((∏ i : Fin ℓ, (x.1 i : ℕ) : ℕ) : ℝ) ≤ (2 * Y₁) ^ ℓ := by
      rw [Nat.cast_prod]
      calc ∏ i : Fin ℓ, ((x.1 i : ℕ) : ℝ) ≤ ∏ _i : Fin ℓ, (2 * Y₁) :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hB_sub (x.1 i).1 (x.1 i).2).2.2)
        _ = (2 * Y₁) ^ ℓ := by simp
    have hlo : X ≤ (((∏ i, (x.1 i : ℕ)) * x.2 : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      calc X = Y₂ * (X / Y₂) := by field_simp
        _ ≤ Y₁ ^ ℓ * (X / Y₂) := mul_le_mul_of_nonneg_right hpow_lo (by positivity)
        _ ≤ ((∏ i : Fin ℓ, (x.1 i : ℕ) : ℕ) : ℝ) * (x.2 : ℝ) :=
          mul_le_mul hlo_p (hM_sub x.2 hm).1 (by positivity) (Nat.cast_nonneg _)
    have hhi : (((∏ i, (x.1 i : ℕ)) * x.2 : ℕ) : ℝ) ≤ N := by
      rw [Nat.cast_mul]
      calc ((∏ i : Fin ℓ, (x.1 i : ℕ) : ℕ) : ℝ) * (x.2 : ℝ)
          ≤ (2 * Y₁) ^ ℓ * (2 * X / Y₂) :=
            mul_le_mul hhi_p (hM_sub x.2 hm).2 (Nat.cast_nonneg _) (by positivity)
        _ = 2 ^ (ℓ + 1) * (Y₁ ^ ℓ / Y₂) * X := by rw [mul_pow]; ring
        _ ≤ 2 ^ (ℓ + 1) * Y₁ * X := by
            have hdiv : Y₁ ^ ℓ / Y₂ ≤ Y₁ := (div_le_iff₀ hY₂0).mpr hpow_hi
            have h2p : (0 : ℝ) ≤ 2 ^ (ℓ + 1) := by positivity
            nlinarith
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, Nat.le_floor hhi⟩
  have hexpand : ∀ t : ℝ,
      (∑ p ∈ B, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) ^ ℓ *
        (∑ m ∈ M, c m * (m : ℂ) ^ (-(1 + Complex.I * t))) =
      ∑ n ∈ J, b n * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
    intro t
    have hQpow : (∑ p ∈ B, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) ^ ℓ =
        ∑ u : Fin ℓ → B, (∏ i, f (u i)) * ((∏ i, (u i : ℕ) : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
      rw [← Finset.sum_attach B]
      rw [show (∑ p ∈ B.attach, f p.1 * (p.1 : ℂ) ^ (-(1 + Complex.I * t))) ^ ℓ =
          ∏ _i : Fin ℓ, ∑ p : B, f p.1 * (p.1 : ℂ) ^ (-(1 + Complex.I * t)) by
        simp [Finset.univ_eq_attach]]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      have hcp : ∀ (s : Finset (Fin ℓ)),
          ∏ i ∈ s, ((u i : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) =
          ((∏ i ∈ s, (u i : ℕ) : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ih]
          have ha_pos : (0 : ℝ) ≤ (u a : ℕ) := Nat.cast_nonneg _
          have hs_pos : (0 : ℝ) ≤ (∏ i ∈ s, (u i : ℕ) : ℕ) := Nat.cast_nonneg _
          rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
            Complex.mul_cpow_ofReal_nonneg ha_pos hs_pos]
      exact hcp Finset.univ
    rw [hQpow, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have h1 : ∑ u : Fin ℓ → B, ∑ m ∈ M,
        (∏ i, f (u i)) * ((∏ i, (u i : ℕ) : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) *
          (c m * (m : ℂ) ^ (-(1 + Complex.I * t))) =
        ∑ x ∈ prodSet, ((∏ i, f (x.1 i)) * c x.2) *
          (((∏ i, (x.1 i : ℕ)) * x.2 : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun m _ => ?_
      have h1pos : (0 : ℝ) ≤ (∏ i : Fin ℓ, (u i : ℕ) : ℕ) := Nat.cast_nonneg _
      have h2pos : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        Complex.mul_cpow_ofReal_nonneg h1pos h2pos]
      ring
    rw [h1]
    symm
    simp only [b]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq J ((∏ i, (x.1 i : ℕ)) * x.2)]
    simp [hmem_J x hx]
  have hb_bd : ∀ n ∈ J, ‖b n‖ ≤ (ℓ.factorial : ℝ) * (gB B n : ℝ) := by
    intro n hn
    have hn_pos : 0 < n := by
      have : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
      exact_mod_cast (show (0 : ℝ) < n by linarith)
    have hsm_prod : ∀ u : Fin ℓ → B, isBsmooth B (∏ i, (u i : ℕ)) := by
      intro u q hq hqd
      obtain ⟨i, _, hi⟩ := (hq.prime.dvd_finsetProd_iff (fun i : Fin ℓ => (u i : ℕ))).mp hqd
      have : q = (u i : ℕ) := (Nat.prime_dvd_prime_iff_eq hq (hBpr (u i).1 (u i).2)).mp hi
      rw [this]; exact (u i).2
    have hgroup : b n = ∑ d ∈ n.divisors.filter (isBsmooth B),
        ∑ x ∈ prodSet.filter (fun x => (∏ i, (x.1 i : ℕ)) = d ∧ d * x.2 = n),
          (∏ i, f (x.1 i)) * c x.2 := by
      simp only [b]
      rw [← Finset.sum_filter, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨hx, hmul⟩
          refine ⟨∏ i, (x.1 i : ℕ), ⟨⟨⟨x.2, hmul.symm⟩, hn_pos.ne'⟩, hsm_prod x.1⟩, hx, rfl, hmul⟩
        · rintro ⟨d, _, hx, hd, hmul⟩
          exact ⟨hx, hd ▸ hmul⟩
      · intro d₁ _ d₂ _ hne
        refine Finset.disjoint_left.mpr fun x hx1 hx2 => hne ?_
        exact (Finset.mem_filter.mp hx1).2.1.symm.trans (Finset.mem_filter.mp hx2).2.1
    rw [hgroup]
    calc ‖∑ d ∈ n.divisors.filter (isBsmooth B),
            ∑ x ∈ prodSet.filter (fun x => (∏ i, (x.1 i : ℕ)) = d ∧ d * x.2 = n),
              (∏ i, f (x.1 i)) * c x.2‖
        ≤ ∑ d ∈ n.divisors.filter (isBsmooth B),
            ∑ x ∈ prodSet.filter (fun x => (∏ i, (x.1 i : ℕ)) = d ∧ d * x.2 = n),
              ‖(∏ i, f (x.1 i)) * c x.2‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ d ∈ n.divisors.filter (isBsmooth B),
            ((prodSet.filter (fun x => (∏ i, (x.1 i : ℕ)) = d ∧ d * x.2 = n)).card : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun x _ => ?_).trans (by simp)
          rw [norm_mul, norm_prod]
          have h1 : ∏ i : Fin ℓ, ‖f (x.1 i)‖ ≤ 1 :=
            Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hf (x.1 i))
          have h2 : ‖c x.2‖ ≤ 1 := hc x.2
          have hnn : 0 ≤ ∏ i : Fin ℓ, ‖f (x.1 i)‖ :=
            Finset.prod_nonneg (fun i _ => norm_nonneg (f (x.1 i)))
          nlinarith [norm_nonneg (c x.2)]
      _ ≤ ∑ _d ∈ n.divisors.filter (isBsmooth B), (ℓ.factorial : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
          have hcard : (prodSet.filter (fun x => (∏ i, (x.1 i : ℕ)) = d ∧ d * x.2 = n)).card ≤
              (Finset.univ.filter (fun u : Fin ℓ → B => ∏ i, (u i : ℕ) = d)).card := by
            refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
            · intro x hx
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact hx.2.1
            · intro x₁ hx₁ x₂ hx₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
              refine Prod.ext heq ?_
              exact Nat.eq_of_mul_eq_mul_left hd_pos (hx₁.2.2.trans hx₂.2.2.symm)
          exact_mod_cast hcard.trans (card_prime_tuples_le_factorial B hBpr ℓ d)
      _ = (ℓ.factorial : ℝ) * (gB B n : ℝ) := by simp [gB, mul_comm]
  simp_rw [hexpand]
  have hmvt := mvt_dirpoly_general X N T hX hXN hT b
  have hsum : ∑ n ∈ J, ‖b n‖ ^ 2 / (n : ℝ) ^ 2 ≤
      ((ℓ.factorial : ℝ) ^ 2) * (2 * Real.exp 20 / X) := by
    calc ∑ n ∈ J, ‖b n‖ ^ 2 / (n : ℝ) ^ 2
        ≤ ∑ n ∈ J, ((ℓ.factorial : ℝ) * (gB B n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum fun n hn =>
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb_bd n hn) 2) (sq_nonneg _)
      _ = ((ℓ.factorial : ℝ) ^ 2) * ∑ n ∈ J, (gB B n : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ ((ℓ.factorial : ℝ) ^ 2) * (2 * Real.exp 20 / X) :=
          mul_le_mul_of_nonneg_left (sum_gB_sq_div_sq_le X N Y₁ hX hXN hY₁ B hB_sub) (sq_nonneg _)
  calc ∫ t in (-T)..T, ‖∑ n ∈ J, b n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2
      ≤ 80 * (T + N) * (((ℓ.factorial : ℝ) ^ 2) * (2 * Real.exp 20 / X)) :=
        hmvt.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = 160 * Real.exp 20 * (T / X + 2 ^ (ℓ + 1) * Y₁) * ((ℓ.factorial : ℝ) ^ 2) := by
        simp only [N]; field_simp; ring

/- ## Section 3: Scale Separation and Exponential Decay Inequalities (`j ≥ 2`) -/

private lemma Pscale_le_Qscale {P₁ Q₁ : ℝ} (hP : Real.exp 1 ≤ P₁) (hPQ : P₁ ≤ Q₁)
    {j : ℕ} (hj : 1 ≤ j) : Pscale P₁ Q₁ j ≤ Qscale Q₁ j := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simpa [Pscale, Qscale] using hPQ
  · have hj1 : j ≠ 1 := by omega
    simp only [Pscale, Qscale, hj1, ↓reduceIte]
    have hP0 : 0 < P₁ := lt_of_lt_of_le (Real.exp_pos 1) hP
    have hQ0 : 0 < Q₁ := lt_of_lt_of_le hP0 hPQ
    have hlogP : 1 ≤ Real.log P₁ := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hP
    have hlogQ : 1 ≤ Real.log Q₁ := hlogP.trans (Real.log_le_log hP0 hPQ)
    have hlogPQ : Real.log P₁ ≤ Real.log Q₁ := Real.log_le_log hP0 hPQ
    refine Real.exp_le_exp.mpr ?_
    have h1 : (j : ℝ) ^ (4 * j) ≤ (j : ℝ) ^ (4 * j + 2) :=
      pow_le_pow_right₀ (by exact_mod_cast hj) (by omega)
    have h2 : Real.log Q₁ ^ (j - 1) * Real.log P₁ ≤ Real.log Q₁ ^ j := by
      calc Real.log Q₁ ^ (j - 1) * Real.log P₁
          ≤ Real.log Q₁ ^ (j - 1) * Real.log Q₁ :=
            mul_le_mul_of_nonneg_left hlogPQ (pow_nonneg (by linarith) _)
        _ = Real.log Q₁ ^ j := by rw [← pow_succ, show j - 1 + 1 = j by omega]
    calc (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁
        = (j : ℝ) ^ (4 * j) * (Real.log Q₁ ^ (j - 1) * Real.log P₁) := by ring
      _ ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j :=
          mul_le_mul h1 h2 (mul_nonneg (pow_nonneg (by linarith) _) (by linarith)) (by positivity)

private lemma Qscale_lt_Pscale_succ {P₁ Q₁ : ℝ} (hP : Real.exp 1 ≤ P₁) (hPQ : P₁ ≤ Q₁)
    {j : ℕ} (hj : 2 ≤ j) : Qscale Q₁ (j - 1) < Pscale P₁ Q₁ j := by
  have hj1 : j ≠ 1 := by omega
  have hP0 : 0 < P₁ := lt_of_lt_of_le (Real.exp_pos 1) hP
  have hlogP : 1 ≤ Real.log P₁ := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hP
  have hlogQ : 1 ≤ Real.log Q₁ := hlogP.trans (Real.log_le_log hP0 hPQ)
  rcases eq_or_lt_of_le hj with rfl | hj3
  · simp only [Qscale, Pscale, show (2 - 1 : ℕ) = 1 by rfl, ↓reduceIte,
      show (2 : ℕ) ≠ 1 by omega, Nat.cast_ofNat]
    nth_rw 1 [← Real.exp_log (lt_of_lt_of_le hP0 hPQ)]
    exact Real.exp_lt_exp.mpr (by
      have h256 : (2 : ℝ) ^ (4 * 2) = 256 := by norm_num
      rw [h256]; nlinarith)
  · have hjm1 : j - 1 ≠ 1 := by omega
    simp only [Qscale, Pscale, hj1, hjm1, ↓reduceIte]
    refine Real.exp_lt_exp.mpr ?_
    have hbase : ((j - 1 : ℕ) : ℝ) < (j : ℝ) := by exact_mod_cast (show j - 1 < j by omega)
    have hpow : ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) < (j : ℝ) ^ (4 * j) := by
      calc ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2)
          < (j : ℝ) ^ (4 * (j - 1) + 2) :=
            pow_lt_pow_left₀ hbase (by positivity) (by omega)
        _ ≤ (j : ℝ) ^ (4 * j) := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ j by omega)) (by omega)
    have hq_pos : 0 < Real.log Q₁ ^ (j - 1) := by positivity
    calc ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) * Real.log Q₁ ^ (j - 1)
        < (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) := mul_lt_mul_of_pos_right hpow hq_pos
      _ ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ :=
          le_mul_of_one_le_right (by positivity) hlogP

private lemma Qscale_mono {P₁ Q₁ : ℝ} (hP : Real.exp 1 ≤ P₁) (hPQ : P₁ ≤ Q₁)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : Qscale Q₁ i ≤ Qscale Q₁ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have h1 := Qscale_lt_Pscale_succ hP hPQ (show 2 ≤ k + 1 by omega)
    have h2 := Pscale_le_Qscale hP hPQ (show 1 ≤ k + 1 by omega)
    simp only [Nat.add_sub_cancel] at h1
    exact ih.trans (h1.le.trans h2)

private lemma scale_disjoint {P₁ Q₁ : ℝ} (hP : Real.exp 1 ≤ P₁) (hPQ : P₁ ≤ Q₁)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hne : i ≠ j) {p : ℝ}
    (hp1 : Pscale P₁ Q₁ i ≤ p) (hp2 : p ≤ Qscale Q₁ i)
    (hq1 : Pscale P₁ Q₁ j ≤ p) (hq2 : p ≤ Qscale Q₁ j) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := Qscale_mono hP hPQ hi (show i ≤ j - 1 by omega)
    have h2 := Qscale_lt_Pscale_succ hP hPQ (show 2 ≤ j by omega)
    linarith
  · have h1 := Qscale_mono hP hPQ hj (show j ≤ i - 1 by omega)
    have h2 := Qscale_lt_Pscale_succ hP hPQ (show 2 ≤ i by omega)
    linarith

private lemma activeScale_le_Jmax {X P₁ Q₁ : ℝ} (hP : Real.exp 1 ≤ P₁) (hPQ : P₁ ≤ Q₁)
    {j : ℕ} (hact : activeScale X Q₁ j) : j ≤ max 1 ⌊Real.sqrt (Real.log X)⌋₊ := by
  rcases eq_or_lt_of_le hact.1 with rfl | hj2
  · exact le_max_left 1 _
  · have hj1 : j ≠ 1 := by omega
    have hlogQ : 1 ≤ Real.log Q₁ := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (hP.trans hPQ)
    have hq := hact.2
    simp only [Qscale, hj1, ↓reduceIte] at hq
    have hlog := Real.exp_le_exp.mp hq
    have hj_le : (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j := by
      calc (j : ℝ) = (j : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (j : ℝ) ^ (4 * j + 2) := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ j by omega)) (by omega)
        _ ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlogQ)
    exact (Nat.le_floor (hj_le.trans hlog)).trans (le_max_right 1 _)

private lemma t2_decay_exponent {P₁ Q₁ : ℝ} (hP : Real.exp 10000 ≤ P₁)
    (hlogQ : Real.log Q₁ ^ (480 : ℕ) ≤ P₁) (hPQ : P₁ ≤ Q₁) {j : ℕ} (hj : 2 ≤ j) :
    (Real.log 2 + 2 * Real.log (Real.log (Qscale Q₁ j))) /
      (Real.log (Pscale P₁ Q₁ (j - 1)) - 1) ≤
      1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
  have hP0 : 0 < P₁ := lt_of_lt_of_le (Real.exp_pos 10000) hP
  have hQ0 : 0 < Q₁ := lt_of_lt_of_le hP0 hPQ
  have hlogP : 10000 ≤ Real.log P₁ := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos 10000) hP
  have hlogQ_ge : Real.log P₁ ≤ Real.log Q₁ := Real.log_le_log hP0 hPQ
  have hlogQ_pos : 0 < Real.log Q₁ := by linarith
  have hloglogQ_le : Real.log (Real.log Q₁) ≤ Real.log P₁ / 480 := by
    have h1 : Real.log (Real.log Q₁ ^ (480 : ℕ)) ≤ Real.log P₁ :=
      Real.log_le_log (pow_pos hlogQ_pos 480) hlogQ
    rw [Real.log_pow] at h1
    push_cast at h1; linarith
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog_Qj : Real.log (Real.log (Qscale Q₁ j)) =
      (4 * (j : ℝ) + 2) * Real.log (j : ℝ) + (j : ℝ) * Real.log (Real.log Q₁) := by
    have hj1 : j ≠ 1 := by omega
    simp only [Qscale, hj1, ↓reduceIte, Real.log_exp]
    rw [Real.log_mul (pow_pos (by positivity) _).ne' (pow_pos hlogQ_pos _).ne', Real.log_pow, Real.log_pow]
    push_cast; ring
  rcases eq_or_lt_of_le hj with rfl | hj3
  · simp only [show (2 - 1 : ℕ) = 1 by rfl, Pscale, ↓reduceIte, Nat.cast_ofNat, Nat.cast_one]
    rw [hlog_Qj, div_le_div_iff₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  · have hjm1_ne1 : j - 1 ≠ 1 := by omega
    have hjm1_ge2 : (2 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j - 1 by omega)
    have hlog_Pj1 : Real.log (Pscale P₁ Q₁ (j - 1)) =
        ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * Real.log Q₁ ^ (j - 2) * Real.log P₁ := by
      simp only [Pscale, hjm1_ne1, ↓reduceIte, Real.log_exp, show j - 1 - 1 = j - 2 by omega]
    have hlog_j_le : Real.log (j : ℝ) ≤ (j : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < j by positivity); linarith
    have hnum_le : Real.log 2 + 2 * Real.log (Real.log (Qscale Q₁ j)) ≤ 15 * (j : ℝ) ^ 2 * Real.log P₁ := by
      rw [hlog_Qj]
      have hjr : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
      have h1 : (4 * (j : ℝ) + 2) * Real.log (j : ℝ) ≤ 5 * (j : ℝ) ^ 2 := by nlinarith
      have hllQ_nn : 0 ≤ Real.log (Real.log Q₁) := Real.log_nonneg (by linarith)
      have h2 : (j : ℝ) * Real.log (Real.log Q₁) ≤ (j : ℝ) ^ 2 * Real.log P₁ :=
        mul_le_mul (by nlinarith) (by linarith) hllQ_nn (by positivity)
      nlinarith
    have hden_ge : (j : ℝ) ^ 4 * Real.log P₁ ^ 2 / 2 ≤ Real.log (Pscale P₁ Q₁ (j - 1)) - 1 := by
      rw [hlog_Pj1]
      have hj_le_sq : (j : ℝ) ≤ ((j - 1 : ℕ) : ℝ) ^ 2 := by
        have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hjr : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
        rw [hcast]; nlinarith
      have hpow_ge : (j : ℝ) ^ 4 ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) := by
        calc (j : ℝ) ^ 4 ≤ (((j - 1 : ℕ) : ℝ) ^ 2) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hj_le_sq 4
          _ = ((j - 1 : ℕ) : ℝ) ^ 8 := by ring
          _ ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) :=
              pow_le_pow_right₀ (by linarith) (by omega)
      have hq_ge : Real.log P₁ ≤ Real.log Q₁ ^ (j - 2) := by
        calc Real.log P₁ ≤ Real.log Q₁ := hlogQ_ge
          _ = Real.log Q₁ ^ 1 := (pow_one _).symm
          _ ≤ Real.log Q₁ ^ (j - 2) := pow_le_pow_right₀ (by linarith) (by omega)
      have hmul : (j : ℝ) ^ 4 * Real.log P₁ ^ 2 ≤
          ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * Real.log Q₁ ^ (j - 2) * Real.log P₁ := by
        have h1 := mul_le_mul hpow_ge hq_ge (by linarith) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Real.log P₁ by linarith)
        linarith [show (j : ℝ) ^ 4 * Real.log P₁ * Real.log P₁ = (j : ℝ) ^ 4 * Real.log P₁ ^ 2 by ring]
      have hbig : (2 : ℝ) ≤ (j : ℝ) ^ 4 * Real.log P₁ ^ 2 := by
        have hj4 : (1 : ℝ) ≤ (j : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ j by omega))
        nlinarith
      linarith
    have hden_pos : 0 < Real.log (Pscale P₁ Q₁ (j - 1)) - 1 := by
      have : (0 : ℝ) < (j : ℝ) ^ 4 * Real.log P₁ ^ 2 / 2 := by positivity
      linarith
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hjr : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
    have hjm1_le : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.sub_le j 1)
    have hlhs : (Real.log 2 + 2 * Real.log (Real.log (Qscale Q₁ j))) *
        (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) ≤ 360 * (j : ℝ) ^ 4 * Real.log P₁ := by
      have h1 : 24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) ≤ 24 * (j : ℝ) ^ 2 := by nlinarith
      have h2 : Real.log 2 + 2 * Real.log (Real.log (Qscale Q₁ j)) ≤ 15 * (j : ℝ) ^ 2 * Real.log P₁ := hnum_le
      have hnn : 0 ≤ Real.log 2 + 2 * Real.log (Real.log (Qscale Q₁ j)) := by
        have h1' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have h2' : 0 ≤ Real.log (Real.log (Qscale Q₁ j)) := Real.log_nonneg (by
          have hj1 : j ≠ 1 := by omega
          simp only [Qscale, hj1, ↓reduceIte, Real.log_exp]
          exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith)))
        linarith
      calc (Real.log 2 + 2 * Real.log (Real.log (Qscale Q₁ j))) * (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))
          ≤ (15 * (j : ℝ) ^ 2 * Real.log P₁) * (24 * (j : ℝ) ^ 2) :=
            mul_le_mul h2 h1 (by positivity) (by positivity)
        _ = 360 * (j : ℝ) ^ 4 * Real.log P₁ := by ring
    have hrhs : 360 * (j : ℝ) ^ 4 * Real.log P₁ ≤ (j : ℝ) ^ 4 * Real.log P₁ ^ 2 / 2 := by
      have h4 : (0 : ℝ) < (j : ℝ) ^ 4 := by positivity
      have h720 : (720 : ℝ) ≤ Real.log P₁ := by linarith
      calc 360 * (j : ℝ) ^ 4 * Real.log P₁
          = (j : ℝ) ^ 4 * Real.log P₁ * 360 := by ring
        _ ≤ (j : ℝ) ^ 4 * Real.log P₁ * (Real.log P₁ / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (j : ℝ) ^ 4 * Real.log P₁ ^ 2 / 2 := by ring
    linarith

set_option maxHeartbeats 800000 in
private lemma t2_prefactor_absorb {P₁ Q₁ : ℝ} (hP : Real.exp 10000 ≤ P₁)
    (hlogQ : Real.log Q₁ ^ (480 : ℕ) ≤ P₁) (hPQ : P₁ ≤ Q₁) {j : ℕ} (hj : 2 ≤ j) :
    (j : ℝ) ^ 6 * P₁ ^ (1 / 4 : ℝ) * Qscale Q₁ (j - 1) ^ 2 * Real.log (Qscale Q₁ j) ^ 5 *
      Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log (Pscale P₁ Q₁ j)) ≤
      1 / ((j : ℝ) ^ 2 * P₁) := by
  have hP0 : 0 < P₁ := lt_of_lt_of_le (Real.exp_pos 10000) hP
  have hQ0 : 0 < Q₁ := lt_of_lt_of_le hP0 hPQ
  have hlogP : 10000 ≤ Real.log P₁ := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos 10000) hP
  have hlogQ_ge : Real.log P₁ ≤ Real.log Q₁ := Real.log_le_log hP0 hPQ
  have hlogQ_pos : 0 < Real.log Q₁ := by linarith
  have hloglogQ_le : Real.log (Real.log Q₁) ≤ Real.log P₁ / 480 := by
    have h1 : Real.log (Real.log Q₁ ^ (480 : ℕ)) ≤ Real.log P₁ :=
      Real.log_le_log (pow_pos hlogQ_pos 480) hlogQ
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hj1 : j ≠ 1 := by omega
  have hjr : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlog_Pj : Real.log (Pscale P₁ Q₁ j) =
      (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by
    simp [Pscale, hj1]
  have hlog_Qj : Real.log (Qscale Q₁ j) = (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j := by
    simp [Qscale, hj1]
  have hlog_j_le : Real.log (j : ℝ) ≤ (j : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < j by linarith); linarith
  -- Rewrite LHS * (j^2 * P₁) ≤ 1 in exp form
  have hgoal_exp : 8 * Real.log (j : ℝ) + (5 / 4 : ℝ) * Real.log P₁ +
      2 * Real.log (Qscale Q₁ (j - 1)) + 5 * Real.log (Real.log (Qscale Q₁ j)) ≤
      (1 / (48 * (j : ℝ) ^ 2)) * Real.log (Pscale P₁ Q₁ j) := by
    set R : ℝ := (1 / (48 * (j : ℝ) ^ 2)) * Real.log (Pscale P₁ Q₁ j)
    have hR_eq : R = (j : ℝ) ^ (4 * j - 2) / 48 * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by
      simp only [R, hlog_Pj]
      have hsplit : (j : ℝ) ^ (4 * j) = (j : ℝ) ^ 2 * (j : ℝ) ^ (4 * j - 2) := by
        rw [← pow_add, show 2 + (4 * j - 2) = 4 * j by omega]
      rw [hsplit]; field_simp
    have hpow_ge : (64 : ℝ) ≤ (j : ℝ) ^ (4 * j - 2) := by
      calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
        _ ≤ (j : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hjr 6
        _ ≤ (j : ℝ) ^ (4 * j - 2) := pow_le_pow_right₀ (by linarith) (by omega)
    have hq_ge : Real.log Q₁ ≤ Real.log Q₁ ^ (j - 1) := by
      calc Real.log Q₁ = Real.log Q₁ ^ 1 := (pow_one _).symm
        _ ≤ Real.log Q₁ ^ (j - 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hR_ge : (4 / 3 : ℝ) * Real.log Q₁ * Real.log P₁ ≤ R := by
      rw [hR_eq]
      have h1 : (64 / 48 : ℝ) * Real.log Q₁ ≤ (j : ℝ) ^ (4 * j - 2) / 48 * Real.log Q₁ ^ (j - 1) :=
        mul_le_mul (by linarith) hq_ge (by linarith) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Real.log P₁ by linarith)
      linarith
    have hj_le_pow : (j : ℝ) ≤ (j : ℝ) ^ (4 * j - 2) := by
      calc (j : ℝ) = (j : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (j : ℝ) ^ (4 * j - 2) := pow_le_pow_right₀ (by linarith) (by omega)
    have ht1 : 8 * Real.log (j : ℝ) ≤ R / 4 := by
      have : 8 * Real.log (j : ℝ) ≤ 8 * (j : ℝ) ^ (4 * j - 2) := by linarith
      rw [hR_eq]
      have h1 : (1 : ℝ) ≤ Real.log Q₁ ^ (j - 1) := one_le_pow₀ (by linarith)
      have h2 : (10000 : ℝ) ≤ Real.log Q₁ ^ (j - 1) * Real.log P₁ := by nlinarith
      nlinarith
    have ht2 : (5 / 4 : ℝ) * Real.log P₁ ≤ R / 4 := by
      rw [hR_eq]
      have h1 : (10000 : ℝ) ≤ Real.log Q₁ ^ (j - 1) := by linarith
      nlinarith [pow_pos (show (0 : ℝ) < j by linarith) (4 * j - 2)]
    have ht3 : 2 * Real.log (Qscale Q₁ (j - 1)) ≤ R / 4 := by
      have hQj1 : Real.log (Qscale Q₁ (j - 1)) ≤ (j : ℝ) ^ (4 * j - 2) * Real.log Q₁ ^ (j - 1) := by
        rcases eq_or_lt_of_le hj with rfl | hj3
        · simp only [show (2 - 1 : ℕ) = 1 by rfl, Qscale, ↓reduceIte, Nat.cast_ofNat]
          norm_num; linarith
        · have hjm1 : j - 1 ≠ 1 := by omega
          simp only [Qscale, hjm1, ↓reduceIte, Real.log_exp]
          have h1 : ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) ≤ (j : ℝ) ^ (4 * j - 2) := by
            calc ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2)
                ≤ (j : ℝ) ^ (4 * (j - 1) + 2) :=
                  pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.sub_le j 1)) _
              _ = (j : ℝ) ^ (4 * j - 2) := by congr 1; omega
          exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hlogQ_pos.le _)
      rw [hR_eq]
      nlinarith [mul_nonneg (pow_nonneg (show (0 : ℝ) ≤ j by linarith) (4 * j - 2))
        (pow_nonneg hlogQ_pos.le (j - 1))]
    have ht4 : 5 * Real.log (Real.log (Qscale Q₁ j)) ≤ R / 4 := by
      rw [hlog_Qj, Real.log_mul (pow_pos (by positivity) _).ne' (pow_pos hlogQ_pos _).ne',
        Real.log_pow, Real.log_pow]
      push_cast
      have h1 : (4 * (j : ℝ) + 2) * Real.log (j : ℝ) ≤ 5 * (j : ℝ) ^ 2 := by nlinarith
      have h2 : (j : ℝ) * Real.log (Real.log Q₁) ≤ (j : ℝ) * Real.log P₁ := by nlinarith
      have hj2_le : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ (4 * j - 2) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hj_le_j2 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
      have h5 : 5 * ((4 * (j : ℝ) + 2) * Real.log (j : ℝ) + (j : ℝ) * Real.log (Real.log Q₁)) ≤
          30 * (j : ℝ) ^ (4 * j - 2) * Real.log P₁ := by nlinarith
      rw [hR_eq]
      have hq1 : (10000 : ℝ) ≤ Real.log Q₁ ^ (j - 1) := by linarith
      have hR4 : 30 * (j : ℝ) ^ (4 * j - 2) * Real.log P₁ ≤
          (j : ℝ) ^ (4 * j - 2) / 48 * Real.log Q₁ ^ (j - 1) * Real.log P₁ / 4 := by
        have hcoef : (30 : ℝ) ≤ Real.log Q₁ ^ (j - 1) / 192 := by linarith
        calc 30 * (j : ℝ) ^ (4 * j - 2) * Real.log P₁
            ≤ (Real.log Q₁ ^ (j - 1) / 192) * (j : ℝ) ^ (4 * j - 2) * Real.log P₁ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcoef (pow_nonneg (by linarith) _)) (by linarith)
          _ = (j : ℝ) ^ (4 * j - 2) / 48 * Real.log Q₁ ^ (j - 1) * Real.log P₁ / 4 := by ring
      linarith
    linarith
  have hlog_Qj_pos : 0 < Real.log (Qscale Q₁ j) := by
    rw [hlog_Qj]; exact mul_pos (pow_pos (by linarith) _) (pow_pos hlogQ_pos _)
  have hmul : (j : ℝ) ^ 2 * P₁ *
      ((j : ℝ) ^ 6 * P₁ ^ (1 / 4 : ℝ) * Qscale Q₁ (j - 1) ^ 2 * Real.log (Qscale Q₁ j) ^ 5 *
        Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log (Pscale P₁ Q₁ j))) ≤ 1 := by
    have heq : (j : ℝ) ^ 2 * P₁ *
        ((j : ℝ) ^ 6 * P₁ ^ (1 / 4 : ℝ) * Qscale Q₁ (j - 1) ^ 2 * Real.log (Qscale Q₁ j) ^ 5 *
          Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log (Pscale P₁ Q₁ j))) =
        Real.exp (8 * Real.log (j : ℝ) + (5 / 4 : ℝ) * Real.log P₁ +
          2 * Real.log (Qscale Q₁ (j - 1)) + 5 * Real.log (Real.log (Qscale Q₁ j)) -
          (1 / (48 * (j : ℝ) ^ 2)) * Real.log (Pscale P₁ Q₁ j)) := by
      have hj_eq : (j : ℝ) ^ 8 = Real.exp (8 * Real.log (j : ℝ)) := by
        rw [show (8 : ℝ) * Real.log (j : ℝ) = ((8 : ℕ) : ℝ) * Real.log (j : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log (by linarith)]
      have hP_eq : P₁ * P₁ ^ (1 / 4 : ℝ) = Real.exp ((5 / 4 : ℝ) * Real.log P₁) := by
        rw [Real.rpow_def_of_pos hP0]
        nth_rw 1 [← Real.exp_log hP0]
        rw [← Real.exp_add]; congr 1; ring
      have hQj1_pos : 0 < Qscale Q₁ (j - 1) := by
        by_cases h : j - 1 = 1
        · simp [Qscale, h, hQ0]
        · simp [Qscale, h, Real.exp_pos]
      have hQ_eq : Qscale Q₁ (j - 1) ^ 2 = Real.exp (2 * Real.log (Qscale Q₁ (j - 1))) := by
        rw [show (2 : ℝ) * Real.log (Qscale Q₁ (j - 1)) = ((2 : ℕ) : ℝ) * Real.log (Qscale Q₁ (j - 1)) by norm_num,
          Real.exp_nat_mul, Real.exp_log hQj1_pos]
      have hlQ_eq : Real.log (Qscale Q₁ j) ^ 5 = Real.exp (5 * Real.log (Real.log (Qscale Q₁ j))) := by
        rw [show (5 : ℝ) * Real.log (Real.log (Qscale Q₁ j)) = ((5 : ℕ) : ℝ) * Real.log (Real.log (Qscale Q₁ j)) by norm_num,
          Real.exp_nat_mul, Real.exp_log hlog_Qj_pos]
      rw [show (j : ℝ) ^ 2 * P₁ *
          ((j : ℝ) ^ 6 * P₁ ^ (1 / 4 : ℝ) * Qscale Q₁ (j - 1) ^ 2 * Real.log (Qscale Q₁ j) ^ 5 *
            Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log (Pscale P₁ Q₁ j))) =
          (j : ℝ) ^ 8 * (P₁ * P₁ ^ (1 / 4 : ℝ)) * Qscale Q₁ (j - 1) ^ 2 * Real.log (Qscale Q₁ j) ^ 5 *
            Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log (Pscale P₁ Q₁ j)) by ring]
      rw [hj_eq, hP_eq, hQ_eq, hlQ_eq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [heq]
    exact Real.exp_le_one_iff.mpr (by linarith)
  rw [le_div_iff₀' (by positivity)]
  exact hmul

/- ## Section 4: Generalized Scale-`j` Ramaré Decomposition & Set-Integral Subadditivity -/

private lemma setIntegral_biUnion_le_sum {ι : Type*} (s : Finset ι) (A : ι → Set ℝ)
    (g : ℝ → ℝ) (hg_nn : ∀ t, 0 ≤ g t)
    (hAm : ∀ i ∈ s, MeasurableSet (A i))
    (hA_int : ∀ i ∈ s, IntegrableOn g (A i)) :
    ∫ t in ⋃ i ∈ s, A i, g t ≤ ∑ i ∈ s, ∫ t in A i, g t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hU : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by ext t; simp
    rw [hU, Finset.sum_insert ha]
    have hU_m : MeasurableSet (⋃ i ∈ s, A i) :=
      MeasurableSet.biUnion s.countable_toSet (fun i hi => hAm i (Finset.mem_insert_of_mem hi))
    have hU_int : IntegrableOn g (⋃ i ∈ s, A i) :=
      integrableOn_finset_iUnion.mpr fun i hi => hA_int i (Finset.mem_insert_of_mem hi)
    have hdisj : Disjoint (A a) ((⋃ i ∈ s, A i) \ A a) := disjoint_sdiff_self_right
    have hunion : A a ∪ ⋃ i ∈ s, A i = A a ∪ ((⋃ i ∈ s, A i) \ A a) := by
      ext t; simp only [Set.mem_union, Set.mem_sdiff]; tauto
    rw [hunion, setIntegral_union hdisj (hU_m.diff (hAm a (Finset.mem_insert_self a s)))
      (hA_int a (Finset.mem_insert_self a s)) (hU_int.mono_set Set.sdiff_subset)]
    have hle : ∫ t in (⋃ i ∈ s, A i) \ A a, g t ≤ ∫ t in ⋃ i ∈ s, A i, g t :=
      setIntegral_mono_set hU_int (Filter.Eventually.of_forall hg_nn)
        (Filter.Eventually.of_forall Set.sdiff_subset)
    have hih := ih (fun i hi => hAm i (Finset.mem_insert_of_mem hi))
      (fun i hi => hA_int i (Finset.mem_insert_of_mem hi))
    linarith

set_option maxHeartbeats 1200000 in
private lemma ramare_scale_j (X P₁ Q₁ T : ℝ) (hX : Real.exp 100 ≤ X)
    (hP : Real.exp 10000 ≤ P₁) (hlogQ : Real.log Q₁ ^ (480 : ℕ) ≤ P₁) (hPQ : P₁ ≤ Q₁)
    (hQX : Q₁ ≤ Real.exp (Real.sqrt (Real.log X))) (hT1 : 1 ≤ T) (hTX : T ≤ X)
    (f : ℕ → ℂ) (hfm : ∀ m n : ℕ, f (m * n) = f m * f n) (hfb : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (j : ℕ) (hj2 : 2 ≤ j) (hactj : activeScale X Q₁ j)
    (E : Set ℝ) (hEm : MeasurableSet E) (hEsub : E ⊆ Set.Ioc (-T) T)
    (hEsm : ∀ t ∈ E, smallScale P₁ Q₁ f j t) :
    let Hr : ℝ := (Hscale P₁ Q₁ j : ℝ)
    let V : Finset ℕ := Finset.Icc ⌊Hr * Real.log (Pscale P₁ Q₁ j)⌋₊ ⌊Hr * Real.log (Qscale Q₁ j)⌋₊
    let S' : Set ℕ := {m : ℕ | ∀ i : ℕ, i ≠ j → activeScale X Q₁ i →
      ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ Pscale P₁ Q₁ i ≤ q ∧ (q : ℝ) ≤ Qscale Q₁ i}
    let Pset : Finset ℕ := (Finset.Icc ⌈Pscale P₁ Q₁ j⌉₊ ⌊Qscale Q₁ j⌋₊).filter Nat.Prime
    let c : ℕ → ℂ := fun m => if m ∈ S' then f m / (((Pset.filter (fun p => p ∣ m)).card + 1 : ℕ) : ℂ) else 0
    let R : ℕ → ℝ → ℂ := fun v t =>
      ∑ m ∈ Finset.Icc ⌈X / Real.exp ((v : ℝ) / Hr)⌉₊ ⌊2 * X / Real.exp ((v : ℝ) / Hr)⌋₊,
        c m * (m : ℂ) ^ (-(1 + Complex.I * t))
    ∫ t in E, ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, (typicalSet X P₁ Q₁).indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      2 * (V.card : ℝ) * (∑ v ∈ V, Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) * (∫ t in E, ‖R v t‖ ^ 2)) +
      12800 / (j : ℝ) ^ 2 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
  intro Hr V S' Pset c R
  set Pj : ℝ := Pscale P₁ Q₁ j
  set Qj : ℝ := Qscale Q₁ j
  have hX_e : Real.exp 1 ≤ X := (Real.exp_le_exp.mpr (by norm_num)).trans hX
  have hX1 : 1 ≤ X := (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans hX_e
  have hX0 : 0 < X := by linarith
  have hP_e : Real.exp 1 ≤ P₁ := (Real.exp_le_exp.mpr (by norm_num)).trans hP
  have hP0 : 0 < P₁ := lt_of_lt_of_le (Real.exp_pos 1) hP_e
  have hQ0 : 0 < Q₁ := lt_of_lt_of_le hP0 hPQ
  have hlogP1 : 10000 ≤ Real.log P₁ := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos 10000) hP
  have hlogQ1 : 10000 ≤ Real.log Q₁ := hlogP1.trans (Real.log_le_log hP0 hPQ)
  have hlogX100 : 100 ≤ Real.log X := by
    rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hX
  have hPj_gt_Q1 : Q₁ < Pj := (Qscale_mono hP_e hPQ le_rfl (show 1 ≤ j - 1 by omega)).trans_lt
    (Qscale_lt_Pscale_succ hP_e hPQ hj2)
  have hPj_le_Qj : Pj ≤ Qj := Pscale_le_Qscale hP_e hPQ (by omega)
  have hPj0 : 0 < Pj := lt_trans hQ0 hPj_gt_Q1
  have hQj0 : 0 < Qj := lt_of_lt_of_le hPj0 hPj_le_Qj
  have hPj_ge_e : Real.exp 1 ≤ Pj := hP_e.trans (hPQ.trans hPj_gt_Q1.le)
  have hlogPj1 : 1 ≤ Real.log Pj := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hPj_ge_e
  have hlogQj1 : 1 ≤ Real.log Qj := hlogPj1.trans (Real.log_le_log hPj0 hPj_le_Qj)
  have hQj_le_X : Qj ≤ X := by
    have hsq : Real.sqrt (Real.log X) ≤ Real.log X := by
      calc Real.sqrt (Real.log X) ≤ Real.sqrt (Real.log X * Real.log X) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.log X := Real.sqrt_mul_self (by linarith)
    exact hactj.2.trans ((Real.exp_le_exp.mpr hsq).trans_eq (Real.exp_log hX0))
  -- Bounds on `Hr = Hscale P₁ Q₁ j`
  have hlogQ_rpow : 1 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlogQ_1440 : Real.log Q₁ ^ (1 / 3 : ℝ) ≤ P₁ ^ (1 / 1440 : ℝ) := by
    have h1 : (Real.log Q₁ ^ (480 : ℕ)) ^ (1 / 1440 : ℝ) ≤ P₁ ^ (1 / 1440 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hlogQ (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at h1
    norm_num at h1; exact h1
  set Hraw : ℝ := P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
  have hHraw_ge2 : 2 ≤ Hraw := by
    have h1 : P₁ ^ (119 / 1440 : ℝ) ≤ Hraw := by
      calc P₁ ^ (119 / 1440 : ℝ)
          = P₁ ^ (1 / 12 : ℝ) / P₁ ^ (1 / 1440 : ℝ) := by rw [← Real.rpow_sub hP0]; norm_num
        _ ≤ Hraw := div_le_div_of_nonneg_left (by positivity) (by positivity) hlogQ_1440
    have h2 : (2 : ℝ) ≤ P₁ ^ (119 / 1440 : ℝ) := by
      have hpow : (2 : ℝ) ^ (1440 : ℕ) ≤ P₁ ^ (119 : ℕ) := by
        calc (2 : ℝ) ^ (1440 : ℕ) ≤ ((2 : ℝ) ^ (13 : ℕ)) ^ (119 : ℕ) := by
              rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ (10000 : ℝ) ^ (119 : ℕ) := pow_le_pow_left₀ (by positivity) (by norm_num) 119
          _ ≤ P₁ ^ (119 : ℕ) := by
              refine pow_le_pow_left₀ (by positivity) ?_ 119
              have : (10000 : ℝ) ≤ Real.exp 10000 := by linarith [Real.add_one_le_exp (10000 : ℝ)]
              exact this.trans hP
      have hrp : ((2 : ℝ) ^ (1440 : ℕ)) ^ (1 / 1440 : ℝ) ≤ (P₁ ^ (119 : ℕ)) ^ (1 / 1440 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast P₁, ← Real.rpow_mul hP0.le] at hrp
      norm_num at hrp; exact hrp
    linarith
  have hHr_lo : (j : ℝ) ^ 2 * Hraw ≤ Hr := by
    have : ⌈(j : ℝ) ^ 2 * Hraw⌉₊ ≤ Hscale P₁ Q₁ j := le_max_right 1 _
    exact (Nat.le_ceil _).trans (show (⌈(j : ℝ) ^ 2 * Hraw⌉₊ : ℝ) ≤ (Hscale P₁ Q₁ j : ℝ) by exact_mod_cast this)
  have hHr_ge2 : (2 : ℝ) ≤ Hr := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      nlinarith
    nlinarith
  have hHr_pos : 0 < Hr := by linarith
  have hinvH_le : 1 / Hr ≤ (1 / (j : ℝ) ^ 2) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
    calc 1 / Hr ≤ 1 / ((j : ℝ) ^ 2 * Hraw) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hHr_lo
      _ = (1 / (j : ℝ) ^ 2) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
          simp only [Hraw]; field_simp
  have hexp_1H_le2 : Real.exp (1 / Hr) ≤ 2 := by
    have h := exp_le_one_add_two_mul (x := 1 / Hr) (by positivity)
      (by rw [div_le_iff₀ hHr_pos]; linarith)
    have h2 : 2 * (1 / Hr) ≤ 1 := by rw [mul_one_div, div_le_one hHr_pos]; linarith
    linarith
  -- Index sets and Ramaré factorization
  set I : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊
  set J : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊
  set B : ℕ → Finset ℕ := fun v =>
    (Finset.Icc ⌈Pj⌉₊ ⌊Qj⌋₊).filter
      (fun p : ℕ => p.Prime ∧ Real.exp ((v : ℝ) / Hr) ≤ (p : ℝ) ∧
        (p : ℝ) < Real.exp (((v + 1 : ℕ) : ℝ) / Hr))
  set M : ℕ → Finset ℕ := fun v =>
    Finset.Icc ⌈X / Real.exp ((v : ℝ) / Hr)⌉₊ ⌊2 * X / Real.exp ((v : ℝ) / Hr)⌋₊
  set Dj : ℕ → Finset ℕ := fun n => Pset.filter (fun p => p ∣ n)
  set ωj : ℕ → ℕ := fun n => (Dj n).card
  set F : ℝ → ℂ := fun t =>
    ∑ n ∈ I, (typicalSet X P₁ Q₁).indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))
  set Main : ℝ → ℂ := fun t => ∑ v ∈ V, primeBlock P₁ Q₁ f j v t * R v t
  have hQ_eq : ∀ v t, primeBlock P₁ Q₁ f j v t =
      ∑ p ∈ B v, f p * (p : ℂ) ^ (-(1 + Complex.I * t)) := fun v t => by
    simp only [primeBlock, B, Pj, Qj, Hr]
  have hB_part : ∀ p ∈ Pset, ∃! v, v ∈ V ∧ p ∈ B v := by
    intro p hp
    have ⟨hp_icc, hp_pr⟩ := Finset.mem_filter.mp hp
    have hp_lo : Pj ≤ (p : ℝ) := le_trans (Nat.le_ceil Pj) (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).1)
    have hp_hi : (p : ℝ) ≤ Qj := le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).2) (Nat.floor_le hQj0.le)
    have hp_pos : (0 : ℝ) < p := by linarith
    set vp := ⌊Hr * Real.log (p : ℝ)⌋₊
    have hlogp_lo : Real.log Pj ≤ Real.log (p : ℝ) := Real.log_le_log hPj0 hp_lo
    have hlogp_hi : Real.log (p : ℝ) ≤ Real.log Qj := Real.log_le_log hp_pos hp_hi
    have hvp_V : vp ∈ V := Finset.mem_Icc.mpr
      ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left hlogp_lo hHr_pos.le),
       Nat.floor_mono (mul_le_mul_of_nonneg_left hlogp_hi hHr_pos.le)⟩
    have hvp_lo : (vp : ℝ) / Hr ≤ Real.log (p : ℝ) := by
      rw [div_le_iff₀ hHr_pos]
      exact (Nat.floor_le (mul_nonneg hHr_pos.le (by linarith))).trans (by ring_nf; rfl)
    have hvp_hi : Real.log (p : ℝ) < ((vp + 1 : ℕ) : ℝ) / Hr := by
      rw [lt_div_iff₀ hHr_pos]
      have := Nat.lt_floor_add_one (Hr * Real.log (p : ℝ))
      push_cast at this ⊢; linarith
    have hvp_B : p ∈ B vp := Finset.mem_filter.mpr
      ⟨hp_icc, hp_pr,
       by rw [← Real.exp_log hp_pos]; exact Real.exp_le_exp.mpr hvp_lo,
       by rw [← Real.exp_log hp_pos]; exact Real.exp_lt_exp.mpr hvp_hi⟩
    refine ⟨vp, ⟨hvp_V, hvp_B⟩, fun v ⟨_, hvB⟩ => ?_⟩
    have ⟨_, _, hv1, hv2⟩ := Finset.mem_filter.mp hvB
    have h1 : (v : ℝ) / Hr ≤ Real.log (p : ℝ) := by
      rw [← Real.log_exp ((v : ℝ) / Hr)]; exact Real.log_le_log (Real.exp_pos _) hv1
    have h2 : Real.log (p : ℝ) < ((v + 1 : ℕ) : ℝ) / Hr := by
      rw [← Real.log_exp (((v + 1 : ℕ) : ℝ) / Hr)]; exact Real.log_lt_log hp_pos hv2
    have h1' : (v : ℝ) ≤ Hr * Real.log (p : ℝ) := by rw [div_le_iff₀ hHr_pos] at h1; linarith
    have h2' : Hr * Real.log (p : ℝ) < (v : ℝ) + 1 := by
      rw [lt_div_iff₀ hHr_pos] at h2; push_cast at h2; linarith
    exact ((Nat.floor_eq_iff (mul_nonneg hHr_pos.le (by linarith))).mpr ⟨h1', h2'⟩).symm
  have hpm_mem_J : ∀ v ∈ V, ∀ p ∈ B v, ∀ m ∈ M v, p * m ∈ J := by
    intro v _ p hp m hm
    have ⟨_, _, hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hm1 : X / Real.exp ((v : ℝ) / Hr) ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).1)
    have hm2 : (m : ℝ) ≤ 2 * X / Real.exp ((v : ℝ) / Hr) :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2) (Nat.floor_le (by positivity))
    have hlo : X ≤ ((p * m : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      calc X = Real.exp ((v : ℝ) / Hr) * (X / Real.exp ((v : ℝ) / Hr)) := by field_simp
        _ ≤ (p : ℝ) * (m : ℝ) := mul_le_mul hp1 hm1 (by positivity) (by linarith [Real.exp_pos ((v : ℝ) / Hr)])
    have hhi : ((p * m : ℕ) : ℝ) ≤ 4 * X := by
      rw [Nat.cast_mul]
      have hexp_eq : Real.exp (((v + 1 : ℕ) : ℝ) / Hr) = Real.exp ((v : ℝ) / Hr) * Real.exp (1 / Hr) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      calc (p : ℝ) * (m : ℝ)
          ≤ Real.exp (((v + 1 : ℕ) : ℝ) / Hr) * (2 * X / Real.exp ((v : ℝ) / Hr)) :=
            mul_le_mul hp2.le hm2 (Nat.cast_nonneg m) (Real.exp_pos _).le
        _ = 2 * X * Real.exp (1 / Hr) := by rw [hexp_eq]; field_simp
        _ ≤ 2 * X * 2 := mul_le_mul_of_nonneg_left hexp_1H_le2 (by linarith)
        _ = 4 * X := by ring
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, Nat.le_floor hhi⟩
  set coeffMain : ℕ → ℂ := fun n =>
    ∑ v ∈ V, ∑ p ∈ B v, if p ∣ n ∧ n / p ∈ M v then f p * c (n / p) else 0
  set e : ℕ → ℂ := fun n =>
    (if n ∈ I then (typicalSet X P₁ Q₁).indicator f n else 0) - coeffMain n
  have hMain_eq : ∀ t : ℝ, Main t = ∑ n ∈ J, coeffMain n * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
    intro t
    have h1 : Main t =
        ∑ v ∈ V, ∑ p ∈ B v, ∑ m ∈ M v,
          (f p * c m) * ((p * m : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
      simp only [Main, hQ_eq, R]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    rw [h1]; symm
    simp only [coeffMain]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.1.pos
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun n _ => n / p) ?_ ?_ ?_ ?_
    · intro n hn; exact (Finset.mem_filter.mp hn).2.2
    · intro n₁ hn₁ n₂ hn₂ hdiv
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2.1,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2.1, hdiv]
    · intro m hm
      refine ⟨p * m, Finset.mem_filter.mpr ⟨hpm_mem_J v hv p hp m hm, dvd_mul_right p m, ?_⟩,
        Nat.mul_div_cancel_left m hp_pos⟩
      simpa [Nat.mul_div_cancel_left m hp_pos] using hm
    · intro n hn
      have hd : p ∣ n := (Finset.mem_filter.mp hn).2.1
      congr 2; exact_mod_cast (Nat.mul_div_cancel' hd).symm
  have hI_sub_J : I ⊆ J := Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith))
  have hF_sub_Main : ∀ t : ℝ, F t - Main t = ∑ n ∈ J, e n * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
    intro t
    have hF_J : F t = ∑ n ∈ J, (if n ∈ I then (typicalSet X P₁ Q₁).indicator f n else 0) *
        (n : ℂ) ^ (-(1 + Complex.I * t)) := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter, show J.filter (· ∈ I) = I by
        ext n; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hI_sub_J h]
    rw [hF_J, hMain_eq t, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by simp only [e]; ring
  have hcoeffMain_eq : ∀ n : ℕ, coeffMain n =
      f n * ((∑ p ∈ Dj n, if n / p ∈ M ⌊Hr * Real.log (p : ℝ)⌋₊ ∧ n / p ∈ S' then
        (1 : ℝ) / ((ωj (n / p) + 1 : ℕ) : ℝ) else 0 : ℝ) : ℂ) := by
    intro n
    have hrew1 : coeffMain n =
        ∑ p ∈ Pset, ∑ v ∈ V, if p ∈ B v ∧ p ∣ n ∧ n / p ∈ M v then f p * c (n / p) else 0 := by
      simp only [coeffMain]
      have hswap : ∀ v ∈ V, ∑ p ∈ B v, (if p ∣ n ∧ n / p ∈ M v then f p * c (n / p) else 0) =
          ∑ p ∈ Pset, if p ∈ B v ∧ p ∣ n ∧ n / p ∈ M v then f p * c (n / p) else 0 := by
        intro v _
        have hsub : B v ⊆ Pset := fun p hp =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
        calc ∑ p ∈ B v, (if p ∣ n ∧ n / p ∈ M v then f p * c (n / p) else 0)
            = ∑ p ∈ B v, (if p ∈ B v ∧ p ∣ n ∧ n / p ∈ M v then f p * c (n / p) else 0) :=
              Finset.sum_congr rfl fun p hp => by simp only [hp, true_and]
          _ = ∑ p ∈ Pset, (if p ∈ B v ∧ p ∣ n ∧ n / p ∈ M v then f p * c (n / p) else 0) :=
              Finset.sum_subset hsub fun p _ hp => by simp only [hp, false_and, ↓reduceIte]
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    rw [hrew1]
    have hinner : ∀ p ∈ Pset,
        ∑ v ∈ V, (if p ∈ B v ∧ p ∣ n ∧ n / p ∈ M v then f p * c (n / p) else 0) =
        if p ∣ n then f n * (if n / p ∈ M ⌊Hr * Real.log (p : ℝ)⌋₊ ∧ n / p ∈ S' then
          ((1 : ℝ) / ((ωj (n / p) + 1 : ℕ) : ℝ) : ℂ) else 0) else 0 := by
      intro p hp
      obtain ⟨vp, ⟨hvpV, hvpB⟩, huniq⟩ := hB_part p hp
      have hvp_eq : vp = ⌊Hr * Real.log (p : ℝ)⌋₊ := by
        have ⟨_, _, hv1, hv2⟩ := Finset.mem_filter.mp hvpB
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
        have h1 : (vp : ℝ) ≤ Hr * Real.log (p : ℝ) := by
          have := Real.log_le_log (Real.exp_pos _) hv1; rw [Real.log_exp, div_le_iff₀ hHr_pos] at this; linarith
        have h2 : Hr * Real.log (p : ℝ) < (vp : ℝ) + 1 := by
          have := Real.log_lt_log hp_pos hv2; rw [Real.log_exp, lt_div_iff₀ hHr_pos] at this; push_cast at this; linarith
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
        exact ((Nat.floor_eq_iff (mul_nonneg hHr_pos.le (Real.log_nonneg hp1))).mpr ⟨h1, h2⟩).symm
      have hsum_single : ∑ v ∈ V, (if p ∈ B v ∧ p ∣ n ∧ n / p ∈ M v then f p * c (n / p) else 0) =
          if p ∣ n ∧ n / p ∈ M vp then f p * c (n / p) else 0 := by
        rw [Finset.sum_eq_single vp]
        · simp [hvpB]
        · intro v hv hne
          have : p ∉ B v := fun hb => hne (huniq v ⟨hv, hb⟩)
          simp [this]
        · intro h; exact absurd hvpV h
      rw [hsum_single, hvp_eq]
      by_cases hd : p ∣ n
      · have hfn : f p * f (n / p) = f n := by rw [← hfm, Nat.mul_div_cancel' hd]
        by_cases hM : n / p ∈ M ⌊Hr * Real.log (p : ℝ)⌋₊
        · by_cases hS : n / p ∈ S'
          · simp only [hd, hM, hS, and_self, ↓reduceIte, c, ωj, Dj, mul_div_assoc', ← hfn]; push_cast; ring
          · simp [hd, hM, hS, c]
        · simp [hd, hM]
      · simp [hd]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, show Pset.filter (fun p => p ∣ n) = Dj n from rfl]
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  have he_norm : ∀ n : ℕ, ‖e n‖ ≤ 1 := by
    intro n
    have hcm_norm : ‖coeffMain n‖ ≤ 1 := by
      rw [hcoeffMain_eq n, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsum_nn : 0 ≤ ∑ p ∈ Dj n,
          (if n / p ∈ M ⌊Hr * Real.log (p : ℝ)⌋₊ ∧ n / p ∈ S' then
            (1 : ℝ) / ((ωj (n / p) + 1 : ℕ) : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hsum_le1 : ∑ p ∈ Dj n,
          (if n / p ∈ M ⌊Hr * Real.log (p : ℝ)⌋₊ ∧ n / p ∈ S' then
            (1 : ℝ) / ((ωj (n / p) + 1 : ℕ) : ℝ) else 0) ≤ 1 := by
        by_cases hD : Dj n = ∅
        · simp [hD]
        · have hne : (Dj n).Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
          by_cases hsq : ∃ p ∈ Dj n, p ^ 2 ∣ n
          · -- Even with a square factor, `ωj (n / p) = ωj n` for `p^2 ∣ n` and `≥ ωj n - 1` for other `p`
            calc ∑ p ∈ Dj n, _
                ≤ ∑ _p ∈ Dj n, (1 : ℝ) / ((Dj n).card : ℝ) := by
                  refine Finset.sum_le_sum fun p hp => ?_
                  split_ifs
                  · have ⟨hpP, hpd⟩ := Finset.mem_filter.mp hp
                    have hpr : p.Prime := (Finset.mem_filter.mp hpP).2
                    have hcard_le : (Dj n).card ≤ ωj (n / p) + 1 := by
                      have hsub : (Dj n).erase p ⊆ Dj (n / p) := by
                        intro q hq
                        have ⟨hqne, hqD⟩ := Finset.mem_erase.mp hq
                        have ⟨hqP, hqd⟩ := Finset.mem_filter.mp hqD
                        have hqpr : q.Prime := (Finset.mem_filter.mp hqP).2
                        refine Finset.mem_filter.mpr ⟨hqP, ?_⟩
                        have h1 : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hpd]
                        rcases hqpr.dvd_mul.mp h1 with hqp | hqm
                        · exact absurd ((Nat.prime_dvd_prime_iff_eq hqpr hpr).mp hqp) hqne
                        · exact hqm
                      have hc1 := Finset.card_le_card hsub
                      have hc2 := Finset.card_erase_of_mem hp
                      have hpos := hne.card_pos
                      dsimp only [ωj]
                      omega
                    exact div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hne.card_pos)
                      (by exact_mod_cast hcard_le)
                  · positivity
              _ = 1 := by simp [hne.card_pos.ne']
          · push Not at hsq
            calc ∑ p ∈ Dj n, _
                ≤ ∑ _p ∈ Dj n, (1 : ℝ) / ((Dj n).card : ℝ) := by
                  refine Finset.sum_le_sum fun p hp => ?_
                  split_ifs
                  · have ⟨hpP, hpd⟩ := Finset.mem_filter.mp hp
                    have hpr : p.Prime := (Finset.mem_filter.mp hpP).2
                    have hcard_le : (Dj n).card ≤ ωj (n / p) + 1 := by
                      have hsub : (Dj n).erase p ⊆ Dj (n / p) := by
                        intro q hq
                        have ⟨hqne, hqD⟩ := Finset.mem_erase.mp hq
                        have ⟨hqP, hqd⟩ := Finset.mem_filter.mp hqD
                        have hqpr : q.Prime := (Finset.mem_filter.mp hqP).2
                        refine Finset.mem_filter.mpr ⟨hqP, ?_⟩
                        have h1 : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hpd]
                        rcases hqpr.dvd_mul.mp h1 with hqp | hqm
                        · exact absurd ((Nat.prime_dvd_prime_iff_eq hqpr hpr).mp hqp) hqne
                        · exact hqm
                      have hc1 := Finset.card_le_card hsub
                      have hc2 := Finset.card_erase_of_mem hp
                      have hpos := hne.card_pos
                      dsimp only [ωj]
                      omega
                    exact div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hne.card_pos)
                      (by exact_mod_cast hcard_le)
                  · positivity
              _ = 1 := by simp [hne.card_pos.ne']
      rw [abs_of_nonneg hsum_nn]
      nlinarith [hfb n, norm_nonneg (f n)]
    by_cases hcond : n ∈ I ∧ n ∈ typicalSet X P₁ Q₁
    · obtain ⟨hnI, hnS⟩ := hcond
      simp only [e, hnI, ↓reduceIte, Set.indicator_of_mem hnS, hcoeffMain_eq n]
      set s_val : ℝ := ∑ p ∈ Dj n,
          (if n / p ∈ M ⌊Hr * Real.log (p : ℝ)⌋₊ ∧ n / p ∈ S' then
            (1 : ℝ) / ((ωj (n / p) + 1 : ℕ) : ℝ) else 0)
      have hrew : f n - f n * (s_val : ℂ) = f n * ((1 - s_val : ℝ) : ℂ) := by
        push_cast; ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsum_nn : 0 ≤ s_val :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hsum_le1 : s_val ≤ 1 := by
        by_cases hD : Dj n = ∅
        · simp [s_val, hD]
        · have hne : (Dj n).Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
          calc s_val
              ≤ ∑ _p ∈ Dj n, (1 : ℝ) / ((Dj n).card : ℝ) := by
                refine Finset.sum_le_sum fun p hp => ?_
                split_ifs
                · have ⟨hpP, hpd⟩ := Finset.mem_filter.mp hp
                  have hpr : p.Prime := (Finset.mem_filter.mp hpP).2
                  have hcard_le : (Dj n).card ≤ ωj (n / p) + 1 := by
                    have hsub : (Dj n).erase p ⊆ Dj (n / p) := by
                      intro q hq
                      have ⟨hqne, hqD⟩ := Finset.mem_erase.mp hq
                      have ⟨hqP, hqd⟩ := Finset.mem_filter.mp hqD
                      have hqpr : q.Prime := (Finset.mem_filter.mp hqP).2
                      refine Finset.mem_filter.mpr ⟨hqP, ?_⟩
                      have h1 : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hpd]
                      rcases hqpr.dvd_mul.mp h1 with hqp | hqm
                      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqpr hpr).mp hqp) hqne
                      · exact hqm
                    have hc1 := Finset.card_le_card hsub
                    have hc2 := Finset.card_erase_of_mem hp
                    have hpos := hne.card_pos
                    dsimp only [ωj]
                    omega
                  exact div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hne.card_pos)
                    (by exact_mod_cast hcard_le)
                · positivity
            _ = 1 := by simp [hne.card_pos.ne']
      rw [abs_of_nonneg (by linarith)]
      nlinarith [hfb n, norm_nonneg (f n)]
    · have hind : (if n ∈ I then (typicalSet X P₁ Q₁).indicator f n else 0) = 0 := by
        split_ifs with hI
        · have hnotS : n ∉ typicalSet X P₁ Q₁ := fun hS => hcond ⟨hI, hS⟩
          exact Set.indicator_of_notMem hnotS _
        · rfl
      simp only [e, hind, zero_sub, norm_neg]
      exact hcm_norm
  have he_zero : ∀ n ∈ J, X * Real.exp (1 / Hr) < (n : ℝ) → (n : ℝ) ≤ 2 * X →
      (∀ p ∈ Pset, ¬ (p ^ 2 ∣ n)) → e n = 0 := by
    intro n hnJ hn_lo hn_hi hsqfree
    have hn_I : n ∈ I := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnJ).1, Nat.le_floor hn_hi⟩
    have hn_geX : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn_I).1)
    by_cases hD : Dj n = ∅
    · have hnotS : n ∉ typicalSet X P₁ Q₁ := by
        intro hS
        obtain ⟨p, hpr, hd, hp1, hp2⟩ := hS.2.2 j hactj
        have hpD : p ∈ Dj n := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hp1, Nat.le_floor hp2⟩, hpr⟩, hd⟩
        rw [hD] at hpD; exact Finset.notMem_empty p hpD
      simp only [e, hcoeffMain_eq n, hn_I, ↓reduceIte, Set.indicator_of_notMem hnotS,
        hD, Finset.sum_empty, Complex.ofReal_zero, mul_zero, sub_self]
    · have hD_ne : (Dj n).Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
      have hcard_pos : (0 : ℝ) < ((Dj n).card : ℝ) := by exact_mod_cast hD_ne.card_pos
      have hS_iff : n ∈ typicalSet X P₁ Q₁ ↔ n ∈ S' := by
        constructor
        · intro hS i _ hact; exact hS.2.2 i hact
        · intro hS'
          refine ⟨hn_geX, hn_hi, fun i hact => ?_⟩
          by_cases hij : i = j
          · subst hij
            obtain ⟨p, hpD⟩ := hD_ne
            have ⟨hpP, hd⟩ := Finset.mem_filter.mp hpD
            have ⟨hp_icc, hpr⟩ := Finset.mem_filter.mp hpP
            exact ⟨p, hpr, hd,
              le_trans (Nat.le_ceil Pj) (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).1),
              le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).2) (Nat.floor_le hQj0.le)⟩
          · exact hS' i hij hact
      have hterm_eq : ∀ p ∈ Dj n,
          (if n / p ∈ M ⌊Hr * Real.log (p : ℝ)⌋₊ ∧ n / p ∈ S' then
            (1 : ℝ) / ((ωj (n / p) + 1 : ℕ) : ℝ) else 0) =
          if n ∈ S' then (1 : ℝ) / ((Dj n).card : ℝ) else 0 := by
        intro p hp
        have ⟨hpP, hpd⟩ := Finset.mem_filter.mp hp
        have ⟨hp_icc, hpr⟩ := Finset.mem_filter.mp hpP
        have hp_lo : Pj ≤ (p : ℝ) := le_trans (Nat.le_ceil Pj) (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).1)
        have hp_hi : (p : ℝ) ≤ Qj := le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).2) (Nat.floor_le hQj0.le)
        have hp_pos : (0 : ℝ) < p := by linarith
        set vp := ⌊Hr * Real.log (p : ℝ)⌋₊
        have hvp_lo : Real.exp ((vp : ℝ) / Hr) ≤ (p : ℝ) := by
          rw [← Real.exp_log hp_pos]; refine Real.exp_le_exp.mpr ?_
          rw [div_le_iff₀ hHr_pos]
          exact (Nat.floor_le (mul_nonneg hHr_pos.le (by linarith [Real.log_le_log hPj0 hp_lo]))).trans
            (by ring_nf; rfl)
        have hvp_hi : (p : ℝ) < Real.exp (((vp + 1 : ℕ) : ℝ) / Hr) := by
          rw [← Real.exp_log hp_pos]; refine Real.exp_lt_exp.mpr ?_
          rw [lt_div_iff₀ hHr_pos]
          have := Nat.lt_floor_add_one (Hr * Real.log (p : ℝ))
          push_cast at this ⊢; linarith
        have hnp_M : n / p ∈ M vp := by
          have hcast : ((n / p : ℕ) : ℝ) = (n : ℝ) / (p : ℝ) := Nat.cast_div hpd hp_pos.ne'
          refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩
          · rw [hcast, le_div_iff₀ hp_pos]
            have hexp_eq : Real.exp (((vp + 1 : ℕ) : ℝ) / Hr) =
                Real.exp ((vp : ℝ) / Hr) * Real.exp (1 / Hr) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            calc X / Real.exp ((vp : ℝ) / Hr) * (p : ℝ)
                ≤ X / Real.exp ((vp : ℝ) / Hr) * Real.exp (((vp + 1 : ℕ) : ℝ) / Hr) :=
                  mul_le_mul_of_nonneg_left hvp_hi.le (by positivity)
              _ = X * Real.exp (1 / Hr) := by rw [hexp_eq]; field_simp
              _ ≤ (n : ℝ) := hn_lo.le
          · rw [hcast, div_le_iff₀ hp_pos]
            calc (n : ℝ) ≤ 2 * X := hn_hi
              _ = 2 * X / Real.exp ((vp : ℝ) / Hr) * Real.exp ((vp : ℝ) / Hr) := by field_simp
              _ ≤ 2 * X / Real.exp ((vp : ℝ) / Hr) * (p : ℝ) :=
                  mul_le_mul_of_nonneg_left hvp_lo (by positivity)
        have hnp_S' : n / p ∈ S' ↔ n ∈ S' := by
          constructor
          · intro h i hij hact
            obtain ⟨q, hqpr, hqd, hq1, hq2⟩ := h i hij hact
            exact ⟨q, hqpr, dvd_trans hqd (Nat.div_dvd_of_dvd hpd), hq1, hq2⟩
          · intro h i hij hact
            obtain ⟨q, hqpr, hqd, hq1, hq2⟩ := h i hij hact
            have hqne : q ≠ p := fun heq => by
              subst heq
              exact scale_disjoint hP_e hPQ hact.1 (by omega) hij hq1 hq2 hp_lo hp_hi
            have hqdiv : q ∣ n / p := by
              have h1 : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hpd]
              rcases hqpr.dvd_mul.mp h1 with hqp | hqm
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hqpr hpr).mp hqp) hqne
              · exact hqm
            exact ⟨q, hqpr, hqdiv, hq1, hq2⟩
        have hnot_p_div : ¬ (p ∣ n / p) := by
          intro hdiv
          apply hsqfree p hpP
          obtain ⟨k, hk⟩ := hdiv
          refine ⟨k, ?_⟩
          have hmul := Nat.mul_div_cancel' hpd
          rw [hk] at hmul
          linarith [show p ^ 2 * k = p * (p * k) by ring]
        have hD_eq : Dj (n / p) = (Dj n).erase p := by
          ext q; simp only [Finset.mem_erase, Finset.mem_filter, Dj]
          constructor
          · rintro ⟨hqP, hqd⟩
            exact ⟨fun heq => hnot_p_div (heq ▸ hqd), hqP, dvd_trans hqd (Nat.div_dvd_of_dvd hpd)⟩
          · rintro ⟨hne, hqP, hqd⟩
            refine ⟨hqP, ?_⟩
            have hqpr : q.Prime := (Finset.mem_filter.mp hqP).2
            have h1 : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hpd]
            rcases hqpr.dvd_mul.mp h1 with hqp | hqm
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hqpr hpr).mp hqp) hne
            · exact hqm
        have hω : ωj (n / p) + 1 = (Dj n).card := by
          simp only [ωj, hD_eq, Finset.card_erase_of_mem hp]
          have := hD_ne.card_pos; omega
        simp only [hnp_M, true_and, hnp_S', hω]
      simp only [e, hcoeffMain_eq n, hn_I, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
      by_cases hS' : n ∈ S'
      · simp only [hS', ↓reduceIte, Set.indicator_of_mem (hS_iff.mpr hS')]
        rw [mul_one_div_cancel (ne_of_gt hcard_pos), Complex.ofReal_one, mul_one, sub_self]
      · simp [hS', Set.indicator_of_notMem (fun h => hS' (hS_iff.mp h))]
  -- Bound `∑ n ∈ J, ‖e n‖^2`
  have he_l2 : (1 / X) * ∑ n ∈ J, ‖e n‖ ^ 2 ≤
      20 / (j : ℝ) ^ 2 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
    set bdry1 : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊X * Real.exp (1 / Hr)⌋₊
    set bdry2' : Finset ℕ := Finset.Icc ⌈2 * X⌉₊ ⌊2 * X * Real.exp (1 / Hr)⌋₊
    set sqSet : Finset ℕ := Pset.biUnion (fun p =>
      (Finset.Icc 1 ⌊4 * X / (p : ℝ) ^ 2⌋₊).image (fun k => p ^ 2 * k))
    have he_supp : ∀ n ∈ J, n ∉ (bdry1 ∪ bdry2' ∪ sqSet) → e n = 0 := by
      intro n hnJ hnot
      simp only [Finset.mem_union, not_or] at hnot
      obtain ⟨⟨hnot1, hnot2⟩, hnotSq⟩ := hnot
      have hn_geX : ⌈X⌉₊ ≤ n := (Finset.mem_Icc.mp hnJ).1
      by_cases hgt : 2 * X * Real.exp (1 / Hr) < (n : ℝ)
      · have hnotI : n ∉ I := by
          intro hI
          have h1 : (n : ℝ) ≤ 2 * X := le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by linarith))
          nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 1 / Hr)]
        have hcm : coeffMain n = 0 := Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun p hp => by
          split_ifs with hcond
          · exfalso
            obtain ⟨hd, hM⟩ := hcond
            have ⟨_, _, _, hp2⟩ := Finset.mem_filter.mp hp
            have hm2 : ((n / p : ℕ) : ℝ) ≤ 2 * X / Real.exp ((v : ℝ) / Hr) :=
              le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hM).2) (Nat.floor_le (by positivity))
            have hcast : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := by
              rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
            have hexp_eq : Real.exp (((v + 1 : ℕ) : ℝ) / Hr) =
                Real.exp ((v : ℝ) / Hr) * Real.exp (1 / Hr) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            have hle : (n : ℝ) ≤ 2 * X * Real.exp (1 / Hr) := by
              calc (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := hcast
                _ ≤ Real.exp (((v + 1 : ℕ) : ℝ) / Hr) * (2 * X / Real.exp ((v : ℝ) / Hr)) :=
                    mul_le_mul hp2.le hm2 (Nat.cast_nonneg _) (Real.exp_pos _).le
                _ = 2 * X * Real.exp (1 / Hr) := by rw [hexp_eq]; field_simp
            linarith
          · rfl
        simp [e, hnotI, hcm]
      · push Not at hgt
        have hn_lo : X * Real.exp (1 / Hr) < (n : ℝ) := by
          by_contra hle; push Not at hle
          exact hnot1 (Finset.mem_Icc.mpr ⟨hn_geX, Nat.le_floor hle⟩)
        have hn_hi : (n : ℝ) ≤ 2 * X := by
          by_contra hgt2; push Not at hgt2
          exact hnot2 (Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hgt2.le, Nat.le_floor hgt⟩)
        refine he_zero n hnJ hn_lo hn_hi fun p hpP hdiv => hnotSq ?_
        obtain ⟨k, hk⟩ := hdiv
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          rw [this, mul_zero] at hk
          have : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr hn_geX)
          rw [hk, Nat.cast_zero] at this; linarith
        have hk_le : k ≤ ⌊4 * X / (p : ℝ) ^ 2⌋₊ := by
          refine Nat.le_floor ?_
          rw [le_div_iff₀ (by have : 0 < p := (Finset.mem_filter.mp hpP).2.pos; positivity)]
          have : ((p ^ 2 * k : ℕ) : ℝ) ≤ 4 * X := by
            rw [← hk]
            exact le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hnJ).2) (Nat.floor_le (by linarith))
          push_cast at this; linarith
        exact Finset.mem_biUnion.mpr ⟨p, hpP,
          Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hk.symm⟩⟩
    have hsum_le : ∑ n ∈ J, ‖e n‖ ^ 2 ≤ (bdry1.card : ℝ) + (bdry2'.card : ℝ) + (sqSet.card : ℝ) := by
      calc ∑ n ∈ J, ‖e n‖ ^ 2
          = ∑ n ∈ J.filter (fun n => n ∈ bdry1 ∪ bdry2' ∪ sqSet), ‖e n‖ ^ 2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n hn => by
              by_cases h : n ∈ bdry1 ∪ bdry2' ∪ sqSet
              · rw [if_pos h]
              · rw [if_neg h, he_supp n hn h, norm_zero, zero_pow two_ne_zero]
        _ ≤ ∑ _n ∈ J.filter (fun n => n ∈ bdry1 ∪ bdry2' ∪ sqSet), (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => by nlinarith [he_norm n, norm_nonneg (e n)]
        _ = ((J.filter (fun n => n ∈ bdry1 ∪ bdry2' ∪ sqSet)).card : ℝ) := by simp
        _ ≤ ((bdry1 ∪ bdry2' ∪ sqSet).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun _ hn => (Finset.mem_filter.mp hn).2)
        _ ≤ (bdry1.card : ℝ) + (bdry2'.card : ℝ) + (sqSet.card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hexp_bd : Real.exp (1 / Hr) ≤ 1 + 2 / Hr := by
      have := exp_le_one_add_two_mul (x := 1 / Hr) (by positivity) (by rw [div_le_iff₀ hHr_pos]; linarith)
      linarith [show 2 * (1 / Hr) = 2 / Hr by ring]
    have hbdry1 : (bdry1.card : ℝ) ≤ 2 * X / Hr + 2 := by
      rcases le_or_gt ⌈X⌉₊ ⌊X * Real.exp (1 / Hr)⌋₊ with hle | hgt
      · have : (bdry1.card : ℝ) = (⌊X * Real.exp (1 / Hr)⌋₊ : ℝ) - (⌈X⌉₊ : ℝ) + 1 := by
          rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
        have h3 : X * Real.exp (1 / Hr) ≤ X * (1 + 2 / Hr) := mul_le_mul_of_nonneg_left hexp_bd hX0.le
        linarith [Nat.floor_le (show 0 ≤ X * Real.exp (1 / Hr) by positivity), Nat.le_ceil X,
          show X * (1 + 2 / Hr) - X = 2 * X / Hr by ring]
      · simp [bdry1, Finset.Icc_eq_empty (not_le_of_gt hgt)]; positivity
    have hbdry2 : (bdry2'.card : ℝ) ≤ 4 * X / Hr + 2 := by
      rcases le_or_gt ⌈2 * X⌉₊ ⌊2 * X * Real.exp (1 / Hr)⌋₊ with hle | hgt
      · have : (bdry2'.card : ℝ) = (⌊2 * X * Real.exp (1 / Hr)⌋₊ : ℝ) - (⌈2 * X⌉₊ : ℝ) + 1 := by
          rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
        have h3 : 2 * X * Real.exp (1 / Hr) ≤ 2 * X * (1 + 2 / Hr) := mul_le_mul_of_nonneg_left hexp_bd (by linarith)
        linarith [Nat.floor_le (show 0 ≤ 2 * X * Real.exp (1 / Hr) by positivity), Nat.le_ceil (2 * X),
          show 2 * X * (1 + 2 / Hr) - 2 * X = 4 * X / Hr by ring]
      · simp [bdry2', Finset.Icc_eq_empty (not_le_of_gt hgt)]; positivity
    have hsq : (sqSet.card : ℝ) ≤ 8 * X / Pj := by
      have h1 : (sqSet.card : ℝ) ≤ ∑ p ∈ Pset, (4 * X / (p : ℝ) ^ 2) := by
        have hle : sqSet.card ≤ ∑ p ∈ Pset, ⌊4 * X / (p : ℝ) ^ 2⌋₊ :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp [Nat.card_Icc]))
        exact (by exact_mod_cast hle : (sqSet.card : ℝ) ≤ _).trans
          (Finset.sum_le_sum fun _ _ => Nat.floor_le (by positivity))
      have h2 : ∑ p ∈ Pset, (4 * X / (p : ℝ) ^ 2) ≤
          4 * X * ∑ k ∈ Finset.Icc ⌈Pj⌉₊ ⌊Qj⌋₊, (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        simp_rw [show ∀ k : ℕ, 4 * X * ((1 : ℝ) / (k : ℝ) ^ 2) = 4 * X / (k : ℝ) ^ 2 by intro k; ring]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      have hceil_ge2 : 2 ≤ ⌈Pj⌉₊ := by
        exact_mod_cast (show (2 : ℝ) ≤ (⌈Pj⌉₊ : ℝ) by linarith [Real.add_one_le_exp (1 : ℝ), Nat.le_ceil Pj])
      have htel := sum_inv_sq_Icc_le ⌈Pj⌉₊ ⌊Qj⌋₊ hceil_ge2
      have hinv : 1 / ((⌈Pj⌉₊ - 1 : ℕ) : ℝ) ≤ 2 / Pj := by
        have hPj2 : 2 ≤ Pj := by linarith [Real.add_one_le_exp (1 : ℝ), hPj_ge_e]
        rw [Nat.cast_sub (by omega), Nat.cast_one, div_le_div_iff₀ (by linarith [Nat.le_ceil Pj]) hPj0]
        linarith [Nat.le_ceil Pj]
      calc (sqSet.card : ℝ)
          ≤ 4 * X * ∑ k ∈ Finset.Icc ⌈Pj⌉₊ ⌊Qj⌋₊, (1 : ℝ) / (k : ℝ) ^ 2 := h1.trans h2
        _ ≤ 4 * X * (1 / ((⌈Pj⌉₊ - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left htel (by linarith)
        _ ≤ 4 * X * (2 / Pj) := mul_le_mul_of_nonneg_left hinv (by linarith)
        _ = 8 * X / Pj := by ring
    -- Compare `4 / X` and `8 / Pj` against `1 / (j^2 * P₁^{1/12})`
    have hj2_P1_le_Pj : (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) ≤ Pj := by
      have hj1 : j ≠ 1 := by omega
      simp only [Pj, Pscale, hj1, ↓reduceIte]
      have hlogPj : Real.log ((j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ)) ≤
          (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hP0]
        push_cast
        have hjr : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        have hlj : Real.log (j : ℝ) ≤ (j : ℝ) := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < j by linarith); linarith
        have hjpow : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ (4 * j) := pow_le_pow_right₀ (by linarith) (by omega)
        have hq1 : (1 : ℝ) ≤ Real.log Q₁ ^ (j - 1) := one_le_pow₀ (by linarith)
        have hlj_nn : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by linarith)
        have h1 : 2 * Real.log (j : ℝ) ≤ 2 * (j : ℝ) ^ 2 := by nlinarith
        have h2 : 2 * (j : ℝ) ^ 2 + (1 / 12 : ℝ) * Real.log P₁ ≤
            (j : ℝ) ^ 2 * Real.log P₁ := by
          have hj2_nn : (0 : ℝ) ≤ (j : ℝ) ^ 2 := sq_nonneg _
          have hj2_ge1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
          nlinarith [hlogP1]
        calc 2 * Real.log (j : ℝ) + (1 / 12 : ℝ) * Real.log P₁
            ≤ (j : ℝ) ^ 2 * Real.log P₁ := by linarith
          _ ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by
              refine mul_le_mul_of_nonneg_right ?_ (by linarith)
              exact hjpow.trans (le_mul_of_one_le_right (by positivity) hq1)
      exact (Real.exp_le_exp.mpr hlogPj).trans_eq' (Real.exp_log (by positivity))
    have h4X : 4 / X ≤ 4 / ((j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (hj2_P1_le_Pj.trans (hPj_le_Qj.trans hQj_le_X))
    have h8P : 8 / Pj ≤ 8 / ((j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hj2_P1_le_Pj
    have h6H : 6 / Hr ≤ 6 / (j : ℝ) ^ 2 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hinvH_le (show (0 : ℝ) ≤ 6 by norm_num)
      linarith [show 6 / Hr = 6 * (1 / Hr) by ring,
        show 6 * (1 / (j : ℝ) ^ 2 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) =
          6 / (j : ℝ) ^ 2 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) by ring]
    have hdom : 1 / ((j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ)) ≤
        1 / (j : ℝ) ^ 2 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
      rw [show 1 / ((j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ)) = 1 / (j : ℝ) ^ 2 * (1 / P₁ ^ (1 / 12 : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogQ_rpow (by positivity)) (by positivity)
    calc (1 / X) * ∑ n ∈ J, ‖e n‖ ^ 2
        ≤ (1 / X) * ((2 * X / Hr + 2) + (4 * X / Hr + 2) + 8 * X / Pj) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans (by linarith)) (by positivity)
      _ = 6 / Hr + 4 / X + 8 / Pj := by field_simp; ring
      _ ≤ 6 / (j : ℝ) ^ 2 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) +
          12 * (1 / ((j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ))) := by
          linarith [show 4 / ((j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ)) + 8 / ((j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ)) =
            12 * (1 / ((j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ))) by ring]
      _ ≤ 20 / (j : ℝ) ^ 2 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
          have : 0 ≤ 1 / (j : ℝ) ^ 2 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by positivity
          linarith [show 6 / (j : ℝ) ^ 2 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) =
            6 * (1 / (j : ℝ) ^ 2 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) by ring,
            show 20 / (j : ℝ) ^ 2 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) =
            20 * (1 / (j : ℝ) ^ 2 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) by ring]
  -- Bound error integral using `mvt_dirpoly_l2` (constant 320)
  have hE_int : ∫ t in E, ‖F t - Main t‖ ^ 2 ≤
      6400 / (j : ℝ) ^ 2 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
    have hJ_pos : ∀ n ∈ J, 0 < n := fun n hn => by
      have : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
      exact_mod_cast (show (0 : ℝ) < n by linarith)
    have hsub : ∫ t in E, ‖F t - Main t‖ ^ 2 ≤
        ∫ t in (-T)..T, ‖∑ n ∈ J, e n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      rw [setIntegral_congr_fun hEm (fun t _ => by rw [hF_sub_Main t])]
      exact setIntegral_mono_set ((dirpoly_cont J e hJ_pos).norm.pow 2).integrableOn_Ioc
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hEsub)
    have hmvt := mvt_dirpoly_l2 X T hX1 (by linarith) e
    have hfac : T / X + 1 ≤ T / (X / Q₁) + 1 := by
      linarith [div_le_div_of_nonneg_left (show 0 ≤ T by linarith) (by positivity)
        (div_le_self hX0.le (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Q₁))]
    calc ∫ t in E, ‖F t - Main t‖ ^ 2
        ≤ 320 * (T / X + 1) * ((1 / X) * ∑ n ∈ J, ‖e n‖ ^ 2) := hsub.trans hmvt
      _ ≤ 320 * (T / (X / Q₁) + 1) *
            (20 / (j : ℝ) ^ 2 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfac (by norm_num)) he_l2 (by positivity) (by positivity)
      _ = 6400 / (j : ℝ) ^ 2 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
          ring
  -- Bound main term pointwise via Cauchy-Schwarz and `smallScale`
  have hMain_pt : ∀ t ∈ E, ‖Main t‖ ^ 2 ≤
      (V.card : ℝ) * ∑ v ∈ V, Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) * ‖R v t‖ ^ 2 := by
    intro t htE
    have hcs : ‖Main t‖ ^ 2 ≤ (V.card : ℝ) * ∑ v ∈ V, ‖primeBlock P₁ Q₁ f j v t * R v t‖ ^ 2 := by
      have h1 := norm_sum_le V (fun v => primeBlock P₁ Q₁ f j v t * R v t)
      have h2 := sq_sum_le_card_mul_sum_sq (s := V) (f := fun v => ‖primeBlock P₁ Q₁ f j v t * R v t‖)
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by simpa using h2)
    refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _))
    rw [norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsm : ‖primeBlock P₁ Q₁ f j v t‖ ≤ Real.exp (-alphaScale j * (v : ℝ) / Hr) := hEsm t htE v
    calc ‖primeBlock P₁ Q₁ f j v t‖ ^ 2
        ≤ (Real.exp (-alphaScale j * (v : ℝ) / Hr)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsm 2
      _ = Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hR_cont : ∀ v ∈ V, Continuous (fun t => ‖R v t‖ ^ 2) := fun v _ => by
    have hM_pos : ∀ m ∈ M v, 0 < m := fun m hm => by
      have : X / Real.exp ((v : ℝ) / Hr) ≤ m := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).1)
      exact_mod_cast (show (0 : ℝ) < m by linarith [div_pos hX0 (Real.exp_pos ((v : ℝ) / Hr))])
    exact (dirpoly_cont (M v) c hM_pos).norm.pow 2
  have hMain_cont : Continuous (fun t => ‖Main t‖ ^ 2) := by
    refine (continuous_finsetSum V fun v _ => ?_).norm.pow 2
    have hM_pos : ∀ m ∈ M v, 0 < m := fun m hm => by
      have : X / Real.exp ((v : ℝ) / Hr) ≤ m := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).1)
      exact_mod_cast (show (0 : ℝ) < m by linarith [div_pos hX0 (Real.exp_pos ((v : ℝ) / Hr))])
    exact (primeBlock_cont P₁ Q₁ f j v).mul (dirpoly_cont (M v) c hM_pos)
  have hE_cont : Continuous (fun t => ‖F t - Main t‖ ^ 2) := by
    have hJ_pos : ∀ n ∈ J, 0 < n := fun n hn => by
      have : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
      exact_mod_cast (show (0 : ℝ) < n by linarith)
    have : (fun t : ℝ => ‖F t - Main t‖ ^ 2) =
        fun t : ℝ => ‖∑ n ∈ J, e n * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ ^ 2 := by
      funext t; rw [hF_sub_Main t]
    rw [this]; exact (dirpoly_cont J e hJ_pos).norm.pow 2
  have hI_pos : ∀ n ∈ I, 0 < n := fun n hn => by
    have : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
    exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hF_cont : Continuous (fun t => ‖F t‖ ^ 2) := (dirpoly_cont I _ hI_pos).norm.pow 2
  have hMain_int : ∫ t in E, ‖Main t‖ ^ 2 ≤
      (V.card : ℝ) * ∑ v ∈ V, Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) * ∫ t in E, ‖R v t‖ ^ 2 := by
    have hdom_int : IntegrableOn
        (fun t => (V.card : ℝ) * ∑ v ∈ V, Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) * ‖R v t‖ ^ 2) E :=
      (Continuous.integrableOn_Ioc (μ := volume) (a := -T) (b := T)
        (continuous_const.mul (continuous_finsetSum V fun v hv =>
          continuous_const.mul (hR_cont v hv)))).mono_set hEsub
    have h1 := setIntegral_mono_on
      ((hMain_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set hEsub)
      hdom_int hEm hMain_pt
    rw [integral_const_mul, integral_finsetSum V fun v hv =>
      ((hR_cont v hv).integrableOn_Ioc (μ := volume) (a := -T) (b := T) |>.mono_set hEsub).const_mul _] at h1
    refine h1.trans_eq (by
      congr 1; refine Finset.sum_congr rfl fun v _ => by rw [integral_const_mul])
  have hcomb : ∫ t in E, ‖F t‖ ^ 2 ≤
      2 * (∫ t in E, ‖Main t‖ ^ 2) + 2 * (∫ t in E, ‖F t - Main t‖ ^ 2) := by
    have hpt : ∀ t, ‖F t‖ ^ 2 ≤ 2 * ‖Main t‖ ^ 2 + 2 * ‖F t - Main t‖ ^ 2 := fun t => by
      have htri : ‖F t‖ ≤ ‖Main t‖ + ‖F t - Main t‖ := by
        simpa [add_sub_cancel] using norm_add_le (Main t) (F t - Main t)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖Main t‖ - ‖F t - Main t‖)]
    have h1 := setIntegral_mono_on
      ((hF_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set hEsub)
      ((((hMain_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set hEsub).const_mul 2).add
        (((hE_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set hEsub).const_mul 2))
      hEm (fun t _ => hpt t)
    dsimp only [Pi.add_apply] at h1
    rw [integral_add
      (((hMain_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set hEsub).const_mul 2)
      (((hE_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set hEsub).const_mul 2),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  have h2E : 2 * (6400 / (j : ℝ) ^ 2 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) =
      12800 / (j : ℝ) ^ 2 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by ring
  have h2M : 2 * ∫ t in E, ‖Main t‖ ^ 2 ≤
      2 * (V.card : ℝ) * ∑ v ∈ V, Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) * ∫ t in E, ‖R v t‖ ^ 2 := by
    calc 2 * ∫ t in E, ‖Main t‖ ^ 2
        ≤ 2 * ((V.card : ℝ) * ∑ v ∈ V, Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) * ∫ t in E, ‖R v t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hMain_int (by norm_num)
      _ = _ := by ring
  have h2E' : 2 * ∫ t in E, ‖F t - Main t‖ ^ 2 ≤
      12800 / (j : ℝ) ^ 2 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
    calc 2 * ∫ t in E, ‖F t - Main t‖ ^ 2
        ≤ 2 * (6400 / (j : ℝ) ^ 2 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) :=
          mul_le_mul_of_nonneg_left hE_int (by norm_num)
      _ = _ := h2E
  exact hcomb.trans (add_le_add h2M h2E')

/- ## Section 5: Main Theorem `H2` -/

private def H2gen : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T → T ≤ X →
    let P : ℕ → ℝ := fun j => if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    let Q : ℕ → ℝ := fun j => if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j}
    let sm : (ℕ → ℂ) → ℕ → ℝ → Prop := fun f j t =>
      let H : ℝ := (max 1 ⌈(j : ℝ) ^ 2 * (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))⌉₊ : ℕ)
      ∀ v : ℕ, ‖∑ p ∈ (Finset.Icc ⌈P j⌉₊ ⌊Q j⌋₊).filter (fun p : ℕ => p.Prime ∧
          Real.exp ((v : ℝ) / H) ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (((v + 1 : ℕ) : ℝ) / H)),
        f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-((1 / 6 : ℝ) - 1 / (24 * (j : ℝ))) * (v : ℝ) / H)
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∫ t in Set.Ioc (-T) T ∩ {t | ¬ sm f 1 t ∧ ∃ j : ℕ, 1 ≤ j ∧ Q j ≤ Real.exp (Real.sqrt (Real.log X)) ∧ sm f j t},
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
        1 / Real.log X ^ (1 / 50 : ℝ))

set_option maxHeartbeats 3200000 in
theorem h2_proof : H2gen := by
  refine ⟨200000 * Real.exp 20, Real.exp 10000, Real.exp 100, by positivity, ?_⟩
  intro X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT1 hTX
  dsimp only
  intro f _hf1 hfm hfb
  have hS_goal : {n : ℕ | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))} =
      typicalSet X P₁ Q₁ := by
    ext n; simp only [typicalSet, activeScale, Pscale, Qscale, Set.mem_ofPred_eq, and_imp]
  rw [hS_goal]
  have hT2_eq : ∫ t in Set.Ioc (-T) T ∩
        {t | ¬ (∀ v : ℕ, ‖∑ p ∈ (Finset.Icc ⌈if (1 : ℕ) = 1 then P₁ else Real.exp ((1 : ℝ) ^ (4 * 1) * Real.log Q₁ ^ (1 - 1) * Real.log P₁)⌉₊
            ⌊if (1 : ℕ) = 1 then Q₁ else Real.exp ((1 : ℝ) ^ (4 * 1 + 2) * Real.log Q₁ ^ 1)⌋₊).filter (fun p : ℕ => p.Prime ∧
            Real.exp ((v : ℝ) / ((max 1 ⌈(1 : ℝ) ^ 2 * (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))⌉₊ : ℕ) : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < Real.exp (((v + 1 : ℕ) : ℝ) / ((max 1 ⌈(1 : ℝ) ^ 2 * (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))⌉₊ : ℕ) : ℝ))),
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤
          Real.exp (-((1 / 6 : ℝ) - 1 / (24 * (1 : ℝ))) * (v : ℝ) /
            ((max 1 ⌈(1 : ℝ) ^ 2 * (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))⌉₊ : ℕ) : ℝ))) ∧
        ∃ j : ℕ, 1 ≤ j ∧ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) ∧
          ∀ v : ℕ, ‖∑ p ∈ (Finset.Icc ⌈if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)⌉₊
              ⌊if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)⌋₊).filter
              (fun p : ℕ => p.Prime ∧
                Real.exp ((v : ℝ) / ((max 1 ⌈(j : ℝ) ^ 2 * (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))⌉₊ : ℕ) : ℝ)) ≤ (p : ℝ) ∧
                (p : ℝ) < Real.exp (((v + 1 : ℕ) : ℝ) / ((max 1 ⌈(j : ℝ) ^ 2 * (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))⌉₊ : ℕ) : ℝ))),
            f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤
            Real.exp (-((1 / 6 : ℝ) - 1 / (24 * (j : ℝ))) * (v : ℝ) /
              ((max 1 ⌈(j : ℝ) ^ 2 * (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))⌉₊ : ℕ) : ℝ))},
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, (typicalSet X P₁ Q₁).indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 =
      ∫ t in Set.Ioc (-T) T ∩ T2 X P₁ Q₁ f,
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, (typicalSet X P₁ Q₁).indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 := by
    refine setIntegral_congr_set (Filter.Eventually.of_forall fun t => ?_)
    simp only [T2, activeScale, smallScale, alphaScale, primeBlock, Hscale, Pscale, Qscale,
      ↓reduceIte, Nat.cast_one, and_assoc, eq_iff_iff]
    rfl
  convert_to ∫ t in Set.Ioc (-T) T ∩ T2 X P₁ Q₁ f,
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, (typicalSet X P₁ Q₁).indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤ _ using 1
  · exact (setIntegral_congr_set (Filter.Eventually.of_forall fun t => by
      simp only [T2, activeScale, smallScale, alphaScale, primeBlock, Hscale, Pscale, Qscale,
        ↓reduceIte, Nat.cast_one, and_assoc, eq_iff_iff]
      rfl))
  have hX_e : Real.exp 1 ≤ X := (Real.exp_le_exp.mpr (by norm_num)).trans hX
  have hX1 : 1 ≤ X := (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans hX_e
  have hX0 : 0 < X := by linarith
  have hP_e : Real.exp 1 ≤ P₁ := (Real.exp_le_exp.mpr (by norm_num)).trans hP₀
  have hP0 : 0 < P₁ := lt_of_lt_of_le (Real.exp_pos 1) hP_e
  have hQ0 : 0 < Q₁ := lt_of_lt_of_le hP0 hPQ
  have hlogP1 : 10000 ≤ Real.log P₁ := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos 10000) hP₀
  have hlogQ1 : 10000 ≤ Real.log Q₁ := hlogP1.trans (Real.log_le_log hP0 hPQ)
  have hlogQ_rpow : 1 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlogQ_1440 : Real.log Q₁ ^ (1 / 3 : ℝ) ≤ P₁ ^ (1 / 1440 : ℝ) := by
    have h1 : (Real.log Q₁ ^ (480 : ℕ)) ^ (1 / 1440 : ℝ) ≤ P₁ ^ (1 / 1440 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hlogQ (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at h1
    norm_num at h1; exact h1
  set Hraw : ℝ := P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
  have hHraw_ge2 : 2 ≤ Hraw := by
    have h1 : P₁ ^ (119 / 1440 : ℝ) ≤ Hraw := by
      calc P₁ ^ (119 / 1440 : ℝ) = P₁ ^ (1 / 12 : ℝ) / P₁ ^ (1 / 1440 : ℝ) := by
            rw [← Real.rpow_sub hP0]; norm_num
        _ ≤ Hraw := div_le_div_of_nonneg_left (by positivity) (by positivity) hlogQ_1440
    have h2 : (2 : ℝ) ≤ P₁ ^ (119 / 1440 : ℝ) := by
      have hpow : (2 : ℝ) ^ (1440 : ℕ) ≤ P₁ ^ (119 : ℕ) := by
        calc (2 : ℝ) ^ (1440 : ℕ) ≤ ((2 : ℝ) ^ (13 : ℕ)) ^ (119 : ℕ) := by
              rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ (10000 : ℝ) ^ (119 : ℕ) := pow_le_pow_left₀ (by positivity) (by norm_num) 119
          _ ≤ P₁ ^ (119 : ℕ) := by
              refine pow_le_pow_left₀ (by positivity) ?_ 119
              linarith [Real.add_one_le_exp (10000 : ℝ), hP₀]
      have hrp := Real.rpow_le_rpow (by positivity) hpow (show (0 : ℝ) ≤ 1 / 1440 by norm_num)
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast P₁, ← Real.rpow_mul hP0.le] at hrp
      norm_num at hrp; exact hrp
    linarith
  have hHscale_hi : ∀ k : ℕ, 1 ≤ k → (Hscale P₁ Q₁ k : ℝ) ≤ 2 * (k : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) := by
    intro k hk
    have hkr : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have harg : 2 ≤ (k : ℝ) ^ 2 * Hraw := by nlinarith
    have hmax : Hscale P₁ Q₁ k = ⌈(k : ℝ) ^ 2 * Hraw⌉₊ := by
      simp only [Hscale, Hraw]
      exact max_eq_right (Nat.one_le_ceil_iff.mpr (by linarith))
    rw [hmax]
    have h1 : (⌈(k : ℝ) ^ 2 * Hraw⌉₊ : ℝ) < (k : ℝ) ^ 2 * Hraw + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : Hraw ≤ P₁ ^ (1 / 12 : ℝ) := div_le_self (by positivity) hlogQ_rpow
    nlinarith
  have hHscale_ge2 : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ (Hscale P₁ Q₁ k : ℝ) := by
    intro k hk
    have hkr : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have h1 : (k : ℝ) ^ 2 * Hraw ≤ (Hscale P₁ Q₁ k : ℝ) := by
      have hceil : ⌈(k : ℝ) ^ 2 * Hraw⌉₊ ≤ Hscale P₁ Q₁ k := le_max_right 1 _
      exact (Nat.le_ceil _).trans (show (⌈(k : ℝ) ^ 2 * Hraw⌉₊ : ℝ) ≤ (Hscale P₁ Q₁ k : ℝ) by exact_mod_cast hceil)
    nlinarith
  set F : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, (typicalSet X P₁ Q₁).indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))
  have hF_cont : Continuous (fun t => ‖F t‖ ^ 2) := by
    refine (dirpoly_cont _ _ fun n hn => ?_).norm.pow 2
    have : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
    exact_mod_cast (show (0 : ℝ) < n by linarith)
  set Jmax : ℕ := max 1 ⌊Real.sqrt (Real.log X)⌋₊
  set active2 : Finset ℕ := (Finset.Icc 2 Jmax).filter (fun j => activeScale X Q₁ j)
  set Tj : ℕ → Set ℝ := fun j =>
    Set.Ioc (-T) T ∩ {t | smallScale P₁ Q₁ f j t ∧ ¬ smallScale P₁ Q₁ f (j - 1) t}
  -- Cover `Ioc (-T) T ∩ T2` by `⋃ j ∈ active2, Tj j`
  have hcov : Set.Ioc (-T) T ∩ T2 X P₁ Q₁ f ⊆ ⋃ j ∈ active2, Tj j := by
    intro t ⟨htI, hnot1, hex⟩
    set j := Nat.find hex
    have hj_spec := Nat.find_spec hex
    have hj_act : activeScale X Q₁ j := hj_spec.1
    have hj_sm : smallScale P₁ Q₁ f j t := hj_spec.2
    have hj2 : 2 ≤ j := by
      have hj1 := hj_act.1
      by_contra hlt
      have : j = 1 := by omega
      rw [this] at hj_sm
      exact hnot1 hj_sm
    have hj_mem : j ∈ active2 := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hj2, activeScale_le_Jmax hP_e hPQ hj_act⟩, hj_act⟩
    have hjm1_act : activeScale X Q₁ (j - 1) :=
      ⟨by omega, (Qscale_lt_Pscale_succ hP_e hPQ hj2).le.trans
        ((Pscale_le_Qscale hP_e hPQ (by omega)).trans hj_act.2)⟩
    have hjm1_notsm : ¬ smallScale P₁ Q₁ f (j - 1) t := fun hsm =>
      Nat.find_min hex (show j - 1 < j by omega) ⟨hjm1_act, hsm⟩
    exact Set.mem_biUnion hj_mem ⟨htI, hj_sm, hjm1_notsm⟩
  -- Bound the integral over each `Tj j` for `j ∈ active2`
  have hbound_j : ∀ j ∈ active2,
      ∫ t in Tj j, ‖F t‖ ^ 2 ≤
        (163840 * Real.exp 20 / ((j : ℝ) ^ 2 * P₁)) * (T / X + 1) +
        (12800 / (j : ℝ) ^ 2) * (T / (X / Q₁) + 1) *
          (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
    intro j hj
    have ⟨hj_icc, hj_act⟩ := Finset.mem_filter.mp hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj_icc).1
    have hjm1_ge1 : 1 ≤ j - 1 := by omega
    have hTj_meas : MeasurableSet (Tj j) :=
      measurableSet_Ioc.inter ((measurableSet_smallScale P₁ Q₁ f j).inter
        (measurableSet_smallScale P₁ Q₁ f (j - 1)).compl)
    have hram := ramare_scale_j X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT1 hTX f hfm hfb j hj2 hj_act
      (Tj j) hTj_meas Set.inter_subset_left (fun t ht => ht.2.1)
    dsimp only at hram
    set Hr : ℝ := (Hscale P₁ Q₁ j : ℝ)
    set Hpr : ℝ := (Hscale P₁ Q₁ (j - 1) : ℝ)
    set Pj : ℝ := Pscale P₁ Q₁ j
    set Qj : ℝ := Qscale Q₁ j
    set Pjm1 : ℝ := Pscale P₁ Q₁ (j - 1)
    set Qjm1 : ℝ := Qscale Q₁ (j - 1)
    set Vj : Finset ℕ := Finset.Icc ⌊Hr * Real.log Pj⌋₊ ⌊Hr * Real.log Qj⌋₊
    set Vjm1 : Finset ℕ := Finset.Icc ⌊Hpr * Real.log Pjm1⌋₊ ⌊Hpr * Real.log Qjm1⌋₊
    set S' : Set ℕ := {m : ℕ | ∀ i : ℕ, i ≠ j → activeScale X Q₁ i →
      ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ Pscale P₁ Q₁ i ≤ q ∧ (q : ℝ) ≤ Qscale Q₁ i}
    set Pset : Finset ℕ := (Finset.Icc ⌈Pj⌉₊ ⌊Qj⌋₊).filter Nat.Prime
    set c : ℕ → ℂ := fun m => if m ∈ S' then f m / (((Pset.filter (fun p => p ∣ m)).card + 1 : ℕ) : ℂ) else 0
    set Mv : ℕ → Finset ℕ := fun v =>
      Finset.Icc ⌈X / Real.exp ((v : ℝ) / Hr)⌉₊ ⌊2 * X / Real.exp ((v : ℝ) / Hr)⌋₊
    set Rv : ℕ → ℝ → ℂ := fun v t => ∑ m ∈ Mv v, c m * (m : ℂ) ^ (-(1 + Complex.I * t))
    have hHr_ge2 : (2 : ℝ) ≤ Hr := hHscale_ge2 j (by omega)
    have hHr_pos : 0 < Hr := by linarith
    have hHpr_ge2 : (2 : ℝ) ≤ Hpr := hHscale_ge2 (j - 1) hjm1_ge1
    have hHpr_pos : 0 < Hpr := by linarith
    have hPj_le_Qj : Pj ≤ Qj := Pscale_le_Qscale hP_e hPQ (by omega)
    have hPjm1_le_Qjm1 : Pjm1 ≤ Qjm1 := Pscale_le_Qscale hP_e hPQ hjm1_ge1
    have hQjm1_lt_Pj : Qjm1 < Pj := Qscale_lt_Pscale_succ hP_e hPQ hj2
    have hPjm1_ge_P1 : P₁ ≤ Pjm1 := by
      rcases eq_or_lt_of_le hjm1_ge1 with h | h
      · have : j - 1 = 1 := h.symm
        simp [Pjm1, Pscale, this]
      · exact hPQ.trans ((Qscale_mono hP_e hPQ le_rfl (show 1 ≤ j - 2 by omega)).trans_lt
          (by simpa [show j - 1 - 1 = j - 2 by omega] using
            Qscale_lt_Pscale_succ hP_e hPQ (show 2 ≤ j - 1 by omega))).le
    have hPjm1_pos : 0 < Pjm1 := lt_of_lt_of_le hP0 hPjm1_ge_P1
    have hQjm1_pos : 0 < Qjm1 := lt_of_lt_of_le hPjm1_pos hPjm1_le_Qjm1
    have hPj_pos : 0 < Pj := lt_trans hQjm1_pos hQjm1_lt_Pj
    have hQj_pos : 0 < Qj := lt_of_lt_of_le hPj_pos hPj_le_Qj
    have hlogPjm1_ge : 10000 ≤ Real.log Pjm1 := hlogP1.trans (Real.log_le_log hP0 hPjm1_ge_P1)
    have hlogQjm1_ge : 10000 ≤ Real.log Qjm1 := hlogPjm1_ge.trans (Real.log_le_log hPjm1_pos hPjm1_le_Qjm1)
    have hlogPj_ge : 10000 ≤ Real.log Pj := hlogQjm1_ge.trans (Real.log_le_log hQjm1_pos hQjm1_lt_Pj.le)
    have hlogQj_ge : 10000 ≤ Real.log Qj := hlogPj_ge.trans (Real.log_le_log hPj_pos hPj_le_Qj)
    have hQj_le_X : Qj ≤ X := by
      have hlogX100 : 100 ≤ Real.log X := by
        rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hX
      have hsq : Real.sqrt (Real.log X) ≤ Real.log X := by
        calc Real.sqrt (Real.log X) ≤ Real.sqrt (Real.log X * Real.log X) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = Real.log X := Real.sqrt_mul_self (by linarith)
      exact hj_act.2.trans ((Real.exp_le_exp.mpr hsq).trans_eq (Real.exp_log hX0))
    -- Cover `Tj j` by `Tjr r := {t ∈ Tj j | exp(-α_{j-1} r / H_{j-1}) < ‖Q_{j-1, r}(t)‖}`
    set Tjr : ℕ → Set ℝ := fun r =>
      Tj j ∩ {t | Real.exp (-alphaScale (j - 1) * (r : ℝ) / Hpr) < ‖primeBlock P₁ Q₁ f (j - 1) r t‖}
    have hTj_cov : Tj j ⊆ ⋃ r ∈ Vjm1, Tjr r := by
      intro t ht
      have hnot := ht.2.2
      simp only [smallScale, not_forall, not_le] at hnot
      obtain ⟨r, hr⟩ := hnot
      have hr_pos : 0 < ‖primeBlock P₁ Q₁ f (j - 1) r t‖ := (Real.exp_pos _).trans hr
      have hr_mem : r ∈ Vjm1 := by
        by_contra hnotV
        have hemp : primeBlock P₁ Q₁ f (j - 1) r t = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          exfalso; apply hnotV
          have ⟨hp_icc, _, hp1, hp2⟩ := Finset.mem_filter.mp hp
          have hp_lo : Pjm1 ≤ (p : ℝ) := le_trans (Nat.le_ceil Pjm1) (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).1)
          have hp_hi : (p : ℝ) ≤ Qjm1 := le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).2) (Nat.floor_le hQjm1_pos.le)
          have hp_pos : (0 : ℝ) < p := by linarith
          have h1 : (r : ℝ) ≤ Hpr * Real.log (p : ℝ) := by
            have := Real.log_le_log (Real.exp_pos _) hp1; rw [Real.log_exp, div_le_iff₀ hHpr_pos] at this; linarith
          have h2 : Hpr * Real.log (p : ℝ) < (r : ℝ) + 1 := by
            have := Real.log_lt_log hp_pos hp2; rw [Real.log_exp, lt_div_iff₀ hHpr_pos] at this; push_cast at this; linarith
          have hr_eq : r = ⌊Hpr * Real.log (p : ℝ)⌋₊ :=
            ((Nat.floor_eq_iff (mul_nonneg hHpr_pos.le (by linarith [Real.log_le_log hPjm1_pos hp_lo]))).mpr ⟨h1, h2⟩).symm
          rw [hr_eq]
          exact Finset.mem_Icc.mpr
            ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hPjm1_pos hp_lo) hHpr_pos.le),
             Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos hp_hi) hHpr_pos.le)⟩
        rw [hemp, norm_zero] at hr_pos; exact lt_irrefl 0 hr_pos
      exact Set.mem_biUnion hr_mem ⟨ht, hr⟩
    -- Bound each term `(v, r) ∈ Vj × Vjm1` using `moment_bound`
    have hvr_bound : ∀ v ∈ Vj, ∀ r ∈ Vjm1,
        Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) * ∫ t in Tjr r, ‖Rv v t‖ ^ 2 ≤
        640 * Real.exp 20 * (T / X + 1) * Qjm1 ^ 2 * Real.log Qj ^ 2 *
          Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj) := by
      intro v hv r hr
      set Y₁ : ℝ := Real.exp ((r : ℝ) / Hpr)
      set Y₂ : ℝ := Real.exp ((v : ℝ) / Hr)
      have hv_lo_r : Real.log Pj - 1 ≤ (v : ℝ) / Hr := by
        have hv0 : ⌊Hr * Real.log Pj⌋₊ ≤ v := (Finset.mem_Icc.mp hv).1
        have hlt := Nat.lt_floor_add_one (Hr * Real.log Pj)
        have h1 : Hr * Real.log Pj - 1 ≤ (v : ℝ) := by
          have : (⌊Hr * Real.log Pj⌋₊ : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv0
          linarith
        rw [le_div_iff₀ hHr_pos]; nlinarith
      have hv_hi_r : (v : ℝ) / Hr ≤ Real.log Qj := by
        have hv1 : (v : ℝ) ≤ Hr * Real.log Qj :=
          le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hv).2) (Nat.floor_le (by positivity))
        rw [div_le_iff₀ hHr_pos]; linarith
      have hr_lo_r : Real.log Pjm1 - 1 ≤ (r : ℝ) / Hpr := by
        have hr0 : ⌊Hpr * Real.log Pjm1⌋₊ ≤ r := (Finset.mem_Icc.mp hr).1
        have hlt := Nat.lt_floor_add_one (Hpr * Real.log Pjm1)
        have h1 : Hpr * Real.log Pjm1 - 1 ≤ (r : ℝ) := by
          have : (⌊Hpr * Real.log Pjm1⌋₊ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
          linarith
        rw [le_div_iff₀ hHpr_pos]; nlinarith
      have hr_hi_r : (r : ℝ) / Hpr ≤ Real.log Qjm1 := by
        have hr1 : (r : ℝ) ≤ Hpr * Real.log Qjm1 :=
          le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hr).2) (Nat.floor_le (by positivity))
        rw [div_le_iff₀ hHpr_pos]; linarith
      have hY₁_ge2 : 2 ≤ Y₁ := by
        have : (1 : ℝ) ≤ (r : ℝ) / Hpr := by linarith
        linarith [Real.add_one_le_exp ((r : ℝ) / Hpr)]
      have hY₁_le_Q : Y₁ ≤ Qjm1 := (Real.exp_le_exp.mpr hr_hi_r).trans_eq (Real.exp_log hQjm1_pos)
      have hY₂_ge1 : 1 ≤ Y₂ := Real.one_le_exp (by positivity)
      have hY₂_le_X : Y₂ ≤ X := (Real.exp_le_exp.mpr hv_hi_r).trans ((Real.exp_log hQj_pos).le.trans hQj_le_X)
      set ℓ : ℕ := max 1 ⌈((v : ℝ) / Hr) / ((r : ℝ) / Hpr)⌉₊
      have hℓ_ge1 : 1 ≤ ℓ := le_max_left 1 _
      have hr_pos_div : 0 < (r : ℝ) / Hpr := by linarith
      have hratio_ge1 : 1 ≤ ((v : ℝ) / Hr) / ((r : ℝ) / Hpr) := by
        rw [one_le_div hr_pos_div]
        have : Real.log Qjm1 < Real.log Pj := Real.log_lt_log hQjm1_pos hQjm1_lt_Pj
        -- Use `log Pj ≥ 100 * log Qjm1` (since `j^4 * log P₁ ≥ 160000`)
        have hgap : Real.log Qjm1 + 1 ≤ Real.log Pj := by
          have hj1 : j ≠ 1 := by omega
          have hlogPj_eq : Real.log Pj = (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by
            simp [Pj, Pscale, hj1]
          have hQj1_le : Real.log Qjm1 ≤ (j : ℝ) ^ (4 * j - 2) * Real.log Q₁ ^ (j - 1) := by
            rcases eq_or_lt_of_le hj2 with rfl | hj3
            · simp only [Qjm1, show (2 - 1 : ℕ) = 1 by rfl, Qscale, ↓reduceIte, Nat.cast_ofNat]
              norm_num; linarith
            · have hjm1_ne1 : j - 1 ≠ 1 := by omega
              simp only [Qjm1, Qscale, hjm1_ne1, ↓reduceIte, Real.log_exp]
              have h1 : ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) ≤ (j : ℝ) ^ (4 * j - 2) := by
                calc ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2)
                    ≤ (j : ℝ) ^ (4 * (j - 1) + 2) :=
                      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le j 1) _
                  _ = (j : ℝ) ^ (4 * j - 2) := by congr 1; omega
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
          have hsplit : (j : ℝ) ^ (4 * j) = (j : ℝ) ^ 2 * (j : ℝ) ^ (4 * j - 2) := by
            rw [← pow_add, show 2 + (4 * j - 2) = 4 * j by omega]
          rw [hlogPj_eq, hsplit]
          have hj2r : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by
            have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
            nlinarith
          have hbase : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j - 2) * Real.log Q₁ ^ (j - 1) :=
            one_le_mul_of_one_le_of_one_le
              (one_le_pow₀ (by exact_mod_cast (show 1 ≤ j by omega)))
              (one_le_pow₀ (by linarith))
          calc Real.log Qjm1 + 1
              ≤ (j : ℝ) ^ (4 * j - 2) * Real.log Q₁ ^ (j - 1) +
                  (j : ℝ) ^ (4 * j - 2) * Real.log Q₁ ^ (j - 1) := by linarith
            _ = 2 * ((j : ℝ) ^ (4 * j - 2) * Real.log Q₁ ^ (j - 1)) := by ring
            _ ≤ ((j : ℝ) ^ 2 * Real.log P₁) * ((j : ℝ) ^ (4 * j - 2) * Real.log Q₁ ^ (j - 1)) :=
                mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
            _ = (j : ℝ) ^ 2 * (j : ℝ) ^ (4 * j - 2) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by ring
        linarith
      have hℓ_eq_ceil : (ℓ : ℝ) = (⌈((v : ℝ) / Hr) / ((r : ℝ) / Hpr)⌉₊ : ℝ) := by
        simp only [ℓ]
        rw [max_eq_right (Nat.one_le_ceil_iff.mpr (by linarith))]
      have hℓ_lo : (v : ℝ) / Hr ≤ (ℓ : ℝ) * ((r : ℝ) / Hpr) := by
        rw [hℓ_eq_ceil]; exact (div_le_iff₀ hr_pos_div).mp (Nat.le_ceil _)
      have hℓ_hi : (ℓ : ℝ) * ((r : ℝ) / Hpr) ≤ (v : ℝ) / Hr + (r : ℝ) / Hpr := by
        rw [hℓ_eq_ceil]
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ ((v : ℝ) / Hr) / ((r : ℝ) / Hpr) by positivity)
        have hmul := mul_le_mul_of_nonneg_right hlt.le hr_pos_div.le
        have hcancel : (((v : ℝ) / Hr) / ((r : ℝ) / Hpr) + 1) * ((r : ℝ) / Hpr) =
            (v : ℝ) / Hr + (r : ℝ) / Hpr := by
          rw [add_mul, one_mul, div_mul_cancel₀ _ hr_pos_div.ne']
        linarith
      have hpow_lo : Y₂ ≤ Y₁ ^ ℓ := by
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr hℓ_lo
      have hpow_hi : Y₁ ^ ℓ ≤ Y₁ * Y₂ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      set Br := (Finset.Icc ⌈Pjm1⌉₊ ⌊Qjm1⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp ((r : ℝ) / Hpr) ≤ (p : ℝ) ∧
          (p : ℝ) < Real.exp (((r + 1 : ℕ) : ℝ) / Hpr))
      have hBr_sub : ∀ p ∈ Br, p.Prime ∧ Y₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y₁ := by
        intro p hp
        have ⟨_, hpr, hp1, hp2⟩ := Finset.mem_filter.mp hp
        have hexp_eq : Real.exp (((r + 1 : ℕ) : ℝ) / Hpr) = Y₁ * Real.exp (1 / Hpr) := by
          simp only [Y₁, ← Real.exp_add]; congr 1; push_cast; ring
        have h1H : Real.exp (1 / Hpr) ≤ 2 := by
          have := exp_le_one_add_two_mul (x := 1 / Hpr) (by positivity) (by rw [div_le_iff₀ hHpr_pos]; linarith)
          have h2 : 2 * (1 / Hpr) ≤ 1 := by rw [mul_one_div, div_le_one hHpr_pos]; linarith
          linarith
        have hle_exp : Real.exp (((r + 1 : ℕ) : ℝ) / Hpr) ≤ 2 * Y₁ := by
          rw [hexp_eq]
          have := mul_le_mul_of_nonneg_left h1H (Real.exp_pos ((r : ℝ) / Hpr)).le
          linarith
        exact ⟨hpr, hp1, hp2.le.trans hle_exp⟩
      have hMv_sub : ∀ m ∈ Mv v, X / Y₂ ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * X / Y₂ := fun m hm =>
        ⟨le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).1),
         le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2) (Nat.floor_le (by positivity))⟩
      have hc_bd : ∀ m, ‖c m‖ ≤ 1 := fun m => by
        simp only [c]; split_ifs
        · rw [norm_div, Complex.norm_natCast]
          exact (div_le_one (by exact_mod_cast Nat.succ_pos _)).mpr
            ((hfb m).trans (by exact_mod_cast Nat.succ_pos _))
        · simp
      -- Multiply by `(‖Q_{j-1,r}(t)‖ * exp(α_{j-1} r / H_{j-1}))^(2ℓ) ≥ 1` on `Tjr r`
      have hTjr_meas : MeasurableSet (Tjr r) :=
        hTj_meas.inter (isOpen_lt continuous_const (primeBlock_cont P₁ Q₁ f (j - 1) r).norm).measurableSet
      have hR_cont : Continuous (fun t => ‖Rv v t‖ ^ 2) := by
        refine (dirpoly_cont (Mv v) c fun m hm => ?_).norm.pow 2
        have : X / Y₂ ≤ (m : ℝ) := (hMv_sub m hm).1
        exact_mod_cast (show (0 : ℝ) < m by linarith [div_pos hX0 (Real.exp_pos ((v : ℝ) / Hr))])
      have hQR_cont : Continuous (fun t => ‖primeBlock P₁ Q₁ f (j - 1) r t ^ ℓ * Rv v t‖ ^ 2) := by
        refine (((primeBlock_cont P₁ Q₁ f (j - 1) r).pow ℓ).mul (dirpoly_cont (Mv v) c fun m hm => ?_)).norm.pow 2
        have : X / Y₂ ≤ (m : ℝ) := (hMv_sub m hm).1
        exact_mod_cast (show (0 : ℝ) < m by linarith [div_pos hX0 (Real.exp_pos ((v : ℝ) / Hr))])
      have hmult : ∫ t in Tjr r, ‖Rv v t‖ ^ 2 ≤
          Real.exp (2 * alphaScale (j - 1) * (ℓ : ℝ) * (r : ℝ) / Hpr) *
            ∫ t in (-T)..T, ‖primeBlock P₁ Q₁ f (j - 1) r t ^ ℓ * Rv v t‖ ^ 2 := by
        have h1 : ∫ t in Tjr r, ‖Rv v t‖ ^ 2 ≤
            ∫ t in Tjr r, Real.exp (2 * alphaScale (j - 1) * (ℓ : ℝ) * (r : ℝ) / Hpr) *
              ‖primeBlock P₁ Q₁ f (j - 1) r t ^ ℓ * Rv v t‖ ^ 2 := by
          refine setIntegral_mono_on
            ((hR_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set
              (Set.inter_subset_left.trans Set.inter_subset_left))
            (((hQR_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set
              (Set.inter_subset_left.trans Set.inter_subset_left)).const_mul _)
            hTjr_meas fun t ht => ?_
          have hgt : 1 ≤ Real.exp (alphaScale (j - 1) * (r : ℝ) / Hpr) *
              ‖primeBlock P₁ Q₁ f (j - 1) r t‖ := by
            have h := ht.2
            have hmul := mul_le_mul_of_nonneg_left h.le (Real.exp_pos (alphaScale (j - 1) * (r : ℝ) / Hpr)).le
            rw [← Real.exp_add] at hmul
            simpa [neg_div, add_neg_cancel, Real.exp_zero] using hmul
          have hpow1 : 1 ≤ (Real.exp (alphaScale (j - 1) * (r : ℝ) / Hpr) *
              ‖primeBlock P₁ Q₁ f (j - 1) r t‖) ^ (2 * ℓ) := one_le_pow₀ hgt
          rw [mul_pow, ← Real.exp_nat_mul] at hpow1
          have hexp_eq : ((2 * ℓ : ℕ) : ℝ) * (alphaScale (j - 1) * (r : ℝ) / Hpr) =
              2 * alphaScale (j - 1) * (ℓ : ℝ) * (r : ℝ) / Hpr := by push_cast; ring
          rw [hexp_eq, pow_mul] at hpow1
          rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm ℓ 2, pow_mul]
          nlinarith [sq_nonneg ‖Rv v t‖]
        rw [integral_const_mul] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_mono_set (hQR_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T))
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall fun _ ht => ht.1.1)
      have hmom := moment_bound X Y₁ Y₂ T hX1 hY₁_ge2 hY₂_ge1 hY₂_le_X (by linarith) ℓ hℓ_ge1
        hpow_lo hpow_hi Br (Mv v) hBr_sub hMv_sub f c hfb hc_bd
      have hQ_def : ∀ t, primeBlock P₁ Q₁ f (j - 1) r t =
          ∑ p ∈ Br, f p * (p : ℂ) ^ (-(1 + Complex.I * t)) := fun t => by
        simp only [primeBlock, Br, Pjm1, Qjm1, Hpr]
      simp_rw [hQ_def] at hmult
      -- Bound `T/X + 2^(ℓ+1) * Y₁ ≤ 2 * (T/X + 1) * Qjm1 * exp(ℓ * log 2)`
      have htx_bd : T / X + 2 ^ (ℓ + 1) * Y₁ ≤
          2 * (T / X + 1) * Qjm1 * Real.exp ((ℓ : ℝ) * Real.log 2) := by
        have h2pow : (2 : ℝ) ^ ℓ = Real.exp ((ℓ : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [← h2pow, pow_succ]
        have h1 : 1 ≤ Qjm1 * (2 : ℝ) ^ ℓ :=
          one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
        nlinarith [div_nonneg (show 0 ≤ T by linarith) hX0.le,
          pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ℓ]
      -- Bound `ℓ!^2 * exp(ℓ * log 2) ≤ 2 * (log Qj)^2 * exp((v/Hr) * (1/(24*j*(j-1))))`
      have hfac_bd : ((ℓ.factorial : ℝ) ^ 2) * Real.exp ((ℓ : ℝ) * Real.log 2) ≤
          2 * Real.log Qj ^ 2 * Real.exp ((1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) * ((v : ℝ) / Hr)) := by
        have hfact : (ℓ.factorial : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by
          exact_mod_cast Nat.factorial_le_pow ℓ
        have hfact_sq : (ℓ.factorial : ℝ) ^ 2 ≤ Real.exp (2 * (ℓ : ℝ) * Real.log (ℓ : ℝ)) := by
          have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_ge1
          calc (ℓ.factorial : ℝ) ^ 2 ≤ ((ℓ : ℝ) ^ ℓ) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hfact 2
            _ = (ℓ : ℝ) ^ (2 * ℓ) := by rw [← pow_mul, mul_comm]
            _ = Real.exp (2 * (ℓ : ℝ) * Real.log (ℓ : ℝ)) := by
                rw [show 2 * (ℓ : ℝ) * Real.log (ℓ : ℝ) = ((2 * ℓ : ℕ) : ℝ) * Real.log (ℓ : ℝ) by
                  push_cast; ring, Real.exp_nat_mul, Real.exp_log hℓ_pos]
        have hℓ_le_logQj : (ℓ : ℝ) ≤ Real.log Qj := by
          have h1 : (ℓ : ℝ) ≤ ((v : ℝ) / Hr) / ((r : ℝ) / Hpr) + 1 := by
            rw [hℓ_eq_ceil]
            exact (Nat.ceil_lt_add_one (by positivity)).le
          have h2 : ((v : ℝ) / Hr) / ((r : ℝ) / Hpr) ≤ Real.log Qj / 2 :=
            div_le_div₀ (by linarith) hv_hi_r (by norm_num) (by linarith)
          linarith
        have hlogℓ_le : Real.log (ℓ : ℝ) ≤ Real.log (Real.log Qj) :=
          Real.log_le_log (by exact_mod_cast hℓ_ge1) hℓ_le_logQj
        have hℓ_up : (ℓ : ℝ) ≤ ((v : ℝ) / Hr) / (Real.log Pjm1 - 1) + 1 := by
          rw [hℓ_eq_ceil]
          have hc := (Nat.ceil_lt_add_one (show 0 ≤ ((v : ℝ) / Hr) / ((r : ℝ) / Hpr) by positivity)).le
          have hd : ((v : ℝ) / Hr) / ((r : ℝ) / Hpr) ≤ ((v : ℝ) / Hr) / (Real.log Pjm1 - 1) :=
            div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (v : ℝ) / Hr) (by linarith) hr_lo_r
          linarith
        have hdec := t2_decay_exponent hP₀ hlogQ hPQ hj2
        have hexp_le : (ℓ : ℝ) * (Real.log 2 + 2 * Real.log (ℓ : ℝ)) ≤
            Real.log 2 + 2 * Real.log (Real.log Qj) +
              (1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) * ((v : ℝ) / Hr) := by
          have hcoeff_nn : 0 ≤ Real.log 2 + 2 * Real.log (Real.log Qj) := by
            have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            have : 0 ≤ Real.log (Real.log Qj) := Real.log_nonneg (by linarith)
            linarith
          have hup_nn : 0 ≤ ((v : ℝ) / Hr) / (Real.log Pjm1 - 1) + 1 :=
            add_nonneg (div_nonneg (by positivity) (by linarith)) zero_le_one
          calc (ℓ : ℝ) * (Real.log 2 + 2 * Real.log (ℓ : ℝ))
              ≤ (((v : ℝ) / Hr) / (Real.log Pjm1 - 1) + 1) * (Real.log 2 + 2 * Real.log (Real.log Qj)) :=
                mul_le_mul hℓ_up (by linarith)
                  (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num),
                    Real.log_nonneg (show (1 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ_ge1)])
                  hup_nn
            _ = Real.log 2 + 2 * Real.log (Real.log Qj) +
                ((Real.log 2 + 2 * Real.log (Real.log Qj)) / (Real.log Pjm1 - 1)) * ((v : ℝ) / Hr) := by
                ring
            _ ≤ Real.log 2 + 2 * Real.log (Real.log Qj) +
                (1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) * ((v : ℝ) / Hr) := by
                have hm := mul_le_mul_of_nonneg_right hdec (show (0 : ℝ) ≤ (v : ℝ) / Hr by positivity)
                linarith
        calc ((ℓ.factorial : ℝ) ^ 2) * Real.exp ((ℓ : ℝ) * Real.log 2)
            ≤ Real.exp (2 * (ℓ : ℝ) * Real.log (ℓ : ℝ)) * Real.exp ((ℓ : ℝ) * Real.log 2) :=
              mul_le_mul_of_nonneg_right hfact_sq (Real.exp_pos _).le
          _ = Real.exp ((ℓ : ℝ) * (Real.log 2 + 2 * Real.log (ℓ : ℝ))) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (Real.log 2 + 2 * Real.log (Real.log Qj) +
                (1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) * ((v : ℝ) / Hr)) :=
              Real.exp_le_exp.mpr hexp_le
          _ = 2 * Real.log Qj ^ 2 *
                Real.exp ((1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) * ((v : ℝ) / Hr)) := by
              rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
                show 2 * Real.log (Real.log Qj) = ((2 : ℕ) : ℝ) * Real.log (Real.log Qj) by norm_num,
                Real.exp_nat_mul, Real.exp_log (by linarith)]
      -- Combine exponents!
      have hα_pos : 0 < alphaScale (j - 1) := by
        simp only [alphaScale]
        have : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast hjm1_ge1
        have : 1 / (24 * ((j - 1 : ℕ) : ℝ)) ≤ 1 / 24 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        linarith
      have hα_lt : 2 * alphaScale (j - 1) ≤ 1 := by
        simp only [alphaScale]
        have : 0 ≤ 1 / (24 * ((j - 1 : ℕ) : ℝ)) := by positivity
        linarith
      have hexp_α : Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) *
          Real.exp (2 * alphaScale (j - 1) * (ℓ : ℝ) * (r : ℝ) / Hpr) *
          Real.exp ((1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) * ((v : ℝ) / Hr)) ≤
          Qjm1 * Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj) := by
        have hα_diff : alphaScale j - alphaScale (j - 1) =
            1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
          simp only [alphaScale]
          have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hj_ne : (j : ℝ) ≠ 0 := by positivity
          have hj1_ne : (j : ℝ) - 1 ≠ 0 := by
            have h2j : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
            linarith
          rw [hcast]; field_simp; ring
        have hQ_part : 2 * alphaScale (j - 1) * ((r : ℝ) / Hpr) ≤ Real.log Qjm1 := by
          have : 2 * alphaScale (j - 1) * ((r : ℝ) / Hpr) ≤ 1 * ((r : ℝ) / Hpr) :=
            mul_le_mul_of_nonneg_right hα_lt (by positivity)
          linarith
        have hdecay_part : -(1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) * ((v : ℝ) / Hr) ≤
            -(1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj := by
          have h1 : (1 / (24 * (j : ℝ) ^ 2)) ≤ 1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
            nlinarith
          have h2 : Real.log Pj / 2 ≤ (v : ℝ) / Hr := by linarith
          have h3 : (1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj =
              (1 / (24 * (j : ℝ) ^ 2)) * (Real.log Pj / 2) := by ring
          have h4 : (1 / (24 * (j : ℝ) ^ 2)) * (Real.log Pj / 2) ≤
              (1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) * ((v : ℝ) / Hr) :=
            mul_le_mul h1 h2 (by linarith) (by positivity)
          linarith
        have harg : -2 * alphaScale j * (v : ℝ) / Hr +
            2 * alphaScale (j - 1) * (ℓ : ℝ) * (r : ℝ) / Hpr +
            (1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) * ((v : ℝ) / Hr) ≤
            Real.log Qjm1 - (1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj := by
          rw [mul_div_assoc (-2 * alphaScale j), mul_div_assoc (2 * alphaScale (j - 1) * (ℓ : ℝ))]
          have hℓ_bound : 2 * alphaScale (j - 1) * (ℓ : ℝ) * ((r : ℝ) / Hpr) ≤
              2 * alphaScale (j - 1) * ((v : ℝ) / Hr) + 2 * alphaScale (j - 1) * ((r : ℝ) / Hpr) := by
            have := mul_le_mul_of_nonneg_left hℓ_hi (show 0 ≤ 2 * alphaScale (j - 1) by positivity)
            linarith
          have hcomb_α : -2 * alphaScale j * ((v : ℝ) / Hr) +
              2 * alphaScale (j - 1) * ((v : ℝ) / Hr) +
              (1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) * ((v : ℝ) / Hr) =
              -(1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) * ((v : ℝ) / Hr) := by
            linarith [show 2 * (alphaScale j - alphaScale (j - 1)) * ((v : ℝ) / Hr) =
              2 * (1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) * ((v : ℝ) / Hr) by rw [hα_diff]]
          linarith
        rw [← Real.exp_add, ← Real.exp_add]
        calc _ ≤ Real.exp (Real.log Qjm1 - (1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj) :=
              Real.exp_le_exp.mpr harg
          _ = Qjm1 * Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj) := by
              rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hQjm1_pos]; ring_nf
      calc Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) * ∫ t in Tjr r, ‖Rv v t‖ ^ 2
          ≤ Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) *
              (Real.exp (2 * alphaScale (j - 1) * (ℓ : ℝ) * (r : ℝ) / Hpr) *
                (160 * Real.exp 20 * (T / X + 2 ^ (ℓ + 1) * Y₁) * ((ℓ.factorial : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left (hmult.trans (mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le))
              (Real.exp_pos _).le
        _ ≤ Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) *
              (Real.exp (2 * alphaScale (j - 1) * (ℓ : ℝ) * (r : ℝ) / Hpr) *
                (160 * Real.exp 20 * (2 * (T / X + 1) * Qjm1) *
                  (((ℓ.factorial : ℝ) ^ 2) * Real.exp ((ℓ : ℝ) * Real.log 2)))) := by
            have h1 := mul_le_mul_of_nonneg_left htx_bd (show 0 ≤ 160 * Real.exp 20 by positivity)
            have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (ℓ.factorial : ℝ))
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (Real.exp_pos _).le
            linarith
        _ ≤ Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) *
              (Real.exp (2 * alphaScale (j - 1) * (ℓ : ℝ) * (r : ℝ) / Hpr) *
                (160 * Real.exp 20 * (2 * (T / X + 1) * Qjm1) *
                  (2 * Real.log Qj ^ 2 *
                    Real.exp ((1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) * ((v : ℝ) / Hr))))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hfac_bd (by positivity)) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = 640 * Real.exp 20 * (T / X + 1) * Qjm1 * Real.log Qj ^ 2 *
              (Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) *
                Real.exp (2 * alphaScale (j - 1) * (ℓ : ℝ) * (r : ℝ) / Hpr) *
                Real.exp ((1 / (24 * (j : ℝ) * ((j - 1 : ℕ) : ℝ))) * ((v : ℝ) / Hr))) := by ring
        _ ≤ 640 * Real.exp 20 * (T / X + 1) * Qjm1 * Real.log Qj ^ 2 *
              (Qjm1 * Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj)) :=
            mul_le_mul_of_nonneg_left hexp_α (by positivity)
        _ = 640 * Real.exp 20 * (T / X + 1) * Qjm1 ^ 2 * Real.log Qj ^ 2 *
              Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj) := by ring
    -- Cardinalities of `Vj` and `Vjm1`
    have hHr_le : Hr ≤ 2 * (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) := hHscale_hi j (by omega)
    have hVj_card : (Vj.card : ℝ) ≤ 2 * Hr * Real.log Qj := by
      have h1 : Vj.card ≤ ⌊Hr * Real.log Qj⌋₊ + 1 := by simp only [Vj, Nat.card_Icc]; omega
      have h1r : (Vj.card : ℝ) ≤ (⌊Hr * Real.log Qj⌋₊ : ℝ) + 1 := by exact_mod_cast h1
      have h2 : (⌊Hr * Real.log Qj⌋₊ : ℝ) ≤ Hr * Real.log Qj := Nat.floor_le (by positivity)
      nlinarith
    have hVjm1_card : (Vjm1.card : ℝ) ≤ 2 * Hr * Real.log Qj := by
      have h1 : Vjm1.card ≤ ⌊Hpr * Real.log Qjm1⌋₊ + 1 := by simp only [Vjm1, Nat.card_Icc]; omega
      have h1r : (Vjm1.card : ℝ) ≤ (⌊Hpr * Real.log Qjm1⌋₊ : ℝ) + 1 := by exact_mod_cast h1
      have h2 : (⌊Hpr * Real.log Qjm1⌋₊ : ℝ) ≤ Hpr * Real.log Qjm1 := Nat.floor_le (by positivity)
      have hHpr_le_Hr : Hpr ≤ Hr := by
        refine Nat.cast_le.mpr (max_le_max_left 1 (Nat.ceil_mono ?_))
        have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) this 2) (by positivity)
      have hlog_le : Real.log Qjm1 ≤ Real.log Qj := Real.log_le_log hQjm1_pos (hQjm1_lt_Pj.le.trans hPj_le_Qj)
      nlinarith
    -- Assemble `main_j`
    have hmain_j : 2 * (Vj.card : ℝ) * ∑ v ∈ Vj,
        Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) * ∫ t in Tj j, ‖Rv v t‖ ^ 2 ≤
        (163840 * Real.exp 20 / ((j : ℝ) ^ 2 * P₁)) * (T / X + 1) := by
      have hRv_int : ∀ v ∈ Vj, ∫ t in Tj j, ‖Rv v t‖ ^ 2 ≤ ∑ r ∈ Vjm1, ∫ t in Tjr r, ‖Rv v t‖ ^ 2 := by
        intro v _
        have hRc : Continuous (fun t => ‖Rv v t‖ ^ 2) := by
          refine (dirpoly_cont (Mv v) c fun m hm => ?_).norm.pow 2
          have : X / Real.exp ((v : ℝ) / Hr) ≤ m := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).1)
          exact_mod_cast (show (0 : ℝ) < m by linarith [div_pos hX0 (Real.exp_pos ((v : ℝ) / Hr))])
        have hU_int : IntegrableOn (fun t => ‖Rv v t‖ ^ 2) (⋃ r ∈ Vjm1, Tjr r) :=
          integrableOn_finset_iUnion.mpr fun r _ =>
            (hRc.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set
              (Set.inter_subset_left.trans Set.inter_subset_left)
        exact (setIntegral_mono_set hU_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hTj_cov)).trans
          (setIntegral_biUnion_le_sum Vjm1 Tjr _ (fun _ => sq_nonneg _)
            (fun r _ => hTj_meas.inter
              (isOpen_lt continuous_const (primeBlock_cont P₁ Q₁ f (j - 1) r).norm).measurableSet)
            fun r _ =>
            (hRc.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set
              (Set.inter_subset_left.trans Set.inter_subset_left))
      have hsum_v : ∑ v ∈ Vj, Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) * ∫ t in Tj j, ‖Rv v t‖ ^ 2 ≤
          (Vj.card : ℝ) * (Vjm1.card : ℝ) *
            (640 * Real.exp 20 * (T / X + 1) * Qjm1 ^ 2 * Real.log Qj ^ 2 *
              Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj)) := by
        calc _ ≤ ∑ v ∈ Vj, ∑ r ∈ Vjm1,
                Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) * ∫ t in Tjr r, ‖Rv v t‖ ^ 2 := by
              refine Finset.sum_le_sum fun v hv => ?_
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (hRv_int v hv) (Real.exp_pos _).le
          _ ≤ ∑ _v ∈ Vj, ∑ _r ∈ Vjm1,
                (640 * Real.exp 20 * (T / X + 1) * Qjm1 ^ 2 * Real.log Qj ^ 2 *
                  Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj)) :=
              Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun r hr => hvr_bound v hv r hr
          _ = _ := by simp [mul_assoc]
      have habs := t2_prefactor_absorb hP₀ hlogQ hPQ hj2
      calc 2 * (Vj.card : ℝ) * ∑ v ∈ Vj,
              Real.exp (-2 * alphaScale j * (v : ℝ) / Hr) * ∫ t in Tj j, ‖Rv v t‖ ^ 2
          ≤ 2 * (Vj.card : ℝ) * ((Vj.card : ℝ) * (Vjm1.card : ℝ) *
              (640 * Real.exp 20 * (T / X + 1) * Qjm1 ^ 2 * Real.log Qj ^ 2 *
                Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj))) :=
            mul_le_mul_of_nonneg_left hsum_v (by positivity)
        _ ≤ 2 * (2 * Hr * Real.log Qj) ^ 3 *
              (640 * Real.exp 20 * (T / X + 1) * Qjm1 ^ 2 * Real.log Qj ^ 2 *
                Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj)) := by
            have hc3 : (Vj.card : ℝ) * ((Vj.card : ℝ) * (Vjm1.card : ℝ)) ≤ (2 * Hr * Real.log Qj) ^ 3 := by
              have h1 := mul_le_mul hVj_card hVjm1_card (Nat.cast_nonneg _) (by positivity)
              have h2 := mul_le_mul hVj_card h1 (by positivity) (by positivity)
              linarith [show (2 * Hr * Real.log Qj) * (2 * Hr * Real.log Qj * (2 * Hr * Real.log Qj)) =
                (2 * Hr * Real.log Qj) ^ 3 by ring]
            nlinarith [show 0 ≤ 640 * Real.exp 20 * (T / X + 1) * Qjm1 ^ 2 * Real.log Qj ^ 2 *
              Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj) by positivity]
        _ ≤ 2 * (4 * (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) * Real.log Qj) ^ 3 *
              (640 * Real.exp 20 * (T / X + 1) * Qjm1 ^ 2 * Real.log Qj ^ 2 *
                Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj)) := by
            have h1 : 2 * Hr * Real.log Qj ≤ 4 * (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) * Real.log Qj := by
              nlinarith [show 0 ≤ Real.log Qj by linarith]
            have h3 := pow_le_pow_left₀ (by positivity) h1 3
            nlinarith [show 0 ≤ 640 * Real.exp 20 * (T / X + 1) * Qjm1 ^ 2 * Real.log Qj ^ 2 *
              Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj) by positivity]
        _ = 81920 * Real.exp 20 * (T / X + 1) *
              ((j : ℝ) ^ 6 * P₁ ^ (1 / 4 : ℝ) * Qjm1 ^ 2 * Real.log Qj ^ 5 *
                Real.exp (-(1 / (48 * (j : ℝ) ^ 2)) * Real.log Pj)) := by
            have hP3 : (P₁ ^ (1 / 12 : ℝ)) ^ 3 = P₁ ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]; norm_num
            ring_nf; rw [hP3]; ring
        _ ≤ 81920 * Real.exp 20 * (T / X + 1) * (1 / ((j : ℝ) ^ 2 * P₁)) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
        _ ≤ (163840 * Real.exp 20 / ((j : ℝ) ^ 2 * P₁)) * (T / X + 1) := by
            have : 0 ≤ (Real.exp 20 / ((j : ℝ) ^ 2 * P₁)) * (T / X + 1) := by positivity
            linarith [show 81920 * Real.exp 20 * (T / X + 1) * (1 / ((j : ℝ) ^ 2 * P₁)) =
              81920 * ((Real.exp 20 / ((j : ℝ) ^ 2 * P₁)) * (T / X + 1)) by ring,
              show (163840 * Real.exp 20 / ((j : ℝ) ^ 2 * P₁)) * (T / X + 1) =
              163840 * ((Real.exp 20 / ((j : ℝ) ^ 2 * P₁)) * (T / X + 1)) by ring]
    exact hram.trans (add_le_add hmain_j le_rfl)
  -- Sum over `j ∈ active2` using `∑_{j=2}^{Jmax} 1/j² ≤ 1`
  have hU_int : IntegrableOn (fun t => ‖F t‖ ^ 2) (⋃ j ∈ active2, Tj j) :=
    integrableOn_finset_iUnion.mpr fun j _ =>
      (hF_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set Set.inter_subset_left
  have hsum_inv_sq : ∑ j ∈ active2, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 := by
    calc ∑ j ∈ active2, (1 : ℝ) / (j : ℝ) ^ 2
        ≤ ∑ j ∈ Finset.Icc 2 Jmax, (1 : ℝ) / (j : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ 1 / ((2 - 1 : ℕ) : ℝ) := sum_inv_sq_Icc_le 2 Jmax le_rfl
      _ = 1 := by norm_num
  have hTX_fac : T / X + 1 ≤ T / (X / Q₁) + 1 := by
    linarith [div_le_div_of_nonneg_left (show 0 ≤ T by linarith) (by positivity)
      (div_le_self hX0.le (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Q₁))]
  have hP1_dom : 1 / P₁ ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by
    have hP1_ge1 : (1 : ℝ) ≤ P₁ := by linarith [Real.add_one_le_exp (1 : ℝ), hP_e]
    have hP12_le_P : P₁ ^ (1 / 12 : ℝ) ≤ P₁ := by
      calc P₁ ^ (1 / 12 : ℝ) ≤ P₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1_ge1 (by norm_num)
        _ = P₁ := Real.rpow_one P₁
    calc 1 / P₁ ≤ 1 / P₁ ^ (1 / 12 : ℝ) := div_le_div_of_nonneg_left zero_le_one (by positivity) hP12_le_P
      _ ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) :=
          div_le_div_of_nonneg_right hlogQ_rpow (by positivity)
  have h1e20 : (1 : ℝ) ≤ Real.exp 20 := Real.one_le_exp (by norm_num)
  calc ∫ t in Set.Ioc (-T) T ∩ T2 X P₁ Q₁ f, ‖F t‖ ^ 2
      ≤ ∑ j ∈ active2, ∫ t in Tj j, ‖F t‖ ^ 2 :=
        (setIntegral_mono_set hU_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hcov)).trans
          (setIntegral_biUnion_le_sum active2 Tj _ (fun _ => sq_nonneg _)
            (fun j _ => measurableSet_Ioc.inter ((measurableSet_smallScale P₁ Q₁ f j).inter
              (measurableSet_smallScale P₁ Q₁ f (j - 1)).compl))
            fun j _ =>
            (hF_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set Set.inter_subset_left)
    _ ≤ ∑ j ∈ active2, (1 / (j : ℝ) ^ 2) *
          (163840 * Real.exp 20 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) +
           12800 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) := by
        refine Finset.sum_le_sum fun j hj => (hbound_j j hj).trans ?_
        have h1 : (163840 * Real.exp 20 / ((j : ℝ) ^ 2 * P₁)) * (T / X + 1) ≤
            (1 / (j : ℝ) ^ 2) * (163840 * Real.exp 20 * (T / (X / Q₁) + 1) *
              (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) := by
          rw [show (163840 * Real.exp 20 / ((j : ℝ) ^ 2 * P₁)) * (T / X + 1) =
            (1 / (j : ℝ) ^ 2) * (163840 * Real.exp 20 * (T / X + 1) * (1 / P₁)) by ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left hTX_fac (by positivity)) hP1_dom
              (by positivity) (by positivity)) (by positivity)
        have h2 : (12800 / (j : ℝ) ^ 2) * (T / (X / Q₁) + 1) *
              (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) =
            (1 / (j : ℝ) ^ 2) * (12800 * (T / (X / Q₁) + 1) *
              (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) := by ring
        linarith
    _ = (∑ j ∈ active2, (1 : ℝ) / (j : ℝ) ^ 2) *
          ((163840 * Real.exp 20 + 12800) * (T / (X / Q₁) + 1) *
            (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ 1 * ((163840 * Real.exp 20 + 12800) * (T / (X / Q₁) + 1) *
          (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) :=
        mul_le_mul_of_nonneg_right hsum_inv_sq (by positivity)
    _ ≤ 200000 * Real.exp 20 * (T / (X / Q₁) + 1) *
          (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
        have hlogX_pos : 0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by
          have h100 : (100 : ℝ) ≤ Real.log X := by
            rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hX
          have : 0 < Real.log X := by linarith
          positivity
        have hfac : 0 ≤ (T / (X / Q₁) + 1) := by positivity
        have hterm : 0 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by positivity
        nlinarith [mul_nonneg hfac hterm, mul_nonneg hfac hlogX_pos]

end Erdos67F1H2

theorem OMA.solution :
    OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  obtain ⟨C, P₀, X₁, hC, hmain⟩ := Erdos67F1H2.h2_proof
  refine ⟨C, P₀, max X₁ (Real.exp 1), hC, fun X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT0 hTX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hXe : Real.exp 1 ≤ X := le_trans (le_max_right _ _) hX
  have hlogX1 : 1 ≤ Real.log X := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hXe
  have hT_low : 1 ≤ Real.log X ^ (1 / 15 : ℝ) := Real.one_le_rpow hlogX1 (by norm_num)
  have hT1 : 1 ≤ T := le_trans hT_low hT0
  have hbound := hmain X P₁ Q₁ T hX1 hP₀ hlogQ hPQ hQX hT1 hTX (fun _ => (1 : ℂ)) rfl (fun _ _ => by simp) (fun _ => by simp)
  dsimp only at hbound ⊢
  refine (setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun t ht => ⟨⟨by linarith [ht.1.1], ht.1.2⟩, ht.2⟩)).trans hbound
  refine (Continuous.integrableOn_Ioc (μ := MeasureTheory.volume) (a := -T) (b := T) ?_).mono_set Set.inter_subset_left
  refine (OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.dirpoly_cont _ _ (fun n hn => ?_)).norm.pow 2
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
  exact_mod_cast (show (0 : ℝ) < n by linarith)

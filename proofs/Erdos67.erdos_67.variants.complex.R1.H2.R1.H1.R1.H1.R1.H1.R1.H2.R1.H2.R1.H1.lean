import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`

Proves `H1` (the scale-1 small region `T₁` bound for MRT Proposition A.3) via:
1. A weighted `ℓ²` Mean Value Theorem (`mvt_dirpoly_l2`) on `[X, 4X]` using the exponential kernel.
2. Fine-scale Ramaré factorization on `[P₁, Q₁]` into disjoint blocks `B_v = [P₁, Q₁] ∩ [e^{v/H}, e^{(v+1)/H})`
   with `H = max 1 ⌈P₁^{1/12} / (log Q₁)^{1/3}⌉₊`:
   `F(t) = ∑_{v ∈ V} Q_{1,v}(t) R_v(t) + E(t)`,
   where `E(t)` is supported only on the boundary strips `[X, X e^{1/H}] ∪ (2X, 2X e^{1/H}]`
   and on integers divisible by `p²` for some prime `p ∈ [P₁, Q₁]`.
3. Cauchy–Schwarz + geometric decay of `e^{-v/(4H)}` on the main term, and `mvt_dirpoly_l2`
   on the error term `E(t)`.
-/

open Finset MeasureTheory Set Complex
open scoped Classical
open OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

namespace Erdos67F1H1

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

private def smallScale (P₁ Q₁ : ℝ) (f : ℕ → ℂ) (j : ℕ) (t : ℝ) : Prop :=
  let H : ℝ := (Hscale P₁ Q₁ j : ℝ)
  ∀ v : ℕ, ‖primeBlock P₁ Q₁ f j v t‖ ≤
    Real.exp (-((1 / 6 : ℝ) - 1 / (24 * (j : ℝ))) * (v : ℝ) / H)

private def T1 (P₁ Q₁ : ℝ) (f : ℕ → ℂ) : Set ℝ :=
  {t | smallScale P₁ Q₁ f 1 t}

private lemma primeBlock_cont (P₁ Q₁ : ℝ) (f : ℕ → ℂ) (j v : ℕ) :
    Continuous (primeBlock P₁ Q₁ f j v) := by
  apply dirpoly_cont
  intro p hp
  exact (Finset.mem_filter.mp hp).2.1.pos

private lemma measurableSet_smallScale (P₁ Q₁ : ℝ) (f : ℕ → ℂ) (j : ℕ) :
    MeasurableSet {t : ℝ | smallScale P₁ Q₁ f j t} := by
  have heq : {t : ℝ | smallScale P₁ Q₁ f j t} =
      ⋂ v : ℕ, {t : ℝ | ‖primeBlock P₁ Q₁ f j v t‖ ≤
        Real.exp (-((1 / 6 : ℝ) - 1 / (24 * (j : ℝ))) * (v : ℝ) / (Hscale P₁ Q₁ j : ℝ))} := by
    ext t; simp [smallScale]
  rw [heq]
  exact MeasurableSet.iInter fun v =>
    (isClosed_le (primeBlock_cont P₁ Q₁ f j v).norm continuous_const).measurableSet

private lemma measurableSet_T1 (P₁ Q₁ : ℝ) (f : ℕ → ℂ) : MeasurableSet (T1 P₁ Q₁ f) :=
  measurableSet_smallScale P₁ Q₁ f 1

/- ## Section 1: Weighted `ℓ²` Mean Value Theorem on `[X, 4X]` -/

private lemma log_dist_lower4 (X : ℝ) (hX : 1 ≤ X) (m n : ℕ)
    (hm1 : X ≤ m) (hm2 : (m : ℝ) ≤ 4 * X) (hn1 : X ≤ n) (hn2 : (n : ℝ) ≤ 4 * X) :
    |(m : ℝ) - n| / (4 * X) ≤ |Real.log ((m : ℝ) / n)| := by
  have hX0 : 0 < X := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  rw [Real.log_div hm0.ne' hn0.ne']
  rcases le_total (n : ℝ) m with hnm | hmn
  · rw [abs_of_nonneg (sub_nonneg.mpr hnm),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn0 hnm))]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn0 hm0)
    rw [Real.log_div hn0.ne' hm0.ne'] at hlog
    have hstep : 1 - (n : ℝ) / m ≤ Real.log m - Real.log n := by linarith
    have hstep2 : ((m : ℝ) - n) / (4 * X) ≤ 1 - (n : ℝ) / m := by
      rw [one_sub_div hm0.ne']
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hnm) hm0 hm2
    exact hstep2.trans hstep
  · rw [abs_of_nonpos (sub_nonpos.mpr hmn),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hm0 hmn))]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
    rw [Real.log_div hm0.ne' hn0.ne'] at hlog
    have hstep : 1 - (m : ℝ) / n ≤ Real.log n - Real.log m := by linarith
    have hstep2 : -((m : ℝ) - n) / (4 * X) ≤ 1 - (m : ℝ) / n := by
      rw [one_sub_div hn0.ne', neg_sub]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hmn) hn0 hn2
    simpa [neg_div] using hstep2.trans hstep

set_option maxHeartbeats 800000 in
/-- Weighted `ℓ²` Mean Value Theorem on `[X, 4X]`. -/
lemma mvt_dirpoly_l2 (X A : ℝ) (hX : 1 ≤ X) (hA : 0 < A) (a : ℕ → ℂ) :
    ∫ t in (-A)..A,
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, a n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      80 * (A / X + 1) * ((1 / X) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, ‖a n‖ ^ 2) := by
  have hX0 : 0 < X := by linarith
  set I := Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊ with hI
  set F : ℝ → ℂ := fun t => ∑ n ∈ I, a n * (n : ℂ) ^ (-(1 + Complex.I * t))
  have hmem_bounds : ∀ n ∈ I, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 4 * X ∧ 0 < n := by
    intro n hn
    have h1 : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
    have h2 : (n : ℝ) ≤ 4 * X :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) (Nat.floor_le (by linarith))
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
      have hn1 : (1 : ℝ) ≤ n := le_trans hX (hmem_bounds n hn).1
      have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
      nlinarith [norm_nonneg (a n)]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  obtain ⟨B, hB0, hFB⟩ := hF_bd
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
      have h1 : -1 ≤ -|t| / A := by
        rw [le_div_iff₀ hA]; linarith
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
  -- Bound the double sum via AM-GM: ‖a m‖ * ‖a n‖ ≤ (‖a m‖^2 + ‖a n‖^2) / 2
  set K : ℕ → ℕ → ℝ := fun m n =>
    (1 : ℝ) / (1 + (A / (4 * X) * |(n : ℝ) - m|) ^ 2)
  have hK_symm : ∀ m n, K m n = K n m := fun m n => by
    simp only [K, abs_sub_comm]
  have hterm : ∀ m ∈ I, ∀ n ∈ I,
      ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re *
        (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2)) ≤
      (A / X ^ 2) * ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) * K m n) := by
    intro m hm n hn
    have ⟨hm1, hm2, _⟩ := hmem_bounds m hm
    have ⟨hn1, hn2, _⟩ := hmem_bounds n hn
    have hre : ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re ≤
        (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / (2 * X ^ 2) := by
      calc ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re
          ≤ ‖(a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))‖ := Complex.re_le_norm _
        _ = ‖a m‖ * ‖a n‖ / ((m : ℝ) * n) := by
            rw [norm_div, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast,
              Complex.norm_natCast]
        _ ≤ ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) / (X * X) := by
            have ham : ‖a m‖ * ‖a n‖ ≤ (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]
            exact div_le_div₀ (by positivity) ham (by positivity)
              (mul_le_mul hm1 hn1 hX0.le (by linarith))
        _ = (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / (2 * X ^ 2) := by ring
    have hlog : |(n : ℝ) - m| / (4 * X) ≤ |Real.log ((n : ℝ) / m)| :=
      log_dist_lower4 X hX n m hn1 hn2 hm1 hm2
    have hden : (A / (4 * X) * |(n : ℝ) - m|) ^ 2 ≤ (A * Real.log ((n : ℝ) / m)) ^ 2 := by
      have h1 : A / (4 * X) * |(n : ℝ) - m| ≤ A * |Real.log ((n : ℝ) / m)| := by
        have := mul_le_mul_of_nonneg_left hlog hA.le
        linarith [show A / (4 * X) * |(n : ℝ) - m| = A * (|(n : ℝ) - m| / (4 * X)) by ring]
      have h2 : 0 ≤ A / (4 * X) * |(n : ℝ) - m| := by positivity
      rw [show (A * Real.log ((n : ℝ) / m)) ^ 2 = (A * |Real.log ((n : ℝ) / m)|) ^ 2 by
        rw [mul_pow, mul_pow, sq_abs]]
      nlinarith
    have hfrac : 2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2) ≤ 2 * A * K m n := by
      rw [show 2 * A * K m n = 2 * A / (1 + (A / (4 * X) * |(n : ℝ) - m|) ^ 2) by
        simp [K]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    calc ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re *
          (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2))
        ≤ ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / (2 * X ^ 2)) *
            (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2)) :=
          mul_le_mul_of_nonneg_right hre (by positivity)
      _ ≤ ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / (2 * X ^ 2)) * (2 * A * K m n) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (A / X ^ 2) * ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) * K m n) := by ring
  have hinner : ∀ m ∈ I, ∑ n ∈ I, K m n ≤ 3 + 4 * Real.pi * X / A := by
    intro m hm
    set c := A / (4 * X) with hc
    have hc0 : 0 < c := by positivity
    set N := ⌊4 * X⌋₊ with hN
    have hsplit : ∑ n ∈ I, K m n ≤
        1 + 2 * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (c * k) ^ 2) := by
      have hsub : I ⊆ {m} ∪ (Finset.Icc 1 N).image (fun k => m + k) ∪
          (Finset.Icc 1 (min N m)).image (fun k => m - k) := by
        intro n hn
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
        rcases lt_trichotomy n m with hlt | rfl | hgt
        · right; refine ⟨m - n, ⟨by omega, le_min ?_ (by omega)⟩, by omega⟩
          have := (Finset.mem_Icc.mp hm).2; omega
        · left; left; rfl
        · left; right; refine ⟨n - m, ⟨by omega, ?_⟩, by omega⟩
          have := (Finset.mem_Icc.mp hn).2; omega
      calc ∑ n ∈ I, K m n
          ≤ ∑ n ∈ ({m} ∪ (Finset.Icc 1 N).image (fun k => m + k) ∪
              (Finset.Icc 1 (min N m)).image (fun k => m - k)), K m n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by simp [K]; positivity)
        _ ≤ K m m +
            ∑ n ∈ (Finset.Icc 1 N).image (fun k => m + k), K m n +
            ∑ n ∈ (Finset.Icc 1 (min N m)).image (fun k => m - k), K m n := by
            have hu : ∀ s₁ s₂ : Finset ℕ,
                ∑ n ∈ s₁ ∪ s₂, K m n ≤ ∑ n ∈ s₁, K m n + ∑ n ∈ s₂, K m n := by
              intro s₁ s₂
              have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun n => K m n)
              have hnn : 0 ≤ ∑ n ∈ s₁ ∩ s₂, K m n :=
                Finset.sum_nonneg (fun _ _ => by simp [K]; positivity)
              linarith
            have h1 := hu ({m} ∪ (Finset.Icc 1 N).image (fun k => m + k))
              ((Finset.Icc 1 (min N m)).image (fun k => m - k))
            have h2 := hu {m} ((Finset.Icc 1 N).image (fun k => m + k))
            simp only [Finset.sum_singleton] at h2
            linarith
        _ ≤ 1 + ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (c * k) ^ 2) +
            ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (c * k) ^ 2) := by
            have h0 : K m m = 1 := by simp [K]
            have hplus : ∑ n ∈ (Finset.Icc 1 N).image (fun k => m + k), K m n ≤
                ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (c * k) ^ 2) := by
              refine (Finset.sum_image_le_of_nonneg (fun _ _ => by simp [K]; positivity)).trans
                (le_of_eq ?_)
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [K, hc, Nat.cast_add, add_sub_cancel_left,
                abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
            have hminus : ∑ n ∈ (Finset.Icc 1 (min N m)).image (fun k => m - k), K m n ≤
                ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (c * k) ^ 2) := by
              refine (Finset.sum_image_le_of_nonneg (fun _ _ => by simp [K]; positivity)).trans ?_
              have hmin_eq : ∑ k ∈ Finset.Icc 1 (min N m), K m (m - k) =
                  ∑ k ∈ Finset.Icc 1 (min N m), (1 : ℝ) / (1 + (c * k) ^ 2) := by
                refine Finset.sum_congr rfl fun k hk => ?_
                have hkm : k ≤ m := le_trans (Finset.mem_Icc.mp hk).2 (min_le_right _ _)
                simp only [K, hc, Nat.cast_sub hkm, show (m : ℝ) - k - m = -(k : ℝ) by ring,
                  abs_neg, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
              rw [hmin_eq]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (min_le_left _ _)) (fun _ _ _ => by positivity)
            linarith
        _ = 1 + 2 * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (c * k) ^ 2) := by ring
    have htail := sum_inv_one_add_sq_le c hc0 N
    have hc_eq : Real.pi / (2 * c) = 2 * Real.pi * X / A := by
      rw [hc]; field_simp; ring
    have hc_eq2 : 2 * (2 * Real.pi * X / A) = 4 * Real.pi * X / A := by ring
    linarith
  have hsum_bd : ∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2 ≤
      (2 * A / X ^ 2) * (3 + 4 * Real.pi * X / A) * ∑ m ∈ I, ‖a m‖ ^ 2 := by
    rw [hexpand]
    calc ∑ m ∈ I, ∑ n ∈ I,
            ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re *
              (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2))
        ≤ ∑ m ∈ I, ∑ n ∈ I, (A / X ^ 2) * ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) * K m n) :=
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hterm m hm n hn
      _ = (A / X ^ 2) * (∑ m ∈ I, ∑ n ∈ I, ‖a m‖ ^ 2 * K m n +
            ∑ m ∈ I, ∑ n ∈ I, ‖a n‖ ^ 2 * K m n) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => by ring
      _ = (2 * A / X ^ 2) * ∑ m ∈ I, ‖a m‖ ^ 2 * ∑ n ∈ I, K m n := by
          have hswap : ∑ m ∈ I, ∑ n ∈ I, ‖a n‖ ^ 2 * K m n =
              ∑ m ∈ I, ∑ n ∈ I, ‖a m‖ ^ 2 * K m n := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
            rw [hK_symm]
          rw [hswap]
          simp_rw [← Finset.mul_sum]
          ring
      _ ≤ (2 * A / X ^ 2) * ∑ m ∈ I, ‖a m‖ ^ 2 * (3 + 4 * Real.pi * X / A) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m hm =>
              mul_le_mul_of_nonneg_left (hinner m hm) (sq_nonneg _))
            (by positivity)
      _ = (2 * A / X ^ 2) * (3 + 4 * Real.pi * X / A) * ∑ m ∈ I, ‖a m‖ ^ 2 := by
          rw [← Finset.sum_mul]; ring
  have hfinal : Real.exp 1 * ((2 * A / X ^ 2) * (3 + 4 * Real.pi * X / A) * ∑ m ∈ I, ‖a m‖ ^ 2) ≤
      80 * (A / X + 1) * ((1 / X) * ∑ m ∈ I, ‖a m‖ ^ 2) := by
    have hcoef : Real.exp 1 * ((2 * A / X ^ 2) * (3 + 4 * Real.pi * X / A)) ≤
        80 * (A / X + 1) * (1 / X) := by
      have heq : (2 * A / X ^ 2) * (3 + 4 * Real.pi * X / A) =
          (6 * (A / X) + 8 * Real.pi) * (1 / X) := by
        field_simp; ring
      rw [heq, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hpi : Real.pi ≤ 3.15 := by linarith [Real.pi_lt_d2]
      have hAX : 0 ≤ A / X := div_nonneg hA.le hX0.le
      have hpos : 0 ≤ 6 * (A / X) + 8 * Real.pi := by positivity
      nlinarith
    have hS0 : 0 ≤ ∑ m ∈ I, ‖a m‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc Real.exp 1 * ((2 * A / X ^ 2) * (3 + 4 * Real.pi * X / A) * ∑ m ∈ I, ‖a m‖ ^ 2)
        = (Real.exp 1 * ((2 * A / X ^ 2) * (3 + 4 * Real.pi * X / A))) * ∑ m ∈ I, ‖a m‖ ^ 2 := by
          ring
      _ ≤ (80 * (A / X + 1) * (1 / X)) * ∑ m ∈ I, ‖a m‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef hS0
      _ = 80 * (A / X + 1) * ((1 / X) * ∑ m ∈ I, ‖a m‖ ^ 2) := by ring
  exact hstep1.trans ((mul_le_mul_of_nonneg_left hsum_bd (Real.exp_pos 1).le).trans hfinal)

/- ## Section 2: Elementary Analytic & Combinatorial Helpers -/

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

private lemma one_sub_exp_neg_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : (1 - x / 2) * Real.exp x ≥ (1 - x / 2) * (1 + x) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : (1 - x / 2) * (1 + x) ≥ 1 := by nlinarith
  have h4 : 1 - x / 2 ≥ Real.exp (-x) := by
    rw [Real.exp_neg]
    have hexp : 0 < Real.exp x := Real.exp_pos x
    rw [ge_iff_le, inv_le_comm₀ hexp (by linarith)]
    -- wait: 1 / (1 - x/2) ≤ exp x iff 1 ≤ (1 - x/2) * exp x
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  linarith

private lemma sum_inv_sq_Icc_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
  rcases lt_or_ge b a with hlt | hle
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have htel : ∀ k ∈ Finset.Icc a b,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := le_trans ha (Finset.mem_Icc.mp hk).1
      have hk0 : (0 : ℝ) < k := by positivity
      have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        have : 1 ≤ k - 1 := by omega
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
            simp only [Nat.add_sub_cancel]
            ring
      _ ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
          linarith

private lemma geom_sum_exp_le (H : ℝ) (hH : 1 ≤ H) (v₀ v₁ : ℕ) :
    ∑ v ∈ Finset.Icc v₀ v₁, Real.exp (-(v : ℝ) / (4 * H)) ≤
      8 * H * Real.exp (-(v₀ : ℝ) / (4 * H)) := by
  set r : ℝ := Real.exp (-(1 : ℝ) / (4 * H))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; linarith [div_pos zero_lt_one (show 0 < 4 * H by linarith)])
  have h1mr : 1 / (8 * H) ≤ 1 - r := by
    have h := one_sub_exp_neg_ge (x := 1 / (4 * H)) (by positivity)
      (by rw [div_le_one (by linarith)]; linarith)
    have h1 : (1 : ℝ) / (8 * H) = 1 / (4 * H) / 2 := by ring
    have h2 : Real.exp (-(1 / (4 * H))) = r := by simp [r, neg_div]
    linarith
  rcases lt_or_ge v₁ v₀ with hlt | hle
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hrew : ∑ v ∈ Finset.Icc v₀ v₁, Real.exp (-(v : ℝ) / (4 * H)) =
        Real.exp (-(v₀ : ℝ) / (4 * H)) * ∑ k ∈ Finset.range (v₁ - v₀ + 1), r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun v _ => v - v₀) ?_ ?_ ?_ ?_
      · intro v hv; simp only [Finset.mem_range, Finset.mem_Icc] at hv ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨v₀ + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro v hv
        have hv0 : v₀ ≤ v := (Finset.mem_Icc.mp hv).1
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        rw [Nat.cast_sub hv0]
        field_simp; ring
    rw [hrew, geom_sum_eq hr_lt1.ne]
    have hnum : r ^ (v₁ - v₀ + 1) - 1 ≥ -1 := by
      have : 0 ≤ r ^ (v₁ - v₀ + 1) := pow_nonneg hr_pos.le _
      linarith
    have hfrac : (r ^ (v₁ - v₀ + 1) - 1) / (r - 1) ≤ 1 / (1 - r) := by
      have hr1 : r - 1 ≠ 0 := by linarith
      have hr2 : 1 - r ≠ 0 := by linarith
      rw [show (r ^ (v₁ - v₀ + 1) - 1) / (r - 1) = (1 - r ^ (v₁ - v₀ + 1)) / (1 - r) by
        field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (v₁ - v₀ + 1)]) (by linarith)
    have hinv : 1 / (1 - r) ≤ 8 * H := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left h1mr (show (0 : ℝ) ≤ 8 * H by linarith)
      have hmul : 8 * H * (1 / (8 * H)) = 1 := by field_simp
      linarith
    have hbound : (r ^ (v₁ - v₀ + 1) - 1) / (r - 1) ≤ 8 * H := hfrac.trans hinv
    calc Real.exp (-(v₀ : ℝ) / (4 * H)) * ((r ^ (v₁ - v₀ + 1) - 1) / (r - 1))
        ≤ Real.exp (-(v₀ : ℝ) / (4 * H)) * (8 * H) :=
          mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
      _ = 8 * H * Real.exp (-(v₀ : ℝ) / (4 * H)) := by ring

private lemma Pscale_gt_Q1 {P₁ Q₁ : ℝ} (hP : Real.exp 1 ≤ P₁) (hPQ : P₁ ≤ Q₁)
    {j : ℕ} (hj : 2 ≤ j) : Q₁ < Pscale P₁ Q₁ j := by
  have hj1 : j ≠ 1 := by omega
  simp only [Pscale, hj1, ↓reduceIte]
  have hQ0 : 0 < Q₁ := lt_of_lt_of_le (Real.exp_pos 1) (hP.trans hPQ)
  have hlogP : 1 ≤ Real.log P₁ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hP
  have hlogQ : 1 ≤ Real.log Q₁ := le_trans hlogP (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) hP) hPQ)
  have hj_pow : (2 : ℝ) ≤ (j : ℝ) ^ (4 * j) := by
    have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
    calc (2 : ℝ) ≤ (j : ℝ) := hj2
      _ = (j : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (j : ℝ) ^ (4 * j) := pow_le_pow_right₀ (by linarith) (by omega)
  have hlogQ_pow : Real.log Q₁ ≤ Real.log Q₁ ^ (j - 1) := by
    calc Real.log Q₁ = Real.log Q₁ ^ 1 := (pow_one _).symm
      _ ≤ Real.log Q₁ ^ (j - 1) := pow_le_pow_right₀ hlogQ (by omega)
  have hgt : Real.log Q₁ < (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by
    have h1 : 2 * Real.log Q₁ ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) :=
      mul_le_mul hj_pow hlogQ_pow (by linarith) (by positivity)
    have h2 : (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) ≤
        (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ :=
      le_mul_of_one_le_right (by positivity) hlogP
    linarith
  nth_rw 1 [← Real.exp_log hQ0]
  exact Real.exp_lt_exp.mpr hgt

/- ## Section 3: Main Theorem `H1` -/

set_option maxHeartbeats 1600000 in
private def H1gen : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T → T ≤ X →
    let P : ℕ → ℝ := fun j => if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    let Q : ℕ → ℝ := fun j => if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j}
    let H : ℝ := (max 1 ⌈P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)⌉₊ : ℕ)
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∫ t in Set.Ioc (-T) T ∩ {t | ∀ v : ℕ,
        ‖∑ p ∈ (Finset.Icc ⌈P₁⌉₊ ⌊Q₁⌋₊).filter (fun p : ℕ => p.Prime ∧
            Real.exp ((v : ℝ) / H) ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (((v + 1 : ℕ) : ℝ) / H)),
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-(v : ℝ) / (8 * H))},
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
        1 / Real.log X ^ (1 / 50 : ℝ))

set_option maxHeartbeats 1600000 in
theorem h1_proof : H1gen := by
  refine ⟨25000, 10000, Real.exp 4, by norm_num, ?_⟩
  intro X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT1 hTX
  dsimp only
  intro f hf1 hfm hfb
  have hS_goal : {n : ℕ | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))} =
      typicalSet X P₁ Q₁ := by
    ext n; simp only [typicalSet, activeScale, Pscale, Qscale, Set.mem_ofPred_eq, and_imp]
  rw [hS_goal]
  have hT1_eq : ∫ t in Set.Ioc (-T) T ∩ {t : ℝ | ∀ v : ℕ,
        ‖∑ p ∈ (Finset.Icc ⌈P₁⌉₊ ⌊Q₁⌋₊).filter (fun p : ℕ => p.Prime ∧
            Real.exp ((v : ℝ) / ((max 1 ⌈P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)⌉₊ : ℕ) : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < Real.exp (((v + 1 : ℕ) : ℝ) / ((max 1 ⌈P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)⌉₊ : ℕ) : ℝ))),
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤
        Real.exp (-(v : ℝ) / (8 * ((max 1 ⌈P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)⌉₊ : ℕ) : ℝ)))},
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, (typicalSet X P₁ Q₁).indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 =
      ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f,
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, (typicalSet X P₁ Q₁).indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 := by
    refine setIntegral_congr_set (Filter.Eventually.of_forall fun t => ?_)
    simp only [T1, smallScale, primeBlock, Hscale, Pscale, Qscale, ↓reduceIte,
      Nat.cast_one, one_pow, one_mul, eq_iff_iff]
    refine and_congr_right fun _ => forall_congr' fun v => ?_
    have hcoef : -(v : ℝ) / (8 * ((max 1 ⌈P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)⌉₊ : ℕ) : ℝ)) =
        -((1 / 6 : ℝ) - 1 / (24 * 1)) * (v : ℝ) /
          ((max 1 ⌈P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)⌉₊ : ℕ) : ℝ) := by ring
    rw [hcoef]
  rw [hT1_eq]
  have hX_e : Real.exp 1 ≤ X := le_trans (Real.exp_le_exp.mpr (by norm_num)) hX
  have hX1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hX_e
  have hX0 : 0 < X := by linarith
  have hP_e : Real.exp 1 ≤ P₁ := le_trans (by linarith [Real.exp_one_lt_d9]) hP₀
  have hP0 : 0 < P₁ := by linarith
  have hQ0 : 0 < Q₁ := by linarith
  have hlogP1 : 1 ≤ Real.log P₁ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hP_e
  have hlogQ1 : 1 ≤ Real.log Q₁ := le_trans hlogP1 (Real.log_le_log hP0 hPQ)
  have hlogX4 : 4 ≤ Real.log X := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hX
  have hlogX0 : 0 < Real.log X := by linarith
  have hQ_le_X : Q₁ ≤ X := by
    have hsq : Real.sqrt (Real.log X) ≤ Real.log X := by
      have h1 : 1 ≤ Real.log X := by linarith
      calc Real.sqrt (Real.log X) ≤ Real.sqrt (Real.log X * Real.log X) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.log X := Real.sqrt_mul_self (by linarith)
    calc Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) := hQX
      _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr hsq
      _ = X := Real.exp_log hX0
  -- Scale-1 fine subdivision parameters
  set H : ℕ := Hscale P₁ Q₁ 1 with hH_def
  set Hr : ℝ := (H : ℝ) with hHr_def
  have hlogQ_rpow : 1 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) := Real.one_le_rpow hlogQ1 (by norm_num)
  have hlogQ_1440 : Real.log Q₁ ^ (1 / 3 : ℝ) ≤ P₁ ^ (1 / 1440 : ℝ) := by
    have h1 : (Real.log Q₁ ^ (480 : ℕ)) ^ (1 / 1440 : ℝ) ≤ P₁ ^ (1 / 1440 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hlogQ (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at h1
    norm_num at h1
    exact h1
  set Hraw : ℝ := P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
  have hHraw_ge2 : 2 ≤ Hraw := by
    have h1 : P₁ ^ (119 / 1440 : ℝ) ≤ Hraw := by
      calc P₁ ^ (119 / 1440 : ℝ)
          = P₁ ^ (1 / 12 : ℝ) / P₁ ^ (1 / 1440 : ℝ) := by
            rw [← Real.rpow_sub hP0]; norm_num
        _ ≤ P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlogQ_1440
    have h2 : (2 : ℝ) ≤ P₁ ^ (119 / 1440 : ℝ) := by
      have hpow : (2 : ℝ) ^ (1440 : ℕ) ≤ P₁ ^ (119 : ℕ) := by
        calc (2 : ℝ) ^ (1440 : ℕ) ≤ ((2 : ℝ) ^ (13 : ℕ)) ^ (119 : ℕ) := by
              rw [← pow_mul]
              exact pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ (10000 : ℝ) ^ (119 : ℕ) := pow_le_pow_left₀ (by positivity) (by norm_num) 119
          _ ≤ P₁ ^ (119 : ℕ) := pow_le_pow_left₀ (by positivity) hP₀ 119
      have hrp : ((2 : ℝ) ^ (1440 : ℕ)) ^ (1 / 1440 : ℝ) ≤ (P₁ ^ (119 : ℕ)) ^ (1 / 1440 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast P₁, ← Real.rpow_mul hP0.le] at hrp
      norm_num at hrp
      exact hrp
    linarith
  have hH_ge2 : 2 ≤ H := by
    have hc : 2 ≤ ⌈Hraw⌉₊ := by
      have : (2 : ℝ) ≤ (⌈Hraw⌉₊ : ℝ) := hHraw_ge2.trans (Nat.le_ceil _)
      exact_mod_cast this
    rw [hH_def]; simp only [Hscale, Nat.cast_one, one_pow, one_mul]
    exact le_trans hc (le_max_right 1 _)
  have hHr_ge2 : (2 : ℝ) ≤ Hr := by rw [hHr_def]; exact_mod_cast hH_ge2
  have hHr_pos : 0 < Hr := by linarith
  have hHraw_le_H : Hraw ≤ Hr := by
    have : ⌈Hraw⌉₊ ≤ H := by
      rw [hH_def]; simp only [Hscale, Nat.cast_one, one_pow, one_mul]
      exact le_max_right 1 _
    rw [hHr_def]; exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hH_le_2Hraw : Hr ≤ 2 * Hraw := by
    have hmax : H = ⌈Hraw⌉₊ := by
      rw [hH_def]; simp only [Hscale, Nat.cast_one, one_pow, one_mul]
      exact max_eq_right (Nat.one_le_ceil_iff.mpr (by linarith))
    rw [hHr_def, hmax]
    have hceil_lt : (⌈Hraw⌉₊ : ℝ) < Hraw + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hinvH_le : 1 / Hr ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by
    calc 1 / Hr ≤ 1 / Hraw := div_le_div_of_nonneg_left zero_le_one (by linarith) hHraw_le_H
      _ = Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by simp [Hraw]
  have hexp_1H_le2 : Real.exp (1 / Hr) ≤ 2 := by
    have h := exp_le_one_add_two_mul (x := 1 / Hr) (by positivity)
      (by rw [div_le_iff₀ hHr_pos]; linarith)
    have h2 : 2 * (1 / Hr) ≤ 1 := by rw [mul_one_div, div_le_one hHr_pos]; linarith
    linarith
  -- Index sets and Ramaré decomposition
  set I : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊
  set J : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊
  set Pset : Finset ℕ := (Finset.Icc ⌈P₁⌉₊ ⌊Q₁⌋₊).filter Nat.Prime
  set v₀ : ℕ := ⌊Hr * Real.log P₁⌋₊
  set v₁ : ℕ := ⌊Hr * Real.log Q₁⌋₊
  set V : Finset ℕ := Finset.Icc v₀ v₁
  set B : ℕ → Finset ℕ := fun v =>
    (Finset.Icc ⌈P₁⌉₊ ⌊Q₁⌋₊).filter
      (fun p : ℕ => p.Prime ∧ Real.exp ((v : ℝ) / Hr) ≤ (p : ℝ) ∧
        (p : ℝ) < Real.exp (((v + 1 : ℕ) : ℝ) / Hr))
  set M : ℕ → Finset ℕ := fun v =>
    Finset.Icc ⌈X / Real.exp ((v : ℝ) / Hr)⌉₊ ⌊2 * X / Real.exp ((v : ℝ) / Hr)⌋₊
  set S' : Set ℕ :=
    {m : ℕ | ∀ j : ℕ, 2 ≤ j → activeScale X Q₁ j →
      ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ Pscale P₁ Q₁ j ≤ q ∧ (q : ℝ) ≤ Qscale Q₁ j}
  set D₁ : ℕ → Finset ℕ := fun n => Pset.filter (fun p => p ∣ n)
  set ω₁ : ℕ → ℕ := fun n => (D₁ n).card
  set c : ℕ → ℂ := fun m =>
    if m ∈ S' then f m / ((ω₁ m + 1 : ℕ) : ℂ) else 0
  set R : ℕ → ℝ → ℂ := fun v t =>
    ∑ m ∈ M v, c m * (m : ℂ) ^ (-(1 + Complex.I * t))
  set F : ℝ → ℂ := fun t =>
    ∑ n ∈ I, (typicalSet X P₁ Q₁).indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))
  set Main : ℝ → ℂ := fun t => ∑ v ∈ V, primeBlock P₁ Q₁ f 1 v t * R v t
  -- Note `primeBlock P₁ Q₁ f 1 v t = ∑ p ∈ B v, f p * (p : ℂ) ^ (-(1 + Complex.I * t))`
  have hQ_eq : ∀ v t, primeBlock P₁ Q₁ f 1 v t =
      ∑ p ∈ B v, f p * (p : ℂ) ^ (-(1 + Complex.I * t)) := fun v t => by
    simp only [primeBlock, Pscale, Qscale, ↓reduceIte, B, H, Hr]
  -- Every prime `p ∈ Pset` belongs to `B v` for a unique `v ∈ V`, namely `v = ⌊Hr * log p⌋₊`
  have hB_part : ∀ p ∈ Pset, ∃! v, v ∈ V ∧ p ∈ B v := by
    intro p hp
    have ⟨hp_icc, hp_pr⟩ := Finset.mem_filter.mp hp
    have hp_lo : P₁ ≤ (p : ℝ) := le_trans (Nat.le_ceil P₁) (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).1)
    have hp_hi : (p : ℝ) ≤ Q₁ := le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).2) (Nat.floor_le hQ0.le)
    have hp_pos : (0 : ℝ) < p := by linarith
    set vp := ⌊Hr * Real.log (p : ℝ)⌋₊
    have hlogp_lo : Real.log P₁ ≤ Real.log (p : ℝ) := Real.log_le_log hP0 hp_lo
    have hlogp_hi : Real.log (p : ℝ) ≤ Real.log Q₁ := Real.log_le_log hp_pos hp_hi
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
    have h1' : (v : ℝ) ≤ Hr * Real.log (p : ℝ) := by
      rw [div_le_iff₀ hHr_pos] at h1; linarith
    have h2' : Hr * Real.log (p : ℝ) < (v : ℝ) + 1 := by
      rw [lt_div_iff₀ hHr_pos] at h2; push_cast at h2; linarith
    exact (Nat.floor_eq_iff (mul_nonneg hHr_pos.le (by linarith))).mpr ⟨h1', h2'⟩ |>.symm
  -- Product `p * m` for `p ∈ B v`, `m ∈ M v` lies in `J`
  have hpm_mem_J : ∀ v ∈ V, ∀ p ∈ B v, ∀ m ∈ M v, p * m ∈ J := by
    intro v _ p hp m hm
    have ⟨_, _, hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hm1 : X / Real.exp ((v : ℝ) / Hr) ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).1)
    have hm2 : (m : ℝ) ≤ 2 * X / Real.exp ((v : ℝ) / Hr) :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2) (Nat.floor_le (by positivity))
    have hlo : X ≤ ((p * m : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      calc X = Real.exp ((v : ℝ) / Hr) * (X / Real.exp ((v : ℝ) / Hr)) := by
            field_simp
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
  -- Define the exact coefficient of `n` in `Main(t)` and the error coefficient `e(n)`
  set coeffMain : ℕ → ℂ := fun n =>
    ∑ v ∈ V, ∑ p ∈ B v, if p ∣ n ∧ n / p ∈ M v then f p * c (n / p) else 0
  set e : ℕ → ℂ := fun n =>
    (if n ∈ I then (typicalSet X P₁ Q₁).indicator f n else 0) - coeffMain n
  -- Algebraic identity: `F t - Main t = ∑ n ∈ J, e n * n ^ (-(1 + I * t))`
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
      refine Finset.sum_congr rfl fun m hm => ?_
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
      have hm_pos : (0 : ℝ) < m := by
        have : X / Real.exp ((v : ℝ) / Hr) ≤ m :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).1)
        linarith [div_pos hX0 (Real.exp_pos ((v : ℝ) / Hr))]
      have hcpow : ((p * m : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) =
          (p : ℂ) ^ (-(1 + Complex.I * t)) * (m : ℂ) ^ (-(1 + Complex.I * t)) := by
        rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          Complex.mul_cpow_ofReal_nonneg hp_pos.le hm_pos.le]
      rw [hcpow]; ring
    rw [h1]
    symm
    simp only [coeffMain]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.1.pos
    have hinner_eq : ∑ n ∈ J, (if p ∣ n ∧ n / p ∈ M v then f p * c (n / p) else 0) *
        (n : ℂ) ^ (-(1 + Complex.I * t)) =
        ∑ m ∈ M v, f p * c m * ((p * m : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun n _ => n / p) ?_ ?_ ?_ ?_
      · intro n hn; exact (Finset.mem_filter.mp hn).2.2
      · intro n₁ hn₁ n₂ hn₂ hdiv
        have h1d := (Finset.mem_filter.mp hn₁).2.1
        have h2d := (Finset.mem_filter.mp hn₂).2.1
        rw [← Nat.mul_div_cancel' h1d, ← Nat.mul_div_cancel' h2d, hdiv]
      · intro m hm
        refine ⟨p * m, Finset.mem_filter.mpr ⟨hpm_mem_J v hv p hp m hm, dvd_mul_right p m, ?_⟩,
          Nat.mul_div_cancel_left m hp_pos⟩
        simpa [Nat.mul_div_cancel_left m hp_pos] using hm
      · intro n hn
        have hd := (Finset.mem_filter.mp hn).2.1
        rw [Nat.mul_div_cancel' hd]
    exact hinner_eq
  have hI_sub_J : I ⊆ J := Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith))
  have hF_sub_Main : ∀ t : ℝ,
      F t - Main t = ∑ n ∈ J, e n * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
    intro t
    have hF_J : F t = ∑ n ∈ J, (if n ∈ I then (typicalSet X P₁ Q₁).indicator f n else 0) *
        (n : ℂ) ^ (-(1 + Complex.I * t)) := by
      simp only [F, ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hI_sub_J]
    rw [hF_J, hMain_eq t, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [e, sub_mul]
  -- Simplify `coeffMain n` into a single sum over `p ∈ D₁ n`
  have hcoeffMain_eq : ∀ n : ℕ, coeffMain n =
      f n * ((∑ p ∈ D₁ n,
        if n / p ∈ M ⌊Hr * Real.log (p : ℝ)⌋₊ ∧ n / p ∈ S' then
          (1 : ℝ) / ((ω₁ (n / p) + 1 : ℕ) : ℝ)
        else 0 : ℝ) : ℂ) := by
    intro n
    have hsum_collapse : coeffMain n =
        ∑ p ∈ D₁ n,
          if n / p ∈ M ⌊Hr * Real.log (p : ℝ)⌋₊ then f p * c (n / p) else 0 := by
      -- Every `(v, p)` with `v ∈ V, p ∈ B v, p ∣ n` corresponds bijectively to `p ∈ D₁ n`
      have hV_step : ∀ v ∈ V,
          ∑ p ∈ B v, (if p ∣ n ∧ n / p ∈ M v then f p * c (n / p) else 0) =
          ∑ p ∈ (D₁ n).filter (fun p => p ∈ B v),
            (if n / p ∈ M v then f p * c (n / p) else 0) := by
        intro v _
        have h1 : ∑ p ∈ B v, (if p ∣ n ∧ n / p ∈ M v then f p * c (n / p) else 0) =
            ∑ p ∈ (B v).filter (fun p => p ∣ n), (if n / p ∈ M v then f p * c (n / p) else 0) := by
          rw [Finset.sum_filter (s := B v)]
          refine Finset.sum_congr rfl fun p _ => by
            by_cases h1 : p ∣ n <;> by_cases h2 : n / p ∈ M v <;> simp [h1, h2]
        rw [h1]
        have hfeq : (B v).filter (fun p => p ∣ n) = (D₁ n).filter (fun p => p ∈ B v) := by
          ext p; simp only [Finset.mem_filter, D₁, Pset, B]; tauto
        rw [hfeq]
      calc coeffMain n
          = ∑ v ∈ V, ∑ p ∈ (D₁ n).filter (fun p => p ∈ B v),
              (if n / p ∈ M v then f p * c (n / p) else 0) :=
            Finset.sum_congr rfl hV_step
        _ = ∑ v ∈ V, ∑ p ∈ D₁ n,
              (if p ∈ B v then (if n / p ∈ M v then f p * c (n / p) else 0) else 0) := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_filter _ _
        _ = ∑ p ∈ D₁ n, ∑ v ∈ V,
              (if p ∈ B v then (if n / p ∈ M v then f p * c (n / p) else 0) else 0) :=
            Finset.sum_comm
        _ = ∑ p ∈ D₁ n,
              if n / p ∈ M ⌊Hr * Real.log (p : ℝ)⌋₊ then f p * c (n / p) else 0 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpP : p ∈ Pset := (Finset.mem_filter.mp hp).1
            obtain ⟨vp, ⟨hvpV, hvpB⟩, huniq⟩ := hB_part p hpP
            have hvp_eq : vp = ⌊Hr * Real.log (p : ℝ)⌋₊ := by
              have ⟨hp_icc, hp_pr⟩ := Finset.mem_filter.mp hpP
              have hp_lo : P₁ ≤ (p : ℝ) :=
                le_trans (Nat.le_ceil P₁) (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).1)
              have hp_pos : (0 : ℝ) < p := by linarith
              have ⟨_, _, hv1, hv2⟩ := Finset.mem_filter.mp hvpB
              have h1 : (vp : ℝ) / Hr ≤ Real.log (p : ℝ) := by
                rw [← Real.log_exp ((vp : ℝ) / Hr)]; exact Real.log_le_log (Real.exp_pos _) hv1
              have h2 : Real.log (p : ℝ) < ((vp + 1 : ℕ) : ℝ) / Hr := by
                rw [← Real.log_exp (((vp + 1 : ℕ) : ℝ) / Hr)]; exact Real.log_lt_log hp_pos hv2
              have h1' : (vp : ℝ) ≤ Hr * Real.log (p : ℝ) := by
                rw [div_le_iff₀ hHr_pos] at h1; linarith
              have h2' : Hr * Real.log (p : ℝ) < (vp : ℝ) + 1 := by
                rw [lt_div_iff₀ hHr_pos] at h2; push_cast at h2; linarith
              exact (Nat.floor_eq_iff (mul_nonneg hHr_pos.le (by linarith [Real.log_le_log hP0 hp_lo]))).mpr ⟨h1', h2'⟩ |>.symm
            rw [Finset.sum_eq_single vp]
            · rw [if_pos hvpB, hvp_eq]
            · intro v hv hne
              rw [if_neg (fun hB => hne (huniq v ⟨hv, hB⟩))]
            · intro hnot; exact absurd hvpV hnot
    rw [hsum_collapse, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hd : p ∣ n := (Finset.mem_filter.mp hp).2
    have hfn : f p * f (n / p) = f n := by
      rw [← hfm, Nat.mul_div_cancel' hd]
    by_cases hM : n / p ∈ M ⌊Hr * Real.log (p : ℝ)⌋₊
    · by_cases hS' : n / p ∈ S'
      · simp only [hM, hS', and_self, ↓reduceIte, c, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_natCast]
        rw [← mul_div_assoc, hfn, mul_one_div]
      · simp [hM, hS', c]
    · simp [hM]
  -- Bound `‖e n‖ ≤ 1` for all `n`
  have he_norm : ∀ n : ℕ, ‖e n‖ ≤ 1 := by
    intro n
    set W : ℝ := ∑ p ∈ D₁ n,
      if n / p ∈ M ⌊Hr * Real.log (p : ℝ)⌋₊ ∧ n / p ∈ S' then
        (1 : ℝ) / ((ω₁ (n / p) + 1 : ℕ) : ℝ)
      else 0
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hW1 : W ≤ 1 := by
      by_cases hD : (D₁ n).card = 0
      · simp only [W, Finset.card_eq_zero.mp hD, Finset.sum_empty]; norm_num
      · have hcard_pos : 0 < (D₁ n).card := Nat.pos_of_ne_zero hD
        have hterm : ∀ p ∈ D₁ n,
            (if n / p ∈ M ⌊Hr * Real.log (p : ℝ)⌋₊ ∧ n / p ∈ S' then
              (1 : ℝ) / ((ω₁ (n / p) + 1 : ℕ) : ℝ)
            else 0) ≤ 1 / ((D₁ n).card : ℝ) := by
          intro p hp
          split_ifs
          · have hsub : (D₁ n).erase p ⊆ D₁ (n / p) := by
              intro q hq
              have ⟨hne, hqD⟩ := Finset.mem_erase.mp hq
              have ⟨hqP, hqd⟩ := Finset.mem_filter.mp hqD
              have hpP : p ∈ Pset := (Finset.mem_filter.mp hp).1
              have hpd : p ∣ n := (Finset.mem_filter.mp hp).2
              have hqp : q.Prime := (Finset.mem_filter.mp hqP).2
              have hpp : p.Prime := (Finset.mem_filter.mp hpP).2
              have hq_div : q ∣ n / p := by
                have h1 : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hpd]
                rcases hqp.dvd_mul.mp h1 with hqp' | hqm
                · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp hqp') hne
                · exact hqm
              exact Finset.mem_filter.mpr ⟨hqP, hq_div⟩
            have hle : (D₁ n).card ≤ ω₁ (n / p) + 1 := by
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hp] at h1
              change (D₁ n).card ≤ (D₁ (n / p)).card + 1
              omega
            exact div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hcard_pos)
              (by exact_mod_cast hle)
          · positivity
        calc W ≤ ∑ _p ∈ D₁ n, (1 : ℝ) / ((D₁ n).card : ℝ) := Finset.sum_le_sum hterm
          _ = ((D₁ n).card : ℝ) * (1 / ((D₁ n).card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = 1 := by field_simp
    set A : ℝ := if n ∈ I ∧ n ∈ typicalSet X P₁ Q₁ then 1 else 0
    have hA0 : 0 ≤ A := by simp only [A]; split_ifs <;> norm_num
    have hA1 : A ≤ 1 := by simp only [A]; split_ifs <;> norm_num
    have he_eq : e n = f n * ((A - W : ℝ) : ℂ) := by
      simp only [e, hcoeffMain_eq n, Complex.ofReal_sub, mul_sub]
      congr 1
      by_cases h1 : n ∈ I <;> by_cases h2 : n ∈ typicalSet X P₁ Q₁ <;>
        simp [A, h1, h2, Set.indicator]
    rw [he_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |A - W| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc ‖f n‖ * |A - W| ≤ 1 * 1 := mul_le_mul (hfb n) habs (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  -- Support of `e`: `e n = 0` on `(X e^{1/H}, 2X]` away from prime squares `p² ∣ n` (`p ∈ [P₁, Q₁]`)
  have he_zero : ∀ n ∈ J, X * Real.exp (1 / Hr) < (n : ℝ) → (n : ℝ) ≤ 2 * X →
      (∀ p ∈ Pset, ¬ (p ^ 2 ∣ n)) → e n = 0 := by
    intro n _ hn_lo hn_hi hsqfree
    have hn_I : n ∈ I := Finset.mem_Icc.mpr
      ⟨Nat.ceil_le.mpr (by
          have : 1 ≤ Real.exp (1 / Hr) := Real.one_le_exp (by positivity)
          nlinarith),
       Nat.le_floor hn_hi⟩
    have hact1 : activeScale X Q₁ 1 := ⟨le_rfl, by simpa [Qscale] using hQX⟩
    have hn_geX : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn_I).1)
    by_cases hD : D₁ n = ∅
    · have hnotS : n ∉ typicalSet X P₁ Q₁ := by
        intro hS
        obtain ⟨p, hpr, hd, hp1, hp2⟩ := hS.2.2 1 hact1
        simp only [Pscale, Qscale, ↓reduceIte] at hp1 hp2
        have hpD : p ∈ D₁ n := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hp1, Nat.le_floor hp2⟩, hpr⟩, hd⟩
        rw [hD] at hpD; exact Finset.notMem_empty p hpD
      simp only [e, hcoeffMain_eq n, hn_I, ↓reduceIte, Set.indicator_of_notMem hnotS,
        hD, Finset.sum_empty, Complex.ofReal_zero, mul_zero, sub_self]
    · have hD_ne : (D₁ n).Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
      have hcard_pos : (0 : ℝ) < ((D₁ n).card : ℝ) := by exact_mod_cast hD_ne.card_pos
      -- Check `n ∈ typicalSet X P₁ Q₁ ↔ n ∈ S'`
      have hS_iff : n ∈ typicalSet X P₁ Q₁ ↔ n ∈ S' := by
        constructor
        · intro hS j hj hact; exact hS.2.2 j hact
        · intro hS'
          refine ⟨hn_geX, hn_hi, fun j hact => ?_⟩
          rcases eq_or_lt_of_le hact.1 with rfl | hgt
          · obtain ⟨p, hpD⟩ := hD_ne
            have ⟨hpP, hd⟩ := Finset.mem_filter.mp hpD
            have ⟨hp_icc, hpr⟩ := Finset.mem_filter.mp hpP
            refine ⟨p, hpr, hd, ?_, ?_⟩
            · simp only [Pscale, ↓reduceIte]
              exact le_trans (Nat.le_ceil P₁) (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).1)
            · simp only [Qscale, ↓reduceIte]
              exact le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).2) (Nat.floor_le hQ0.le)
          · exact hS' j (by omega) hact
      -- For every `p ∈ D₁ n`: `n/p ∈ M ⌊Hr log p⌋₊`, `n/p ∈ S' ↔ n ∈ S'`, and `ω₁ (n/p) + 1 = ω₁ n`
      have hterm_eq : ∀ p ∈ D₁ n,
          (if n / p ∈ M ⌊Hr * Real.log (p : ℝ)⌋₊ ∧ n / p ∈ S' then
            (1 : ℝ) / ((ω₁ (n / p) + 1 : ℕ) : ℝ) else 0) =
          if n ∈ S' then (1 : ℝ) / ((D₁ n).card : ℝ) else 0 := by
        intro p hp
        have ⟨hpP, hpd⟩ := Finset.mem_filter.mp hp
        have ⟨hp_icc, hpr⟩ := Finset.mem_filter.mp hpP
        have hp_lo : P₁ ≤ (p : ℝ) :=
          le_trans (Nat.le_ceil P₁) (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).1)
        have hp_hi : (p : ℝ) ≤ Q₁ :=
          le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).2) (Nat.floor_le hQ0.le)
        have hp_pos : (0 : ℝ) < p := by linarith
        set vp := ⌊Hr * Real.log (p : ℝ)⌋₊
        have hvp_lo : Real.exp ((vp : ℝ) / Hr) ≤ (p : ℝ) := by
          rw [← Real.exp_log hp_pos]
          refine Real.exp_le_exp.mpr ?_
          rw [div_le_iff₀ hHr_pos]
          exact (Nat.floor_le (mul_nonneg hHr_pos.le (by linarith [Real.log_le_log hP0 hp_lo]))).trans
            (by ring_nf; rfl)
        have hvp_hi : (p : ℝ) < Real.exp (((vp + 1 : ℕ) : ℝ) / Hr) := by
          rw [← Real.exp_log hp_pos]
          refine Real.exp_lt_exp.mpr ?_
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
          · intro h j hj hact
            obtain ⟨q, hqpr, hqd, hq1, hq2⟩ := h j hj hact
            exact ⟨q, hqpr, dvd_trans hqd (Nat.div_dvd_of_dvd hpd), hq1, hq2⟩
          · intro h j hj hact
            obtain ⟨q, hqpr, hqd, hq1, hq2⟩ := h j hj hact
            have hQltP : Q₁ < Pscale P₁ Q₁ j := Pscale_gt_Q1 hP_e hPQ hj
            have hqne : q ≠ p := by
              intro heq; subst heq; linarith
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
        have hD_eq : D₁ (n / p) = (D₁ n).erase p := by
          ext q
          simp only [Finset.mem_erase, Finset.mem_filter, D₁]
          constructor
          · rintro ⟨hqP, hqd⟩
            refine ⟨fun heq => hnot_p_div (heq ▸ hqd), hqP, dvd_trans hqd (Nat.div_dvd_of_dvd hpd)⟩
          · rintro ⟨hne, hqP, hqd⟩
            refine ⟨hqP, ?_⟩
            have hqpr : q.Prime := (Finset.mem_filter.mp hqP).2
            have h1 : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hpd]
            rcases hqpr.dvd_mul.mp h1 with hqp | hqm
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hqpr hpr).mp hqp) hne
            · exact hqm
        have hω : ω₁ (n / p) + 1 = (D₁ n).card := by
          simp only [ω₁, hD_eq, Finset.card_erase_of_mem hp]
          have := hD_ne.card_pos; omega
        simp only [hnp_M, true_and, hnp_S', hω]
      simp only [e, hcoeffMain_eq n, hn_I, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
      by_cases hS' : n ∈ S'
      · have hS : n ∈ typicalSet X P₁ Q₁ := hS_iff.mpr hS'
        simp only [hS', ↓reduceIte, Set.indicator_of_mem hS]
        have h1 : ((D₁ n).card : ℝ) * (1 / ((D₁ n).card : ℝ)) = 1 :=
          mul_one_div_cancel (ne_of_gt hcard_pos)
        rw [h1, Complex.ofReal_one, mul_one, sub_self]
      · have hnotS : n ∉ typicalSet X P₁ Q₁ := fun h => hS' (hS_iff.mp h)
        simp [hS', Set.indicator_of_notMem hnotS]
  -- Bound `∑ n ∈ J, ‖e n‖^2` by boundary count + prime-square count
  have he_l2 : (1 / X) * ∑ n ∈ J, ‖e n‖ ^ 2 ≤
      20 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
    set bdry1 : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊X * Real.exp (1 / Hr)⌋₊
    set bdry2 : Finset ℕ := Finset.Icc (⌊2 * X⌋₊ + 1) ⌊4 * X⌋₊
    -- Better: `2 * X < n ≤ 2 * X * exp(1/H)` is contained in `Icc ⌈2 * X⌉₊ ⌊2 * X * exp(1/H)⌋₊`,
    -- Wait: what if `n ∈ J` has `n > 2 * X * exp(1/H)`? Then `e n = 0` too?
    -- Actually `coeffMain n = 0` whenever `n > 2 * X * exp(1/H)`! Let's check:
    -- `p ∈ B v, m ∈ M v` implies `p * m ≤ 2 * X * exp(1/H)`!
    -- Even simpler: let `bdry2 := Finset.Icc ⌈2 * X⌉₊ ⌊2 * X * Real.exp (1 / Hr)⌋₊` and prove `e n = 0` for `n > 2 * X * exp(1/H)`!
    set bdry2' : Finset ℕ := Finset.Icc ⌈2 * X⌉₊ ⌊2 * X * Real.exp (1 / Hr)⌋₊
    set sqSet : Finset ℕ := Pset.biUnion (fun p =>
      (Finset.Icc 1 ⌊4 * X / (p : ℝ) ^ 2⌋₊).image (fun k => p ^ 2 * k))
    have he_supp : ∀ n ∈ J, n ∉ (bdry1 ∪ bdry2' ∪ sqSet) → e n = 0 := by
      intro n hnJ hnot
      simp only [Finset.mem_union, not_or] at hnot
      obtain ⟨⟨hnot1, hnot2⟩, hnotSq⟩ := hnot
      have hn_geX : ⌈X⌉₊ ≤ n := (Finset.mem_Icc.mp hnJ).1
      have hn_le4X : (n : ℝ) ≤ 4 * X :=
        le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hnJ).2) (Nat.floor_le (by linarith))
      by_cases hgt : 2 * X * Real.exp (1 / Hr) < (n : ℝ)
      · -- Both `n ∉ I` and `coeffMain n = 0`
        have hnotI : n ∉ I := by
          intro hI
          have h1 : (n : ℝ) ≤ 2 * X :=
            le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by linarith))
          have h2 : 1 ≤ Real.exp (1 / Hr) := Real.one_le_exp (by positivity)
          nlinarith
        have hcm : coeffMain n = 0 := by
          refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun p hp => ?_
          split_ifs with hcond
          · exfalso
            obtain ⟨hd, hM⟩ := hcond
            have ⟨_, _, _, hp2⟩ := Finset.mem_filter.mp hp
            have hm2 : ((n / p : ℕ) : ℝ) ≤ 2 * X / Real.exp ((v : ℝ) / Hr) :=
              le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hM).2) (Nat.floor_le (by positivity))
            have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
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
          have hk' : k = 0 := by omega
          rw [hk', mul_zero] at hk
          have : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr hn_geX)
          rw [hk, Nat.cast_zero] at this; linarith
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hpP).2.pos
        have hk_le : k ≤ ⌊4 * X / (p : ℝ) ^ 2⌋₊ := by
          refine Nat.le_floor ?_
          rw [le_div_iff₀ (by positivity)]
          have : ((p ^ 2 * k : ℕ) : ℝ) ≤ 4 * X := by rwa [← hk]
          push_cast at this; linarith
        exact Finset.mem_biUnion.mpr ⟨p, hpP,
          Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hk.symm⟩⟩
    have hsum_le : ∑ n ∈ J, ‖e n‖ ^ 2 ≤
        ((bdry1.card : ℝ) + (bdry2'.card : ℝ) + (sqSet.card : ℝ)) := by
      calc ∑ n ∈ J, ‖e n‖ ^ 2
          = ∑ n ∈ J.filter (fun n => n ∈ bdry1 ∪ bdry2' ∪ sqSet), ‖e n‖ ^ 2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n hn => ?_
            by_cases h : n ∈ bdry1 ∪ bdry2' ∪ sqSet
            · rw [if_pos h]
            · rw [if_neg h, he_supp n hn h, norm_zero, zero_pow two_ne_zero]
        _ ≤ ∑ _n ∈ J.filter (fun n => n ∈ bdry1 ∪ bdry2' ∪ sqSet), (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have h := he_norm n
            nlinarith [norm_nonneg (e n)]
        _ = ((J.filter (fun n => n ∈ bdry1 ∪ bdry2' ∪ sqSet)).card : ℝ) := by simp
        _ ≤ ((bdry1 ∪ bdry2' ∪ sqSet).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun n hn => (Finset.mem_filter.mp hn).2)
        _ ≤ (bdry1.card : ℝ) + (bdry2'.card : ℝ) + (sqSet.card : ℝ) := by
            have h1 := Finset.card_union_le (bdry1 ∪ bdry2') sqSet
            have h2 := Finset.card_union_le bdry1 bdry2'
            exact_mod_cast le_trans h1 (Nat.add_le_add_right h2 _)
    have hexp_bd : Real.exp (1 / Hr) ≤ 1 + 2 / Hr := by
      have := exp_le_one_add_two_mul (x := 1 / Hr) (by positivity)
        (by rw [div_le_iff₀ hHr_pos]; linarith)
      linarith [show 2 * (1 / Hr) = 2 / Hr by ring]
    have hbdry1 : (bdry1.card : ℝ) ≤ 2 * X / Hr + 2 := by
      have h1 : bdry1.card ≤ ⌊X * Real.exp (1 / Hr)⌋₊ - ⌈X⌉₊ + 1 := by
        simp only [bdry1, Nat.card_Icc]; omega
      have h2 : (bdry1.card : ℝ) ≤ X * Real.exp (1 / Hr) - X + 2 := by
        rcases le_or_gt ⌈X⌉₊ ⌊X * Real.exp (1 / Hr)⌋₊ with hle | hgt
        · have : (bdry1.card : ℝ) = (⌊X * Real.exp (1 / Hr)⌋₊ : ℝ) - (⌈X⌉₊ : ℝ) + 1 := by
            rw [Nat.card_Icc, Nat.cast_sub (by omega : ⌈X⌉₊ ≤ ⌊X * Real.exp (1 / Hr)⌋₊ + 1),
              Nat.cast_add, Nat.cast_one]; ring
          have hf := Nat.floor_le (show 0 ≤ X * Real.exp (1 / Hr) by positivity)
          have hc := Nat.le_ceil X
          linarith
        · have : bdry1.card = 0 := by simp [bdry1, Finset.Icc_eq_empty (not_le_of_gt hgt)]
          rw [this, Nat.cast_zero]
          have : 1 ≤ Real.exp (1 / Hr) := Real.one_le_exp (by positivity)
          nlinarith
      have h3 : X * Real.exp (1 / Hr) ≤ X * (1 + 2 / Hr) :=
        mul_le_mul_of_nonneg_left hexp_bd hX0.le
      linarith [show X * (1 + 2 / Hr) - X = 2 * X / Hr by ring]
    have hbdry2 : (bdry2'.card : ℝ) ≤ 4 * X / Hr + 2 := by
      have h2 : (bdry2'.card : ℝ) ≤ 2 * X * Real.exp (1 / Hr) - 2 * X + 2 := by
        rcases le_or_gt ⌈2 * X⌉₊ ⌊2 * X * Real.exp (1 / Hr)⌋₊ with hle | hgt
        · have : (bdry2'.card : ℝ) = (⌊2 * X * Real.exp (1 / Hr)⌋₊ : ℝ) - (⌈2 * X⌉₊ : ℝ) + 1 := by
            rw [Nat.card_Icc, Nat.cast_sub (by omega : ⌈2 * X⌉₊ ≤ ⌊2 * X * Real.exp (1 / Hr)⌋₊ + 1),
              Nat.cast_add, Nat.cast_one]; ring
          have hf := Nat.floor_le (show 0 ≤ 2 * X * Real.exp (1 / Hr) by positivity)
          have hc := Nat.le_ceil (2 * X)
          linarith
        · have : bdry2'.card = 0 := by simp [bdry2', Finset.Icc_eq_empty (not_le_of_gt hgt)]
          rw [this, Nat.cast_zero]
          have : 1 ≤ Real.exp (1 / Hr) := Real.one_le_exp (by positivity)
          nlinarith
      have h3 : 2 * X * Real.exp (1 / Hr) ≤ 2 * X * (1 + 2 / Hr) :=
        mul_le_mul_of_nonneg_left hexp_bd (by linarith)
      linarith [show 2 * X * (1 + 2 / Hr) - 2 * X = 4 * X / Hr by ring]
    have hsq : (sqSet.card : ℝ) ≤ 8 * X / P₁ := by
      have h1 : (sqSet.card : ℝ) ≤ ∑ p ∈ Pset, (4 * X / (p : ℝ) ^ 2) := by
        have hbi := Finset.card_biUnion_le (s := Pset)
          (t := fun p => (Finset.Icc 1 ⌊4 * X / (p : ℝ) ^ 2⌋₊).image (fun k => p ^ 2 * k))
        have hle : sqSet.card ≤ ∑ p ∈ Pset, ⌊4 * X / (p : ℝ) ^ 2⌋₊ := by
          refine hbi.trans (Finset.sum_le_sum fun p _ => ?_)
          exact (Finset.card_image_le).trans (by simp [Nat.card_Icc])
        calc (sqSet.card : ℝ) ≤ ∑ p ∈ Pset, (⌊4 * X / (p : ℝ) ^ 2⌋₊ : ℝ) := by exact_mod_cast hle
          _ ≤ ∑ p ∈ Pset, (4 * X / (p : ℝ) ^ 2) :=
              Finset.sum_le_sum fun p _ => Nat.floor_le (by positivity)
      have h2 : ∑ p ∈ Pset, (4 * X / (p : ℝ) ^ 2) ≤
          4 * X * ∑ k ∈ Finset.Icc ⌈P₁⌉₊ ⌊Q₁⌋₊, (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        have hrew : ∀ k : ℕ, 4 * X * ((1 : ℝ) / (k : ℝ) ^ 2) = 4 * X / (k : ℝ) ^ 2 := fun k => by ring
        simp_rw [hrew]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      have hceil_ge2 : 2 ≤ ⌈P₁⌉₊ := by
        have : (2 : ℝ) ≤ (⌈P₁⌉₊ : ℝ) := le_trans (by linarith) (Nat.le_ceil P₁)
        exact_mod_cast this
      have htel := sum_inv_sq_Icc_le ⌈P₁⌉₊ ⌊Q₁⌋₊ hceil_ge2
      have hP_half : P₁ / 2 ≤ ((⌈P₁⌉₊ - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith [Nat.le_ceil P₁]
      have hinv : 1 / ((⌈P₁⌉₊ - 1 : ℕ) : ℝ) ≤ 2 / P₁ := by
        rw [div_le_div_iff₀ (by linarith) hP0]; linarith
      calc (sqSet.card : ℝ)
          ≤ 4 * X * ∑ k ∈ Finset.Icc ⌈P₁⌉₊ ⌊Q₁⌋₊, (1 : ℝ) / (k : ℝ) ^ 2 := h1.trans h2
        _ ≤ 4 * X * (1 / ((⌈P₁⌉₊ - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left htel (by linarith)
        _ ≤ 4 * X * (2 / P₁) := mul_le_mul_of_nonneg_left hinv (by linarith)
        _ = 8 * X / P₁ := by ring
    -- Combine: `(1/X) * (6*X/Hr + 4 + 8*X/P₁) = 6/Hr + 4/X + 8/P₁ ≤ 20 / P₁^{1/12}`
    have h4X : 4 / X ≤ 4 / P₁ ^ (1 / 12 : ℝ) := by
      have hP12_le_X : P₁ ^ (1 / 12 : ℝ) ≤ X := by
        calc P₁ ^ (1 / 12 : ℝ) ≤ P₁ ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = P₁ := Real.rpow_one P₁
          _ ≤ Q₁ := hPQ
          _ ≤ X := hQ_le_X
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hP12_le_X
    have h8P : 8 / P₁ ≤ 8 / P₁ ^ (1 / 12 : ℝ) := by
      have hP12_le_P : P₁ ^ (1 / 12 : ℝ) ≤ P₁ := by
        calc P₁ ^ (1 / 12 : ℝ) ≤ P₁ ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = P₁ := Real.rpow_one P₁
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hP12_le_P
    have h6H : 6 / Hr ≤ 6 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hinvH_le (show (0 : ℝ) ≤ 6 by norm_num)
      linarith [show 6 / Hr = 6 * (1 / Hr) by ring]
    have h1P12_le : 1 / P₁ ^ (1 / 12 : ℝ) ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) :=
      div_le_div_of_nonneg_right hlogQ_rpow (by positivity)
    calc (1 / X) * ∑ n ∈ J, ‖e n‖ ^ 2
        ≤ (1 / X) * ((2 * X / Hr + 2) + (4 * X / Hr + 2) + 8 * X / P₁) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans (by linarith)) (by positivity)
      _ = 6 / Hr + 4 / X + 8 / P₁ := by field_simp; ring
      _ ≤ 6 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) +
            4 / P₁ ^ (1 / 12 : ℝ) + 8 / P₁ ^ (1 / 12 : ℝ) := by linarith
      _ ≤ 20 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
          have : 0 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by positivity
          linarith [show 4 / P₁ ^ (1 / 12 : ℝ) + 8 / P₁ ^ (1 / 12 : ℝ) =
            12 * (1 / P₁ ^ (1 / 12 : ℝ)) by ring]
  -- Bound the error integral on `Ioc (-T) T ∩ T1`
  have hE_int : ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, ‖F t - Main t‖ ^ 2 ≤
      1600 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
    have hJ_pos : ∀ n ∈ J, 0 < n := fun n hn => by
      have : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
      exact_mod_cast (show (0 : ℝ) < n by linarith)
    have hE_cont : Continuous (fun t => ‖F t - Main t‖ ^ 2) := by
      have : (fun t : ℝ => ‖F t - Main t‖ ^ 2) =
          fun t : ℝ => ‖∑ n ∈ J, e n * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ ^ 2 := by
        funext t; rw [hF_sub_Main t]
      rw [this]; exact (dirpoly_cont J e hJ_pos).norm.pow 2
    have hsub : ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, ‖F t - Main t‖ ^ 2 ≤
        ∫ t in (-T)..T, ‖∑ n ∈ J, e n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hrew : ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, ‖F t - Main t‖ ^ 2 =
          ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f,
            ‖∑ n ∈ J, e n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 :=
        setIntegral_congr_fun (measurableSet_Ioc.inter (measurableSet_T1 P₁ Q₁ f))
          (fun t _ => by rw [hF_sub_Main t])
      rw [hrew]
      exact setIntegral_mono_set ((dirpoly_cont J e hJ_pos).norm.pow 2).integrableOn_Ioc
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ ht => ht.1)
    have hmvt := mvt_dirpoly_l2 X T hX1 (by linarith) e
    have hfac : T / X + 1 ≤ T / (X / Q₁) + 1 := by
      have h1 : X / Q₁ ≤ X := div_le_self hX0.le (by linarith)
      have h2 : T / X ≤ T / (X / Q₁) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) h1
      linarith
    calc ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, ‖F t - Main t‖ ^ 2
        ≤ 80 * (T / X + 1) * ((1 / X) * ∑ n ∈ J, ‖e n‖ ^ 2) := hsub.trans hmvt
      _ ≤ 80 * (T / (X / Q₁) + 1) * (20 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfac (by norm_num))
            he_l2 (by positivity) (by positivity)
      _ = 1600 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by ring
  -- Bound the main term `∫_{Ioc (-T) T ∩ T1} ‖Main t‖^2 dt`
  have hMain_int : ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, ‖Main t‖ ^ 2 ≤
      10240 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
    have hMain_pt : ∀ t ∈ Set.Ioc (-T) T ∩ T1 P₁ Q₁ f,
        ‖Main t‖ ^ 2 ≤ (V.card : ℝ) * ∑ v ∈ V,
          Real.exp (-(v : ℝ) / (4 * Hr)) * ‖R v t‖ ^ 2 := by
      intro t ⟨_, ht1⟩
      have hcs : ‖Main t‖ ^ 2 ≤ (V.card : ℝ) * ∑ v ∈ V, ‖primeBlock P₁ Q₁ f 1 v t * R v t‖ ^ 2 := by
        have h1 : ‖Main t‖ ≤ ∑ v ∈ V, ‖primeBlock P₁ Q₁ f 1 v t * R v t‖ := norm_sum_le _ _
        have h2 : (∑ v ∈ V, ‖primeBlock P₁ Q₁ f 1 v t * R v t‖) ^ 2 ≤
            (V.card : ℝ) * ∑ v ∈ V, ‖primeBlock P₁ Q₁ f 1 v t * R v t‖ ^ 2 := by
          have := sq_sum_le_card_mul_sum_sq (s := V)
            (f := fun v => ‖primeBlock P₁ Q₁ f 1 v t * R v t‖)
          simpa using this
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
      refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _))
      rw [norm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsm : ‖primeBlock P₁ Q₁ f 1 v t‖ ≤
          Real.exp (-((1 / 6 : ℝ) - 1 / (24 * 1)) * (v : ℝ) / Hr) := by
        simpa [smallScale, H, Hr] using ht1 v
      calc ‖primeBlock P₁ Q₁ f 1 v t‖ ^ 2
          ≤ (Real.exp (-((1 / 6 : ℝ) - 1 / (24 * 1)) * (v : ℝ) / Hr)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hsm 2
        _ = Real.exp (-(v : ℝ) / (4 * Hr)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hR_cont : ∀ v ∈ V, Continuous (fun t => ‖R v t‖ ^ 2) := fun v _ => by
      have hM_pos : ∀ m ∈ M v, 0 < m := fun m hm => by
        have : X / Real.exp ((v : ℝ) / Hr) ≤ m :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).1)
        exact_mod_cast (show (0 : ℝ) < m by linarith [div_pos hX0 (Real.exp_pos ((v : ℝ) / Hr))])
      exact (dirpoly_cont (M v) c hM_pos).norm.pow 2
    have hMain_cont : Continuous (fun t => ‖Main t‖ ^ 2) := by
      refine (continuous_finsetSum V fun v hv => ?_).norm.pow 2
      have hM_pos : ∀ m ∈ M v, 0 < m := fun m hm => by
        have : X / Real.exp ((v : ℝ) / Hr) ≤ m :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).1)
        exact_mod_cast (show (0 : ℝ) < m by linarith [div_pos hX0 (Real.exp_pos ((v : ℝ) / Hr))])
      exact (primeBlock_cont P₁ Q₁ f 1 v).mul (dirpoly_cont (M v) c hM_pos)
    have hdom_int : IntegrableOn
        (fun t => (V.card : ℝ) * ∑ v ∈ V, Real.exp (-(v : ℝ) / (4 * Hr)) * ‖R v t‖ ^ 2)
        (Set.Ioc (-T) T ∩ T1 P₁ Q₁ f) := by
      refine (Continuous.integrableOn_Ioc ?_).mono_set Set.inter_subset_left
      exact continuous_const.mul (continuous_finsetSum V fun v hv => continuous_const.mul (hR_cont v hv))
    have hstep_int : ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, ‖Main t‖ ^ 2 ≤
        (V.card : ℝ) * ∑ v ∈ V, Real.exp (-(v : ℝ) / (4 * Hr)) *
          ∫ t in (-T)..T, ‖R v t‖ ^ 2 := by
      have h1 : ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, ‖Main t‖ ^ 2 ≤
          ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f,
            (V.card : ℝ) * ∑ v ∈ V, Real.exp (-(v : ℝ) / (4 * Hr)) * ‖R v t‖ ^ 2 :=
        setIntegral_mono_on (hMain_cont.integrableOn_Ioc.mono_set Set.inter_subset_left) hdom_int
          (measurableSet_Ioc.inter (measurableSet_T1 P₁ Q₁ f)) hMain_pt
      rw [integral_const_mul, integral_finsetSum V fun v hv =>
        ((hR_cont v hv).integrableOn_Ioc.mono_set Set.inter_subset_left).const_mul _] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (Nat.cast_nonneg _))
      rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact setIntegral_mono_set (hR_cont v hv).integrableOn_Ioc
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ ht => ht.1)
    -- Bound each `∫_{-T}^T ‖R v t‖^2 dt` by `80 * (T / (X / Q₁) + 1)` using `mvt_dirpoly`
    have hR_mvt : ∀ v ∈ V, ∫ t in (-T)..T, ‖R v t‖ ^ 2 ≤ 80 * (T / (X / Q₁) + 1) := by
      intro v hv
      set Y : ℝ := X / Real.exp ((v : ℝ) / Hr)
      have hv_hi : (v : ℝ) ≤ Hr * Real.log Q₁ :=
        le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hv).2) (Nat.floor_le (by positivity))
      have hexp_le_Q : Real.exp ((v : ℝ) / Hr) ≤ Q₁ := by
        rw [← Real.exp_log hQ0]
        refine Real.exp_le_exp.mpr ?_
        rw [div_le_iff₀ hHr_pos]; linarith
      have hY_ge1 : 1 ≤ Y := by
        rw [show Y = X / Real.exp ((v : ℝ) / Hr) from rfl, one_le_div (Real.exp_pos _)]
        exact hexp_le_Q.trans hQ_le_X
      have hc_bd : ∀ m, ‖c m‖ ≤ 1 := fun m => by
        simp only [c]
        split_ifs
        · rw [norm_div, Complex.norm_natCast]
          have h1 : (1 : ℝ) ≤ ((ω₁ m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (ω₁ m)
          exact (div_le_one (by linarith)).mpr ((hfb m).trans h1)
        · simp
      have hmvt := mvt_dirpoly Y T hY_ge1 (by linarith) c hc_bd
      have hM_eq : M v = Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ := by
        simp only [M, Y, mul_div_assoc]
      have hR_eq : ∀ t, ‖R v t‖ ^ 2 =
          ‖∑ m ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, c m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 := fun t => by
        simp only [R, hM_eq]
      simp_rw [hR_eq]
      refine hmvt.trans ?_
      have hY_ge : X / Q₁ ≤ Y :=
        div_le_div_of_nonneg_left hX0.le (Real.exp_pos _) hexp_le_Q
      have hdiv : T / Y ≤ T / (X / Q₁) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) hY_ge
      linarith
    -- Size of `V` and geometric sum over `V`
    have hV_card : (V.card : ℝ) ≤ 2 * Hr * Real.log Q₁ := by
      have h1 : V.card ≤ v₁ + 1 := by simp only [V, Nat.card_Icc]; omega
      have h2 : (v₁ : ℝ) ≤ Hr * Real.log Q₁ := Nat.floor_le (by positivity)
      have h3 : (V.card : ℝ) ≤ Hr * Real.log Q₁ + 1 := by
        have : (V.card : ℝ) ≤ (v₁ : ℝ) + 1 := by exact_mod_cast h1
        linarith
      nlinarith
    have hgeom : ∑ v ∈ V, Real.exp (-(v : ℝ) / (4 * Hr)) ≤ 16 * Hr * P₁ ^ (-(1 / 4 : ℝ)) := by
      have hg := geom_sum_exp_le Hr (by linarith) v₀ v₁
      have hv0_ge : Hr * Real.log P₁ - 1 ≤ (v₀ : ℝ) := by
        have := Nat.lt_floor_add_one (Hr * Real.log P₁)
        linarith
      have hexp_v0 : Real.exp (-(v₀ : ℝ) / (4 * Hr)) ≤ 2 * P₁ ^ (-(1 / 4 : ℝ)) := by
        have harg : -(v₀ : ℝ) / (4 * Hr) ≤ 1 / (4 * Hr) - Real.log P₁ / 4 := by
          rw [div_le_iff₀ (show 0 < 4 * Hr by linarith)]
          have : (1 / (4 * Hr) - Real.log P₁ / 4) * (4 * Hr) = 1 - Hr * Real.log P₁ := by
            field_simp
          linarith
        calc Real.exp (-(v₀ : ℝ) / (4 * Hr))
            ≤ Real.exp (1 / (4 * Hr) - Real.log P₁ / 4) := Real.exp_le_exp.mpr harg
          _ = Real.exp (1 / (4 * Hr)) * Real.exp (-(1 / 4 : ℝ) * Real.log P₁) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ 2 * P₁ ^ (-(1 / 4 : ℝ)) := by
              have h1 : Real.exp (1 / (4 * Hr)) ≤ 2 := by
                have hle : 1 / (4 * Hr) ≤ 1 / Hr :=
                  div_le_div_of_nonneg_left zero_le_one hHr_pos (by linarith)
                exact (Real.exp_le_exp.mpr hle).trans hexp_1H_le2
              have h2 : Real.exp (-(1 / 4 : ℝ) * Real.log P₁) = P₁ ^ (-(1 / 4 : ℝ)) := by
                rw [Real.rpow_def_of_pos hP0, mul_comm]
              rw [h2]
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
      calc ∑ v ∈ V, Real.exp (-(v : ℝ) / (4 * Hr))
          ≤ 8 * Hr * Real.exp (-(v₀ : ℝ) / (4 * Hr)) := hg
        _ ≤ 8 * Hr * (2 * P₁ ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_v0 (by linarith)
        _ = 16 * Hr * P₁ ^ (-(1 / 4 : ℝ)) := by ring
    -- Compare `Hr^2 * log Q₁ * P₁^{-1/4}` with `(log Q₁)^{1/3} / P₁^{1/12}`
    have hlog_dom : Hr ^ 2 * Real.log Q₁ * P₁ ^ (-(1 / 4 : ℝ)) ≤
        4 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
      have hHr2 : Hr ^ 2 ≤ 4 * (P₁ ^ (1 / 6 : ℝ) / Real.log Q₁ ^ (2 / 3 : ℝ)) := by
        have h1 : Hr ^ 2 ≤ (2 * Hraw) ^ 2 := pow_le_pow_left₀ hHr_pos.le hH_le_2Hraw 2
        have h2 : (2 * Hraw) ^ 2 = 4 * ((P₁ ^ (1 / 12 : ℝ)) ^ 2 / (Real.log Q₁ ^ (1 / 3 : ℝ)) ^ 2) := by
          simp only [Hraw]; ring
        have h3 : (P₁ ^ (1 / 12 : ℝ)) ^ 2 = P₁ ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]; norm_num
        have h4 : (Real.log Q₁ ^ (1 / 3 : ℝ)) ^ 2 = Real.log Q₁ ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        rw [h2, h3, h4] at h1
        exact h1
      have hlog_div : Real.log Q₁ / Real.log Q₁ ^ (2 / 3 : ℝ) = Real.log Q₁ ^ (1 / 3 : ℝ) := by
        have hpos : 0 < Real.log Q₁ := by linarith
        nth_rw 1 [← Real.rpow_one (Real.log Q₁)]
        rw [← Real.rpow_sub hpos]; norm_num
      have hP_mul : P₁ ^ (1 / 6 : ℝ) * P₁ ^ (-(1 / 4 : ℝ)) = 1 / P₁ ^ (1 / 12 : ℝ) := by
        rw [← Real.rpow_add hP0, show (1 / 6 : ℝ) + -(1 / 4 : ℝ) = -(1 / 12 : ℝ) by norm_num,
          Real.rpow_neg hP0.le, inv_eq_one_div]
      calc Hr ^ 2 * Real.log Q₁ * P₁ ^ (-(1 / 4 : ℝ))
          ≤ 4 * (P₁ ^ (1 / 6 : ℝ) / Real.log Q₁ ^ (2 / 3 : ℝ)) * Real.log Q₁ * P₁ ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHr2 (by linarith)) (by positivity)
        _ = 4 * ((Real.log Q₁ / Real.log Q₁ ^ (2 / 3 : ℝ)) * (P₁ ^ (1 / 6 : ℝ) * P₁ ^ (-(1 / 4 : ℝ)))) := by
            ring
        _ = 4 * (Real.log Q₁ ^ (1 / 3 : ℝ) * (1 / P₁ ^ (1 / 12 : ℝ))) := by
            rw [hlog_div, hP_mul]
        _ = 4 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by ring
    calc ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, ‖Main t‖ ^ 2
        ≤ (V.card : ℝ) * ∑ v ∈ V, Real.exp (-(v : ℝ) / (4 * Hr)) *
            (80 * (T / (X / Q₁) + 1)) :=
          hstep_int.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun v hv =>
              mul_le_mul_of_nonneg_left (hR_mvt v hv) (by positivity))
            (Nat.cast_nonneg _))
      _ = (V.card : ℝ) * (∑ v ∈ V, Real.exp (-(v : ℝ) / (4 * Hr))) *
            (80 * (T / (X / Q₁) + 1)) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (2 * Hr * Real.log Q₁) * (16 * Hr * P₁ ^ (-(1 / 4 : ℝ))) * (80 * (T / (X / Q₁) + 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hV_card hgeom (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity))
            (by positivity)
      _ = 2560 * (T / (X / Q₁) + 1) * (Hr ^ 2 * Real.log Q₁ * P₁ ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ 2560 * (T / (X / Q₁) + 1) * (4 * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_dom (by positivity)
      _ = 10240 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by ring
  -- Combine via `‖F t‖^2 ≤ 2 ‖Main t‖^2 + 2 ‖F t - Main t‖^2`
  have hI_pos : ∀ n ∈ I, 0 < n := fun n hn => by
    have : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
    exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hF_cont : Continuous (fun t => ‖F t‖ ^ 2) := (dirpoly_cont I _ hI_pos).norm.pow 2
  have hMain_cont : Continuous (fun t => ‖Main t‖ ^ 2) := by
    refine (continuous_finsetSum V fun v _ => ?_).norm.pow 2
    have hM_pos : ∀ m ∈ M v, 0 < m := fun m hm => by
      have : X / Real.exp ((v : ℝ) / Hr) ≤ m :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).1)
      exact_mod_cast (show (0 : ℝ) < m by linarith [div_pos hX0 (Real.exp_pos ((v : ℝ) / Hr))])
    exact (primeBlock_cont P₁ Q₁ f 1 v).mul (dirpoly_cont (M v) c hM_pos)
  have hE_cont : Continuous (fun t => ‖F t - Main t‖ ^ 2) := by
    have hJ_pos : ∀ n ∈ J, 0 < n := fun n hn => by
      have : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
      exact_mod_cast (show (0 : ℝ) < n by linarith)
    have : (fun t : ℝ => ‖F t - Main t‖ ^ 2) =
        fun t : ℝ => ‖∑ n ∈ J, e n * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ ^ 2 := by
      funext t; rw [hF_sub_Main t]
    rw [this]; exact (dirpoly_cont J e hJ_pos).norm.pow 2
  have hcomb : ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, ‖F t‖ ^ 2 ≤
      2 * (∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, ‖Main t‖ ^ 2) +
      2 * (∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, ‖F t - Main t‖ ^ 2) := by
    have hpt : ∀ t, ‖F t‖ ^ 2 ≤ 2 * ‖Main t‖ ^ 2 + 2 * ‖F t - Main t‖ ^ 2 := fun t => by
      have htri : ‖F t‖ ≤ ‖Main t‖ + ‖F t - Main t‖ := by
        simpa [add_sub_cancel] using norm_add_le (Main t) (F t - Main t)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖Main t‖ - ‖F t - Main t‖)]
    have h1 : ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, ‖F t‖ ^ 2 ≤
        ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, (2 * ‖Main t‖ ^ 2 + 2 * ‖F t - Main t‖ ^ 2) :=
      setIntegral_mono_on
        ((hF_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set Set.inter_subset_left)
        ((((hMain_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set Set.inter_subset_left).const_mul 2).add
          (((hE_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set Set.inter_subset_left).const_mul 2))
        (measurableSet_Ioc.inter (measurableSet_T1 P₁ Q₁ f))
        (fun t _ => hpt t)
    rw [integral_add
      (((hMain_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set Set.inter_subset_left).const_mul 2)
      (((hE_cont.integrableOn_Ioc (μ := volume) (a := -T) (b := T)).mono_set Set.inter_subset_left).const_mul 2),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  have hlog_pos : 0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by positivity
  have hfac0 : 0 ≤ T / (X / Q₁) + 1 := by positivity
  have hterm0 : 0 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by positivity
  calc ∫ t in Set.Ioc (-T) T ∩ T1 P₁ Q₁ f, ‖F t‖ ^ 2
      ≤ 2 * (10240 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) +
        2 * (1600 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) := by
        linarith
    _ = 23680 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by ring
    _ ≤ 25000 * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
          1 / Real.log X ^ (1 / 50 : ℝ)) := by
        nlinarith [mul_nonneg hfac0 hterm0, mul_nonneg hfac0 hlog_pos]

end Erdos67F1H1

theorem OMA.solution :
    OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  obtain ⟨C, P₀, X₁, hC, hmain⟩ := Erdos67F1H1.h1_proof
  refine ⟨C, P₀, max X₁ (Real.exp 1), hC, fun X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT0 hTX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hXe : Real.exp 1 ≤ X := le_trans (le_max_right _ _) hX
  have hlogX1 : 1 ≤ Real.log X := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hXe
  have hT_low : 1 ≤ Real.log X ^ (1 / 15 : ℝ) := Real.one_le_rpow hlogX1 (by norm_num)
  have hT1 : 1 ≤ T := le_trans hT_low hT0
  have hbound := hmain X P₁ Q₁ T hX1 hP₀ hlogQ hPQ hQX hT1 hTX (fun _ => (1 : ℂ)) rfl (fun _ _ => by simp) (fun _ => by simp)
  dsimp only at hbound ⊢
  have hS_goal : {n : ℕ | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))} =
      Erdos67F1H1.typicalSet X P₁ Q₁ := by
    ext n; simp only [Erdos67F1H1.typicalSet, Erdos67F1H1.activeScale, Erdos67F1H1.Pscale, Erdos67F1H1.Qscale, Set.mem_ofPred_eq, and_imp]
  rw [hS_goal] at hbound ⊢
  refine (setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun t ht => ⟨⟨by linarith [ht.1.1], ht.1.2⟩, ht.2⟩)).trans hbound
  refine (Continuous.integrableOn_Ioc (μ := MeasureTheory.volume) (a := -T) (b := T) ?_).mono_set Set.inter_subset_left
  refine (OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.dirpoly_cont _ _ (fun n hn => ?_)).norm.pow 2
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
  exact_mod_cast (show (0 : ℝ) < n by linarith)

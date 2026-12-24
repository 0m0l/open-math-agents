import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1

open Complex
open scoped ArithmeticFunction.vonMangoldt

/-- Real part of `n ^ (-s)` for a positive natural number `n`. -/
lemma re_natCast_cpow_neg (n : ℕ) (hn : n ≠ 0) (s : ℂ) :
    ((n : ℂ) ^ (-s)).re = Real.exp (-(s.re * Real.log n)) * Real.cos (s.im * Real.log n) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hn', ← Complex.natCast_log, Complex.exp_re]
  have e1 : ((Real.log n : ℂ) * -s).re = -(s.re * Real.log n) := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im]
    ring
  have e2 : ((Real.log n : ℂ) * -s).im = -(s.im * Real.log n) := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im]
    ring
  rw [e1, e2, Real.cos_neg]

lemma term_re (n : ℕ) (hn : n ≠ 0) (w : ℂ) (hw : w.im = 0) (s : ℂ) (a b : ℝ)
    (ha : s.re = a) (hb : s.im = b) :
    (w * (Λ n : ℂ) * (n : ℂ) ^ (-s)).re =
      w.re * Λ n * (Real.exp (-(a * Real.log n)) * Real.cos (b * Real.log n)) := by
  rw [← ha, ← hb, ← re_natCast_cpow_neg n hn s]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hw]
  ring

lemma pointwise (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (hχ : χ ^ 2 = 1)
    (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fun n : ℕ => (1 : DirichletCharacter ℂ d) (n : ZMod d) * (Λ n : ℂ))
              (σ : ℂ) n).re
      + 4 * (LSeries.term (fun n : ℕ => χ (n : ZMod d) * (Λ n : ℂ))
              ((σ : ℂ) + (t : ℂ) * Complex.I) n).re
      + (LSeries.term (fun n : ℕ => (1 : DirichletCharacter ℂ d) (n : ZMod d) * (Λ n : ℂ))
              ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have z1 : (fun n : ℕ => (1 : DirichletCharacter ℂ d) (n : ZMod d) * (Λ n : ℂ)) 0 = 0 := by
    simp
  have z2 : (fun n : ℕ => χ (n : ZMod d) * (Λ n : ℂ)) 0 = 0 := by simp
  rw [LSeries.term_def₀ z1, LSeries.term_def₀ z2, LSeries.term_def₀ z1]
  have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  by_cases hu : IsUnit (n : ZMod d)
  · have h1 : (1 : DirichletCharacter ℂ d) (n : ZMod d) = 1 := MulChar.one_apply hu
    have hsq : χ (n : ZMod d) ^ 2 = 1 := by
      rw [← MulChar.pow_apply' χ two_ne_zero, hχ, h1]
    have hpm : χ (n : ZMod d) = 1 ∨ χ (n : ZMod d) = -1 := by
      have : (χ (n : ZMod d) - 1) * (χ (n : ZMod d) + 1) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    simp only [h1]
    have hw : (χ (n : ZMod d)).im = 0 := by rcases hpm with h | h <;> simp [h]
    rw [term_re n hn 1 (by simp) _ σ 0 (by simp) (by simp),
      term_re n hn (χ (n : ZMod d)) hw _ σ t (by simp) (by simp),
      term_re n hn 1 (by simp) _ σ (2 * t) (by simp) (by simp)]
    set L := Real.log n
    set E := Real.exp (-(σ * L)) with hE
    have hEpos : 0 ≤ E := (Real.exp_pos _).le
    have c0 : Real.cos (0 * L) = 1 := by simp
    have c2 : Real.cos (2 * t * L) = 2 * Real.cos (t * L) ^ 2 - 1 := by
      rw [show 2 * t * L = 2 * (t * L) by ring, Real.cos_two_mul]
    rw [c0, c2]
    have hp := mul_nonneg hΛ hEpos
    rcases hpm with h | h
    · rw [h]
      simp only [Complex.one_re]
      nlinarith [mul_nonneg hp (sq_nonneg (1 + Real.cos (t * L)))]
    · rw [h]
      simp only [Complex.neg_re, Complex.one_re]
      nlinarith [mul_nonneg hp (sq_nonneg (1 - Real.cos (t * L)))]
  · have h1 : (1 : DirichletCharacter ℂ d) (n : ZMod d) = 0 := MulChar.map_nonunit _ hu
    have h2 : χ (n : ZMod d) = 0 := MulChar.map_nonunit _ hu
    simp [h1, h2]

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1

open OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro d _ χ hχ σ hσ t
  have s1 : LSeriesSummable
      (fun n : ℕ => (1 : DirichletCharacter ℂ d) (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ))
      (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt 1 (by simpa using hσ)
  have s2 : LSeriesSummable
      (fun n : ℕ => χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ))
      ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simpa using hσ)
  have s3 : LSeriesSummable
      (fun n : ℕ => (1 : DirichletCharacter ℂ d) (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ))
      ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt 1 (by simpa using hσ)
  have h1 := Complex.hasSum_re s1.LSeriesHasSum
  have h2 := Complex.hasSum_re s2.LSeriesHasSum
  have h3 := Complex.hasSum_re s3.LSeriesHasSum
  have hall := ((h1.mul_left 3).add (h2.mul_left 4)).add h3
  exact hasSum_le (fun n => pointwise d χ hχ σ t n) hasSum_zero hall

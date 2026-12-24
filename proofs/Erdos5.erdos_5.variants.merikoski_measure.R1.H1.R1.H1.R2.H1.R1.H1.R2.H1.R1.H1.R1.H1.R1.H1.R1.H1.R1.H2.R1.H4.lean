import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

-- 3-4-1 positivity of the von Mangoldt log derivatives (Mertens).

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4

open Complex LSeries

lemma neg_logDeriv_L {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv χ.LFunction s) = LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have heq : χ.LFunction =ᶠ[nhds s] LSeries (fun n => χ n) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z | 1 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs, fun z hz => ?_⟩
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← neg_div, ← h]
  rfl

lemma neg_logDeriv_zeta {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv riemannZeta s) = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  rw [logDeriv_apply, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

lemma quad_nonneg (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have h1 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    have : ‖z‖ ^ 2 ≤ 1 := by
      have := norm_nonneg z
      nlinarith
    nlinarith
  have h2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [pow_two, Complex.mul_re]; ring
  rw [h2]
  nlinarith [sq_nonneg (1 + z.re)]

lemma term_nonneg {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + 4 * (term (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) n).re
      + (term (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [term_zero]
  have hn0 : n ≠ 0 := hn.ne'
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [term_of_ne_zero hn0, term_of_ne_zero hn0, term_of_ne_zero hn0]
  set lam : ℝ := ArithmeticFunction.vonMangoldt n with hlam
  have hlam0 : 0 ≤ lam := ArithmeticFunction.vonMangoldt_nonneg
  set E : ℂ := (n : ℂ) ^ ((t : ℂ) * Complex.I) with hE
  have hEn : ‖E‖ = 1 := by
    rw [hE, norm_natCast_cpow_of_pos hn]; simp
  have hE0 : E ≠ 0 := by intro h; rw [h] at hEn; simp at hEn
  set p : ℝ := (n : ℝ) ^ σ with hp
  have hppos : 0 < p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) σ
  have hP : (n : ℂ) ^ (σ : ℂ) = (p : ℂ) := by
    rw [hp, Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp
  have h1 : (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) = (p : ℂ) * E := by
    rw [Complex.cpow_add _ _ hnc, hP]
  have h2 : (n : ℂ) ^ ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) = (p : ℂ) * E ^ 2 := by
    rw [Complex.cpow_add _ _ hnc, hP, hE, ← Complex.cpow_nat_mul]
    congr 2
    push_cast; ring
  rw [h1, h2, hP, MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0)]
  set z : ℂ := χ n * E⁻¹ with hz
  have hzn : ‖z‖ ≤ 1 := by
    rw [hz, norm_mul, norm_inv, hEn, inv_one, mul_one]
    exact DirichletCharacter.norm_le_one χ _
  have hq := quad_nonneg z hzn
  have hk : (lam : ℂ) / (p : ℂ) = ((lam / p : ℝ) : ℂ) := by push_cast; ring
  have e1 : χ n * (lam : ℂ) / ((p : ℂ) * E) = ((lam / p : ℝ) : ℂ) * z := by
    rw [hz, ← hk]; field_simp
  have e2 : χ n ^ 2 * (lam : ℂ) / ((p : ℂ) * E ^ 2) = ((lam / p : ℝ) : ℂ) * z ^ 2 := by
    rw [hz, ← hk]; field_simp
  rw [e1, e2, ← hk.symm.trans rfl]
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hlp : 0 ≤ lam / p := div_nonneg hlam0 hppos.le
  nlinarith

theorem h4_proof : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro d _ χ σ t hσ
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hσ
  have hs2 : 1 < ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I).re := by simpa using hσ
  have eZ := neg_logDeriv_zeta hs0
  have e1 := neg_logDeriv_L χ hs1
  have e2 := neg_logDeriv_L (χ ^ 2) hs2
  have sZ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs0
  have s1 : LSeriesSummable (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
      ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1
  have s2 : LSeriesSummable (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
      ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ 2) hs2
  have rZ : -(logDeriv riemannZeta (σ : ℂ)).re =
      ∑' n, (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, eZ, LSeries, Complex.re_tsum sZ]
  have r1 : -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
      ∑' n, (term (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) n).re := by
    rw [← Complex.neg_re, e1, LSeries, Complex.re_tsum s1]
  have r2 : -(logDeriv (χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re =
      ∑' n, (term (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re := by
    rw [← Complex.neg_re, e2, LSeries, Complex.re_tsum s2]
  have sZr := (Complex.reCLM.summable sZ)
  have s1r := (Complex.reCLM.summable s1)
  have s2r := (Complex.reCLM.summable s2)
  simp only [Complex.reCLM_apply] at sZr s1r s2r
  have hsum : 0 ≤ ∑' n, (3 * (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + 4 * (term (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) n).re
      + (term (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re) :=
    tsum_nonneg (fun n => term_nonneg χ σ t n)
  rw [Summable.tsum_add ((sZr.mul_left 3).add (s1r.mul_left 4)) s2r,
    Summable.tsum_add (sZr.mul_left 3) (s1r.mul_left 4), tsum_mul_left, tsum_mul_left,
    ← rZ, ← r1, ← r2] at hsum
  linarith

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 :=
  OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4.h4_proof

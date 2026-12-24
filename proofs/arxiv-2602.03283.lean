import OMAStatements.S_arxiv_2602_03283
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2602_03283

namespace OMA_H_S

lemma pdf_deriv (z : ℝ) : HasDerivAt stdGaussPDF (-z * stdGaussPDF z) z := by
  have e : stdGaussPDF = fun z => (√(2 * Real.pi))⁻¹ * Real.exp (-z^2/2) := by
    funext x
    simp [stdGaussPDF, gaussianPDFReal]
  rw [e]
  have h := ((((hasDerivAt_pow 2 z).neg).div_const 2).exp).const_mul (√(2 * Real.pi))⁻¹
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  push_cast
  ring

lemma stein (h h' : ℝ → ℝ) (hd : ∀ z : ℝ, HasDerivAt h (h' z) z)
    (h1 : Integrable (fun z => h z * stdGaussPDF z))
    (h2 : Integrable (fun z => h' z * stdGaussPDF z))
    (h3 : Integrable (fun z => z * h z * stdGaussPDF z)) :
    ∫ z : ℝ, z * h z * stdGaussPDF z = ∫ z : ℝ, h' z * stdGaussPDF z := by
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := h) (v := stdGaussPDF)
    (u' := h') (v' := fun z => -z * stdGaussPDF z) (fun x _ => hd x) (fun x _ => pdf_deriv x)
    (by
      refine h3.neg.congr (Filter.Eventually.of_forall fun z => ?_)
      simp only [Pi.neg_apply, Pi.mul_apply]; ring) h2 h1
  have e : (fun z => h z * (-z * stdGaussPDF z)) = fun z => -(z * h z * stdGaussPDF z) := by
    funext z; ring
  rw [e, integral_neg] at key
  linarith

lemma gint (f : ℝ → ℝ) : ∫ z, f z ∂(gaussianReal 0 1) = ∫ z, f z * stdGaussPDF z := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  congr 1; funext z
  simp [stdGaussPDF, mul_comm]

lemma m1 : ∫ z, z ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal

lemma m2 : ∫ z, z^2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id)
    aemeasurable_id m1
  rw [variance_id_gaussianReal] at h
  simpa using h.symm

end OMA_H_S

open OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_03283.main := by
  refine ⟨stein, ?_, ?_, ?_, ?_⟩
  · rw [← gint (fun z => z)]; exact m1
  · rw [← gint (fun z => z^2)]; exact m2
  · intro α _ ν _ ω hω0 hω1 φ φ' hX hd hi hi' hzi hp hzp γ eZ hden
    have hs : 0 < √(1 - ω) := Real.sqrt_pos.2 (by linarith)
    have hstein : ∫ p : (ℝ × α) × ℝ, φ' (√ω * p.1.1 + √(1 - ω) * p.2) p.1.2 ∂(ν.prod γ) = eZ / √(1 - ω) := by
      rw [eq_div_iff hs.ne', mul_comm]
      simp only [eZ, γ]
      rw [integral_prod _ hp, integral_prod _ hzp, ← integral_const_mul]
      congr 1; funext q
      simp only []
      rw [gint, gint (fun z => z * φ (√ω * q.1 + √(1 - ω) * z) q.2),
        stein (fun z => φ (√ω * q.1 + √(1 - ω) * z) q.2)
          (fun z => √(1 - ω) * φ' (√ω * q.1 + √(1 - ω) * z) q.2)
          (fun z => by
            have a := ((hasDerivAt_id z).const_mul (√(1 - ω))).const_add (√ω * q.1)
            have b := (hd (√ω * q.1 + √(1 - ω) * z) q.2).comp z a
            refine b.congr_deriv ?_
            ring)
          (hi q.1 q.2)
          (by
            refine ((hi' q.1 q.2).const_mul (√(1 - ω))).congr (Filter.Eventually.of_forall fun z => ?_)
            simp only []; ring)
          (hzi q.1 q.2), ← integral_const_mul]
      congr 1; funext z; ring
    refine ⟨?_, hstein, ?_, ?_⟩
    · intro x c
      have := ((hd x c).sub ((hasDerivAt_id x).const_mul (eZ / √(1 - ω)))).div_const
        (1 - (√ω / √(1 - ω)) * eZ)
      rw [mul_one] at this
      exact this
    · simp only [dmmseDeriv]
      rw [integral_div, integral_sub hp (integrable_const _), hstein]
      haveI : IsProbabilityMeasure γ := by simp only [γ]; infer_instance
      simp
    · haveI : IsProbabilityMeasure γ := by simp only [γ]; infer_instance
      have hz : Integrable (fun z : ℝ => z) γ :=
        (memLp_id_gaussianReal 1).integrable le_rfl
      have hz2 : Integrable (fun z : ℝ => z^2) γ :=
        (memLp_id_gaussianReal 2).integrable_sq
      have A : Integrable (fun p : (ℝ × α) × ℝ => p.1.1 * p.2) (ν.prod γ) := hX.mul_prod hz
      have B : Integrable (fun p : (ℝ × α) × ℝ => p.2^2) (ν.prod γ) := hz2.comp_snd ν
      have A0 : ∫ p : (ℝ × α) × ℝ, p.1.1 * p.2 ∂(ν.prod γ) = 0 := by
        rw [integral_prod_mul (fun q : ℝ × α => q.1) (fun z : ℝ => z)]
        simp [γ, m1]
      have B1 : ∫ p : (ℝ × α) × ℝ, p.2^2 ∂(ν.prod γ) = 1 := by
        rw [integral_fun_snd (fun z : ℝ => z^2)]
        simp [γ, m2]
      have C : Integrable (fun p : (ℝ × α) × ℝ => √ω * (p.1.1 * p.2) + √(1 - ω) * p.2^2) (ν.prod γ) :=
        (A.const_mul _).add (B.const_mul _)
      have e : (fun p : (ℝ × α) × ℝ => p.2 * dmmseEstimator ω eZ (φ (√ω * p.1.1 + √(1 - ω) * p.2) p.1.2)
          (√ω * p.1.1 + √(1 - ω) * p.2)) = fun p =>
          (p.2 * φ (√ω * p.1.1 + √(1 - ω) * p.2) p.1.2 - (eZ / √(1 - ω)) * (√ω * (p.1.1 * p.2) + √(1 - ω) * p.2^2)) / (1 - (√ω / √(1 - ω)) * eZ) := by
        funext p; simp only [dmmseEstimator]; ring
      rw [e, integral_div, integral_sub hzp (C.const_mul _), integral_const_mul,
        integral_add (A.const_mul _) (B.const_mul _), integral_const_mul, integral_const_mul, A0, B1]
      change (eZ - _) / _ = 0
      rw [mul_zero, zero_add, mul_one, div_mul_cancel₀ _ hs.ne', sub_self, zero_div]
  · intro μ μt _ _ δ ρ₁ ρ₂ hδ φ₁ φ₂ φ₃ hPi hPn hQi hQn
    refine ⟨?_, ?_, ?_⟩
    · simp only [matFstar]
      rw [integral_const_mul, integral_sub (integrable_const _) (hPi.const_mul _), integral_const_mul,
        inv_mul_cancel₀ hPn]
      simp
    · simp only [matGstar]
      rw [integral_const_mul, integral_sub (integrable_const _) (hQi.const_mul _), integral_const_mul,
        inv_mul_cancel₀ hQn]
      simp
    · intro lam hl hD
      have hs : √δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
      have hδ' := hδ.ne'
      have e1 : matQtilde δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam / √δ = ρ₁ * φ₃ lam / matD δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam := by
        unfold matQtilde; field_simp
      have e2 : matPtilde δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam / √δ = ρ₂ * φ₃ lam / matD δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam := by
        unfold matPtilde; field_simp
      have e3 : matQ δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam / (δ * lam) = (ρ₁ * φ₁ lam + 1) / matD δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam := by
        unfold matQ; field_simp
      rw [e1, e2, e3]
      unfold matP
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> (try unfold matD) <;> ring

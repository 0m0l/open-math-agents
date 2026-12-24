import OMAStatements.S_mo_413170
import Mathlib.Tactic

open Filter Topology
open OMA.S_mo_413170 (fubiniStudyForm)

namespace FubiniStudyProof

private theorem self_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a : V) : inner ℂ a a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K a

private theorem diagonal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a ξ : V) :
    fubiniStudyForm a ξ ξ =
      (((‖ξ‖ ^ 2 * ‖a‖ ^ 2 - ‖inner ℂ a ξ‖ ^ 2) / ‖a‖ ^ 4 : ℝ) : ℂ) := by
  unfold fubiniStudyForm
  rw [self_inner, ← inner_conj_symm ξ a, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul]

private theorem norm_curve {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a ξ : V) (x : ℝ) :
    ‖a + (x : ℂ) • ξ‖ ^ 2 = ‖a‖ ^ 2 + (2 * (inner ℂ a ξ).re) * x + ‖ξ‖ ^ 2 * x ^ 2 := by
  rw [← Complex.ofReal_inj, ← self_inner]
  push_cast
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    self_inner, Complex.conj_ofReal, Complex.ofReal_pow]
  have h : inner ℂ a ξ + inner ℂ ξ a = (2 : ℂ) * ↑(inner ℂ a ξ).re := by
    have hc : inner ℂ ξ a = (starRingEnd ℂ) (inner ℂ a ξ) := (inner_conj_symm ξ a).symm
    rw [hc]
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.add_conj (inner ℂ a ξ)
  linear_combination (x : ℂ) * h

private theorem quad_deriv (A B C x : ℝ) :
    HasDerivAt (fun t : ℝ => A + B * t + C * t ^ 2) (B + 2 * C * x) x := by
  have h₁ : HasDerivAt (fun t : ℝ => A + B * t) B x := by
    simpa [id] using ((hasDerivAt_id x).const_mul B).const_add A
  have h₂ : HasDerivAt (fun t : ℝ => C * t ^ 2) (2 * C * x) x := by
    simpa [id, mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_id x).pow 2).const_mul C
  exact h₁.add h₂

private theorem log_first (A B C x : ℝ) (h : A + B * x + C * x ^ 2 ≠ 0) :
    deriv (fun t : ℝ => Real.log (A + B * t + C * t ^ 2)) x =
      (B + 2 * C * x) / (A + B * x + C * x ^ 2) := by
  simpa [div_eq_mul_inv, mul_comm] using ((quad_deriv A B C x).log h).deriv

private theorem log_second (A B C : ℝ) (hA : A ≠ 0) :
    deriv (deriv (fun t : ℝ => Real.log (A + B * t + C * t ^ 2))) 0 =
      (2 * C * A - B ^ 2) / A ^ 2 := by
  have hc : ContinuousAt (fun t : ℝ => A + B * t + C * t ^ 2) 0 :=
    (quad_deriv A B C 0).continuousAt
  have hn : ∀ᶠ t : ℝ in 𝓝 0, A + B * t + C * t ^ 2 ≠ 0 :=
    (hc.ne_iff_eventually_ne continuousAt_const).mp (by simpa using hA)
  have he : deriv (fun t : ℝ => Real.log (A + B * t + C * t ^ 2)) =ᶠ[𝓝 0]
      (fun t : ℝ => (B + 2 * C * t) / (A + B * t + C * t ^ 2)) := by
    filter_upwards [hn] with t ht using log_first A B C t ht
  rw [he.deriv_eq]
  have hd := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * C)).const_add B).div
    (quad_deriv A B C 0) (by simpa using hA)
  simpa [id, pow_two, Pi.div_def] using hd.deriv

private theorem log_mixed (A B C ρ : ℝ) (hA : A ≠ 0) :
    deriv (fun u : ℝ =>
      deriv (fun x : ℝ => Real.log ((A + B * x + C * x ^ 2) + u ^ 2 * ρ)) 0) 0 = 0 := by
  have hc : ContinuousAt (fun u : ℝ => A + u ^ 2 * ρ) 0 := by fun_prop
  have hn : ∀ᶠ u : ℝ in 𝓝 0, A + u ^ 2 * ρ ≠ 0 :=
    (hc.ne_iff_eventually_ne continuousAt_const).mp (by simpa using hA)
  have he : (fun u : ℝ =>
      deriv (fun x : ℝ => Real.log ((A + B * x + C * x ^ 2) + u ^ 2 * ρ)) 0) =ᶠ[𝓝 0]
      (fun u : ℝ => B / (A + u ^ 2 * ρ)) := by
    filter_upwards [hn] with u hu
    have hh : (fun x : ℝ => Real.log ((A + B * x + C * x ^ 2) + u ^ 2 * ρ)) =
        (fun x : ℝ => Real.log (A + u ^ 2 * ρ + B * x + C * x ^ 2)) := by
      funext x
      congr 1
      ring
    rw [hh]
    simpa using log_first (A + u ^ 2 * ρ) B C 0 (by simpa using hu)
  rw [he.deriv_eq]
  have hd := (hasDerivAt_const (0 : ℝ) B).div
    ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const ρ).const_add A) (by simpa using hA)
  simpa [id, Pi.div_def] using hd.deriv

end FubiniStudyProof

open FubiniStudyProof

theorem OMA.solution : type_of% @OMA.S_mo_413170.main := by
  intro V _ _ a ha
  have ha₀ : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have ha₂ : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero _ ha₀
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ξ η
    unfold fubiniStudyForm
    simp only [map_div₀, map_sub, map_mul, Complex.conj_ofReal, inner_conj_symm]
    ring
  · intro c hc ξ η
    have hc₀ : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    have hscale (p q : V) :
        inner ℂ (c • p) (c • q) = ((‖c‖ ^ 2 : ℝ) : ℂ) * inner ℂ p q := by
      rw [inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
    simp only [fubiniStudyForm, hscale, norm_smul, Complex.ofReal_pow, Complex.ofReal_mul]
    have hc' : (↑‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
    have ha' : (↑‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀
    field_simp
  · intro c ξ
    constructor <;> simp only [fubiniStudyForm, inner_smul_left, inner_smul_right, self_inner] <;>
      simp only [div_eq_mul_inv] <;> ring
  · intro ξ
    rw [diagonal]
    simp only [Complex.ofReal_re, Complex.ofReal_im, true_and]
    constructor
    · apply div_nonneg _ (by positivity)
      have h := norm_inner_le_norm (𝕜 := ℂ) a ξ
      have hh := mul_self_le_mul_self (norm_nonneg _) h
      rw [← sq, ← sq, mul_pow, mul_comm (‖a‖ ^ 2)] at hh
      exact sub_nonneg.mpr hh
    · intro hξ hξ₀
      simp only [hξ, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
      exact div_pos (mul_pos (pow_pos (norm_pos_iff.mpr hξ₀) _) (pow_pos (norm_pos_iff.mpr ha) _))
        (pow_pos (norm_pos_iff.mpr ha) _)
  · intro ξ ρ
    have hreal : (fun x : ℝ => Real.log (‖a + (x : ℂ) • ξ‖ ^ 2)) =
        (fun x : ℝ => Real.log (‖a‖ ^ 2 + (2 * (inner ℂ a ξ).re) * x + ‖ξ‖ ^ 2 * x ^ 2)) := by
      funext x
      rw [norm_curve]
    have himag : (fun x : ℝ => Real.log (‖a + ((x : ℂ) * Complex.I) • ξ‖ ^ 2)) =
        (fun x : ℝ => Real.log (‖a‖ ^ 2 + (-2 * (inner ℂ a ξ).im) * x + ‖ξ‖ ^ 2 * x ^ 2)) := by
      funext x
      rw [mul_smul, norm_curve, inner_smul_right, norm_smul, Complex.norm_I, one_mul, Complex.mul_re]
      simp
    have hhor : (fun u : ℝ => Real.log (‖a‖ ^ 2 + u ^ 2 * ρ)) =
        (fun u : ℝ => Real.log (‖a‖ ^ 2 + 0 * u + ρ * u ^ 2)) := by
      funext u
      rw [zero_mul, add_zero, mul_comm ρ]
    refine ⟨?_, ?_, ?_⟩
    · rw [hreal, himag, log_second _ _ _ ha₂, log_second _ _ _ ha₂, diagonal, Complex.ofReal_re,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring_nf
    · rw [hhor, log_second _ _ _ ha₂]
      field_simp
      ring
    · simp_rw [norm_curve]
      exact log_mixed _ _ _ _ ha₂

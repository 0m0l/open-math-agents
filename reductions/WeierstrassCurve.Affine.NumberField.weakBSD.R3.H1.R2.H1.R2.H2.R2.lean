import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R2.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R2.H2
-- Credit: @simonchenjh98

/-!
Split the degree > 1 analytic continuation into uncompleted L-series continuation
across the three standard field-signature regimes (totally real, CM, and mixed-signature),
while factoring out the archimedean completion `(Complex.Gammaℂ s) ^ Module.finrank ℚ K`
using the analyticity and nonvanishing of `Complex.Gammaℂ` on `Re(s) > 0`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R2

open NumberField

private lemma gamma_ne {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  apply mul_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos hs)
  apply mul_ne_zero two_ne_zero
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))

private lemma complete_continuation {K : Type} [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K) {L : ℂ → ℂ}
    (hL_an : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re})
    (hL_eq : ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s : ℂ | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s := by
  let d : ℕ := Module.finrank ℚ K
  refine ⟨fun s : ℂ ↦ L s * (Complex.Gammaℂ s) ^ d, ?_, ?_⟩
  · intro s hs
    have hre : 0 < s.re := lt_trans (by norm_num) hs
    have hgamma : AnalyticAt ℂ Complex.Gammaℂ s := by
      have h := (Complex.differentiable_Gammaℂ_inv.analyticAt s).inv
        (inv_ne_zero (gamma_ne hre))
      change AnalyticAt ℂ (fun z : ℂ ↦ ((Complex.Gammaℂ z)⁻¹)⁻¹) s at h
      simpa only [inv_inv] using h
    exact (hL_an s hs).mul (hgamma.pow d)
  · intro s hs
    have hre : 0 < s.re := lt_trans (by norm_num) hs
    have hgn : Complex.Gammaℂ s ≠ 0 := gamma_ne hre
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hgn, one_pow, mul_one, hL_eq s hs]

/-- Uncompleted analytic continuation on `Re(s) > 1/2` over totally real number fields of degree > 1. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- Uncompleted analytic continuation on `Re(s) > 1/2` over CM fields of degree > 1. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- Uncompleted analytic continuation on `Re(s) > 1/2` over non-totally-real, non-CM fields of degree > 1. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K → ¬ IsTotallyReal K → ¬ IsCMField K →
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2.H2 := by
  intro htr hcm hmix K _ _ _ E _ hd
  by_cases hr : IsTotallyReal K
  · haveI : IsTotallyReal K := hr
    obtain ⟨L, hL_an, hL_eq⟩ := htr K E hd
    exact complete_continuation E hL_an hL_eq
  · by_cases hc : IsCMField K
    · haveI : IsCMField K := hc
      obtain ⟨L, hL_an, hL_eq⟩ := hcm K E hd
      exact complete_continuation E hL_an hL_eq
    · obtain ⟨L, hL_an, hL_eq⟩ := hmix K E hd hr hc
      exact complete_continuation E hL_an hL_eq

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R2

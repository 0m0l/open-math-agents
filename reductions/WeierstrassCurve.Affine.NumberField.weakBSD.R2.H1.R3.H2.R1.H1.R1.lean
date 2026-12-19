import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1
import Mathlib

/-!
Split the Hasse-Weil global analytic continuation over a number field `K` into two
standard analytic ingredients for the completed L-function `Λ(E/K, s)`:
- H1: Analytic continuation of `Λ(s) = A^s * Γ(s)^[K:ℚ] * L(E/K, s)` to the right
  half-plane `Re s > 1/2`.
- H2: Functional equation `Λ(2 - s) = ε * Λ(s)` (`ε^2 = 1`) on the critical strip
  `1/2 < Re s < 3/2`.
From H1 and H2 we glue `Λ(s)` and `ε * Λ(2 - s)` across the open strip `1/2 < Re s < 3/2`
into an entire function `Λ̃`, then divide by `A^s * Γ(s)^[K:ℚ]` using the entirety of
`1 / Γ(s)` (`Complex.differentiable_one_div_Gamma`) to obtain a global analytic
continuation `L` of `E.LSeries`.
-/

open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1

/-- Analytic continuation of the completed L-function `Λ(E/K, s)` to `Re s > 1/2`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ (A : ℝ) (Λ : ℂ → ℂ), 0 < A ∧
      (∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ Λ s) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        Λ s = (A : ℂ) ^ s * (Complex.Gamma s) ^ (Module.finrank ℚ K) * E.LSeries s

/-- Functional equation `Λ(2 - s) = ε * Λ(s)` (`ε^2 = 1`) of the completed L-function
on the critical strip `1/2 < Re s < 3/2`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (A : ℝ) (Λ : ℂ → ℂ),
    0 < A →
    (∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ Λ s) →
    (∀ s : ℂ, 3 / 2 < s.re →
      Λ s = (A : ℂ) ^ s * (Complex.Gamma s) ^ (Module.finrank ℚ K) * E.LSeries s) →
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ s : ℂ, 1 / 2 < s.re → s.re < 3 / 2 →
      Λ (2 - s) = ε * Λ s

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1.H1 := by
  classical
  intro h1 h2 K _ _ _ E hE
  obtain ⟨A, Λ, hA_pos, hΛ_an, hΛ_eq⟩ := h1 K E
  obtain ⟨ε, hε2, hfe⟩ := h2 K E A Λ hA_pos hΛ_an hΛ_eq
  let Λtilde : ℂ → ℂ := fun s ↦ if 1 / 2 < s.re then Λ s else ε * Λ (2 - s)
  have hΛtilde_an : ∀ z : ℂ, AnalyticAt ℂ Λtilde z := by
    intro z
    by_cases hz : 1 / 2 < z.re
    · have hev : Λtilde =ᶠ[𝓝 z] Λ := by
        refine Filter.eventually_of_mem ((Complex.isOpen_re_gt (1 / 2)).mem_nhds hz) ?_
        intro s hs
        exact if_pos hs
      exact (hΛ_an z hz).congr hev.symm
    · have hz_lt : z.re < 3 / 2 := by linarith
      have hopen : IsOpen {s : ℂ | s.re < 3 / 2} :=
        isOpen_lt Complex.continuous_re continuous_const
      have hev : Λtilde =ᶠ[𝓝 z] (fun s ↦ ε * Λ (2 - s)) := by
        refine Filter.eventually_of_mem (hopen.mem_nhds hz_lt) ?_
        intro s hs
        by_cases hs1 : 1 / 2 < s.re
        · dsimp only [Λtilde]
          rw [if_pos hs1]
          have hfe_s := hfe s hs1 hs
          calc Λ s = 1 * Λ s := (one_mul _).symm
            _ = ε ^ 2 * Λ s := by rw [hε2]
            _ = ε * (ε * Λ s) := by ring
            _ = ε * Λ (2 - s) := by rw [hfe_s]
        · exact if_neg hs1
      have h2z : 1 / 2 < (2 - z).re := by
        simp only [Complex.sub_re, Complex.re_ofNat]
        linarith
      have hcomp : AnalyticAt ℂ (fun s ↦ ε * Λ (2 - s)) z := by
        have hsub : AnalyticAt ℂ (fun s : ℂ ↦ (2 : ℂ) - s) z :=
          analyticAt_const.sub analyticAt_id
        exact analyticAt_const.mul ((hΛ_an (2 - z) h2z).comp hsub)
      exact hcomp.congr hev.symm
  let d : ℕ := Module.finrank ℚ K
  let L : ℂ → ℂ := fun s ↦
    Λtilde s * Complex.exp (-s * Complex.log (A : ℂ)) * ((Complex.Gamma s)⁻¹) ^ d
  refine ⟨L, fun z ↦ ?_, fun s hs ↦ ?_⟩
  · have hexp_an : AnalyticAt ℂ (fun s : ℂ ↦ Complex.exp (-s * Complex.log (A : ℂ))) z := by
      have hlin : AnalyticAt ℂ (fun s : ℂ ↦ -s * Complex.log (A : ℂ)) z :=
        analyticAt_id.neg.mul analyticAt_const
      exact hlin.cexp
    have hgam_an : AnalyticAt ℂ (fun s : ℂ ↦ ((Complex.Gamma s)⁻¹) ^ d) z := by
      have hinv : AnalyticAt ℂ (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) z :=
        Complex.differentiable_one_div_Gamma.analyticAt z
      exact hinv.pow d
    exact ((hΛtilde_an z).mul hexp_an).mul hgam_an
  · have hs_half : 1 / 2 < s.re := by linarith
    have hs_pos : 0 < s.re := by linarith
    have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hA_pos)
    have hcpow : (A : ℂ) ^ s = Complex.exp (s * Complex.log (A : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hA_ne, mul_comm]
    have hgam_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_pos
    have hgam_pow_ne : (Complex.Gamma s) ^ d ≠ 0 := pow_ne_zero d hgam_ne
    have hΛs : Λtilde s = Λ s := if_pos hs_half
    dsimp only [L]
    rw [hΛs, hΛ_eq s hs, hcpow]
    have hexp_cancel :
        Complex.exp (s * Complex.log (A : ℂ)) * Complex.exp (-s * Complex.log (A : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : s * Complex.log (A : ℂ) + -s * Complex.log (A : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    have hgam_cancel : (Complex.Gamma s) ^ d * ((Complex.Gamma s)⁻¹) ^ d = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hgam_ne, one_pow]
    calc Complex.exp (s * Complex.log (A : ℂ)) * (Complex.Gamma s) ^ d * E.LSeries s *
            Complex.exp (-s * Complex.log (A : ℂ)) * ((Complex.Gamma s)⁻¹) ^ d
        = (Complex.exp (s * Complex.log (A : ℂ)) * Complex.exp (-s * Complex.log (A : ℂ))) *
            ((Complex.Gamma s) ^ d * ((Complex.Gamma s)⁻¹) ^ d) * E.LSeries s := by ring
      _ = 1 * 1 * E.LSeries s := by rw [hexp_cancel, hgam_cancel]
      _ = E.LSeries s := by ring

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1

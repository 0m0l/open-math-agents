import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

-- Pole bound for the log derivative of zeta via the entire function (s - 1) zeta (s).

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3

open Complex Filter Set
open scoped Topology

lemma zetaReg_eq {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
  simp [DirichletCharacter.LFunctionTrivChar₁, hs, DirichletCharacter.LFunction_modOne_eq]

lemma logDeriv_zetaReg {s : ℂ} (hs : 1 < s.re) :
    logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) s = (s - 1)⁻¹ + logDeriv riemannZeta s := by
  have hne : s ≠ 1 := by intro h; simp [h] at hs
  have he : (DirichletCharacter.LFunctionTrivChar₁ 1) =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z :=
    (eventually_ne_nhds hne).mono fun _ hz => zetaReg_eq hz
  rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds, ← logDeriv_apply, logDeriv_mul]
  · simp [logDeriv_apply, one_div]
  · exact sub_ne_zero.mpr hne
  · exact riemannZeta_ne_zero_of_one_lt_re hs
  · fun_prop
  · exact differentiableAt_riemannZeta hne

lemma zetaReg_ne_zero (x : ℝ) (hx : 1 ≤ x) :
    DirichletCharacter.LFunctionTrivChar₁ 1 (x : ℂ) ≠ 0 := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]; simp
  · have hne : (x : ℂ) ≠ 1 := by
      intro h'; have := congrArg Complex.re h'; simp at this; linarith
    rw [zetaReg_eq hne]
    refine mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_lt_re ?_)
    simpa using h

theorem h3_proof : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  set g := DirichletCharacter.LFunctionTrivChar₁ 1 with hg
  have hgd : Differentiable ℂ g := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hga : AnalyticOnNhd ℂ g univ := hgd.differentiableOn.analyticOnNhd isOpen_univ
  have hgd' : Continuous (deriv g) := by
    have := hga.deriv
    exact continuous_iff_continuousAt.mpr fun z => (this z (mem_univ z)).continuousAt
  have hcont : ContinuousOn (fun x : ℝ => (logDeriv g (x : ℂ)).re) (Icc 1 2) := by
    intro x hx
    have hx1 : 1 ≤ x := hx.1
    apply ContinuousAt.continuousWithinAt
    apply Complex.continuous_re.continuousAt.comp
    simp only [logDeriv_apply]
    apply ContinuousAt.div
    · exact (hgd'.comp Complex.continuous_ofReal).continuousAt
    · exact (hgd.continuous.comp Complex.continuous_ofReal).continuousAt
    · exact zetaReg_ne_zero x hx1
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro σ hσ1 hσ2
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ1
  have hL := logDeriv_zetaReg hs
  have hb := hC σ ⟨hσ1.le, hσ2⟩
  rw [Real.norm_eq_abs] at hb
  have hz : logDeriv riemannZeta (σ : ℂ) = logDeriv g (σ : ℂ) - ((σ : ℂ) - 1)⁻¹ := by
    rw [hL]; ring
  rw [hz, Complex.sub_re]
  have hinv : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_inv,
      Complex.ofReal_re, one_div]
  rw [hinv]
  have := neg_abs_le ((logDeriv g (σ : ℂ)).re)
  have := le_max_left C 0
  linarith

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 :=
  OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3.h3_proof

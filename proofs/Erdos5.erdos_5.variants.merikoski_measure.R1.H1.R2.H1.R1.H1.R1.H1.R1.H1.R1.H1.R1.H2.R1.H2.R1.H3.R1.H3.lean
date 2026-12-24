import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3

open Complex Filter DirichletCharacter Set
open scoped Topology

-- A quadratic character is its own inverse.
lemma inv_self_of_sq {d : ℕ} (χ : DirichletCharacter ℂ d) (h : χ ^ 2 = 1) : χ⁻¹ = χ :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h)

-- Real characters have L-functions symmetric under complex conjugation, away from s = 1.
lemma LFunction_conj {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hreal : χ⁻¹ = χ) (s : ℂ) (hs : s ≠ 1) :
    χ.LFunction ((starRingEnd ℂ) s) = (starRingEnd ℂ) (χ.LFunction s) := by
  set U : Set ℂ := {1}ᶜ with hUdef
  have hUo : IsOpen U := isOpen_compl_singleton
  have hUc : IsPreconnected U :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
      (1 : ℂ)).isPreconnected
  have hdiff : DifferentiableOn ℂ χ.LFunction U := fun z hz =>
    (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt
  set g : ℂ → ℂ := (starRingEnd ℂ) ∘ χ.LFunction ∘ (starRingEnd ℂ) with hgdef
  have hg : DifferentiableOn ℂ g U := by
    intro z hz
    have hz' : (starRingEnd ℂ) z ≠ 1 := by
      intro h; apply hz
      have := congrArg (starRingEnd ℂ) h
      exact Set.mem_singleton_iff.mpr (by simpa only [Complex.conj_conj, map_one] using this)
    have h := (DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl hz')).conj_conj
    simp only [Complex.conj_conj] at h
    exact h.differentiableWithinAt
  have hcχ : ∀ a : ZMod d, (starRingEnd ℂ) (χ a) = χ a := by
    intro a
    rw [starRingEnd_apply, MulChar.star_apply', hreal]
  have h2U : (2 : ℂ) ∈ U := by
    simp only [hUdef, mem_compl_iff, mem_singleton_iff]; norm_num
  have key : EqOn g χ.LFunction U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hUo)
      (hdiff.analyticOnNhd hUo) hUc h2U ?_
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by simp)]
      with z hz
    have hz' : 1 < z.re := hz
    have hzc : 1 < ((starRingEnd ℂ) z).re := by rw [Complex.conj_re]; exact hz'
    simp only [hgdef, Function.comp_apply]
    rw [DirichletCharacter.LFunction_eq_LSeries χ hzc, DirichletCharacter.LFunction_eq_LSeries χ hz',
      LSeries, LSeries, Complex.conj_tsum]
    congr 1
    funext n
    rw [LSeries.term_def, LSeries.term_def]
    split_ifs with hn
    · simp
    · have harg : (n : ℂ).arg ≠ Real.pi := by
        rw [Complex.natCast_arg]
        exact Real.pi_pos.ne
      rw [map_div₀, hcχ, Complex.cpow_conj _ _ harg, Complex.conj_conj, Complex.conj_natCast]
  have hsc : (starRingEnd ℂ) s ∈ U := by
    simp only [hUdef, mem_compl_iff, mem_singleton_iff]
    intro h; apply hs
    have := congrArg (starRingEnd ℂ) h
    simpa only [Complex.conj_conj, map_one] using this
  have := key hsc
  simp only [hgdef, Function.comp_apply, Complex.conj_conj] at this
  exact this.symm

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3

open OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3 in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro d _ χ hreal ρ hz
  by_cases h1 : ρ = 1
  · rw [h1, map_one]; rw [h1] at hz; exact hz
  · rw [LFunction_conj χ (inv_self_of_sq χ hreal) ρ h1, hz, map_zero]

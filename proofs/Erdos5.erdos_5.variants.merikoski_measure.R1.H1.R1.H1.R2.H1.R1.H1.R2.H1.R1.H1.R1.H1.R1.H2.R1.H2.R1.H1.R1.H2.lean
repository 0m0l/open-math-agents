import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 states the same proposition as OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2,
-- solved in proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.lean (LTS f29abc2). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29abc2d6fdc3966dfa14b0179017557d04b034c/proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

-- Credit: @bigdegenenergy

-- Zero symmetry rho -> 1 - conj rho for every primitive character, via the functional
-- equation for the inverse character and complex conjugation.

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

open Complex Filter DirichletCharacter
open scoped Topology

-- A primitive character of modulus above 2 is not the trivial character.
lemma ne_one_of_primitive {d : ℕ} [NeZero d] (hd : 2 < d) (χ : DirichletCharacter ℂ d)
    (hprim : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  rw [h, DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
  omega

-- Complex conjugation sends the L-function of a character to that of its inverse.
lemma LFunction_conj {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) (s : ℂ) :
    χ⁻¹.LFunction ((starRingEnd ℂ) s) = (starRingEnd ℂ) (χ.LFunction s) := by
  have hdiff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  have hdiffi : Differentiable ℂ χ⁻¹.LFunction :=
    DirichletCharacter.differentiable_LFunction (inv_ne_one.mpr hχ)
  set g : ℂ → ℂ := (starRingEnd ℂ) ∘ χ.LFunction ∘ (starRingEnd ℂ) with hgdef
  have hg : Differentiable ℂ g := by
    intro z
    have h := (hdiff ((starRingEnd ℂ) z)).conj_conj
    simpa only [Complex.conj_conj] using h
  have hcχ : ∀ a : ZMod d, (starRingEnd ℂ) (χ a) = χ⁻¹ a := by
    intro a
    rw [starRingEnd_apply, MulChar.star_apply']
  have key : g = χ⁻¹.LFunction := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hg.analyticAt z)
      (fun z _ => hdiffi.analyticAt z) (z₀ := 2) ?_
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by simp)]
      with z hz
    have hz' : 1 < z.re := hz
    have hzc : 1 < ((starRingEnd ℂ) z).re := by rw [Complex.conj_re]; exact hz'
    simp only [hgdef, Function.comp_apply]
    rw [DirichletCharacter.LFunction_eq_LSeries χ hzc, DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hz',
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
  have := congrFun key ((starRingEnd ℂ) s)
  simp only [hgdef, Function.comp_apply, Complex.conj_conj] at this
  exact this.symm

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

open OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro d _ hd χ hprim _hnr ρ h0 h1 hz
  have hne := ne_one_of_primitive hd χ hprim
  have hd1 : d ≠ 1 := by omega
  have hprimi : (χ⁻¹).IsPrimitive := by
    unfold DirichletCharacter.IsPrimitive at hprim ⊢
    rw [DirichletCharacter.conductor_inv]
    exact hprim
  have hΓ : DirichletCharacter.gammaFactor χ ρ ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos h0
    · rw [ho.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith)
  have hc : DirichletCharacter.completedLFunction χ ρ = 0 := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (Or.inr hd1)
    rw [hz, eq_comm, div_eq_zero_iff] at h
    exact h.resolve_right hΓ
  have hc1 : DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 := by
    rw [hprimi.completedLFunction_one_sub, inv_inv, hc, mul_zero]
  have hL1 : χ⁻¹.LFunction (1 - ρ) = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - ρ) (Or.inr hd1), hc1,
      zero_div]
  have hsym : 1 - (starRingEnd ℂ) ρ = (starRingEnd ℂ) (1 - ρ) := by
    rw [map_sub, map_one]
  have hcj := LFunction_conj χ⁻¹ (inv_ne_one.mpr hne) (1 - ρ)
  rw [inv_inv] at hcj
  rw [hsym, hcj, hL1, map_zero]

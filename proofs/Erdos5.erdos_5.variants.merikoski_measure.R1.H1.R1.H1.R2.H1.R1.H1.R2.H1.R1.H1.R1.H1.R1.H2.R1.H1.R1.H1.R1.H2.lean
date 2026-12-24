import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

open Complex Filter DirichletCharacter
open scoped Topology

-- A quadratic character is its own inverse.
lemma inv_self_of_sq {d : ℕ} (χ : DirichletCharacter ℂ d) (h : χ ^ 2 = 1) : χ⁻¹ = χ :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h)

-- A primitive character of modulus above 2 is not the trivial character.
lemma ne_one_of_primitive {d : ℕ} [NeZero d] (hd : 2 < d) (χ : DirichletCharacter ℂ d)
    (hprim : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  rw [h, DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
  omega

-- Real characters have L-functions symmetric under complex conjugation.
lemma LFunction_conj {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1)
    (hreal : χ⁻¹ = χ) (s : ℂ) :
    χ.LFunction ((starRingEnd ℂ) s) = (starRingEnd ℂ) (χ.LFunction s) := by
  have hdiff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  set g : ℂ → ℂ := (starRingEnd ℂ) ∘ χ.LFunction ∘ (starRingEnd ℂ) with hgdef
  have hg : Differentiable ℂ g := by
    intro z
    have h := (hdiff ((starRingEnd ℂ) z)).conj_conj
    simpa only [Complex.conj_conj] using h
  have hcχ : ∀ a : ZMod d, (starRingEnd ℂ) (χ a) = χ a := by
    intro a
    rw [starRingEnd_apply, MulChar.star_apply', hreal]
  have key : g = χ.LFunction := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hg.analyticAt z)
      (fun z _ => hdiff.analyticAt z) (z₀ := 2) ?_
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
  have := congrFun key ((starRingEnd ℂ) s)
  simp only [hgdef, Function.comp_apply, Complex.conj_conj] at this
  exact this.symm

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

open OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro d _ hd χ hprim hreal ρ h0 h1 hz
  have hinv := inv_self_of_sq χ hreal
  have hne := ne_one_of_primitive hd χ hprim
  have hd1 : d ≠ 1 := by omega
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
  have hc1 : DirichletCharacter.completedLFunction χ (1 - ρ) = 0 := by
    rw [hprim.completedLFunction_one_sub, hinv, hc, mul_zero]
  have hL1 : χ.LFunction (1 - ρ) = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ (1 - ρ) (Or.inr hd1), hc1,
      zero_div]
  have hsym : 1 - (starRingEnd ℂ) ρ = (starRingEnd ℂ) (1 - ρ) := by
    rw [map_sub, map_one]
  rw [hsym, LFunction_conj χ hne hinv, hL1, map_zero]

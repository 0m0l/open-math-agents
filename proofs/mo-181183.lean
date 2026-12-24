import OMAStatements.S_mo_181183
import Mathlib

-- Problem: mo-181183
-- Upstream: https://mathoverflow.net/questions/181183
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux181183
open OMA.S_mo_181183

theorem ipow2 (n : ℤ) : Complex.I ^ (2*n) = (-1 : ℂ)^n := by
  rw [zpow_mul, zpow_two, Complex.I_mul_I]

theorem negpow (p : ℤ) : (-1 : ℂ)^(-p) = (-1)^p := by
  rw [← inv_zpow', inv_neg_one]

theorem lineRank : Module.finrank ℂ (ℂ ∙ ((1 : ℂ), Complex.I)) = 1 :=
  finrank_span_singleton (by simp [Prod.ext_iff])

theorem hodge_le (p q k : ℤ) (h : ¬ k ≤ p) : hodgeFil p q k ≤ ℂ ∙ ((1 : ℂ), Complex.I) := by
  unfold hodgeFil; split_ifs <;> simp_all

theorem gamma_bot (p q k : ℤ) (h : ¬ k ≤ p) : gammaFil p q k = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hx' : bettiInclusion x ∈ (ℂ ∙ ((1 : ℂ), Complex.I)) := hodge_le p q k h hx
  rw [Submodule.mem_span_singleton] at hx'
  obtain ⟨c, hc⟩ := hx'
  simp only [bettiInclusion, LinearMap.prod_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, Prod.ext_iff, Prod.smul_mk, smul_eq_mul] at hc
  obtain ⟨h1, h2⟩ := hc
  simp at h1 h2
  have e1 : x.1 = 0 := by
    have := congrArg Complex.im h2
    rw [h1] at this
    simpa using this
  have e2 : x.2 = 0 := by
    have := congrArg Complex.re h2
    rw [h1] at this
    simp [e1] at this
    exact_mod_cast this.symm
  exact Prod.ext e1 e2

theorem gamma_top (p q k : ℤ) (h : k ≤ p) : gammaFil p q k = ⊤ := by
  simp [gammaFil, hodgeFil, h]

theorem frobRank (b : Bool) : Module.finrank ℝ (frobeniusLine b) = 1 := by
  cases b <;> exact finrank_span_singleton (by simp)

end OMA.Aux181183

open OMA.S_mo_181183 OMA.Aux181183 in
theorem OMA.solution : type_of% @OMA.S_mo_181183.main := by
  intro p q hp hq hpq
  have hpq' : p < q := by omega
  have hne : p ≠ q := by omega
  have Hp : hodgeGrade p q p = 1 := by
    have a : hodgeFil p q p = ⊤ := by simp [hodgeFil]
    have b : hodgeFil p q (p+1) = ℂ ∙ ((1 : ℂ), Complex.I) := by
      simp [hodgeFil, show p + 1 ≤ q by omega]
    rw [hodgeGrade, a, b, lineRank, finrank_top]
    simp
  have Hq : hodgeGrade p q q = 1 := by
    have a : hodgeFil p q q = ℂ ∙ ((1 : ℂ), Complex.I) := by
      simp [hodgeFil, show ¬ q ≤ p by omega]
    have b : hodgeFil p q (q+1) = ⊥ := by
      simp [hodgeFil, show ¬ q + 1 ≤ p by omega]
    rw [hodgeGrade, a, b, lineRank, finrank_bot]
    simp
  have Gp : gammaGrade p q p = 2 := by
    rw [gammaGrade, gamma_top p q p le_rfl, gamma_bot p q (p+1) (by omega), finrank_top,
      finrank_bot]
    simp
  have Gq : gammaGrade p q q = 0 := by
    rw [gammaGrade, gamma_bot p q q (by omega), gamma_bot p q (q+1) (by omega), finrank_bot]
    simp
  have Sp : ∀ b, signedGammaGrade p q p b = 1 := by
    intro b
    rw [signedGammaGrade, gamma_top p q p le_rfl, gamma_bot p q (p+1) (by omega), top_inf_eq,
      bot_inf_eq, frobRank, finrank_bot]
    simp
  have Sq : ∀ b, signedGammaGrade p q q b = 0 := by
    intro b
    rw [signedGammaGrade, gamma_bot p q q (by omega), gamma_bot p q (q+1) (by omega),
      bot_inf_eq, finrank_bot]
    simp
  have hodd : Odd (q - p) := ⟨-p-1, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold deligneReal
    rw [show q - p + 1 = 2 * (-p) by omega, ipow2, negpow]
  · unfold deligneComplex deligneComplexLine
    rw [max_eq_right hpq'.le, min_eq_left hpq'.le, max_eq_left hpq'.le, min_eq_right hpq'.le,
      ← zpow_add₀ Complex.I_ne_zero, show q - p + (q - p) = 2 * (q - p) by ring, ipow2,
      hodd.neg_one_zpow]
  · unfold fontainePerrinRiouReal
    rw [Finset.sum_pair hne]
    simp only [filtrationTerm, Hp, Hq, Gp, Gq, Sp, Sq]
    rw [show p * (1 - 2) + p % 2 * 1 + (1 - p % 2) * 1 + (q * (1 - 0) + q % 2 * 0 + (1 - q % 2) * 0)
      = 2 * (-p) by omega, ipow2, negpow]
  · unfold fontainePerrinRiouComplex
    rw [Finset.sum_pair hne]
    simp only [filtrationTerm, Hp, Hq, Gp, Gq]
    rw [show p * (1 - 2) + q * (1 - 0) = q - p by ring, hodd.neg_one_zpow]

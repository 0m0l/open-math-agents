import OMAStatements.S_mo_38422
import Mathlib

open MeasureTheory

open OMA.S_mo_38422 in
theorem OMA.solution : type_of% @OMA.S_mo_38422.main := by
  intro T _ a f g h x
  have hT : (T : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < T).ne'
  have key : ∀ (F : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) (n : ℤ),
      fourierCoeff F n = signal a F (((-n : ℤ) : ℝ) / T) := by
    intro F n
    rw [fourierCoeff_eq_intervalIntegral _ n a]
    unfold signal
    rw [Complex.real_smul, one_div]
    push_cast
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    simp only [fourier_coe_apply, smul_eq_mul]
    congr 2
    field_simp
    push_cast
    ring
  have hfg : f = g := by
    apply fourierBasis.repr.injective
    ext n
    rw [fourierBasis_repr, fourierBasis_repr, key, key]
    exact h (-n)
  rw [hfg]

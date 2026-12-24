import OMAStatements.S_mo_467791
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure

open OMA.S_mo_467791 ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_467791.main := by
  letI : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
  letI : Algebra ℚ (algebraicClosure ℚ ℂ) := (algebraicClosure ℚ ℂ).toSubalgebra.algebra
  let e : AlgebraicClosure ℚ ≃ₐ[ℚ] algebraicClosure ℚ ℂ :=
    IsAlgClosure.equiv ℚ (AlgebraicClosure ℚ) (algebraicClosure ℚ ℂ)
  let c := (Complex.conjAe.restrictScalars ℚ).algebraicClosure
  have hc (z : algebraicClosure ℚ ℂ) : (c z : ℂ) = conj (z : ℂ) := by
    rfl
  let σ := (e.trans c).trans e.symm
  have hσ (x : AlgebraicClosure ℚ) : e (σ x) = c (e x) := by
    change e (e.symm (c (e x))) = c (e x)
    exact e.apply_symm_apply _
  refine ⟨σ, ?_, ?_⟩
  · intro h
    let i : algebraicClosure ℚ ℂ := ⟨Complex.I, mem_algebraicClosure_iff'.2
      Complex.isIntegral_rat_I⟩
    have hi := hσ (e.symm i)
    rw [h] at hi
    change e (e.symm i) = c (e (e.symm i)) at hi
    rw [e.apply_symm_apply] at hi
    have hI : Complex.I = conj Complex.I :=
      (congrArg Subtype.val hi).trans (hc i)
    rw [Complex.conj_I, CharZero.eq_neg_self_iff] at hI
    exact Complex.I_ne_zero hI
  · apply AlgEquiv.ext
    intro x
    apply e.injective
    change e (σ (σ x)) = e x
    rw [hσ, hσ]
    apply Subtype.ext
    rw [hc, hc]
    exact Complex.conj_conj _

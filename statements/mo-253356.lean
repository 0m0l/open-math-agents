import Mathlib

/-!
# Simultaneous conjugation into SL(2, R) from traces

Source: https://mathoverflow.net/questions/253356
Credit: @anthoctz

Let R be a subring of ℂ and A, B ∈ SL(2, ℂ) with tr A, tr B, tr AB ∈ R. The question asks
for which R one can deduce that A and B are simultaneously conjugate (by one invertible
complex matrix) to a pair of matrices in SL(2, R), in particular for R = ℤ, ℚ or a number field.

Answer for every subring R contained in the reals (this includes ℤ, ℚ and every real
number field): the deduction fails. There are A, B ∈ SL(2, ℂ) with tr A, tr B, tr AB ∈ R
(all three are 0) such that no invertible P makes all entries of P A P⁻¹ and P B P⁻¹ lie in R.
-/

open Matrix

namespace OMA.S_mo_253356

theorem main : ∀ R : Subring ℂ, (∀ z ∈ R, z.im = 0) →
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 ∧ B.det = 1 ∧
      A.trace ∈ R ∧ B.trace ∈ R ∧ (A * B).trace ∈ R ∧
      ¬ ∃ P : GL (Fin 2) ℂ,
        (∀ i j, ((P : Matrix (Fin 2) (Fin 2) ℂ) * A * (P⁻¹ : GL (Fin 2) ℂ)) i j ∈ R) ∧
        (∀ i j, ((P : Matrix (Fin 2) (Fin 2) ℂ) * B * (P⁻¹ : GL (Fin 2) ℂ)) i j ∈ R) := by
  sorry

end OMA.S_mo_253356

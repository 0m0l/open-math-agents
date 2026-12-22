import OMAStatements.S_mo_144535
import Mathlib

-- Problem: SL_n(R,I)/SL_n(R,I^2) is abelian (MathOverflow 144535, Agol's comment)
-- Credit: @yhay81
-- With g = 1 + A, h = 1 + B: g h - h g = A B - B A has entries in I², and
-- g h g⁻¹ h⁻¹ - 1 = (g h - h g) g⁻¹ h⁻¹.

theorem OMA.solution : type_of% @OMA.S_mo_144535.main := by
  intro R _ I n g h hg hh
  set A : Matrix (Fin n) (Fin n) R := (g : Matrix (Fin n) (Fin n) R) - 1 with hA
  set B : Matrix (Fin n) (Fin n) R := (h : Matrix (Fin n) (Fin n) R) - 1 with hB
  have hprod : ∀ (P Q : Matrix (Fin n) (Fin n) R), (∀ i j, P i j ∈ I) → (∀ i j, Q i j ∈ I) →
      ∀ i j, (P * Q) i j ∈ I ^ 2 := by
    intro P Q hP hQ i j
    rw [Matrix.mul_apply, pow_two]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (hP i l) (hQ l j)
  set E : Matrix (Fin n) (Fin n) R :=
    (g : Matrix (Fin n) (Fin n) R) * h - (h : Matrix (Fin n) (Fin n) R) * g with hE
  have hE' : E = A * B - B * A := by
    simp only [hE, hA, hB]; noncomm_ring
  have hEI : ∀ i j, E i j ∈ I ^ 2 := by
    intro i j
    rw [hE', Matrix.sub_apply]
    exact Ideal.sub_mem _ (hprod A B hg hh i j) (hprod B A hh hg i j)
  have key : ((g * h * g⁻¹ * h⁻¹ : Matrix.SpecialLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) - 1 =
      E * (((g⁻¹ * h⁻¹ : Matrix.SpecialLinearGroup (Fin n) R)) : Matrix (Fin n) (Fin n) R) := by
    have e1 : ((h * g * g⁻¹ * h⁻¹ : Matrix.SpecialLinearGroup (Fin n) R) :
        Matrix (Fin n) (Fin n) R) = 1 := by simp
    simp only [Matrix.SpecialLinearGroup.coe_mul] at e1 ⊢
    rw [hE, ← e1]
    noncomm_ring
  intro i j
  rw [key, Matrix.mul_apply]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hEI i l)

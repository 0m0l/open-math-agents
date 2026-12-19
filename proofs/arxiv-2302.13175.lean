import OMAStatements.S_arxiv_2302_13175
import Mathlib

theorem OMA.intJac : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    apply le_antisymm _ bot_le
    intro x hx
    rw [Ideal.mem_jacobson_bot] at hx
    have := hx x
    rw [Int.isUnit_iff] at this
    rw [Ideal.mem_bot]
    rcases this with h1 | h1
    · nlinarith
    · nlinarith
  · have : P.IsMaximal := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal


theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13175.main := by
  intro k J _
  haveI := OMA.intJac
  let S := MvPolynomial (Fin k) ℤ ⧸ J
  letI : Field S := Ideal.Quotient.field J
  haveI : Algebra.FiniteType ℤ S := inferInstance
  haveI : Module.Finite ℤ S := finite_of_finite_type_of_isJacobsonRing ℤ S
  let I0 : Ideal ℤ := RingHom.ker (algebraMap ℤ S)
  have hI0 : I0 ≠ ⊥ := by
    intro h
    have hinj : Function.Injective (algebraMap ℤ S) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have : a ∈ I0 := ha
      rw [h] at this
      simpa using this
    have : IsField ℤ := (isField_of_isIntegral_of_isField hinj (Field.toIsField S))
    exact Int.not_isField this
  haveI : Finite (ℤ ⧸ I0) := Ring.HasFiniteQuotients.finiteQuotient hI0
  letI : Algebra (ℤ ⧸ I0) S := Ideal.Quotient.algebraQuotientOfLEComap (by
    intro x hx; rw [Ideal.mem_comap]; exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp hx)
  haveI : IsScalarTower ℤ (ℤ ⧸ I0) S := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  haveI : Module.Finite (ℤ ⧸ I0) S := Module.Finite.of_restrictScalars_finite ℤ _ _
  exact Module.finite_of_finite (ℤ ⧸ I0)

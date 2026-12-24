import Mathlib

namespace OMA.S_mo_40936

theorem main :
    let I3 : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}
    let I2 : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2}
    let hle : I3 ≤ I2 := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨Polynomial.X, by ring⟩
    let f : (Polynomial ℤ ⧸ I3) →+* (Polynomial ℤ ⧸ I2) := Ideal.Quotient.factor hle
    letI : Algebra (Polynomial ℤ ⧸ I3) (Polynomial ℤ ⧸ I2) := f.toAlgebra
    Function.Surjective f ∧
    Nonempty (TensorProduct (Polynomial ℤ ⧸ I3) (Polynomial ℤ ⧸ I2) (Polynomial ℤ ⧸ I2) ≃+*
      (Polynomial ℤ ⧸ I2)) ∧
    IsEmpty (TensorProduct (Polynomial ℤ ⧸ I3) (Polynomial ℤ ⧸ I2) (Polynomial ℤ ⧸ I2) ≃+* ℤ) := by
  sorry

end OMA.S_mo_40936

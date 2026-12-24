import Mathlib

/-!
# A commutative first-order deformation of the quadric cone

https://mathoverflow.net/questions/191647
The concrete construction requested in the question replaces the relation
c² = ab by c² = ab + ε over the complex dual numbers. The two quadratic
algebras encode the monic presentations over the polynomial ring in a and b.
The deformed algebra is flat, its special fiber is the original cone, and
its origin has no lift over the dual numbers, so the deformation is nontrivial.
-/

noncomputable section

namespace OMA.S_mo_191647

open MvPolynomial

abbrev D := DualNumber ℂ
abbrev P (K : Type) [CommSemiring K] := MvPolynomial (Fin 2) K
abbrev constant (K : Type) [CommSemiring K] : P K := X 0 * X 1
abbrev parameter : P D := constant D + C DualNumber.eps
abbrev A := QuadraticAlgebra (P ℂ) (constant ℂ) 0
abbrev B := QuadraticAlgebra (P D) parameter 0

noncomputable def reduceCoeffs : P D →+* P ℂ :=
  MvPolynomial.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom

noncomputable def specialize : B →+* A where
  toFun z := ⟨reduceCoeffs z.re, reduceCoeffs z.im⟩
  map_one' := by
    apply QuadraticAlgebra.ext
    · change reduceCoeffs 1 = 1
      exact map_one _
    · change reduceCoeffs 0 = 0
      exact map_zero _
  map_zero' := by
    apply QuadraticAlgebra.ext <;> exact map_zero _
  map_add' x y := by
    apply QuadraticAlgebra.ext <;> exact map_add _ _ _
  map_mul' x y := by
    have h : reduceCoeffs parameter = constant ℂ := by
      change (MvPolynomial.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
        (X 0 * X 1 + C DualNumber.eps) = _
      rw [map_add, map_mul, map_X, map_X, map_C]
      change X 0 * X 1 + C (0 : ℂ) = X 0 * X 1
      rw [map_zero, add_zero]
    apply QuadraticAlgebra.ext
    · change reduceCoeffs (x.re * y.re + parameter * x.im * y.im) =
        reduceCoeffs x.re * reduceCoeffs y.re + constant ℂ * reduceCoeffs x.im * reduceCoeffs y.im
      rw [map_add, map_mul, map_mul, map_mul, h]
    · change reduceCoeffs (x.re * y.im + x.im * y.re + 0 * x.im * y.im) =
        reduceCoeffs x.re * reduceCoeffs y.im + reduceCoeffs x.im * reduceCoeffs y.re +
          0 * reduceCoeffs x.im * reduceCoeffs y.im
      rw [zero_mul, zero_mul, add_zero, zero_mul, zero_mul, add_zero, map_add, map_mul, map_mul]

theorem main : Module.Flat D B ∧
    Function.Surjective specialize ∧
    RingHom.ker specialize = Ideal.span ({algebraMap D B DualNumber.eps} : Set B) ∧
    (QuadraticAlgebra.omega : B) ^ 2 = algebraMap (P D) B parameter ∧
    ¬ ∃ x y z : D, x.fst = 0 ∧ y.fst = 0 ∧ z.fst = 0 ∧
      z ^ 2 = x * y + DualNumber.eps := by
  sorry

end OMA.S_mo_191647

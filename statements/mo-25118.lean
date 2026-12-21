import Mathlib

/-!
# Decomposition of paraunitary matrices
Source: https://mathoverflow.net/questions/25118

The factorization question has a negative answer even for two channels. A matrix
over the complex Laurent polynomial ring in two variables is represented as a
finite Laurent sum of complex coefficient matrices. Its adjoint conjugate-transposes
coefficients and negates exponents. The allowed factors are diagonal paraunitary
matrices and constant complex unitary matrices. The statement gives a paraunitary
matrix that is no finite product of these factors.

This negative answer is known. Venkataraman and Levy (1994) gave a numerical
2x2 bivariate paraunitary matrix that does not factor into smaller paraunitary
matrices. Hyungju Park's thesis (UC Berkeley, ERL-95-39, 1995, section 7.7)
constructs a closed-form 2x2 paraunitary matrix that is not a product of
rotations (constant unitary matrices) and delays. The example here is built from
Park's explicit unit-norm column. The continuous-path statement that the post
gives as motivation is not addressed here.
-/

namespace OMA.S_mo_25118

abbrev Exp := ℤ × ℤ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev LaurentMatrix := AddMonoidAlgebra Mat Exp

noncomputable def adjoint (a : LaurentMatrix) : LaurentMatrix :=
  a.coeff.sum (fun e c => AddMonoidAlgebra.single (-e) c.conjTranspose)

def Paraunitary (a : LaurentMatrix) : Prop := adjoint a * a = 1

def Diagonal (a : LaurentMatrix) : Prop :=
  ∀ e i j, i ≠ j → a.coeff e i j = 0

def Factor (a : LaurentMatrix) : Prop :=
  (Diagonal a ∧ Paraunitary a) ∨
    ∃ c : Mat, c.conjTranspose * c = 1 ∧ a = AddMonoidAlgebra.single 0 c

theorem main :
    ∃ a : LaurentMatrix,
      Paraunitary a ∧ ¬ ∃ l : List LaurentMatrix, (∀ b ∈ l, Factor b) ∧ l.prod = a := by
  sorry

end OMA.S_mo_25118

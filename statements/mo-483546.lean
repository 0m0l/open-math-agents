import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial paraunitary matrices

Source: https://mathoverflow.net/questions/483546/rational-maps-from-the-circle-to-the-unitary-group-energy-preserving-convolutiv

A complex polynomial matrix unitary on the circle factors as its value at
one times one primitive rank-one delay per degree of its determinant.
The determinant is a monomial with unit-modulus coefficient, and each
entry has degree at most this determinant degree. This is the polynomial
case of the Blaschke–Potapov factorization.

An immediate coefficient-space consequence is compactness at fixed
determinant degree and existence of a nearest paraunitary polynomial to any
given polynomial target. The formal theorem checks the factorization and
degree bounds.
-/

open Matrix Polynomial
open scoped BigOperators

namespace Paraunitary

noncomputable section

def unitCircle : Set ℂ := {z | star z * z = 1}

def evalMatrix {m n : Type*} (z : ℂ) (A : Matrix m n ℂ[X]) : Matrix m n ℂ :=
  A.map (eval z)

def constMatrix {m n : Type*} (A : Matrix m n ℂ) : Matrix m n ℂ[X] :=
  A.map C

def unitaryOnCircle {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ[X]) : Prop :=
  ∀ z ∈ unitCircle, evalMatrix z A * (evalMatrix z A)ᴴ = 1 ∧
    (evalMatrix z A)ᴴ * evalMatrix z A = 1

structure RankOne (n : Type*) [Fintype n] where
  column : n → ℂ
  row : n → ℂ
  normalized : row ⬝ᵥ column = 1
  hermitian : (vecMulVec column row)ᴴ = vecMulVec column row

def RankOne.proj {n : Type*} [Fintype n] (P : RankOne n) : Matrix n n ℂ :=
  vecMulVec P.column P.row

def delay {n : Type*} [Fintype n] [DecidableEq n] (P : RankOne n) : Matrix n n ℂ[X] :=
  constMatrix (1 - P.proj) + (Polynomial.X : ℂ[X]) • constMatrix P.proj

end

end Paraunitary

namespace OMA.S_mo_483546

open Paraunitary

theorem main : ∀ (n : Type*) [Fintype n] [DecidableEq n] (A : Matrix n n ℂ[X]),
    unitaryOnCircle A →
    (∃ factors : List (RankOne n), factors.length = A.det.natDegree ∧
      A = constMatrix (evalMatrix 1 A) * (factors.map delay).prod) ∧
    A.det = Polynomial.C ((evalMatrix 1 A).det) * (Polynomial.X : ℂ[X])^A.det.natDegree ∧
    ∀ i j, (A i j).natDegree ≤ A.det.natDegree := by
  sorry

end OMA.S_mo_483546

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Explicit elimination of the auxiliary variable in a two-equation family

Source: https://mathoverflow.net/questions/270221

We use the two rational equations displayed first, with genuine integer powers.
A zero base is allowed exactly when an exponent is nonnegative, and both ordinary
denominators must be nonzero. We clear the Laurent powers individually rather
than using the second displayed system, whose last exponent does not in general
agree with a clearing of the first system.

After specializing x and y, the eliminated condition is a polynomial divisibility
test in the coefficient field: form a gcd by the Euclidean algorithm and remove
all roots forbidden by the original denominators. This gives an exact test even
at exceptional specializations. The final conjunct records that an exact projection
need not be the zero set of a single polynomial in x and y.
-/

open Polynomial
open scoped Classical

namespace OMA.S_mo_270221

def exponentP (a b : ℕ) : ℤ := 1 - (a : ℤ) + b
def exponentQ (a b c : ℕ) : ℤ := (a : ℤ) - 1 - 2 * b + c

def DefinedAt (a b c : ℕ) (x z : ℂ) : Prop :=
  (a ≤ b ∨ x ≠ 0) ∧
    ((0 ≤ exponentP a b ∧ 0 ≤ exponentQ a b c) ∨ z ≠ 0) ∧ z ≠ x ∧ z ≠ 1

def Solution (a b c : ℕ) (x y : ℂ) : Prop :=
  ∃ z : ℂ, DefinedAt a b c x z ∧
    y = (-1 : ℂ)^a * x^a * z ^ exponentP a b / (z-x) ∧
    1 = (-1 : ℂ)^( (c : ℤ) - a) * x ^ ((b : ℤ) - a) *
      (x-z) * z ^ exponentQ a b c / (z-1)

noncomputable def firstPoly (a b : ℕ) (x y : ℂ) : ℂ[X] :=
  C ((-1 : ℂ)^a * x^a) * X ^ (exponentP a b).toNat -
    C y * (X - C x) * X ^ (-exponentP a b).toNat

noncomputable def secondPoly (a b c : ℕ) (x : ℂ) : ℂ[X] :=
  C ((-1 : ℂ)^((c : ℤ) - a) * x ^ ((b : ℤ) - a)) *
    (C x - X) * X ^ (exponentQ a b c).toNat -
    (X - 1) * X ^ (-exponentQ a b c).toNat

noncomputable def forbidden (a b c : ℕ) (x : ℂ) : ℂ[X] :=
  (X - C x) * (X - 1) *
    (if 0 ≤ exponentP a b ∧ 0 ≤ exponentQ a b c then 1 else X)

noncomputable def commonPoly (a b c : ℕ) (x y : ℂ) : ℂ[X] :=
  EuclideanDomain.gcd (firstPoly a b x y) (secondPoly a b c x)

def Claim : Prop :=
  (∀ a b c : ℕ, ∀ x y : ℂ,
    Solution a b c x y ↔
      (a ≤ b ∨ x ≠ 0) ∧
      ¬commonPoly a b c x y ∣ (forbidden a b c x) ^ (commonPoly a b c x y).natDegree) ∧
  ¬∃ F : MvPolynomial (Fin 2) ℂ, ∀ x y : ℂ,
    Solution 0 0 0 x y ↔ MvPolynomial.eval ![x,y] F = 0

theorem main : Claim := by
  sorry

end OMA.S_mo_270221

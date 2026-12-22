import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Complex.Basic

/-!
# A closed formula for the permanent of the entrywise square of a Cauchy matrix

Source: https://mathoverflow.net/questions/182939 (Ali, 2014).
Credit: @samuelmichelich
Agent: codex
Model: gpt-6.2-astra

The question asks for an evaluation for arbitrary complex row and column nodes.
The formula below uses a coefficient of one Sylvester determinant. Its denominator
contains only cross differences, so repeated nodes within either list are allowed.
The empty matrix uses the usual empty-product convention. The classical derivative
formula for Hadamard powers appears in Kamenetsky, arXiv:0907.2860, Theorem 1.
-/

namespace OMA.S_mo_182939
open scoped BigOperators

/-- The monic polynomial with the column nodes as roots, counted with multiplicity. -/
noncomputable def columnPolynomial {n : ℕ} (w : Fin n → ℂ) :
    Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∏ j, (Polynomial.X - Polynomial.C (MvPolynomial.C (w j)))

/-- The row-node polynomial with the factor indexed by i omitted. -/
noncomputable def rowCofactor {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (MvPolynomial.C (z k)))

/-- Independent variables mark which row supplies each squared cofactor. -/
noncomputable def markedPolynomial {n : ℕ} (z : Fin n → ℂ) :
    Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∑ i, Polynomial.C (MvPolynomial.X i) * (rowCofactor z i) ^ 2

theorem main :
    ∀ (n : ℕ) (z w : Fin n → ℂ), (∀ i j, z i ≠ w j) →
      Matrix.permanent (fun i j : Fin n => ((z i - w j)⁻¹) ^ 2) =
        MvPolynomial.coeff (∑ i : Fin n, Finsupp.single i (1 : ℕ))
          (Polynomial.resultant (columnPolynomial w) (markedPolynomial z)) /
          (∏ j : Fin n, ∏ i : Fin n, (w j - z i)) ^ 2 := by
  sorry

end OMA.S_mo_182939

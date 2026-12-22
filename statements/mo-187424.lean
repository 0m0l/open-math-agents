import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic

open scoped BigOperators Matrix
open Matrix

namespace OMA.S_mo_187424

/-!
# An obstruction to the proposed loop-group Iwasawa estimate

Source: https://mathoverflow.net/questions/187424/

This refutes the proposed bound by a constant times the Sobolev norm of the
input times a determinant inverse bound. The norm on Laurent polynomial
matrix loops is the usual Fourier (H^s\) norm, with the Frobenius norm on
matrix coefficients. The determinant has pointwise modulus one in the
counterexamples, so its inverse has modulus one as well. The positive factor
and its inverse both have no negative Fourier modes and the unitary factor
is pointwise unitary, as in the original factorization problem. Multiplication
on the right by a constant unitary matrix preserves this Sobolev norm, so
the usual normalization ambiguity does not affect the bound.
-/

abbrev Loop := Matrix (Fin 2) (Fin 2) (ℤ →₀ ℂ)

noncomputable def value (A : Loop) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A.map fun c => c.sum fun j a => a * z ^ j

noncomputable def hnorm (s : ℝ) (A : Loop) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j).sum fun k a => (1 + (k : ℝ)^2) ^ s * ‖a‖^2)

def PositiveLoop (b : Loop) : Prop :=
  ∀ (i j : Fin 2) (m : ℤ), m < 0 → b i j m = 0

def Factorization (g k b : Loop) : Prop :=
  ∃ bi : Loop, PositiveLoop b ∧ PositiveLoop bi ∧
  ∀ z : ℂ, ‖z‖ = 1 →
    value g z = value k z * value b z ∧
    (value k z)ᴴ * value k z = 1 ∧
    value b z * value bi z = 1 ∧ value bi z * value b z = 1

theorem main : ∀ s : ℝ, 1/2 < s → ∀ C : ℝ, 0 < C →
    ∃ g k b : Loop, Factorization g k b ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖(value g z).det‖ = 1) ∧
      C * hnorm s g < hnorm s k := by
  sorry

end OMA.S_mo_187424

import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.FieldTheory.Separable

/-!
# Are the eigenvalues of a Hecke operator distinct?

Source: https://mathoverflow.net/questions/105713 (Flip)
Credit: @samuelkahessay

For a fixed weight k on the full modular group, distinct eigenvalues
mean that the characteristic polynomial has no repeated roots.
We use the classical level-one operators T_n for positive integers n,
including T_1, as the question places no restriction on the index.
The coefficient formula includes the constant term (m = 0).
See https://openmaths.org/courses/LG-MF/LG-MF-08.html, formula (1.6).
-/

namespace OMA.S_mo_105713

open UpperHalfPlane MatrixGroups

def IsHecke (k : ℤ) (n : ℕ) (T : Module.End ℂ (ModularForm 𝒮ℒ k)) : Prop :=
  ∀ (f : ModularForm 𝒮ℒ k) (m : ℕ),
    (qExpansion 1 (T f)).coeff m =
      ∑ d ∈ (Nat.gcd n m).divisors,
        (d : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (n * m / d ^ 2)

theorem main :
    ∀ (k : ℤ) (n : ℕ), 0 < n → ∀ T : Module.End ℂ (ModularForm 𝒮ℒ k),
      IsHecke k n T → T.charpoly.Separable := by
  sorry

end OMA.S_mo_105713

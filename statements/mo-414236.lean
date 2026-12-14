import Mathlib

/-!
# Continuous (even holomorphic) extendability does not give algebraic extendability
Source: https://mathoverflow.net/questions/414236

The asker has complex varieties X, Y, a subvariety Z of X and an algebraic morphism f : Z → Y
which admits a continuous extension F : X → Y, and asks when f then admits an algebraic extension.

We show that a continuous (even holomorphic) extension is far from sufficient, in every dimension:
take X = affine n-space ℂ^n (any n) and Y = the multiplicative group ℂ^* = ℂ minus 0. A regular map
from ℂ^n to ℂ^* is a regular function on ℂ^n, i.e. a polynomial, that never vanishes. We prove:
* for every subset Z of ℂ^n (in particular every subvariety) and every map f : Z → ℂ^*, f extends
  to an algebraic morphism ℂ^n → ℂ^* if and only if f is constant on Z (a polynomial in n
  variables without zeros is constant, by the fundamental theorem of algebra on every coordinate
  line);
* if Z is finite (a zero-dimensional subvariety, on which every map is algebraic), every
  f : Z → ℂ^* extends to a nowhere-vanishing continuous, indeed entire holomorphic, map
  F : ℂ^n → ℂ^* (F = exp of an interpolation of a logarithm of f).
For instance Z = two points of ℂ^n with values 1 and 2: a holomorphic extension exists, an algebraic
one does not. So the obstruction to algebraic extension is algebraic rigidity, not topology.
-/

namespace OMA.S_mo_414236

theorem main : ∀ (n : ℕ) (S : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ), (∀ z ∈ S, f z ≠ 0) →
    ((∃ p : MvPolynomial (Fin n) ℂ, (∀ z, MvPolynomial.eval z p ≠ 0) ∧
        ∀ z ∈ S, MvPolynomial.eval z p = f z) ↔ ∃ c : ℂ, ∀ z ∈ S, f z = c) ∧
    (S.Finite → ∃ F : (Fin n → ℂ) → ℂ, Continuous F ∧ Differentiable ℂ F ∧ (∀ z, F z ≠ 0) ∧
        ∀ z ∈ S, F z = f z) := by
  sorry

end OMA.S_mo_414236

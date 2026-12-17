import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nondifferentiability for a circle spectral sum without multiplicity

Source: https://mathoverflow.net/questions/365502

The question explicitly indexes the eigenvalues without multiplicity and asks,
in particular, about differentiability for (s>n/2). For the standard circle
(mathbb R/mathbb Z) with length one, choose the normalized cosine from each
positive eigenspace. The positive eigenvalues are ((2pi k)^2) for
(kgeq 1), and we verify that every positive eigenvalue of the periodic Laplacian occurs. In the lifted coordinate, the
positive Laplacian is (-d^2/dx^2), and integration over one period uses (dx).
For (s=1>1/2) the resulting sum is continuous but has a corner at the
origin. Thus the literal convention in the question does not imply
differentiability throughout the proposed range. This is a counterexample to
the differentiability part, without a claim about the optimal regularity of
general manifolds. The sum over a full orthonormal basis is a different
spectral quantity.
-/

open Real Set
open scoped BigOperators Interval

namespace OMA.S_mo_365502

noncomputable def frequency (k : ℕ) : ℝ := 2 * π * (↑(k + 1) : ℝ)

noncomputable def mode (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.cos (frequency k * x)

noncomputable def eigenvalue (k : ℕ) : ℝ := frequency k ^ 2

noncomputable def localZeta (x : ℝ) : ℝ := ∑' k : ℕ, mode k x ^ 2 / eigenvalue k

theorem main :
    (∀ k : ℕ, 0 < eigenvalue k ∧
      Function.Periodic (mode k) 1 ∧
      (∀ x : ℝ, -deriv (deriv (mode k)) x = eigenvalue k * mode k x) ∧
      (∫ x in (0 : ℝ)..1, mode k x ^ 2) = 1) ∧
    StrictMono eigenvalue ∧
    (∀ (l : ℝ), 0 < l → ∀ (f : ℝ → ℝ), Differentiable ℝ f →
      Differentiable ℝ (deriv f) → Function.Periodic f 1 → f ≠ 0 →
      (∀ x, -deriv (deriv f) x = l * f x) → ∃ k, l = eigenvalue k) ∧
    Continuous localZeta ∧ ¬ DifferentiableAt ℝ localZeta 0 := by sorry

end OMA.S_mo_365502

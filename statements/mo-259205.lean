import Mathlib

/-!
# Euler product identity for a normed unique-factorization monoid (MathOverflow 259205, first bullet)

Source: https://mathoverflow.net/questions/259205 (question body, first bullet:
"Say we have a set $X$: with a norm (possibly twisted by a character) and an unique factorization
$\zeta_X(s) = \sum_{x \in X} |x|^{-s} = \prod_{P \in X} \frac{1}{1-|P|^{-s}}$").

Conventions mapped to Mathlib:
- The set of irreducible/prime elements is an arbitrary type `P : Type`.
- By unique factorization, `X` is modeled as the free commutative monoid `P →₀ ℕ` of finite
  multisets of primes (each `f : P →₀ ℕ` represents `∏ p, p ^ f p`).
- Each prime `p : P` has norm `N p : ℝ` with `1 < N p`, so the multiplicative norm of `f` is
  `f.prod (fun p e ↦ N p ^ e)`.
- The optional character twist is given by `χ : P → ℂ` with `‖χ p‖ ≤ 1`, extending multiplicatively
  as `f.prod (fun p e ↦ χ p ^ e)`. (Taking `χ = 1` gives the untwisted zeta function.)
- For `s : ℂ` with `0 < s.re` and `Summable (fun p : P ↦ (N p) ^ (-s.re))`, we assert:
  1. The Dirichlet/zeta series over `P →₀ ℕ` is absolutely summable.
  2. The Euler product `∏' p : P, (1 - χ p * (N p : ℂ) ^ (-s))⁻¹` converges (`Multipliable`).
  3. The series equals the Euler product.

What is not formalized: the functional equation `ζ_X(s) = χ(s) ζ_X(n - s)` (second bullet),
specific instantiations (number fields, function fields, automorphic forms), and the conceptual
question about adelic Poisson summation / motives.

Credit: @yhay81
-/

namespace OMA.S_mo_259205

theorem main :
    ∀ (P : Type) (N : P → ℝ), (∀ p : P, 1 < N p) →
    ∀ (χ : P → ℂ), (∀ p : P, ‖χ p‖ ≤ 1) →
    ∀ (s : ℂ), 0 < s.re → Summable (fun p : P ↦ (N p) ^ (-s.re)) →
      Summable (fun f : P →₀ ℕ ↦
        ‖(f.prod (fun p e ↦ χ p ^ e)) * ((f.prod (fun p e ↦ N p ^ e) : ℝ) : ℂ) ^ (-s)‖) ∧
      Multipliable (fun p : P ↦ (1 - χ p * ((N p : ℝ) : ℂ) ^ (-s))⁻¹) ∧
      (∑' f : P →₀ ℕ,
        (f.prod (fun p e ↦ χ p ^ e)) * ((f.prod (fun p e ↦ N p ^ e) : ℝ) : ℂ) ^ (-s)) =
      ∏' p : P, (1 - χ p * ((N p : ℝ) : ℂ) ^ (-s))⁻¹ := by
  sorry

end OMA.S_mo_259205

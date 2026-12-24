import Mathlib

/-!
# Logarithmic Derivatives `df / f`, Simple Poles Along a Divisor, and `d(log f)`

Source: https://mathoverflow.net/questions/419830 (question body asking what
logarithmic pairs `(X, B)` have to do with logarithms; comment `[5]` explaining
that logarithmic differential forms are modeled on `df / f`, which behaves like
`d(log f)` without needing `log f` itself as an algebraic function).

This statement formalizes four exact algebraic/analytic pillars directly from
the question and comment `[5]`:

1. **Formal logarithmic-derivative homomorphism for any derivation `d`:**
   for any field `K` and map `d : K → K` satisfying the Leibniz rule
   `d (a * b) = a * d b + d a * b`, we have `d 1 = 0`, and for all nonzero
   `a, b : K` and `n : ℕ`:
   - `d (a * b) / (a * b) = d a / a + d b / b`,
   - `d (a ^ n) / a ^ n = (n : K) * (d a / a)`,
   - `d (a / b) / (a / b) = d a / a - d b / b`!
2. **Analytic identification `d(log f) = df / f` on `ℝ`:**
   for any function `f : ℝ → ℝ` differentiable at `x` with `f x ≠ 0`,
   `deriv (fun t ↦ Real.log (f t)) x = deriv f x / f x`!
3. **Simple poles of residue `1` along a reduced divisor `P(x) = ∏ (x - r_i)`:**
   for any field `K`, tuple `r : Fin m → K`, and `x : K` with `∀ i, x ≠ r i`,
   letting `P := ∏ i : Fin m, (Polynomial.X - Polynomial.C (r i))`, we have
   `P.eval x ≠ 0` and
   `P.derivative.eval x / P.eval x = ∑ i : Fin m, (x - r i)⁻¹`!
4. **Invariance under nonzero constant rescaling (`d c = 0`):**
   for `c ≠ 0` and `a ≠ 0` with `d c = 0`, `d (c * a) / (c * a) = d a / a`
   (the local pole structure depends only on the zero divisor, not the scalar
   normalization of its defining equation!).

What is not formalized: Deligne's logarithmic de Rham complex on normal
crossings divisors, mixed Hodge structures, or MMP log canonical singularities.

Credit: @yhay81
-/

namespace OMA.S_mo_419830

theorem main :
    (∀ (K : Type) [Field K] (d : K → K),
      (∀ a b : K, d (a * b) = a * d b + d a * b) →
      d 1 = 0 ∧
      (∀ a b : K, a ≠ 0 → b ≠ 0 → d (a * b) / (a * b) = d a / a + d b / b) ∧
      (∀ a : K, a ≠ 0 → ∀ n : ℕ, d (a ^ n) / a ^ n = (n : K) * (d a / a)) ∧
      (∀ a b : K, a ≠ 0 → b ≠ 0 → d (a / b) / (a / b) = d a / a - d b / b)) ∧
    (∀ (f : ℝ → ℝ) (x : ℝ), DifferentiableAt ℝ f x → f x ≠ 0 →
      deriv (fun t ↦ Real.log (f t)) x = deriv f x / f x) ∧
    (∀ (K : Type) [Field K] (m : ℕ) (r : Fin m → K) (x : K),
      (∀ i : Fin m, x ≠ r i) →
      let P : Polynomial K := ∏ i : Fin m, (Polynomial.X - Polynomial.C (r i))
      P.eval x ≠ 0 ∧ P.derivative.eval x / P.eval x = ∑ i : Fin m, (x - r i)⁻¹) ∧
    (∀ (K : Type) [Field K] (d : K → K),
      (∀ a b : K, d (a * b) = a * d b + d a * b) →
      ∀ c a : K, c ≠ 0 → a ≠ 0 → d c = 0 → d (c * a) / (c * a) = d a / a) := by
  sorry

end OMA.S_mo_419830

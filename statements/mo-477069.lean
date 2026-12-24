import Mathlib

/-!
# Factorization, coefficients, and discriminant criteria for quadratic Dedekind zeta functions

Source: https://mathoverflow.net/questions/477069
("Genus theory" for elliptic curve L-functions, question body and comment [2])

## Mathematical statement formalized
For a quadratic field `K = ℚ(√(-d))` with negative fundamental discriminant
`-d`, the question recalls:
- the characterization of negative fundamental discriminants (noting comment [2]
  points out the post's original second sentence was imprecise),
- the factorization `ζ_K(s) = ζ(s) L(s, χ_{-d}) = ∑_{n ≥ 1} v_n n^{-s}`, where
  `v_n = (1 * χ_{-d})(n)` counts integral ideals of norm `n` in `𝒪_K`, and
- the nonvanishing of `L(1, χ)` (appearing in Dirichlet's class number formula
  `π h(-d) / √d = L(1, χ_{-d})`).

Here we prove:
1. Comparing the true characterization of negative fundamental discriminants
   `isNegFundDisc d` with the question's original condition `opCondition d`:
   `d = 24` satisfies `isNegFundDisc` (`-24` is fundamental) yet fails
   `opCondition` (`-24/8 = -3 ≢ -1 mod 4`), while `d = 5` satisfies
   `opCondition` yet fails `isNegFundDisc` (`-5 ≡ 3 mod 4`).
2. For every modulus `N ≥ 1` (`[NeZero N]`) and Dirichlet character
   `χ : DirichletCharacter ℂ N`, letting `v = χ.zetaMul = ζ * χ`:
   - `v` is multiplicative,
   - for all `s : ℂ` with `1 < s.re`, `LSeries v s` converges and equals
     `riemannZeta s * DirichletCharacter.LFunction χ s`.
3. For every quadratic Dirichlet character `χ` (`χ ^ 2 = 1`):
   - exact prime-power values `v(p^r)` equal `r + 1` if `χ(p) = 1` (split),
     `1` if `Even r` and `0` if `Odd r` when `χ(p) = -1` (inert), and `1` if
     `χ(p) = 0` (ramified);
   - every `v(n)` is a nonnegative integer, and for every `m ≥ 1`, `v(m²) ≥ 1`;
   - for every real `σ > 1`, `(riemannZeta σ * LFunction χ σ).re ≥ (riemannZeta (2 * σ)).re`;
   - if `χ ≠ 1`, then `LFunction χ 1 ≠ 0`.

## Conventions
- `DirichletCharacter.zetaMul χ = ArithmeticFunction.zeta * toArithmeticFunction (χ ·)`.
- `DirichletCharacter.LFunction χ` is Mathlib's analytic continuation of `L(s, χ)`.
- `Squarefree`, `padicValNat`, and `riemannZeta` are Mathlib's standard definitions.

## What is not formalized
We do not formalize ideal class groups, Gauss genus theory, elliptic curve
L-functions, or Dirichlet's class number formula `π h(-d) / √d = L(1, χ_{-d})`
itself.

Credit: @yhay81
-/

namespace OMA.S_mo_477069

open Complex DirichletCharacter

def isNegFundDisc (d : ℕ) : Prop :=
  (Squarefree d ∧ d % 4 = 3) ∨
    (4 ∣ d ∧ Squarefree (d / 4) ∧ ((d / 4) % 4 = 1 ∨ (d / 4) % 4 = 2))

def opCondition (d : ℕ) : Prop :=
  0 < d ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ^ 2 ∣ d)) ∧
    (padicValNat 2 d = 0 ∨ padicValNat 2 d = 2 ∨ padicValNat 2 d = 3) ∧
    (0 < padicValNat 2 d → (-(d / 2 ^ padicValNat 2 d : ℤ)) % 4 = 3)

theorem main :
    (isNegFundDisc 24 ∧ ¬ opCondition 24 ∧ opCondition 5 ∧ ¬ isNegFundDisc 5) ∧
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.zetaMul.IsMultiplicative ∧
      (∀ s : ℂ, 1 < s.re →
        LSeriesSummable χ.zetaMul s ∧
        LSeries χ.zetaMul s = riemannZeta s * LFunction χ s) ∧
      (χ ^ 2 = 1 →
        (∀ (p r : ℕ), p.Prime →
          (χ p = 1 → χ.zetaMul (p ^ r) = ((r + 1 : ℕ) : ℂ)) ∧
          (χ p = -1 → χ.zetaMul (p ^ r) = if Even r then (1 : ℂ) else 0) ∧
          (χ p = 0 → χ.zetaMul (p ^ r) = (1 : ℂ))) ∧
        (∀ n : ℕ, ∃ m : ℕ, χ.zetaMul n = (m : ℂ)) ∧
        (∀ m : ℕ, 1 ≤ m → ∃ c : ℕ, 1 ≤ c ∧ χ.zetaMul (m ^ 2) = (c : ℂ)) ∧
        (∀ σ : ℝ, 1 < σ →
          (riemannZeta ((2 * σ : ℝ) : ℂ)).re ≤
            (riemannZeta (σ : ℂ) * LFunction χ (σ : ℂ)).re)) ∧
      (χ ≠ 1 → LFunction χ 1 ≠ 0)) := by sorry

end OMA.S_mo_477069

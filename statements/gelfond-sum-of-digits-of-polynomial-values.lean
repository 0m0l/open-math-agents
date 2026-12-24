import Mathlib

/-!
# Gelfond's problem: sum of digits of polynomial values in residue classes, in every base

Source: https://lefttosolve.com/p/gelfond-sum-of-digits-of-polynomial-values (the Problem of the
community proposal; posed by A. O. Gelfond, Acta Arith. 13 (1968),
https://doi.org/10.4064/aa-13-3-259-265)

For an integer `q ≥ 2` let `s_q(N)` denote the sum of the digits of the nonnegative integer `N`
written in base `q`.

Problem (Gelfond's third problem, for every base). Let `q ≥ 2`, let `P ∈ ℤ[X]` have degree
`d ≥ 1` with `P(n) ≥ 0` for all `n ∈ ℕ`, and let `m ≥ 1` and `a` be integers with
`gcd(m, q - 1) = 1`. Prove that the number of integers `n` with `0 ≤ n < x` and
`s_q(P(n)) ≡ a (mod m)` is asymptotic to `x / m` as `x → ∞`.

The condition `gcd(m, q - 1) = 1` removes the trivial obstruction `s_q(N) ≡ N (mod q - 1)`.
The source asks for a proof of this claim, so `main` states it as given (no negation).

Conventions:
- `q : ℕ` with `2 ≤ q`; `s_q(N)` is `digitSum q N = (Nat.digits q N).sum`, the sum of the
  base-`q` digits of `N` (`Nat.digits q 0 = []`, so `s_q(0) = 0`).
- `P : Polynomial ℤ`; degree `d ≥ 1` is `1 ≤ P.natDegree`; `P(n)` is `P.eval (n : ℤ)`.
- `ℕ` contains `0`: the hypothesis is `0 ≤ P(n)` for `n = 0, 1, 2, …`, as the count includes
  `n = 0` and so needs `P(0) ≥ 0` for `s_q(P(0))` to be defined. Reading `ℕ` from `1` gives
  an equivalent claim (replace `P(X)` by `P(X + 1)`, which moves the count by at most one).
- `s_q` is applied to the nonnegative integer `P(n)` through `Int.toNat`, which is the identity
  on nonnegative integers.
- The integer `m ≥ 1` is taken in `ℕ` with `1 ≤ m`; `gcd(m, q - 1) = 1` is
  `Nat.gcd m (q - 1) = 1`, where `q - 1` is the true difference since `q ≥ 2`. The integer `a`
  is arbitrary in `ℤ`, and the congruence is `Int.ModEq` modulo `m`.
- `x` is real. For `n : ℕ`, `(n : ℝ) < x` holds exactly when `n < ⌈x⌉₊` (`Nat.lt_ceil`),
  so the integers `n` with `0 ≤ n < x` are the elements of `Finset.range ⌈x⌉₊`.
- `f(x) ~ g(x)` as `x → ∞` is `Asymptotics.IsEquivalent Filter.atTop f g`, i.e.
  `f - g = o(g)` along `atTop`; since `x / m ≠ 0` for `x > 0`, this is the same as
  `f(x) / (x / m) → 1`.

Not stated here: the quantitative form `x / m + O(x^(1 - σ))` for some `σ = σ(q, P, m) > 0`
(Drmota, Mauduit and Rivat 2011, Problem 1) and their local limit question (Problem 2), which
the source mentions as related questions. Integer-valued polynomials whose coefficients are not
all integers (such as `n (n + 1) / 2`) lie outside the source's `P ∈ ℤ[X]` and are not covered.

Credit: @cenyejinxi
-/

namespace OMA.S_gelfond_sum_of_digits_of_polynomial_values

/-- `s_q(N)`: the sum of the digits of the natural number `N` written in base `q`. -/
def digitSum (q N : ℕ) : ℕ :=
  (Nat.digits q N).sum

/-- The number of integers `n` with `0 ≤ n < x` and `s_q(P(n)) ≡ a (mod m)`. -/
noncomputable def gelfondCount (q : ℕ) (P : Polynomial ℤ) (m : ℕ) (a : ℤ) (x : ℝ) : ℕ :=
  ((Finset.range ⌈x⌉₊).filter
    (fun n : ℕ => ((digitSum q (P.eval (n : ℤ)).toNat : ℕ) : ℤ) ≡ a [ZMOD (m : ℤ)])).card

theorem main :
    ∀ (q : ℕ) (P : Polynomial ℤ) (m : ℕ) (a : ℤ),
      2 ≤ q → 1 ≤ P.natDegree → (∀ n : ℕ, 0 ≤ P.eval (n : ℤ)) →
      1 ≤ m → Nat.gcd m (q - 1) = 1 →
      Asymptotics.IsEquivalent Filter.atTop
        (fun x : ℝ => (gelfondCount q P m a x : ℝ)) (fun x : ℝ => x / (m : ℝ)) := by
  sorry

end OMA.S_gelfond_sum_of_digits_of_polynomial_values

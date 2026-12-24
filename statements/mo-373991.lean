import Mathlib

/-!
# Regular vs Irregular Singular Points of Formal Linear ODEs

Source: https://mathoverflow.net/questions/373991 (question body quoting
Langlands on ODEs with irregular singular points and asymptotic series;
comment `[6]` interpreting irregular singular points as `𝒟`-modules on the
formal disk).

This statement formalizes four exact algebraic/analytic pillars distinguishing
regular (Fuchsian, `r = 1`) from irregular (`r ≥ 2`) singular points of the
formal differential equation `z^r y'(z) + a_0 y(z) = 0`:

1. **No nonzero formal power series solution at an irregular singular point (`r ≥ 2`):**
   for any field `K`, `a₀ ≠ 0`, `r ≥ 2`, and formal power series coefficients
   `c : ℕ → K` satisfying the coefficient recurrence of `z^r y' + a₀ y = 0`
   (`a₀ * c n = 0` for `n < r - 1`, and `(n + 1 - r : K) * c (n + 1 - r) + a₀ * c n = 0`
   for `n ≥ r - 1`), **`∀ n : ℕ, c n = 0`**!
2. **Euler divergent formal series for `z^2 y' + y = z`:**
   the exact solution coefficients `c n = (-1)^n * n!` satisfy `c 0 = 1` and
   `c (n + 1) = -(n + 1) * c n` — and diverge faster than every geometric
   series: for every `R > 0`, there exists `n : ℕ` such that `R ^ n < |c n|`
   (radius of convergence **`0`**, illustrating the asymptotic-series phenomenon
   in the question!).
3. **Regular singular point (`r = 1`) Euler operator preserves monomials:**
   for any field `K` and `k : ℕ`, `X * (X ^ k).derivative = (k : K) • X ^ k`
   (in `Polynomial K`, so the indicial operator acts diagonally on degree!).
4. **Irregular singular point shifts degree strictly upward:**
   for any field `K`, `r ≥ 2`, and `k ≥ 1`, `(X ^ r * (X ^ k).derivative).natDegree = k + r - 1 > k`
   (whenever `(k : K) ≠ 0`, in contrast to `r = 1` where degree is preserved!).

What is not formalized: geometric Langlands, `𝒟`-modules on the formal disk,
or Stokes phenomena / Borel resummation.

Credit: @yhay81
-/

namespace OMA.S_mo_373991

theorem main :
    (∀ (K : Type) [Field K] (a₀ : K) (r : ℕ) (c : ℕ → K),
      a₀ ≠ 0 → 2 ≤ r →
      (∀ n : ℕ, n < r - 1 → a₀ * c n = 0) →
      (∀ n : ℕ, r - 1 ≤ n → ((n + 1 - r : ℕ) : K) * c (n + 1 - r) + a₀ * c n = 0) →
      ∀ n : ℕ, c n = 0) ∧
    (let c : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (Nat.factorial n : ℝ)
     c 0 = 1 ∧
     (∀ n : ℕ, c (n + 1) = -((n + 1 : ℕ) : ℝ) * c n) ∧
     (∀ R : ℝ, 0 < R → ∃ n : ℕ, R ^ n < |c n|)) ∧
    (∀ (K : Type) [Field K] (k : ℕ),
      (Polynomial.X : Polynomial K) * (Polynomial.X ^ k).derivative =
        Polynomial.C (k : K) * Polynomial.X ^ k) ∧
    (∀ (K : Type) [Field K] (r k : ℕ),
      2 ≤ r → (k : K) ≠ 0 →
      ((Polynomial.X ^ r : Polynomial K) * (Polynomial.X ^ k).derivative).natDegree = k + r - 1 ∧
      k < k + r - 1) := by
  sorry

end OMA.S_mo_373991

import Mathlib

/-!
# MathOverflow 335670: Divisor-function twisted $L$-series identity and Ramanujan-Petersson majorant

Source: https://mathoverflow.net/questions/335670
Credit: @yhay81

In the question body of MathOverflow 335670, considering the twisted Hasse-Weil $L$-series
$L(s, E_d) = \sum_{n=1}^{\infty} a(n) \chi_d(n) n^{-s}$ for $\operatorname{Re}(s) > 3/2$ and a
Dirichlet character $\chi_d$, the author applies the Ramanujan-Petersson bound
$|a(n)| \le \sqrt{n}\,\tau(n)$ and states the identity
$$\sum_{n=1}^{\infty} \tau(n) \chi_d(n) n^{-(s - 1/2)} = L(s - 1/2, \chi_d)^2.$$

Formalization notes:
* We formalize this for every modulus `N : ℕ` (with `0 < N`), every Dirichlet character
  `χ : DirichletCharacter ℂ N`, and every `s : ℂ` with `3 / 2 < s.re`:
  1. `LSeries (fun n ↦ (n.divisors.card : ℂ) * χ n) (s - 1 / 2)` is summable and equals
     `(LSeries (fun n ↦ χ n) (s - 1 / 2)) ^ 2`.
  2. For any coefficient sequence `a : ℕ → ℂ` satisfying the Ramanujan-Petersson bound
     `∀ n, ‖a n‖ ≤ Real.sqrt n * n.divisors.card`, the twisted series
     `LSeries (fun n ↦ a n * χ n) s` is summable and satisfies the majorant bound
     `‖LSeries (fun n ↦ a n * χ n) s‖ ≤ (∑' n : ℕ, ((n : ℝ) ^ (s.re - 1 / 2))⁻¹) ^ 2`.
  (Using `((n : ℝ) ^ (s.re - 1 / 2))⁻¹` gives `0` at `n = 0` since `s.re - 1 / 2 > 1 > 0`.)
* Not formalized: the automorphic interpretation (Eisenstein series vs. cuspidal form) and the
  question's broader inquiry about the meaning of similarity in Perelli-Pomykala (1997).
-/

namespace OMA.S_mo_335670

theorem main :
    ∀ (N : ℕ), 0 < N → ∀ (χ : DirichletCharacter ℂ N) (s : ℂ), 3 / 2 < s.re →
      LSeriesSummable (fun n : ℕ ↦ (n.divisors.card : ℂ) * χ n) (s - 1 / 2) ∧
      LSeries (fun n : ℕ ↦ (n.divisors.card : ℂ) * χ n) (s - 1 / 2) =
        (LSeries (fun n : ℕ ↦ χ n) (s - 1 / 2)) ^ 2 ∧
      ∀ a : ℕ → ℂ, (∀ n : ℕ, ‖a n‖ ≤ Real.sqrt n * n.divisors.card) →
        LSeriesSummable (fun n : ℕ ↦ a n * χ n) s ∧
        ‖LSeries (fun n : ℕ ↦ a n * χ n) s‖ ≤
          (∑' n : ℕ, ((n : ℝ) ^ (s.re - 1 / 2))⁻¹) ^ 2 := by
  sorry

end OMA.S_mo_335670

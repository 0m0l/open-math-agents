import Mathlib

/-!
# Forced Vanishing of Artin L-Values and Pollack's Plus/Minus Cyclotomic Half-Logarithms

Source: https://mathoverflow.net/q/26692 (question body on supersingular
`p`-adic `L`-functions, answer on Robert Pollack's `plus/minus` construction, and
comment `[0]` on forced vanishing of `L(rho ⊗ chi, 1)` when `K` is neither
totally real nor CM).

This statement formalizes the two exact algebraic/analytic pillars cited in
the thread:

1. Forced vanishing from Gamma-factor pole order (comment `[0]`):
   If a completed zeta function `Lambda(s) = G(s) * L(s)` satisfies
   `s * Lambda(s) → c` as `s → 0` (simple pole from the functional equation
   `Lambda(s) = Lambda(1-s)`), and the Archimedean Gamma factor has pole order
   `m = r₁ + r₂` (i.e., `s^m * G(s) → g ≠ 0`), then for any `r₁, r₂ : ℕ` with
   `1 < r₁ + r₂`, we have `L(s) → 0` as `s → 0` (hence `L(0) = 0` when
   continuous at `0`). Moreover, for a number field degree `n = r₁ + 2*r₂ >= 1`,
   `r₁ + r₂ = 1 ↔ (r₁, r₂) = (1, 0) ∨ (r₁, r₂) = (0, 1)` (i.e., `Q` or imaginary
   quadratic). In particular, `r₁ >= 1 ∧ r₂ >= 1` always forces `r₁ + r₂ >= 2`.
2. Pollack's `plus/minus` cyclotomic half-logarithms (answer):
   For any prime `p` and `n >= 1`, let `phiPow p n X = ∑_{j=0}^{p-1} X^(j * p^(n-1))`
   (the `p^n`-th cyclotomic polynomial), and define Pollack's finite products:
   - `pollackPlus p N T = ∏_{k=1}^N (phiPow p (2*k) (1 + T) / p)`
   - `pollackMinus p N T = ∏_{k=0}^{N-1} (phiPow p (2*k+1) (1 + T) / p)`
   Then:
   - `(X^(p^(n-1)) - 1) * phiPow p n X = X^(p^n) - 1` and `phiPow p n 1 = p`.
   - `pollackPlus p N 0 = 1` and `pollackMinus p N 0 = 1`.
   - Exact factorization of `(1 + T)^(p^(2*N)) - 1`:
     `T * p^(2*N) * pollackPlus p N T * pollackMinus p N T = (1 + T)^(p^(2*N)) - 1`.
   - Exact root-of-unity vanishing: if `ζ` is a primitive `p^n`-th root of unity
     (`ζ^(p^n) = 1` and `ζ^(p^(n-1)) ≠ 1`), then `pollackPlus p N (ζ - 1) = 0`
     for even `n = 2*k` (`1 <= k <= N`), and `pollackMinus p N (ζ - 1) = 0`
     for odd `n = 2*k + 1` (`0 <= k < N`).

What is not formalized: existence of supersingular `p`-adic `L`-functions for
nonabelian Artin twists of elliptic curves, or non-commutative Iwasawa main
conjectures.

Credit: @yhay81
-/

namespace OMA.S_mo_26692

/-- The `p^n`-th cyclotomic polynomial `∑_{j=0}^{p-1} X^(j * p^(n-1))` (for `n >= 1`). -/
def phiPow (p n : ℕ) (X : ℂ) : ℂ :=
  ∑ j ∈ Finset.range p, X ^ (j * p ^ (n - 1))

/-- Finite product approximation to Pollack's `log_p^+`. -/
noncomputable def pollackPlus (p N : ℕ) (T : ℂ) : ℂ :=
  ∏ k ∈ Finset.range N, (phiPow p (2 * (k + 1)) (1 + T) / (p : ℂ))

/-- Finite product approximation to Pollack's `log_p^-`. -/
noncomputable def pollackMinus (p N : ℕ) (T : ℂ) : ℂ :=
  ∏ k ∈ Finset.range N, (phiPow p (2 * k + 1) (1 + T) / (p : ℂ))

theorem main :
    (∀ (r₁ r₂ : ℕ), 1 < r₁ + r₂ →
      ∀ (G L : ℂ → ℂ) (c g : ℂ), g ≠ 0 →
      Filter.Tendsto (fun s : ℂ ↦ s * (G s * L s)) (nhdsWithin 0 {0}ᶜ) (nhds c) →
      Filter.Tendsto (fun s : ℂ ↦ s ^ (r₁ + r₂) * G s) (nhdsWithin 0 {0}ᶜ) (nhds g) →
      Filter.Tendsto L (nhdsWithin 0 {0}ᶜ) (nhds 0) ∧
        (ContinuousAt L 0 → L 0 = 0)) ∧
    (∀ (r₁ r₂ : ℕ), 1 ≤ r₁ + 2 * r₂ →
      ((r₁ + r₂ = 1 ↔ (r₁ = 1 ∧ r₂ = 0) ∨ (r₁ = 0 ∧ r₂ = 1)) ∧
        (1 ≤ r₁ → 1 ≤ r₂ → 1 < r₁ + r₂))) ∧
    (∀ (p n : ℕ) (X : ℂ), 1 ≤ n →
      (X ^ (p ^ (n - 1)) - 1) * phiPow p n X = X ^ (p ^ n) - 1 ∧
      phiPow p n 1 = (p : ℂ)) ∧
    (∀ (p N : ℕ) (T : ℂ), 1 ≤ p →
      pollackPlus p N 0 = 1 ∧
      pollackMinus p N 0 = 1 ∧
      T * (p : ℂ) ^ (2 * N) * (pollackPlus p N T * pollackMinus p N T) =
        (1 + T) ^ (p ^ (2 * N)) - 1) ∧
    (∀ (p N n : ℕ) (ζ : ℂ), 1 ≤ p → 1 ≤ n →
      ζ ^ (p ^ n) = 1 → ζ ^ (p ^ (n - 1)) ≠ 1 →
      (Even n → n ≤ 2 * N → pollackPlus p N (ζ - 1) = 0) ∧
      (Odd n → n ≤ 2 * N → pollackMinus p N (ζ - 1) = 0)) := by
  sorry

end OMA.S_mo_26692

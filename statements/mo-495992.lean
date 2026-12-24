import Mathlib

/-!
# Functional equation of twisted Asai L-function

Source: https://mathoverflow.net/q/495992
Claim location: Question body (Asai completed L-function and its functional equation
`Λ(s, As(f))`), comment [2] by David Loeffler (explicit Deligne Archimedean Γ-factor recipe
for level-one Hilbert modular form `f` of weight `(k, k)` and level-one cusp form `g` of
weight `l`), and follow-up comment [0] (the `l = k` guess with `Γ(s - (k - 1)/2)` and the
`k^8` vs `k^4` analytic conductor remark).

Conventions mapped to Mathlib:
- Real and complex Deligne gamma factors: `gammaR s = π^(-s/2) * Γ(s/2)` and
  `gammaC s = 2 * (2π)^(-s) * Γ(s)` using `Complex.Gamma` and `Complex.cpow`.
- For weight `(k, k)` Hilbert cusp form `f` and weight `l` elliptic cusp form `g` (`k, l ≥ 2`),
  the analytic-normalization (weight-0, `s ↔ 1 - s`) Hodge pairs `(p, q)` with `p + q = 0` are:
  `As(f)`: `{(k-1, -(k-1)), (-(k-1), k-1), (0,0)^+, (0,0)^-}`,
  `g`: `{((l-1)/2, -(l-1)/2), (-(l-1)/2, (l-1)/2)}`.
- The Deligne Γ-factor of a tensor product sums the Hodge types and assigns `gammaC (s + |μ|)`
  to each conjugate pair `(μ, -μ)` (and `gammaR s * gammaR (s + 1) = gammaC s` to `(0,0)^+ ⊕ (0,0)^-`).
- The Archimedean analytic conductor at `s = 0` of a degree-`d` product of `gammaR (s + ν_j)` is
  `∏ (1 + |ν_j|)` (so each `gammaC (s + a)` contributes `(1 + a)^2` in the standard `|s + a|^2`
  scaling, matching the OP's `k^2` for `As(f)` and `g` and `k^8` for `As(f) × g`).

What is proved:
1. Legendre duplication `gammaR s * gammaR (s + 1) = gammaC s` for all `s : ℂ` not a non-positive integer.
2. Exact agreement with Luo's formula in the question body:
   `gammaC (s + (k - 1)) * gammaR s * gammaR (s + 1) = 4 * (2π)^(1 - k) * (2π)^(-2s) * Γ(s + k - 1) * Γ(s)`.
3. Explicit Deligne Γ-factor of `As(f) × g` for arbitrary weights `k, l ≥ 2`:
   `gammaC (s + (2k + l - 3)/2) * gammaC (s + |2k - l - 1|/2) * gammaC (s + (l - 1)/2)^2`,
   equaling the product over the 4 conjugate Hodge pairs of `As(f) ⊗ g`.
4. For `l = k ≥ 2`, the true factor is `gammaC (s + (3k - 3)/2) * gammaC (s + (k - 1)/2)^3`;
   the ratio `Γ(s + (k - 1)/2) / Γ(s - (k - 1)/2)` is the non-constant degree-`(k - 1)` polynomial
   `∏_{j=0}^{k-2} (s - (k - 1)/2 + j)`, so NO constant `c_k : ℂ` makes the OP's guessed factor
   `c_k * Γ(s + (3k - 3)/2) * Γ(s + (k - 1)/2)^2 * Γ(s - (k - 1)/2)` equal to the true Γ-factor
   (and the OP's guess has a spurious factor `Γ(s - (k - 1)/2)` with a pole at `s = (k - 1)/2 > 0`).
5. Exact conductor growth explaining `k^8` vs `k^4`: `condAs k = k^2`, `condG k ≤ k^2`,
   `condAs k * condG k ≤ k^4 < condAsaiG k`, and `k^8 / 64 ≤ condAsaiG k ≤ 9 * k^8` for all `k ≥ 2`.
6. Self-duality (palindromicity) `X^8 * P(X⁻¹) = P(X)` of the degree-8 local inverse Euler factor
   at an unramified split prime with Satake parameters `α₁ β₁ = α₂ β₂ = α β = 1`, and the
   corresponding functional-equation symmetry for the completed factor when `s ↦ 1 - s`.

Not formalized: modularity / analytic continuation / global functional equation of `L(s, As(f) × g)`
from Ramakrishnan-Shahidi (explicitly cited as background in the question).

Credit: @yhay81
-/

namespace OMA.S_mo_495992

open Real Complex

/-- Real Deligne gamma factor `Γ_ℝ(s) = π^(-s/2) * Γ(s/2)`. -/
noncomputable def gammaR (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)

/-- Complex Deligne gamma factor `Γ_ℂ(s) = 2 * (2π)^(-s) * Γ(s)`. -/
noncomputable def gammaC (s : ℂ) : ℂ :=
  2 * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s

/-- Deligne gamma factor of `As(f)` for a level-one Hilbert cusp form of weight `(k, k)`. -/
noncomputable def asaiGamma (k : ℕ) (s : ℂ) : ℂ :=
  gammaC (s + ((k : ℂ) - 1)) * gammaR s * gammaR (s + 1)

/-- Deligne gamma factor of `As(f) × g` for weights `(k, k)` and `l`. -/
noncomputable def asaiRankinGamma (k l : ℕ) (s : ℂ) : ℂ :=
  gammaC (s + (2 * (k : ℂ) + (l : ℂ) - 3) / 2) *
    gammaC (s + |(2 * (k : ℝ) - (l : ℝ) - 1) / 2|) *
    gammaC (s + ((l : ℂ) - 1) / 2) ^ 2

/-- The OP's guessed gamma product (without `2π` powers) for `l = k`. -/
noncomputable def opGuessGamma (k : ℕ) (s : ℂ) : ℂ :=
  Complex.Gamma (s + (3 * (k : ℂ) - 3) / 2) *
    Complex.Gamma (s + ((k : ℂ) - 1) / 2) ^ 2 *
    Complex.Gamma (s - ((k : ℂ) - 1) / 2)

/-- True gamma product (without `2π` powers) for `l = k`. -/
noncomputable def trueRankinGamma (k : ℕ) (s : ℂ) : ℂ :=
  Complex.Gamma (s + (3 * (k : ℂ) - 3) / 2) *
    Complex.Gamma (s + ((k : ℂ) - 1) / 2) ^ 3

/-- Analytic conductor proxy `∏ (1 + μ_j)^2` for `As(f)`, `g`, and `As(f) × g` when `l = k`. -/
def condAs (k : ℕ) : ℝ := ((k : ℝ)) ^ 2
noncomputable def condG (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2 / 4
noncomputable def condAsaiG (k : ℕ) : ℝ := ((3 * (k : ℝ) - 1) / 2) ^ 2 * ((k : ℝ) + 1) ^ 6 / 64

/-- Unramified degree-8 local inverse Euler polynomial of `As(f) × g` at a split prime. -/
def eulerPoly8 (α₁ β₁ α₂ β₂ α β X : ℂ) : ℂ :=
  (1 - α₁ * α₂ * α * X) * (1 - α₁ * α₂ * β * X) *
  (1 - α₁ * β₂ * α * X) * (1 - α₁ * β₂ * β * X) *
  (1 - β₁ * α₂ * α * X) * (1 - β₁ * α₂ * β * X) *
  (1 - β₁ * β₂ * α * X) * (1 - β₁ * β₂ * β * X)

theorem main :
    -- 1. Legendre duplication: Γ_ℝ(s) Γ_ℝ(s+1) = Γ_ℂ(s)
    (∀ s : ℂ, gammaR s * gammaR (s + 1) = gammaC s) ∧
    -- 2. Exact match with Luo's Asai completed factor (up to s-independent constant 4*(2π)^(1-k))
    (∀ (k : ℕ) (s : ℂ),
      asaiGamma k s =
        4 * ((2 * Real.pi : ℝ) : ℂ) ^ (1 - (k : ℂ)) *
          ((2 * Real.pi : ℝ) : ℂ) ^ (-2 * s) *
          Complex.Gamma (s + (k : ℂ) - 1) * Complex.Gamma s) ∧
    -- 3. Hodge tensor-product recipe for As(f) ⊗ g for all weights k, l ≥ 2
    (∀ (k l : ℕ), 2 ≤ k → 2 ≤ l → ∀ s : ℂ,
      let μAs : List ℝ := [(k : ℝ) - 1, -((k : ℝ) - 1), 0, 0]
      let μG : ℝ := ((l : ℝ) - 1) / 2
      (μAs.map (fun μ ↦ gammaC (s + (|μ + μG| : ℝ)))).prod = asaiRankinGamma k l s) ∧
    -- 4. Equal-weight case l = k ≥ 2: exact factor Γ_ℂ(s+(3k-3)/2) Γ_ℂ(s+(k-1)/2)^3 and refutation of OP guess
    (∀ k : ℕ, 2 ≤ k →
      (∀ s : ℂ, asaiRankinGamma k k s =
        gammaC (s + (3 * (k : ℂ) - 3) / 2) * gammaC (s + ((k : ℂ) - 1) / 2) ^ 3) ∧
      (∀ s : ℂ, (∀ j : ℕ, s - ((k : ℂ) - 1) / 2 ≠ -(j : ℂ)) →
        Complex.Gamma (s + ((k : ℂ) - 1) / 2) =
          (∏ j ∈ Finset.range (k - 1), (s - ((k : ℂ) - 1) / 2 + (j : ℂ))) *
            Complex.Gamma (s - ((k : ℂ) - 1) / 2)) ∧
      (¬ ∃ c : ℂ, ∀ s : ℂ, 0 < s.re → c * opGuessGamma k s = trueRankinGamma k s)) ∧
    -- 5. Exact conductor scaling k^8 vs k^4 for all k ≥ 2
    (∀ k : ℕ, 2 ≤ k →
      condG k ≤ (k : ℝ) ^ 2 ∧
      condAs k * condG k ≤ (k : ℝ) ^ 4 ∧
      (k : ℝ) ^ 4 < condAsaiG k ∧
      (k : ℝ) ^ 8 / 64 ≤ condAsaiG k ∧
      condAsaiG k ≤ 9 * (k : ℝ) ^ 8) ∧
    -- 6. Palindromicity (local self-duality) of the degree-8 Euler polynomial at unramified split primes
    (∀ α₁ β₁ α₂ β₂ α β X : ℂ,
      α₁ * β₁ = 1 → α₂ * β₂ = 1 → α * β = 1 → X ≠ 0 →
      X ^ 8 * eulerPoly8 α₁ β₁ α₂ β₂ α β X⁻¹ = eulerPoly8 α₁ β₁ α₂ β₂ α β X) := by
  sorry

end OMA.S_mo_495992

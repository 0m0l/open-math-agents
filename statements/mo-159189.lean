import Mathlib

/-!
# Cube root of the modular j-invariant and the theta function in Thompson Moonshine

Source: https://mathoverflow.net/questions/159189
Question body discussing Thompson Moonshine, displaying
`θ(τ) = ∑_{n ∈ ℤ} q^{n²}` and `j(τ)^{1/3} = E₄(τ) / η(τ)^8`.

## Mathematical statement formalized
For every `τ : ℍ`, with `q = e^{2πiτ}`, `E₄ = ModularForm.E₄`,
`E₆ = ModularForm.E₆`, `η = ModularForm.eta`, `Δ = ModularForm.discriminant`,
and `theta τ := ∑' n : ℤ, cexp (2 * π * I * (n : ℂ)^2 * τ)`:
1. `Δ τ = η τ ^ 24`, `η τ ≠ 0`, and `Δ τ ≠ 0`,
2. `(E₄ τ / η τ ^ 8) ^ 3 = E₄ τ ^ 3 / Δ τ = 1728 + E₆ τ ^ 2 / Δ τ`
   (so `E₄ / η^8` is a holomorphic cube root of the modular `j`-function
   `j = E₄^3 / Δ`),
3. `j(γ • τ) = j(τ)` for every `γ : SL(2, ℤ)` (full `SL(2, ℤ)`-invariance of `j`),
4. `theta` equals Mathlib's `jacobiTheta (2 * τ)`, is `1`-periodic
   `theta (τ + 1) = theta τ`, satisfies the q-series identity
   `theta τ = 1 + 2 * ∑' n : ℕ, cexp (2 * π * I * (n + 1)^2 * τ)`, and obeys
   the weight-`1/2` `S`-transformation
   `theta (-1 / (4 * τ)) = (-2 * I * τ) ^ (1/2) * theta τ`.

## Conventions
- `E₄`, `E₆`, `η`, `Δ`, `jacobiTheta` are Mathlib's standard definitions.
- `jFunc τ := ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ`.
- The principal branch of `cpow` is used in `(-2 * I * τ) ^ (1 / 2 : ℂ)`.

## What is not formalized
We do not formalize the Borcherds product
`∏_{n ≥ 1} (1 - q^n)^{c_{1A}(n^2)} = E₄ / η^8`, the weakly holomorphic
weight-`1/2` modular form `b_{1A}`, the twisted `V^♮` module character
`j(τ/3)`, or representation dimensions of the Thompson group `Th`.

Credit: @yhay81
-/

open UpperHalfPlane hiding I
open scoped ModularForm MatrixGroups

namespace OMA.S_mo_159189

noncomputable def jFunc (τ : ℍ) : ℂ :=
  ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ

noncomputable def theta (τ : ℂ) : ℂ :=
  ∑' n : ℤ, Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) ^ 2 * τ)

theorem main :
    (∀ τ : ℍ, ModularForm.discriminant τ = ModularForm.eta (τ : ℂ) ^ 24 ∧
      ModularForm.eta (τ : ℂ) ≠ 0 ∧ ModularForm.discriminant τ ≠ 0) ∧
    (∀ τ : ℍ,
      (ModularForm.E₄ τ / ModularForm.eta (τ : ℂ) ^ 8) ^ 3 = jFunc τ ∧
      jFunc τ = 1728 + ModularForm.E₆ τ ^ 2 / ModularForm.discriminant τ) ∧
    (∀ (γ : SL(2, ℤ)) (τ : ℍ), jFunc (γ • τ) = jFunc τ) ∧
    (∀ τ : ℂ, theta τ = jacobiTheta (2 * τ)) ∧
    (∀ τ : ℂ, theta (τ + 1) = theta τ) ∧
    (∀ τ : ℂ, 0 < τ.im →
      theta τ = 1 + 2 * ∑' n : ℕ, Complex.exp (2 * ↑Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * τ)) ∧
    (∀ τ : ℍ,
      theta (-1 / (4 * (τ : ℂ))) = (-2 * Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta (τ : ℂ)) := by
  sorry

end OMA.S_mo_159189

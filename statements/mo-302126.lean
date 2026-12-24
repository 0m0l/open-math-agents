import Mathlib

/-!
# Transformation of Taylor coefficients of Jacobi forms and modularity at index zero (MathOverflow 302126)

Source: https://mathoverflow.net/questions/302126 (question body, displayed Jacobi form
transformation law, and the second comment on the question:
"$\varphi\bigg(\frac{a \tau + b}{c \tau + d}, \frac{z}{c \tau + d}\bigg) = (c \tau + d)^{k} e^{\frac{2 \pi i mc}{c \tau +d} z^{2}}\varphi(\tau, z)$,
$\varphi(\tau, z + \lambda \tau + \mu) = e^{-2 \pi i m(\lambda^{2}\tau + 2 \lambda z)} \varphi(\tau, z)$ ...
if one replaces $\phi_{-2,1}$ by a Jacobi form of index 0 (e.g. the Weierstrass $\wp$-function),
then the Taylor coefficients would be modular. It is the non-zero index which spoils the
determination of the weight, i.e. the exponent of $\frac{-c m z^2}{c\tau+d}$ appearing in the
transformation of a Jacobi form.").

Conventions mapped to Mathlib:
- `k, m : ℤ` are the weight and index; `γ : Matrix.SpecialLinearGroup (Fin 2) ℤ` acts on
  `τ : UpperHalfPlane` by Möbius transformation `γ • τ`.
- `denom γ τ := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)`.
- `φ : UpperHalfPlane → ℂ → ℂ` is entire in `z` (`∀ τ, Differentiable ℂ (φ τ)`) and satisfies
  the modular transformation law
  `φ (γ • τ) (z / denom γ τ) = denom γ τ ^ k * exp (2πi m c z^2 / denom γ τ) * φ τ z`.
- The `n`-th Taylor coefficient at `z = 0` is
  `coeff τ n := (n.factorial : ℂ)⁻¹ * iteratedDeriv n (φ τ) 0`.
- We assert:
  1. For arbitrary index `m : ℤ`, every `γ ∈ SL(2, ℤ)`, `τ : UpperHalfPlane`, and `n : ℕ`:
     `coeff (γ • τ) n = denom γ τ ^ (k + n) * ∑ j ∈ Finset.range (n / 2 + 1), ((2πi m c / denom γ τ) ^ j / j!) * coeff τ (n - 2 * j)`.
  2. For index `m = 0`, every Taylor coefficient `τ ↦ coeff τ n` transforms strictly as a
     modular form of weight `k + n`: `coeff (γ • τ) n = denom γ τ ^ (k + n) * coeff τ n`.
  3. If `φ τ` is even in `z` (`∀ z, φ τ (-z) = φ τ z`), all odd Taylor coefficients vanish:
     `coeff τ (2 * j + 1) = 0`.

What is not formalized: the elliptic `z`-shift transformation law, the algebraic geometry interpretation via line bundles and jet bundles
on the universal elliptic curve `C → M̄_{1,1}` and the meromorphic case with poles at `z = 0`
(such as Weierstrass `℘` itself; here we treat functions holomorphic at `z = 0`, such as
`z^2 ℘(τ, z)` or holomorphic Jacobi forms).

Credit: @yhay81
-/

namespace OMA.S_mo_302126

theorem main :
    ∀ (k m : ℤ) (φ : UpperHalfPlane → ℂ → ℂ),
      (∀ τ : UpperHalfPlane, Differentiable ℂ (φ τ)) →
      (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) (z : ℂ),
        let d : ℂ := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)
        φ (γ • τ) (z / d) =
          d ^ k * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) * z ^ 2 / d) *
            φ τ z) →
      let coeff : UpperHalfPlane → ℕ → ℂ := fun τ n ↦
        (n.factorial : ℂ)⁻¹ * iteratedDeriv n (φ τ) 0
      (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) (n : ℕ),
        let d : ℂ := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)
        coeff (γ • τ) n =
          d ^ (k + (n : ℤ)) *
            ∑ j ∈ Finset.range (n / 2 + 1),
              ((2 * Real.pi * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) / d) ^ j / (j.factorial : ℂ)) *
                coeff τ (n - 2 * j)) ∧
      (m = 0 → ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) (n : ℕ),
        let d : ℂ := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)
        coeff (γ • τ) n = d ^ (k + (n : ℤ)) * coeff τ n) ∧
      (∀ τ : UpperHalfPlane, (∀ z : ℂ, φ τ (-z) = φ τ z) →
        ∀ j : ℕ, coeff τ (2 * j + 1) = 0) := by
  sorry

end OMA.S_mo_302126

import Mathlib

/-!
# Modularity of the Shimura-Shintani kernel in `τ` (MathOverflow 251788, part (1))

Source: https://mathoverflow.net/questions/251788 (question body, displayed kernel and claim (1):
"$\Omega(\tau,z) = \frac{1}{\binom{2k-2}{k-1}\pi} \sum_{D=1}^{\infty} \sum_{b^2 - 4ac = D} D^{k-1/2} (a\tau^2 + b\tau + c)^{-k} e^{2\pi i Dz}$
... (1) For fixed $z$, $\Omega(\tau,z)$ is a modular form of weight $2k$ in the variable $\tau$").

Conventions mapped to Mathlib:
- `τ, z : UpperHalfPlane`, `k : ℕ` with `3 ≤ k` (note that `k = 2` is also modular, and
  odd `k` gives identically zero by `(a, b, c) ↦ (-a, -b, -c)`; `3 ≤ k` suffices for an
  elementary `(a, c) ∈ ℤ × ℤ` majorant independent of `D`).
- `q = (a, b, c) : ℤ × ℤ × ℤ` ranges over `{q : ℤ × ℤ × ℤ // q.2.1 ^ 2 - 4 * q.1 * q.2.2 = (D : ℤ)}`.
- `D^{k - 1/2}` is `(D : ℝ) ^ ((k : ℝ) - 1 / 2)` coerced to `ℂ`.
- The modular group action is `γ • τ` for `γ : Matrix.SpecialLinearGroup (Fin 2) ℤ`, with
  automorphy factor `((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ (2 * k)`.

We assert, for every `k ≥ 3` and `τ, z ∈ ℍ`:
1. For every `D ≥ 1`, the inner series over `b² - 4ac = D` is absolutely summable.
2. The outer series over `D ≥ 1` (written over `d : ℕ` with `D = d + 1`) is absolutely summable.
3. For every `γ ∈ SL(2, ℤ)`, `Ω(γ • τ, z) = (γ_{1,0} τ + γ_{1,1})^{2k} Ω(τ, z)`.

What is not formalized: holomorphicity and vanishing at the cusp `∞`, the case `k = 2`
(which requires divisor bounds on `b² ≡ D (mod 4a)`), part (2) (modularity of weight `k + 1/2`
in `z`), and the conceptual question asking for a better proof of (2).

Credit: @yhay81
-/

namespace OMA.S_mo_251788

theorem main :
    ∀ (k : ℕ), 3 ≤ k →
    ∀ (τ z : UpperHalfPlane),
      (∀ (D : ℕ), 1 ≤ D →
        Summable (fun q : {q : ℤ × ℤ × ℤ // q.2.1 ^ 2 - 4 * q.1 * q.2.2 = (D : ℤ)} ↦
          ‖((q.1.1 : ℂ) * (τ : ℂ) ^ 2 + (q.1.2.1 : ℂ) * (τ : ℂ) + (q.1.2.2 : ℂ))⁻¹ ^ k‖)) ∧
      Summable (fun d : ℕ ↦
        ‖((((d + 1 : ℕ) : ℝ) ^ ((k : ℝ) - 1 / 2) : ℝ) : ℂ) *
          (∑' q : {q : ℤ × ℤ × ℤ // q.2.1 ^ 2 - 4 * q.1 * q.2.2 = ((d + 1 : ℕ) : ℤ)},
            ((q.1.1 : ℂ) * (τ : ℂ) ^ 2 + (q.1.2.1 : ℂ) * (τ : ℂ) + (q.1.2.2 : ℂ))⁻¹ ^ k) *
          Complex.exp (2 * Real.pi * Complex.I * ((d + 1 : ℕ) : ℂ) * (z : ℂ))‖) ∧
      ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ),
        (((Nat.choose (2 * k - 2) (k - 1) : ℂ) * (Real.pi : ℂ))⁻¹ *
          ∑' d : ℕ,
            ((((d + 1 : ℕ) : ℝ) ^ ((k : ℝ) - 1 / 2) : ℝ) : ℂ) *
              (∑' q : {q : ℤ × ℤ × ℤ // q.2.1 ^ 2 - 4 * q.1 * q.2.2 = ((d + 1 : ℕ) : ℤ)},
                ((q.1.1 : ℂ) * ((γ • τ : UpperHalfPlane) : ℂ) ^ 2 +
                  (q.1.2.1 : ℂ) * ((γ • τ : UpperHalfPlane) : ℂ) + (q.1.2.2 : ℂ))⁻¹ ^ k) *
              Complex.exp (2 * Real.pi * Complex.I * ((d + 1 : ℕ) : ℂ) * (z : ℂ))) =
        ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ (2 * k) *
        (((Nat.choose (2 * k - 2) (k - 1) : ℂ) * (Real.pi : ℂ))⁻¹ *
          ∑' d : ℕ,
            ((((d + 1 : ℕ) : ℝ) ^ ((k : ℝ) - 1 / 2) : ℝ) : ℂ) *
              (∑' q : {q : ℤ × ℤ × ℤ // q.2.1 ^ 2 - 4 * q.1 * q.2.2 = ((d + 1 : ℕ) : ℤ)},
                ((q.1.1 : ℂ) * (τ : ℂ) ^ 2 + (q.1.2.1 : ℂ) * (τ : ℂ) + (q.1.2.2 : ℂ))⁻¹ ^ k) *
              Complex.exp (2 * Real.pi * Complex.I * ((d + 1 : ℕ) : ℂ) * (z : ℂ))) := by
  sorry

end OMA.S_mo_251788
